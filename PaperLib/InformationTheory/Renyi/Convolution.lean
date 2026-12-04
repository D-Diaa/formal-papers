module

public import PaperLib.InformationTheory.Renyi.EntropyPower
public import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
public import Mathlib.MeasureTheory.Group.Convolution

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Finite-Family Measure Convolution and Rényi Convolution Monotonicity

Finite-family Borel probability measure convolution (`piMeasureConv`), law-of-sum identification
for mutually independent random vectors (`hasLaw_sum_of_iIndepFun`), unconditional convolution
monotonicity of extended differential Rényi entropy and variance-homogeneous entropy power for
$\alpha \in \{0\} \cup [1, \infty]$, on any finite-dimensional real inner product space `E`.

## Main declarations

- `piMeasureConv`, `isProbabilityMeasure_piMeasureConv`, `piMeasureConv_empty`,
  `piMeasureConv_unique`, `piMeasureConv_equiv`, `piMeasureConv_sum_type`,
  `piMeasureConv_finset_compl`, `piMeasureConv_eq_conv_compl`, `piMeasureConv_fin_two`,
  `piMeasureConv_fin_succ_succ`, `piMeasureConv_withDensity_eq_iteratedConv`: finite-family
  additive convolution of Borel measures and structural identities.
- `hasLaw_sum_of_iIndepFun`: pushforward law of $\sum_{i} X_i$ for mutually independent
  $E$-valued random variables.
- `conv_withDensity_left`: semi-discrete density formula
  $(\mathrm{vol}.\mathrm{withDensity}\,F) \mathbin{\ast} \nu =
  \mathrm{vol}.\mathrm{withDensity}\bigl(z \mapsto \int^- F(z - y)\,d\nu(y)\bigr)$ without
  requiring $\nu \ll \mathrm{vol}$.
- `boltzmannEntropy_conv_le_left`, `diffRenyiEntropyMeasure_le_conv_right`,
  `diffRenyiEntropyMeasure_le_conv_left`, `diffRenyiEntropyPowerMeasure_le_conv_right`,
  `diffRenyiEntropyPowerMeasure_le_conv_left`, `diffRenyiEntropyPowerMeasure_le_piMeasureConv`:
  convolution monotonicity across $\alpha \in \{0\} \cup [1, \infty]$.
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped Convolution ENNReal NNReal Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

/-! ### Finite-Family Measure Convolution and Sums of Independent Random Vectors -/

section PiMeasureConv

/-- Finite-family additive convolution of measures $\mu : \iota \to \mathrm{Measure}\,E$, defined
canonically as the pushforward of the product measure `Measure.pi μ` under the coordinate sum
$y \mapsto \sum_{i \in \iota} y_i$. -/
def piMeasureConv {ι : Type*} [Fintype ι] {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    (μ : ι → Measure E) : Measure E :=
  (Measure.pi μ).map fun y : ι → E ↦ ∑ i, y i

theorem piMeasureConv_def {ι : Type*} [Fintype ι] {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] (μ : ι → Measure E) :
    piMeasureConv μ = (Measure.pi μ).map fun y : ι → E ↦ ∑ i, y i := rfl

instance isProbabilityMeasure_piMeasureConv {ι : Type*} [Fintype ι] {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] {μ : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (piMeasureConv μ) := by
  unfold piMeasureConv; infer_instance

@[simp]
theorem piMeasureConv_empty {ι : Type*} [Fintype ι] [IsEmpty ι] {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] (μ : ι → Measure E) :
    piMeasureConv μ = Measure.dirac 0 := by
  have : ∀ i : ι, IsProbabilityMeasure (μ i) := isEmptyElim
  have hsum : (fun y : ι → E ↦ ∑ i, y i) = fun _ ↦ (0 : E) := by
    ext y; simp
  rw [piMeasureConv_def, hsum, Measure.map_const, measure_univ, one_smul]

theorem piMeasureConv_unique {ι : Type*} [Fintype ι] [Unique ι] {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] (μ : ι → Measure E) :
    piMeasureConv μ = μ default := by
  have hsum : (fun y : ι → E ↦ ∑ i, y i) = MeasurableEquiv.piUnique (fun _ : ι ↦ E) := by
    ext y; simp [MeasurableEquiv.piUnique]
  rw [piMeasureConv_def, hsum]
  exact (measurePreserving_piUnique μ).map_eq

theorem piMeasureConv_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (e : κ ≃ ι) {μ : ι → Measure E}
    [∀ i, SigmaFinite (μ i)] :
    piMeasureConv (fun k ↦ μ (e k)) = piMeasureConv μ := by
  have hsum_meas : Measurable fun y : ι → E ↦ ∑ i, y i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [piMeasureConv_def, piMeasureConv_def,
    ← (measurePreserving_piCongrLeft (α := fun _ : ι ↦ E) μ e).map_eq,
    Measure.map_map hsum_meas (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ E) e).measurable]
  congr 1; ext y
  simp only [Function.comp_apply]
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [MeasurableEquiv.piCongrLeft]

theorem piMeasureConv_sum_type {α β : Type*} [Fintype α] [Fintype β] {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (μ : α ⊕ β → Measure E) [∀ i, SigmaFinite (μ i)] :
    piMeasureConv μ =
      piMeasureConv (fun a ↦ μ (.inl a)) ∗ piMeasureConv (fun b ↦ μ (.inr b)) := by
  have hsum_α : Measurable fun y : α → E ↦ ∑ a, y a :=
    Finset.measurable_sum _ fun a _ ↦ measurable_pi_apply a
  have hsum_β : Measurable fun y : β → E ↦ ∑ b, y b :=
    Finset.measurable_sum _ fun b _ ↦ measurable_pi_apply b
  have hmp := (measurePreserving_sumPiEquivProdPi (X := fun _ : α ⊕ β ↦ E) μ).map_eq
  unfold Measure.conv
  rw [piMeasureConv_def, piMeasureConv_def, piMeasureConv_def,
    Measure.map_prod_map _ _ hsum_α hsum_β,
    Measure.map_map measurable_add (hsum_α.prodMap hsum_β), ← hmp,
    Measure.map_map (measurable_add.comp (hsum_α.prodMap hsum_β))
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β ↦ E)).measurable]
  congr 1; ext y
  simp [Function.comp_apply, MeasurableEquiv.sumPiEquivProdPi, Fintype.sum_sum_type]

theorem piMeasureConv_finset_compl {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] (s : Finset ι)
    {μ : ι → Measure E} [∀ i, SigmaFinite (μ i)] :
    piMeasureConv μ =
      piMeasureConv (fun i : s ↦ μ i) ∗ piMeasureConv (fun i : (sᶜ : Finset ι) ↦ μ i) := by
  let e : {i // i ∈ s} ⊕ {i // i ∈ (sᶜ : Finset ι)} ≃ ι :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i ↦ Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ s))
  rw [← piMeasureConv_equiv e (μ := μ), piMeasureConv_sum_type]
  rfl

theorem piMeasureConv_eq_conv_compl {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] (i₀ : ι)
    {μ : ι → Measure E} [∀ i, SigmaFinite (μ i)] :
    piMeasureConv μ = μ i₀ ∗ piMeasureConv (fun i : ({i₀}ᶜ : Finset ι) ↦ μ i) := by
  rw [piMeasureConv_finset_compl ({i₀} : Finset ι)]
  let : Unique {i // i ∈ ({i₀} : Finset ι)} :=
    { default := ⟨i₀, Finset.mem_singleton_self i₀⟩
      uniq := fun ⟨j, hj⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hj) }
  rw [piMeasureConv_unique]
  rfl

theorem piMeasureConv_fin_two {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (μ : Fin 2 → Measure E) [∀ i, SigmaFinite (μ i)] :
    piMeasureConv μ = μ 0 ∗ μ 1 := by
  unfold Measure.conv
  rw [piMeasureConv_def, ← (measurePreserving_piFinTwo μ).map_eq,
    Measure.map_map measurable_add (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ E)).measurable]
  congr 1; ext y
  simp [MeasurableEquiv.piFinTwo, Fin.sum_univ_two]

theorem piMeasureConv_fin_succ_succ {E : Type*} [AddCommMonoid E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {k : ℕ} (μ : Fin (k + 2) → Measure E) [∀ i, SigmaFinite (μ i)] :
    piMeasureConv μ = piMeasureConv (Fin.init μ) ∗ μ (Fin.last (k + 1)) := by
  have hσ_init : ∀ j : Fin (k + 1), SigmaFinite (Fin.init μ j) :=
    fun j ↦ inferInstanceAs (SigmaFinite (μ j.castSucc))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ E) (Fin.last (k + 1))
  have hsuccAbove : (fun j : Fin (k + 1) ↦ μ ((Fin.last (k + 1)).succAbove j)) = Fin.init μ := by
    ext j; simp [Fin.succAbove_last, Fin.init]
  have he : (Measure.pi μ).map e =
      (μ (Fin.last (k + 1))).prod (Measure.pi (Fin.init μ)) := by
    simpa only [hsuccAbove] using (measurePreserving_piFinSuccAbove μ (Fin.last (k + 1))).map_eq
  have hsum_init : Measurable fun y : Fin (k + 1) → E ↦ ∑ j, y j :=
    Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hconv_comm : piMeasureConv (Fin.init μ) ∗ μ (Fin.last (k + 1)) =
      μ (Fin.last (k + 1)) ∗ piMeasureConv (Fin.init μ) := by
    have : SFinite (piMeasureConv (Fin.init μ)) := by
      unfold piMeasureConv; infer_instance
    exact Measure.conv_comm _ _
  rw [hconv_comm]
  unfold Measure.conv
  have hmap_id : μ (Fin.last (k + 1)) = (μ (Fin.last (k + 1))).map id := Measure.map_id.symm
  rw [piMeasureConv_def, piMeasureConv_def,
    hmap_id, Measure.map_prod_map _ _ measurable_id hsum_init,
    Measure.map_map measurable_add (measurable_id.prodMap hsum_init), ← he,
    Measure.map_map (measurable_add.comp (measurable_id.prodMap hsum_init)) e.measurable]
  congr 1; ext y
  change (∑ i : Fin (k + 2), y i) = (e y).1 + ∑ j : Fin (k + 1), (e y).2 j
  simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
    Fin.removeNth_apply, Fin.succAbove_last]
  rw [Fin.sum_univ_castSucc, add_comm]

/-- For `k ≥ 1` and measurable densities $f_i : E \to \mathbb{R}_{\ge 0\infty}$ whose weighted
measures `ν.withDensity (f i)` are $\sigma$-finite, `piMeasureConv` coincides with
`ν.withDensity (iteratedConv ν f)`. -/
theorem piMeasureConv_withDensity_eq_iteratedConv {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {ν : Measure E} [SigmaFinite ν] [ν.IsAddLeftInvariant]
    {k : ℕ} (hk : 1 ≤ k) {f : Fin k → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [hσ : ∀ i, SigmaFinite (ν.withDensity (f i))] :
    piMeasureConv (fun i ↦ ν.withDensity (f i)) = ν.withDensity (iteratedConv ν f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    change piMeasureConv (fun i : Fin 1 ↦ ν.withDensity (f i)) = ν.withDensity (iteratedConv ν f)
    rw [piMeasureConv_unique]
    congr 1; ext z
    exact (iteratedConv_one ν f z).symm
  | succ m ih =>
    have : ∀ j : Fin (m + 1), SigmaFinite (ν.withDensity (Fin.init f j)) :=
      fun j ↦ hσ j.castSucc
    have hinit_eq : (Fin.init fun i : Fin (m + 2) ↦ ν.withDensity (f i)) =
        fun j : Fin (m + 1) ↦ ν.withDensity (Fin.init f j) := rfl
    rw [piMeasureConv_fin_succ_succ, hinit_eq,
      ih (by omega) (f := Fin.init f) (fun j ↦ hf j.castSucc),
      conv_withDensity_eq_lconvolution
        (Measurable.iteratedConv (μ := ν) (f := Fin.init f) (fun j ↦ hf j.castSucc))
        (hf (Fin.last (m + 1)))]
    congr 1; ext z
    rw [lconvolution_def, iteratedConv_succ_succ]
    congr 1; ext y
    rw [neg_add_eq_sub]

/-- **Law of a sum of mutually independent random vectors**: if $(X_i)_{i \in \iota}$ are mutually
independent under a probability measure $P$ with marginal laws $\mu_i$, then
$\sum_{i \in \iota} X_i$ has law `piMeasureConv μ` under $P$. -/
theorem hasLaw_sum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] {E : Type*} [AddCommMonoid E]
    [MeasurableSpace E] [MeasurableAdd₂ E] {X : ι → Ω → E} {μ : ι → Measure E}
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (μ i) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ i, X i ω) (piMeasureConv μ) P where
  aemeasurable := (Finset.aemeasurable_sum Finset.univ fun i _ ↦ (hX i).aemeasurable).congr
    (Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ X)
  map_eq := by
    have htuple_ae : AEMeasurable (fun ω i ↦ X i ω) P :=
      AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable
    have hsum_meas : Measurable fun y : ι → E ↦ ∑ i, y i :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hmap_tuple : P.map (fun ω i ↦ X i ω) = Measure.pi μ := by
      rw [hIndep.map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable]
      congr 1; funext i; exact (hX i).map_eq
    have hcomp : (fun ω ↦ ∑ i, X i ω) = (fun y : ι → E ↦ ∑ i, y i) ∘ (fun ω i ↦ X i ω) := rfl
    rw [piMeasureConv_def, hmap_tuple.symm,
      AEMeasurable.map_map_of_aemeasurable (hmap_tuple ▸ hsum_meas.aemeasurable) htuple_ae, hcomp]

end PiMeasureConv

/-! ### Semi-Discrete Convolution Density and Convolution Monotonicity -/

section ConvolutionMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Semi-discrete convolution density formula**: convolving `volume.withDensity F`
(`Measurable F`) with an arbitrary `SFinite` Borel measure `ν` (which need *not* be absolutely
continuous with respect to `volume`) produces `volume.withDensity (fun z ↦ ∫⁻ y, F (z - y) ∂ν)`. -/
theorem conv_withDensity_left {F : E → ℝ≥0∞} (hF : Measurable F) (ν : Measure E) [SFinite ν] :
    (volume.withDensity F) ∗ ν = volume.withDensity fun z ↦ ∫⁻ y, F (z - y) ∂ν := by
  have hG_meas : Measurable fun z : E ↦ ∫⁻ y, F (z - y) ∂ν :=
    (hF.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hinner_meas : Measurable fun x : E ↦ ∫⁻ y, φ (x + y) ∂ν :=
    (hφ.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [Measure.lintegral_conv hφ, lintegral_withDensity_eq_lintegral_mul volume hF hinner_meas,
    lintegral_withDensity_eq_lintegral_mul volume hG_meas hφ]
  dsimp only [Pi.mul_apply]
  have hpull : ∀ x : E, F x * ∫⁻ y, φ (x + y) ∂ν = ∫⁻ y, F x * φ (x + y) ∂ν := fun x ↦
    (lintegral_const_mul (F x) (hφ.comp (measurable_const.add measurable_id))).symm
  simp_rw [hpull]
  have hprod1 : Measurable fun p : E × E ↦ F p.1 * φ (p.1 + p.2) :=
    (hF.comp measurable_fst).mul (hφ.comp (measurable_fst.add measurable_snd))
  rw [lintegral_lintegral_swap hprod1.aemeasurable]
  have htrans : ∀ y : E, ∫⁻ x : E, F x * φ (x + y) = ∫⁻ z : E, F (z - y) * φ z := fun y ↦ by
    rw [← lintegral_add_right_eq_self (fun z : E ↦ F (z - y) * φ z) y]
    congr 1; ext x; simp
  simp_rw [htrans]
  have hprod2 : Measurable fun p : E × E ↦ F (p.2 - p.1) * φ p.2 :=
    (hF.comp (measurable_snd.sub measurable_fst)).mul (hφ.comp measurable_snd)
  rw [lintegral_lintegral_swap hprod2.aemeasurable]
  congr 1; ext z
  exact lintegral_mul_const (φ z) (hF.comp (measurable_const.sub measurable_id))

private lemma ereal_coe_mul_mono_of_nonpos {c : ℝ} (hc : c ≤ 0) {x y : EReal} (h : y ≤ x) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hneg
  · simp
  · induction x with
    | bot =>
      have hy : y = ⊥ := bot_unique h
      rw [hy]
    | coe rx =>
      induction y with
      | bot => rw [EReal.coe_mul_bot_of_neg hneg]; exact le_top
      | coe ry =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonpos_left (EReal.coe_le_coe_iff.mp h) hc
      | top => exact absurd h (by simp)
    | top => rw [EReal.coe_mul_top_of_neg hneg]; exact bot_le

private lemma ereal_coe_mul_mono_of_nonneg {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (h : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · induction x with
    | bot => rw [EReal.coe_mul_bot_of_pos hpos]; exact bot_le
    | coe rx =>
      induction y with
      | bot => exact absurd h (by simp)
      | coe ry =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp h) hc
      | top => rw [EReal.coe_mul_top_of_pos hpos]; exact le_top
    | top =>
      have hy : y = ⊤ := top_unique h
      rw [hy]

/-- Tangent-line pointwise convexity bound for $(u \log u)^+$: for $u_0 > 1$ and $u \ge 0$,
$(\log u_0 + 1) u \le \max(u \log u, 0) + u_0$. -/
private lemma mul_log_posPart_tangent {u₀ u : ℝ} (hu₀ : 1 < u₀) (hu : 0 ≤ u) :
    (Real.log u₀ + 1) * u ≤ max (u * Real.log u) 0 + u₀ := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp only [mul_zero, Real.log_zero, max_self, zero_add]; positivity
  · have hu₀_pos : 0 < u₀ := zero_lt_one.trans hu₀
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu₀_pos hupos)
    rw [Real.log_div hu₀_pos.ne' hupos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hupos.le
    have hdiv : u * (u₀ / u - 1) = u₀ - u := by field_simp [hupos.ne']
    rw [hdiv] at hmul
    have hbase : (Real.log u₀ + 1) * u - u₀ ≤ u * Real.log u := by linarith
    linarith [le_max_left (u * Real.log u) 0]

/-- Truncated convex entropy integrand $U_K(u) = \max(u \log u, -K u)$ on $[0, \infty)$ satisfies
Jensen's inequality under any probability measure $\nu$ via supporting affine lines. -/
private lemma truncated_mul_log_jensen {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {K : ℝ} (hK : 0 ≤ K) {w : Ω → ℝ} (hw0 : ∀ y, 0 ≤ w y)
    (hw_int : Integrable w ν)
    (hw_pos : (∫⁻ y, ENNReal.ofReal (w y * Real.log (w y)) ∂ν) < ⊤) :
    Integrable (fun y ↦ max (w y * Real.log (w y)) (-K * w y)) ν ∧
      max ((∫ y, w y ∂ν) * Real.log (∫ y, w y ∂ν)) (-K * ∫ y, w y ∂ν) ≤
        ∫ y, max (w y * Real.log (w y)) (-K * w y) ∂ν := by
  set W : Ω → ℝ := fun y ↦ max (w y * Real.log (w y)) (-K * w y)
  have hW_int : Integrable W ν := by
    have hmeas : AEStronglyMeasurable W ν := by
      have hwm := hw_int.aestronglyMeasurable
      have hwm_log : AEStronglyMeasurable (fun y ↦ Real.log (w y)) ν :=
        (Real.measurable_log.comp_aemeasurable hwm.aemeasurable).aestronglyMeasurable
      exact (hwm.mul hwm_log).sup (hwm.const_mul (-K))
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hbound : ∀ y, ENNReal.ofReal ‖W y‖ ≤
        ENNReal.ofReal (w y * Real.log (w y)) + ENNReal.ofReal (K * w y) := fun y ↦ by
      have habs : ‖W y‖ ≤ max (w y * Real.log (w y)) 0 + K * w y := by
        dsimp only [W, Real.norm_eq_abs]
        have hKw : 0 ≤ K * w y := mul_nonneg hK (hw0 y)
        by_cases ha : 0 ≤ w y * Real.log (w y)
        · have hmax : max (w y * Real.log (w y)) (-K * w y) = w y * Real.log (w y) :=
            max_eq_left (by linarith)
          rw [hmax, abs_of_nonneg ha, max_eq_left ha]
          linarith
        · rw [not_le] at ha
          have hle0 : max (w y * Real.log (w y)) (-K * w y) ≤ 0 := max_le ha.le (by linarith)
          have hge : -K * w y ≤ max (w y * Real.log (w y)) (-K * w y) := le_max_right _ _
          rw [abs_of_nonpos hle0, max_eq_right ha.le]
          linarith
      calc ENNReal.ofReal ‖W y‖
          ≤ ENNReal.ofReal (max (w y * Real.log (w y)) 0 + K * w y) := ENNReal.ofReal_le_ofReal habs
        _ = ENNReal.ofReal (max (w y * Real.log (w y)) 0) + ENNReal.ofReal (K * w y) :=
            ENNReal.ofReal_add (le_max_right _ _) (mul_nonneg hK (hw0 y))
        _ = ENNReal.ofReal (w y * Real.log (w y)) + ENNReal.ofReal (K * w y) := by
            congr 1; simp
    refine lt_of_le_of_lt (lintegral_mono hbound) ?_
    rw [lintegral_add_right' _ ((hw_int.const_mul K).aemeasurable.ennreal_ofReal)]
    exact ENNReal.add_lt_top.mpr ⟨hw_pos,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦ mul_nonneg hK (hw0 y))).mp
        (hw_int.const_mul K).hasFiniteIntegral⟩
  refine ⟨hW_int, ?_⟩
  set u₀ : ℝ := ∫ y, w y ∂ν
  have hu₀_nn : 0 ≤ u₀ := integral_nonneg hw0
  rcases eq_or_lt_of_le hu₀_nn with hu₀_zero | hu₀_pos
  · have hw_ae0 : w =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg hw0 hw_int).mp hu₀_zero.symm
    have hW_ae0 : W =ᵐ[ν] 0 := hw_ae0.mono fun y hy ↦ by simp [W, hy]
    rw [← hu₀_zero, integral_congr_ae hW_ae0]
    simp
  · by_cases hlog : -K ≤ Real.log u₀
    · have hmax_u₀ : max (u₀ * Real.log u₀) (-K * u₀) = u₀ * Real.log u₀ :=
        max_eq_left (by nlinarith)
      have hpt : ∀ y, (Real.log u₀ + 1) * w y - u₀ ≤ W y := fun y ↦ by
        rcases eq_or_lt_of_le (hw0 y) with hy0 | hypos
        · simp [W, ← hy0, hu₀_pos.le]
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hu₀_pos hypos)
          rw [Real.log_div hu₀_pos.ne' hypos.ne'] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 hypos.le
          have hdiv : w y * (u₀ / w y - 1) = u₀ - w y := by field_simp [hypos.ne']
          rw [hdiv] at hmul
          have hbase : (Real.log u₀ + 1) * w y - u₀ ≤ w y * Real.log (w y) := by linarith
          exact hbase.trans (le_max_left _ _)
      have hint_aff : Integrable (fun y ↦ (Real.log u₀ + 1) * w y - u₀) ν :=
        (hw_int.const_mul _).sub (integrable_const _)
      have hle := integral_mono hint_aff hW_int hpt
      rw [integral_sub (hw_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hle
      change (Real.log u₀ + 1) * u₀ - u₀ ≤ ∫ y, W y ∂ν at hle
      rw [hmax_u₀]
      linarith
    · rw [not_le] at hlog
      have hmax_u₀ : max (u₀ * Real.log u₀) (-K * u₀) = -K * u₀ :=
        max_eq_right (by nlinarith)
      have hpt : ∀ y, -K * w y ≤ W y := fun y ↦ le_max_right _ _
      have hle := integral_mono (hw_int.const_mul (-K)) hW_int hpt
      rw [integral_const_mul] at hle
      change -K * u₀ ≤ ∫ y, W y ∂ν at hle
      rwa [hmax_u₀]

/-- Boltzmann entropy decreases under convolution with any Borel probability measure $\nu$:
$\mathrm{Ent}_{\mathrm{vol}}(\mu \mathbin{\ast} \nu) \le \mathrm{Ent}_{\mathrm{vol}}(\mu)$. -/
theorem boltzmannEntropy_conv_le_left (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.boltzmannEntropy volume (μ ∗ ν) ≤ TauCeti.boltzmannEntropy volume μ := by
  by_cases hac : μ ≪ volume
  · by_cases htop : TauCeti.boltzmannEntropy volume μ = ⊤
    · rw [htop]; exact le_top
    set F : E → ℝ≥0∞ := μ.rnDeriv volume
    have hF_meas : Measurable F := Measure.measurable_rnDeriv μ volume
    have hF_lt_top : ∀ᵐ x ∂volume, F x < ⊤ := Measure.rnDeriv_lt_top μ volume
    set f₀ : E → ℝ := fun x ↦ (F x).toReal
    have hf₀_meas : Measurable f₀ := hF_meas.ennreal_toReal
    have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun _ ↦ ENNReal.toReal_nonneg
    have hF₀_ae : (fun x ↦ ENNReal.ofReal (f₀ x)) =ᵐ[volume] F :=
      hF_lt_top.mono fun x hx ↦ ENNReal.ofReal_toReal hx.ne
    have hμ_eq : volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) = μ := by
      rw [withDensity_congr_ae hF₀_ae, Measure.withDensity_rnDeriv_eq μ volume hac]
    set G : E → ℝ≥0∞ := fun z ↦ ∫⁻ y, ENNReal.ofReal (f₀ (z - y)) ∂ν
    have hG_meas : Measurable G :=
      ((hf₀_meas.ennreal_ofReal).comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    have hconv_eq : μ ∗ ν = volume.withDensity G := by
      rw [← hμ_eq]
      exact conv_withDensity_left hf₀_meas.ennreal_ofReal ν
    have hac_conv : μ ∗ ν ≪ volume := by
      rw [hconv_eq]; exact withDensity_absolutelyContinuous volume G
    have hG_lint : ∫⁻ z, G z = 1 := by
      have hprob : (volume.withDensity G) univ = 1 := by rw [← hconv_eq]; exact measure_univ
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    have hG_lt_top : ∀ᵐ z ∂volume, G z < ⊤ :=
      ae_lt_top hG_meas (by rw [hG_lint]; exact ENNReal.one_ne_top)
    set g : E → ℝ := fun z ↦ (G z).toReal
    have hg_meas : Measurable g := hG_meas.ennreal_toReal
    have hg_nn : ∀ z, 0 ≤ g z := fun _ ↦ ENNReal.toReal_nonneg
    have hrn_conv : (μ ∗ ν).rnDeriv volume =ᵐ[volume] G := by
      rw [hconv_eq]; exact Measure.rnDeriv_withDensity volume hG_meas
    have hg_ae : (fun z ↦ ((μ ∗ ν).rnDeriv volume z).toReal) =ᵐ[volume] g :=
      hrn_conv.mono fun z hz ↦ congrArg ENNReal.toReal hz
    have hpos_f₀_ne : (∫⁻ x, ENNReal.ofReal (f₀ x * Real.log (f₀ x))) ≠ ⊤ := fun h ↦
      htop (TauCeti.boltzmannEntropy_eq_top_iff.mpr fun _ ↦ h)
    have htonelli_pos : ∫⁻ z, (∫⁻ y, ENNReal.ofReal (f₀ (z - y) * Real.log (f₀ (z - y))) ∂ν) =
        ∫⁻ x, ENNReal.ofReal (f₀ x * Real.log (f₀ x)) := by
      have hm : Measurable fun p : E × E ↦
          ENNReal.ofReal (f₀ (p.1 - p.2) * Real.log (f₀ (p.1 - p.2))) :=
        ((hf₀_meas.mul hf₀_meas.log).ennreal_ofReal).comp (measurable_fst.sub measurable_snd)
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have htr : ∀ y : E, ∫⁻ z, ENNReal.ofReal (f₀ (z - y) * Real.log (f₀ (z - y))) =
          ∫⁻ x, ENNReal.ofReal (f₀ x * Real.log (f₀ x)) := fun y ↦
        lintegral_sub_right_eq_self
          (fun x ↦ ENNReal.ofReal (f₀ x * Real.log (f₀ x))) y
      simp_rw [htr, lintegral_const, measure_univ, mul_one]
    have hslice_pos_ae : ∀ᵐ z ∂volume,
        (∫⁻ y, ENNReal.ofReal (f₀ (z - y) * Real.log (f₀ (z - y))) ∂ν) < ⊤ := by
      refine ae_lt_top ?_ (htonelli_pos.trans_ne hpos_f₀_ne)
      exact (((hf₀_meas.mul hf₀_meas.log).ennreal_ofReal).comp
        (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    have hpos_pt : ∀ z, G z < ⊤ →
        ENNReal.ofReal (g z * Real.log (g z)) ≤
          ∫⁻ y, ENNReal.ofReal (f₀ (z - y) * Real.log (f₀ (z - y))) ∂ν := fun z hGz ↦ by
      by_cases hg1 : g z ≤ 1
      · have hnp : g z * Real.log (g z) ≤ 0 := by
          rcases eq_or_lt_of_le (hg_nn z) with hz0 | hzpos
          · simp [← hz0]
          · exact mul_nonpos_of_nonneg_of_nonpos hzpos.le (Real.log_nonpos hzpos.le hg1)
        simp [ENNReal.ofReal_of_nonpos hnp]
      · rw [not_le] at hg1
        have hGz_eq : G z = ENNReal.ofReal (g z) := (ENNReal.ofReal_toReal hGz.ne).symm
        have hlog1 : 0 ≤ Real.log (g z) + 1 := by linarith [Real.log_pos hg1]
        have htan : ∀ y, ENNReal.ofReal ((Real.log (g z) + 1) * f₀ (z - y)) ≤
            ENNReal.ofReal (f₀ (z - y) * Real.log (f₀ (z - y))) + ENNReal.ofReal (g z) :=
            fun y ↦ by
          have h1 := mul_log_posPart_tangent hg1 (hf₀_nn (z - y))
          calc ENNReal.ofReal ((Real.log (g z) + 1) * f₀ (z - y))
              ≤ ENNReal.ofReal (max (f₀ (z - y) * Real.log (f₀ (z - y))) 0 + g z) :=
                ENNReal.ofReal_le_ofReal h1
            _ = ENNReal.ofReal (max (f₀ (z - y) * Real.log (f₀ (z - y))) 0) +
                  ENNReal.ofReal (g z) :=
                ENNReal.ofReal_add (le_max_right _ _) (hg_nn z)
            _ = ENNReal.ofReal (f₀ (z - y) * Real.log (f₀ (z - y))) + ENNReal.ofReal (g z) := by
                congr 1; simp
        have hlint_tan := lintegral_mono (μ := ν) htan
        have hlhs : ∫⁻ y, ENNReal.ofReal ((Real.log (g z) + 1) * f₀ (z - y)) ∂ν =
            ENNReal.ofReal (g z * Real.log (g z)) + ENNReal.ofReal (g z) := by
          have hmul_eq : (fun y ↦ ENNReal.ofReal ((Real.log (g z) + 1) * f₀ (z - y))) =
              fun y ↦ ENNReal.ofReal (Real.log (g z) + 1) * ENNReal.ofReal (f₀ (z - y)) :=
            funext fun y ↦ ENNReal.ofReal_mul hlog1
          have hm_f₀z : Measurable fun y : E ↦ ENNReal.ofReal (f₀ (z - y)) :=
            (hf₀_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
          rw [hmul_eq, lintegral_const_mul _ hm_f₀z]
          change ENNReal.ofReal (Real.log (g z) + 1) * G z = _
          rw [hGz_eq, ← ENNReal.ofReal_mul hlog1,
            ← ENNReal.ofReal_add (mul_nonneg (hg_nn z) (Real.log_pos hg1).le) (hg_nn z)]
          congr 1; ring
        rw [hlhs, lintegral_add_right _ measurable_const, lintegral_const, measure_univ,
          mul_one] at hlint_tan
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hlint_tan
    have hpos_g_le : (∫⁻ z, ENNReal.ofReal (g z * Real.log (g z))) ≤
        ∫⁻ x, ENNReal.ofReal (f₀ x * Real.log (f₀ x)) := by
      calc ∫⁻ z, ENNReal.ofReal (g z * Real.log (g z))
          ≤ ∫⁻ z, ∫⁻ y, ENNReal.ofReal (f₀ (z - y) * Real.log (f₀ (z - y))) ∂ν :=
            lintegral_mono_ae (hG_lt_top.mono hpos_pt)
        _ = ∫⁻ x, ENNReal.ofReal (f₀ x * Real.log (f₀ x)) := htonelli_pos
    have hpos_g_ne : (∫⁻ z, ENNReal.ofReal (g z * Real.log (g z))) ≠ ⊤ :=
      ne_top_of_le_ne_top hpos_f₀_ne hpos_g_le
    have hK_bound : ∀ K : ℕ,
        (∫⁻ z, ENNReal.ofReal (g z * Real.log (g z))) +
          (∫⁻ x, ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x))) ≤
        (∫⁻ x, ENNReal.ofReal (f₀ x * Real.log (f₀ x))) +
          (∫⁻ z, ENNReal.ofReal (-(g z * Real.log (g z)))) := fun K ↦ by
      have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hdecomp : ∀ u : ℝ, 0 ≤ u →
          max (u * Real.log u) (-(K : ℝ) * u) =
            max (u * Real.log u) 0 - min (max (-(u * Real.log u)) 0) ((K : ℝ) * u) := fun u hu ↦ by
        have hKu : 0 ≤ (K : ℝ) * u := mul_nonneg hK_nn hu
        by_cases h1 : 0 ≤ u * Real.log u
        · rw [max_eq_left (by linarith : -(K : ℝ) * u ≤ u * Real.log u), max_eq_left h1,
            max_eq_right (neg_nonpos.mpr h1), min_eq_left hKu, sub_zero]
        · rw [not_le] at h1
          rw [max_eq_right h1.le, zero_sub, max_eq_left (neg_nonneg.mpr h1.le)]
          rcases le_total (u * Real.log u) (-(K : ℝ) * u) with h2 | h2
          · rw [max_eq_right h2, min_eq_right (by linarith)]; ring
          · rw [max_eq_left h2, min_eq_left (by linarith)]; ring
      have hae_z : ∀ᵐ z ∂volume,
          ENNReal.ofReal (g z * Real.log (g z)) +
            (∫⁻ y, ENNReal.ofReal
              (min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0) ((K : ℝ) * f₀ (z - y))) ∂ν) ≤
          (∫⁻ y, ENNReal.ofReal (f₀ (z - y) * Real.log (f₀ (z - y))) ∂ν) +
            ENNReal.ofReal (-(g z * Real.log (g z))) := by
        filter_upwards [hG_lt_top, hslice_pos_ae] with z hGz hpos_z
        have hw_int : Integrable (fun y ↦ f₀ (z - y)) ν := by
          refine ⟨(hf₀_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦ hf₀_nn (z - y))]
          exact hGz
        have hg_int_eq : ∫ y, f₀ (z - y) ∂ν = g z := by
          dsimp only [g, G]
          rw [← ofReal_integral_eq_lintegral_ofReal hw_int
            (Eventually.of_forall fun y ↦ hf₀_nn (z - y)),
            ENNReal.toReal_ofReal (integral_nonneg fun y ↦ hf₀_nn (z - y))]
        obtain ⟨hW_int, hjens⟩ := truncated_mul_log_jensen hK_nn (fun y ↦ hf₀_nn (z - y))
          hw_int hpos_z
        rw [hg_int_eq] at hjens
        have hpos_int : Integrable (fun y ↦ max (f₀ (z - y) * Real.log (f₀ (z - y))) 0) ν := by
          refine ⟨((hf₀_meas.mul hf₀_meas.log).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable.sup
            aestronglyMeasurable_const, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦
            le_max_right (f₀ (z - y) * Real.log (f₀ (z - y))) (0 : ℝ))]
          simpa using hpos_z
        have hneg_int : Integrable (fun y ↦
            min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0) ((K : ℝ) * f₀ (z - y))) ν := by
          have hsub : (fun y ↦
              min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0) ((K : ℝ) * f₀ (z - y))) =
              fun y ↦ max (f₀ (z - y) * Real.log (f₀ (z - y))) 0 -
                max (f₀ (z - y) * Real.log (f₀ (z - y))) (-(K : ℝ) * f₀ (z - y)) := by
            ext y; linarith [hdecomp (f₀ (z - y)) (hf₀_nn (z - y))]
          rw [hsub]; exact hpos_int.sub hW_int
        have hint_split : ∫ y, max (f₀ (z - y) * Real.log (f₀ (z - y))) (-(K : ℝ) * f₀ (z - y)) ∂ν =
            (∫ y, max (f₀ (z - y) * Real.log (f₀ (z - y))) 0 ∂ν) -
              ∫ y, min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0)
                ((K : ℝ) * f₀ (z - y)) ∂ν := by
          have hfun : (fun y ↦ max (f₀ (z - y) * Real.log (f₀ (z - y))) (-(K : ℝ) * f₀ (z - y))) =
              fun y ↦ max (f₀ (z - y) * Real.log (f₀ (z - y))) 0 -
                min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0) ((K : ℝ) * f₀ (z - y)) :=
            funext fun y ↦ hdecomp (f₀ (z - y)) (hf₀_nn (z - y))
          rw [hfun, integral_sub hpos_int hneg_int]
        rw [hdecomp (g z) (hg_nn z), hint_split] at hjens
        have hmin_le : min (max (-(g z * Real.log (g z))) 0) ((K : ℝ) * g z) ≤
            max (-(g z * Real.log (g z))) 0 := min_le_left _ _
        have hreal_ineq : max (g z * Real.log (g z)) 0 +
            ∫ y, min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0) ((K : ℝ) * f₀ (z - y)) ∂ν ≤
            (∫ y, max (f₀ (z - y) * Real.log (f₀ (z - y))) 0 ∂ν) +
              max (-(g z * Real.log (g z))) 0 := by linarith
        have h1_nn : 0 ≤ ∫ y,
            min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0) ((K : ℝ) * f₀ (z - y)) ∂ν :=
          integral_nonneg fun y ↦ le_min (le_max_right _ _) (mul_nonneg hK_nn (hf₀_nn _))
        have h2_nn : 0 ≤ ∫ y, max (f₀ (z - y) * Real.log (f₀ (z - y))) 0 ∂ν :=
          integral_nonneg fun _ ↦ le_max_right _ _
        have hof := ENNReal.ofReal_le_ofReal hreal_ineq
        rw [ENNReal.ofReal_add (le_max_right _ _) h1_nn,
          ENNReal.ofReal_add h2_nn (le_max_right _ _),
          ofReal_integral_eq_lintegral_ofReal hneg_int
            (Eventually.of_forall fun y ↦ le_min (le_max_right _ _) (mul_nonneg hK_nn (hf₀_nn _))),
          ofReal_integral_eq_lintegral_ofReal hpos_int
            (Eventually.of_forall fun _ ↦ le_max_right _ _)] at hof
        simpa using hof
      have hlint_z := lintegral_mono_ae hae_z
      have hm_neg_K : Measurable fun x : E ↦
          ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x)) :=
        (((hf₀_meas.mul hf₀_meas.log).neg.max measurable_const).min
          (measurable_const.mul hf₀_meas)).ennreal_ofReal
      have hm_neg_K_prod : Measurable fun p : E × E ↦
          ENNReal.ofReal (min (max (-(f₀ (p.1 - p.2) * Real.log (f₀ (p.1 - p.2)))) 0)
            ((K : ℝ) * f₀ (p.1 - p.2))) :=
        hm_neg_K.comp (measurable_fst.sub measurable_snd)
      have htonelli_K : ∫⁻ z, (∫⁻ y, ENNReal.ofReal
            (min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0) ((K : ℝ) * f₀ (z - y))) ∂ν) =
          ∫⁻ x, ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x)) := by
        rw [lintegral_lintegral_swap hm_neg_K_prod.aemeasurable]
        have htr : ∀ y : E, ∫⁻ z, ENNReal.ofReal
              (min (max (-(f₀ (z - y) * Real.log (f₀ (z - y)))) 0) ((K : ℝ) * f₀ (z - y))) =
            ∫⁻ x, ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x)) :=
          fun y ↦ lintegral_sub_right_eq_self
            (fun x : E ↦
              ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x))) y
        simp_rw [htr, lintegral_const, measure_univ, mul_one]
      have hgp_meas : Measurable fun z : E ↦ ENNReal.ofReal (g z * Real.log (g z)) :=
        (hg_meas.mul hg_meas.log).ennreal_ofReal
      have hgn_meas : Measurable fun z : E ↦ ENNReal.ofReal (-(g z * Real.log (g z))) :=
        (hg_meas.mul hg_meas.log).neg.ennreal_ofReal
      rw [lintegral_add_left hgp_meas, lintegral_add_right _ hgn_meas,
        htonelli_K, htonelli_pos] at hlint_z
      exact hlint_z
    have hmono_K : Monotone fun K : ℕ ↦ fun x : E ↦
        ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x)) := by
      intro K₁ K₂ hle x
      refine ENNReal.ofReal_le_ofReal (min_le_min_left _ ?_)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (hf₀_nn x)
    have hsup_K : ∀ x : E,
        (⨆ K : ℕ, ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x))) =
          ENNReal.ofReal (-(f₀ x * Real.log (f₀ x))) := fun x ↦ by
      rcases eq_or_lt_of_le (hf₀_nn x) with hx0 | hxpos
      · simp [← hx0]
      · refine le_antisymm (iSup_le fun K ↦ ?_) ?_
        · calc ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x))
              ≤ ENNReal.ofReal (max (-(f₀ x * Real.log (f₀ x))) 0) :=
                ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ = ENNReal.ofReal (-(f₀ x * Real.log (f₀ x))) := by simp
        · obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max (-(f₀ x * Real.log (f₀ x))) 0 / f₀ x)
          have hmul_le : max (-(f₀ x * Real.log (f₀ x))) 0 ≤ (K₀ : ℝ) * f₀ x :=
            (div_le_iff₀ hxpos).mp hK₀
          refine le_iSup_of_le K₀ ?_
          rw [min_eq_left hmul_le]
          simp
    have hmK : ∀ K : ℕ, Measurable fun x : E ↦
        ENNReal.ofReal (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x)) :=
      fun K ↦ (((hf₀_meas.mul hf₀_meas.log).neg.max measurable_const).min
        (measurable_const.mul hf₀_meas)).ennreal_ofReal
    have hiSup_lint : (∫⁻ x, ENNReal.ofReal (-(f₀ x * Real.log (f₀ x)))) =
        ⨆ K : ℕ, ∫⁻ x, ENNReal.ofReal
          (min (max (-(f₀ x * Real.log (f₀ x))) 0) ((K : ℝ) * f₀ x)) := by
      rw [← lintegral_iSup hmK hmono_K]
      exact lintegral_congr fun x ↦ (hsup_K x).symm
    have hfull_bound : (∫⁻ z, ENNReal.ofReal (g z * Real.log (g z))) +
          (∫⁻ x, ENNReal.ofReal (-(f₀ x * Real.log (f₀ x)))) ≤
        (∫⁻ x, ENNReal.ofReal (f₀ x * Real.log (f₀ x))) +
          (∫⁻ z, ENNReal.ofReal (-(g z * Real.log (g z)))) := by
      rw [hiSup_lint, ENNReal.add_iSup]
      exact iSup_le hK_bound
    have hpot_g : TauCeti.potentialEnergy
        (fun x ↦ ((μ ∗ ν).rnDeriv volume x).toReal * Real.log ((μ ∗ ν).rnDeriv volume x).toReal)
        volume = TauCeti.potentialEnergy (fun z ↦ g z * Real.log (g z)) volume :=
      TauCeti.potentialEnergy_congr_ae (hg_ae.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_conv,
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac, hpot_g,
      TauCeti.potentialEnergy_of_lintegral_ne_top hpos_g_ne,
      TauCeti.potentialEnergy_of_lintegral_ne_top hpos_f₀_ne]
    set A := ∫⁻ z, ENNReal.ofReal (g z * Real.log (g z))
    set B := ∫⁻ z, ENNReal.ofReal (-(g z * Real.log (g z)))
    set C := ∫⁻ x, ENNReal.ofReal (f₀ x * Real.log (f₀ x))
    set D := ∫⁻ x, ENNReal.ofReal (-(f₀ x * Real.log (f₀ x)))
    by_cases hB : B = ⊤
    · simp [hB, EReal.coe_ennreal_top, EReal.sub_top]
    · by_cases hD : D = ⊤
      · have hAD : A + D = ⊤ := by simp [hD]
        rw [hAD, top_le_iff] at hfull_bound
        exact absurd ((ENNReal.add_eq_top.mp hfull_bound).resolve_left hpos_f₀_ne) hB
      · have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpos_f₀_ne, hB⟩) hfull_bound
        rw [ENNReal.toReal_add hpos_g_ne hD, ENNReal.toReal_add hpos_f₀_ne hB] at hreal
        rw [← EReal.coe_ennreal_toReal hpos_g_ne, ← EReal.coe_ennreal_toReal hB,
          ← EReal.coe_ennreal_toReal hpos_f₀_ne, ← EReal.coe_ennreal_toReal hD,
          ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
  · rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]
    exact le_top

/-- **Right convolution monotonicity of extended differential Rényi entropy**: for every
$\alpha \in \{0\} \cup [1, \infty]$ and all Borel probability measures $\mu, \nu$ on $E$,
$h_\alpha(\mu) \le h_\alpha(\mu \mathbin{\ast} \nu)$. -/
theorem diffRenyiEntropyMeasure_le_conv_right {α : ℝ≥0∞} (hα : α = 0 ∨ 1 ≤ α)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyMeasure α μ ≤ diffRenyiEntropyMeasure α (μ ∗ ν) := by
  by_cases hac : μ ≪ volume
  · set F : E → ℝ≥0∞ := μ.rnDeriv volume
    have hF_meas : Measurable F := Measure.measurable_rnDeriv μ volume
    set G : E → ℝ≥0∞ := fun z ↦ ∫⁻ y, F (z - y) ∂ν
    have hG_meas : Measurable G :=
      (hF_meas.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
    have hconv_eq : μ ∗ ν = volume.withDensity G := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
      exact conv_withDensity_left hF_meas ν
    have hac_conv : μ ∗ ν ≪ volume := by
      rw [hconv_eq]; exact withDensity_absolutelyContinuous volume G
    have hrn_conv : (μ ∗ ν).rnDeriv volume =ᵐ[volume] G := by
      rw [hconv_eq]; exact Measure.rnDeriv_withDensity volume hG_meas
    rcases hα with rfl | h1_le
    · rw [diffRenyiEntropyMeasure_of_ac 0 hac, diffRenyiEntropyMeasure_of_ac 0 hac_conv]
      simp only [↓reduceIte]
      have hset_eq : volume {z : E | 0 < (μ ∗ ν).rnDeriv volume z} = volume {z : E | 0 < G z} := by
        refine measure_congr (hrn_conv.mono fun z hz ↦ ?_)
        change (0 < (μ ∗ ν).rnDeriv volume z) ↔ (0 < G z)
        rw [hz]
      rw [hset_eq]
      refine ENNReal.log_monotone ?_
      set S : Set E := {z : E | 0 < G z}
      have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hG_meas
      have hSc_zero : ∫⁻ z, Sᶜ.indicator 1 z * G z = 0 := by
        refine (lintegral_eq_zero_iff (measurable_const.indicator hS_meas.compl |>.mul hG_meas)).mpr
          (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ S
        · simp [hz]
        · have hGz0 : G z = 0 := le_antisymm (not_lt.mp hz) zero_le
          simp [hGz0]
      have htonelli : ∫⁻ z, Sᶜ.indicator 1 z * G z =
          ∫⁻ y, (∫⁻ x, Sᶜ.indicator 1 (x + y) * F x) ∂ν := by
        have hpull : ∀ z : E, Sᶜ.indicator 1 z * G z =
            ∫⁻ y, Sᶜ.indicator 1 z * F (z - y) ∂ν := fun z ↦
          (lintegral_const_mul _ (hF_meas.comp (measurable_const.sub measurable_id))).symm
        simp_rw [hpull]
        have hm : Measurable fun p : E × E ↦ Sᶜ.indicator 1 p.1 * F (p.1 - p.2) :=
          ((measurable_const.indicator hS_meas.compl).comp measurable_fst).mul
            (hF_meas.comp (measurable_fst.sub measurable_snd))
        rw [lintegral_lintegral_swap hm.aemeasurable]
        congr 1; ext y
        rw [← lintegral_add_right_eq_self (fun z ↦ Sᶜ.indicator 1 z * F (z - y)) y]
        congr 1; ext x; simp [mul_comm]
      rw [htonelli] at hSc_zero
      have hae_ν : ∀ᵐ y ∂ν, (∫⁻ x, Sᶜ.indicator 1 (x + y) * F x) = 0 :=
        (lintegral_eq_zero_iff
          (((measurable_const.indicator hS_meas.compl).comp
            (measurable_fst.add measurable_snd)).mul
            (hF_meas.comp measurable_fst)).lintegral_prod_left').mp hSc_zero
      obtain ⟨y₀, hy₀⟩ := hae_ν.exists
      have hae_x : ∀ᵐ x ∂volume, Sᶜ.indicator (1 : E → ℝ≥0∞) (x + y₀) * F x = 0 :=
        (lintegral_eq_zero_iff
          (((measurable_const.indicator hS_meas.compl).comp
            (measurable_id.add measurable_const)).mul hF_meas)).mp hy₀
      have hsub : ({x : E | 0 < F x} : Set E) ≤ᵐ[volume] (· + y₀) ⁻¹' S := by
        filter_upwards [hae_x] with x hx hxF
        change 0 < F x at hxF
        by_contra hxS
        have hxSc : x + y₀ ∈ Sᶜ := hxS
        rw [indicator_of_mem hxSc, Pi.one_apply, one_mul] at hx
        exact hxF.ne' hx
      calc volume {x : E | 0 < F x}
          ≤ volume ((· + y₀) ⁻¹' S) := measure_mono_ae hsub
        _ = volume S := measure_preimage_add_right volume y₀ S
    · rcases eq_or_lt_of_le h1_le with rfl | h1_lt
      · rw [diffRenyiEntropyMeasure_of_ac 1 hac, diffRenyiEntropyMeasure_of_ac 1 hac_conv]
        simp only [one_ne_zero, ↓reduceIte]
        exact EReal.neg_le_neg_iff.mpr (boltzmannEntropy_conv_le_left μ ν)
      · by_cases htop : α = ⊤
        · subst htop
          rw [diffRenyiEntropyMeasure_of_ac ⊤ hac, diffRenyiEntropyMeasure_of_ac ⊤ hac_conv]
          simp only [ENNReal.top_ne_zero, ENNReal.top_ne_one, ↓reduceIte]
          rw [essSup_congr_ae hrn_conv]
          refine EReal.neg_le_neg_iff.mpr (ENNReal.log_monotone ?_)
          set M : ℝ≥0∞ := essSup F volume
          have hB_null : volume {x : E | M < F x} = 0 := meas_essSup_lt
          have hm_le : MeasurableSet {p : E × E | F (p.1 - p.2) ≤ M} :=
            measurableSet_le (hF_meas.comp (measurable_fst.sub measurable_snd)) measurable_const
          have hae_swap : ∀ᵐ y ∂ν, ∀ᵐ z ∂volume, F (z - y) ≤ M :=
            Eventually.of_forall fun y ↦ by
              rw [ae_iff]
              have hpre : {z : E | ¬ F (z - y) ≤ M} = (· + (-y)) ⁻¹' {x : E | M < F x} := by
                ext z; simp [not_le, sub_eq_add_neg]
              rw [hpre, measure_preimage_add_right volume (-y) {x : E | M < F x}, hB_null]
          have hae_z : ∀ᵐ z ∂volume, ∀ᵐ y ∂ν, F (z - y) ≤ M :=
            (Measure.ae_ae_comm hm_le).mpr hae_swap
          refine essSup_le_of_ae_le M (hae_z.mono fun z hz ↦ ?_)
          calc G z = ∫⁻ y, F (z - y) ∂ν := rfl
            _ ≤ ∫⁻ _, M ∂ν := lintegral_mono_ae hz
            _ = M := by rw [lintegral_const, measure_univ, mul_one]
        · have h0 : α ≠ 0 := (zero_lt_one.trans h1_lt).ne'
          have h1 : α ≠ 1 := h1_lt.ne'
          rw [diffRenyiEntropyMeasure_of_ac α hac, diffRenyiEntropyMeasure_of_ac α hac_conv]
          simp only [h0, h1, htop, ↓reduceIte]
          set a : ℝ := α.toReal
          have ha_gt1 : 1 < a := by
            rw [← ENNReal.toReal_one]
            exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1_lt
          have ha_pos : 0 < a := zero_lt_one.trans ha_gt1
          have hinv_np : (1 - a)⁻¹ ≤ 0 := inv_nonpos.mpr (by linarith)
          have hlint_eq : (∫⁻ z, ((μ ∗ ν).rnDeriv volume z) ^ a) = ∫⁻ z, G z ^ a :=
            lintegral_congr_ae (hrn_conv.mono fun z hz ↦ by dsimp only; rw [hz])
          rw [hlint_eq]
          refine ereal_coe_mul_mono_of_nonpos hinv_np (ENNReal.log_monotone ?_)
          set a' : ℝ := a / (a - 1)
          have hconj : a.HolderConjugate a' := Real.holderConjugate_iff.mpr ⟨ha_gt1, by
            dsimp only [a']; field_simp [(sub_pos.mpr ha_gt1).ne', ha_pos.ne']; ring⟩
          have hpt : ∀ z : E, G z ^ a ≤ ∫⁻ y, F (z - y) ^ a ∂ν := fun z ↦ by
            have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
              (hF_meas.comp (measurable_const.sub measurable_id)).aemeasurable
              aemeasurable_const (f := fun y ↦ F (z - y)) (g := fun _ ↦ (1 : ℝ≥0∞))
            simp only [mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hhold
            have hG_le : G z ≤ (∫⁻ y, F (z - y) ^ a ∂ν) ^ (1 / a) := by simpa using hhold
            calc G z ^ a
                ≤ ((∫⁻ y, F (z - y) ^ a ∂ν) ^ (1 / a)) ^ a :=
                  ENNReal.rpow_le_rpow hG_le ha_pos.le
              _ = ∫⁻ y, F (z - y) ^ a ∂ν := by
                  rw [← ENNReal.rpow_mul, one_div_mul_cancel ha_pos.ne', ENNReal.rpow_one]
          calc ∫⁻ z, G z ^ a
              ≤ ∫⁻ z, ∫⁻ y, F (z - y) ^ a ∂ν := lintegral_mono hpt
            _ = ∫⁻ y, (∫⁻ z, F (z - y) ^ a) ∂ν := by
                have hm_pow_prod : Measurable fun p : E × E ↦ F (p.1 - p.2) ^ a :=
                  (hF_meas.pow_const a).comp (measurable_fst.sub measurable_snd)
                rw [lintegral_lintegral_swap hm_pow_prod.aemeasurable]
            _ = ∫⁻ _, (∫⁻ x, F x ^ a) ∂ν := by
                congr 1; ext y
                exact lintegral_sub_right_eq_self (fun x ↦ F x ^ a) y
            _ = ∫⁻ x, F x ^ a := by rw [lintegral_const, measure_univ, mul_one]
  · rw [diffRenyiEntropyMeasure_of_not_ac α hac]
    exact bot_le

/-- **Left convolution monotonicity of extended differential Rényi entropy**: for every
$\alpha \in \{0\} \cup [1, \infty]$ and all Borel probability measures $\mu, \nu$ on $E$,
$h_\alpha(\nu) \le h_\alpha(\mu \mathbin{\ast} \nu)$. -/
theorem diffRenyiEntropyMeasure_le_conv_left {α : ℝ≥0∞} (hα : α = 0 ∨ 1 ≤ α)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyMeasure α ν ≤ diffRenyiEntropyMeasure α (μ ∗ ν) := by
  rw [Measure.conv_comm μ ν]
  exact diffRenyiEntropyMeasure_le_conv_right hα ν μ

/-- **Right convolution monotonicity of variance-homogeneous Rényi entropy power**: for every
$\alpha \in \{0\} \cup [1, \infty]$ and all Borel probability measures $\mu, \nu$ on $E$,
$N_\alpha(\mu) \le N_\alpha(\mu \mathbin{\ast} \nu)$. -/
theorem diffRenyiEntropyPowerMeasure_le_conv_right {α : ℝ≥0∞} (hα : α = 0 ∨ 1 ≤ α)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyPowerMeasure α μ ≤ diffRenyiEntropyPowerMeasure α (μ ∗ ν) := by
  rw [diffRenyiEntropyPowerMeasure_def, diffRenyiEntropyPowerMeasure_def]
  split_ifs with hd
  · exact le_rfl
  · exact EReal.exp_monotone (ereal_coe_mul_mono_of_nonneg (by positivity)
      (diffRenyiEntropyMeasure_le_conv_right hα μ ν))

/-- **Left convolution monotonicity of variance-homogeneous Rényi entropy power**: for every
$\alpha \in \{0\} \cup [1, \infty]$ and all Borel probability measures $\mu, \nu$ on $E$,
$N_\alpha(\nu) \le N_\alpha(\mu \mathbin{\ast} \nu)$. -/
theorem diffRenyiEntropyPowerMeasure_le_conv_left {α : ℝ≥0∞} (hα : α = 0 ∨ 1 ≤ α)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    diffRenyiEntropyPowerMeasure α ν ≤ diffRenyiEntropyPowerMeasure α (μ ∗ ν) := by
  rw [Measure.conv_comm μ ν]
  exact diffRenyiEntropyPowerMeasure_le_conv_right hα ν μ

/-- **Single-summand lower bound for finite-family convolution**: for any finite family of Borel
probability measures $(\mu_i)_{i \in \iota}$, any $i_0 \in \iota$, and any
$\alpha \in \{0\} \cup [1, \infty]$,
$N_\alpha(\mu_{i_0}) \le N_\alpha(\mathrm{piMeasureConv}\,\mu)$. -/
theorem diffRenyiEntropyPowerMeasure_le_piMeasureConv {ι : Type*} [Fintype ι]
    {α : ℝ≥0∞} (hα : α = 0 ∨ 1 ≤ α) {μ : ι → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
    (i₀ : ι) :
    diffRenyiEntropyPowerMeasure α (μ i₀) ≤
      diffRenyiEntropyPowerMeasure α (piMeasureConv μ) := by
  classical
  rw [piMeasureConv_eq_conv_compl i₀]
  exact diffRenyiEntropyPowerMeasure_le_conv_right hα _ _

end ConvolutionMonotonicity

end InformationTheory
