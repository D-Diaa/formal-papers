module

public import PaperLib.InformationTheory.RateDistortion.Duality

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Rate-Distortion Coding Theorem and Joint Source-Channel Separation

Discrete channel composition and mutual-information data-processing inequalities along Markov
chains $X \to Y \to Z$, source block codes and per-letter block distortion, the finite-block
rate-distortion converse $m\, R_2(p, d, D(\mathcal{C})) \le \log_2 M$, Cover–Thomas achievability
via random coding and Chebyshev concentration (both `Filter.atTop` and existential forms), joint
source-channel separation (converse and rate-ratio achievability), and concrete `Bool` witnesses.

## Main declarations

- `compChannel`, `compChannel_def`, `compChannel_apply`, `compChannel_apply_fintype`,
  `toReal_compChannel_apply`, `channelOutputPMF_compChannel`,
  `channelMutualInfo_compChannel_le_left`, `channelMutualInfo_compChannel_le_right`.
- `blockDistortion`, `blockDistortion_def`, `blockDistortion_nonneg`, `blockDistortion_le_of_le`,
  `blockDistortion_le_const`, `blockDistortion_le_const_of_pos`, `SourceBlockCode`,
  `SourceBlockCode.reconstruct`, `SourceBlockCode.reconstruct_def`,
  `SourceBlockCode.reconstruct_apply`, `expectedBlockDistortion`, `expectedBlockDistortion_def`,
  `expectedBlockDistortion_nonneg`, `expectedBlockDistortion_le_const`,
  `expectedBlockDistortion_eq_expectedDistortion`.
- `rdFeasibleChannels_expectedDistortion_block_nonempty`,
  `mul_erateDistortion_le_channelMutualInfo_block`, `SourceBlockCode.mul_erateDistortion_le_logb`.
- `eventually_exists_sourceBlockCode_expectedBlockDistortion_le`,
  `exists_sourceBlockCode_expectedBlockDistortion_le`.
- `JointSourceChannelCode`, `jscExpectedDistortion`, `jscExpectedDistortion_def`,
  `jscExpectedDistortion_eq_expectedDistortion`, `jscExpectedDistortion_comp_le`,
  `JointSourceChannelCode.mul_erateDistortion_le_mul_infoCapacity`,
  `exists_jointSourceChannelCode_expectedBlockDistortion_le_of_div_lt`,
  `exists_jointSourceChannelCode_expectedBlockDistortion_le`.
- `exists_bool_jointSourceChannelCode_bsc_achievable`,
  `not_exists_bool_rateOne_jointSourceChannelCode_bsc_quarter`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Discrete channel composition and mutual-information data processing -/

section ChannelCompositionAndDPI

variable {X Y Z : Type*}

/-- Sequential composition `W₂ ∘_ch W₁` of discrete channels `W₁ : DiscreteChannel X Y` and
`W₂ : DiscreteChannel Y Z`, defined by `(compChannel W₂ W₁) x = (W₁ x).bind W₂`. -/
def compChannel (W₂ : DiscreteChannel Y Z) (W₁ : DiscreteChannel X Y) :
    DiscreteChannel X Z :=
  fun x ↦ (W₁ x).bind W₂

/-- Definitional unfolding of `compChannel`. -/
lemma compChannel_def (W₂ : DiscreteChannel Y Z) (W₁ : DiscreteChannel X Y) :
    compChannel W₂ W₁ = fun x ↦ (W₁ x).bind W₂ := by rfl

/-- Pointwise output PMF evaluation of `compChannel W₂ W₁` at input `x`. -/
@[simp, grind =]
theorem compChannel_apply (W₂ : DiscreteChannel Y Z) (W₁ : DiscreteChannel X Y) (x : X) :
    compChannel W₂ W₁ x = (W₁ x).bind W₂ := by rfl

/-- On a finite intermediate alphabet `Y`, `compChannel W₂ W₁ x z` equals the finite sum
`∑ y : Y, W₁ x y * W₂ y z`. -/
theorem compChannel_apply_fintype [Fintype Y] (W₂ : DiscreteChannel Y Z)
    (W₁ : DiscreteChannel X Y) (x : X) (z : Z) :
    compChannel W₂ W₁ x z = ∑ y : Y, W₁ x y * W₂ y z := by
  rw [compChannel_apply, PMF.bind_apply, tsum_fintype]

/-- Real-valued transition probability of `compChannel W₂ W₁` on a finite intermediate
alphabet `Y`. -/
theorem toReal_compChannel_apply [Fintype Y] (W₂ : DiscreteChannel Y Z)
    (W₁ : DiscreteChannel X Y) (x : X) (z : Z) :
    (compChannel W₂ W₁ x z).toReal = ∑ y : Y, (W₁ x y).toReal * (W₂ y z).toReal := by
  rw [compChannel_apply_fintype,
    ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top ((W₁ x).apply_ne_top y) ((W₂ y).apply_ne_top z)]
  exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul

/-- Output law of `compChannel W₂ W₁` under input `p` coincides with feeding `channelOutputPMF p W₁`
into `W₂`. -/
theorem channelOutputPMF_compChannel (p : PMF X) (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) :
    channelOutputPMF p (compChannel W₂ W₁) = channelOutputPMF (channelOutputPMF p W₁) W₂ := by
  rw [channelOutputPMF_def, channelOutputPMF_def, channelOutputPMF_def, compChannel_def,
    PMF.bind_bind]

private def markovTriplePMF (p : PMF X) (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) : PMF (X × Y × Z) :=
  p.bind fun x ↦ (W₁ x).bind fun y ↦ (W₂ y).map fun z ↦ (x, y, z)

private lemma markovTriplePMF_apply (p : PMF X) (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) (x : X) (y : Y) (z : Z) :
    markovTriplePMF p W₁ W₂ (x, y, z) = p x * W₁ x y * W₂ y z := by
  classical
  rw [markovTriplePMF, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.bind_apply, tsum_eq_single y]
    · rw [PMF.map_apply, tsum_eq_single z]
      · simp [mul_assoc]
      · intro z' hz'; simp [hz'.symm]
    · intro y' hy'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hy'.symm], mul_zero]
  · intro x' hx'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun y' ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hx'.symm], mul_zero], mul_zero]

private lemma markovTriple_map_xy (p : PMF X) (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) :
    (markovTriplePMF p W₁ W₂).map (fun ω ↦ (ω.1, ω.2.1)) = channelJointPMF p W₁ := by
  rw [markovTriplePMF, PMF.map_bind, channelJointPMF_def]
  congr 1; funext x; rw [PMF.map_bind]; congr 1; funext y; rw [PMF.map_comp]
  change (W₂ y).map (Function.const Z (x, y)) = PMF.pure (x, y); exact PMF.map_const _ _

private lemma markovTriple_map_xz (p : PMF X) (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) :
    (markovTriplePMF p W₁ W₂).map (fun ω ↦ (ω.1, ω.2.2)) =
      channelJointPMF p (compChannel W₂ W₁) := by
  rw [markovTriplePMF, PMF.map_bind, channelJointPMF_def]
  congr 1; funext x; rw [compChannel_apply, PMF.map_bind, PMF.map_bind]
  congr 1; funext y; rw [PMF.map_comp]; rfl

private lemma markovTriple_map_yz (p : PMF X) (W₁ : DiscreteChannel X Y)
    (W₂ : DiscreteChannel Y Z) :
    (markovTriplePMF p W₁ W₂).map (fun ω ↦ (ω.2.1, ω.2.2)) =
      channelJointPMF (channelOutputPMF p W₁) W₂ := by
  rw [markovTriplePMF, channelOutputPMF_def, channelJointPMF_def, PMF.map_bind, PMF.bind_bind]
  congr 1; funext x; rw [PMF.map_bind]; congr 1; funext y; rw [PMF.map_comp]; rfl

private lemma markovTriple_dpi_aux [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : PMF X) (W₁ : DiscreteChannel X Y) (W₂ : DiscreteChannel Y Z) :
    channelMutualInfo p (compChannel W₂ W₁) ≤ channelMutualInfo p W₁ ∧
      channelMutualInfo p (compChannel W₂ W₁) ≤ channelMutualInfo (channelOutputPMF p W₁) W₂ := by
  classical
  let P : Measure (X × Y × Z) := (markovTriplePMF p W₁ W₂).toMeasure
  let Xrv : X × Y × Z → X := fun ω ↦ ω.1
  let Yrv : X × Y × Z → Y := fun ω ↦ ω.2.1
  let Zrv : X × Y × Z → Z := fun ω ↦ ω.2.2
  have hX : AEMeasurable Xrv P := measurable_fst.aemeasurable
  have hY : AEMeasurable Yrv P := (measurable_fst.comp measurable_snd).aemeasurable
  have hZ : AEMeasurable Zrv P := (measurable_snd.comp measurable_snd).aemeasurable
  have hmap_xy : P.map (fun ω ↦ (Xrv ω, Yrv ω)) = (channelJointPMF p W₁).toMeasure := by
    dsimp [P, Xrv, Yrv]
    rw [PMF.toMeasure_map (fun ω : X × Y × Z ↦ (ω.1, ω.2.1)) _ (by fun_prop),
      markovTriple_map_xy]
  have hmap_xz : P.map (fun ω ↦ (Xrv ω, Zrv ω)) =
      (channelJointPMF p (compChannel W₂ W₁)).toMeasure := by
    dsimp [P, Xrv, Zrv]
    rw [PMF.toMeasure_map (fun ω : X × Y × Z ↦ (ω.1, ω.2.2)) _ (by fun_prop),
      markovTriple_map_xz]
  have hmap_yz : P.map (fun ω ↦ (Yrv ω, Zrv ω)) =
      (channelJointPMF (channelOutputPMF p W₁) W₂).toMeasure := by
    dsimp [P, Yrv, Zrv]
    rw [PMF.toMeasure_map (fun ω : X × Y × Z ↦ (ω.2.1, ω.2.2)) _ (by fun_prop),
      markovTriple_map_yz]
  have hmap_y : P.map Yrv = (channelOutputPMF p W₁).toMeasure := by
    dsimp [P, Yrv]; rw [PMF.toMeasure_map (fun ω : X × Y × Z ↦ ω.2.1) _ (by fun_prop)]
    rw [show (fun ω : X × Y × Z ↦ ω.2.1) = Prod.snd ∘ fun ω : X × Y × Z ↦ (ω.1, ω.2.1) from rfl,
      ← PMF.map_comp, markovTriple_map_xy, map_snd_channelJointPMF]
  have hcmi0 : condMutualInfoRVReal Xrv Zrv Yrv P = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff hX hZ hY]; intro x z y
    have hsing : (P {(x, y, z)}).toReal = (p x).toReal * (W₁ x y).toReal * (W₂ y z).toReal := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), markovTriplePMF_apply,
        ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hY_r : P.real (Yrv ⁻¹' {y}) = (channelOutputPMF p W₁ y).toReal := by
      rw [Measure.real, ← Measure.map_apply_of_aemeasurable hY (measurableSet_singleton y), hmap_y,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hXY_r : P.real (Xrv ⁻¹' {x} ∩ Yrv ⁻¹' {y}) = (p x).toReal * (W₁ x y).toReal := by
      rw [show Xrv ⁻¹' {x} ∩ Yrv ⁻¹' {y} = (fun ω ↦ (Xrv ω, Yrv ω)) ⁻¹' {(x, y)} from by
          ext ω; simp [Prod.ext_iff],
        Measure.real,
        ← Measure.map_apply_of_aemeasurable (hX.prodMk hY) (measurableSet_singleton _),
        hmap_xy, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        channelJointPMF_apply, ENNReal.toReal_mul]
    have hZY_r : P.real (Zrv ⁻¹' {z} ∩ Yrv ⁻¹' {y}) =
        (channelOutputPMF p W₁ y).toReal * (W₂ y z).toReal := by
      rw [show Zrv ⁻¹' {z} ∩ Yrv ⁻¹' {y} = (fun ω ↦ (Yrv ω, Zrv ω)) ⁻¹' {(y, z)} from by
          ext ω; simp [Prod.ext_iff, and_comm],
        Measure.real,
        ← Measure.map_apply_of_aemeasurable (hY.prodMk hZ) (measurableSet_singleton _),
        hmap_yz, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        channelJointPMF_apply, ENNReal.toReal_mul]
    have hset : Xrv ⁻¹' {x} ∩ (Zrv ⁻¹' {z} ∩ Yrv ⁻¹' {y}) = {(x, y, z)} := by
      ext ⟨a, b, c⟩; simp [Xrv, Yrv, Zrv, Prod.ext_iff, and_comm]
    rw [Measure.real, hset, hsing, hY_r, hXY_r, hZY_r]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmi_xz : (mutualInfoRV Xrv Zrv P).toReal / Real.log 2 =
      channelMutualInfo p (compChannel W₂ W₁) := by
    rw [mutualInfoRV_def, hmap_xz, toReal_mutualInfo_channelJointPMF]
  have hmi_xy : (mutualInfoRV Xrv Yrv P).toReal / Real.log 2 = channelMutualInfo p W₁ := by
    rw [mutualInfoRV_def, hmap_xy, toReal_mutualInfo_channelJointPMF]
  have hmi_yz : (mutualInfoRV Zrv Yrv P).toReal / Real.log 2 =
      channelMutualInfo (channelOutputPMF p W₁) W₂ := by
    rw [mutualInfoRV_comm hZ hY, mutualInfoRV_def, hmap_yz, toReal_mutualInfo_channelJointPMF]
  refine ⟨?_, ?_⟩
  · have hswap := condEntropyRVReal_comp_equiv_right
      (MeasurableEquiv.prodComm (α := Y) (β := Z)) hX (hY.prodMk hZ)
    change condEntropyRVReal Xrv (fun ω ↦ (Zrv ω, Yrv ω)) P =
      condEntropyRVReal Xrv (fun ω ↦ (Yrv ω, Zrv ω)) P at hswap
    have hc := hcmi0; rw [condMutualInfoRVReal_eq_cond_sub hX hZ hY] at hc
    have hle := condEntropyRVReal_prod_right_le hX hY hZ
    rw [← hmi_xz, ← hmi_xy, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hZ,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY]
    exact div_le_div_of_nonneg_right (by linarith) hlog2.le
  · have hswap := condEntropyRVReal_comp_equiv_right
      (MeasurableEquiv.prodComm (α := Y) (β := X)) hZ (hY.prodMk hX)
    change condEntropyRVReal Zrv (fun ω ↦ (Xrv ω, Yrv ω)) P =
      condEntropyRVReal Zrv (fun ω ↦ (Yrv ω, Xrv ω)) P at hswap
    have hc := hcmi0
    rw [condMutualInfoRVReal_comm hX hZ hY, condMutualInfoRVReal_eq_cond_sub hZ hX hY] at hc
    have hle := condEntropyRVReal_prod_right_le hZ hY hX
    rw [← hmi_xz, ← hmi_yz, mutualInfoRV_comm hX hZ,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hX,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hY]
    exact div_le_div_of_nonneg_right (by linarith) hlog2.le

/-- **Data-processing inequality (left / output-chain bound)**: post-composing a discrete channel
`W₁` with any downstream discrete channel `W₂` cannot increase mutual information, i.e.
$I(X; Z) \le I(X; Y)$ for $X \to Y \to Z$. -/
theorem channelMutualInfo_compChannel_le_left [Fintype X] [Fintype Y] [Fintype Z] (p : PMF X)
    (W₁ : DiscreteChannel X Y) (W₂ : DiscreteChannel Y Z) :
    channelMutualInfo p (compChannel W₂ W₁) ≤ channelMutualInfo p W₁ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  exact (markovTriple_dpi_aux p W₁ W₂).1

/-- **Data-processing inequality (right / input-chain bound)**: pre-composing a discrete channel
`W₂` with any upstream discrete channel `W₁` under input `p` yields mutual information at most that
of `W₂` under `channelOutputPMF p W₁`, i.e. $I(X; Z) \le I(Y; Z)$ for $X \to Y \to Z$. -/
theorem channelMutualInfo_compChannel_le_right [Fintype X] [Fintype Y] [Fintype Z] (p : PMF X)
    (W₁ : DiscreteChannel X Y) (W₂ : DiscreteChannel Y Z) :
    channelMutualInfo p (compChannel W₂ W₁) ≤ channelMutualInfo (channelOutputPMF p W₁) W₂ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  exact (markovTriple_dpi_aux p W₁ W₂).2

end ChannelCompositionAndDPI

/-! ### Source block codes and block distortion -/

section SourceBlockCodes

variable {X Y : Type*}

/-- Per-letter average block distortion
$d^{(m)}(x^m, y^m) = \frac{1}{m} \sum_{i=0}^{m-1} d(x_i, y_i)$. -/
def blockDistortion (d : X → Y → ℝ) (m : ℕ) (x : Fin m → X) (y : Fin m → Y) : ℝ :=
  (∑ i : Fin m, d (x i) (y i)) / (m : ℝ)

/-- Definitional unfolding of `blockDistortion`. -/
lemma blockDistortion_def (d : X → Y → ℝ) (m : ℕ) (x : Fin m → X) (y : Fin m → Y) :
    blockDistortion d m x y = (∑ i : Fin m, d (x i) (y i)) / (m : ℝ) := by rfl

/-- Nonnegativity of `blockDistortion` when `d` is pointwise nonnegative. -/
theorem blockDistortion_nonneg {d : X → Y → ℝ} (hd : ∀ x y, 0 ≤ d x y) (m : ℕ) (x : Fin m → X)
    (y : Fin m → Y) : 0 ≤ blockDistortion d m x y := by
  rw [blockDistortion_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hd (x i) (y i)) (Nat.cast_nonneg m)

/-- Monotonicity of `blockDistortion` in the single-letter distortion function. -/
theorem blockDistortion_le_of_le {d₁ d₂ : X → Y → ℝ} (hd : ∀ x y, d₁ x y ≤ d₂ x y) (m : ℕ)
    (x : Fin m → X) (y : Fin m → Y) :
    blockDistortion d₁ m x y ≤ blockDistortion d₂ m x y := by
  rw [blockDistortion_def, blockDistortion_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hd (x i) (y i)) (Nat.cast_nonneg m)

/-- Upper bound `blockDistortion d m x y ≤ M` for positive blocklength `1 ≤ m` and `d ≤ M`. -/
theorem blockDistortion_le_const_of_pos {d : X → Y → ℝ} {M : ℝ} (hd : ∀ x y, d x y ≤ M) {m : ℕ}
    (hm : 1 ≤ m) (x : Fin m → X) (y : Fin m → Y) : blockDistortion d m x y ≤ M := by
  rw [blockDistortion_def, div_le_iff₀ (Nat.cast_pos.mpr hm)]
  exact (Finset.sum_le_sum fun i _ ↦ hd (x i) (y i)).trans_eq (by simp [mul_comm])

/-- Upper bound `blockDistortion d m x y ≤ M` whenever `0 ≤ M` and `d ≤ M` pointwise. -/
theorem blockDistortion_le_const {d : X → Y → ℝ} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ x y, d x y ≤ M)
    (m : ℕ) (x : Fin m → X) (y : Fin m → Y) : blockDistortion d m x y ≤ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [blockDistortion_def, hM]
  · exact blockDistortion_le_const_of_pos hd hm x y

/-- Deterministic `(m, M)` lossy source block code mapping length-`m` source blocks in
`Fin m → X` to `Fin M` indices and reconstructing length-`m` blocks in `Fin m → Y`. -/
@[ext]
structure SourceBlockCode (X Y : Type*) (m M : ℕ) where
  /-- Source encoder mapping length-`m` source blocks to message indices `Fin M`. -/
  encoder : (Fin m → X) → Fin M
  /-- Source decoder mapping message indices `Fin M` to length-`m` reconstruction blocks. -/
  decoder : Fin M → (Fin m → Y)

/-- Induced reconstruction map `C.decoder ∘ C.encoder` of a source block code `C`. -/
def SourceBlockCode.reconstruct {m M : ℕ} (C : SourceBlockCode X Y m M) :
    (Fin m → X) → (Fin m → Y) :=
  C.decoder ∘ C.encoder

/-- Definitional unfolding of `SourceBlockCode.reconstruct`. -/
lemma SourceBlockCode.reconstruct_def {m M : ℕ} (C : SourceBlockCode X Y m M) :
    C.reconstruct = C.decoder ∘ C.encoder := by rfl

/-- Pointwise evaluation of `C.reconstruct x`. -/
@[simp, grind =]
theorem SourceBlockCode.reconstruct_apply {m M : ℕ} (C : SourceBlockCode X Y m M)
    (x : Fin m → X) : C.reconstruct x = C.decoder (C.encoder x) := by rfl

/-- Expected per-letter block distortion achieved by `C : SourceBlockCode X Y m M` on an i.i.d.\
source `p^⊗m`. -/
def expectedBlockDistortion [Fintype X] (p : PMF X) (d : X → Y → ℝ) {m M : ℕ}
    (C : SourceBlockCode X Y m M) : ℝ :=
  ∑ x : Fin m → X,
    (PMF.pi (fun _ : Fin m ↦ p) x).toReal * blockDistortion d m x (C.reconstruct x)

/-- Definitional unfolding of `expectedBlockDistortion`. -/
lemma expectedBlockDistortion_def [Fintype X] (p : PMF X) (d : X → Y → ℝ) {m M : ℕ}
    (C : SourceBlockCode X Y m M) :
    expectedBlockDistortion p d C =
      ∑ x : Fin m → X,
        (PMF.pi (fun _ : Fin m ↦ p) x).toReal * blockDistortion d m x (C.reconstruct x) := by rfl

/-- Nonnegativity of `expectedBlockDistortion` when `d` is pointwise nonnegative. -/
theorem expectedBlockDistortion_nonneg [Fintype X] (p : PMF X) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {m M : ℕ} (C : SourceBlockCode X Y m M) :
    0 ≤ expectedBlockDistortion p d C := by
  rw [expectedBlockDistortion_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (blockDistortion_nonneg hd m x (C.reconstruct x))

/-- Upper bound `expectedBlockDistortion p d C ≤ K` whenever `0 ≤ K` and `d ≤ K` pointwise. -/
theorem expectedBlockDistortion_le_const [Fintype X] (p : PMF X) {d : X → Y → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hd : ∀ x y, d x y ≤ K) {m M : ℕ} (C : SourceBlockCode X Y m M) :
    expectedBlockDistortion p d C ≤ K := by
  rw [expectedBlockDistortion_def]
  exact PMF.sum_toReal_mul_le (PMF.pi fun _ : Fin m ↦ p) Finset.univ hK fun x _ ↦
    blockDistortion_le_const hK hd m x (C.reconstruct x)

/-- Expressing `expectedBlockDistortion` as single-block `expectedDistortion` through the
deterministic test channel `fun x ↦ PMF.pure (C.reconstruct x)`. -/
theorem expectedBlockDistortion_eq_expectedDistortion [Fintype X] [Fintype Y] (p : PMF X)
    (d : X → Y → ℝ) {m M : ℕ} (C : SourceBlockCode X Y m M) :
    expectedBlockDistortion p d C =
      expectedDistortion (PMF.pi fun _ : Fin m ↦ p) (fun x ↦ PMF.pure (C.reconstruct x))
        (blockDistortion d m) := by
  classical
  rw [expectedBlockDistortion_def, expectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (C.reconstruct x)]
  · simp
  · intro y _ hy
    simp only [PMF.pure_apply, hy, ↓reduceIte, ENNReal.toReal_zero, mul_zero, zero_mul]
  · intro hx; exact False.elim (hx (Finset.mem_univ _))

end SourceBlockCodes

/-! ### Finite-block rate-distortion converse -/

section Converse

variable {X Y : Type*}

private lemma sum_toReal_mul_comp_rd {α β : Type*} [Fintype α] [Fintype β] (q : PMF α)
    (f : α → β) (φ : β → ℝ) :
    (∑ a : α, (q a).toReal * φ (f a)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ a with f a = b, (q a).toReal := fun b ↦ by
    have heq : q.map f b = ∑ a with f a = b, q a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

private lemma map_eval_pi_rd {ι : Type*} [Fintype ι] {α : ι → Type*} (p : ∀ j, PMF (α j))
    (i : ι) : (PMF.pi p).map (fun y ↦ y i) = p i := by
  classical
  ext a; rw [PMF.map_apply]
  let eqv : (α i × ∀ j : {j // j ≠ i}, α j.1) ≃ ∀ j : ι, α j := (Equiv.piSplitAt i α).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : α i) (g : ∀ j : {j // j ≠ i}, α j.1),
      PMF.pi p (eqv (b, g)) = p i b * PMF.pi (fun j : {j // j ≠ i} ↦ p j.1) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      show eqv (b, g) i = b by simp [eqv], ← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
        fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    congr 1; rw [← esub.symm.prod_comp]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simpa [esub] using congrArg (p j.1) (show eqv (b, g) j.1 = g j by simp [eqv, j.2])
  have hrow : ∀ b : α i,
      (∑' g : ∀ j : {j // j ≠ i}, α j.1,
        if a = eqv (b, g) i then PMF.pi p (eqv (b, g)) else 0) =
        if a = b then p i b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · simp only [hab, ↓reduceIte, tsum_zero]
  simp_rw [hrow]; rw [tsum_eq_single a]; · simp
  · intro b hb; simp [hb.symm]

private lemma condEntropyRVReal_pi_fin_le {Ω A B : Type*} [MeasurableSpace Ω] [Fintype A]
    [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → B} (hV : AEMeasurable V P) :
    ∀ {m : ℕ} {U : Fin m → Ω → A}, (∀ k, AEMeasurable (U k) P) →
      condEntropyRVReal (fun ω (k : Fin m) ↦ U k ω) V P ≤
        ∑ k : Fin m, condEntropyRVReal (U k) V P
  | 0, U, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      show (fun ω (k : Fin 0) ↦ U k ω) = fun _ k ↦ k.elim0 by funext ω k; exact k.elim0,
      condEntropyRVReal_const_left _ hV]
  | m + 1, U, hU => by
    let e : (Fin (m + 1) → A) ≃ᵐ A × (Fin m → A) :=
      ⟨(Fin.snocEquiv (fun _ ↦ A)).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : condEntropyRVReal (fun ω (k : Fin (m + 1)) ↦ U k ω) V P =
        condEntropyRVReal (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) V P := by
      rw [show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
          e ∘ fun ω (k : Fin (m + 1)) ↦ U k ω by funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hV).symm
    have hsplit := condEntropyRVReal_prod_left (hU (Fin.last m))
      (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hV
    have hdrop := condEntropyRVReal_prod_right_le (hU (Fin.last m))
      (AEMeasurable.of_eval fun j : Fin m ↦ hU j.castSucc) hV
    have hih := condEntropyRVReal_pi_fin_le hV (m := m) (U := fun j : Fin m ↦ U j.castSucc)
      fun j ↦ hU j.castSucc
    rw [hcomp, hsplit, Fin.sum_univ_castSucc]; linarith

private noncomputable def marginalChannel [Fintype Y] [Nonempty Y]
    {m : ℕ} (p : PMF X) (K : DiscreteChannel (Fin m → X) (Fin m → Y)) (i : Fin m) :
    DiscreteChannel X Y := by
  classical
  let pₘ := PMF.pi fun _ : Fin m ↦ p
  let Jᵢ : PMF (X × Y) := (channelJointPMF pₘ K).map fun ω ↦ (ω.1 i, ω.2 i)
  exact fun x ↦ if hx : p x = 0 then PMF.uniformFintype Y else
    PMF.ofFintype (fun y ↦ Jᵢ (x, y) * (p x)⁻¹) (by
      rw [← Finset.sum_mul, ← PMF.map_fst_apply_fintype Jᵢ x]
      have hfst : Jᵢ.map Prod.fst = p := by
        dsimp [Jᵢ]; rw [PMF.map_comp]
        change (channelJointPMF pₘ K).map ((fun x' : Fin m → X ↦ x' i) ∘ Prod.fst) = p
        rw [← PMF.map_comp, map_fst_channelJointPMF, map_eval_pi_rd]
      rw [hfst, ENNReal.mul_inv_cancel hx (p.apply_ne_top x)])

private lemma channelJointPMF_marginalChannel [Fintype Y] [Nonempty Y]
    {m : ℕ} (p : PMF X) (K : DiscreteChannel (Fin m → X) (Fin m → Y)) (i : Fin m) :
    channelJointPMF p (marginalChannel p K i) =
      (channelJointPMF (PMF.pi fun _ : Fin m ↦ p) K).map fun ω ↦ (ω.1 i, ω.2 i) := by
  classical
  let pₘ := PMF.pi fun _ : Fin m ↦ p
  let Jᵢ : PMF (X × Y) := (channelJointPMF pₘ K).map fun ω ↦ (ω.1 i, ω.2 i)
  have hfst : Jᵢ.map Prod.fst = p := by
    dsimp [Jᵢ]; rw [PMF.map_comp]
    change (channelJointPMF pₘ K).map ((fun x' : Fin m → X ↦ x' i) ∘ Prod.fst) = p
    rw [← PMF.map_comp, map_fst_channelJointPMF, map_eval_pi_rd]
  ext ⟨x, y⟩; rw [channelJointPMF_apply]
  change p x * marginalChannel p K i x y = Jᵢ (x, y); dsimp [marginalChannel]
  split_ifs with hx
  · have hle : Jᵢ (x, y) ≤ ∑ j : Y, Jᵢ (x, j) :=
      Finset.single_le_sum (f := fun j ↦ Jᵢ (x, j)) (fun _ _ ↦ bot_le) (Finset.mem_univ y)
    rw [← PMF.map_fst_apply_fintype, hfst, hx] at hle
    simp [hx, le_antisymm hle bot_le]
  · rw [PMF.ofFintype_apply, ← mul_assoc, mul_comm (p x) (Jᵢ (x, y)), mul_assoc,
      ENNReal.mul_inv_cancel hx (p.apply_ne_top x), mul_one]

private noncomputable def avgFinChannel [Fintype Y] {m : ℕ} (hm : 1 ≤ m)
    (W : Fin m → DiscreteChannel X Y) : DiscreteChannel X Y :=
  fun x ↦ PMF.ofFintype (fun y ↦ (∑ i : Fin m, W i x y) * (m : ℝ≥0∞)⁻¹) (by
    rw [← Finset.sum_mul, Finset.sum_comm]
    have hsum : (∑ i : Fin m, ∑ y : Y, W i x y) = (m : ℝ≥0∞) := by
      have hrow : ∀ i : Fin m, ∑ y : Y, W i x y = 1 :=
        fun i ↦ (tsum_fintype (W i x)).symm.trans (W i x).tsum_coe
      simp [hrow]
    rw [hsum, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top m)])

private lemma expectedDistortion_avgFinChannel [Fintype X] [Fintype Y] {m : ℕ} (hm : 1 ≤ m)
    (p : PMF X) (W : Fin m → DiscreteChannel X Y) (d : X → Y → ℝ) :
    expectedDistortion p (avgFinChannel hm W) d =
      (∑ i : Fin m, expectedDistortion p (W i) d) / (m : ℝ) := by
  have hrow : ∀ x y, (avgFinChannel hm W x y).toReal = (∑ i : Fin m, (W i x y).toReal) / (m : ℝ) :=
    fun x y ↦ by
      change (PMF.ofFintype (fun y' ↦ (∑ i : Fin m, W i x y') * (m : ℝ≥0∞)⁻¹) _ y).toReal = _
      rw [PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum fun i _ ↦ (W i x).apply_ne_top y, div_eq_mul_inv]
  simp only [expectedDistortion_def, hrow]
  have hterm : ∀ x y, (p x).toReal * ((∑ i : Fin m, (W i x y).toReal) / (m : ℝ)) * d x y =
      (∑ i : Fin m, (p x).toReal * (W i x y).toReal * d x y) / (m : ℝ) := fun x y ↦ by
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm, ← Finset.sum_div]; congr 1
  simp_rw [Finset.sum_comm (f := fun (y : Y) (i : Fin m) ↦ (p _).toReal * (W i _ y).toReal * d _ y)]
  exact Finset.sum_comm

private lemma avg_expectedDistortion_marginalChannel [Fintype X] [Fintype Y] [Nonempty Y]
    {m : ℕ} (p : PMF X) (d : X → Y → ℝ) (K : DiscreteChannel (Fin m → X) (Fin m → Y)) :
    (∑ i : Fin m, expectedDistortion p (marginalChannel p K i) d) / (m : ℝ) =
      expectedDistortion (PMF.pi fun _ : Fin m ↦ p) K (blockDistortion d m) := by
  let pₘ := PMF.pi fun _ : Fin m ↦ p
  have hi_eq : ∀ i : Fin m, expectedDistortion p (marginalChannel p K i) d =
      ∑ ω : (Fin m → X) × (Fin m → Y),
        (channelJointPMF pₘ K ω).toReal * d (ω.1 i) (ω.2 i) := fun i ↦ by
    rw [expectedDistortion_eq_sum_channelJointPMF, channelJointPMF_marginalChannel]
    exact (sum_toReal_mul_comp_rd (channelJointPMF pₘ K) (fun ω ↦ (ω.1 i, ω.2 i))
      (fun z ↦ d z.1 z.2)).symm
  simp_rw [hi_eq]; rw [Finset.sum_comm, expectedDistortion_eq_sum_channelJointPMF, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← Finset.mul_sum, mul_assoc, ← div_eq_mul_inv, blockDistortion_def]

/-- For every blocklength `1 ≤ m` and block test channel `K`, the single-letter distortion value
`expectedDistortion (p^⊗m) K (blockDistortion d m)` is feasible for `(p, d)` (witnessed by the
uniform average of the coordinate marginal channels). -/
theorem rdFeasibleChannels_expectedDistortion_block_nonempty [Fintype X] [Fintype Y] [Nonempty Y]
    {m : ℕ} (hm : 1 ≤ m) (p : PMF X) (d : X → Y → ℝ)
    (K : DiscreteChannel (Fin m → X) (Fin m → Y)) :
    (rdFeasibleChannels p d
      (expectedDistortion (PMF.pi fun _ : Fin m ↦ p) K (blockDistortion d m))).Nonempty :=
  ⟨avgFinChannel hm (marginalChannel p K), by
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_avgFinChannel,
      avg_expectedDistortion_marginalChannel]⟩

/-- **Finite-block rate-distortion converse (channel form)**: for every `1 ≤ m` and every block
channel `K : DiscreteChannel (Fin m → X) (Fin m → Y)`,
`m * (erateDistortion p d (expectedDistortion p^⊗m K (blockDistortion d m))).toReal ≤
  channelMutualInfo p^⊗m K`. -/
theorem mul_erateDistortion_le_channelMutualInfo_block [Fintype X] [Fintype Y] [Nonempty Y]
    {m : ℕ} (hm : 1 ≤ m) (p : PMF X) (d : X → Y → ℝ)
    (K : DiscreteChannel (Fin m → X) (Fin m → Y)) :
    (m : ℝ) * (erateDistortion p d
      (expectedDistortion (PMF.pi fun _ : Fin m ↦ p) K (blockDistortion d m))).toReal ≤
      channelMutualInfo (PMF.pi fun _ : Fin m ↦ p) K := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let pₘ := PMF.pi fun _ : Fin m ↦ p
  let W : Fin m → DiscreteChannel X Y := marginalChannel p K
  let D : Fin m → ℝ := fun i ↦ expectedDistortion p (W i) d
  let D_blk : ℝ := expectedDistortion pₘ K (blockDistortion d m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hD_avg : ∑ i : Fin m, (m : ℝ)⁻¹ * D i = D_blk := by
    rw [← Finset.mul_sum, ← div_eq_inv_mul]; exact avg_expectedDistortion_marginalChannel p d K
  have hfeas_blk := rdFeasibleChannels_expectedDistortion_block_nonempty hm p d K
  have hconv := (convexOn_rateDistortion p d).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin m ↦ (m : ℝ)⁻¹) (p := D) (fun _ _ ↦ inv_nonneg.mpr hm_pos.le)
    (by simp [Finset.sum_const, hm_pos.ne']) fun i _ ↦ ⟨W i, by rw [mem_rdFeasibleChannels_iff]⟩
  simp only [smul_eq_mul, hD_avg] at hconv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate_conv : (m : ℝ) * (erateDistortion p d D_blk).toReal ≤
      ∑ i : Fin m, channelMutualInfo p (W i) := by
    rw [toReal_erateDistortion_eq_rateDistortion_div_log_two hfeas_blk, mul_div_assoc',
      div_le_iff₀ hlog2]
    have h1 : (m : ℝ) * rateDistortion p d D_blk ≤ ∑ i : Fin m, rateDistortion p d (D i) := by
      have hmul := mul_le_mul_of_nonneg_left hconv hm_pos.le; rw [Finset.mul_sum] at hmul
      exact hmul.trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul])
    refine h1.trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (channelMutualInfo p (W i)),
      ← channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
    exact rateDistortion_le_of_mem_rdFeasibleChannels (W := W i)
      (by rw [mem_rdFeasibleChannels_iff])
  let P := (channelJointPMF pₘ K).toMeasure
  let X_all : (Fin m → X) × (Fin m → Y) → (Fin m → X) := Prod.fst
  let Y_all : (Fin m → X) × (Fin m → Y) → (Fin m → Y) := Prod.snd
  have hX_all : AEMeasurable X_all P := measurable_fst.aemeasurable
  have hY_all : AEMeasurable Y_all P := measurable_snd.aemeasurable
  have hX_i : ∀ i : Fin m, AEMeasurable (fun ω : (Fin m → X) × (Fin m → Y) ↦ ω.1 i) P :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_fst).aemeasurable
  have hY_i : ∀ i : Fin m, AEMeasurable (fun ω : (Fin m → X) × (Fin m → Y) ↦ ω.2 i) P :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_snd).aemeasurable
  have hH_X : shannonEntropyRVReal X_all P =
      ∑ i : Fin m, shannonEntropyRVReal (fun ω : (Fin m → X) × (Fin m → Y) ↦ ω.1 i) P := by
    have hmap_all : P.map X_all = pₘ.toMeasure := by
      dsimp [P, X_all]; rw [PMF.toMeasure_map Prod.fst _ measurable_fst, map_fst_channelJointPMF]
    have hmap_i : ∀ i : Fin m,
        P.map (fun ω : (Fin m → X) × (Fin m → Y) ↦ ω.1 i) = p.toMeasure := fun i ↦ by
      dsimp [P]
      rw [PMF.toMeasure_map (fun ω : (Fin m → X) × (Fin m → Y) ↦ ω.1 i) _ (by fun_prop)]
      change ((channelJointPMF pₘ K).map ((fun x : Fin m → X ↦ x i) ∘ Prod.fst)).toMeasure = _
      rw [← PMF.map_comp, map_fst_channelJointPMF, map_eval_pi_rd]
    rw [shannonEntropyRVReal_def, hmap_all, shannonEntropyReal_toMeasure]
    simp_rw [shannonEntropyRVReal_def, hmap_i, shannonEntropyReal_toMeasure]
    have hpi : pmfShannonEntropyReal pₘ = (m : ℝ) * pmfShannonEntropyReal p := by
      have h1 := pmfEntropyBase_pi_const 2 m p
      rw [pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        ← pmfShannonEntropyReal_def, div_eq_mul_inv, div_eq_mul_inv,
        ← mul_assoc (m : ℝ), mul_comm (m : ℝ)] at h1
      dsimp [pₘ]; rw [mul_comm (pmfShannonEntropyReal p) (m : ℝ)] at h1
      exact mul_right_cancel₀ (inv_ne_zero hlog2.ne') h1
    simpa [Finset.sum_const, nsmul_eq_mul] using hpi
  have hH_cond : condEntropyRVReal X_all Y_all P ≤
      ∑ i : Fin m, condEntropyRVReal (fun ω ↦ ω.1 i) (fun ω ↦ ω.2 i) P :=
    (condEntropyRVReal_pi_fin_le hY_all hX_i).trans (Finset.sum_le_sum fun i _ ↦
      condEntropyRVReal_le_comp_right (hX_i i) hY_all (h := fun y : Fin m → Y ↦ y i)
        (measurable_pi_apply i))
  have hmi_i : ∀ i : Fin m, Real.log 2 * channelMutualInfo p (W i) =
      shannonEntropyRVReal (fun ω : (Fin m → X) × (Fin m → Y) ↦ ω.1 i) P -
        condEntropyRVReal (fun ω ↦ ω.1 i) (fun ω ↦ ω.2 i) P := fun i ↦ by
    rw [← toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX_i i) (hY_i i), mutualInfoRV_def,
      show P.map (fun ω : (Fin m → X) × (Fin m → Y) ↦ (ω.1 i, ω.2 i)) =
          (channelJointPMF p (W i)).toMeasure from by
        dsimp [P, W]
        rw [PMF.toMeasure_map (fun ω : (Fin m → X) × (Fin m → Y) ↦ (ω.1 i, ω.2 i)) _
          (by fun_prop), channelJointPMF_marginalChannel]]
    exact mul_comm (Real.log 2) _ |>.trans
      ((div_eq_iff hlog2.ne').mp (toReal_mutualInfo_channelJointPMF p (W i))).symm
  have hmi_blk : Real.log 2 * channelMutualInfo pₘ K =
      shannonEntropyRVReal X_all P - condEntropyRVReal X_all Y_all P := by
    rw [← toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX_all hY_all, mutualInfoRV_def,
      show P.map (fun ω ↦ (X_all ω, Y_all ω)) = (channelJointPMF pₘ K).toMeasure from by
        dsimp [P, X_all, Y_all]; exact Measure.map_id]
    exact mul_comm (Real.log 2) _ |>.trans
      ((div_eq_iff hlog2.ne').mp (toReal_mutualInfo_channelJointPMF pₘ K)).symm
  have hmi_sum : ∑ i : Fin m, channelMutualInfo p (W i) ≤ channelMutualInfo pₘ K := by
    rw [← mul_le_mul_iff_right₀ hlog2, Finset.mul_sum]
    simp_rw [hmi_i, hmi_blk, Finset.sum_sub_distrib, hH_X]; linarith
  exact hrate_conv.trans hmi_sum

/-- **Finite-block source coding converse**: any deterministic `(m, M)` source block code `C`
with `1 ≤ m` satisfies
`m * (erateDistortion p d (expectedBlockDistortion p d C)).toReal ≤ Real.logb 2 M`. -/
theorem SourceBlockCode.mul_erateDistortion_le_logb [Fintype X] [Fintype Y] [Nonempty Y]
    {m M : ℕ} (hm : 1 ≤ m) (p : PMF X) (d : X → Y → ℝ)
    (C : SourceBlockCode X Y m M) :
    (m : ℝ) * (erateDistortion p d (expectedBlockDistortion p d C)).toReal ≤ Real.logb 2 M := by
  let pₘ := PMF.pi fun _ : Fin m ↦ p
  let K : DiscreteChannel (Fin m → X) (Fin m → Y) := fun x ↦ PMF.pure (C.reconstruct x)
  rw [expectedBlockDistortion_eq_expectedDistortion]
  refine (mul_erateDistortion_le_channelMutualInfo_block hm p d K).trans ?_
  rw [show K = (fun k : Fin M ↦ PMF.pure (C.decoder k)) ∘ C.encoder by funext x; rfl,
    channelMutualInfo_comp_left]
  simpa [Fintype.card_fin] using
    channelMutualInfo_le_logb_card_left (pₘ.map C.encoder) (fun k : Fin M ↦ PMF.pure (C.decoder k))

end Converse

/-! ### Rate-distortion achievability (Cover–Thomas Theorem 10.2.1) -/

section Achievability

variable {X Y : Type*}

private lemma rd_sum_pi_centered_sq {α : Type*} [Fintype α] (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    ∀ n : ℕ,
      (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
        (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2
  | 0 => by simp
  | n + 1 => by
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) := Fin.snocEquiv (fun _ ↦ α)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (a : α) (v : Fin n → α),
        (PMF.pi (fun _ : Fin (n + 1) ↦ μ) (e (a, v))).toReal *
            (∑ i : Fin (n + 1), g (e (a, v) i)) ^ 2 =
          (μ a).toReal * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal *
            ((∑ j : Fin n, g (v j)) ^ 2 + 2 * g a * (∑ j : Fin n, g (v j)) + (g a) ^ 2) :=
      fun a v ↦ by
        have hpi : (PMF.pi (fun _ : Fin (n + 1) ↦ μ) (e (a, v))).toReal =
            (μ a).toReal * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal := by
          rw [PMF.pi_apply, Fin.prod_univ_castSucc, PMF.pi_apply, ENNReal.toReal_mul,
            ENNReal.toReal_prod, mul_comm]; simp [e]
        have hsum : (∑ i : Fin (n + 1), g (e (a, v) i)) = (∑ j : Fin n, g (v j)) + g a := by
          rw [Fin.sum_univ_castSucc]; simp [e]
        rw [hpi, hsum]; ring
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ a : α, ∑ v : Fin n → α,
        (μ a).toReal * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal * (∑ j : Fin n, g (v j)) ^ 2) =
        (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul]
      exact rd_sum_pi_centered_sq μ hmean n
    have h2 : (∑ a : α, ∑ v : Fin n → α, (μ a).toReal * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal *
        (2 * g a * ∑ j : Fin n, g (v j))) = 0 := by
      have hfac : ∀ a v, (μ a).toReal * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal *
          (2 * g a * ∑ j : Fin n, g (v j)) =
          ((μ a).toReal * g a) * (2 * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal *
            ∑ j : Fin n, g (v j)) := fun _ _ ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, hmean, zero_mul]
    have h3 : (∑ a : α, ∑ v : Fin n → α,
        (μ a).toReal * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal * (g a) ^ 2) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
      have hfac : ∀ a v, (μ a).toReal * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal * (g a) ^ 2 =
          ((μ a).toReal * (g a) ^ 2) * (PMF.pi (fun _ : Fin n ↦ μ) v).toReal := fun _ _ ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, (PMF.pi (fun _ : Fin n ↦ μ)).sum_toReal_eq_one, mul_one]
    rw [h1, h2, h3, Nat.cast_succ]; ring

private lemma rd_pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma rd_channelThresholdSet_upper_prob_le_chebyshev [Fintype X] [Fintype Y]
    {m : ℕ} (hm : 1 ≤ m) (p : PMF X) (W : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin m → X) × (Fin m → Y),
      (channelThresholdSet m p W ((m : ℝ) * (channelMutualInfo p W + δ))).indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin m ↦ p) (dmcExtend m W) z).toReal) z) ≤
      channelInfoVariance p W / ((m : ℝ) * δ ^ 2) := by
  set τ : ℝ := (m : ℝ) * (channelMutualInfo p W + δ)
  set J := channelJointPMF (PMF.pi fun _ : Fin m ↦ p) (dmcExtend m W)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmδ_pos : 0 < (m : ℝ) * δ := mul_pos hm_pos hδ
  have hpoint : ∀ z : (Fin m → X) × (Fin m → Y),
      (channelThresholdSet m p W τ).indicator (fun z ↦ (J z).toReal) z * ((m : ℝ) * δ) ^ 2 ≤
        (J z).toReal * (blockInfoDensity m p W z.1 z.2 - (m : ℝ) * channelMutualInfo p W) ^ 2 :=
    fun ⟨x, y⟩ ↦ by
      by_cases hmem : (x, y) ∈ channelThresholdSet m p W τ
      · rw [Set.indicator_of_mem hmem]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J (x, y))) with hJ0 | hJ_pos
        · simp [← hJ0]
        · have hprod : 0 < (∏ j : Fin m, (p (x j)).toReal) *
              (∏ j : Fin m, (W (x j) (y j)).toReal) := by
            simpa [J, channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply,
              ENNReal.toReal_mul, ENNReal.toReal_prod] using hJ_pos
          have hp_pos := rd_pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_left hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hw_pos := rd_pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_right hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hq_pos : ∀ i : Fin m, 0 < (channelOutputPMF p W (y i)).toReal := fun i ↦ by
            rw [toReal_channelOutputPMF_apply]
            exact lt_of_lt_of_le (mul_pos (hp_pos i) (hw_pos i))
              (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' (y i)).toReal)
                (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (Finset.mem_univ (x i)))
          have hqm_pos : 0 < (PMF.pi (fun _ : Fin m ↦ channelOutputPMF p W) y).toReal := by
            rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hq_pos i
          have hratio_lt : (2 : ℝ) ^ τ < (dmcExtend m W x y).toReal /
              (PMF.pi (fun _ : Fin m ↦ channelOutputPMF p W) y).toReal :=
            (lt_div_iff₀ hqm_pos).mpr (by simpa [mem_channelThresholdSet_iff] using hmem)
          have hbid_eq : blockInfoDensity m p W x y = Real.logb 2 ((dmcExtend m W x y).toReal /
              (PMF.pi (fun _ : Fin m ↦ channelOutputPMF p W) y).toReal) := by
            rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod,
              ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
              Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hq_pos i)).ne', Finset.sum_div,
              blockInfoDensity_def]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [channelInfoDensity_def, Real.logb]
          have hbid_gt : τ < blockInfoDensity m p W x y := by
            rw [hbid_eq, Real.logb]
            have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) τ) hratio_lt
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
            exact (lt_div_iff₀ hlog2).mpr (by linarith)
          have hdiff : (m : ℝ) * δ ≤
              blockInfoDensity m p W x y - (m : ℝ) * channelMutualInfo p W := by
            dsimp [τ] at hbid_gt; linarith
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hmδ_pos.le hdiff])
            hJ_pos.le
      · rw [Set.indicator_of_notMem hmem, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun z _ ↦ hpoint z).trans_eq
    (sum_channelJointPMF_pi_mul_blockInfoDensity_sub_sq m p W)
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos hδ))]; nlinarith

private lemma rd_blockDistortion_tail_prob_le_chebyshev [Fintype X] [Fintype Y]
    {m : ℕ} (hm : 1 ≤ m) (p : PMF X) (W : DiscreteChannel X Y) (d : X → Y → ℝ)
    {η : ℝ} (hη : 0 < η) :
    let D_W := expectedDistortion p W d
    let V_d := ∑ z : X × Y, (channelJointPMF p W z).toReal * (d z.1 z.2 - D_W) ^ 2
    (∑ z : (Fin m → X) × (Fin m → Y),
      {z : (Fin m → X) × (Fin m → Y) | D_W + η < blockDistortion d m z.1 z.2}.indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin m ↦ p) (dmcExtend m W) z).toReal) z) ≤
      V_d / ((m : ℝ) * η ^ 2) := by
  intro D_W V_d
  let J := channelJointPMF (PMF.pi fun _ : Fin m ↦ p) (dmcExtend m W)
  let eqv : ((Fin m → X) × (Fin m → Y)) ≃ (Fin m → X × Y) :=
    ⟨fun z i ↦ (z.1 i, z.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let g : X × Y → ℝ := fun z ↦ d z.1 z.2 - D_W
  have hg_mean : ∑ z : X × Y, (channelJointPMF p W z).toReal * g z = 0 := by
    dsimp [g, D_W]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (channelJointPMF p W).sum_toReal_eq_one, one_mul]
    linarith [expectedDistortion_eq_sum_channelJointPMF p W d]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hvar : (∑ z : (Fin m → X) × (Fin m → Y),
      (J z).toReal * (blockDistortion d m z.1 z.2 - D_W) ^ 2) = V_d / (m : ℝ) := by
    rw [← eqv.symm.sum_comp]
    have hterm : ∀ w : Fin m → X × Y,
        (J (eqv.symm w)).toReal *
            (blockDistortion d m (eqv.symm w).1 (eqv.symm w).2 - D_W) ^ 2 =
          ((PMF.pi (fun _ : Fin m ↦ channelJointPMF p W) w).toReal *
            (∑ i : Fin m, g (w i)) ^ 2) / (m : ℝ) ^ 2 := fun w ↦ by
      dsimp only [J, g]; rw [channelJointPMF_pi_dmcExtend_apply, blockDistortion_def]
      have hdiff : (∑ i : Fin m, d (w i).1 (w i).2) / (m : ℝ) - D_W =
          (∑ i : Fin m, (d (w i).1 (w i).2 - D_W)) / (m : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm_pos.ne']
      change _ * ((∑ i, d (w i).1 (w i).2) / ↑m - D_W) ^ 2 = _
      rw [hdiff, div_pow, mul_div_assoc']; rfl
    simp_rw [hterm, ← Finset.sum_div, rd_sum_pi_centered_sq (channelJointPMF p W) hg_mean m]
    rw [show V_d = ∑ a : X × Y, (channelJointPMF p W a).toReal * (g a) ^ 2 from rfl, sq,
      mul_div_mul_left _ _ hm_pos.ne']
  have hpoint : ∀ z : (Fin m → X) × (Fin m → Y),
      {z : (Fin m → X) × (Fin m → Y) | D_W + η < blockDistortion d m z.1 z.2}.indicator
          (fun z ↦ (J z).toReal) z * η ^ 2 ≤
        (J z).toReal * (blockDistortion d m z.1 z.2 - D_W) ^ 2 := fun z ↦ by
    by_cases hz : D_W + η < blockDistortion d m z.1 z.2
    · rw [Set.indicator_of_mem hz]
      have hle : η ≤ blockDistortion d m z.1 z.2 - D_W := by linarith
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hη.le hle])
        ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hz, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun z _ ↦ hpoint z).trans_eq hvar
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos hη))]
  have hmul := mul_le_mul_of_nonneg_right hsum hm_pos.le
  rw [div_mul_cancel₀ _ hm_pos.ne'] at hmul; linarith

private lemma one_sub_mul_pow_le_one_sub_add_exp {a b : ℝ} (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (M : ℕ) :
    (1 - a * b) ^ M ≤ 1 - b + Real.exp (-(M : ℝ) * a) := by
  have hconv := (convexOn_pow M).2 (x := (1 : ℝ)) (y := 1 - a)
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (sub_nonneg.mpr ha1))
    (sub_nonneg.mpr hb1) hb0 (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  rw [show (1 - b) + b * (1 - a) = 1 - a * b by ring] at hconv
  have hb_mul : b * (1 - a) ^ M ≤ (1 - a) ^ M :=
    mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr ha1) M) hb1
  have hexp1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have hexpM : (1 - a) ^ M ≤ Real.exp (-(M : ℝ) * a) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr ha1) hexp1 M).trans_eq <| by
      rw [← Real.exp_nat_mul]; ring_nf
  linarith

private lemma sum_pi_prod_indicator [Fintype Y] (M m : ℕ) (qₘ : PMF (Fin m → Y))
    (S : Set (Fin m → Y)) :
    let codePMF : PMF (Fin M → (Fin m → Y)) := PMF.pi fun _ : Fin M ↦ qₘ
    let A := ∑ y : Fin m → Y, S.indicator (fun y ↦ (qₘ y).toReal) y
    (∑ c : Fin M → (Fin m → Y),
      (codePMF c).toReal * ({c : Fin M → (Fin m → Y) | ∀ k : Fin M, c k ∉ S}.indicator
        (fun _ ↦ (1 : ℝ)) c)) = (1 - A) ^ M := by
  classical
  intro codePMF A
  have hcompl : (∑ y : Fin m → Y, Sᶜ.indicator (fun y ↦ (qₘ y).toReal) y) = 1 - A := by
    have hadd : A + (∑ y : Fin m → Y, Sᶜ.indicator (fun y ↦ (qₘ y).toReal) y) = 1 := by
      dsimp [A]; rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans qₘ.sum_toReal_eq_one
      by_cases hy : y ∈ S
      · simp [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
      · simp [Set.indicator_of_notMem hy, Set.indicator_of_mem (Set.mem_compl hy)]
    linarith
  rw [← hcompl]
  have hprod : ∀ c : Fin M → (Fin m → Y),
      (codePMF c).toReal * ({c : Fin M → (Fin m → Y) | ∀ k : Fin M, c k ∉ S}.indicator
          (fun _ ↦ (1 : ℝ)) c) =
        ∏ k : Fin M, ((qₘ (c k)).toReal * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) (c k)) := fun c ↦ by
    change (PMF.pi (fun _ : Fin M ↦ qₘ) c).toReal * _ = _
    rw [PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]; congr 1
    by_cases hc : ∀ k : Fin M, c k ∉ S
    · have hmem : c ∈ {c : Fin M → (Fin m → Y) | ∀ k : Fin M, c k ∉ S} := hc
      rw [Set.indicator_of_mem hmem, Finset.prod_eq_one fun k _ ↦
        Set.indicator_of_mem (Set.mem_compl (hc k)) (fun _ ↦ (1 : ℝ))]
    · have hnot : c ∉ {c : Fin M → (Fin m → Y) | ∀ k : Fin M, c k ∉ S} := hc
      rw [Set.indicator_of_notMem hnot]; push Not at hc; obtain ⟨k₀, hk₀⟩ := hc
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀)
        (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk₀) _)).symm
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (k : Fin M) (y : Fin m → Y) ↦
    (qₘ y).toReal * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) y)]
  have hrow : (∑ y : Fin m → Y, (qₘ y).toReal * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) y) =
      ∑ y : Fin m → Y, Sᶜ.indicator (fun y ↦ (qₘ y).toReal) y :=
    Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ Sᶜ <;> simp [hy]
  simp [hrow, Finset.prod_const, Fintype.card_fin]

private lemma exists_le_of_pmf_expectation_le_rd {α : Type*} [Fintype α] (μ : PMF α)
    {f : α → ℝ} {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

private lemma rd_random_code_bound [Fintype X] [Fintype Y] {m M : ℕ} (hm : 1 ≤ m)
    (hM : 1 ≤ M) (p : PMF X) (W : DiscreteChannel X Y) (d : X → Y → ℝ) {ε : ℝ}
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let q := channelOutputPMF p W
    let D₀ := expectedDistortion p W d + ε / 2
    let d_max := ∑ x : X, ∑ y : Y, |d x y|
    let Δ := max 0 (d_max - D₀)
    let G : Set ((Fin m → X) × (Fin m → Y)) :=
      {z | blockDistortion d m z.1 z.2 ≤ D₀ ∧
        (dmcExtend m W z.1 z.2).toReal ≤ (2 : ℝ) ^ τ * (PMF.pi (fun _ ↦ q) z.2).toReal}
    let Pmiss := ∑ z : (Fin m → X) × (Fin m → Y),
      Gᶜ.indicator (fun z ↦ (channelJointPMF (PMF.pi fun _ ↦ p) (dmcExtend m W) z).toReal) z
    ∃ C : SourceBlockCode X Y m M,
      expectedBlockDistortion p d C ≤ D₀ + Δ * (Pmiss + Real.exp (-(M : ℝ) * (2 : ℝ) ^ (-τ))) := by
  classical
  intro q D₀ d_max Δ G Pmiss
  let pₘ : PMF (Fin m → X) := PMF.pi fun _ ↦ p
  let qₘ : PMF (Fin m → Y) := PMF.pi fun _ ↦ q
  let codePMF : PMF (Fin M → (Fin m → Y)) := PMF.pi fun _ ↦ qₘ
  have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let C_of : (Fin M → (Fin m → Y)) → SourceBlockCode X Y m M := fun c ↦
    { encoder := fun x ↦ (Finset.univ.exists_min_image (fun k ↦ blockDistortion d m x (c k))
        hM_ne).choose
      decoder := c }
  have hC_min : ∀ c x (k : Fin M),
      blockDistortion d m x ((C_of c).reconstruct x) ≤ blockDistortion d m x (c k) :=
    fun c x k ↦ (Finset.univ.exists_min_image (fun k' ↦ blockDistortion d m x (c k'))
      hM_ne).choose_spec.2 k (Finset.mem_univ k)
  have hd_abs : ∀ x' y', |d x' y'| ≤ d_max := fun x' y' ↦
    (Finset.single_le_sum (f := fun y'' ↦ |d x' y''|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ y')).trans (Finset.single_le_sum (f := fun x'' ↦ ∑ y'', |d x'' y''|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x'))
  have hblk_le : ∀ x y, blockDistortion d m x y ≤ d_max := fun x y ↦
    blockDistortion_le_const_of_pos (fun x' y' ↦ (abs_le.mp (hd_abs x' y')).2) hm x y
  have hΔ_nn : 0 ≤ Δ := le_max_left _ _
  have hd_le_sum : d_max ≤ D₀ + Δ := by linarith [le_max_right (0 : ℝ) (d_max - D₀)]
  have ha0 : 0 ≤ (2 : ℝ) ^ (-τ) := Real.rpow_nonneg (by norm_num) (-τ)
  have ha1 : (2 : ℝ) ^ (-τ) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonpos.mpr hτ)).trans_eq (Real.rpow_zero 2)
  have hexp_x : ∀ x : Fin m → X, (∑ c : Fin M → (Fin m → Y),
        (codePMF c).toReal * blockDistortion d m x ((C_of c).reconstruct x)) ≤
      D₀ + Δ * (1 - ∑ y : Fin m → Y, (if (x, y) ∈ G then (dmcExtend m W x y).toReal else 0) +
        Real.exp (-(M : ℝ) * (2 : ℝ) ^ (-τ))) := fun x ↦ by
    let Sx : Set (Fin m → Y) := {y | (x, y) ∈ G}
    let A : ℝ := ∑ y : Fin m → Y, Sx.indicator (fun y ↦ (qₘ y).toReal) y
    let V : ℝ := ∑ y : Fin m → Y, if (x, y) ∈ G then (dmcExtend m W x y).toReal else 0
    have hV0 : 0 ≤ V :=
      Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hV1 : V ≤ 1 := (Finset.sum_le_sum fun y _ ↦ by
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]).trans_eq
      (dmcExtend m W x).sum_toReal_eq_one
    have hA1 : A ≤ 1 := (Finset.sum_le_sum fun y _ ↦ by
      by_cases hy : y ∈ Sx <;> simp [hy, ENNReal.toReal_nonneg]).trans_eq qₘ.sum_toReal_eq_one
    have hAV : (2 : ℝ) ^ (-τ) * V ≤ A := by
      dsimp [V, A]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ Sx
      · have hyG : (x, y) ∈ G := hy
        simp only [hyG, ↓reduceIte, Set.indicator_of_mem hy]
        have hmul := mul_le_mul_of_nonneg_left (hyG.2 : _ ≤ (2 : ℝ) ^ τ * (qₘ y).toReal) ha0
        rwa [← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
          one_mul] at hmul
      · have hyG : (x, y) ∉ G := hy; simp [hy, hyG]
    have hpow_le : (1 - A) ^ M ≤ 1 - V + Real.exp (-(M : ℝ) * (2 : ℝ) ^ (-τ)) :=
      (pow_le_pow_left₀ (sub_nonneg.mpr hA1) (by linarith) M).trans
        (one_sub_mul_pow_le_one_sub_add_exp ha1 hV0 hV1 M)
    have hpt_x : ∀ c : Fin M → (Fin m → Y), blockDistortion d m x ((C_of c).reconstruct x) ≤
        D₀ + Δ * ({c : Fin M → (Fin m → Y) | ∀ k : Fin M, c k ∉ Sx}.indicator
          (fun _ ↦ (1 : ℝ)) c) := fun c ↦ by
      by_cases hex : ∃ k : Fin M, (x, c k) ∈ G
      · obtain ⟨k, hk⟩ := hex
        have hnot : c ∉ {c : Fin M → (Fin m → Y) | ∀ k : Fin M, c k ∉ Sx} := by
          simp only [Set.mem_ofPred_eq, not_forall, not_not]; exact ⟨k, hk⟩
        rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]; exact (hC_min c x k).trans hk.1
      · have hmem : c ∈ {c : Fin M → (Fin m → Y) | ∀ k : Fin M, c k ∉ Sx} :=
          fun k hk ↦ hex ⟨k, hk⟩
        rw [Set.indicator_of_mem hmem, mul_one]
        exact (hblk_le x ((C_of c).reconstruct x)).trans hd_le_sum
    calc ∑ c, (codePMF c).toReal * blockDistortion d m x ((C_of c).reconstruct x)
        ≤ ∑ c, (codePMF c).toReal * (D₀ + Δ *
            ({c : Fin M → (Fin m → Y) | ∀ k : Fin M, c k ∉ Sx}.indicator (fun _ ↦ (1 : ℝ)) c)) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hpt_x c) ENNReal.toReal_nonneg
      _ = D₀ + Δ * (1 - A) ^ M := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, codePMF.sum_toReal_eq_one,
            one_mul, mul_left_comm (codePMF _).toReal Δ, ← Finset.mul_sum]
          congr 2; exact sum_pi_prod_indicator M m qₘ Sx
      _ ≤ D₀ + Δ * (1 - V + Real.exp (-(M : ℝ) * (2 : ℝ) ^ (-τ))) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hpow_le hΔ_nn) D₀
  have hPmiss_eq : 1 - (∑ x : Fin m → X, (pₘ x).toReal *
      ∑ y : Fin m → Y, if (x, y) ∈ G then (dmcExtend m W x y).toReal else 0) = Pmiss := by
    have hG_eq : (∑ x : Fin m → X, (pₘ x).toReal *
        ∑ y : Fin m → Y, if (x, y) ∈ G then (dmcExtend m W x y).toReal else 0) =
        ∑ z : (Fin m → X) × (Fin m → Y),
          G.indicator (fun z ↦ (channelJointPMF pₘ (dmcExtend m W) z).toReal) z := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hz : (x, y) ∈ G <;> simp [hz, channelJointPMF_apply, ENNReal.toReal_mul]
    have hsplit : (∑ z : (Fin m → X) × (Fin m → Y),
          G.indicator (fun z ↦ (channelJointPMF pₘ (dmcExtend m W) z).toReal) z) + Pmiss = 1 := by
      dsimp [Pmiss]; rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans
        (channelJointPMF pₘ (dmcExtend m W)).sum_toReal_eq_one
      by_cases hz : z ∈ G
      · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),
          add_zero]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem (Set.mem_compl hz), zero_add]
    linarith
  have havg_exp : (∑ c : Fin M → (Fin m → Y),
      (codePMF c).toReal * expectedBlockDistortion p d (C_of c)) ≤
      D₀ + Δ * (Pmiss + Real.exp (-(M : ℝ) * (2 : ℝ) ^ (-τ))) := by
    have hswap : (∑ c, (codePMF c).toReal * expectedBlockDistortion p d (C_of c)) =
        ∑ x : Fin m → X, (pₘ x).toReal *
          ∑ c, (codePMF c).toReal * blockDistortion d m x ((C_of c).reconstruct x) := by
      simp_rw [expectedBlockDistortion_def, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun c _ ↦ by dsimp [pₘ]; ring
    rw [hswap]
    refine (Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hexp_x x) ENNReal.toReal_nonneg).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, pₘ.sum_toReal_eq_one, one_mul,
      show (∑ x : Fin m → X, (pₘ x).toReal * (Δ * (1 - ∑ y : Fin m → Y,
          if (x, y) ∈ G then (dmcExtend m W x y).toReal else 0))) = Δ * Pmiss by
        simp_rw [mul_left_comm (pₘ _).toReal Δ, ← Finset.mul_sum, mul_sub, mul_one,
          Finset.sum_sub_distrib, pₘ.sum_toReal_eq_one, hPmiss_eq],
      ← Finset.sum_mul, pₘ.sum_toReal_eq_one, one_mul]
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le_rd codePMF havg_exp
  exact ⟨C_of c₀, hc₀⟩

/-- **Asymptotic rate-distortion achievability (Cover–Thomas Theorem 10.2.1)**: whenever `D` is
feasible (`(rdFeasibleChannels p d D).Nonempty`), `R > (erateDistortion p d D).toReal`, and
`ε > 0`, for all sufficiently large blocklengths `m` there exists an `(m, M)` source block code
of rate `(log₂ M) / m ≤ R` with expected per-letter distortion at most `D + ε`. -/
theorem eventually_exists_sourceBlockCode_expectedBlockDistortion_le
    [Fintype X] [Fintype Y] (p : PMF X) (d : X → Y → ℝ) {D R ε : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) (hR : (erateDistortion p d D).toReal < R)
    (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∃ M : ℕ, 1 ≤ M ∧ Real.logb 2 M / (m : ℝ) ≤ R ∧
      ∃ C : SourceBlockCode X Y m M, expectedBlockDistortion p d C ≤ D + ε := by
  obtain ⟨W, hW_feas, hW_eq⟩ := erateDistortion_attained hfeas
  have hIW_nonneg : 0 ≤ channelMutualInfo p W := channelMutualInfo_nonneg p W
  have hIW_eq : channelMutualInfo p W = (erateDistortion p d D).toReal := by
    rw [← hW_eq, ENNReal.toReal_ofReal hIW_nonneg]
  have hR_pos : 0 < R := lt_of_le_of_lt hIW_nonneg (hIW_eq ▸ hR)
  set δ : ℝ := (R - channelMutualInfo p W) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith [hIW_eq ▸ hR]
  let τ : ℕ → ℝ := fun m ↦ (m : ℝ) * (channelMutualInfo p W + δ)
  let M : ℕ → ℕ := fun m ↦ max 1 ⌊(2 : ℝ) ^ ((m : ℝ) * R)⌋₊
  have hM_ge1 : ∀ m, 1 ≤ M m := fun m ↦ le_max_left 1 _
  have hM_eq_floor : ∀ m : ℕ, M m = ⌊(2 : ℝ) ^ ((m : ℝ) * R)⌋₊ := fun m ↦ max_eq_right
    (Nat.le_floor <| by
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg m) hR_pos.le))
  have hM_rate : ∀ m : ℕ, 1 ≤ m → Real.logb 2 (M m) / (m : ℝ) ≤ R := fun m hm ↦ by
    have hM_le : (M m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R) := by
      rw [hM_eq_floor m]; exact Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr (hM_ge1 m)) (Real.rpow_pos_of_pos (by norm_num) _)).mpr hM_le
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr (by linarith)
  let D₀ : ℝ := expectedDistortion p W d + ε / 2
  have hD₀_le : D₀ ≤ D + ε / 2 := add_le_add hW_feas le_rfl
  let d_max : ℝ := ∑ x : X, ∑ y : Y, |d x y|
  let Δ : ℝ := max 0 (d_max - D₀)
  let V_d : ℝ := ∑ z : X × Y,
    (channelJointPMF p W z).toReal * (d z.1 z.2 - expectedDistortion p W d) ^ 2
  let Pmiss : ℕ → ℝ := fun m ↦ ∑ z : (Fin m → X) × (Fin m → Y),
    ({z : (Fin m → X) × (Fin m → Y) | blockDistortion d m z.1 z.2 ≤ D₀ ∧
      (dmcExtend m W z.1 z.2).toReal ≤
        (2 : ℝ) ^ (τ m) * (PMF.pi (fun _ ↦ channelOutputPMF p W) z.2).toReal})ᶜ.indicator
      (fun z ↦ (channelJointPMF (PMF.pi fun _ ↦ p) (dmcExtend m W) z).toReal) z
  have hPmiss_le : ∀ m : ℕ, 1 ≤ m →
      Pmiss m ≤ V_d / ((m : ℝ) * (ε / 2) ^ 2) + channelInfoVariance p W / ((m : ℝ) * δ ^ 2) :=
    fun m hm ↦ by
      have hc1 := rd_blockDistortion_tail_prob_le_chebyshev hm p W d (half_pos hε)
      have hc2 := rd_channelThresholdSet_upper_prob_le_chebyshev hm p W hδ
      set A₁ : Set ((Fin m → X) × (Fin m → Y)) := {z | blockDistortion d m z.1 z.2 ≤ D₀}
      set A₂ : Set ((Fin m → X) × (Fin m → Y)) :=
        {z | (dmcExtend m W z.1 z.2).toReal ≤
          (2 : ℝ) ^ (τ m) * (PMF.pi (fun _ ↦ channelOutputPMF p W) z.2).toReal}
      let f : (Fin m → X) × (Fin m → Y) → ℝ :=
        fun z ↦ (channelJointPMF (PMF.pi fun _ ↦ p) (dmcExtend m W) z).toReal
      have hA₁c : A₁ᶜ = {z | expectedDistortion p W d + ε / 2 < blockDistortion d m z.1 z.2} :=
        by ext z; simp [A₁, D₀]
      have hA₂c : A₂ᶜ = channelThresholdSet m p W (τ m) := by
        ext z; simp [A₂, mem_channelThresholdSet_iff]
      have hpt : ∀ z, (A₁ ∩ A₂)ᶜ.indicator f z ≤ A₁ᶜ.indicator f z + A₂ᶜ.indicator f z :=
        fun z ↦ by
          by_cases hz₁ : z ∈ A₁ <;> by_cases hz₂ : z ∈ A₂ <;>
            simp [hz₁, hz₂, f, ENNReal.toReal_nonneg]
      have hsum : Pmiss m ≤ ∑ z, (A₁ᶜ.indicator f z + A₂ᶜ.indicator f z) :=
        Finset.sum_le_sum fun z _ ↦ hpt z
      rw [Finset.sum_add_distrib, hA₁c, hA₂c] at hsum
      exact hsum.trans (add_le_add hc1 hc2)
  have hPmiss_tendsto : Filter.Tendsto Pmiss Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto
        (fun m : ℕ ↦ (V_d / (ε / 2) ^ 2 + channelInfoVariance p W / δ ^ 2) * (1 / (m : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := V_d / (ε / 2) ^ 2 + channelInfoVariance p W / δ ^ 2)).mul
        tendsto_one_div_atTop_nhds_zero_nat
      rwa [mul_zero] at h
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards with m
      exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact (hPmiss_le m hm).trans_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)
  have hexp_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ Real.exp (-(M m : ℝ) * (2 : ℝ) ^ (-τ m))) Filter.atTop (nhds 0) := by
    have hpow_top := tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 2 * δ))
    have hupper_tendsto : Filter.Tendsto
        (fun m : ℕ ↦ Real.exp (-((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * δ)) ^ m)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num) hpow_top))
    refine squeeze_zero (fun m ↦ (Real.exp_pos _).le) (fun m ↦ Real.exp_le_exp.mpr ?_)
      hupper_tendsto
    have hM_half : (2 : ℝ) ^ ((m : ℝ) * R) / 2 ≤ (M m : ℝ) := by
      have h1 : (2 : ℝ) ^ ((m : ℝ) * R) < (M m : ℝ) + 1 := by
        rw [hM_eq_floor m]; exact Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (M m : ℝ) := by exact_mod_cast hM_ge1 m
      linarith
    have heq : (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * δ)) ^ m =
        ((2 : ℝ) ^ ((m : ℝ) * R) / 2) * (2 : ℝ) ^ (-τ m) := by
      rw [one_div, div_eq_mul_inv, mul_right_comm ((2 : ℝ) ^ ((m : ℝ) * R)) (2 : ℝ)⁻¹ _,
        ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (2 * δ)) m,
        ← Real.rpow_mul (by norm_num), mul_comm (2 : ℝ)⁻¹ _]
      congr 2; dsimp [τ, δ]; ring
    have hmul : (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * δ)) ^ m ≤ (M m : ℝ) * (2 : ℝ) ^ (-τ m) :=
      heq.trans_le (mul_le_mul_of_nonneg_right hM_half (Real.rpow_nonneg (by norm_num) _))
    linarith
  have herr_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ Δ * (Pmiss m + Real.exp (-(M m : ℝ) * (2 : ℝ) ^ (-τ m))))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := Δ)).mul (hPmiss_tendsto.add hexp_tendsto)
    rwa [add_zero, mul_zero] at h
  have hev_small : ∀ᶠ m in Filter.atTop,
      Δ * (Pmiss m + Real.exp (-(M m : ℝ) * (2 : ℝ) ^ (-τ m))) ≤ ε / 2 :=
    herr_tendsto.eventually (Iic_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop 1, hev_small] with m hm hsmall
  have hτ_nn : 0 ≤ τ m := mul_nonneg (Nat.cast_nonneg m) (by linarith [hIW_nonneg, hδ])
  obtain ⟨C, hC⟩ := rd_random_code_bound hm (hM_ge1 m) p W d (ε := ε) (τ m) hτ_nn
  change expectedBlockDistortion p d C ≤
    D₀ + Δ * (Pmiss m + Real.exp (-(M m : ℝ) * (2 : ℝ) ^ (-τ m))) at hC
  exact ⟨M m, hM_ge1 m, hM_rate m hm, C, by linarith [hC, hD₀_le, hsmall]⟩

/-- **Rate-distortion achievability (Cover–Thomas Theorem 10.2.1)**: whenever `D` is feasible,
`R > (erateDistortion p d D).toReal`, and `ε > 0`, there exists a blocklength `m ≥ 1`, codebook
size `M ≥ 1` with rate `log₂ M / m ≤ R`, and `(m, M)` source block code `C` achieving expected
per-letter block distortion at most `D + ε`. -/
theorem exists_sourceBlockCode_expectedBlockDistortion_le
    [Fintype X] [Fintype Y] (p : PMF X) (d : X → Y → ℝ) {D R ε : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) (hR : (erateDistortion p d D).toReal < R)
    (hε : 0 < ε) :
    ∃ (m M : ℕ), 1 ≤ m ∧ 1 ≤ M ∧ Real.logb 2 M / (m : ℝ) ≤ R ∧
      ∃ C : SourceBlockCode X Y m M, expectedBlockDistortion p d C ≤ D + ε := by
  obtain ⟨m, hm, M, hM, hrate, C, hC⟩ := ((eventually_ge_atTop 1).and
    (eventually_exists_sourceBlockCode_expectedBlockDistortion_le p d hfeas hR hε)).exists
  exact ⟨m, M, hm, hM, hrate, C, hC⟩

end Achievability

/-! ### Joint source-channel coding and separation theorem -/

section JointSourceChannelSeparation

variable {X S_C S_hat Y : Type*}

/-- Deterministic `(m, n)` joint source-channel code connecting a length-`m` source block
`Fin m → X` to `n` uses of a channel `S_C → PMF S_hat` and reconstructing `Fin m → Y`. -/
@[ext]
structure JointSourceChannelCode (X S_C S_hat Y : Type*) (m n : ℕ) where
  /-- Source-to-channel encoder mapping length-`m` source blocks to length-`n` channel inputs. -/
  encoder : (Fin m → X) → (Fin n → S_C)
  /-- Channel-to-reconstruction decoder mapping length-`n` channel outputs to length-`m` blocks. -/
  decoder : (Fin n → S_hat) → (Fin m → Y)

/-- Expected per-letter block distortion achieved by `C : JointSourceChannelCode X S_C S_hat Y m n`
when transmitting an i.i.d.\ source `p^⊗m` across `dmcExtend n W`. -/
def jscExpectedDistortion [Fintype X] [Fintype S_hat] (p : PMF X) (d : X → Y → ℝ)
    (W : DiscreteChannel S_C S_hat) {m n : ℕ}
    (C : JointSourceChannelCode X S_C S_hat Y m n) : ℝ :=
  ∑ x : Fin m → X, ∑ y : Fin n → S_hat,
    (PMF.pi (fun _ : Fin m ↦ p) x).toReal * (dmcExtend n W (C.encoder x) y).toReal *
      blockDistortion d m x (C.decoder y)

/-- Definitional unfolding of `jscExpectedDistortion`. -/
lemma jscExpectedDistortion_def [Fintype X] [Fintype S_hat] (p : PMF X) (d : X → Y → ℝ)
    (W : DiscreteChannel S_C S_hat) {m n : ℕ}
    (C : JointSourceChannelCode X S_C S_hat Y m n) :
    jscExpectedDistortion p d W C = ∑ x : Fin m → X, ∑ y : Fin n → S_hat,
      (PMF.pi (fun _ : Fin m ↦ p) x).toReal * (dmcExtend n W (C.encoder x) y).toReal *
        blockDistortion d m x (C.decoder y) := by rfl

/-- Expressing `jscExpectedDistortion` as single-block `expectedDistortion` through the induced
end-to-end channel `fun x ↦ (dmcExtend n W (C.encoder x)).map C.decoder`. -/
theorem jscExpectedDistortion_eq_expectedDistortion [Fintype X] [Fintype Y] [Fintype S_hat]
    (p : PMF X) (d : X → Y → ℝ) (W : DiscreteChannel S_C S_hat) {m n : ℕ}
    (C : JointSourceChannelCode X S_C S_hat Y m n) :
    jscExpectedDistortion p d W C =
      expectedDistortion (PMF.pi fun _ : Fin m ↦ p)
        (fun x ↦ (dmcExtend n W (C.encoder x)).map C.decoder) (blockDistortion d m) := by
  rw [jscExpectedDistortion_def, expectedDistortion_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [mul_assoc (PMF.pi (fun _ : Fin m ↦ p) x).toReal, ← Finset.mul_sum]; congr 1
  exact sum_toReal_mul_comp_rd (dmcExtend n W (C.encoder x)) C.decoder (blockDistortion d m x)

/-- Modular separation bound: composing an `(m, M)` source block code `C_src` with an `(n, M)`
channel block code `C_ch` yields a joint source-channel code whose expected distortion exceeds
`expectedBlockDistortion p d C_src` by at most
`2 * (∑ x, ∑ y, |d x y|) * maxBlockError W C_ch`. -/
theorem jscExpectedDistortion_comp_le [Fintype X] [Fintype Y] [Fintype S_hat] {m n M : ℕ}
    (hm : 1 ≤ m) (p : PMF X) (d : X → Y → ℝ) (W : DiscreteChannel S_C S_hat)
    (C_src : SourceBlockCode X Y m M) (C_ch : ChannelBlockCode S_C S_hat n M) :
    jscExpectedDistortion p d W ⟨C_ch.encoder ∘ C_src.encoder, C_src.decoder ∘ C_ch.decoder⟩ ≤
      expectedBlockDistortion p d C_src +
        2 * (∑ x : X, ∑ y : Y, |d x y|) * maxBlockError W C_ch := by
  classical
  let d_max : ℝ := ∑ x : X, ∑ y : Y, |d x y|
  have hd_abs : ∀ x' y', |d x' y'| ≤ d_max := fun x' y' ↦
    (Finset.single_le_sum (f := fun y'' ↦ |d x' y''|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ y')).trans (Finset.single_le_sum (f := fun x'' ↦ ∑ y'', |d x'' y''|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x'))
  have hblk_abs : ∀ x y, |blockDistortion d m x y| ≤ d_max := fun x y ↦ by
    rw [blockDistortion_def, abs_div, Nat.abs_cast]
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr <| (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ hd_abs (x i) (y i)).trans_eq (by simp [mul_comm])
  have hblk_bd : ∀ x y₁ y₂, blockDistortion d m x y₁ - blockDistortion d m x y₂ ≤ 2 * d_max :=
    fun x y₁ y₂ ↦ by linarith [(abs_le.mp (hblk_abs x y₁)).2, (abs_le.mp (hblk_abs x y₂)).1]
  have hrow_le : ∀ x : Fin m → X,
      (∑ y : Fin n → S_hat, (dmcExtend n W (C_ch.encoder (C_src.encoder x)) y).toReal *
          blockDistortion d m x (C_src.decoder (C_ch.decoder y))) ≤
        blockDistortion d m x (C_src.reconstruct x) +
          2 * d_max * codeWordError W C_ch (C_src.encoder x) := fun x ↦ by
    have hpt : ∀ y : Fin n → S_hat,
        (dmcExtend n W (C_ch.encoder (C_src.encoder x)) y).toReal *
            blockDistortion d m x (C_src.decoder (C_ch.decoder y)) ≤
          (dmcExtend n W (C_ch.encoder (C_src.encoder x)) y).toReal *
              blockDistortion d m x (C_src.reconstruct x) +
            2 * d_max * (if C_ch.decoder y ≠ C_src.encoder x then
              (dmcExtend n W (C_ch.encoder (C_src.encoder x)) y).toReal else 0) := fun y ↦ by
      by_cases hdec : C_ch.decoder y = C_src.encoder x
      · simp [hdec]
      · simp only [hdec, ne_eq, not_false_eq_true, ↓reduceIte]
        have hmul := mul_le_mul_of_nonneg_left
          (hblk_bd x (C_src.decoder (C_ch.decoder y)) (C_src.reconstruct x))
          (ENNReal.toReal_nonneg (a := dmcExtend n W (C_ch.encoder (C_src.encoder x)) y))
        linarith
    refine (Finset.sum_le_sum fun y _ ↦ hpt y).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, codeWordError_def,
      (dmcExtend n W (C_ch.encoder (C_src.encoder x))).sum_toReal_eq_one, one_mul]
  rw [jscExpectedDistortion_def]
  simp_rw [mul_assoc (PMF.pi (fun _ : Fin m ↦ p) _).toReal, ← Finset.mul_sum]
  refine (Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (hrow_le x) ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← expectedBlockDistortion_def]; refine add_le_add_right ?_ _
  exact (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (codeWordError_le_maxBlockError W C_ch (C_src.encoder x)) (by positivity))
    ENNReal.toReal_nonneg).trans_eq <| by
      rw [← Finset.sum_mul, (PMF.pi fun _ : Fin m ↦ p).sum_toReal_eq_one, one_mul]

/-- **Joint source-channel separation converse**: for any `1 ≤ m`, `n`, and any joint
source-channel code `C : JointSourceChannelCode X S_C S_hat Y m n` operating across `W`,
`m * (erateDistortion p d (jscExpectedDistortion p d W C)).toReal ≤ n * infoCapacity W`. -/
theorem JointSourceChannelCode.mul_erateDistortion_le_mul_infoCapacity
    [Fintype X] [Fintype Y] [Nonempty Y] [Fintype S_C] [Fintype S_hat]
    {m n : ℕ} (hm : 1 ≤ m) (p : PMF X) (d : X → Y → ℝ) (W : DiscreteChannel S_C S_hat)
    (C : JointSourceChannelCode X S_C S_hat Y m n) :
    (m : ℝ) * (erateDistortion p d (jscExpectedDistortion p d W C)).toReal ≤
      (n : ℝ) * infoCapacity W := by
  let pₘ := PMF.pi fun _ : Fin m ↦ p
  let K : DiscreteChannel (Fin m → X) (Fin m → Y) :=
    fun x ↦ (dmcExtend n W (C.encoder x)).map C.decoder
  rw [jscExpectedDistortion_eq_expectedDistortion]
  calc (m : ℝ) * (erateDistortion p d (expectedDistortion pₘ K (blockDistortion d m))).toReal
      ≤ channelMutualInfo pₘ K := mul_erateDistortion_le_channelMutualInfo_block hm p d K
    _ ≤ channelMutualInfo pₘ (dmcExtend n W ∘ C.encoder) :=
        channelMutualInfo_map_le pₘ (dmcExtend n W ∘ C.encoder) C.decoder
    _ = channelMutualInfo (pₘ.map C.encoder) (dmcExtend n W) :=
        channelMutualInfo_comp_left pₘ (dmcExtend n W) C.encoder
    _ ≤ (n : ℝ) * infoCapacity W :=
        channelMutualInfo_dmcExtend_le_mul_infoCapacity n W (pₘ.map C.encoder)

/-- **Joint source-channel separation achievability (rate-ratio form)**: whenever `D` is feasible,
`0 < infoCapacity W`, `(erateDistortion p d D).toReal / infoCapacity W < R_ratio`, and `ε > 0`,
there exist blocklengths `1 ≤ m`, `1 ≤ n` with `(n : ℝ) / m ≤ R_ratio` and a joint
source-channel code achieving expected per-letter distortion at most `D + ε`. -/
theorem exists_jointSourceChannelCode_expectedBlockDistortion_le_of_div_lt
    [Fintype X] [Fintype Y] [Fintype S_C] [Nonempty S_C] [Fintype S_hat]
    (p : PMF X) (d : X → Y → ℝ) (W : DiscreteChannel S_C S_hat) {D R_ratio ε : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty) (hC_pos : 0 < infoCapacity W)
    (hratio : (erateDistortion p d D).toReal / infoCapacity W < R_ratio) (hε : 0 < ε) :
    ∃ (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧ (n : ℝ) / (m : ℝ) ≤ R_ratio ∧
      ∃ C : JointSourceChannelCode X S_C S_hat Y m n, jscExpectedDistortion p d W C ≤ D + ε := by
  classical
  set R_rd : ℝ := (erateDistortion p d D).toReal
  have hR_rd_nn : 0 ≤ R_rd := ENNReal.toReal_nonneg
  have hR_ratio_pos : 0 < R_ratio := lt_of_le_of_lt (div_nonneg hR_rd_nn hC_pos.le) hratio
  have hlt_div_ratio : R_rd / R_ratio < infoCapacity W :=
    (div_lt_iff₀ hR_ratio_pos).mpr (by linarith [(div_lt_iff₀ hC_pos).mp hratio])
  set R_c : ℝ := (R_rd / R_ratio + infoCapacity W) / 2
  have hR_c_gt : R_rd / R_ratio < R_c := by dsimp [R_c]; linarith
  have hR_c_pos : 0 < R_c := lt_of_le_of_lt (div_nonneg hR_rd_nn hR_ratio_pos.le) hR_c_gt
  have hR_c_lt : R_c < infoCapacity W := by dsimp [R_c]; linarith
  set R_s : ℝ := (R_rd + R_ratio * R_c) / 2
  have hprod_rc : R_rd < R_ratio * R_c := by
    calc R_rd = R_ratio * (R_rd / R_ratio) := by field_simp [hR_ratio_pos.ne']
      _ < R_ratio * R_c := mul_lt_mul_of_pos_left hR_c_gt hR_ratio_pos
  have hR_s_gt : R_rd < R_s := by dsimp [R_s]; linarith
  have hRs_div_lt : R_s / R_c < R_ratio := (div_lt_iff₀ hR_c_pos).mpr (by dsimp [R_s]; linarith)
  let n_of : ℕ → ℕ := fun m ↦ ⌊(m : ℝ) * R_ratio⌋₊
  have hn_le_ratio : ∀ m : ℕ, 1 ≤ m → (n_of m : ℝ) / (m : ℝ) ≤ R_ratio := fun m hm ↦ by
    refine (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr ?_
    dsimp [n_of]; rw [mul_comm (m : ℝ) R_ratio]
    exact Nat.floor_le (mul_nonneg hR_ratio_pos.le (Nat.cast_nonneg m))
  have hn_tendsto : Filter.Tendsto n_of Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro (b : ℕ)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (((b : ℝ) + 1) / R_ratio)
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hlt : (b : ℝ) < (m : ℝ) * R_ratio - 1 := by
      have := (div_lt_iff₀ hR_ratio_pos).mp (lt_of_lt_of_le hm₀ (Nat.cast_le.mpr hm)); linarith
    exact Nat.le_of_lt_succ (by
      exact_mod_cast (by linarith [Nat.lt_floor_add_one ((m : ℝ) * R_ratio)] :
        (b : ℝ) < (n_of m : ℝ) + 1))
  have hev_n1 : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ n_of m :=
    hn_tendsto.eventually (eventually_ge_atTop 1)
  have hev_rate_cmp : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * R_s ≤ (n_of m : ℝ) * R_c := by
    have h1 : ∀ᶠ m : ℕ in Filter.atTop, (1 / (m : ℝ)) ≤ R_ratio - R_s / R_c :=
      tendsto_one_div_atTop_nhds_zero_nat.eventually (Iic_mem_nhds (sub_pos.mpr hRs_div_lt))
    filter_upwards [eventually_ge_atTop 1, h1] with m hm hinv
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfloor : R_ratio * (m : ℝ) - 1 < (n_of m : ℝ) := by
      rw [mul_comm]; linarith [Nat.lt_floor_add_one ((m : ℝ) * R_ratio)]
    have hdiv : R_ratio - 1 / (m : ℝ) < (n_of m : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_pos, sub_mul, one_div_mul_cancel hm_pos.ne']; exact hfloor
    calc (m : ℝ) * R_s = (m : ℝ) * (R_s / R_c) * R_c := by field_simp [hR_c_pos.ne']
      _ ≤ (m : ℝ) * ((n_of m : ℝ) / (m : ℝ)) * R_c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hm_pos.le) hR_c_pos.le
      _ = (n_of m : ℝ) * R_c := by field_simp [hm_pos.ne']
  obtain ⟨_, M_c, C_ch, hMc_rate, hC_ch_tendsto⟩ :=
    isAchievableMaxRate_of_lt_infoCapacity hR_c_pos.le hR_c_lt
  let d_max : ℝ := ∑ x : X, ∑ y : Y, |d x y|
  have hev_ch_err : ∀ᶠ m : ℕ in Filter.atTop,
      2 * d_max * maxBlockError W (C_ch (n_of m)) ≤ ε / 2 := by
    have ht : Filter.Tendsto (fun m ↦ 2 * d_max * maxBlockError W (C_ch (n_of m)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * d_max)).mul (hC_ch_tendsto.comp hn_tendsto)
    exact ht.eventually (Iic_mem_nhds (half_pos hε))
  have hev_src := eventually_exists_sourceBlockCode_expectedBlockDistortion_le
    p d hfeas hR_s_gt (half_pos hε)
  obtain ⟨m, hm, hn1, hrate_cmp, hch_err, M_s, hMs1, hMs_rate, C_src, hC_src_dist⟩ :=
    ((eventually_ge_atTop 1).and (hev_n1.and (hev_rate_cmp.and (hev_ch_err.and hev_src)))).exists
  obtain ⟨hMc1, hMc_r⟩ := hMc_rate (n_of m) hn1
  have hMs_le_Mc : M_s ≤ M_c (n_of m) := by
    have h1 : Real.logb 2 M_s ≤ R_s * (m : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp hMs_rate
    have h2 : R_c * (n_of m : ℝ) ≤ Real.logb 2 (M_c (n_of m)) :=
      (le_div_iff₀ (Nat.cast_pos.mpr hn1)).mp hMc_r
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr hMs1) (Nat.cast_pos.mpr hMc1)).mp
      (by linarith [mul_comm (m : ℝ) R_s, mul_comm (n_of m : ℝ) R_c])
  let C_src' : SourceBlockCode X Y m (M_c (n_of m)) :=
    { encoder := fun x ↦ Fin.castLE hMs_le_Mc (C_src.encoder x)
      decoder := fun k ↦
        if hk : k.1 < M_s then C_src.decoder ⟨k.1, hk⟩ else C_src.decoder ⟨0, hMs1⟩ }
  have hreconst : ∀ x, C_src'.reconstruct x = C_src.reconstruct x := fun x ↦ by
    simp [C_src', (C_src.encoder x).isLt]
  have hC_src'_dist : expectedBlockDistortion p d C_src' ≤ D + ε / 2 := by
    simpa only [expectedBlockDistortion_def, hreconst] using hC_src_dist
  refine ⟨m, n_of m, hm, hn1, hn_le_ratio m hm,
    ⟨(C_ch (n_of m)).encoder ∘ C_src'.encoder, C_src'.decoder ∘ (C_ch (n_of m)).decoder⟩, ?_⟩
  have hcomp := jscExpectedDistortion_comp_le hm p d W C_src' (C_ch (n_of m))
  dsimp [d_max] at hch_err; linarith

/-- **Joint source-channel separation achievability**: whenever `D` is feasible,
`(erateDistortion p d D).toReal < infoCapacity W`, and `ε > 0`, there exist `1 ≤ m`, `1 ≤ n`
with `n ≤ m`, and a joint source-channel code `C : JointSourceChannelCode X S_C S_hat Y m n`
achieving expected per-letter block distortion at most `D + ε`. -/
theorem exists_jointSourceChannelCode_expectedBlockDistortion_le
    [Fintype X] [Fintype Y] [Fintype S_C] [Nonempty S_C] [Fintype S_hat]
    (p : PMF X) (d : X → Y → ℝ) (W : DiscreteChannel S_C S_hat) {D ε : ℝ}
    (hfeas : (rdFeasibleChannels p d D).Nonempty)
    (hsep : (erateDistortion p d D).toReal < infoCapacity W) (hε : 0 < ε) :
    ∃ (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧ n ≤ m ∧
      ∃ C : JointSourceChannelCode X S_C S_hat Y m n, jscExpectedDistortion p d W C ≤ D + ε := by
  have hC_pos : 0 < infoCapacity W := lt_of_le_of_lt ENNReal.toReal_nonneg hsep
  obtain ⟨m, n, hm, hn, hratio, C, hC⟩ :=
    exists_jointSourceChannelCode_expectedBlockDistortion_le_of_div_lt p d W hfeas hC_pos
      ((div_lt_one hC_pos).mpr hsep) hε
  have hnm : n ≤ m := Nat.cast_le.mp <|
    (div_le_one (Nat.cast_pos.mpr hm)).mp hratio
  exact ⟨m, n, hm, hn, hnm, C, hC⟩

end JointSourceChannelSeparation

/-! ### Non-degenerate `Bool` separation and converse witnesses -/

section Witnesses

private lemma qaryEntropyBase_two_eighth_lt_quarter :
    Real.qaryEntropyBase 2 (1 / 8) < Real.qaryEntropyBase 2 (1 / 4) := by
  rw [Real.qaryEntropyBase_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two]
  exact div_lt_div_of_pos_right
    (Real.binEntropy_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num))
    (Real.log_pos (by norm_num))

/-- Concrete joint source-channel achievability witness: transmitting a uniform `Bool` source under
Hamming distortion across `binarySymmetricChannel (1 / 8)` achieves expected distortion at most
`1 / 4 + 1 / 100` at rate `n ≤ m` because
`R_2(u_2, d_Ham, 1/4) = 1 - H_2(1/4) < 1 - H_2(1/8) = C(BSC(1/8))`. -/
theorem exists_bool_jointSourceChannelCode_bsc_achievable
    (h0 : (0 : ℝ) ≤ 1 / 8) (h1 : (1 / 8 : ℝ) ≤ 1) :
    ∃ (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧ n ≤ m ∧
      ∃ C : JointSourceChannelCode Bool Bool Bool Bool m n,
        jscExpectedDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool)
          (binarySymmetricChannel (1 / 8) h0 h1) C ≤ 1 / 4 + 1 / 100 := by
  have hfeas : (rdFeasibleChannels (PMF.uniformFintype Bool) (hammingDistortion Bool)
      (1 / 4)).Nonempty :=
    ⟨binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num), by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_binarySymmetricChannel_hamming]⟩
  have hrd : (erateDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool)
      (1 / 4)).toReal = 1 - Real.qaryEntropyBase 2 (1 / 4) := by
    rw [erateDistortion_uniformBool_hammingDistortion (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal]
    linarith [Real.qaryEntropyBase_lt_one (q := 2) (x := 1 / 4) (by decide)
      (by norm_num) (by norm_num) (by norm_num)]
  have hcap := infoCapacity_binarySymmetricChannel (1 / 8) h0 h1
  have hmono := qaryEntropyBase_two_eighth_lt_quarter
  exact exists_jointSourceChannelCode_expectedBlockDistortion_le
    (PMF.uniformFintype Bool) (hammingDistortion Bool) (binarySymmetricChannel (1 / 8) h0 h1)
    hfeas (by linarith) (by norm_num)

/-- Concrete joint source-channel converse witness: no rate-1 (`n = m ≥ 1`) joint source-channel
code transmitting a uniform `Bool` source across `binarySymmetricChannel (1 / 4)` can achieve
expected Hamming distortion `≤ 1 / 8`, because
`C(BSC(1/4)) = 1 - H_2(1/4) < 1 - H_2(1/8) = R_2(u_2, d_Ham, 1/8)`. -/
theorem not_exists_bool_rateOne_jointSourceChannelCode_bsc_quarter
    (h0 : (0 : ℝ) ≤ 1 / 4) (h1 : (1 / 4 : ℝ) ≤ 1) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ C : JointSourceChannelCode Bool Bool Bool Bool m m,
      1 / 8 < jscExpectedDistortion (PMF.uniformFintype Bool) (hammingDistortion Bool)
        (binarySymmetricChannel (1 / 4) h0 h1) C := by
  intro m hm C; by_contra! hle
  let u₂ := PMF.uniformFintype Bool
  let dH := hammingDistortion Bool
  let W := binarySymmetricChannel (1 / 4) h0 h1
  let D_C := jscExpectedDistortion u₂ dH W C
  have hne_top : erateDistortion u₂ dH D_C ≠ ⊤ := by
    rw [show D_C = expectedDistortion (PMF.pi fun _ : Fin m ↦ u₂)
      (fun x ↦ (dmcExtend m W (C.encoder x)).map C.decoder) (blockDistortion dH m) from
        jscExpectedDistortion_eq_expectedDistortion u₂ dH W C]
    exact ((erateDistortion_le_of_mem_rdFeasibleChannels
      (rdFeasibleChannels_expectedDistortion_block_nonempty hm u₂ dH _).some_mem).trans_lt
      ENNReal.ofReal_lt_top).ne
  have htoReal_le := ENNReal.toReal_mono hne_top (erateDistortion_antitone u₂ dH hle)
  have hrd : (erateDistortion u₂ dH (1 / 8)).toReal = 1 - Real.qaryEntropyBase 2 (1 / 8) := by
    rw [erateDistortion_uniformBool_hammingDistortion (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal]
    linarith [Real.qaryEntropyBase_lt_one (q := 2) (x := 1 / 8) (by decide)
      (by norm_num) (by norm_num) (by norm_num)]
  have hcap := infoCapacity_binarySymmetricChannel (1 / 4) h0 h1
  have hle_cap : (erateDistortion u₂ dH D_C).toReal ≤ infoCapacity W :=
    le_of_mul_le_mul_left (C.mul_erateDistortion_le_mul_infoCapacity hm u₂ dH W)
      (Nat.cast_pos.mpr hm)
  have hmono := qaryEntropyBase_two_eighth_lt_quarter
  linarith

end Witnesses

end InformationTheory

end
