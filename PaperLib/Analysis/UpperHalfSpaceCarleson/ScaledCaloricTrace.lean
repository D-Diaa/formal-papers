module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricBalakrishnanCarleson
public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricBlochBesov
public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricTraceExistence

/-!
# Unconditional Scaled Caloric Carleson Trace and Caloric Bloch Characterization

This module proves the full unconditional Theorem `\label{thm:uhc-caloric-trace}`(ii)–(iii) on an
arbitrary nontrivial finite-dimensional real inner product space `E`:

1. **Fractional heat extension `fractionalHeatExtension α g`**
   (`e^{tΔ} (-Δ)^{α/2} g := caloricBalakrishnanOp (-α) (heatExtension g)`):
   caloricity preservation on `ℒ_{2, n + 2α}(E)`
   (`isCaloricOnUpperHalfSpace_fractionalHeatExtension`), exact left inversion modulo additive
   constants (`caloricBalakrishnanOp_fractionalHeatExtension_eq`), and forward scaled caloric
   Carleson bound (`scaledCaloricCarlesonSeminorm_fractionalHeatExtension_le`,
   `memScaledCaloricCarleson_fractionalHeatExtension`).
2. **Converse scaled caloric Carleson trace and fractional heat representation**
   (`exists_memSquareCampanato_caloricBalakrishnanOp_eq_heatExtension_of_memScaledCaloricCarleson`):
   for every `α ∈ (-1, 1)` and `u ∈ 𝒯^{α, 2}(E × (0, ∞))`, there exist `g ∈ ℒ_{2, n + 2α}(E)` and
   `c : ℝ` such that `‖g‖_{ℒ_{2, n + 2α}} ≤ C(E, α) ‖u‖_{𝒯^{α, 2}}`,
   `caloricBalakrishnanOp α u x t = heatExtension g x t`, and
   `u x t = fractionalHeatExtension α g x t + c` for all `x : E` and `t > 0`.
3. **Two-sided seminorm equivalence on `ℒ_{2, n + 2α}(E)`**
   (`squareCampanatoSeminorm_le_scaledCaloricCarlesonSeminorm_fractionalHeatExtension`, pairing
   with `scaledCaloricCarlesonSeminorm_fractionalHeatExtension_le`):
   `‖fractionalHeatExtension α g‖_{𝒯^{α, 2}} ∼ ‖g‖_{ℒ_{2, n + 2α}}` for all `α ∈ (-1, 1)`.
4. **Full two-sided characterization of `𝒯^{α, 2}(E × (0, ∞))`**
   (`memScaledCaloricCarleson_iff_exists_memSquareCampanato_caloricBalakrishnan`): for all
   `α ∈ (-1, 1)`, `u ∈ 𝒯^{α, 2}` iff `u` equals `fractionalHeatExtension α g + c` on
   `E × (0, ∞)` for some `g ∈ ℒ_{2, n + 2α}(E)` and `c : ℝ`.
5. **Caloric Bloch characterizations (`β ∈ (0, 1)`)**
   (`caloricBlochSeminorm_fractionalHeatExtension_le`,
   `squareCampanatoSeminorm_le_caloricBlochSeminorm_fractionalHeatExtension`,
   `memCaloricBloch_iff_exists_memSquareCampanato_caloricBalakrishnan`,
   `memCaloricBloch_iff_exists_holderWith_caloricBalakrishnan`):
   `CB = 𝒯^{β, 2} = e^{tΔ} (-Δ)^{β/2} ℒ_{2, n + 2β} = e^{tΔ} (-Δ)^{β/2} Λ̇_β` modulo
   additive constants, with two-sided seminorm equivalence.

## Main declarations

* `MeasureTheory.fractionalHeatExtension`, `MeasureTheory.fractionalHeatExtension_def`,
  `MeasureTheory.fractionalHeatExtension_zero_param`,
  `MeasureTheory.isCaloricOnUpperHalfSpace_fractionalHeatExtension`,
  `MeasureTheory.caloricBalakrishnanOp_fractionalHeatExtension_eq`.
* `scaledCaloricCarlesonSeminorm_fractionalHeatExtension_le`,
  `memScaledCaloricCarleson_fractionalHeatExtension`,
  `squareCampanatoSeminorm_le_scaledCaloricCarlesonSeminorm_fractionalHeatExtension`,
  `exists_memSquareCampanato_caloricBalakrishnanOp_eq_heatExtension_of_memScaledCaloricCarleson`,
  `memScaledCaloricCarleson_iff_exists_memSquareCampanato_caloricBalakrishnan`.
* `MeasureTheory.caloricBlochSeminorm_fractionalHeatExtension_le`,
  `MeasureTheory.squareCampanatoSeminorm_le_caloricBlochSeminorm_fractionalHeatExtension`,
  `MeasureTheory.memCaloricBloch_iff_exists_memSquareCampanato_caloricBalakrishnan`,
  `MeasureTheory.memCaloricBloch_iff_exists_holderWith_caloricBalakrishnan`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma caloricBalakrishnanOp_congr_pos [Zero E] (β : ℝ) {v₁ v₂ : E → ℝ → ℝ}
    (h : ∀ (y : E) {s : ℝ}, 0 < s → v₁ y s = v₂ y s) (x : E) {t : ℝ} (ht : 0 < t) :
    caloricBalakrishnanOp β v₁ x t = caloricBalakrishnanOp β v₂ x t := by
  have hderiv (w : E) {σ : ℝ} (hσ : 0 < σ) :
      deriv (fun τ ↦ v₁ w τ) σ = deriv (fun τ ↦ v₂ w τ) σ :=
    Filter.EventuallyEq.deriv_eq <|
      eventually_of_mem (Ioi_mem_nhds hσ) fun τ hτ ↦ h w (mem_Ioi.mp hτ)
  rw [caloricBalakrishnanOp_def, caloricBalakrishnanOp_def]
  split_ifs with hpos hneg
  · rw [caloricBalakrishnanNeg_def, caloricBalakrishnanNeg_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [h x (by linarith [mem_Ioi.mp hs]), h 0 (by linarith [mem_Ioi.mp hs])]
  · rw [caloricBalakrishnanPos_def, caloricBalakrishnanPos_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hderiv x (by linarith [mem_Ioi.mp hs]), hderiv 0 (by linarith [mem_Ioi.mp hs])]
  · exact h x ht

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isCaloricOnUpperHalfSpace_of_eq_add_const {u w : E → ℝ → ℝ} {c : ℝ}
    (hw : IsCaloricOnUpperHalfSpace w)
    (heq : ∀ (x : E) {t : ℝ}, 0 < t → u x t = w x t + c) :
    IsCaloricOnUpperHalfSpace u := by
  have hwc : IsCaloricOnUpperHalfSpace (fun x t ↦ w x t + c) :=
    hw.add (isCaloricOnUpperHalfSpace_const c)
  refine ⟨hwc.1.congr fun z hz ↦ heq z.fst hz, fun x {t} ht ↦ ?_⟩
  have hdt : (fun s ↦ u x s) =ᶠ[𝓝 t] fun s ↦ w x s + c :=
    eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ heq x (mem_Ioi.mp hs)
  have hdx : (fun y ↦ u y t) = fun y ↦ w y t + c := funext fun y ↦ heq y ht
  rw [hdt.deriv_eq, hdx]
  exact hwc.2 x ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma spatialGradNormSq_of_eq_add_const {u w : E → ℝ → ℝ} {c : ℝ}
    (heq : ∀ (x : E) {t : ℝ}, 0 < t → u x t = w x t + c) (x : E) {t : ℝ} (ht : 0 < t) :
    spatialGradNormSq u x t = spatialGradNormSq w x t := by
  have hdx : (fun y ↦ u y t) = fun y ↦ w y t + c := funext fun y ↦ heq y ht
  rw [spatialGradNormSq_def, hdx, fderiv_add_const, spatialGradNormSq_def]

private lemma scaledCaloricCarlesonSeminorm_of_eq_add_const (α : ℝ) {u w : E → ℝ → ℝ} {c : ℝ}
    (heq : ∀ (x : E) {t : ℝ}, 0 < t → u x t = w x t + c) :
    scaledCaloricCarlesonSeminorm α u = scaledCaloricCarlesonSeminorm α w := by
  rw [scaledCaloricCarlesonSeminorm_def, scaledCaloricCarlesonSeminorm_def]
  congr 1
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [spatialGradNormSq_of_eq_add_const heq x ht.1]

private lemma memLp_two_ball_of_memSquareCampanato_cal [Nontrivial E] {α : ℝ} {g : E → ℝ}
    (hg : MemSquareCampanato α g) (x₀ : E) (R : ℝ) :
    MemLp g 2 (volume.restrict (ball x₀ R)) := by
  by_cases hR : 0 < R
  · set cB : ℝ := ⨍ z in ball x₀ R, g z
    have h1 : ENNReal.ofReal (R ^ (-((finrank ℝ E : ℝ) + 2 * α))) *
        ∫⁻ y in ball x₀ R, ‖g y - cB‖ₑ ^ (2 : ℝ) < ⊤ :=
      (le_squareCampanatoSeminorm_sq_ball (α := α) (f := g) x₀ hR).trans_lt
        (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hg.2.ne))
    have hlint : ∫⁻ y in ball x₀ R, ‖g y - cB‖ₑ ^ (2 : ℝ) < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'] at h1
        exact lt_irrefl ⊤ h1
    have hsub : MemLp (fun y ↦ g y - cB) 2 (volume.restrict (ball x₀ R)) :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by norm_num) (by norm_num)
        (hg.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const)).mpr
        (by simpa using hlint)
    have : Fact ((volume : Measure E) (ball x₀ R) < ⊤) := ⟨measure_ball_lt_top⟩
    exact (hsub.add (memLp_const cB)).congr_norm
      (hg.1.aestronglyMeasurable.restrict) (.of_forall fun y ↦ by simp)
  · rw [ball_eq_empty.mpr (not_lt.mp hR), Measure.restrict_empty]
    simp [MemLp]

private lemma norm_spatialGrad_le_of_memCaloricCarleson [Nontrivial E] {α : ℝ} {v : E → ℝ → ℝ}
    (hv : MemCaloricCarleson α v) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ v z τ) y‖ ≤ A * τ ^ ((α - 1) / 2) := by
  obtain ⟨C, hC, hbd⟩ := caloric_grad_interior_l2_bound (E := E) α
  refine ⟨Real.sqrt C * (caloricCarlesonSeminorm α v).toReal, by positivity, fun y {τ} hτ ↦ ?_⟩
  have h1 := hbd hv y hτ
  rw [spatialGradNormSq_def] at h1
  have hsq : C * τ ^ (α - 1) * (caloricCarlesonSeminorm α v).toReal ^ 2 =
      (Real.sqrt C * (caloricCarlesonSeminorm α v).toReal * τ ^ ((α - 1) / 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_natCast (τ ^ ((α - 1) / 2)) 2,
      ← Real.rpow_mul hτ.le, show (α - 1) / 2 * ((2 : ℕ) : ℝ) = α - 1 by push_cast; ring]
    ring
  rw [hsq] at h1
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2

end Helpers

/-! ### 1. Fractional Heat Extension (`e^{tΔ} (-Δ)^{α/2} g`) -/

section FractionalHeatExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Fractional heat extension** `e^{tΔ} (-Δ)^{α/2} g` on `E × (0, ∞)`, realized canonically via
the parabolic Balakrishnan operator applied to the heat extension:
`fractionalHeatExtension α g := caloricBalakrishnanOp (-α) (heatExtension g)`. -/
def fractionalHeatExtension (α : ℝ) (g : E → ℝ) (x : E) (t : ℝ) : ℝ :=
  caloricBalakrishnanOp (-α) (heatExtension g) x t

theorem fractionalHeatExtension_def (α : ℝ) (g : E → ℝ) (x : E) (t : ℝ) :
    fractionalHeatExtension α g x t = caloricBalakrishnanOp (-α) (heatExtension g) x t := rfl

@[simp] theorem fractionalHeatExtension_zero_param (g : E → ℝ) :
    fractionalHeatExtension 0 g = heatExtension g := by
  ext x t; simp [fractionalHeatExtension_def]

@[simp] theorem fractionalHeatExtension_zero (α : ℝ) (x : E) (t : ℝ) :
    fractionalHeatExtension α (0 : E → ℝ) x t = 0 := by
  have h0 : heatExtension (0 : E → ℝ) = 0 := by ext y s; simp
  simp [fractionalHeatExtension_def, h0]

/-- **Caloricity of `fractionalHeatExtension α g`**: for `[Nontrivial E]`, `α ∈ (-1, 1)`, and
`g ∈ ℒ_{2, n + 2α}(E)`, `fractionalHeatExtension α g` is caloric on `E × (0, ∞)`. -/
theorem isCaloricOnUpperHalfSpace_fractionalHeatExtension [Nontrivial E]
    {α : ℝ} (hα_lt : α < 1) {g : E → ℝ} (hg : MemSquareCampanato α g) :
    IsCaloricOnUpperHalfSpace (fractionalHeatExtension α g) := by
  have hv : MemCaloricCarleson α (heatExtension g) := memCaloricCarleson_heatExtension hα_lt hg
  obtain ⟨A, hA, hgrad⟩ := norm_spatialGrad_le_of_memCaloricCarleson hv
  exact isCaloricOnUpperHalfSpace_caloricBalakrishnanOp (α := -α) (γ := α) (A := A)
    (by linarith) (by linarith) hA hv.1 hgrad

/-- **Left inversion of `fractionalHeatExtension` modulo additive constants**: for `[Nontrivial E]`,
`α ∈ (-1, 1)`, and `g ∈ ℒ_{2, n + 2α}(E)`, there exists `c : ℝ` such that
`caloricBalakrishnanOp α (fractionalHeatExtension α g) x t = heatExtension g x t + c` for all
`x : E` and `t > 0`. -/
theorem caloricBalakrishnanOp_fractionalHeatExtension_eq [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {g : E → ℝ} (hg : MemSquareCampanato α g) :
    ∃ c : ℝ, ∀ (x : E) {t : ℝ}, 0 < t →
      caloricBalakrishnanOp α (fractionalHeatExtension α g) x t = heatExtension g x t + c := by
  have hv : MemCaloricCarleson α (heatExtension g) := memCaloricCarleson_heatExtension hα_lt hg
  obtain ⟨A, hA, hgrad⟩ := norm_spatialGrad_le_of_memCaloricCarleson hv
  have hinv := exists_eq_add_const_caloricBalakrishnanOp_neg_caloricBalakrishnanOp (α := -α)
    (γ := α) (A := A) (by linarith) (by linarith) hα_lt (by linarith) hA hv.1 hgrad
  rw [neg_neg] at hinv
  exact hinv

/-- **Forward scaled caloric Carleson bound for `fractionalHeatExtension`**
(`\label{thm:uhc-caloric-trace}`(ii), `\label{t41}`(ii)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
there exists `C > 0` depending only on `(E, α)` such that for every `g ∈ ℒ_{2, n + 2α}(E)`,
`scaledCaloricCarlesonSeminorm α (fractionalHeatExtension α g) ≤
  ENNReal.ofReal C * squareCampanatoSeminorm α g`. -/
theorem scaledCaloricCarlesonSeminorm_fractionalHeatExtension_le [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, MemSquareCampanato α g →
      scaledCaloricCarlesonSeminorm α (fractionalHeatExtension α g) ≤
        ENNReal.ofReal C * squareCampanatoSeminorm α g := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    scaledCaloricCarlesonSeminorm_caloricBalakrishnanOp_neg_le (E := E) hα_gt hα_lt
  obtain ⟨C₂, hC₂, hbd₂⟩ := caloricCarlesonSeminorm_heatExtension_le (E := E) hα_lt
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun {g} hg ↦ ?_⟩
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  exact (hbd₁ (isCaloricOnUpperHalfSpace_heatExtension hα_lt hg)).trans
    (mul_le_mul_right (hbd₂ hg) _)

/-- **Forward scaled caloric Carleson membership**: for `[Nontrivial E]` and `α ∈ (-1, 1)`,
`g ∈ ℒ_{2, n + 2α}(E)` implies `fractionalHeatExtension α g ∈ 𝒯^{α, 2}(E × (0, ∞))`. -/
theorem memScaledCaloricCarleson_fractionalHeatExtension [Nontrivial E]
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) {g : E → ℝ} (hg : MemSquareCampanato α g) :
    MemScaledCaloricCarleson α (fractionalHeatExtension α g) := by
  obtain ⟨C, _, hbd⟩ :=
    scaledCaloricCarlesonSeminorm_fractionalHeatExtension_le (E := E) hα_gt hα_lt
  exact ⟨isCaloricOnUpperHalfSpace_fractionalHeatExtension hα_lt hg,
    (hbd hg).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.2)⟩

end FractionalHeatExtension

/-! ### 2. Unconditional Scaled Caloric Carleson Trace (`\label{thm:uhc-caloric-trace}`(ii)) -/

section ScaledCaloricTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Unconditional converse scaled caloric Carleson trace and fractional heat representation**
(`\label{thm:uhc-caloric-trace}`(ii), `\label{t41}`(ii)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
there exists `C > 0` depending only on `(E, α)` such that for every `u ∈ 𝒯^{α, 2}(E × (0, ∞))`,
there exist `g ∈ ℒ_{2, n + 2α}(E)` and `c : ℝ` satisfying:
- `squareCampanatoSeminorm α g ≤ ENNReal.ofReal C * scaledCaloricCarlesonSeminorm α u`,
- `caloricBalakrishnanOp α u x t = heatExtension g x t` for all `x : E` and `t > 0`, and
- `u x t = fractionalHeatExtension α g x t + c` for all `x : E` and `t > 0`. -/
theorem exists_memSquareCampanato_caloricBalakrishnanOp_eq_heatExtension_of_memScaledCaloricCarleson
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, MemScaledCaloricCarleson α u →
      ∃ (g : E → ℝ) (c : ℝ), MemSquareCampanato α g ∧
        squareCampanatoSeminorm α g ≤ ENNReal.ofReal C * scaledCaloricCarlesonSeminorm α u ∧
        (∀ (x : E) {t : ℝ}, 0 < t → caloricBalakrishnanOp α u x t = heatExtension g x t) ∧
        (∀ (x : E) {t : ℝ}, 0 < t → u x t = fractionalHeatExtension α g x t + c) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    caloricBalakrishnanSeminorm_le_scaledCaloricCarlesonSeminorm (E := E) hα_gt hα_lt
  obtain ⟨C₂, hC₂, hbd₂⟩ :=
    squareCampanatoSeminorm_le_caloricCarlesonSeminorm_heatExtension (E := E) hα_gt hα_lt
  obtain ⟨C_cb, _, hcb⟩ := caloricBlochSeminorm_le_of_scaledCaloricCarlesonSeminorm (E := E) α
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun {u} hu ↦ ?_⟩
  have hCB : MemCaloricBloch u :=
    ⟨hu.1, (hcb hu.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩
  have hv_mem : MemCaloricCarleson α (caloricBalakrishnanOp α u) :=
    (memScaledCaloricCarleson_iff_memCaloricCarleson_caloricBalakrishnanOp hα_gt hα_lt hCB).mp hu
  obtain ⟨g, hg_mem, hg_eq⟩ :=
    exists_memSquareCampanato_heatExtension_eq_of_memCaloricCarleson hα_gt hα_lt hv_mem
  have hg_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hg_mem
  have hg_loc2 : ∀ (x₀ : E) (R : ℝ), MemLp g 2 (volume.restrict (ball x₀ R)) :=
    fun x₀ R ↦ memLp_two_ball_of_memSquareCampanato_cal hg_mem x₀ R
  have hsem_eq : caloricCarlesonSeminorm α (heatExtension g) = caloricBalakrishnanSeminorm α u := by
    rw [caloricBalakrishnanSeminorm_def, caloricCarlesonSeminorm_def, caloricCarlesonSeminorm_def]
    congr 1
    refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hdx : (fun y ↦ heatExtension g y t) = fun y ↦ caloricBalakrishnanOp α u y t :=
      funext fun y ↦ (hg_eq y ht.1).symm
    rw [spatialGradNormSq_def, spatialGradNormSq_def, hdx]
  have hg_sem_u :
      squareCampanatoSeminorm α g ≤
        ENNReal.ofReal (C₂ * C₁) * scaledCaloricCarlesonSeminorm α u := by
    rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]
    refine (hbd₂ hg_mem.1.aestronglyMeasurable hg_loc2 hg_tail).trans ?_
    rw [hsem_eq]
    exact mul_le_mul_right (hbd₁ hu.1) _
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (fun z ↦ u z τ) y‖ ≤ (caloricBlochSeminorm u).toReal * τ ^ (((0 : ℝ) - 1) / 2) :=
    fun y {τ} hτ ↦ by
      have h1 := (ENNReal.ofReal_le_iff_le_toReal hCB.2.ne).mp
        (le_caloricBlochSeminorm (u := u) y hτ)
      rw [sqrt_spatialGradNormSq] at h1
      have hpow : τ ^ (((0 : ℝ) - 1) / 2) = (Real.sqrt τ)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]; congr 1; ring
      rw [hpow, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.sqrt_pos.mpr hτ)).mpr (by linarith)
  obtain ⟨c₀, hc₀⟩ :=
    exists_eq_add_const_caloricBalakrishnanOp_neg_caloricBalakrishnanOp hα_gt hα_lt
      zero_lt_one (by linarith) ENNReal.toReal_nonneg hu.1 hgrad
  refine ⟨g, -c₀, hg_mem, hg_sem_u, hg_eq, fun x {t} ht ↦ ?_⟩
  have hcongr : caloricBalakrishnanOp (-α) (caloricBalakrishnanOp α u) x t =
      fractionalHeatExtension α g x t := by
    rw [fractionalHeatExtension_def]
    exact caloricBalakrishnanOp_congr_pos (-α) hg_eq x ht
  linarith [hc₀ x ht, hcongr]

/-- **Converse scaled caloric Carleson seminorm bound for `fractionalHeatExtension`**
(`\label{thm:uhc-caloric-trace}`(ii), `\label{t41}`(ii)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
there exists `C > 0` depending only on `(E, α)` such that for every `g ∈ ℒ_{2, n + 2α}(E)`,
`squareCampanatoSeminorm α g ≤ ENNReal.ofReal C *
  scaledCaloricCarlesonSeminorm α (fractionalHeatExtension α g)`. -/
theorem squareCampanatoSeminorm_le_scaledCaloricCarlesonSeminorm_fractionalHeatExtension
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, MemSquareCampanato α g →
      squareCampanatoSeminorm α g ≤
        ENNReal.ofReal C * scaledCaloricCarlesonSeminorm α (fractionalHeatExtension α g) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    caloricBalakrishnanSeminorm_le_scaledCaloricCarlesonSeminorm (E := E) hα_gt hα_lt
  obtain ⟨C₂, hC₂, hbd₂⟩ :=
    squareCampanatoSeminorm_le_caloricCarlesonSeminorm_heatExtension (E := E) hα_gt hα_lt
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun {g} hg ↦ ?_⟩
  have hv : MemCaloricCarleson α (heatExtension g) := memCaloricCarleson_heatExtension hα_lt hg
  have hg_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hg
  have hg_loc2 : ∀ (x₀ : E) (R : ℝ), MemLp g 2 (volume.restrict (ball x₀ R)) :=
    fun x₀ R ↦ memLp_two_ball_of_memSquareCampanato_cal hg x₀ R
  obtain ⟨A, hA, hgrad_v⟩ := norm_spatialGrad_le_of_memCaloricCarleson hv
  have hsem_eq : caloricCarlesonSeminorm α (heatExtension g) =
      caloricBalakrishnanSeminorm α (fractionalHeatExtension α g) := by
    rw [caloricBalakrishnanSeminorm_def, caloricCarlesonSeminorm_def, caloricCarlesonSeminorm_def]
    congr 1
    refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    congr 1
    have hinv := fderiv_caloricBalakrishnanOp_neg_caloricBalakrishnanOp (α := -α) (γ := α)
      (A := A) (by linarith) (by linarith) hα_lt (by linarith) hA hv.1 hgrad_v x ht.1
    rw [neg_neg] at hinv
    rw [spatialGradNormSq_def, spatialGradNormSq_def]
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ ‖L‖ ^ 2) hinv.symm
  rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]
  exact (hbd₂ hg.1.aestronglyMeasurable hg_loc2 hg_tail).trans
    (hsem_eq ▸ mul_le_mul_right
      (hbd₁ (isCaloricOnUpperHalfSpace_fractionalHeatExtension hα_lt hg)) _)

/-- **Full two-sided characterization of `𝒯^{α, 2}(E × (0, ∞))`**
(`\label{thm:uhc-caloric-trace}`(ii), `\label{t41}`(ii)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
`u` belongs to `𝒯^{α, 2}(E × (0, ∞))` if and only if there exist `g ∈ ℒ_{2, n + 2α}(E)` and
`c : ℝ` such that `u x t = fractionalHeatExtension α g x t + c` for all `x : E` and `t > 0`. -/
theorem memScaledCaloricCarleson_iff_exists_memSquareCampanato_caloricBalakrishnan
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) (u : E → ℝ → ℝ) :
    MemScaledCaloricCarleson α u ↔
      ∃ (g : E → ℝ) (c : ℝ), MemSquareCampanato α g ∧
        ∀ (x : E) {t : ℝ}, 0 < t → u x t = fractionalHeatExtension α g x t + c := by
  constructor
  · intro hu
    obtain ⟨_, _, hex⟩ :=
      exists_memSquareCampanato_caloricBalakrishnanOp_eq_heatExtension_of_memScaledCaloricCarleson
        (E := E) hα_gt hα_lt
    obtain ⟨g, c, hg, _, _, hu_eq⟩ := hex hu
    exact ⟨g, c, hg, hu_eq⟩
  · rintro ⟨g, c, hg, hu_eq⟩
    have hw : MemScaledCaloricCarleson α (fractionalHeatExtension α g) :=
      memScaledCaloricCarleson_fractionalHeatExtension hα_gt hα_lt hg
    exact ⟨isCaloricOnUpperHalfSpace_of_eq_add_const hw.1 hu_eq,
      (scaledCaloricCarlesonSeminorm_of_eq_add_const α hu_eq).trans_lt hw.2⟩

end ScaledCaloricTrace

/-! ### 3. Caloric Bloch Characterization (`\label{thm:uhc-caloric-trace}`(iii)) -/

section CaloricBlochTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Forward caloric Bloch bound for `fractionalHeatExtension`**
(`\label{thm:uhc-caloric-trace}`(iii), `\label{t41}`(iii)): for `[Nontrivial E]` and `β ∈ (0, 1)`,
there exists `C > 0` depending only on `(E, β)` such that for every `g ∈ ℒ_{2, n + 2β}(E)`,
`caloricBlochSeminorm (fractionalHeatExtension β g) ≤
  ENNReal.ofReal C * squareCampanatoSeminorm β g`. -/
theorem caloricBlochSeminorm_fractionalHeatExtension_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, MemSquareCampanato β g →
      caloricBlochSeminorm (fractionalHeatExtension β g) ≤
        ENNReal.ofReal C * squareCampanatoSeminorm β g := by
  obtain ⟨C₀, hC₀, hcb⟩ := caloricBlochSeminorm_le_of_scaledCaloricCarlesonSeminorm (E := E) β
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    scaledCaloricCarlesonSeminorm_fractionalHeatExtension_le (E := E) (by linarith) hβ1
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, fun {g} hg ↦ ?_⟩
  rw [ENNReal.ofReal_mul hC₀.le, mul_assoc]
  exact (hcb (isCaloricOnUpperHalfSpace_fractionalHeatExtension hβ1 hg)).trans
    (mul_le_mul_right (hbd₁ hg) _)

/-- **Converse caloric Bloch seminorm bound for `fractionalHeatExtension`**
(`\label{thm:uhc-caloric-trace}`(iii), `\label{t41}`(iii)): for `[Nontrivial E]` and `β ∈ (0, 1)`,
there exists `C > 0` depending only on `(E, β)` such that for every `g ∈ ℒ_{2, n + 2β}(E)`,
`squareCampanatoSeminorm β g ≤ ENNReal.ofReal C *
  caloricBlochSeminorm (fractionalHeatExtension β g)`. -/
theorem squareCampanatoSeminorm_le_caloricBlochSeminorm_fractionalHeatExtension
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, MemSquareCampanato β g →
      squareCampanatoSeminorm β g ≤
        ENNReal.ofReal C * caloricBlochSeminorm (fractionalHeatExtension β g) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    squareCampanatoSeminorm_le_scaledCaloricCarlesonSeminorm_fractionalHeatExtension
      (E := E) (by linarith) hβ1
  set C₂ : ℝ := Real.sqrt (volume.real (ball (0 : E) 1) / β)
  have hC₂_pos : 0 < C₂ := by
    dsimp only [C₂]
    refine Real.sqrt_pos_of_pos (div_pos ?_ hβ0)
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂_pos, fun {g} hg ↦ ?_⟩
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  exact (hbd₁ hg).trans (mul_le_mul_right
    (scaledCaloricCarlesonSeminorm_le_of_caloricBlochSeminorm hβ0 (fractionalHeatExtension β g)) _)

/-- **Caloric Bloch Campanato–Sobolev trace characterization (`β ∈ (0, 1)`)**
(`\label{thm:uhc-caloric-trace}`(iii), `\label{t41}`(iii)): for `[Nontrivial E]` and `β ∈ (0, 1)`,
`u ∈ CB(E × (0, ∞))` if and only if there exist `g ∈ ℒ_{2, n + 2β}(E)` and `c : ℝ` such that
`u x t = fractionalHeatExtension β g x t + c` for all `x : E` and `t > 0`. -/
theorem memCaloricBloch_iff_exists_memSquareCampanato_caloricBalakrishnan
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (u : E → ℝ → ℝ) :
    MemCaloricBloch u ↔
      ∃ (g : E → ℝ) (c : ℝ), MemSquareCampanato β g ∧
        ∀ (x : E) {t : ℝ}, 0 < t → u x t = fractionalHeatExtension β g x t + c := by
  rw [← memScaledCaloricCarleson_iff_memCaloricBloch hβ0,
    memScaledCaloricCarleson_iff_exists_memSquareCampanato_caloricBalakrishnan (by linarith) hβ1 u]

/-- **Caloric Bloch Hölder trace characterization (`β ∈ (0, 1)`)**
(`\label{thm:uhc-caloric-trace}`(iii), `\label{t41}`(iii)): for `[Nontrivial E]` and `β ∈ (0, 1)`
(`β : ℝ≥0`), `u ∈ CB(E × (0, ∞))` if and only if there exist `K : ℝ≥0`, a globally `β`-Hölder
function `g : E → ℝ`, and `c : ℝ` such that
`u x t = fractionalHeatExtension (β : ℝ) g x t + c` for all `x : E` and `t > 0`. -/
theorem memCaloricBloch_iff_exists_holderWith_caloricBalakrishnan
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : (β : ℝ) < 1) (u : E → ℝ → ℝ) :
    MemCaloricBloch u ↔
      ∃ (K : ℝ≥0) (g : E → ℝ) (c : ℝ), HolderWith K β g ∧
        ∀ (x : E) {t : ℝ}, 0 < t → u x t = fractionalHeatExtension (β : ℝ) g x t + c := by
  have hβ0_real : (0 : ℝ) < (β : ℝ) := hβ0
  rw [memCaloricBloch_iff_exists_memSquareCampanato_caloricBalakrishnan hβ0_real hβ1 u]
  constructor
  · rintro ⟨g₀, c, hg₀, hu_eq⟩
    obtain ⟨K, g, hhold, hae⟩ :=
      (memSquareCampanato_iff_exists_holderWith_ae_eq hβ0 hg₀.1).mp hg₀
    have hp_eq : ∀ (y : E) {s : ℝ}, 0 < s → heatExtension g₀ y s = heatExtension g y s := by
      intro y s _
      rw [heatExtension_def, heatExtension_def]
      exact integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    have hfhe_eq : ∀ (x : E) {t : ℝ}, 0 < t →
        fractionalHeatExtension (β : ℝ) g₀ x t =
          fractionalHeatExtension (β : ℝ) g x t := fun x {t} ht ↦ by
      rw [fractionalHeatExtension_def, fractionalHeatExtension_def]
      exact caloricBalakrishnanOp_congr_pos (-(β : ℝ)) hp_eq x ht
    exact ⟨K, g, c, hhold, fun x {t} ht ↦ (hu_eq x ht).trans (by rw [hfhe_eq x ht])⟩
  · rintro ⟨K, g, c, hhold, hu_eq⟩
    have hg_loc : LocallyIntegrable g volume := (hhold.continuous hβ0).locallyIntegrable
    have hg_mem : MemSquareCampanato (β : ℝ) g :=
      (memSquareCampanato_iff_exists_holderWith_ae_eq hβ0 hg_loc).mpr ⟨K, g, hhold, .rfl⟩
    exact ⟨g, c, hg_mem, hu_eq⟩

end CaloricBlochTrace

end MeasureTheory
