module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.BalakrishnanCarlesonConverse
public import PaperLib.Analysis.UpperHalfSpaceCarleson.BalakrishnanFourier
public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicScaling
public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicTraceConverse

/-!
# Unconditional Scaled Harmonic Carleson Trace and Harmonic Bloch Characterization

This module proves the full unconditional Theorem `\label{thm:uhc-scaled-harmonic}`(i)–(ii) on an
arbitrary nontrivial finite-dimensional real inner product space `E`:

1. **Converse scaled harmonic Carleson trace and fractional Poisson representation**
   (`exists_memSquareCampanato_balakrishnanOp_eq_poissonExtension_of_memScaledHarmonicCarleson`):
   for every `α ∈ (-1, 1)` and `u ∈ ℋ^{α, 2}(E × (0, ∞))`, there exist `g ∈ ℒ_{2, n + 2α}(E)` and
   `c : ℝ` such that `‖g‖_{ℒ_{2, n + 2α}} ≤ C(E, α) ‖u‖_{ℋ^{α, 2}}`,
   `balakrishnanOp α u x t = poissonExtension g x t`, and
   `u x t = fractionalPoissonExtension α g x t + c` for all `x : E` and `t > 0`.
2. **Two-sided seminorm equivalence on `ℒ_{2, n + 2α}(E)`**
   (`squareCampanatoSeminorm_le_scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension`, pairing
   with `scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension_le`):
   `‖fractionalPoissonExtension α g‖_{ℋ^{α, 2}} ∼ ‖g‖_{ℒ_{2, n + 2α}}` for all `α ∈ (-1, 1)`.
3. **Full two-sided characterization of `ℋ^{α, 2}(E × (0, ∞))`**
   (`memScaledHarmonicCarleson_iff_exists_memSquareCampanato_balakrishnan`): for all `α ∈ (-1, 1)`,
   `u ∈ ℋ^{α, 2}` iff `u` equals `fractionalPoissonExtension α g + c` on `E × (0, ∞)` for some
   `g ∈ ℒ_{2, n + 2α}(E)` and `c : ℝ`.
4. **Harmonic Bloch characterizations (`β ∈ (0, 1)`)**
   (`memHarmonicBloch_iff_exists_memSquareCampanato_balakrishnan`,
   `memHarmonicBloch_iff_exists_holderWith_balakrishnan`,
   `harmonicBlochSeminorm_fractionalPoissonExtension_le`,
   `squareCampanatoSeminorm_le_harmonicBlochSeminorm_fractionalPoissonExtension`):
   `HB = ℋ^{β, 2} = e^{-t√(-Δ)} (-Δ)^{β/2} ℒ_{2, n + 2β} = e^{-t√(-Δ)} (-Δ)^{β/2} Λ̇_β` modulo
   additive constants, with two-sided seminorm equivalence.

## Main declarations

* `exists_memSquareCampanato_balakrishnanOp_eq_poissonExtension_of_memScaledHarmonicCarleson`,
  `squareCampanatoSeminorm_le_scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension`,
  `memScaledHarmonicCarleson_iff_exists_memSquareCampanato_balakrishnan`.
* `harmonicBlochSeminorm_fractionalPoissonExtension_le`,
  `squareCampanatoSeminorm_le_harmonicBlochSeminorm_fractionalPoissonExtension`,
  `memHarmonicBloch_iff_exists_memSquareCampanato_balakrishnan`,
  `memHarmonicBloch_iff_exists_holderWith_balakrishnan`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma balakrishnanOp_congr_pos [Zero E] (β : ℝ) {v₁ v₂ : E → ℝ → ℝ}
    (h : ∀ (y : E) {s : ℝ}, 0 < s → v₁ y s = v₂ y s) (x : E) {t : ℝ} (ht : 0 < t) :
    balakrishnanOp β v₁ x t = balakrishnanOp β v₂ x t := by
  have hderiv (w : E) {σ : ℝ} (hσ : 0 < σ) :
      deriv (fun τ ↦ v₁ w τ) σ = deriv (fun τ ↦ v₂ w τ) σ :=
    Filter.EventuallyEq.deriv_eq <|
      eventually_of_mem (Ioi_mem_nhds hσ) fun τ hτ ↦ h w (mem_Ioi.mp hτ)
  rw [balakrishnanOp_def, balakrishnanOp_def]
  split_ifs with hpos hneg
  · rw [balakrishnanNeg_def, balakrishnanNeg_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [h x (by linarith [mem_Ioi.mp hs]), h 0 (by linarith [mem_Ioi.mp hs])]
  · rw [balakrishnanPos_def, balakrishnanPos_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hderiv x (by linarith [mem_Ioi.mp hs]), hderiv 0 (by linarith [mem_Ioi.mp hs])]
  · exact h x ht

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isHarmonicOnUpperHalfSpace_of_eq_add_const {u w : E → ℝ → ℝ} {c : ℝ}
    (hw : IsHarmonicOnUpperHalfSpace w)
    (heq : ∀ (x : E) {t : ℝ}, 0 < t → u x t = w x t + c) :
    IsHarmonicOnUpperHalfSpace u := by
  have hwc : IsHarmonicOnUpperHalfSpace (fun x t ↦ w x t + c) :=
    hw.add (isHarmonicOnUpperHalfSpace_const c)
  rw [isHarmonicOnUpperHalfSpace_iff] at hwc ⊢
  intro z hz
  exact (harmonicAt_congr_nhds (eventually_of_mem ((isOpen_upperHalfSpaceSet E).mem_nhds hz)
    fun p hp ↦ heq p.fst hp)).mpr (hwc z hz)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma totalGradNormSq_of_eq_add_const {u w : E → ℝ → ℝ} {c : ℝ}
    (heq : ∀ (x : E) {t : ℝ}, 0 < t → u x t = w x t + c) (x : E) {t : ℝ} (ht : 0 < t) :
    totalGradNormSq u x t = totalGradNormSq w x t := by
  have hev : toUpperHalfSpace u =ᶠ[𝓝 (WithLp.toLp 2 (x, t))]
      toUpperHalfSpace (fun y s ↦ w y s + c) :=
    eventually_of_mem ((isOpen_upperHalfSpaceSet E).mem_nhds (mem_upperHalfSpaceSet_iff.mpr ht))
      fun p hp ↦ heq p.fst hp
  rw [totalGradNormSq_def, hev.fderiv_eq, ← totalGradNormSq_def, totalGradNormSq_add_const]

private lemma scaledHarmonicCarlesonSeminorm_of_eq_add_const (α : ℝ) {u w : E → ℝ → ℝ} {c : ℝ}
    (heq : ∀ (x : E) {t : ℝ}, 0 < t → u x t = w x t + c) :
    scaledHarmonicCarlesonSeminorm α u = scaledHarmonicCarlesonSeminorm α w := by
  rw [scaledHarmonicCarlesonSeminorm_def, scaledHarmonicCarlesonSeminorm_def]
  congr 1
  refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [totalGradNormSq_of_eq_add_const heq x ht.1]

private lemma memLp_two_ball_of_memSquareCampanato [Nontrivial E] {α : ℝ} {g : E → ℝ}
    (hg : MemSquareCampanato α g) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    MemLp g 2 (volume.restrict (ball x₀ R)) := by
  set cB : ℝ := ⨍ z in ball x₀ R, g z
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

end Helpers

/-! ### 1. Unconditional scaled harmonic Carleson trace (`\label{thm:uhc-scaled-harmonic}`(i)) -/

section ScaledHarmonicTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Unconditional converse scaled harmonic Carleson trace and fractional Poisson representation**
(`\label{thm:uhc-scaled-harmonic}`(i), `\label{t31}`(i)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
there exists `C > 0` depending only on `(E, α)` such that for every `u ∈ ℋ^{α, 2}(E × (0, ∞))`,
there exist `g ∈ ℒ_{2, n + 2α}(E)` and `c : ℝ` satisfying:
- `squareCampanatoSeminorm α g ≤ ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm α u`,
- `balakrishnanOp α u x t = poissonExtension g x t` for all `x : E` and `t > 0`, and
- `u x t = fractionalPoissonExtension α g x t + c` for all `x : E` and `t > 0`. -/
theorem exists_memSquareCampanato_balakrishnanOp_eq_poissonExtension_of_memScaledHarmonicCarleson
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : E → ℝ → ℝ}, MemScaledHarmonicCarleson α u →
      ∃ (g : E → ℝ) (c : ℝ), MemSquareCampanato α g ∧
        squareCampanatoSeminorm α g ≤ ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm α u ∧
        (∀ (x : E) {t : ℝ}, 0 < t → balakrishnanOp α u x t = poissonExtension g x t) ∧
        (∀ (x : E) {t : ℝ}, 0 < t → u x t = fractionalPoissonExtension α g x t + c) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    balakrishnanCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm (E := E) hα_gt hα_lt
  obtain ⟨C₂, hC₂, hex₂⟩ :=
    exists_memSquareCampanato_poissonExtension_eq_of_memHarmonicCarleson (E := E) hα_gt hα_lt
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun {u} hu ↦ ?_⟩
  have hHB : MemHarmonicBloch u :=
    ⟨hu.1, (harmonicBlochSeminorm_le_scaledHarmonicCarlesonSeminorm α hu.1).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩
  have hv_mem : MemHarmonicCarleson α (balakrishnanOp α u) :=
    (memScaledHarmonicCarleson_iff_memHarmonicCarleson_balakrishnanOp hα_gt hα_lt hHB).mp hu
  obtain ⟨g, hg_mem, hg_sem, hg_eq⟩ := hex₂ hv_mem
  have hg_sem_u :
      squareCampanatoSeminorm α g ≤
        ENNReal.ofReal (C₂ * C₁) * scaledHarmonicCarlesonSeminorm α u := by
    rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]
    exact hg_sem.trans (mul_le_mul_right (hbd₁ hu.1) _)
  have hgrad : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, τ))‖ ≤
        (harmonicBlochSeminorm u).toReal * τ ^ ((0 : ℝ) - 1) := by
    intro y τ hτ
    have h1 :=
      (ENNReal.ofReal_le_iff_le_toReal hHB.2.ne).mp (le_harmonicBlochSeminorm (u := u) y hτ)
    rw [sqrt_totalGradNormSq] at h1
    rw [show (0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ hτ).mpr (by linarith)
  obtain ⟨c₀, hc₀⟩ := exists_eq_add_const_balakrishnanOp_neg_balakrishnanOp hα_gt hα_lt
    zero_lt_one (by linarith) ENNReal.toReal_nonneg hu.1 hgrad
  refine ⟨g, -c₀, hg_mem, hg_sem_u, hg_eq, fun x {t} ht ↦ ?_⟩
  have hcongr : balakrishnanOp (-α) (balakrishnanOp α u) x t =
      fractionalPoissonExtension α g x t := by
    rw [fractionalPoissonExtension_def]
    exact balakrishnanOp_congr_pos (-α) hg_eq x ht
  linarith [hc₀ x ht, hcongr]

/-- **Converse scaled harmonic Carleson seminorm bound for `fractionalPoissonExtension`**
(`\label{thm:uhc-scaled-harmonic}`(i), `\label{t31}`(i)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
there exists `C > 0` depending only on `(E, α)` such that for every `g ∈ ℒ_{2, n + 2α}(E)`,
`squareCampanatoSeminorm α g ≤ ENNReal.ofReal C *
  scaledHarmonicCarlesonSeminorm α (fractionalPoissonExtension α g)`. -/
theorem squareCampanatoSeminorm_le_scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, MemSquareCampanato α g →
      squareCampanatoSeminorm α g ≤
        ENNReal.ofReal C * scaledHarmonicCarlesonSeminorm α (fractionalPoissonExtension α g) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    balakrishnanCarlesonSeminorm_le_scaledHarmonicCarlesonSeminorm (E := E) hα_gt hα_lt
  obtain ⟨C₂, hC₂, hbd₂⟩ :=
    squareCampanatoSeminorm_le_harmonicCarlesonSeminorm_poissonExtension (E := E) hα_gt hα_lt
  refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun {g} hg ↦ ?_⟩
  have hv : MemHarmonicCarleson α (poissonExtension g) :=
    memHarmonicCarleson_poissonExtension hα_lt hg
  have hg_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato hα_lt hg
  have hg_loc2 : ∀ (x₀ : E) {R : ℝ}, 0 < R → MemLp g 2 (volume.restrict (ball x₀ R)) :=
    fun x₀ {R} hR ↦ memLp_two_ball_of_memSquareCampanato hg x₀ hR
  set K_grad : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 2 * α + 2) /
    volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))
  have hgrad_v : ∀ (y : E) {τ : ℝ}, 0 < τ →
      ‖fderiv ℝ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (y, τ))‖ ≤
        (K_grad * (harmonicCarlesonSeminorm α (poissonExtension g)).toReal) * τ ^ (α - 1) := by
    intro y τ hτ
    have hle := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hv.1 y hτ
    rw [← ENNReal.ofReal_toReal hv.2.ne, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    rw [← sqrt_totalGradNormSq]
    exact hle.trans_eq (by dsimp [K_grad]; ring)
  have hsem_eq : harmonicCarlesonSeminorm α (poissonExtension g) =
      balakrishnanCarlesonSeminorm α (fractionalPoissonExtension α g) := by
    rw [balakrishnanCarlesonSeminorm_def, fractionalPoissonExtension_def,
      harmonicCarlesonSeminorm_def, harmonicCarlesonSeminorm_def]
    congr 1
    refine iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball fun x _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    congr 2
    have hinv := fderiv_balakrishnanOp_neg_balakrishnanOp (α := -α) (γ := α)
      (A := K_grad * (harmonicCarlesonSeminorm α (poissonExtension g)).toReal)
      (by linarith) (by linarith) hα_lt (by linarith) (by positivity) hv.1 hgrad_v x ht.1
    rw [neg_neg] at hinv
    rw [totalGradNormSq_def, totalGradNormSq_def, hinv]
  rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]
  exact (hbd₂ hg.1.aestronglyMeasurable hg_loc2 hg_tail hv).trans
    (hsem_eq ▸ mul_le_mul_right
      (hbd₁ (isHarmonicOnUpperHalfSpace_fractionalPoissonExtension hα_lt hg)) _)

/-- **Full two-sided characterization of `ℋ^{α, 2}(E × (0, ∞))`**
(`\label{thm:uhc-scaled-harmonic}`(i), `\label{t31}`(i)): for `[Nontrivial E]` and `α ∈ (-1, 1)`,
`u` belongs to `ℋ^{α, 2}(E × (0, ∞))` if and only if there exist `g ∈ ℒ_{2, n + 2α}(E)` and
`c : ℝ` such that `u x t = fractionalPoissonExtension α g x t + c` for all `x : E` and `t > 0`. -/
theorem memScaledHarmonicCarleson_iff_exists_memSquareCampanato_balakrishnan
    {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) (u : E → ℝ → ℝ) :
    MemScaledHarmonicCarleson α u ↔
      ∃ (g : E → ℝ) (c : ℝ), MemSquareCampanato α g ∧
        ∀ (x : E) {t : ℝ}, 0 < t → u x t = fractionalPoissonExtension α g x t + c := by
  constructor
  · intro hu
    obtain ⟨_, _, hex⟩ :=
      exists_memSquareCampanato_balakrishnanOp_eq_poissonExtension_of_memScaledHarmonicCarleson
        (E := E) hα_gt hα_lt
    obtain ⟨g, c, hg, _, _, hu_eq⟩ := hex hu
    exact ⟨g, c, hg, hu_eq⟩
  · rintro ⟨g, c, hg, hu_eq⟩
    have hw : MemScaledHarmonicCarleson α (fractionalPoissonExtension α g) :=
      memScaledHarmonicCarleson_fractionalPoissonExtension hα_gt hα_lt hg
    exact ⟨isHarmonicOnUpperHalfSpace_of_eq_add_const hw.1 hu_eq,
      (scaledHarmonicCarlesonSeminorm_of_eq_add_const α hu_eq).trans_lt hw.2⟩

end ScaledHarmonicTrace

/-! ### 2. Harmonic Bloch characterization (`\label{thm:uhc-scaled-harmonic}`(ii)) -/

section HarmonicBlochTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Forward harmonic Bloch bound for `fractionalPoissonExtension`**
(`\label{thm:uhc-scaled-harmonic}`(ii), `\label{t31}`(ii)): for `[Nontrivial E]` and `β ∈ (0, 1)`,
there exists `C > 0` depending only on `(E, β)` such that for every `g ∈ ℒ_{2, n + 2β}(E)`,
`harmonicBlochSeminorm (fractionalPoissonExtension β g) ≤
  ENNReal.ofReal C * squareCampanatoSeminorm β g`. -/
theorem harmonicBlochSeminorm_fractionalPoissonExtension_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, MemSquareCampanato β g →
      harmonicBlochSeminorm (fractionalPoissonExtension β g) ≤
        ENNReal.ofReal C * squareCampanatoSeminorm β g := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension_le (E := E) (by linarith) hβ1
  set C₀ : ℝ := Real.sqrt (max ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ) + 4 * β + 2))
    ((2 : ℝ) ^ (2 * (finrank ℝ E : ℝ))) / volume.real (ball (0 : WithLp 2 (E × ℝ)) 1))
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    refine Real.sqrt_pos_of_pos (div_pos (lt_of_lt_of_le (by positivity) (le_max_right _ _)) ?_)
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C₀ * C₁, mul_pos hC₀_pos hC₁, fun {g} hg ↦ ?_⟩
  rw [ENNReal.ofReal_mul hC₀_pos.le, mul_assoc]
  exact (harmonicBlochSeminorm_le_scaledHarmonicCarlesonSeminorm β
    (isHarmonicOnUpperHalfSpace_fractionalPoissonExtension hβ1 hg)).trans
      (mul_le_mul_right (hbd₁ hg) _)

/-- **Converse harmonic Bloch seminorm bound for `fractionalPoissonExtension`**
(`\label{thm:uhc-scaled-harmonic}`(ii), `\label{t31}`(ii)): for `[Nontrivial E]` and `β ∈ (0, 1)`,
there exists `C > 0` depending only on `(E, β)` such that for every `g ∈ ℒ_{2, n + 2β}(E)`,
`squareCampanatoSeminorm β g ≤ ENNReal.ofReal C *
  harmonicBlochSeminorm (fractionalPoissonExtension β g)`. -/
theorem squareCampanatoSeminorm_le_harmonicBlochSeminorm_fractionalPoissonExtension
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : E → ℝ}, MemSquareCampanato β g →
      squareCampanatoSeminorm β g ≤
        ENNReal.ofReal C * harmonicBlochSeminorm (fractionalPoissonExtension β g) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    squareCampanatoSeminorm_le_scaledHarmonicCarlesonSeminorm_fractionalPoissonExtension
      (E := E) (by linarith) hβ1
  set C₂ : ℝ := Real.sqrt (volume.real (ball (0 : E) 1) / (2 * β))
  have hC₂_pos : 0 < C₂ := by
    dsimp only [C₂]
    refine Real.sqrt_pos_of_pos (div_pos ?_ (by positivity))
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂_pos, fun {g} hg ↦ ?_⟩
  rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
  exact (hbd₁ hg).trans (mul_le_mul_right
    (scaledHarmonicCarlesonSeminorm_le_harmonicBlochSeminorm hβ0 (fractionalPoissonExtension β g))
    _)

/-- **Harmonic Bloch Campanato–Sobolev trace characterization (`β ∈ (0, 1)`)**
(`\label{thm:uhc-scaled-harmonic}`(ii), `\label{t31}`(ii)): for `[Nontrivial E]` and `β ∈ (0, 1)`,
`u ∈ HB(E × (0, ∞))` if and only if there exist `g ∈ ℒ_{2, n + 2β}(E)` and `c : ℝ` such that
`u x t = fractionalPoissonExtension β g x t + c` for all `x : E` and `t > 0`. -/
theorem memHarmonicBloch_iff_exists_memSquareCampanato_balakrishnan
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (u : E → ℝ → ℝ) :
    MemHarmonicBloch u ↔
      ∃ (g : E → ℝ) (c : ℝ), MemSquareCampanato β g ∧
        ∀ (x : E) {t : ℝ}, 0 < t → u x t = fractionalPoissonExtension β g x t + c := by
  rw [← memScaledHarmonicCarleson_iff_memHarmonicBloch hβ0 u,
    memScaledHarmonicCarleson_iff_exists_memSquareCampanato_balakrishnan (by linarith) hβ1 u]

/-- **Harmonic Bloch Hölder trace characterization (`β ∈ (0, 1)`)**
(`\label{thm:uhc-scaled-harmonic}`(ii), `\label{t31}`(ii)): for `[Nontrivial E]` and `β ∈ (0, 1)`
(`β : ℝ≥0`), `u ∈ HB(E × (0, ∞))` if and only if there exist `K : ℝ≥0`, a globally `β`-Hölder
function `g : E → ℝ`, and `c : ℝ` such that
`u x t = fractionalPoissonExtension (β : ℝ) g x t + c` for all `x : E` and `t > 0`. -/
theorem memHarmonicBloch_iff_exists_holderWith_balakrishnan
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : (β : ℝ) < 1) (u : E → ℝ → ℝ) :
    MemHarmonicBloch u ↔
      ∃ (K : ℝ≥0) (g : E → ℝ) (c : ℝ), HolderWith K β g ∧
        ∀ (x : E) {t : ℝ}, 0 < t → u x t = fractionalPoissonExtension (β : ℝ) g x t + c := by
  have hβ0_real : (0 : ℝ) < (β : ℝ) := hβ0
  rw [memHarmonicBloch_iff_exists_memSquareCampanato_balakrishnan hβ0_real hβ1 u]
  constructor
  · rintro ⟨g₀, c, hg₀, hu_eq⟩
    obtain ⟨K, g, hhold, hae⟩ :=
      (memSquareCampanato_iff_exists_holderWith_ae_eq hβ0 hg₀.1).mp hg₀
    have hp_eq : ∀ (y : E) {s : ℝ}, 0 < s → poissonExtension g₀ y s = poissonExtension g y s := by
      intro y s _
      rw [poissonExtension_def, poissonExtension_def]
      exact integral_congr_ae (hae.mono fun z hz ↦ by dsimp only; rw [hz])
    have hfpe_eq : ∀ (x : E) {t : ℝ}, 0 < t →
        fractionalPoissonExtension (β : ℝ) g₀ x t =
          fractionalPoissonExtension (β : ℝ) g x t := fun x {t} ht ↦ by
      rw [fractionalPoissonExtension_def, fractionalPoissonExtension_def]
      exact balakrishnanOp_congr_pos (-(β : ℝ)) hp_eq x ht
    exact ⟨K, g, c, hhold, fun x {t} ht ↦ (hu_eq x ht).trans (by rw [hfpe_eq x ht])⟩
  · rintro ⟨K, g, c, hhold, hu_eq⟩
    have hg_loc : LocallyIntegrable g volume := (hhold.continuous hβ0).locallyIntegrable
    have hg_mem : MemSquareCampanato (β : ℝ) g :=
      (memSquareCampanato_iff_exists_holderWith_ae_eq hβ0 hg_loc).mpr ⟨K, g, hhold, .rfl⟩
    exact ⟨g, c, hg_mem, hu_eq⟩

end HarmonicBlochTrace

end MeasureTheory
