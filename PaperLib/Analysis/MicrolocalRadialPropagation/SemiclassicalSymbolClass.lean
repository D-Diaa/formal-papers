module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalDiffeo
public import TauCeti.Analysis.Pseudodifferential.Symbol.Basic
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv

/-!
# Scalar Uniform Semiclassical Symbol Class

We define the scalar uniform symbol class `IsUnifSymbol m b` on $\mathbb{R}^d \times \mathbb{R}^d$
directly via `TauCeti.mixedDeriv`, establish closure under algebraic operations, differentiation,
spatial rescaling `scaleX`, and inversion of globally elliptic symbols (`inv_of_lower_bound`), and
define the recursive integration-by-parts symbol combinator `ibpTerm`.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.IsUnifSymbol`: scalar uniform symbol class
  $S^m_{1,0}(\mathbb{R}^d \times \mathbb{R}^d)$ defined via `TauCeti.mixedDeriv`, with algebraic
  closure (`isUnifSymbol_zero`, `IsUnifSymbol.add`, `IsUnifSymbol.neg`, `IsUnifSymbol.sub`,
  `IsUnifSymbol.smul`, `isUnifSymbol_list_sum`, `IsUnifSymbol.mono`, `IsUnifSymbol.mul`,
  `IsUnifSymbol.conj`), basic examples (`isUnifSymbol_ofSpatial`, `isUnifSymbol_coord`,
  `isUnifSymbol_bracketPow`), and negative witness `not_isUnifSymbol_spatialCoord`.
- `Microlocal.SemiclassicalAnalysis.scaleX`, `Microlocal.SemiclassicalAnalysis.spatialDeriv`,
  `Microlocal.SemiclassicalAnalysis.mulIxi`: spatial rescaling, spatial differentiation, and
  frequency multiplication by $i \xi_j$, with symbol-class closure (`isUnifSymbol_scaleX`,
  `IsUnifSymbol.spatialDeriv`, `IsUnifSymbol.freqDeriv`, `IsUnifSymbol.mulIxi`).
- `Microlocal.SemiclassicalAnalysis.IsUnifSymbol.inv_of_lower_bound`: closure under pointwise
  inversion of globally elliptic uniform symbols.
- `Microlocal.SemiclassicalAnalysis.ibpTerm`: recursive integration-by-parts symbol combinator for
  commuting coordinate derivatives through right-quantized rescaled symbols, with order
  preservation (`isUnifSymbol_ibpTerm`) and open-set vanishing (`ibpTerm_vanish_on_open`).
-/

public section

noncomputable section

open MeasureTheory Real Finset ContinuousLinearMap Set Filter
open scoped RealInnerProductSpace ENNReal NNReal ContDiff Topology

namespace Microlocal

namespace SemiclassicalAnalysis

section UnifSymbol

variable {d : ℕ}
/-- Scalar uniform symbol class $S^m_{1,0}(\mathbb{R}^d \times \mathbb{R}^d)$ defined directly
on `TauCeti.mixedDeriv`. -/
@[expose] def IsUnifSymbol (m : ℝ)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) : Prop :=
  ContDiff ℝ ∞ b ∧ ∀ α β : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
    ‖TauCeti.mixedDeriv α β b x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

/-- Spatial rescaling `scaleX h b (w, ξ) = b (h • w, ξ)`. -/
@[expose] def scaleX (h : ℝ)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ :=
  fun p ↦ b (h • p.1, p.2)

/-- Pointwise evaluation of the spatially rescaled symbol `scaleX h b`. -/
@[simp] lemma scaleX_apply (h : ℝ)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    scaleX h b p = b (h • p.1, p.2) := rfl

/-- Spatial derivative `∂_{x_j}` of a phase-space function. -/
@[expose] def spatialDeriv (j : Fin d)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ :=
  fun p ↦ TauCeti.coordinateDeriv [j] (fun y ↦ b (y, p.2)) p.1

/-- Unfolding identity for the spatial coordinate derivative `spatialDeriv j b`. -/
lemma spatialDeriv_def (j : Fin d)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    spatialDeriv j b p = TauCeti.coordinateDeriv [j] (fun y ↦ b (y, p.2)) p.1 := rfl

/-- Frequency multiplication by `i * ξ_j`. -/
@[expose] def mulIxi (j : Fin d)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ :=
  fun p ↦ (Complex.I * (p.2 j : ℂ)) * b p

/-- Pointwise evaluation of `mulIxi j b`. -/
@[simp] lemma mulIxi_apply (j : Fin d)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    mulIxi j b p = (Complex.I * (p.2 j : ℂ)) * b p := rfl

/-- The zero function belongs to `IsUnifSymbol m` for every real order `m`. -/
lemma isUnifSymbol_zero (m : ℝ) :
    IsUnifSymbol (d := d) m 0 :=
  ⟨contDiff_const, fun α β ↦ ⟨0, le_rfl, fun x ξ ↦ by
    rw [TauCeti.mixedDeriv_zero, norm_zero, zero_mul]⟩⟩

/-- Uniform symbols of order `m` are closed under pointwise addition. -/
lemma IsUnifSymbol.add {m : ℝ}
    {a b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m a) (hb : IsUnifSymbol m b) :
    IsUnifSymbol m (a + b) := by
  refine ⟨ha.1.add hb.1, fun α β ↦ ?_⟩
  obtain ⟨Ca, hCa, hba⟩ := ha.2 α β
  obtain ⟨Cb, hCb, hbb⟩ := hb.2 α β
  exact ⟨Ca + Cb, add_nonneg hCa hCb, fun x ξ ↦
    TauCeti.norm_mixedDeriv_add_le ha.1 hb.1 (hba x ξ) (hbb x ξ)⟩

/-- Uniform symbols of order `m` are closed under pointwise negation. -/
lemma IsUnifSymbol.neg {m : ℝ}
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m a) : IsUnifSymbol m (-a) := by
  refine ⟨ha.1.neg, fun α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 α β
  exact ⟨C, hC, fun x ξ ↦ by rw [TauCeti.mixedDeriv_neg, norm_neg]; exact hb x ξ⟩

/-- Uniform symbols of order `m` are closed under pointwise subtraction. -/
lemma IsUnifSymbol.sub {m : ℝ}
    {a b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m a) (hb : IsUnifSymbol m b) :
    IsUnifSymbol m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

/-- Uniform symbols of order `m` are closed under complex scalar multiplication. -/
lemma IsUnifSymbol.smul {m : ℝ} (c : ℂ)
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m a) : IsUnifSymbol m (c • a) := by
  refine ⟨ha.1.const_smul c, fun α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 α β
  exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x ξ ↦
    TauCeti.norm_mixedDeriv_smul_le c (hb x ξ)⟩

/-- A finite list sum of uniform symbols of order `m` is a uniform symbol of order `m`. -/
lemma isUnifSymbol_list_sum {m : ℝ} {ι : Type*} (L : List ι)
    {f : ι → TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hf : ∀ i ∈ L, IsUnifSymbol m (f i)) :
    IsUnifSymbol m (fun p ↦ (L.map fun i ↦ f i p).sum) := by
  induction L with
  | nil => exact isUnifSymbol_zero (d := d) m
  | cons a as ih =>
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih fun i hi ↦ hf i (List.mem_cons_of_mem a hi)
    simpa [Pi.add_def] using h1.add h2

/-- Order monotonicity of the uniform symbol class: `IsUnifSymbol m₁ a` implies
`IsUnifSymbol m₂ a` whenever `m₁ ≤ m₂`. -/
lemma IsUnifSymbol.mono {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂)
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m₁ a) : IsUnifSymbol m₂ a := by
  refine ⟨ha.1, fun α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 α β
  refine ⟨C, hC, fun x ξ ↦ (hb x ξ).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith)

/-- The pointwise product of uniform symbols of orders `m₁` and `m₂` is a uniform symbol of
order `m₁ + m₂`. -/
lemma IsUnifSymbol.mul {m₁ m₂ : ℝ}
    {a b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m₁ a) (hb : IsUnifSymbol m₂ b) :
    IsUnifSymbol (m₁ + m₂) (fun p ↦ a p * b p) := by
  refine ⟨ha.1.mul hb.1, fun α β ↦ ?_⟩
  choose Ca hCa hba using ha.2
  choose Cb hCb hbb using hb.2
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  let K : ℝ := ‖B‖ * (β.sublists'.revzip.map fun t ↦
    (α.sublists'.revzip.map fun s ↦ Ca s.1 t.1 * Cb s.2 t.2).sum).sum
  have hK : 0 ≤ K := by
    refine mul_nonneg (norm_nonneg B) (List.sum_nonneg fun _ h ↦ ?_)
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
    exact List.sum_nonneg fun _ h' ↦ by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 h'
      exact mul_nonneg (hCa _ _) (hCb _ _)
  refine ⟨K, hK, fun x ξ ↦ ?_⟩
  exact B.norm_mixedDeriv_le_of_bilinear ha.1 hb.1 α β
    (fun s t _ ↦ hba s t x ξ) (fun s t _ ↦ hbb s t x ξ)

/-- Uniform symbols of order `m` are closed under pointwise complex conjugation. -/
lemma IsUnifSymbol.conj {m : ℝ}
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m a) :
    IsUnifSymbol m (fun p ↦ starRingEnd ℂ (a p)) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have heq : (fun p ↦ starRingEnd ℂ (a p)) = L ∘ a := rfl
  refine ⟨L.contDiff.comp ha.1, fun α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 α β
  refine ⟨C, hC, fun x ξ ↦ ?_⟩
  rw [heq, L.mixedDeriv_comp_left ha.1 α β x ξ]
  simpa [L] using hb x ξ

/-- A spatial $C_b^\infty$ function pulled back to phase space via `(x, ξ) ↦ f x` belongs to
`IsUnifSymbol 0`. -/
lemma isUnifSymbol_ofSpatial {f : TauCeti.CoordinateSpace d → ℂ} (hf : IsCbSmooth f) :
    IsUnifSymbol 0 (fun p ↦ f p.1) := by
  refine ⟨hf.1.comp contDiff_fst, fun α β ↦ ?_⟩
  by_cases hβ : β = []
  · subst hβ
    obtain ⟨C, hC, hbd⟩ := hf.2 α.length
    refine ⟨C, hC, fun x ξ ↦ ?_⟩
    rw [TauCeti.mixedDeriv_nil_comp_fst]
    have h1 := TauCeti.norm_coordinateDeriv_le α (hf.1.of_le (by exact_mod_cast le_top)) x
    simpa using h1.trans (hbd x)
  · refine ⟨0, le_rfl, fun x ξ ↦ ?_⟩
    rw [TauCeti.mixedDeriv_comp_fst f α hβ, norm_zero, zero_mul]

private lemma coordinateDeriv_clm_eq_zero (L : TauCeti.CoordinateSpace d →L[ℝ] ℂ) :
    ∀ γ : List (Fin d), 2 ≤ γ.length → TauCeti.coordinateDeriv γ L = 0
  | [], h => by simp at h
  | [_], h => by simp at h
  | [i, k], _ => by
    funext ξ
    have h1 : TauCeti.coordinateDeriv [k] L = fun _ ↦ L (EuclideanSpace.single k 1) := by
      funext η
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, L.fderiv]
    rw [TauCeti.coordinateDeriv_cons, h1, fderiv_const_apply]
    rfl
  | i :: k :: r :: rest, _ => by
    have ih := coordinateDeriv_clm_eq_zero L (k :: r :: rest) (by simp)
    funext ξ
    rw [TauCeti.coordinateDeriv_cons, ih]
    change (fderiv ℝ (fun _ ↦ (0 : ℂ)) ξ) (EuclideanSpace.single i 1) = 0
    rw [fderiv_const_apply]; rfl

/-- The frequency coordinate function `(x, ξ) ↦ (ξ j : ℂ)` belongs to `IsUnifSymbol 1`. -/
lemma isUnifSymbol_coord (j : Fin d) :
    IsUnifSymbol (d := d) 1 (fun p ↦ (p.2 j : ℂ)) := by
  let L : TauCeti.CoordinateSpace d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hfun : (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦ (p.2 j : ℂ)) =
      fun p ↦ L p.2 := rfl
  refine ⟨L.contDiff.comp contDiff_snd, fun α β ↦ ?_⟩
  by_cases hα : α = []
  · subst hα
    rcases β with _ | ⟨i, β'⟩
    · refine ⟨1, zero_le_one, fun x ξ ↦ ?_⟩
      rw [hfun, TauCeti.mixedDeriv_nil_comp_snd, TauCeti.coordinateDeriv_nil]
      change ‖(ξ j : ℂ)‖ ≤ 1 * (1 + ‖ξ‖ ^ 2) ^ ((1 - (([] : List (Fin d)).length : ℝ)) / 2)
      simp only [Complex.norm_real, Real.norm_eq_abs, List.length_nil, CharP.cast_eq_zero,
        sub_zero, one_mul]
      have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
      have h2 : ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2) := by
        calc ‖ξ‖ = √(‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
          _ ≤ √(1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      simpa [Real.sqrt_eq_rpow] using h1.trans h2
    · rcases β' with _ | ⟨k, β''⟩
      · refine ⟨‖L‖, norm_nonneg L, fun x ξ ↦ ?_⟩
        rw [hfun, TauCeti.mixedDeriv_nil_comp_snd]
        have h1 := TauCeti.norm_coordinateDeriv_le [i]
          (L.contDiff.of_le (by exact_mod_cast le_top)) ξ
        simpa [norm_iteratedFDeriv_one, L.fderiv] using h1
      · refine ⟨0, le_rfl, fun x ξ ↦ ?_⟩
        rw [hfun, TauCeti.mixedDeriv_nil_comp_snd]
        rw [coordinateDeriv_clm_eq_zero L (i :: k :: β'') (by simp)]
        simp
  · refine ⟨0, le_rfl, fun x ξ ↦ ?_⟩
    rw [hfun, TauCeti.mixedDeriv_comp_snd L hα, norm_zero, zero_mul]

/-- For any nonzero scale `c : ℝ` and order `m : ℝ`, the Japanese-bracket power
`(x, ξ) ↦ (1 + ‖c • ξ‖ ^ 2) ^ (m / 2)` belongs to `IsUnifSymbol m`. -/
lemma isUnifSymbol_bracketPow {c : ℝ} (hc : c ≠ 0) (m : ℝ) :
    IsUnifSymbol (d := d) m
      (fun p ↦ (((1 + ‖c • p.2‖ ^ 2) ^ (m / 2) : ℝ) : ℂ)) := by
  let g : TauCeti.CoordinateSpace d → ℝ := fun ξ ↦ (1 + ‖c • ξ‖ ^ 2) ^ (m / 2)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.add ((contDiff_id.const_smul c).norm_sq ℝ)).rpow_const_of_ne
      fun ξ ↦ by positivity
  have hfun : (fun p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
      (((1 + ‖c • p.2‖ ^ 2) ^ (m / 2) : ℝ) : ℂ)) = fun p ↦ (Complex.ofRealCLM ∘ g) p.2 := rfl
  refine ⟨(Complex.ofRealCLM.contDiff.comp hg).comp contDiff_snd, fun α β ↦ ?_⟩
  by_cases hα : α = []
  · subst hα
    obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le
      (E := TauCeti.CoordinateSpace d) hc (m / 2) β.length
    refine ⟨max C 0, le_max_right C 0, fun x ξ ↦ ?_⟩
    rw [hfun, TauCeti.mixedDeriv_nil_comp_snd,
      Complex.ofRealCLM.coordinateDeriv_comp_left β (hg.of_le (by exact_mod_cast le_top)) ξ,
      Complex.ofRealCLM_apply, Complex.norm_real]
    have h1 := TauCeti.norm_coordinateDeriv_le β (hg.of_le (by exact_mod_cast le_top)) ξ
    have h2 : (m / 2 - (β.length : ℝ) / 2) = (m - (β.length : ℝ)) / 2 := by ring
    calc ‖TauCeti.coordinateDeriv β g ξ‖
        ≤ ‖iteratedFDeriv ℝ β.length g ξ‖ := h1
      _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2 - (β.length : ℝ) / 2) := hC ξ
      _ ≤ max C 0 * (1 + ‖ξ‖ ^ 2) ^ ((m - (β.length : ℝ)) / 2) := by
          rw [h2]; exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  · refine ⟨0, le_rfl, fun x ξ ↦ ?_⟩
    rw [hfun, TauCeti.mixedDeriv_comp_snd _ hα, norm_zero, zero_mul]

/-- Differentiating a uniform symbol of order `m` in a spatial coordinate preserves order `m`. -/
lemma IsUnifSymbol.spatialDeriv {m : ℝ} (j : Fin d)
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m a) :
    IsUnifSymbol m (spatialDeriv j a) := by
  refine ⟨ha.1.coordinateDeriv_fst [j], fun α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 (α ++ [j]) β
  refine ⟨C, hC, fun x ξ ↦ ?_⟩
  change ‖TauCeti.mixedDeriv α β
    (fun p ↦ TauCeti.coordinateDeriv [j] (fun y ↦ a (y, p.2)) p.1) x ξ‖ ≤ _
  rw [TauCeti.mixedDeriv_coordinateDeriv_fst ha.1 α β j x ξ]
  exact hb x ξ

/-- Differentiating a uniform symbol of order `m` in a frequency coordinate lowers its order to
`m - 1`. -/
lemma IsUnifSymbol.freqDeriv {m : ℝ} (j : Fin d)
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m a) :
    IsUnifSymbol (m - 1)
      (fun p ↦ TauCeti.coordinateDeriv [j] (fun η ↦ a (p.1, η)) p.2) := by
  refine ⟨ha.1.coordinateDeriv_snd [j], fun α β ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := ha.2 α (β ++ [j])
  refine ⟨C, hC, fun x ξ ↦ ?_⟩
  rw [TauCeti.mixedDeriv_coordinateDeriv_snd α β j a x ξ]
  convert hb x ξ using 3
  simp [List.length_append]
  ring

/-- Multiplying a uniform symbol of order `m` by `i * ξ_j` raises its order to `m + 1`. -/
lemma IsUnifSymbol.mulIxi {m : ℝ} (j : Fin d)
    {a : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (ha : IsUnifSymbol m a) :
    IsUnifSymbol (m + 1) (mulIxi j a) := by
  have h1 : IsUnifSymbol (d := d) 1 (fun p ↦ Complex.I * (p.2 j : ℂ)) := by
    simpa [Pi.smul_def, smul_eq_mul] using (isUnifSymbol_coord (d := d) j).smul Complex.I
  rw [add_comm]
  exact h1.mul ha

private lemma coordinateDeriv_inv_singleton
    {f : TauCeti.CoordinateSpace d → ℂ} (hf : ContDiff ℝ ∞ f)
    (hne : ∀ x, f x ≠ 0) (j : Fin d) (x : TauCeti.CoordinateSpace d) :
    TauCeti.coordinateDeriv [j] (fun y ↦ (f y)⁻¹) x =
      -((f x)⁻¹ * (f x)⁻¹ * TauCeti.coordinateDeriv [j] f x) := by
  have h1 := ((hasDerivAt_inv (hne x)).hasFDerivAt.restrictScalars ℝ).comp x
    (hf.differentiable (by simp) x).hasFDerivAt
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  change (fderiv ℝ ((fun y : ℂ ↦ y⁻¹) ∘ f) x) (EuclideanSpace.single j 1) = _
  rw [h1.fderiv]
  simp [sq]
  ring

/-- Inversion of uniformly elliptic scalar symbols: if `b ∈ S^m` satisfies
`c₀ (1 + ‖ξ‖²)^{m/2} ≤ ‖b(x, ξ)‖` globally with `c₀ > 0`, then `b⁻¹ ∈ S^{-m}`. -/
theorem IsUnifSymbol.inv_of_lower_bound {m c₀ : ℝ} (hc₀ : 0 < c₀)
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : IsUnifSymbol m b)
    (hlow : ∀ x ξ, c₀ * (1 + ‖ξ‖ ^ 2) ^ (m / 2) ≤ ‖b (x, ξ)‖) :
    IsUnifSymbol (-m) (fun p ↦ (b p)⁻¹) := by
  have hne : ∀ p, b p ≠ 0 := fun p ↦ by
    have hpos : 0 < ‖b p‖ :=
      lt_of_lt_of_le (mul_pos hc₀ (Real.rpow_pos_of_pos (by positivity) _)) (hlow p.1 p.2)
    exact norm_pos_iff.mp hpos
  have hg_cd : ContDiff ℝ ∞ (fun p ↦ (b p)⁻¹) := hb.1.inv hne
  let g : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ := fun p ↦ (b p)⁻¹
  have hall : ∀ N : ℕ, ∀ α β : List (Fin d), α.length + β.length ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
        ‖TauCeti.mixedDeriv α β g x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((-m - β.length) / 2) := by
    intro N
    induction N with
    | zero =>
      intro α β hlen
      have hα : α = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hβ : β = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hα; subst hβ
      refine ⟨c₀⁻¹, by positivity, fun x ξ ↦ ?_⟩
      rw [TauCeti.mixedDeriv_nil_nil]
      simp only [g, norm_inv, List.length_nil, CharP.cast_eq_zero, sub_zero]
      have hpos : 0 < c₀ * (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
        mul_pos hc₀ (Real.rpow_pos_of_pos (by positivity) _)
      have h1 := inv_anti₀ hpos (hlow x ξ)
      rw [mul_inv, ← Real.rpow_neg (by positivity), ← neg_div] at h1
      exact h1
    | succ N ih =>
      intro α β hlen
      by_cases hleN : α.length + β.length ≤ N
      · exact ih α β hleN
      · have heqN : α.length + β.length = N + 1 := by omega
        let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
        have hih_prod : ∀ α' β' : List (Fin d), α'.length + β'.length ≤ N →
            ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
              ‖TauCeti.mixedDeriv α' β' (fun p ↦ g p * g p) x ξ‖ ≤
                C * (1 + ‖ξ‖ ^ 2) ^ ((-m + -m - β'.length) / 2) := by
          intro α' β' h'
          let Cg : List (Fin d) → List (Fin d) → ℝ := fun s t ↦
            if hst : s.length + t.length ≤ N then (ih s t hst).choose else 0
          have hCg_nn : ∀ s t, 0 ≤ Cg s t := fun s t ↦ by
            by_cases hst : s.length + t.length ≤ N
            · simp only [Cg, hst, ↓reduceDIte]; exact (ih s t hst).choose_spec.1
            · simp only [Cg, hst, ↓reduceDIte, le_refl]
          have hCg_bd : ∀ s t, s.length + t.length ≤ α'.length + β'.length → ∀ x ξ,
              ‖TauCeti.mixedDeriv s t g x ξ‖ ≤
                Cg s t * (1 + ‖ξ‖ ^ 2) ^ ((-m - t.length) / 2) := fun s t hst x ξ ↦ by
            have hN : s.length + t.length ≤ N := hst.trans h'
            simp only [Cg, hN, ↓reduceDIte]
            exact (ih s t hN).choose_spec.2 x ξ
          refine ⟨‖B‖ * (β'.sublists'.revzip.map fun t ↦
            (α'.sublists'.revzip.map fun s ↦ Cg s.1 t.1 * Cg s.2 t.2).sum).sum, ?_, fun x ξ ↦ ?_⟩
          · refine mul_nonneg (norm_nonneg B) (List.sum_nonneg fun _ hm ↦ ?_)
            obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm
            exact List.sum_nonneg fun _ hm' ↦ by
              obtain ⟨s, -, rfl⟩ := List.mem_map.1 hm'
              exact mul_nonneg (hCg_nn _ _) (hCg_nn _ _)
          · exact B.norm_mixedDeriv_le_of_bilinear hg_cd hg_cd α' β'
              (fun s t hst ↦ hCg_bd s t hst x ξ) (fun s t hst ↦ hCg_bd s t hst x ξ)
        by_cases hα : α = []
        · subst hα
          have hβne : β ≠ [] := by intro h; simp [h] at heqN
          let j := β.getLast hβne
          let β' := β.dropLast
          have hβeq : β = β' ++ [j] := (List.dropLast_append_getLast hβne).symm
          have hβlen : β'.length = N := by
            have := congrArg List.length hβeq; simp only [List.length_append,
              List.length_singleton] at this; simp only [List.length_nil, zero_add] at heqN; omega
          let db : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ :=
            fun p ↦ TauCeti.coordinateDeriv [j] (fun η ↦ b (p.1, η)) p.2
          have hdb : IsUnifSymbol (m - 1) db := hb.freqDeriv j
          have hdg : (fun p ↦ TauCeti.coordinateDeriv [j] (fun η ↦ g (p.1, η)) p.2) =
              -(fun p ↦ (g p * g p) * db p) := by
            funext p
            exact coordinateDeriv_inv_singleton
              (hb.1.comp (contDiff_const.prodMk contDiff_id)) (fun η ↦ hne (p.1, η)) j p.2
          choose C2 hC2_nn hC2_bd using hih_prod
          choose Cd hCd_nn hCd_bd using hdb.2
          let C2' : List (Fin d) → List (Fin d) → ℝ := fun s t ↦
            if hst : s.length + t.length ≤ N then C2 s t hst else 0
          refine ⟨‖B‖ * (β'.sublists'.revzip.map fun t ↦
            (([].sublists'.revzip).map fun s ↦ C2' s.1 t.1 * Cd s.2 t.2).sum).sum, ?_,
            fun x ξ ↦ ?_⟩
          · refine mul_nonneg (norm_nonneg B) (List.sum_nonneg fun _ hm ↦ ?_)
            obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm
            exact List.sum_nonneg fun _ hm' ↦ by
              obtain ⟨s, -, rfl⟩ := List.mem_map.1 hm'
              refine mul_nonneg ?_ (hCd_nn _ _)
              by_cases hst : s.1.length + t.1.length ≤ N
              · simp only [C2', hst, ↓reduceDIte]; exact hC2_nn _ _ _
              · simp only [C2', hst, ↓reduceDIte, le_refl]
          · rw [hβeq, ← TauCeti.mixedDeriv_coordinateDeriv_snd [] β' j g x ξ, hdg,
              TauCeti.mixedDeriv_neg, norm_neg]
            have hres := B.norm_mixedDeriv_le_of_bilinear (hg_cd.mul hg_cd) hdb.1 [] β'
              (μ := -m + -m) (ν := m - 1) (C := C2') (D := Cd)
              (fun s t hst ↦ by
                have hstN : s.length + t.length ≤ N := by
                  simp only [List.length_nil, zero_add] at hst; omega
                simp only [C2', hstN, ↓reduceDIte]; exact hC2_bd s t hstN x ξ)
              (fun s t _ ↦ hCd_bd s t x ξ)
            refine hres.trans_eq ?_
            congr 2; simp only [List.length_append, List.length_singleton]; push_cast; ring
        · let j := α.getLast hα
          let α' := α.dropLast
          have hαeq : α = α' ++ [j] := (List.dropLast_append_getLast hα).symm
          have hαlen : α'.length + β.length = N := by
            have := congrArg List.length hαeq; simp only [List.length_append,
              List.length_singleton] at this; omega
          let db := SemiclassicalAnalysis.spatialDeriv j b
          have hdb : IsUnifSymbol m db := hb.spatialDeriv j
          have hdg : (fun p ↦ TauCeti.coordinateDeriv [j] (fun y ↦ g (y, p.2)) p.1) =
              -(fun p ↦ (g p * g p) * db p) := by
            funext p
            exact coordinateDeriv_inv_singleton
              (hb.1.comp (contDiff_id.prodMk contDiff_const)) (fun y ↦ hne (y, p.2)) j p.1
          choose C2 hC2_nn hC2_bd using hih_prod
          choose Cd hCd_nn hCd_bd using hdb.2
          let C2' : List (Fin d) → List (Fin d) → ℝ := fun s t ↦
            if hst : s.length + t.length ≤ N then C2 s t hst else 0
          refine ⟨‖B‖ * (β.sublists'.revzip.map fun t ↦
            (α'.sublists'.revzip.map fun s ↦ C2' s.1 t.1 * Cd s.2 t.2).sum).sum, ?_,
            fun x ξ ↦ ?_⟩
          · refine mul_nonneg (norm_nonneg B) (List.sum_nonneg fun _ hm ↦ ?_)
            obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm
            exact List.sum_nonneg fun _ hm' ↦ by
              obtain ⟨s, -, rfl⟩ := List.mem_map.1 hm'
              refine mul_nonneg ?_ (hCd_nn _ _)
              by_cases hst : s.1.length + t.1.length ≤ N
              · simp only [C2', hst, ↓reduceDIte]; exact hC2_nn _ _ _
              · simp only [C2', hst, ↓reduceDIte, le_refl]
          · rw [hαeq, ← TauCeti.mixedDeriv_coordinateDeriv_fst hg_cd α' β j x ξ, hdg,
              TauCeti.mixedDeriv_neg, norm_neg]
            have hres := B.norm_mixedDeriv_le_of_bilinear (hg_cd.mul hg_cd) hdb.1 α' β
              (μ := -m + -m) (ν := m) (C := C2') (D := Cd)
              (fun s t hst ↦ by
                have hstN : s.length + t.length ≤ N := by omega
                simp only [C2', hstN, ↓reduceDIte]; exact hC2_bd s t hstN x ξ)
              (fun s t _ ↦ hCd_bd s t x ξ)
            refine hres.trans_eq ?_
            congr 2; ring
  exact ⟨hg_cd, fun α β ↦ hall (α.length + β.length) α β le_rfl⟩

/-- Chain rule for iterated coordinate derivatives of a smooth function composed with scalar
dilation `y ↦ h • y`. -/
lemma coordinateDeriv_comp_smul {g : TauCeti.CoordinateSpace d → ℂ}
    (hg : ContDiff ℝ ∞ g) (h : ℝ) (α : List (Fin d)) (w : TauCeti.CoordinateSpace d) :
    TauCeti.coordinateDeriv α (fun y ↦ g (h • y)) w =
      (h ^ α.length : ℝ) • TauCeti.coordinateDeriv α g (h • w) := by
  induction α generalizing w with
  | nil => simp [TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons]
    have hfn : TauCeti.coordinateDeriv js (fun y ↦ g (h • y)) =
        fun y ↦ (h ^ js.length : ℝ) • TauCeti.coordinateDeriv js g (h • y) := funext ih
    rw [hfn]
    have hcd : ContDiff ℝ ∞ (TauCeti.coordinateDeriv js g) := hg.coordinateDeriv js
    have hfd : HasFDerivAt
        (fun y ↦ (h ^ js.length : ℝ) • TauCeti.coordinateDeriv js g (h • y))
        ((h ^ js.length : ℝ) •
          ((fderiv ℝ (TauCeti.coordinateDeriv js g) (h • w)).comp
            (h • ContinuousLinearMap.id ℝ _))) w :=
      ((hcd.differentiable (by simp) (h • w)).hasFDerivAt.comp w
        ((hasFDerivAt_id w).const_smul h)).const_smul (h ^ js.length : ℝ)
    rw [hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, List.length_cons, pow_succ]

/-- Chain rule for mixed phase-space derivatives of a spatially rescaled smooth function
`scaleX h b`. -/
lemma mixedDeriv_scaleX {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : ContDiff ℝ ∞ b) (h : ℝ) (α β : List (Fin d))
    (w ξ : TauCeti.CoordinateSpace d) :
    TauCeti.mixedDeriv α β (scaleX h b) w ξ =
      (h ^ α.length : ℝ) • TauCeti.mixedDeriv α β b (h • w) ξ := by
  rw [TauCeti.mixedDeriv_def, TauCeti.mixedDeriv_def]
  exact coordinateDeriv_comp_smul
    ((hb.coordinateDeriv_snd β).comp (contDiff_id.prodMk contDiff_const)) h α w

/-- Spatial rescaling `scaleX h b` preserves $C^\infty$ smoothness. -/
lemma contDiff_scaleX {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : ContDiff ℝ ∞ b) (h : ℝ) : ContDiff ℝ ∞ (scaleX h b) :=
  hb.comp ((contDiff_fst.const_smul h).prodMk contDiff_snd)

/-- Spatial rescaling `scaleX h b` preserves the uniform symbol class `IsUnifSymbol m`. -/
lemma isUnifSymbol_scaleX {m : ℝ}
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ}
    (hb : IsUnifSymbol m b) (h : ℝ) : IsUnifSymbol m (scaleX h b) := by
  refine ⟨contDiff_scaleX hb.1 h, fun α β ↦ ?_⟩
  obtain ⟨K, hK, hbd⟩ := hb.2 α β
  refine ⟨|h| ^ α.length * K, by positivity, fun w ξ ↦ ?_⟩
  rw [mixedDeriv_scaleX hb.1 h, norm_smul, Real.norm_eq_abs, abs_pow]
  calc |h| ^ α.length * ‖TauCeti.mixedDeriv α β b (h • w) ξ‖
      ≤ |h| ^ α.length * (K * (1 + ‖ξ‖ ^ 2) ^ ((m - (β.length : ℝ)) / 2)) :=
        mul_le_mul_of_nonneg_left (hbd (h • w) ξ) (by positivity)
    _ = (|h| ^ α.length * K) * (1 + ‖ξ‖ ^ 2) ^ ((m - (β.length : ℝ)) / 2) := by ring

/-- Exact recursive IBP symbol coefficients for moving `listCoordDerivOp α` out of
`fourierOpR (scaleX h b)`. -/
@[expose] def ibpTerm : List (Fin d) → ℕ →
    (TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) →
    (TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
  | [], 0, b => b
  | [], _ + 1, _ => 0
  | j :: js, 0, b => ibpTerm js 0 (mulIxi j b)
  | j :: js, r + 1, b => ibpTerm js (r + 1) (mulIxi j b) - ibpTerm js r (spatialDeriv j b)

/-- Base case of `ibpTerm` for the empty derivative list and degree `0`. -/
@[simp] lemma ibpTerm_nil_zero
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    ibpTerm [] 0 b = b := rfl

/-- Vanishing of `ibpTerm` for the empty derivative list and any positive degree `r + 1`. -/
@[simp] lemma ibpTerm_nil_succ (r : ℕ)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    ibpTerm [] (r + 1) b = 0 := rfl

/-- Vanishing of `ibpTerm α r b` whenever the degree `r` strictly exceeds `α.length`. -/
lemma ibpTerm_eq_zero_of_gt : ∀ (α : List (Fin d)) (r : ℕ)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ),
    α.length < r → ibpTerm α r b = 0
  | [], 0, _, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, _, _ => rfl
  | _ :: js, 0, _, h => absurd h (Nat.not_lt_zero _)
  | j :: js, r + 1, b, h => by
    have h1 : js.length < r + 1 := by simp only [List.length_cons] at h; omega
    have h2 : js.length < r := by simp only [List.length_cons] at h; omega
    simp [ibpTerm, ibpTerm_eq_zero_of_gt js (r + 1) _ h1, ibpTerm_eq_zero_of_gt js r _ h2]

/-- Symbol order of `ibpTerm α r b`: if `b` belongs to `IsUnifSymbol m`, then `ibpTerm α r b`
belongs to `IsUnifSymbol (m + α.length - r)`. -/
lemma isUnifSymbol_ibpTerm : ∀ (α : List (Fin d)) (r : ℕ) {m : ℝ}
    {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ},
    IsUnifSymbol m b → IsUnifSymbol (m + α.length - r) (ibpTerm α r b)
  | [], 0, m, _, hb => by simpa [ibpTerm] using hb
  | [], r + 1, m, _, _ => by simpa [ibpTerm] using isUnifSymbol_zero (d := d) _
  | j :: js, 0, m, b, hb => by
    have h1 := isUnifSymbol_ibpTerm js 0 (hb.mulIxi j)
    simpa [ibpTerm, List.length_cons, Nat.cast_succ, add_assoc, add_comm (1 : ℝ)] using h1
  | j :: js, r + 1, m, b, hb => by
    have h1 := isUnifSymbol_ibpTerm js (r + 1) (hb.mulIxi j)
    have h2 := isUnifSymbol_ibpTerm js r (hb.spatialDeriv j)
    have heq1 : m + 1 + (js.length : ℝ) - ((r + 1 : ℕ) : ℝ) =
        m + ((j :: js).length : ℝ) - ((r + 1 : ℕ) : ℝ) := by simp; ring
    have heq2 : m + (js.length : ℝ) - (r : ℝ) =
        m + ((j :: js).length : ℝ) - ((r + 1 : ℕ) : ℝ) := by simp; ring
    rw [heq1] at h1; rw [heq2] at h2
    exact h1.sub h2

/-- Pointwise evaluation of the leading (`r = 0`) term `ibpTerm α 0 b` as multiplication by
`∏ j ∈ α, i ξ_j`. -/
lemma ibpTerm_zero_apply (α : List (Fin d))
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ)
    (p : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    ibpTerm α 0 b p = (α.map fun j ↦ Complex.I * (p.2 j : ℂ)).prod * b p := by
  induction α generalizing b with
  | nil => simp [ibpTerm]
  | cons j js ih =>
    simp only [ibpTerm, ih, mulIxi_apply, List.map_cons, List.prod_cons]
    ring

/-- Open-set spatial vanishing preservation for `ibpTerm`: if `b` vanishes on `U × ℝ^d` for an
open set `U`, then `ibpTerm α r b` also vanishes on `U × ℝ^d`. -/
lemma ibpTerm_vanish_on_open {U : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U) :
    ∀ (α : List (Fin d)) (r : ℕ)
      {b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ},
      (∀ x ∈ U, ∀ ξ, b (x, ξ) = 0) →
      ∀ x ∈ U, ∀ ξ, ibpTerm α r b (x, ξ) = 0
  | [], 0, _, h, x, hx, ξ => h x hx ξ
  | [], _ + 1, _, _, _, _, _ => rfl
  | j :: js, 0, b, h, x, hx, ξ =>
    ibpTerm_vanish_on_open hU js 0 (b := mulIxi j b)
      (fun y hy η ↦ by simp [mulIxi_apply, h y hy η]) x hx ξ
  | j :: js, r + 1, b, h, x, hx, ξ => by
    have h1 := ibpTerm_vanish_on_open hU js (r + 1) (b := mulIxi j b)
      (fun y hy η ↦ by simp [mulIxi_apply, h y hy η]) x hx ξ
    have h2 := ibpTerm_vanish_on_open hU js r (b := spatialDeriv j b) (fun y hy η ↦ by
      have hev : (fun z ↦ b (z, η)) =ᶠ[𝓝 y] 0 :=
        Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hy, fun z hz ↦ h z hz η⟩
      simpa [spatialDeriv, TauCeti.coordinateDeriv_zero] using
        (hev.coordinateDeriv [j]).eq_of_nhds) x hx ξ
    simp [ibpTerm, h1, h2]

/-- Recursive step of `ibpTerm` for a nonempty derivative list at degree `0`. -/
lemma ibpTerm_cons_zero (j : Fin d) (js : List (Fin d))
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    ibpTerm (j :: js) 0 b = ibpTerm js 0 (mulIxi j b) := rfl

/-- Recursive step of `ibpTerm` for a nonempty derivative list at positive degree `r + 1`. -/
lemma ibpTerm_cons_succ (j : Fin d) (js : List (Fin d)) (r : ℕ)
    (b : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℂ) :
    ibpTerm (j :: js) (r + 1) b =
      ibpTerm js (r + 1) (mulIxi j b) - ibpTerm js r (spatialDeriv j b) := rfl

end UnifSymbol

/-- A spatial coordinate projection `(x, ξ) ↦ (x j : ℂ)` is unbounded in `x` at `ξ = 0`, so it
does not belong to `IsUnifSymbol m` for any order `m : ℝ` and coordinate `j : Fin (d + 1)`. -/
theorem not_isUnifSymbol_spatialCoord {d : ℕ} (j : Fin (d + 1)) (m : ℝ) :
    ¬ IsUnifSymbol m
      (fun p : TauCeti.CoordinateSpace (d + 1) × TauCeti.CoordinateSpace (d + 1) ↦
        (p.1 j : ℂ)) := by
  intro hsym
  obtain ⟨C, _, hbd⟩ := hsym.2 [] []
  let x : TauCeti.CoordinateSpace (d + 1) := (max C 0 + 1) • EuclideanSpace.single j (1 : ℝ)
  have h0 := hbd x 0
  rw [TauCeti.mixedDeriv_nil_nil] at h0
  simp only [List.length_nil, CharP.cast_eq_zero, sub_zero, norm_zero, sq, mul_zero, add_zero,
    Real.one_rpow, mul_one, Complex.norm_real, Real.norm_eq_abs] at h0
  have hxj : x j = max C 0 + 1 := by simp [x]
  rw [hxj, abs_of_nonneg (by positivity)] at h0
  linarith [le_max_left C 0]

end SemiclassicalAnalysis

end Microlocal
