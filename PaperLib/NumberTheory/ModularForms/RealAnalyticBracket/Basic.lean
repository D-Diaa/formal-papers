module

public import PaperLib.NumberTheory.ModularForms.MaassOperator

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Bivariate Smoothness, Partial Maass Operators, and Non-Holomorphic Rankin–Cohen Brackets

Bivariate smoothness `ModularForm.IsSmoothOnBivarUpperHalfPlane` on $\mathbb{H} \times \mathbb{H}$,
diagonal restriction $F^\Delta(\tau) = F(\tau, \tau)$, partial Wirtinger and Maass raising/lowering
operators, Schwarz commutation, diagonal chain rules, componentwise slash `ModularForm.bivarSlash`,
and bivariate and binary non-holomorphic Rankin–Cohen operators `ModularForm.bivarRankinCohen` and
`ModularForm.realAnalyticRankinCohen` for $(k_1, k_2) \in \mathbb{Q}^2$.

## Main declarations

- `ModularForm.IsSmoothOnBivarUpperHalfPlane`, `ModularForm.bivarDiag`,
  `ModularForm.not_isSmoothOnBivarUpperHalfPlane_ite_im`: bivariate smoothness, diagonal
  restriction, and negative smoothness witness.
- `ModularForm.bivarD₁`, `ModularForm.bivarD₂`, `ModularForm.bivarMaassRaising₁`,
  `ModularForm.bivarMaassRaising₂`, `ModularForm.bivarIterNormMaassRaising₁`,
  `ModularForm.bivarIterNormMaassRaising₂`, `ModularForm.bivarMaassLowering₁`,
  `ModularForm.bivarMaassLowering₂`: partial operators, Schwarz commutation, and diagonal chain
  rules (`ModularForm.dUpperHalfPlane_bivarDiag`, `ModularForm.maassLowering_bivarDiag`,
  `ModularForm.maassRaising_bivarDiag`).
- `ModularForm.bivarSlash`, `ModularForm.bivarRankinCohen`, `ModularForm.realAnalyticRankinCohen`,
  `ModularForm.bivarRankinCohen_mul_bivar`, `ModularForm.realAnalyticRankinCohen_swap`,
  `ModularForm.bivarRankinCohen_swap`: bivariate slash and Rankin–Cohen operators, tensor-product
  specialization, $\mathbb{C}$-linearity, and $(-1)^r$ reflection symmetry.
-/

@[expose] public noncomputable section

open Complex Filter
open scoped ContDiff Manifold MatrixGroups ModularForm Topology UpperHalfPlane

namespace ModularForm

/-! ### 1. Bivariate Smoothness and Diagonal Restriction on `ℍ × ℍ` -/

private abbrev upperSet : Set ℂ := {w : ℂ | 0 < w.im}

private abbrev bivarUpperSet : Set (ℂ × ℂ) := upperSet ×ˢ upperSet

private abbrev bivarOfComplex : ℂ × ℂ → ℍ × ℍ :=
  Prod.map UpperHalfPlane.ofComplex UpperHalfPlane.ofComplex

private abbrev bivarCoe (p : ℍ × ℍ) : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ))

private abbrev bivarSwap (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ := F (p.2, p.1)

private lemma isOpen_bivarUpperSet : IsOpen bivarUpperSet :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet.prod UpperHalfPlane.isOpen_upperHalfPlaneSet

private lemma bivarUpperSet_mem_nhds (p : ℍ × ℍ) : bivarUpperSet ∈ 𝓝 (bivarCoe p) :=
  isOpen_bivarUpperSet.mem_nhds ⟨p.1.im_pos, p.2.im_pos⟩

private lemma bivarOfComplex_apply_of_mem {w : ℂ × ℂ} (hw : w ∈ bivarUpperSet) :
    bivarOfComplex w = (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩) := by
  rcases w with ⟨w₁, w₂⟩
  simp [bivarOfComplex, Prod.map_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw.1,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw.2]

private lemma neg_one_pow_sub {r s : ℕ} (hs : s ≤ r) :
    (-1 : ℂ) ^ (r - s) = (-1 : ℂ) ^ r * (-1 : ℂ) ^ s := by
  have h1 : (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r - s) * (-1 : ℂ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have h2 : (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 := by rw [← mul_pow]; norm_num
  rw [h1, mul_assoc, h2, mul_one]

/-- A function `F : ℍ × ℍ → ℂ` is real smooth (`C^∞`) on `ℍ × ℍ` if its extension via
`Prod.map UpperHalfPlane.ofComplex UpperHalfPlane.ofComplex` is real `C^∞` on
`{w : ℂ | 0 < w.im} ×ˢ {w : ℂ | 0 < w.im}`. -/
def IsSmoothOnBivarUpperHalfPlane (F : ℍ × ℍ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ (F ∘ Prod.map UpperHalfPlane.ofComplex UpperHalfPlane.ofComplex)
    ({w : ℂ | 0 < w.im} ×ˢ {w : ℂ | 0 < w.im})

theorem isSmoothOnBivarUpperHalfPlane_iff (F : ℍ × ℍ → ℂ) :
    IsSmoothOnBivarUpperHalfPlane F ↔
      ContDiffOn ℝ ∞ (F ∘ Prod.map UpperHalfPlane.ofComplex UpperHalfPlane.ofComplex)
        ({w : ℂ | 0 < w.im} ×ˢ {w : ℂ | 0 < w.im}) := Iff.rfl

/-- Diagonal restriction `F^\Delta(τ) := F(τ, τ)` of `F : ℍ × ℍ → ℂ`. -/
def bivarDiag (F : ℍ × ℍ → ℂ) (τ : ℍ) : ℂ := F (τ, τ)

theorem bivarDiag_def (F : ℍ × ℍ → ℂ) : bivarDiag F = fun τ : ℍ ↦ F (τ, τ) := rfl

@[simp, grind =] theorem bivarDiag_apply (F : ℍ × ℍ → ℂ) (τ : ℍ) : bivarDiag F τ = F (τ, τ) := rfl

@[simp] theorem bivarDiag_zero : bivarDiag 0 = 0 := rfl

@[simp] theorem bivarDiag_add (F G : ℍ × ℍ → ℂ) :
    bivarDiag (F + G) = bivarDiag F + bivarDiag G := rfl

@[simp] theorem bivarDiag_smul (c : ℂ) (F : ℍ × ℍ → ℂ) : bivarDiag (c • F) = c • bivarDiag F := rfl

/-- Constant functions on `ℍ × ℍ` are smooth. -/
theorem isSmoothOnBivarUpperHalfPlane_const (c : ℂ) :
    IsSmoothOnBivarUpperHalfPlane (fun _ ↦ c) := contDiffOn_const

/-- The zero function on `ℍ × ℍ` is smooth. -/
theorem isSmoothOnBivarUpperHalfPlane_zero : IsSmoothOnBivarUpperHalfPlane 0 := contDiffOn_const

/-- Smooth bivariate functions are closed under addition. -/
theorem IsSmoothOnBivarUpperHalfPlane.add {F G : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    (hG : IsSmoothOnBivarUpperHalfPlane G) : IsSmoothOnBivarUpperHalfPlane (F + G) :=
  ContDiffOn.add hF hG

/-- Smooth bivariate functions are closed under scalar multiplication. -/
theorem IsSmoothOnBivarUpperHalfPlane.smul (c : ℂ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) : IsSmoothOnBivarUpperHalfPlane (c • F) :=
  contDiffOn_const.mul hF

/-- Smooth bivariate functions are closed under negation. -/
theorem IsSmoothOnBivarUpperHalfPlane.neg {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (-F) := ContDiffOn.neg hF

/-- Smooth bivariate functions are closed under subtraction. -/
theorem IsSmoothOnBivarUpperHalfPlane.sub {F G : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    (hG : IsSmoothOnBivarUpperHalfPlane G) : IsSmoothOnBivarUpperHalfPlane (F - G) :=
  ContDiffOn.sub hF hG

/-- Smooth bivariate functions are closed under pointwise multiplication. -/
theorem IsSmoothOnBivarUpperHalfPlane.mul {F G : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    (hG : IsSmoothOnBivarUpperHalfPlane G) : IsSmoothOnBivarUpperHalfPlane (F * G) :=
  ContDiffOn.mul hF hG

/-- Smooth bivariate functions are closed under finite sums. -/
theorem IsSmoothOnBivarUpperHalfPlane.finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℍ × ℍ → ℂ)
    (hF : ∀ i ∈ s, IsSmoothOnBivarUpperHalfPlane (F i)) :
    IsSmoothOnBivarUpperHalfPlane (fun p ↦ ∑ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isSmoothOnBivarUpperHalfPlane_zero
  | insert a t ha ih =>
    simpa [Finset.sum_insert ha, Pi.add_def] using
      (hF a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Smoothness on `ℍ × ℍ` is preserved by swapping the two coordinates. -/
theorem IsSmoothOnBivarUpperHalfPlane.swap {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (fun p : ℍ × ℍ ↦ F (p.2, p.1)) :=
  hF.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hw ↦ ⟨hw.2, hw.1⟩

/-- First-projection pullback preserves smoothness from `ℍ` to `ℍ × ℍ`. -/
theorem IsSmoothOnUpperHalfPlane.fst_bivar {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnBivarUpperHalfPlane (fun p : ℍ × ℍ ↦ f p.1) :=
  ((isSmoothOnUpperHalfPlane_iff f).mp hf).comp contDiff_fst.contDiffOn fun _ hw ↦ hw.1

/-- Second-projection pullback preserves smoothness from `ℍ` to `ℍ × ℍ`. -/
theorem IsSmoothOnUpperHalfPlane.snd_bivar {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    IsSmoothOnBivarUpperHalfPlane (fun p : ℍ × ℍ ↦ f p.2) := hf.fst_bivar.swap

/-- Exterior products of smooth functions on `ℍ` are smooth on `ℍ × ℍ`. -/
theorem IsSmoothOnUpperHalfPlane.mul_bivar {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hf₂ : IsSmoothOnUpperHalfPlane f₂) :
    IsSmoothOnBivarUpperHalfPlane (fun p : ℍ × ℍ ↦ f₁ p.1 * f₂ p.2) :=
  hf₁.fst_bivar.mul hf₂.snd_bivar

/-- Fixing the first coordinate of a smooth bivariate function yields a smooth function on `ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.curry_left {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (τ₁ : ℍ) :
    IsSmoothOnUpperHalfPlane (fun τ₂ : ℍ ↦ F (τ₁, τ₂)) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr <|
    (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hw ↦ ⟨τ₁.im_pos, hw⟩)).congr
      fun _ _ ↦ by simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply]

/-- Fixing the second coordinate of a smooth bivariate function yields a smooth function on `ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.curry_right {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (τ₂ : ℍ) :
    IsSmoothOnUpperHalfPlane (fun τ₁ : ℍ ↦ F (τ₁, τ₂)) := hF.swap.curry_left τ₂

/-- Diagonal restriction preserves smoothness from `ℍ × ℍ` to `ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.diag {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnUpperHalfPlane (bivarDiag F) :=
  (isSmoothOnUpperHalfPlane_iff _).mpr
    (hF.comp (contDiff_id.prodMk contDiff_id).contDiffOn fun _ hw ↦ ⟨hw, hw⟩)

/-- Negative witness showing `IsSmoothOnBivarUpperHalfPlane` is nontrivial on `ℍ × ℍ → ℂ`. -/
theorem not_isSmoothOnBivarUpperHalfPlane_ite_im :
    ¬ IsSmoothOnBivarUpperHalfPlane (fun p : ℍ × ℍ ↦ if (1 : ℝ) < p.1.im then (1 : ℂ) else 0) := by
  intro h
  set g : ℍ → ℂ := fun τ ↦ if (1 : ℝ) < τ.im then (1 : ℂ) else 0
  have hcont : ContinuousAt (g ∘ UpperHalfPlane.ofComplex) I :=
    (((isSmoothOnUpperHalfPlane_iff g).mp h.diag).contDiffAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp))).continuousAt
  let r : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
  let u : ℕ → ℂ := fun n ↦ (r n : ℂ) * I
  have htend : Tendsto u atTop (𝓝 I) := by
    have h1 : Tendsto r atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [u] using ((Complex.continuous_ofReal.tendsto _).comp h1).mul_const I
  have hlim := hcont.tendsto.comp htend
  have hev : (g ∘ UpperHalfPlane.ofComplex) ∘ u = fun _ : ℕ ↦ (1 : ℂ) := by
    ext n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hgt1 : (1 : ℝ) < r n := by dsimp [r]; linarith
    have him : 0 < (u n).im := by simp [u]; linarith
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos him, g,
      show (1 : ℝ) < (u n).im by simpa [u] using hgt1]
  have hval : (g ∘ UpperHalfPlane.ofComplex) I = 0 := by
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < I.im by simp), g]
  rw [hev, hval] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-! ### 2. Partial Wirtinger and Maass Operators, Schwarz Commutation, and Diagonal Chain Rules -/

/-- Partial holomorphic Wirtinger derivative `∂_{τ₁}` in the first variable on `ℍ × ℍ`. -/
def bivarD₁ (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ := dUpperHalfPlane (fun τ₁ ↦ F (τ₁, p.2)) p.1

/-- Partial holomorphic Wirtinger derivative `∂_{τ₂}` in the second variable on `ℍ × ℍ`. -/
def bivarD₂ (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ := dUpperHalfPlane (fun τ₂ ↦ F (p.1, τ₂)) p.2

private abbrev bivarDbar₁ (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  dbarUpperHalfPlane (fun τ₁ ↦ F (τ₁, p.2)) p.1

private abbrev bivarDbar₂ (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  dbarUpperHalfPlane (fun τ₂ ↦ F (p.1, τ₂)) p.2

/-- Partial weight-`k` Maass raising operator `R_{τ₁, k}` in the first variable on `ℍ × ℍ`. -/
def bivarMaassRaising₁ (k : ℂ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  maassRaising k (fun τ₁ ↦ F (τ₁, p.2)) p.1

/-- Partial weight-`k` Maass raising operator `R_{τ₂, k}` in the second variable on `ℍ × ℍ`. -/
def bivarMaassRaising₂ (k : ℂ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  maassRaising k (fun τ₂ ↦ F (p.1, τ₂)) p.2

/-- Partial `r`-th iterated normalized Maass raising operator `R̃^r_{τ₁, k}` in `τ₁`. -/
def bivarIterNormMaassRaising₁ (k : ℂ) (r : ℕ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  iterNormMaassRaising k r (fun τ₁ ↦ F (τ₁, p.2)) p.1

/-- Partial `r`-th iterated normalized Maass raising operator `R̃^r_{τ₂, k}` in `τ₂`. -/
def bivarIterNormMaassRaising₂ (k : ℂ) (r : ℕ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  iterNormMaassRaising k r (fun τ₂ ↦ F (p.1, τ₂)) p.2

/-- Partial Maass lowering operator `L_{τ₁}` in the first variable on `ℍ × ℍ`. -/
def bivarMaassLowering₁ (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  maassLowering (fun τ₁ ↦ F (τ₁, p.2)) p.1

/-- Partial Maass lowering operator `L_{τ₂}` in the second variable on `ℍ × ℍ`. -/
def bivarMaassLowering₂ (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) : ℂ :=
  maassLowering (fun τ₂ ↦ F (p.1, τ₂)) p.2

theorem bivarD₁_def (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    bivarD₁ F p = dUpperHalfPlane (fun τ₁ ↦ F (τ₁, p.2)) p.1 := rfl

theorem bivarD₂_def (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    bivarD₂ F p = dUpperHalfPlane (fun τ₂ ↦ F (p.1, τ₂)) p.2 := rfl

theorem bivarMaassRaising₁_def (k : ℂ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    bivarMaassRaising₁ k F p = maassRaising k (fun τ₁ ↦ F (τ₁, p.2)) p.1 := rfl

theorem bivarMaassRaising₂_def (k : ℂ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    bivarMaassRaising₂ k F p = maassRaising k (fun τ₂ ↦ F (p.1, τ₂)) p.2 := rfl

theorem bivarIterNormMaassRaising₁_def (k : ℂ) (r : ℕ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    bivarIterNormMaassRaising₁ k r F p = iterNormMaassRaising k r (fun τ₁ ↦ F (τ₁, p.2)) p.1 := rfl

theorem bivarIterNormMaassRaising₂_def (k : ℂ) (r : ℕ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    bivarIterNormMaassRaising₂ k r F p = iterNormMaassRaising k r (fun τ₂ ↦ F (p.1, τ₂)) p.2 := rfl

theorem bivarMaassLowering₁_def (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    bivarMaassLowering₁ F p = maassLowering (fun τ₁ ↦ F (τ₁, p.2)) p.1 := rfl

theorem bivarMaassLowering₂_def (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    bivarMaassLowering₂ F p = maassLowering (fun τ₂ ↦ F (p.1, τ₂)) p.2 := rfl

@[simp, grind =] theorem bivarIterNormMaassRaising₁_zero (k : ℂ) (F : ℍ × ℍ → ℂ) :
    bivarIterNormMaassRaising₁ k 0 F = F := by ext p; simp [bivarIterNormMaassRaising₁]

@[simp, grind =] theorem bivarIterNormMaassRaising₂_zero (k : ℂ) (F : ℍ × ℍ → ℂ) :
    bivarIterNormMaassRaising₂ k 0 F = F := by ext p; simp [bivarIterNormMaassRaising₂]

/-- Step recurrence for `bivarIterNormMaassRaising₁` in terms of `bivarMaassRaising₁`. -/
theorem bivarIterNormMaassRaising₁_succ (k : ℂ) (r : ℕ) (F : ℍ × ℍ → ℂ) :
    bivarIterNormMaassRaising₁ k (r + 1) F =
      (4 * Real.pi : ℂ)⁻¹ •
        bivarMaassRaising₁ (k + 2 * (r : ℂ)) (bivarIterNormMaassRaising₁ k r F) := by
  ext p; simp [bivarIterNormMaassRaising₁, bivarMaassRaising₁, normMaassRaising_def]

/-- Step recurrence for `bivarIterNormMaassRaising₂` in terms of `bivarMaassRaising₂`. -/
theorem bivarIterNormMaassRaising₂_succ (k : ℂ) (r : ℕ) (F : ℍ × ℍ → ℂ) :
    bivarIterNormMaassRaising₂ k (r + 1) F =
      (4 * Real.pi : ℂ)⁻¹ •
        bivarMaassRaising₂ (k + 2 * (r : ℂ)) (bivarIterNormMaassRaising₂ k r F) := by
  ext p; simp [bivarIterNormMaassRaising₂, bivarMaassRaising₂, normMaassRaising_def]

/-- Evaluation of `bivarD₁^[n]` via univariate `dUpperHalfPlane^[n]` in the first variable. -/
theorem iterate_bivarD₁_apply (n : ℕ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    (bivarD₁^[n] F) p = (dUpperHalfPlane^[n] (fun τ₁ ↦ F (τ₁, p.2))) p.1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (fun g ↦ dUpperHalfPlane g p.1) (funext fun τ₁ ↦ ih (τ₁, p.2))

/-- Evaluation of `bivarD₂^[n]` via univariate `dUpperHalfPlane^[n]` in the second variable. -/
theorem iterate_bivarD₂_apply (n : ℕ) (F : ℍ × ℍ → ℂ) (p : ℍ × ℍ) :
    (bivarD₂^[n] F) p = (dUpperHalfPlane^[n] (fun τ₂ ↦ F (p.1, τ₂))) p.2 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (fun g ↦ dUpperHalfPlane g p.2) (funext fun τ₂ ↦ ih (p.1, τ₂))

private lemma deriv_slice_eq_fderiv {G : ℂ → ℂ} {τ : ℍ} (hG : DifferentiableAt ℝ G τ) :
    deriv (fun x : ℝ ↦ G ((x : ℂ) + (τ.im : ℂ) * I)) τ.re = fderiv ℝ G τ 1 ∧
    deriv (fun y : ℝ ↦ G ((τ.re : ℂ) + (y : ℂ) * I)) τ.im = fderiv ℝ G τ I := by
  have hτ : (τ.re : ℂ) + (τ.im : ℂ) * I = (τ : ℂ) := Complex.re_add_im (τ : ℂ)
  have h1 : DifferentiableAt ℝ G ((τ.re : ℂ) + (τ.im : ℂ) * I) := by rwa [hτ]
  have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (τ.im : ℂ) * I) (1 : ℂ) τ.re := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := τ.re)).add_const ((τ.im : ℂ) * I)
  have hy : HasDerivAt (fun y : ℝ ↦ (τ.re : ℂ) + (y : ℂ) * I) I τ.im := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ.im)).mul_const I).const_add (τ.re : ℂ)
  exact ⟨by simpa [Function.comp_def, hτ] using
      (h1.hasFDerivAt.comp τ.re hx.hasFDerivAt).hasDerivAt.deriv,
    by simpa [Function.comp_def, hτ] using
      (h1.hasFDerivAt.comp τ.im hy.hasFDerivAt).hasDerivAt.deriv⟩

private lemma dUpper_and_dbar_eq_fderiv {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) (τ : ℍ) :
    dUpperHalfPlane f τ = (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ 1 -
      I * fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ I) ∧
    dbarUpperHalfPlane f τ = (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ 1 +
      I * fderiv ℝ (f ∘ UpperHalfPlane.ofComplex) τ I) := by
  rcases deriv_slice_eq_fderiv ((((isSmoothOnUpperHalfPlane_iff f).mp hf).contDiffAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).differentiableAt (by simp))
    with ⟨hx, hy⟩
  exact ⟨by rw [dUpperHalfPlane_def, hx, hy], by rw [dbarUpperHalfPlane_def, hx, hy]⟩

private lemma fderiv_curry_eq {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    (p : ℍ × ℍ) (v : ℂ) :
    fderiv ℝ ((fun τ₁ ↦ F (τ₁, p.2)) ∘ UpperHalfPlane.ofComplex) p.1 v =
      fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (v, 0) ∧
    fderiv ℝ ((fun τ₂ ↦ F (p.1, τ₂)) ∘ UpperHalfPlane.ofComplex) p.2 v =
      fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (0, v) := by
  have hdiff : DifferentiableAt ℝ (F ∘ bivarOfComplex) ((p.1 : ℂ), (p.2 : ℂ)) :=
    (hF.contDiffAt (bivarUpperSet_mem_nhds p)).differentiableAt (by simp)
  have hc1 := hdiff.hasFDerivAt.comp (p.1 : ℂ)
    ((hasFDerivAt_id (𝕜 := ℝ) (p.1 : ℂ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (p.2 : ℂ) (p.1 : ℂ)))
  have hc2 := hdiff.hasFDerivAt.comp (p.2 : ℂ)
    ((hasFDerivAt_const (𝕜 := ℝ) (p.1 : ℂ) (p.2 : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (p.2 : ℂ)))
  have heq1 : ((fun τ₁ ↦ F (τ₁, p.2)) ∘ UpperHalfPlane.ofComplex) =
      (F ∘ bivarOfComplex) ∘ fun x : ℂ ↦ (id x, (p.2 : ℂ)) := by
    ext w; simp [bivarOfComplex, UpperHalfPlane.ofComplex_apply]
  have heq2 : ((fun τ₂ ↦ F (p.1, τ₂)) ∘ UpperHalfPlane.ofComplex) =
      (F ∘ bivarOfComplex) ∘ Prod.mk (p.1 : ℂ) := by
    ext w; simp [bivarOfComplex, UpperHalfPlane.ofComplex_apply]
  exact ⟨by rw [heq1, hc1.fderiv]; rfl, by rw [heq2, hc2.fderiv]; rfl⟩

private lemma bivar_wirtinger_eq_fderiv {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    (p : ℍ × ℍ) :
    bivarD₁ F p = (2 : ℂ)⁻¹ * (fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (1, 0) -
      I * fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (I, 0)) ∧
    bivarD₂ F p = (2 : ℂ)⁻¹ * (fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (0, 1) -
      I * fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (0, I)) ∧
    bivarDbar₁ F p = (2 : ℂ)⁻¹ * (fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (1, 0) +
      I * fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (I, 0)) ∧
    bivarDbar₂ F p = (2 : ℂ)⁻¹ * (fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (0, 1) +
      I * fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe p) (0, I)) :=
  ⟨by rw [bivarD₁, (dUpper_and_dbar_eq_fderiv (hF.curry_right p.2) p.1).1,
        (fderiv_curry_eq hF p 1).1, (fderiv_curry_eq hF p I).1],
   by rw [bivarD₂, (dUpper_and_dbar_eq_fderiv (hF.curry_left p.1) p.2).1,
        (fderiv_curry_eq hF p 1).2, (fderiv_curry_eq hF p I).2],
   by rw [bivarDbar₁, (dUpper_and_dbar_eq_fderiv (hF.curry_right p.2) p.1).2,
        (fderiv_curry_eq hF p 1).1, (fderiv_curry_eq hF p I).1],
   by rw [bivarDbar₂, (dUpper_and_dbar_eq_fderiv (hF.curry_left p.1) p.2).2,
        (fderiv_curry_eq hF p 1).2, (fderiv_curry_eq hF p I).2]⟩

private lemma contDiffOn_bivar_combo {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    (u₁ u₂ : ℂ × ℂ) (c : ℂ) :
    ContDiffOn ℝ ∞ (fun w : ℂ × ℂ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (F ∘ bivarOfComplex) w u₁ +
      c * fderiv ℝ (F ∘ bivarOfComplex) w u₂)) bivarUpperSet := by
  have h1 : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) (F ∘ bivarOfComplex) bivarUpperSet := by
    simpa using (isSmoothOnBivarUpperHalfPlane_iff F).mp hF
  have hDF := h1.fderiv_of_isOpen isOpen_bivarUpperSet le_rfl
  exact (contDiffOn_const (c := (2 : ℂ)⁻¹)).mul ((hDF.clm_apply contDiffOn_const).add
    ((contDiffOn_const (c := c)).mul (hDF.clm_apply contDiffOn_const)))

/-- `bivarD₁` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarD₁ {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarD₁ F) :=
  (contDiffOn_bivar_combo hF (1, 0) (I, 0) (-I)).congr fun w hw ↦ by
    simpa [Function.comp_apply, bivarOfComplex_apply_of_mem hw, bivarCoe, sub_eq_add_neg,
      neg_mul] using (bivar_wirtinger_eq_fderiv hF (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩)).1

/-- `bivarD₂` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarD₂ {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarD₂ F) := hF.swap.bivarD₁.swap

private lemma isSmooth_bivarDbar₁ {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarDbar₁ F) :=
  (contDiffOn_bivar_combo hF (1, 0) (I, 0) I).congr fun w hw ↦ by
    simpa [Function.comp_apply, bivarOfComplex_apply_of_mem hw, bivarCoe] using
      (bivar_wirtinger_eq_fderiv hF (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩)).2.2.1

/-- Iterated `bivarD₁` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.iterate_bivarD₁ {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (n : ℕ) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarD₁^[n] F) := by
  induction n with
  | zero => exact hF
  | succ _ ih => simpa [Function.iterate_succ_apply'] using ih.bivarD₁

/-- Iterated `bivarD₂` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.iterate_bivarD₂ {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (n : ℕ) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarD₂^[n] F) := by
  induction n with
  | zero => exact hF
  | succ _ ih => simpa [Function.iterate_succ_apply'] using ih.bivarD₂

/-- `bivarMaassRaising₁` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarMaassRaising₁ (k : ℂ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarMaassRaising₁ k F) := by
  have heq : ModularForm.bivarMaassRaising₁ k F = (2 * I) • ModularForm.bivarD₁ F +
      ((k • fun p : ℍ × ℍ ↦ (p.1.im : ℂ) ^ (-1 : ℤ)) * F) := by
    ext p; simp [ModularForm.bivarMaassRaising₁, maassRaising_def, ModularForm.bivarD₁,
      div_eq_mul_inv, mul_assoc]
  exact heq ▸ (hF.bivarD₁.smul (2 * I)).add
    ((((isSmoothOnUpperHalfPlane_im_zpow (-1)).fst_bivar).smul k).mul hF)

/-- `bivarMaassRaising₂` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarMaassRaising₂ (k : ℂ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarMaassRaising₂ k F) :=
  (hF.swap.bivarMaassRaising₁ k).swap

/-- `bivarIterNormMaassRaising₁` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarIterNormMaassRaising₁ (k : ℂ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarIterNormMaassRaising₁ k r F) := by
  induction r with
  | zero => simpa using hF
  | succ _ ih => rw [bivarIterNormMaassRaising₁_succ]; exact (ih.bivarMaassRaising₁ _).smul _

/-- `bivarIterNormMaassRaising₂` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarIterNormMaassRaising₂ (k : ℂ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarIterNormMaassRaising₂ k r F) :=
  (hF.swap.bivarIterNormMaassRaising₁ k r).swap

/-- `bivarMaassLowering₁` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarMaassLowering₁ {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarMaassLowering₁ F) := by
  have heq : ModularForm.bivarMaassLowering₁ F =
      ((-2 * I) • fun p : ℍ × ℍ ↦ (p.1.im : ℂ) ^ (2 : ℤ)) * ModularForm.bivarDbar₁ F := by
    ext p; simp [ModularForm.bivarMaassLowering₁, maassLowering_def, ModularForm.bivarDbar₁,
      mul_assoc]
  exact heq ▸ (((isSmoothOnUpperHalfPlane_im_zpow 2).fst_bivar).smul (-2 * I)).mul
    (isSmooth_bivarDbar₁ hF)

/-- `bivarMaassLowering₂` preserves smoothness on `ℍ × ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarMaassLowering₂ {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarMaassLowering₂ F) :=
  hF.swap.bivarMaassLowering₁.swap

private lemma fderiv_bivar_combo_apply {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    {G : ℍ × ℍ → ℂ} (u₁ u₂ : ℂ × ℂ) (c : ℂ)
    (heq : ∀ q : ℍ × ℍ, G q = (2 : ℂ)⁻¹ * (fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe q) u₁ +
      c * fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe q) u₂)) (p : ℍ × ℍ) (v : ℂ × ℂ) :
    fderiv ℝ (G ∘ bivarOfComplex) (bivarCoe p) v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ (F ∘ bivarOfComplex)) (bivarCoe p) v u₁ +
        c * fderiv ℝ (fderiv ℝ (F ∘ bivarOfComplex)) (bivarCoe p) v u₂) := by
  set H := F ∘ bivarOfComplex
  have hdiffF : DifferentiableAt ℝ (fderiv ℝ H) (bivarCoe p) :=
    ((hF.contDiffAt (bivarUpperSet_mem_nhds p)).fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero
  have hclm : ∀ a : ℂ × ℂ, HasFDerivAt (fun w ↦ fderiv ℝ H w a)
      ((ContinuousLinearMap.apply ℝ ℂ a).comp (fderiv ℝ (fderiv ℝ H) (bivarCoe p))) (bivarCoe p) :=
    fun a ↦ (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp (bivarCoe p) hdiffF.hasFDerivAt
  have hev : (G ∘ bivarOfComplex) =ᶠ[𝓝 (bivarCoe p)]
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ H w u₁ + c * fderiv ℝ H w u₂) := by
    filter_upwards [bivarUpperSet_mem_nhds p] with w hw
    simpa [Function.comp_apply, bivarOfComplex_apply_of_mem hw, bivarCoe, H] using
      heq (⟨w.1, hw.1⟩, ⟨w.2, hw.2⟩)
  have hsum : HasFDerivAt (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ H w u₁ + c * fderiv ℝ H w u₂))
      ((2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ u₁).comp (fderiv ℝ (fderiv ℝ H) (bivarCoe p)) +
        c • (ContinuousLinearMap.apply ℝ ℂ u₂).comp (fderiv ℝ (fderiv ℝ H) (bivarCoe p))))
      (bivarCoe p) := by
    simpa [Pi.add_def] using ((hclm u₁).add ((hclm u₂).const_mul c)).const_mul (2 : ℂ)⁻¹
  rw [hev.fderiv_eq, hsum.fderiv]; simp [mul_add]

private lemma bivar_wirtinger_comm {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    {G₁ G₂ : (ℍ × ℍ → ℂ) → ℍ × ℍ → ℂ} (c₁ c₂ : ℂ)
    (hG₁sm : ∀ {K}, IsSmoothOnBivarUpperHalfPlane K → IsSmoothOnBivarUpperHalfPlane (G₁ K))
    (hG₂sm : ∀ {K}, IsSmoothOnBivarUpperHalfPlane K → IsSmoothOnBivarUpperHalfPlane (G₂ K))
    (hG₁eq : ∀ {K}, IsSmoothOnBivarUpperHalfPlane K → ∀ q : ℍ × ℍ,
      G₁ K q = (2 : ℂ)⁻¹ * (fderiv ℝ (K ∘ bivarOfComplex) (bivarCoe q) (1, 0) +
        c₁ * fderiv ℝ (K ∘ bivarOfComplex) (bivarCoe q) (I, 0)))
    (hG₂eq : ∀ {K}, IsSmoothOnBivarUpperHalfPlane K → ∀ q : ℍ × ℍ,
      G₂ K q = (2 : ℂ)⁻¹ * (fderiv ℝ (K ∘ bivarOfComplex) (bivarCoe q) (0, 1) +
        c₂ * fderiv ℝ (K ∘ bivarOfComplex) (bivarCoe q) (0, I))) :
    G₁ (G₂ F) = G₂ (G₁ F) := by
  ext p
  have hsymm : ∀ a b : ℂ × ℂ, fderiv ℝ (fderiv ℝ (F ∘ bivarOfComplex)) (bivarCoe p) a b =
      fderiv ℝ (fderiv ℝ (F ∘ bivarOfComplex)) (bivarCoe p) b a := fun a b ↦
    ((hF.contDiffAt (bivarUpperSet_mem_nhds p)).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ by simp) |>.isSymmSndFDerivAt (by norm_num)).eq a b
  have h1 := fderiv_bivar_combo_apply hF (0, 1) (0, I) c₂ (hG₂eq hF) p
  have h2 := fderiv_bivar_combo_apply hF (1, 0) (I, 0) c₁ (hG₁eq hF) p
  rw [hG₁eq (hG₂sm hF) p, hG₂eq (hG₁sm hF) p, h1 (1, 0), h1 (I, 0), h2 (0, 1), h2 (0, I),
    hsymm (1, 0) (0, 1), hsymm (1, 0) (0, I), hsymm (I, 0) (0, 1), hsymm (I, 0) (0, I)]; ring

/-- Schwarz commutation of `bivarD₁` and `bivarD₂` on smooth functions on `ℍ × ℍ`. -/
theorem bivarD₁_bivarD₂ {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarD₁ (bivarD₂ F) = bivarD₂ (bivarD₁ F) :=
  bivar_wirtinger_comm hF (-I) (-I) (fun h ↦ h.bivarD₁) (fun h ↦ h.bivarD₂)
    (fun h q ↦ by simpa [sub_eq_add_neg, neg_mul] using (bivar_wirtinger_eq_fderiv h q).1)
    (fun h q ↦ by simpa [sub_eq_add_neg, neg_mul] using (bivar_wirtinger_eq_fderiv h q).2.1)

private lemma bivarDbar₁_bivarD₂ {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarDbar₁ (bivarD₂ F) = bivarD₂ (bivarDbar₁ F) :=
  bivar_wirtinger_comm hF I (-I) isSmooth_bivarDbar₁ (fun h ↦ h.bivarD₂)
    (fun h q ↦ (bivar_wirtinger_eq_fderiv h q).2.2.1)
    (fun h q ↦ by simpa [sub_eq_add_neg, neg_mul] using (bivar_wirtinger_eq_fderiv h q).2.1)

/-- Iterated Schwarz commutation `bivarD₁^[m] (bivarD₂^[n] F) = bivarD₂^[n] (bivarD₁^[m] F)`. -/
theorem iterate_bivarD₁_iterate_bivarD₂ (m n : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarD₁^[m] (bivarD₂^[n] F) = bivarD₂^[n] (bivarD₁^[m] F) := by
  have hstep : ∀ (n : ℕ) {G}, IsSmoothOnBivarUpperHalfPlane G →
      bivarD₁ (bivarD₂^[n] G) = bivarD₂^[n] (bivarD₁ G) := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ihn =>
      intro G hG; rw [Function.iterate_succ_apply', bivarD₁_bivarD₂ (hG.iterate_bivarD₂ n), ihn hG,
        Function.iterate_succ_apply']
  induction m generalizing F with
  | zero => rfl
  | succ m ihm =>
    rw [Function.iterate_succ_apply', ihm hF, hstep n (hF.iterate_bivarD₁ m),
      Function.iterate_succ_apply']

/-- Commutation of `bivarMaassRaising₁` and `bivarMaassRaising₂` on smooth bivariate functions. -/
theorem bivarMaassRaising₁_bivarMaassRaising₂ (k₁ k₂ : ℂ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarMaassRaising₁ k₁ (bivarMaassRaising₂ k₂ F) =
      bivarMaassRaising₂ k₂ (bivarMaassRaising₁ k₁ F) := by
  ext p
  have h1 : (fun τ₁ ↦ bivarMaassRaising₂ k₂ F (τ₁, p.2)) =
      (2 * I) • (fun τ₁ ↦ bivarD₂ F (τ₁, p.2)) + (k₂ / (p.2.im : ℂ)) • fun τ₁ ↦ F (τ₁, p.2) := by
    ext τ₁; simp [bivarMaassRaising₂, maassRaising_def, bivarD₂]
  have h2 : (fun τ₂ ↦ bivarMaassRaising₁ k₁ F (p.1, τ₂)) =
      (2 * I) • (fun τ₂ ↦ bivarD₁ F (p.1, τ₂)) + (k₁ / (p.1.im : ℂ)) • fun τ₂ ↦ F (p.1, τ₂) := by
    ext τ₂; simp [bivarMaassRaising₁, maassRaising_def, bivarD₁]
  rw [bivarMaassRaising₁, h1, maassRaising_add k₁ ((hF.bivarD₂.curry_right p.2).isC1.smul _)
      ((hF.curry_right p.2).isC1.smul _) p.1,
    maassRaising_smul k₁ _ (hF.bivarD₂.curry_right p.2).isC1 p.1,
    maassRaising_smul k₁ _ (hF.curry_right p.2).isC1 p.1,
    bivarMaassRaising₂, h2, maassRaising_add k₂ ((hF.bivarD₁.curry_left p.1).isC1.smul _)
      ((hF.curry_left p.1).isC1.smul _) p.2,
    maassRaising_smul k₂ _ (hF.bivarD₁.curry_left p.1).isC1 p.2,
    maassRaising_smul k₂ _ (hF.curry_left p.1).isC1 p.2]
  simp only [maassRaising_def, ← bivarD₁_def, ← bivarD₂_def, bivarD₁_bivarD₂ hF]; ring

/-- Commutation of `bivarMaassRaising₁` and `bivarIterNormMaassRaising₂` on smooth functions. -/
theorem bivarMaassRaising₁_bivarIterNormMaassRaising₂ (k₁ k₂ : ℂ) (s : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarMaassRaising₁ k₁ (bivarIterNormMaassRaising₂ k₂ s F) =
      bivarIterNormMaassRaising₂ k₂ s (bivarMaassRaising₁ k₁ F) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsm : ∀ (c : ℂ) {G}, IsSmoothOnBivarUpperHalfPlane G →
        bivarMaassRaising₁ k₁ (c • G) = c • bivarMaassRaising₁ k₁ G :=
      fun c G hG ↦ funext fun p ↦ maassRaising_smul k₁ c (hG.curry_right p.2).isC1 p.1
    rw [bivarIterNormMaassRaising₂_succ,
      hsm _ ((hF.bivarIterNormMaassRaising₂ k₂ s).bivarMaassRaising₂ _),
      bivarMaassRaising₁_bivarMaassRaising₂ k₁ _ (hF.bivarIterNormMaassRaising₂ k₂ s), ih,
      bivarIterNormMaassRaising₂_succ]

/-- Commutation of `bivarIterNormMaassRaising₁` and `bivarIterNormMaassRaising₂` on smooth
bivariate functions. -/
theorem bivarIterNormMaassRaising₁_bivarIterNormMaassRaising₂ (k₁ k₂ : ℂ) (r₁ r₂ : ℕ)
    {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarIterNormMaassRaising₁ k₁ r₁ (bivarIterNormMaassRaising₂ k₂ r₂ F) =
      bivarIterNormMaassRaising₂ k₂ r₂ (bivarIterNormMaassRaising₁ k₁ r₁ F) := by
  induction r₁ with
  | zero => simp
  | succ r₁ ih =>
    have hsm : ∀ (c : ℂ) {G : ℍ × ℍ → ℂ}, IsSmoothOnBivarUpperHalfPlane G →
        bivarIterNormMaassRaising₂ k₂ r₂ (c • G) = c • bivarIterNormMaassRaising₂ k₂ r₂ G :=
      fun c G hG ↦ funext fun p ↦ iterNormMaassRaising_smul k₂ c r₂ (hG.curry_left p.1) p.2
    rw [bivarIterNormMaassRaising₁_succ, ih,
      bivarMaassRaising₁_bivarIterNormMaassRaising₂ _ _ r₂
        (hF.bivarIterNormMaassRaising₁ k₁ r₁),
      ← hsm _ ((hF.bivarIterNormMaassRaising₁ k₁ r₁).bivarMaassRaising₁ _),
      ← bivarIterNormMaassRaising₁_succ]

private lemma bivarMaassLowering₁_bivarMaassRaising₂ (k₂ : ℂ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarMaassLowering₁ (bivarMaassRaising₂ k₂ F) =
      bivarMaassRaising₂ k₂ (bivarMaassLowering₁ F) := by
  ext p
  have h1 : (fun τ₁ ↦ bivarMaassRaising₂ k₂ F (τ₁, p.2)) =
      (2 * I) • (fun τ₁ ↦ bivarD₂ F (τ₁, p.2)) + (k₂ / (p.2.im : ℂ)) • fun τ₁ ↦ F (τ₁, p.2) := by
    ext τ₁; simp [bivarMaassRaising₂, maassRaising_def, bivarD₂]
  have h2 : (fun τ₂ ↦ bivarMaassLowering₁ F (p.1, τ₂)) =
      (-2 * I * (p.1.im : ℂ) ^ 2) • fun τ₂ ↦ bivarDbar₁ F (p.1, τ₂) := by
    ext τ₂; simp [bivarMaassLowering₁, maassLowering_def, bivarDbar₁]
  rw [bivarMaassLowering₁, h1, maassLowering_add ((hF.bivarD₂.curry_right p.2).isC1.smul _)
      ((hF.curry_right p.2).isC1.smul _) p.1,
    maassLowering_smul _ (hF.bivarD₂.curry_right p.2).isC1 p.1,
    maassLowering_smul _ (hF.curry_right p.2).isC1 p.1,
    bivarMaassRaising₂, h2,
    maassRaising_smul k₂ _ ((isSmooth_bivarDbar₁ hF).curry_left p.1).isC1 p.2]
  simp only [maassLowering_def, maassRaising_def]
  change 2 * I * (-2 * I * (p.1.im : ℂ) ^ 2 * bivarDbar₁ (bivarD₂ F) p) +
      k₂ / (p.2.im : ℂ) * (-2 * I * (p.1.im : ℂ) ^ 2 * bivarDbar₁ F p) =
    -2 * I * (p.1.im : ℂ) ^ 2 * (2 * I * bivarD₂ (bivarDbar₁ F) p +
      k₂ / (p.2.im : ℂ) * bivarDbar₁ F p)
  rw [bivarDbar₁_bivarD₂ hF]; ring

/-- Commutation of `bivarMaassLowering₁` and `bivarIterNormMaassRaising₂` on smooth functions. -/
theorem bivarMaassLowering₁_bivarIterNormMaassRaising₂ (k₂ : ℂ) (s : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarMaassLowering₁ (bivarIterNormMaassRaising₂ k₂ s F) =
      bivarIterNormMaassRaising₂ k₂ s (bivarMaassLowering₁ F) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsm : ∀ (c : ℂ) {G}, IsSmoothOnBivarUpperHalfPlane G →
        bivarMaassLowering₁ (c • G) = c • bivarMaassLowering₁ G :=
      fun c G hG ↦ funext fun p ↦ maassLowering_smul c (hG.curry_right p.2).isC1 p.1
    rw [bivarIterNormMaassRaising₂_succ,
      hsm _ ((hF.bivarIterNormMaassRaising₂ k₂ s).bivarMaassRaising₂ _),
      bivarMaassLowering₁_bivarMaassRaising₂ _ (hF.bivarIterNormMaassRaising₂ k₂ s), ih,
      bivarIterNormMaassRaising₂_succ]

/-- Commutation of `bivarMaassLowering₂` and `bivarIterNormMaassRaising₁` on smooth functions. -/
theorem bivarMaassLowering₂_bivarIterNormMaassRaising₁ (k₁ : ℂ) (s : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarMaassLowering₂ (bivarIterNormMaassRaising₁ k₁ s F) =
      bivarIterNormMaassRaising₁ k₁ s (bivarMaassLowering₂ F) := by
  have h := bivarMaassLowering₁_bivarIterNormMaassRaising₂ k₁ s hF.swap
  have h1 : bivarIterNormMaassRaising₂ k₁ s (bivarSwap F) =
      bivarSwap (bivarIterNormMaassRaising₁ k₁ s F) := rfl
  have h2 : bivarMaassLowering₁ (bivarSwap F) = bivarSwap (bivarMaassLowering₂ F) := rfl
  ext p; exact congrFun (h1 ▸ h2 ▸ h) (p.2, p.1)

private lemma fderiv_bivarDiag_eq {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F)
    (τ : ℍ) (v : ℂ) :
    fderiv ℝ (bivarDiag F ∘ UpperHalfPlane.ofComplex) τ v =
      fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe (τ, τ)) (v, 0) +
        fderiv ℝ (F ∘ bivarOfComplex) (bivarCoe (τ, τ)) (0, v) := by
  have hdiff : DifferentiableAt ℝ (F ∘ bivarOfComplex) ((τ : ℂ), (τ : ℂ)) :=
    (hF.contDiffAt (bivarUpperSet_mem_nhds (τ, τ))).differentiableAt (by simp)
  have hcomp := HasFDerivAt.comp (f := fun w : ℂ ↦ (w, w)) (τ : ℂ) hdiff.hasFDerivAt
    ((hasFDerivAt_id (𝕜 := ℝ) (τ : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (τ : ℂ)))
  have hv : ((v, v) : ℂ × ℂ) = (v, 0) + (0, v) := by ext <;> simp
  change fderiv ℝ ((F ∘ bivarOfComplex) ∘ fun w ↦ (w, w)) τ v = _
  rw [hcomp.fderiv]; change fderiv ℝ (F ∘ bivarOfComplex) ((τ : ℂ), (τ : ℂ)) (v, v) = _
  rw [hv, map_add]

/-- Diagonal chain rule for `dUpperHalfPlane`: `∂_τ (F^\Delta)(τ) = (∂_{τ₁} F + ∂_{τ₂} F)(τ, τ)`. -/
theorem dUpperHalfPlane_bivarDiag {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) (τ : ℍ) :
    dUpperHalfPlane (bivarDiag F) τ = bivarD₁ F (τ, τ) + bivarD₂ F (τ, τ) := by
  rw [(dUpper_and_dbar_eq_fderiv hF.diag τ).1, fderiv_bivarDiag_eq hF τ 1,
    fderiv_bivarDiag_eq hF τ I, (bivar_wirtinger_eq_fderiv hF (τ, τ)).1,
    (bivar_wirtinger_eq_fderiv hF (τ, τ)).2.1]; ring

/-- Diagonal chain rule for `maassLowering`: `L_τ (F^\Delta)(τ) = (L_{τ₁} F + L_{τ₂} F)(τ, τ)`. -/
theorem maassLowering_bivarDiag {F : ℍ × ℍ → ℂ} (hF : IsSmoothOnBivarUpperHalfPlane F) (τ : ℍ) :
    maassLowering (bivarDiag F) τ =
      bivarMaassLowering₁ F (τ, τ) + bivarMaassLowering₂ F (τ, τ) := by
  have hdbar : dbarUpperHalfPlane (bivarDiag F) τ =
      bivarDbar₁ F (τ, τ) + bivarDbar₂ F (τ, τ) := by
    rw [(dUpper_and_dbar_eq_fderiv hF.diag τ).2, fderiv_bivarDiag_eq hF τ 1,
      fderiv_bivarDiag_eq hF τ I, (bivar_wirtinger_eq_fderiv hF (τ, τ)).2.2.1,
      (bivar_wirtinger_eq_fderiv hF (τ, τ)).2.2.2]; ring
  rw [maassLowering_def, hdbar, bivarMaassLowering₁, bivarMaassLowering₂, maassLowering_def,
    maassLowering_def, bivarDbar₁, bivarDbar₂]; ring

/-- Diagonal chain rule for `maassRaising`:
`R_{τ, k₁ + k₂}(F^\Delta)(τ) = (R_{τ₁, k₁} F + R_{τ₂, k₂} F)(τ, τ)`. -/
theorem maassRaising_bivarDiag (k₁ k₂ : ℂ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (τ : ℍ) :
    maassRaising (k₁ + k₂) (bivarDiag F) τ =
      bivarMaassRaising₁ k₁ F (τ, τ) + bivarMaassRaising₂ k₂ F (τ, τ) := by
  rw [maassRaising_def, dUpperHalfPlane_bivarDiag hF τ, bivarDiag_apply, add_div,
    bivarMaassRaising₁, bivarMaassRaising₂, maassRaising_def, maassRaising_def, bivarD₁, bivarD₂]
  ring

/-! ### 3. Componentwise Slash Action and Non-Holomorphic Rankin–Cohen Brackets -/

/-- Componentwise slash action `(F |_{(k₁, k₂)} (g₁, g₂))(τ₁, τ₂)` on `ℍ × ℍ → ℂ`. -/
def bivarSlash (k₁ k₂ : ℤ) (F : ℍ × ℍ → ℂ) (g₁ g₂ : GL (Fin 2) ℝ) (p : ℍ × ℍ) : ℂ :=
  ((fun τ₁ ↦ ((fun τ₂ ↦ F (τ₁, τ₂)) ∣[k₂] g₂) p.2) ∣[k₁] g₁) p.1

theorem bivarSlash_def (k₁ k₂ : ℤ) (F : ℍ × ℍ → ℂ) (g₁ g₂ : GL (Fin 2) ℝ) :
    bivarSlash k₁ k₂ F g₁ g₂ =
      fun p : ℍ × ℍ ↦ ((fun τ₁ ↦ ((fun τ₂ ↦ F (τ₁, τ₂)) ∣[k₂] g₂) p.2) ∣[k₁] g₁) p.1 := rfl

@[simp, grind =] theorem bivarSlash_apply (k₁ k₂ : ℤ) (F : ℍ × ℍ → ℂ) (g₁ g₂ : GL (Fin 2) ℝ)
    (p : ℍ × ℍ) :
    bivarSlash k₁ k₂ F g₁ g₂ p =
      ((fun τ₁ ↦ ((fun τ₂ ↦ F (τ₁, τ₂)) ∣[k₂] g₂) p.2) ∣[k₁] g₁) p.1 := rfl

/-- Explicit positive-determinant coordinate formula for `bivarSlash`. -/
theorem bivarSlash_apply_of_det_pos (k₁ k₂ : ℤ) (F : ℍ × ℍ → ℂ) {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < g₁.det.val) (hg₂ : 0 < g₂.det.val) (p : ℍ × ℍ) :
    bivarSlash k₁ k₂ F g₁ g₂ p =
      (g₁.det.val : ℂ) ^ (k₁ - 1) * (g₂.det.val : ℂ) ^ (k₂ - 1) *
        UpperHalfPlane.denom g₁ p.1 ^ (-k₁) * UpperHalfPlane.denom g₂ p.2 ^ (-k₂) *
        F (g₁ • p.1, g₂ • p.2) := by
  rw [bivarSlash_apply, ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hg₁,
    ContinuousAlgEquiv.refl_apply, abs_of_pos hg₁, ModularForm.slash_apply, UpperHalfPlane.σ,
    ite_eq_left hg₂, ContinuousAlgEquiv.refl_apply, abs_of_pos hg₂]; ring

/-- Diagonal compatibility of `bivarSlash` with univariate slash for `0 < det g`. -/
theorem bivarDiag_bivarSlash (k₁ k₂ : ℤ) (F : ℍ × ℍ → ℂ) {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) :
    bivarDiag (bivarSlash k₁ k₂ F g g) = (g.det.val : ℂ)⁻¹ • (bivarDiag F ∣[k₁ + k₂] g) := by
  ext τ
  have hdet : (g.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hg)
  have hden : UpperHalfPlane.denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
  rw [bivarDiag_apply, bivarSlash_apply_of_det_pos k₁ k₂ F hg hg (τ, τ), Pi.smul_apply, smul_eq_mul,
    ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left hg, ContinuousAlgEquiv.refl_apply,
    abs_of_pos hg, bivarDiag_apply]; dsimp only
  have hz1 : (g.det.val : ℂ) ^ (k₁ - 1) * (g.det.val : ℂ) ^ (k₂ - 1) =
      (g.det.val : ℂ)⁻¹ * (g.det.val : ℂ) ^ (k₁ + k₂ - 1) := by
    rw [← zpow_neg_one, ← zpow_add₀ hdet, ← zpow_add₀ hdet]; congr 1; omega
  have hz2 : UpperHalfPlane.denom g τ ^ (-k₁) * UpperHalfPlane.denom g τ ^ (-k₂) =
      UpperHalfPlane.denom g τ ^ (-(k₁ + k₂)) := by rw [← zpow_add₀ hden]; congr 1; omega
  linear_combination UpperHalfPlane.denom g τ ^ (-(k₁ + k₂)) * F (g • τ, g • τ) * hz1 +
    (g.det.val : ℂ) ^ (k₁ - 1) * (g.det.val : ℂ) ^ (k₂ - 1) * F (g • τ, g • τ) * hz2

/-- Tensor-product compatibility of `bivarSlash` for `0 < det g₁` and `0 < det g₂`. -/
theorem bivarSlash_mul_bivar (k₁ k₂ : ℤ) (f₁ f₂ : ℍ → ℂ) {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < g₁.det.val) (hg₂ : 0 < g₂.det.val) (p : ℍ × ℍ) :
    bivarSlash k₁ k₂ (fun q : ℍ × ℍ ↦ f₁ q.1 * f₂ q.2) g₁ g₂ p =
      (f₁ ∣[k₁] g₁) p.1 * (f₂ ∣[k₂] g₂) p.2 := by
  rw [bivarSlash_apply_of_det_pos k₁ k₂ _ hg₁ hg₂ p, ModularForm.slash_apply,
    ModularForm.slash_apply, UpperHalfPlane.σ, UpperHalfPlane.σ, ite_eq_left hg₁, ite_eq_left hg₂,
    ContinuousAlgEquiv.refl_apply, ContinuousAlgEquiv.refl_apply, abs_of_pos hg₁, abs_of_pos hg₂]
  ring

/-- `bivarSlash` preserves smoothness on `ℍ × ℍ` for positive-determinant matrices. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarSlash (k₁ k₂ : ℤ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < g₁.det.val) (hg₂ : 0 < g₂.det.val) :
    IsSmoothOnBivarUpperHalfPlane (ModularForm.bivarSlash k₁ k₂ F g₁ g₂) := by
  let moeb (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ := UpperHalfPlane.num g z / UpperHalfPlane.denom g z
  have hmoeb : ∀ {g : GL (Fin 2) ℝ}, 0 < g.det.val →
      ContDiffOn ℝ ∞ (moeb g) upperSet ∧ Set.MapsTo (moeb g) upperSet upperSet := fun {g} hg ↦
    ⟨(((contDiffOn_const (c := (g 0 0 : ℂ))).mul contDiffOn_id).add
        (contDiffOn_const (c := (g 0 1 : ℂ)))).div
        (((contDiffOn_const (c := (g 1 0 : ℂ))).mul contDiffOn_id).add
          (contDiffOn_const (c := (g 1 1 : ℂ))))
        (fun _ hw ↦ UpperHalfPlane.denom_ne_zero_of_im g (ne_of_gt hw)) |>.restrict_scalars ℝ,
      fun w hw ↦ by
        change 0 < (UpperHalfPlane.num g w / UpperHalfPlane.denom g w).im
        rw [UpperHalfPlane.moebius_im]
        exact div_pos (mul_pos hg hw) (UpperHalfPlane.normSq_denom_pos g (ne_of_gt hw))⟩
  have hm1 := hmoeb hg₁; have hm2 := hmoeb hg₂
  have hcomp : IsSmoothOnBivarUpperHalfPlane (fun p : ℍ × ℍ ↦ F (g₁ • p.1, g₂ • p.2)) := by
    refine (ContDiffOn.comp hF
      ((hm1.1.comp (s := bivarUpperSet) contDiff_fst.contDiffOn (fun _ hw ↦ hw.1)).prodMk
        (hm2.1.comp (s := bivarUpperSet) contDiff_snd.contDiffOn (fun _ hw ↦ hw.2)))
      (fun _ hw ↦ ⟨hm1.2 hw.1, hm2.2 hw.2⟩)).congr fun ⟨w₁, w₂⟩ hw ↦ ?_
    simp only [Function.comp_apply, Prod.map_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw.1,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw.2, moeb]
    rw [← UpperHalfPlane.coe_smul_of_det_pos hg₁ ⟨w₁, hw.1⟩,
      ← UpperHalfPlane.coe_smul_of_det_pos hg₂ ⟨w₂, hw.2⟩, UpperHalfPlane.ofComplex_apply,
      UpperHalfPlane.ofComplex_apply]
  have hd (g : GL (Fin 2) ℝ) (n : ℤ) :
      IsSmoothOnUpperHalfPlane (fun τ : ℍ ↦ UpperHalfPlane.denom g τ ^ n) :=
    ((isHolomorphicOnUpperHalfPlane_iff _).mpr
      (UpperHalfPlane.mdifferentiable_denom_zpow g n)).isSmooth
  have heq : ModularForm.bivarSlash k₁ k₂ F g₁ g₂ =
      ((g₁.det.val : ℂ) ^ (k₁ - 1) * (g₂.det.val : ℂ) ^ (k₂ - 1)) •
        ((fun p : ℍ × ℍ ↦ UpperHalfPlane.denom g₁ p.1 ^ (-k₁) *
          UpperHalfPlane.denom g₂ p.2 ^ (-k₂)) * fun p : ℍ × ℍ ↦ F (g₁ • p.1, g₂ • p.2)) := by
    ext p; rw [bivarSlash_apply_of_det_pos k₁ k₂ F hg₁ hg₂ p]
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  exact heq ▸ (((hd g₁ (-k₁)).mul_bivar (hd g₂ (-k₂))).mul hcomp).smul _

/-- The `r`-th bivariate non-holomorphic Rankin–Cohen diagonal operator
`𝒞_{(k₁, k₂), r}(F) : ℍ → ℂ` for `(k₁, k₂) ∈ ℚ²` and `r ∈ ℕ`. -/
def bivarRankinCohen (k₁ k₂ : ℚ) (r : ℕ) (F : ℍ × ℍ → ℂ) (τ : ℍ) : ℂ :=
  ((2 * Real.pi * I) ^ r)⁻¹ *
    ∑ s ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) * (bivarD₁^[r - s] (bivarD₂^[s] F)) (τ, τ)

/-- The `r`-th binary non-holomorphic Rankin–Cohen bracket `[f₁, f₂]_{(k₁, k₂), r} : ℍ → ℂ` for
`(k₁, k₂) ∈ ℚ²` and `r ∈ ℕ`. -/
def realAnalyticRankinCohen (k₁ k₂ : ℚ) (r : ℕ) (f₁ f₂ : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ((2 * Real.pi * I) ^ r)⁻¹ *
    ∑ s ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
        (dUpperHalfPlane^[r - s] f₁) τ * (dUpperHalfPlane^[s] f₂) τ

theorem bivarRankinCohen_def (k₁ k₂ : ℚ) (r : ℕ) (F : ℍ × ℍ → ℂ) :
    bivarRankinCohen k₁ k₂ r F = fun τ : ℍ ↦ ((2 * Real.pi * I) ^ r)⁻¹ *
      ∑ s ∈ Finset.range (r + 1), (-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
        (bivarD₁^[r - s] (bivarD₂^[s] F)) (τ, τ) := rfl

@[simp, grind =] theorem bivarRankinCohen_apply (k₁ k₂ : ℚ) (r : ℕ) (F : ℍ × ℍ → ℂ) (τ : ℍ) :
    bivarRankinCohen k₁ k₂ r F τ = ((2 * Real.pi * I) ^ r)⁻¹ *
      ∑ s ∈ Finset.range (r + 1), (-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
        (bivarD₁^[r - s] (bivarD₂^[s] F)) (τ, τ) := rfl

theorem realAnalyticRankinCohen_def (k₁ k₂ : ℚ) (r : ℕ) (f₁ f₂ : ℍ → ℂ) :
    realAnalyticRankinCohen k₁ k₂ r f₁ f₂ = fun τ : ℍ ↦ ((2 * Real.pi * I) ^ r)⁻¹ *
      ∑ s ∈ Finset.range (r + 1), (-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
        (dUpperHalfPlane^[r - s] f₁) τ * (dUpperHalfPlane^[s] f₂) τ := rfl

@[simp, grind =] theorem realAnalyticRankinCohen_apply (k₁ k₂ : ℚ) (r : ℕ) (f₁ f₂ : ℍ → ℂ)
    (τ : ℍ) :
    realAnalyticRankinCohen k₁ k₂ r f₁ f₂ τ = ((2 * Real.pi * I) ^ r)⁻¹ *
      ∑ s ∈ Finset.range (r + 1), (-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
        (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ) *
        (dUpperHalfPlane^[r - s] f₁) τ * (dUpperHalfPlane^[s] f₂) τ := rfl

@[simp, grind =] theorem bivarRankinCohen_zero (k₁ k₂ : ℚ) (F : ℍ × ℍ → ℂ) :
    bivarRankinCohen k₁ k₂ 0 F = bivarDiag F := by ext τ; simp

@[simp, grind =] theorem realAnalyticRankinCohen_zero (k₁ k₂ : ℚ) (f₁ f₂ : ℍ → ℂ) :
    realAnalyticRankinCohen k₁ k₂ 0 f₁ f₂ = f₁ * f₂ := by ext τ; simp

/-- Iterated `dUpperHalfPlane` vanishes on the zero function. -/
theorem iterate_dUpperHalfPlane_zero (n : ℕ) : (dUpperHalfPlane^[n] 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; ext z; exact dUpperHalfPlane_zero z

@[simp, grind =] theorem bivarRankinCohen_zero_right (k₁ k₂ : ℚ) (r : ℕ) :
    bivarRankinCohen k₁ k₂ r 0 = 0 := by
  have hD₂ : ∀ s : ℕ, bivarD₂^[s] (0 : ℍ × ℍ → ℂ) = 0 := fun s ↦ funext fun p ↦
    (iterate_bivarD₂_apply s 0 p).trans (congrFun (iterate_dUpperHalfPlane_zero s) p.2)
  have hD₁ : ∀ m : ℕ, bivarD₁^[m] (0 : ℍ × ℍ → ℂ) = 0 := fun m ↦ funext fun p ↦
    (iterate_bivarD₁_apply m 0 p).trans (congrFun (iterate_dUpperHalfPlane_zero m) p.1)
  ext τ; simp [hD₂, hD₁]

@[simp, grind =] theorem realAnalyticRankinCohen_zero_left (k₁ k₂ : ℚ) (r : ℕ) (f₂ : ℍ → ℂ) :
    realAnalyticRankinCohen k₁ k₂ r 0 f₂ = 0 := by ext τ; simp [iterate_dUpperHalfPlane_zero]

@[simp, grind =] theorem realAnalyticRankinCohen_zero_right (k₁ k₂ : ℚ) (r : ℕ) (f₁ : ℍ → ℂ) :
    realAnalyticRankinCohen k₁ k₂ r f₁ 0 = 0 := by ext τ; simp [iterate_dUpperHalfPlane_zero]

/-- Additivity of `dUpperHalfPlane^[n]` on smooth functions on `ℍ`. -/
theorem iterate_dUpperHalfPlane_add (n : ℕ) {f g : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f)
    (hg : IsSmoothOnUpperHalfPlane g) :
    dUpperHalfPlane^[n] (f + g) = dUpperHalfPlane^[n] f + dUpperHalfPlane^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih]
    exact funext (dUpperHalfPlane_add (hf.iterate_dUpperHalfPlane n).isC1
      (hg.iterate_dUpperHalfPlane n).isC1)

/-- Scalar linearity of `dUpperHalfPlane^[n]` on smooth functions on `ℍ`. -/
theorem iterate_dUpperHalfPlane_smul (n : ℕ) (c : ℂ) {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) :
    dUpperHalfPlane^[n] (c • f) = c • dUpperHalfPlane^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext (dUpperHalfPlane_smul c (hf.iterate_dUpperHalfPlane n).isC1)

/-- Tensor-product specialization: `𝒞_{(k₁, k₂), r}(f₁ ⊗ f₂) = [f₁, f₂]_{(k₁, k₂), r}`. -/
theorem bivarRankinCohen_mul_bivar (k₁ k₂ : ℚ) (r : ℕ) {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hf₂ : IsSmoothOnUpperHalfPlane f₂) :
    bivarRankinCohen k₁ k₂ r (fun p : ℍ × ℍ ↦ f₁ p.1 * f₂ p.2) =
      realAnalyticRankinCohen k₁ k₂ r f₁ f₂ := by
  ext τ; simp only [bivarRankinCohen_apply, realAnalyticRankinCohen_apply]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : bivarD₂^[s] (fun p : ℍ × ℍ ↦ f₁ p.1 * f₂ p.2) =
      fun p : ℍ × ℍ ↦ f₁ p.1 * (dUpperHalfPlane^[s] f₂) p.2 := by
    ext p; rw [iterate_bivarD₂_apply]
    exact congrFun (iterate_dUpperHalfPlane_smul s (f₁ p.1) hf₂) p.2
  have hrs : (bivarD₁^[r - s] (bivarD₂^[s] (fun p : ℍ × ℍ ↦ f₁ p.1 * f₂ p.2))) (τ, τ) =
      (dUpperHalfPlane^[r - s] f₁) τ * (dUpperHalfPlane^[s] f₂) τ := by
    rw [hs, iterate_bivarD₁_apply, show (fun τ₁ ↦ f₁ τ₁ * (dUpperHalfPlane^[s] f₂) τ) =
      (dUpperHalfPlane^[s] f₂ τ) • f₁ by ext z; simp [mul_comm]]
    simpa [mul_comm] using
      congrFun (iterate_dUpperHalfPlane_smul (r - s) (dUpperHalfPlane^[s] f₂ τ) hf₁) τ
  rw [hrs]; ring

/-- `bivarRankinCohen` maps smooth functions on `ℍ × ℍ` to smooth functions on `ℍ`. -/
theorem IsSmoothOnBivarUpperHalfPlane.bivarRankinCohen (k₁ k₂ : ℚ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    IsSmoothOnUpperHalfPlane (ModularForm.bivarRankinCohen k₁ k₂ r F) := by
  have heq : ModularForm.bivarRankinCohen k₁ k₂ r F =
      ((2 * Real.pi * I) ^ r)⁻¹ • fun τ : ℍ ↦ ∑ s ∈ Finset.range (r + 1),
        (((-1 : ℂ) ^ s * (Ring.choose (k₁ + (r : ℚ) - 1) s : ℂ) *
          (Ring.choose (k₂ + (r : ℚ) - 1) (r - s) : ℂ)) •
            bivarDiag (ModularForm.bivarD₁^[r - s] (ModularForm.bivarD₂^[s] F))) τ := by
    ext τ; simp [ModularForm.bivarRankinCohen]
  exact heq ▸ (IsSmoothOnUpperHalfPlane.finset_sum _ _ fun s _ ↦
    ((((hF.iterate_bivarD₂ s).iterate_bivarD₁ (r - s)).diag).smul _)).smul _

/-- `realAnalyticRankinCohen` preserves smoothness on `ℍ`. -/
theorem IsSmoothOnUpperHalfPlane.realAnalyticRankinCohen (k₁ k₂ : ℚ) (r : ℕ) {f₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hf₂ : IsSmoothOnUpperHalfPlane f₂) :
    IsSmoothOnUpperHalfPlane (ModularForm.realAnalyticRankinCohen k₁ k₂ r f₁ f₂) :=
  bivarRankinCohen_mul_bivar k₁ k₂ r hf₁ hf₂ ▸ (hf₁.mul_bivar hf₂).bivarRankinCohen k₁ k₂ r

/-- Additivity of `bivarRankinCohen` on smooth bivariate functions. -/
theorem bivarRankinCohen_add (k₁ k₂ : ℚ) (r : ℕ) {F G : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (hG : IsSmoothOnBivarUpperHalfPlane G) :
    bivarRankinCohen k₁ k₂ r (F + G) =
      bivarRankinCohen k₁ k₂ r F + bivarRankinCohen k₁ k₂ r G := by
  ext τ; simp only [bivarRankinCohen_apply, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : bivarD₂^[s] (F + G) = bivarD₂^[s] F + bivarD₂^[s] G := funext fun p ↦ by
    rw [iterate_bivarD₂_apply, show (fun τ₂ ↦ (F + G) (p.1, τ₂)) =
        (fun τ₂ ↦ F (p.1, τ₂)) + fun τ₂ ↦ G (p.1, τ₂) from rfl,
      iterate_dUpperHalfPlane_add s (hF.curry_left p.1) (hG.curry_left p.1), Pi.add_apply,
      ← iterate_bivarD₂_apply, ← iterate_bivarD₂_apply, Pi.add_apply]
  rw [hs, iterate_bivarD₁_apply, show (fun τ₁ ↦ (bivarD₂^[s] F + bivarD₂^[s] G) (τ₁, τ)) =
      (fun τ₁ ↦ bivarD₂^[s] F (τ₁, τ)) + fun τ₁ ↦ bivarD₂^[s] G (τ₁, τ) from rfl,
    iterate_dUpperHalfPlane_add (r - s) ((hF.iterate_bivarD₂ s).curry_right τ)
      ((hG.iterate_bivarD₂ s).curry_right τ), Pi.add_apply,
    ← iterate_bivarD₁_apply _ _ (τ, τ), ← iterate_bivarD₁_apply _ _ (τ, τ), mul_add]

/-- Scalar linearity of `bivarRankinCohen` on smooth bivariate functions. -/
theorem bivarRankinCohen_smul (k₁ k₂ : ℚ) (r : ℕ) (c : ℂ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarRankinCohen k₁ k₂ r (c • F) = c • bivarRankinCohen k₁ k₂ r F := by
  ext τ; simp only [bivarRankinCohen_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : bivarD₂^[s] (c • F) = c • bivarD₂^[s] F := funext fun p ↦ by
    rw [iterate_bivarD₂_apply, show (fun τ₂ ↦ (c • F) (p.1, τ₂)) = c • fun τ₂ ↦ F (p.1, τ₂) from
        rfl, iterate_dUpperHalfPlane_smul s c (hF.curry_left p.1), Pi.smul_apply,
      ← iterate_bivarD₂_apply, Pi.smul_apply]
  rw [hs, iterate_bivarD₁_apply, show (fun τ₁ ↦ (c • bivarD₂^[s] F) (τ₁, τ)) =
      c • fun τ₁ ↦ bivarD₂^[s] F (τ₁, τ) from rfl,
    iterate_dUpperHalfPlane_smul (r - s) c ((hF.iterate_bivarD₂ s).curry_right τ), Pi.smul_apply,
    smul_eq_mul, ← iterate_bivarD₁_apply _ _ (τ, τ)]; ring

/-- Subtraction linearity of `bivarRankinCohen` on smooth bivariate functions. -/
theorem bivarRankinCohen_sub (k₁ k₂ : ℚ) (r : ℕ) {F G : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) (hG : IsSmoothOnBivarUpperHalfPlane G) :
    bivarRankinCohen k₁ k₂ r (F - G) =
      bivarRankinCohen k₁ k₂ r F - bivarRankinCohen k₁ k₂ r G := by
  rw [sub_eq_add_neg, bivarRankinCohen_add k₁ k₂ r hF hG.neg, show -G = (-1 : ℂ) • G by ext; simp,
    bivarRankinCohen_smul k₁ k₂ r (-1) hG, neg_one_smul, sub_eq_add_neg]

/-- Graded reflection symmetry: `[f₂, f₁]_{(k₂, k₁), r} = (-1)^r • [f₁, f₂]_{(k₁, k₂), r}`. -/
theorem realAnalyticRankinCohen_swap (k₁ k₂ : ℚ) (r : ℕ) (f₁ f₂ : ℍ → ℂ) :
    realAnalyticRankinCohen k₂ k₁ r f₂ f₁ =
      (-1 : ℂ) ^ r • realAnalyticRankinCohen k₁ k₂ r f₁ f₂ := by
  ext τ; simp only [realAnalyticRankinCohen_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm ((-1 : ℂ) ^ r), ← Finset.sum_range_reflect]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle := Finset.mem_range_succ_iff.mp hs
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hsle, neg_one_pow_sub hsle]; ring

/-- Graded reflection symmetry of `bivarRankinCohen` under coordinate swap on smooth functions. -/
theorem bivarRankinCohen_swap (k₁ k₂ : ℚ) (r : ℕ) {F : ℍ × ℍ → ℂ}
    (hF : IsSmoothOnBivarUpperHalfPlane F) :
    bivarRankinCohen k₂ k₁ r (fun p : ℍ × ℍ ↦ F (p.2, p.1)) =
      (-1 : ℂ) ^ r • bivarRankinCohen k₁ k₂ r F := by
  have hD₂ : ∀ (n : ℕ) (G), bivarD₂^[n] (bivarSwap G) = bivarSwap (bivarD₁^[n] G) := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ _ ih => exact fun G ↦ ih (bivarD₁ G)
  have hD₁ : ∀ (m : ℕ) (G), bivarD₁^[m] (bivarSwap G) = bivarSwap (bivarD₂^[m] G) := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ _ ih => exact fun G ↦ ih (bivarD₂ G)
  ext τ; simp only [bivarRankinCohen_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm ((-1 : ℂ) ^ r), ← Finset.sum_range_reflect]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle := Finset.mem_range_succ_iff.mp hs
  change (-1 : ℂ) ^ (r + 1 - 1 - s) * (Ring.choose (k₂ + (r : ℚ) - 1) (r + 1 - 1 - s) : ℂ) *
      (Ring.choose (k₁ + (r : ℚ) - 1) (r - (r + 1 - 1 - s)) : ℂ) *
      (bivarD₁^[r - (r + 1 - 1 - s)] (bivarD₂^[r + 1 - 1 - s] (bivarSwap F))) (τ, τ) = _
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hsle, hD₂ (r - s) F, hD₁ s (bivarD₁^[r - s] F),
    bivarSwap, ← iterate_bivarD₁_iterate_bivarD₂ (r - s) s hF, neg_one_pow_sub hsle]; ring

/-- Left additivity of `realAnalyticRankinCohen` on smooth functions. -/
theorem realAnalyticRankinCohen_add_left (k₁ k₂ : ℚ) (r : ℕ) {f₁ g₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hg₁ : IsSmoothOnUpperHalfPlane g₁) :
    realAnalyticRankinCohen k₁ k₂ r (f₁ + g₁) f₂ =
      realAnalyticRankinCohen k₁ k₂ r f₁ f₂ + realAnalyticRankinCohen k₁ k₂ r g₁ f₂ := by
  ext τ
  simp only [realAnalyticRankinCohen_apply, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by
    rw [iterate_dUpperHalfPlane_add (r - s) hf₁ hg₁, Pi.add_apply]; ring)

/-- Right additivity of `realAnalyticRankinCohen` on smooth functions. -/
theorem realAnalyticRankinCohen_add_right (k₁ k₂ : ℚ) (r : ℕ) (f₁ : ℍ → ℂ) {f₂ g₂ : ℍ → ℂ}
    (hf₂ : IsSmoothOnUpperHalfPlane f₂) (hg₂ : IsSmoothOnUpperHalfPlane g₂) :
    realAnalyticRankinCohen k₁ k₂ r f₁ (f₂ + g₂) =
      realAnalyticRankinCohen k₁ k₂ r f₁ f₂ + realAnalyticRankinCohen k₁ k₂ r f₁ g₂ := by
  ext τ
  simp only [realAnalyticRankinCohen_apply, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun s _ ↦ by
    rw [iterate_dUpperHalfPlane_add s hf₂ hg₂, Pi.add_apply, mul_add])

/-- Left scalar linearity of `realAnalyticRankinCohen` on smooth functions. -/
theorem realAnalyticRankinCohen_smul_left (k₁ k₂ : ℚ) (r : ℕ) (c : ℂ) {f₁ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (f₂ : ℍ → ℂ) :
    realAnalyticRankinCohen k₁ k₂ r (c • f₁) f₂ = c • realAnalyticRankinCohen k₁ k₂ r f₁ f₂ := by
  ext τ; simp only [realAnalyticRankinCohen_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [iterate_dUpperHalfPlane_smul (r - s) c hf₁, Pi.smul_apply, smul_eq_mul]; ring

/-- Right scalar linearity of `realAnalyticRankinCohen` on smooth functions. -/
theorem realAnalyticRankinCohen_smul_right (k₁ k₂ : ℚ) (r : ℕ) (c : ℂ) (f₁ : ℍ → ℂ)
    {f₂ : ℍ → ℂ} (hf₂ : IsSmoothOnUpperHalfPlane f₂) :
    realAnalyticRankinCohen k₁ k₂ r f₁ (c • f₂) = c • realAnalyticRankinCohen k₁ k₂ r f₁ f₂ := by
  ext τ; simp only [realAnalyticRankinCohen_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [iterate_dUpperHalfPlane_smul s c hf₂, Pi.smul_apply, smul_eq_mul]; ring

/-- Left subtraction linearity of `realAnalyticRankinCohen` on smooth functions. -/
theorem realAnalyticRankinCohen_sub_left (k₁ k₂ : ℚ) (r : ℕ) {f₁ g₁ f₂ : ℍ → ℂ}
    (hf₁ : IsSmoothOnUpperHalfPlane f₁) (hg₁ : IsSmoothOnUpperHalfPlane g₁) :
    realAnalyticRankinCohen k₁ k₂ r (f₁ - g₁) f₂ =
      realAnalyticRankinCohen k₁ k₂ r f₁ f₂ - realAnalyticRankinCohen k₁ k₂ r g₁ f₂ := by
  rw [sub_eq_add_neg, realAnalyticRankinCohen_add_left k₁ k₂ r hf₁ hg₁.neg,
    show -g₁ = (-1 : ℂ) • g₁ by ext; simp, realAnalyticRankinCohen_smul_left k₁ k₂ r (-1) hg₁ f₂,
    neg_one_smul, sub_eq_add_neg]

/-- Right subtraction linearity of `realAnalyticRankinCohen` on smooth functions. -/
theorem realAnalyticRankinCohen_sub_right (k₁ k₂ : ℚ) (r : ℕ) (f₁ : ℍ → ℂ) {f₂ g₂ : ℍ → ℂ}
    (hf₂ : IsSmoothOnUpperHalfPlane f₂) (hg₂ : IsSmoothOnUpperHalfPlane g₂) :
    realAnalyticRankinCohen k₁ k₂ r f₁ (f₂ - g₂) =
      realAnalyticRankinCohen k₁ k₂ r f₁ f₂ - realAnalyticRankinCohen k₁ k₂ r f₁ g₂ := by
  rw [sub_eq_add_neg, realAnalyticRankinCohen_add_right k₁ k₂ r f₁ hf₂ hg₂.neg,
    show -g₂ = (-1 : ℂ) • g₂ by ext; simp, realAnalyticRankinCohen_smul_right k₁ k₂ r (-1) f₁ hg₂,
    neg_one_smul, sub_eq_add_neg]

end ModularForm

end
