module

public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov

/-!
# Complex Riesz–Markov Representation and Antisymmetrized Product Measures

Establishes the complex Riesz–Markov–Kakutani representation theorem on compact metric spaces via
real and imaginary decomposition into `SignedRieszMarkov`, pushforward variation support bounds,
off-diagonal restriction, and single-axis antisymmetrization for complex product measures against
antisymmetric kernels.

## Main declarations

- `MeasureTheory.exists_complexMeasure_integralContinuousMap_eq`: every continuous `ℂ`-linear
  functional on `C(K, ℂ)` over a compact metric space `K` is represented by a `ComplexMeasure K`.
- `MeasureTheory.complexMeasure_integralContinuousMap_dirac_unitInterval`: concrete Dirac witness
  on `Set.Icc (0 : ℝ) 1`.
- `MeasureTheory.ComplexMeasure.variation_map_compl_eq_zero`: vanishing of the pushforward
  variation outside a measurable superset of the range.
- `MeasureTheory.ComplexMeasure.restrictOffDiagonal`,
  `MeasureTheory.ComplexMeasure.variation_restrictOffDiagonal_le`,
  `MeasureTheory.ComplexMeasure.variation_restrictOffDiagonal_diagonal`,
  `MeasureTheory.ComplexMeasure.integral_mul_restrictOffDiagonal`: restriction of a complex
  product measure to the complement of the diagonal.
- `MeasureTheory.ComplexMeasure.antisymmetrizeAxis`,
  `MeasureTheory.ComplexMeasure.variation_antisymmetrizeAxis_diagonal`,
  `MeasureTheory.ComplexMeasure.variation_antisymmetrizeAxis_fst_singleton`,
  `MeasureTheory.ComplexMeasure.integral_mul_antisymmetrizeAxis`: axis antisymmetrization
  removing mass from the diagonal and from `{x} ×ˢ Set.univ` while preserving integrals of
  antisymmetric kernels.
- `MeasureTheory.ComplexMeasure.antisymmetrizeAxis_dirac_complex`: concrete witness on `ℂ × ℂ`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Complex Riesz–Markov–Kakutani representation -/

section ComplexRieszMarkov

private def realToComplexCLM (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    C(K, ℝ) →L[ℝ] C(K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.realToRCLike ℂ
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    1 fun f ↦ by
      rw [one_mul]
      have h : dist (f.realToRCLike ℂ) 0 = dist f 0 :=
        (ContinuousMap.isometry_realToRCLike K ℂ).dist_eq f 0
      simpa [dist_eq_norm, show (0 : C(K, ℝ)).realToRCLike ℂ = 0 by ext x; simp] using h.le

/-- Every continuous `ℂ`-linear functional on `C(K, ℂ)` over a compact metric space `K` is
represented by integration against a complex Borel measure. -/
theorem exists_complexMeasure_integralContinuousMap_eq {K : Type*} [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (Φ : StrongDual ℂ C(K, ℂ)) :
    ∃ μ : ComplexMeasure K, μ.integralContinuousMap = Φ := by
  let φRe : StrongDual ℝ C(K, ℝ) :=
    Complex.reCLM.comp ((Φ.restrictScalars ℝ).comp (realToComplexCLM K))
  let φIm : StrongDual ℝ C(K, ℝ) :=
    Complex.imCLM.comp ((Φ.restrictScalars ℝ).comp (realToComplexCLM K))
  let σ₁ : SignedMeasure K := (signedRieszMarkovEquiv φRe).toSignedMeasure
  let σ₂ : SignedMeasure K := (signedRieszMarkovEquiv φIm).toSignedMeasure
  let μ : ComplexMeasure K := σ₁.toComplexMeasure σ₂
  refine ⟨μ, ?_⟩
  have hreal (g : C(K, ℝ)) :
      μ.integralContinuousMap (g.realToRCLike ℂ) = Φ (g.realToRCLike ℂ) := by
    have hg : μ.Integrable (fun x ↦ g x) := g.continuous.integrable_of_compactSpace
    have hre_eq : VectorMeasure.scalarMeasureRealPart μ = σ₁ := by
      rw [VectorMeasure.scalarMeasureRealPart_eq_re]
      exact SignedMeasure.re_toComplexMeasure σ₁ σ₂
    have him_eq : VectorMeasure.scalarMeasureImagPart μ = σ₂ := by
      rw [VectorMeasure.scalarMeasureImagPart_eq_im]
      exact SignedMeasure.im_toComplexMeasure σ₁ σ₂
    have hσ₁ : σ₁.Integrable (fun x ↦ g x) := by
      simpa [hre_eq] using hg.scalarMeasureRealPart
    have hσ₂ : σ₂.Integrable (fun x ↦ g x) := by
      simpa [him_eq] using hg.scalarMeasureImagPart
    have hre_int :
        (μ.integralContinuousMap (g.realToRCLike ℂ)).re = (Φ (g.realToRCLike ℂ)).re := by
      have hre := VectorMeasure.re_integral_ofReal (𝕜 := ℂ) hg
      rw [hre_eq, VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ₁ hσ₁] at hre
      rw [VectorMeasure.integralContinuousMap_apply]
      exact hre.trans (signedRieszMarkovEquiv_apply_integral φRe g).symm
    have him_int :
        (μ.integralContinuousMap (g.realToRCLike ℂ)).im = (Φ (g.realToRCLike ℂ)).im := by
      have him := VectorMeasure.im_integral_ofReal (𝕜 := ℂ) hg
      rw [him_eq, VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ₂ hσ₂] at him
      rw [VectorMeasure.integralContinuousMap_apply]
      exact him.trans (signedRieszMarkovEquiv_apply_integral φIm g).symm
    exact Complex.ext hre_int him_int
  ext f
  let u : C(K, ℝ) := ⟨fun x ↦ (f x).re, by fun_prop⟩
  let v : C(K, ℝ) := ⟨fun x ↦ (f x).im, by fun_prop⟩
  have hf : f = u.realToRCLike ℂ + Complex.I • v.realToRCLike ℂ := by
    ext x
    simp [u, v, mul_comm Complex.I]
  rw [hf, map_add, map_smul, map_add, map_smul, hreal u, hreal v]

/-- Concrete Dirac witness on `Set.Icc (0 : ℝ) 1`: the weighted Dirac complex measure at `0`
represents the scalar multiple of point evaluation. -/
theorem complexMeasure_integralContinuousMap_dirac_unitInterval :
    (VectorMeasure.dirac (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)
      (1 + Complex.I)).integralContinuousMap =
      (1 + Complex.I) • ContinuousMap.evalCLM ℂ (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) ∧
    (VectorMeasure.dirac (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)
      (1 + Complex.I)).integralContinuousMap 1 = 1 + Complex.I := by
  refine ⟨VectorMeasure.integralContinuousMap_dirac _ _, ?_⟩
  rw [VectorMeasure.integralContinuousMap_dirac]
  simp

end ComplexRieszMarkov

namespace ComplexMeasure

/-! ### 2. Pushforward variation vanishing outside the range -/

section Map

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- If a measurable map `φ : α → β` has range contained in a measurable set `s`, then the
variation of the pushforward complex measure `μ.map φ` vanishes on `sᶜ`. -/
theorem variation_map_compl_eq_zero (μ : ComplexMeasure α) {φ : α → β} (hφ : Measurable φ)
    {s : Set β} (hs : MeasurableSet s) (hφs : Set.range φ ⊆ s) :
    (μ.map φ).variation sᶜ = 0 := by
  refine le_antisymm ?_ zero_le
  calc (μ.map φ).variation sᶜ
      ≤ (μ.variation.map φ) sᶜ := VectorMeasure.variation_map_le sᶜ
    _ = μ.variation (φ ⁻¹' sᶜ) := Measure.map_apply hφ hs.compl
    _ = 0 := by
        have hpre : φ ⁻¹' sᶜ = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
            not_not]
          exact hφs ⟨x, rfl⟩
        rw [hpre, measure_empty]

end Map

/-! ### 3. Off-diagonal restriction and single-axis antisymmetrization -/

section OffDiagonal

variable {α : Type*} [MeasurableSpace α]

/-- Restriction of a complex product measure on `α × α` to the off-diagonal complement
`(Set.diagonal α)ᶜ`. -/
def restrictOffDiagonal (μ : ComplexMeasure (α × α)) : ComplexMeasure (α × α) :=
  μ.restrict (Set.diagonal α)ᶜ

theorem restrictOffDiagonal_def (μ : ComplexMeasure (α × α)) :
    μ.restrictOffDiagonal = μ.restrict (Set.diagonal α)ᶜ := by
  rw [restrictOffDiagonal]

@[simp]
theorem restrictOffDiagonal_zero :
    (0 : ComplexMeasure (α × α)).restrictOffDiagonal = 0 := by
  rw [restrictOffDiagonal_def, VectorMeasure.restrict_zero]

@[simp]
theorem restrictOffDiagonal_add (μ ν : ComplexMeasure (α × α)) :
    (μ + ν).restrictOffDiagonal = μ.restrictOffDiagonal + ν.restrictOffDiagonal := by
  rw [restrictOffDiagonal_def, restrictOffDiagonal_def, restrictOffDiagonal_def,
    VectorMeasure.restrict_add]

@[simp]
theorem restrictOffDiagonal_smul (c : ℂ) (μ : ComplexMeasure (α × α)) :
    (c • μ).restrictOffDiagonal = c • μ.restrictOffDiagonal := by
  rw [restrictOffDiagonal_def, restrictOffDiagonal_def, VectorMeasure.restrict_smul]

/-- The variation of `μ.restrictOffDiagonal` is bounded above by the variation of `μ`. -/
theorem variation_restrictOffDiagonal_le (μ : ComplexMeasure (α × α)) :
    μ.restrictOffDiagonal.variation ≤ μ.variation :=
  VectorMeasure.variation_restrict_le.trans Measure.restrict_le_self

section MeasurableEq

variable [MeasurableEq α]

@[simp]
theorem restrictOffDiagonal_apply (μ : ComplexMeasure (α × α)) {s : Set (α × α)}
    (hs : MeasurableSet s) :
    μ.restrictOffDiagonal s = μ (s ∩ (Set.diagonal α)ᶜ) := by
  rw [restrictOffDiagonal_def, VectorMeasure.restrict_apply _ measurableSet_diagonal.compl hs]

/-- The variation of `μ.restrictOffDiagonal` vanishes on the diagonal `Set.diagonal α`. -/
@[simp]
theorem variation_restrictOffDiagonal_diagonal (μ : ComplexMeasure (α × α)) :
    μ.restrictOffDiagonal.variation (Set.diagonal α) = 0 := by
  rw [restrictOffDiagonal_def, VectorMeasure.variation_restrict measurableSet_diagonal.compl,
    Measure.restrict_apply measurableSet_diagonal, Set.inter_compl_self, measure_empty]

/-- Restricting off the diagonal preserves the integral of any function vanishing on the
diagonal. -/
theorem integral_mul_restrictOffDiagonal (μ : ComplexMeasure (α × α)) {f : α × α → ℂ}
    (hdiag : ∀ z : α, f (z, z) = 0) :
    ∫ᵛ p, f p ∂[ContinuousLinearMap.mul ℝ ℂ; μ.restrictOffDiagonal] =
      ∫ᵛ p, f p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [restrictOffDiagonal_def]
  exact VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
    measurableSet_diagonal.compl fun p hp ↦ by
      simp only [Set.mem_compl_iff, Set.mem_diagonal_iff, not_not] at hp
      have hpair : p = (p.1, p.1) := Prod.ext rfl hp.symm
      rw [hpair, hdiag p.1]

end MeasurableEq

end OffDiagonal

section AntisymmetrizeAxis

variable {α : Type*} [MeasurableSpace α]

/-- Single-axis antisymmetrization of a complex measure `μ` on `α × α` at `x : α`:
removes mass on the diagonal and reflects mass on `{x} × (α \ {x})` across the diagonal with a
minus sign, eliminating mass on `{x} ×ˢ Set.univ` while preserving integrals of antisymmetric
kernels. -/
def antisymmetrizeAxis (μ : ComplexMeasure (α × α)) (x : α) : ComplexMeasure (α × α) :=
  μ.restrict {p : α × α | p.1 ≠ x ∧ p.1 ≠ p.2} -
    (μ.restrict {p : α × α | p.1 = x ∧ p.2 ≠ x}).map Prod.swap

theorem antisymmetrizeAxis_def (μ : ComplexMeasure (α × α)) (x : α) :
    μ.antisymmetrizeAxis x =
      μ.restrict {p : α × α | p.1 ≠ x ∧ p.1 ≠ p.2} -
        (μ.restrict {p : α × α | p.1 = x ∧ p.2 ≠ x}).map Prod.swap := by
  rw [antisymmetrizeAxis]

@[simp]
theorem antisymmetrizeAxis_zero (x : α) :
    (0 : ComplexMeasure (α × α)).antisymmetrizeAxis x = 0 := by
  rw [antisymmetrizeAxis_def, VectorMeasure.restrict_zero, VectorMeasure.restrict_zero,
    VectorMeasure.map_zero, sub_self]

@[simp]
theorem antisymmetrizeAxis_add (μ ν : ComplexMeasure (α × α)) (x : α) :
    (μ + ν).antisymmetrizeAxis x = μ.antisymmetrizeAxis x + ν.antisymmetrizeAxis x := by
  simp only [antisymmetrizeAxis_def, VectorMeasure.restrict_add, VectorMeasure.map_add]
  abel

@[simp]
theorem antisymmetrizeAxis_smul (c : ℂ) (μ : ComplexMeasure (α × α)) (x : α) :
    (c • μ).antisymmetrizeAxis x = c • μ.antisymmetrizeAxis x := by
  simp only [antisymmetrizeAxis_def, VectorMeasure.restrict_smul, VectorMeasure.map_smul,
    smul_sub]

section MeasurableEq

variable [MeasurableEq α]

private lemma measurableSet_antisymmetrizeAxis_left (x : α) :
    MeasurableSet {p : α × α | p.1 ≠ x ∧ p.1 ≠ p.2} :=
  (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
    measurableSet_diagonal.compl

private lemma measurableSet_antisymmetrizeAxis_right (x : α) :
    MeasurableSet {p : α × α | p.1 = x ∧ p.2 ≠ x} :=
  (measurableSet_eq_fun measurable_fst measurable_const).inter
    (measurableSet_eq_fun measurable_snd measurable_const).compl

@[simp]
theorem antisymmetrizeAxis_apply (μ : ComplexMeasure (α × α)) (x : α) {s : Set (α × α)}
    (hs : MeasurableSet s) :
    μ.antisymmetrizeAxis x s =
      μ (s ∩ {p : α × α | p.1 ≠ x ∧ p.1 ≠ p.2}) -
        μ ((Prod.swap ⁻¹' s) ∩ {p : α × α | p.1 = x ∧ p.2 ≠ x}) := by
  rw [antisymmetrizeAxis_def, _root_.sub_apply,
    VectorMeasure.restrict_apply _ (measurableSet_antisymmetrizeAxis_left x) hs,
    VectorMeasure.map_apply _ measurable_swap hs,
    VectorMeasure.restrict_apply _ (measurableSet_antisymmetrizeAxis_right x)
      (measurable_swap hs)]

private lemma variation_antisymmetrizeAxis_eq_zero (μ : ComplexMeasure (α × α)) (x : α)
    {s : Set (α × α)} (hs : MeasurableSet s)
    (hleft : ∀ p ∈ s, p.1 = x ∨ p.1 = p.2)
    (hright : ∀ p : α × α, p.1 = x → p.2 ≠ x → p.swap ∉ s) :
    (μ.antisymmetrizeAxis x).variation s = 0 := by
  refine le_antisymm ?_ zero_le
  let A : Set (α × α) := {p : α × α | p.1 ≠ x ∧ p.1 ≠ p.2}
  let B : Set (α × α) := {p : α × α | p.1 = x ∧ p.2 ≠ x}
  have hA : MeasurableSet A := measurableSet_antisymmetrizeAxis_left x
  have hB : MeasurableSet B := measurableSet_antisymmetrizeAxis_right x
  have hsA : s ∩ A = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hps hpA
    rcases hleft p hps with h1 | h2
    · exact hpA.1 h1
    · exact hpA.2 h2
  have hsB : (Prod.swap ⁻¹' s) ∩ B = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    intro hps hpB
    exact hright p hpB.1 hpB.2 hps
  have h1 : (μ.restrict A).variation s = 0 := by
    rw [VectorMeasure.variation_restrict hA, Measure.restrict_apply hs, hsA, measure_empty]
  have h2 : ((μ.restrict B).map Prod.swap).variation s = 0 := by
    refine le_antisymm ?_ zero_le
    calc ((μ.restrict B).map Prod.swap).variation s
        ≤ ((μ.restrict B).variation.map Prod.swap) s := VectorMeasure.variation_map_le s
      _ = (μ.restrict B).variation (Prod.swap ⁻¹' s) := Measure.map_apply measurable_swap hs
      _ = μ.variation ((Prod.swap ⁻¹' s) ∩ B) := by
          rw [VectorMeasure.variation_restrict hB, Measure.restrict_apply (measurable_swap hs)]
      _ = 0 := by rw [hsB, measure_empty]
  calc (μ.antisymmetrizeAxis x).variation s
      ≤ (μ.restrict A).variation s + ((μ.restrict B).map Prod.swap).variation s :=
        VectorMeasure.variation_sub_le s
    _ = 0 := by rw [h1, h2, add_zero]

/-- The variation of `μ.antisymmetrizeAxis x` vanishes on the diagonal `Set.diagonal α`. -/
@[simp]
theorem variation_antisymmetrizeAxis_diagonal (μ : ComplexMeasure (α × α)) (x : α) :
    (μ.antisymmetrizeAxis x).variation (Set.diagonal α) = 0 :=
  variation_antisymmetrizeAxis_eq_zero μ x measurableSet_diagonal
    (fun _ hp ↦ Or.inr hp)
    (fun _ h1 h2 hswap ↦ h2 (hswap.trans h1))

/-- The variation of `μ.antisymmetrizeAxis x` vanishes on `{x} ×ˢ Set.univ`. -/
@[simp]
theorem variation_antisymmetrizeAxis_fst_singleton (μ : ComplexMeasure (α × α)) (x : α) :
    (μ.antisymmetrizeAxis x).variation ({x} ×ˢ Set.univ) = 0 :=
  variation_antisymmetrizeAxis_eq_zero μ x
    ((measurableSet_singleton x).prod MeasurableSet.univ)
    (fun _ hp ↦ Or.inl hp.1)
    (fun _ _ h2 hswap ↦ h2 hswap.1)

/-- Single-axis antisymmetrization preserves the integral of any integrable antisymmetric kernel
vanishing on the diagonal. -/
theorem integral_mul_antisymmetrizeAxis (μ : ComplexMeasure (α × α)) (x : α)
    {K : α × α → ℂ} (hK : μ.Integrable K) (hdiag : ∀ z : α, K (z, z) = 0)
    (hanti : ∀ z w : α, K (z, w) = -K (w, z)) :
    ∫ᵛ p, K p ∂[ContinuousLinearMap.mul ℝ ℂ; μ.antisymmetrizeAxis x] =
      ∫ᵛ p, K p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let A : Set (α × α) := {p : α × α | p.1 ≠ x ∧ p.1 ≠ p.2}
  let B : Set (α × α) := {p : α × α | p.1 = x ∧ p.2 ≠ x}
  have hA : MeasurableSet A := measurableSet_antisymmetrizeAxis_left x
  have hB : MeasurableSet B := measurableSet_antisymmetrizeAxis_right x
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun p hpA hpB ↦ hpA.1 hpB.1
  have hunion : A ∪ B = (Set.diagonal α)ᶜ := by
    ext p
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_diagonal_iff, A, B,
      Set.mem_ofPred_eq]
    by_cases hp1 : p.1 = x
    · simp [hp1, eq_comm]
    · simp [hp1]
  have hswap : (K ∘ Prod.swap) = -K := by
    ext p
    simp only [Function.comp_apply, Prod.swap, Pi.neg_apply]
    rw [hanti p.1 p.2, neg_neg]
  have hK₁ : (μ.restrict A).Integrable K := hK.restrict
  have hK₂ : ((μ.restrict B).map Prod.swap).Integrable K := by
    let e : α × α ≃ᵐ α × α := MeasurableEquiv.prodComm
    change ((μ.restrict B).map e).Integrable K
    rw [e.measurableEmbedding.integrable_map_vectorMeasure]
    change (μ.restrict B).Integrable (K ∘ Prod.swap)
    rw [hswap]
    exact hK.restrict.neg
  have hswap_int :
      ∫ᵛ p, K p ∂[ContinuousLinearMap.mul ℝ ℂ; (μ.restrict B).map Prod.swap] =
        -∫ᵛ p, K p ∂[ContinuousLinearMap.mul ℝ ℂ; μ.restrict B] := by
    let e : α × α ≃ᵐ α × α := MeasurableEquiv.prodComm
    change ∫ᵛ p, K p ∂[ContinuousLinearMap.mul ℝ ℂ; (μ.restrict B).map e] = _
    rw [e.measurableEmbedding.integral_map_vectorMeasure]
    change ∫ᵛ p, (K ∘ Prod.swap) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ.restrict B] = _
    rw [hswap, VectorMeasure.integral_neg]
  rw [antisymmetrizeAxis_def, VectorMeasure.integral_sub_vectorMeasure hK₁ hK₂, hswap_int,
    sub_neg_eq_add]
  change (∫ᵛ p in A, K p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) +
      (∫ᵛ p in B, K p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  rw [← VectorMeasure.setIntegral_union hdisj hA hB hK.integrableOn hK.integrableOn, hunion]
  exact μ.integral_mul_restrictOffDiagonal hdiag

end MeasurableEq

end AntisymmetrizeAxis

/-! ### 4. Concrete witness on `ℂ × ℂ` -/

section Witnesses

private lemma map_dirac {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {φ : X → Y} (hφ : Measurable φ) (a : X) (c : ℂ) :
    (VectorMeasure.dirac a c).map φ = VectorMeasure.dirac (φ a) c := by
  ext s hs
  rw [VectorMeasure.map_apply _ hφ hs]
  by_cases ha : φ a ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem (hφ hs) ha, VectorMeasure.dirac_apply_of_mem hs ha]
  · rw [VectorMeasure.dirac_apply_of_notMem (show a ∉ φ ⁻¹' s from ha),
      VectorMeasure.dirac_apply_of_notMem ha]

/-- Concrete witness on `ℂ × ℂ`: antisymmetrizing `δ_{(0,1)}` at `0` sends it to `-δ_{(1,0)}`,
has zero variation on `{0} ×ˢ Set.univ` and `Set.diagonal ℂ`, and flips the sign on the
antisymmetric kernel `(z, w) ↦ z - w`. -/
theorem antisymmetrizeAxis_dirac_complex :
    antisymmetrizeAxis (VectorMeasure.dirac ((0 : ℂ), (1 : ℂ)) (1 : ℂ)) 0 =
      -VectorMeasure.dirac ((1 : ℂ), (0 : ℂ)) (1 : ℂ) ∧
    (antisymmetrizeAxis (VectorMeasure.dirac ((0 : ℂ), (1 : ℂ)) (1 : ℂ)) 0).variation
      ({(0 : ℂ)} ×ˢ Set.univ) = 0 ∧
    (antisymmetrizeAxis (VectorMeasure.dirac ((0 : ℂ), (1 : ℂ)) (1 : ℂ)) 0).variation
      (Set.diagonal ℂ) = 0 ∧
    ∫ᵛ p : ℂ × ℂ, (p.1 - p.2) ∂[ContinuousLinearMap.mul ℝ ℂ;
      antisymmetrizeAxis (VectorMeasure.dirac ((0 : ℂ), (1 : ℂ)) (1 : ℂ)) 0] =
      -∫ᵛ p : ℂ × ℂ, (p.1 - p.2) ∂[ContinuousLinearMap.mul ℝ ℂ;
        VectorMeasure.dirac ((1 : ℂ), (0 : ℂ)) (1 : ℂ)] ∧
    ∫ᵛ p : ℂ × ℂ, (p.1 - p.2) ∂[ContinuousLinearMap.mul ℝ ℂ;
      antisymmetrizeAxis (VectorMeasure.dirac ((0 : ℂ), (1 : ℂ)) (1 : ℂ)) 0] = -1 := by
  have heq :
      antisymmetrizeAxis (VectorMeasure.dirac ((0 : ℂ), (1 : ℂ)) (1 : ℂ)) 0 =
        -VectorMeasure.dirac ((1 : ℂ), (0 : ℂ)) (1 : ℂ) := by
    rw [antisymmetrizeAxis_def, VectorMeasure.restrict_dirac_of_notMem (by simp),
      VectorMeasure.restrict_dirac_of_mem (measurableSet_antisymmetrizeAxis_right 0) (by simp),
      map_dirac measurable_swap, Prod.swap_prod_mk, zero_sub]
  refine ⟨heq, variation_antisymmetrizeAxis_fst_singleton _ _,
    variation_antisymmetrizeAxis_diagonal _ _, ?_, ?_⟩
  · rw [heq, VectorMeasure.integral_neg_vectorMeasure]
  · rw [heq, VectorMeasure.integral_neg_vectorMeasure, VectorMeasure.integral_dirac]
    simp

end Witnesses

end ComplexMeasure

end MeasureTheory
