module

public import PaperLib.Analysis.Bochner.EvolutionSobolev.WeakTimeDerivative
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Lions--Magenes Evolution Theorem, Energy Identity, and Grönwall Estimate

Let `V ↪ H ↪ V*` be a real Gelfand triple (`EvolutionGelfandTriple`), consisting of a real Banach
space `V`, a real Hilbert space `H`, and a continuous linear injection `embed : V →L[ℝ] H` with
dense range. For any exponents `p, q : ℝ≥0∞` and endpoints `a, b : ℝ`, we define the Lions--Magenes
evolution space `InLionsSpace` of pairs `(u, u')` with `u ∈ L^p(a, b; V)` and `u' ∈ L^q(a, b; V*)`
the weak time derivative of `embedDual ∘ u` on `(a, b)`; the main theorems assume `a < b`,
`1 < p < ∞`, and Hölder conjugacy `1/p + 1/q = 1`.

Main results:
- Gelfand triples and canonical examples (`EvolutionGelfandTriple`, `.self`, `.sobolevH10`,
  `.not_surjective_sobolevH10_unitInterval`).
- Lions--Magenes space closure and pairing integrability (`InLionsSpace`, `.integrableOn_pairing`).
- Smooth density via midpoint affine dilation and mollification
  (`exists_seq_contDiff_tendsto_lionsSpace`).
- Continuous embedding into `C([a, b], H)` with quadratic and linear sup-norm bounds
  (`lionsMagenes_continuous_into_pivot`).
- Energy identity, absolute continuity of `t ↦ ‖w t‖²`, and bilinear integration by parts
  (`lionsMagenes_energy_identity`, `lionsMagenes_absolutelyContinuous_norm_sq`,
  `lionsMagenes_bilinear_ibp`).
- Differential Grönwall a priori estimate and zero-initial-data uniqueness
  (`lionsMagenes_gronwall_apriori`, `lionsMagenes_eq_zero_of_energy_le`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal Topology

namespace Analysis.EvolutionSobolev

section GelfandTriple

/-- A real Gelfand (evolution) triple `V ↪ H ↪ V*`, specified by a real Banach space `V`, a real
Hilbert space `H` (the pivot space), and a continuous linear injection `embed : V →L[ℝ] H` with
dense range. -/
@[ext]
structure EvolutionGelfandTriple (V H : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The continuous linear embedding `V ↪ H` into the pivot Hilbert space. -/
  embed : V →L[ℝ] H
  /-- Injectivity of `embed : V →L[ℝ] H`. -/
  injective_embed : Function.Injective embed
  /-- Density of the range of `embed : V →L[ℝ] H` in `H`. -/
  denseRange_embed : DenseRange embed

section

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The induced dual embedding `H ↪ V*`, sending `h ↦ (x ↦ ⟪h, embed x⟫_ℝ)`. -/
def EvolutionGelfandTriple.toDual (G : EvolutionGelfandTriple V H) : H →L[ℝ] StrongDual ℝ V :=
  G.embed.gelfandDual

/-- Unfolding identity for `EvolutionGelfandTriple.toDual`. -/
theorem EvolutionGelfandTriple.toDual_def (G : EvolutionGelfandTriple V H) :
    G.toDual = G.embed.gelfandDual := by rw [toDual]

/-- The composite symmetric embedding `V ↪ H ↪ V*`, sending `x ↦ (y ↦ ⟪embed x, embed y⟫_ℝ)`. -/
def EvolutionGelfandTriple.embedDual (G : EvolutionGelfandTriple V H) : V →L[ℝ] StrongDual ℝ V :=
  G.toDual.comp G.embed

/-- Unfolding identity for `EvolutionGelfandTriple.embedDual`. -/
theorem EvolutionGelfandTriple.embedDual_def (G : EvolutionGelfandTriple V H) :
    G.embedDual = G.toDual.comp G.embed := by rw [embedDual]

/-- Pointwise evaluation formula for `EvolutionGelfandTriple.toDual`. -/
@[simp] theorem EvolutionGelfandTriple.toDual_apply (G : EvolutionGelfandTriple V H)
    (h : H) (x : V) : G.toDual h x = ⟪h, G.embed x⟫_ℝ := by
  rw [toDual_def, ContinuousLinearMap.gelfandDual_apply]

/-- Pointwise evaluation formula for `EvolutionGelfandTriple.embedDual`. -/
@[simp] theorem EvolutionGelfandTriple.embedDual_apply (G : EvolutionGelfandTriple V H)
    (x y : V) : G.embedDual x y = ⟪G.embed x, G.embed y⟫_ℝ := by
  rw [embedDual_def, ContinuousLinearMap.comp_apply, toDual_apply]

/-- The dual embedding `H ↪ V*` has the same operator norm as `embed : V →L[ℝ] H`. -/
@[simp] theorem EvolutionGelfandTriple.norm_toDual (G : EvolutionGelfandTriple V H) :
    ‖G.toDual‖ = ‖G.embed‖ := by rw [toDual_def, ContinuousLinearMap.norm_gelfandDual]

/-- Injectivity of the dual embedding `H ↪ V*`, deduced from density of `embed`. -/
theorem EvolutionGelfandTriple.injective_toDual (G : EvolutionGelfandTriple V H) :
    Function.Injective G.toDual := by
  rw [toDual_def]; exact ContinuousLinearMap.gelfandDual_injective G.embed G.denseRange_embed

/-- Injectivity of the composite embedding `V ↪ V*`. -/
theorem EvolutionGelfandTriple.injective_embedDual (G : EvolutionGelfandTriple V H) :
    Function.Injective G.embedDual := by
  rw [embedDual_def, toDual_def]
  exact (ContinuousLinearMap.gelfandDual_comp_injective_iff G.embed).mpr G.injective_embed

/-- Symmetry of the bilinear form `(x, y) ↦ embedDual x y = ⟪embed x, embed y⟫_ℝ`. -/
theorem EvolutionGelfandTriple.flip_embedDual (G : EvolutionGelfandTriple V H) :
    G.embedDual.flip = G.embedDual := by
  rw [embedDual_def, toDual_def]; exact ContinuousLinearMap.flip_gelfandDual_comp G.embed

end

/-- The identity Gelfand triple `H ↪ H ↪ H*` with `embed = id` on any real Hilbert space `H`. -/
def EvolutionGelfandTriple.self (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    EvolutionGelfandTriple H H where
  embed := ContinuousLinearMap.id ℝ H
  injective_embed := Function.injective_id
  denseRange_embed := Function.Surjective.denseRange Function.surjective_id

/-- Canonical infinite-dimensional Sobolev Gelfand triple `W^{1,2}_0(Ω) ↪ L²(Ω) ↪ (W^{1,2}_0(Ω))*`
on any open set `Ω ⊆ E` in a finite-dimensional real inner product space `E` equipped with an
additive Haar measure `μ`. -/
def EvolutionGelfandTriple.sobolevH10 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    EvolutionGelfandTriple (TauCeti.W1p0 μ Ω 2) (Lp ℝ 2 (μ.restrict Ω)) where
  embed := TauCeti.W1p0.valueL (mu := μ) (Omega := Ω) (p := 2)
  injective_embed := fun _ _ huv ↦ Subtype.ext <| TauCeti.W1p.ext_value <| by
    simpa only [TauCeti.W1p0.valueL_apply] using huv
  denseRange_embed := TauCeti.W1p0.denseRange_valueL_two

/-- Non-surjectivity of the Sobolev Gelfand triple `W^{1,2}_0(0, 1) ↪ L²(0, 1)`: the step function
`1_{(1/2, 1)} ∈ L²(0, 1)` does not lie in the range of `embed`. -/
theorem EvolutionGelfandTriple.not_surjective_sobolevH10_unitInterval :
    ¬ Function.Surjective
        (EvolutionGelfandTriple.sobolevH10 (volume : Measure ℝ) ⟨Ioo 0 1, isOpen_Ioo⟩).embed := by
  intro hsurj
  let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let s : ℝ → ℝ := (Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hs_mem : MemLp s 2 (volume.restrict (Ω : Set ℝ)) :=
    MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioo) 1
      (Eventually.of_forall fun t ↦ by dsimp [s]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  obtain ⟨u, hu⟩ := hsurj (hs_mem.toLp s)
  let u₁ : TauCeti.W1p volume Ω 2 := u
  have hu_ae : (TauCeti.W1p.value u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] s := by
    have h1 : TauCeti.W1p.value u₁ = hs_mem.toLp s := by
      rw [← TauCeti.W1p0.valueL_apply u]; exact hu
    rw [h1]; exact hs_mem.coeFn_toLp
  have hweak : HasWeakTimeDerivOn (fun t ↦ (TauCeti.W1p.value u₁ : ℝ → ℝ) t)
      (fun t ↦ (TauCeti.W1p.gradient u₁ : ℝ → ℝ) t) 0 1 := by
    rw [hasWeakTimeDerivOn_def]
    exact ((TauCeti.W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn 1).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)
  obtain ⟨v, hv_cont, hv_ae, _, _⟩ :=
    exists_holderContinuous_rep_of_memLp hweak (Lp.memLp (TauCeti.W1p.gradient u₁))
  have hsv : s =ᵐ[volume.restrict (Ioo 0 1)] v := hu_ae.symm.trans hv_ae
  have hae0 : v =ᵐ[volume.restrict (Ioo 0 (1 / 2 : ℝ))] fun _ ↦ 0 := by
    have hsub := Measure.restrict_mono (μ := (volume : Measure ℝ))
      (Ioo_subset_Ioo (le_refl (0 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)) le_rfl
    filter_upwards [ae_mono hsub hsv, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hnot : t ∉ Ioo (1 / 2 : ℝ) 1 := fun hm ↦ by linarith [htI.2, hm.1]
    dsimp [s] at ht; rwa [indicator_of_notMem hnot, eq_comm] at ht
  have h0 : v (1 / 2) = 0 :=
    (eqOn_of_continuousOn_of_ae_eq (by norm_num : (0 : ℝ) < 1 / 2)
      (hv_cont.mono (Icc_subset_Icc le_rfl (by norm_num))) continuousOn_const hae0)
      ⟨by norm_num, le_rfl⟩
  have hae1 : v =ᵐ[volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ ↦ 1 := by
    have hsub := Measure.restrict_mono (μ := (volume : Measure ℝ))
      (Ioo_subset_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_refl (1 : ℝ))) le_rfl
    filter_upwards [ae_mono hsub hsv, ae_restrict_mem measurableSet_Ioo] with t ht htI
    dsimp [s] at ht; rwa [indicator_of_mem htI, eq_comm] at ht
  have h1 : v (1 / 2) = 1 :=
    (eqOn_of_continuousOn_of_ae_eq (by norm_num : (1 / 2 : ℝ) < 1)
      (hv_cont.mono (Icc_subset_Icc (by norm_num) le_rfl)) continuousOn_const hae1)
      ⟨le_rfl, by norm_num⟩
  linarith

end GelfandTriple

private lemma memLp_of_continuous_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {r : ℝ≥0∞} {a b : ℝ} (hf : Continuous f) : MemLp f r (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact hM τ (Ioo_subset_Icc_self hτ))

section LionsSpace

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Lions--Magenes evolution space `W(a, b; V, V*)` for exponents `p, q : ℝ≥0∞`:
`u ∈ L^p(a, b; V)` and `u' ∈ L^q(a, b; V*)`, with `u'` the weak time derivative of
`t ↦ G.embedDual (u t)` on `(a, b)`. The main theorems further assume `a < b`, `1 < p < ∞`, and
Hölder conjugacy `p.HolderConjugate q`. -/
def InLionsSpace (G : EvolutionGelfandTriple V H) (p q : ℝ≥0∞) (a b : ℝ)
    (u : ℝ → V) (u' : ℝ → StrongDual ℝ V) : Prop :=
  MemLp u p (volume.restrict (Ioo a b)) ∧ MemLp u' q (volume.restrict (Ioo a b)) ∧
  HasWeakTimeDerivOn (fun t ↦ G.embedDual (u t)) u' a b

/-- Unfolding characterization of `InLionsSpace`. -/
theorem inLionsSpace_def (G : EvolutionGelfandTriple V H) (p q : ℝ≥0∞) (a b : ℝ)
    (u : ℝ → V) (u' : ℝ → StrongDual ℝ V) :
    InLionsSpace G p q a b u u' ↔
      MemLp u p (volume.restrict (Ioo a b)) ∧ MemLp u' q (volume.restrict (Ioo a b)) ∧
      HasWeakTimeDerivOn (fun t ↦ G.embedDual (u t)) u' a b := Iff.rfl

/-- Extract `u ∈ L^p(a, b; V)` from `InLionsSpace`. -/
theorem InLionsSpace.memLp {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} (h : InLionsSpace G p q a b u u') :
    MemLp u p (volume.restrict (Ioo a b)) := h.1

/-- Extract `u' ∈ L^q(a, b; V*)` from `InLionsSpace`. -/
theorem InLionsSpace.memLp_deriv {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} (h : InLionsSpace G p q a b u u') :
    MemLp u' q (volume.restrict (Ioo a b)) := h.2.1

/-- Extract the weak time derivative identity from `InLionsSpace`. -/
theorem InLionsSpace.hasWeakTimeDerivOn {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} (h : InLionsSpace G p q a b u u') :
    HasWeakTimeDerivOn (fun t ↦ G.embedDual (u t)) u' a b := h.2.2

/-- The zero trajectory lies in `InLionsSpace`. -/
theorem inLionsSpace_zero (G : EvolutionGelfandTriple V H) (p q : ℝ≥0∞) (a b : ℝ) :
    InLionsSpace G p q a b 0 0 :=
  ⟨MemLp.zero, MemLp.zero, (hasWeakTimeDerivOn_zero (X := StrongDual ℝ V) a b).congr_ae
    (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Every `C¹` curve `u : ℝ → V` belongs to `InLionsSpace G p q a b` with derivative
`t ↦ G.embedDual (deriv u t)`. -/
theorem inLionsSpace_of_contDiff (G : EvolutionGelfandTriple V H) (p q : ℝ≥0∞) (a b : ℝ)
    {u : ℝ → V} (hu : ContDiff ℝ (1 : ℕ∞ω) u) :
    InLionsSpace G p q a b u (fun t ↦ G.embedDual (deriv u t)) :=
  ⟨memLp_of_continuous_Ioo hu.continuous,
    memLp_of_continuous_Ioo (G.embedDual.continuous.comp (hu.continuous_deriv le_rfl)),
    hasWeakTimeDerivOn_of_hasDerivAt
      ((G.embedDual.continuous.comp hu.continuous).locallyIntegrable.locallyIntegrableOn _)
      ((G.embedDual.continuous.comp
        (hu.continuous_deriv le_rfl)).locallyIntegrable.locallyIntegrableOn _) fun t _ ↦
      G.embedDual.hasFDerivAt.comp_hasDerivAt t ((hu.differentiable one_ne_zero) t).hasDerivAt⟩

/-- For any `x₀ : V`, the linear curve `t ↦ t • x₀` lies in `InLionsSpace G p q a b` with constant
weak derivative `G.embedDual x₀`. -/
theorem inLionsSpace_ramp (G : EvolutionGelfandTriple V H) (p q : ℝ≥0∞) (a b : ℝ) (x₀ : V) :
    InLionsSpace G p q a b (fun t : ℝ ↦ t • x₀) (fun _ ↦ G.embedDual x₀) :=
  ⟨memLp_of_continuous_Ioo (continuous_id.smul continuous_const),
    memLp_of_continuous_Ioo continuous_const,
    (hasWeakTimeDerivOn_ramp x₀ a b).clm_comp G.embedDual⟩

/-- When `V` is nontrivial, `InLionsSpace G p q a b` contains an explicit trajectory `(u, u')`
that is nonzero at every `t ≠ 0` and has nowhere-vanishing weak derivative `u'`. -/
theorem exists_nonzero_inLionsSpace (G : EvolutionGelfandTriple V H) [Nontrivial V]
    (p q : ℝ≥0∞) (a b : ℝ) :
    ∃ u u', InLionsSpace G p q a b u u' ∧ (∀ t ≠ 0, u t ≠ 0) ∧ (∀ t, u' t ≠ 0) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  refine ⟨fun t : ℝ ↦ t • x₀, fun _ ↦ G.embedDual x₀, inLionsSpace_ramp G p q a b x₀,
    fun t ht ↦ smul_ne_zero ht hx₀, fun _ hzero ↦ hx₀ (G.injective_embedDual ?_)⟩
  simpa only [map_zero] using hzero

/-- Addition preserves `InLionsSpace`. -/
theorem InLionsSpace.add {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u v : ℝ → V} {u' v' : ℝ → StrongDual ℝ V}
    (hu : InLionsSpace G p q a b u u') (hv : InLionsSpace G p q a b v v') :
    InLionsSpace G p q a b (u + v) (u' + v') :=
  ⟨hu.1.add hv.1, hu.2.1.add hv.2.1,
    (hu.2.2.add hv.2.2).congr_ae (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Negation preserves `InLionsSpace`. -/
theorem InLionsSpace.neg {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} (hu : InLionsSpace G p q a b u u') :
    InLionsSpace G p q a b (-u) (-u') :=
  ⟨hu.1.neg, hu.2.1.neg, hu.2.2.neg.congr_ae (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Subtraction preserves `InLionsSpace`. -/
theorem InLionsSpace.sub {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u v : ℝ → V} {u' v' : ℝ → StrongDual ℝ V}
    (hu : InLionsSpace G p q a b u u') (hv : InLionsSpace G p q a b v v') :
    InLionsSpace G p q a b (u - v) (u' - v') :=
  ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1,
    (hu.2.2.sub hv.2.2).congr_ae (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Scalar multiplication preserves `InLionsSpace`. -/
theorem InLionsSpace.const_smul {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} (hu : InLionsSpace G p q a b u u') (c : ℝ) :
    InLionsSpace G p q a b (c • u) (c • u') :=
  ⟨hu.1.const_smul c, hu.2.1.const_smul c,
    (hu.2.2.const_smul c).congr_ae (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Integrability of the duality pairing `τ ↦ u'(τ)(u(τ))` on `(a, b)` for conjugate exponents
`p, q`. -/
theorem InLionsSpace.integrableOn_pairing {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} [hpq : p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') :
    IntegrableOn (fun τ ↦ u' τ (u τ)) (Ioo a b) volume := by
  have : q.HolderConjugate p := hpq.symm
  exact h.2.1.integrable_apply h.1

end LionsSpace

section SmoothDensityHelpers

private lemma exists_half_ennreal {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ + δ ≤ ε := by
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨1, one_pos, le_top⟩
  · refine ⟨ε / 2, ENNReal.div_pos hε.ne' (by simp : (2 : ℝ≥0∞) ≠ ⊤), ?_⟩
    rw [← two_mul, mul_comm, ENNReal.div_mul_cancel (by norm_num) (by simp)]

private lemma map_volume_affine {m lam : ℝ} (hlam : 0 < lam) :
    Measure.map (fun t : ℝ ↦ m + lam * (t - m)) (volume : Measure ℝ) =
      ENNReal.ofReal lam⁻¹ • (volume : Measure ℝ) := by
  have hcomp : (fun t : ℝ ↦ m + lam * (t - m)) =
      (fun x ↦ m + x) ∘ ((fun x ↦ lam * x) ∘ (fun t ↦ t + (-m))) := by
    ext t; simp [sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_add_right_eq_self volume (-m), Real.map_volume_mul_left hlam.ne',
    abs_of_pos (inv_pos.mpr hlam), Measure.map_smul _ (measurable_const_add m).aemeasurable,
    map_add_left_eq_self volume m]

private lemma eLpNorm_comp_affine {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {r : ℝ≥0∞} {m lam : ℝ} (hlam : 0 < lam) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun t ↦ f (m + lam * (t - m))) r volume =
      (ENNReal.ofReal lam⁻¹) ^ (1 / r).toReal * eLpNorm f r volume := by
  let φ : ℝ → ℝ := fun t ↦ m + lam * (t - m); have hmap := map_volume_affine (m := m) hlam
  have h1 := eLpNorm_map_measure (by rw [hmap]; exact hf.smul_measure _)
    (by fun_prop : Measurable φ).aemeasurable (p := r)
  rw [hmap, eLpNorm_smul_measure_of_ne_zero
    (by simpa [ENNReal.ofReal_eq_zero] using inv_pos.mpr hlam)] at h1
  simpa [φ, smul_eq_mul, Function.comp_def] using h1.symm

private lemma memLp_comp_affine {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {r : ℝ≥0∞} {m lam : ℝ} (hlam : 0 < lam) (hf : MemLp f r volume) :
    MemLp (fun t ↦ f (m + lam * (t - m))) r volume := by
  rw [MemLp, eLpNorm_comp_affine hlam hf.aestronglyMeasurable]
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top) hf.eLpNorm_lt_top

private lemma integral_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {m lam : ℝ} (hlam : 0 < lam) :
    ∫ t : ℝ, f (m + lam * (t - m)) = lam⁻¹ • ∫ s : ℝ, f s := by
  calc ∫ t : ℝ, f (m + lam * (t - m))
      = ∫ t : ℝ, f (m + lam * t) := by
          simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun t ↦ f (m + lam * t)) (-m)
    _ = |lam⁻¹| • ∫ y : ℝ, f (m + y) := Measure.integral_comp_mul_left (fun y ↦ f (m + y)) lam
    _ = lam⁻¹ • ∫ s : ℝ, f s := by
          rw [abs_of_pos (inv_pos.mpr hlam), integral_add_left_eq_self f m]

private lemma inv_rpow_le_two {r : ℝ≥0∞} {lam : ℝ} (hr1 : 1 ≤ r) (hrt : r ≠ ⊤)
    (hlam : (1 / 2 : ℝ) < lam) : (ENNReal.ofReal lam⁻¹) ^ (1 / r).toReal ≤ 2 := by
  have hlam_pos : 0 < lam := by linarith
  have hr_ge1 : (1 : ℝ) ≤ r.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hrt).mpr hr1
  have hinv_le : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith
  rw [one_div, ENNReal.toReal_inv,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hlam_pos.le) (by positivity)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (by norm_num : ENNReal.ofReal 2 ≤ 2)
  rcases le_or_gt lam⁻¹ 1 with hle1 | hgt1
  · exact (Real.rpow_le_rpow (inv_nonneg.mpr hlam_pos.le) hle1 (by positivity)).trans (by norm_num)
  · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le (inv_le_one_of_one_le₀ hr_ge1)).trans
      (by simpa using hinv_le)

private lemma tendsto_eLpNorm_comp_affine_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {r : ℝ≥0∞} {m : ℝ} (hr1 : 1 ≤ r) (hrt : r ≠ ⊤) (hF : MemLp F r volume) :
    Tendsto (fun lam : ℝ ↦ eLpNorm (fun t ↦ F (m + lam * (t - m)) - F t) r volume)
      (𝓝 (1 : ℝ)) (𝓝 0) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨δ₀, hδ₀, hδ₀_le⟩ := exists_half_ennreal hε
  obtain ⟨δ, hδ0, hδ_le⟩ := exists_half_ennreal hδ₀
  obtain ⟨g, hgcpt, hFg_le, hg_cont, hg_mem⟩ :=
    hF.exists_hasCompactSupport_eLpNorm_sub_le hrt hδ0.ne'
  obtain ⟨R, hKsub⟩ := hgcpt.isBounded.subset_closedBall (0 : ℝ); let R' : ℝ := max R 0
  have hKsub' : tsupport g ⊆ closedBall (0 : ℝ) R' :=
    hKsub.trans (closedBall_subset_closedBall (le_max_left _ _))
  let M : ℝ := 2 * (R' + |m| + 1)
  have hM_pos : 0 < M := by have : 0 ≤ R' := le_max_right _ _; positivity
  let B : Set ℝ := closedBall m M; let Cvol : ℝ≥0∞ := (volume B) ^ (1 / r.toReal)
  have hCvol_ne_top : Cvol ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (isCompact_closedBall m M).measure_lt_top.ne
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * Cvol ≤ δ := by
    rcases eq_or_ne δ ⊤ with rfl | hδt
    · exact ⟨1, one_pos, le_top⟩
    · let η : ℝ := δ.toReal / (Cvol.toReal + 1)
      have hδ_real := ENNReal.toReal_pos hδ0.ne' hδt
      refine ⟨η, div_pos hδ_real (by positivity), ?_⟩
      have hprod : η * Cvol.toReal ≤ δ.toReal := by
        have hpos : 0 < Cvol.toReal + 1 := by positivity
        calc η * Cvol.toReal = δ.toReal * (Cvol.toReal / (Cvol.toReal + 1)) := by simp [η]; ring
          _ ≤ δ.toReal * 1 := by gcongr; exact (div_le_one hpos).mpr (by linarith)
          _ = δ.toReal := mul_one _
      calc ENNReal.ofReal η * Cvol
          = ENNReal.ofReal (η * Cvol.toReal) := by
              conv_lhs => rw [← ENNReal.ofReal_toReal hCvol_ne_top]
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal hprod
        _ = δ := ENNReal.ofReal_toReal hδt
  obtain ⟨θ, hθ_pos, hθ_uc⟩ :=
    Metric.uniformContinuous_iff.mp (hgcpt.uniformContinuous_of_continuous hg_cont) η hη_pos
  have h1_ball : (0 : ℝ) < min (1 / 2) (θ / (2 * M)) :=
    lt_min (by norm_num) (div_pos hθ_pos (by positivity))
  filter_upwards [Metric.ball_mem_nhds (1 : ℝ) h1_ball] with lam hlam
  rw [Metric.mem_ball, Real.dist_eq] at hlam
  have hlam1 : |lam - 1| < 1 / 2 := hlam.trans_le (min_le_left _ _)
  have hlam_half : (1 / 2 : ℝ) < lam := by linarith [(abs_lt.mp hlam1).1]
  have hlam_pos : 0 < lam := by linarith
  have hlam_close : |lam - 1| * M < θ := by
    calc |lam - 1| * M
        < θ / (2 * M) * M := mul_lt_mul_of_pos_right (hlam.trans_le (min_le_right _ _)) hM_pos
      _ = θ / 2 := by field_simp
      _ < θ := half_lt_self hθ_pos
  let φ : ℝ → ℝ := fun t ↦ m + lam * (t - m)
  have hterm1 : eLpNorm (fun t ↦ (F - g) (φ t)) r volume ≤ 2 * δ := by
    rw [eLpNorm_comp_affine hlam_pos (hF.aestronglyMeasurable.sub hg_mem.aestronglyMeasurable)]
    exact mul_le_mul' (inv_rpow_le_two hr1 hrt hlam_half) hFg_le
  have hterm2 : eLpNorm (fun t ↦ g (φ t) - g t) r volume ≤ δ := by
    have hpt : ∀ t : ℝ, ‖g (φ t) - g t‖ ≤ ‖B.indicator (fun _ ↦ η) t‖ := fun t ↦ by
      by_cases htB : t ∈ B
      · have htm : |t - m| ≤ M := by simpa [B, Metric.mem_closedBall, Real.dist_eq] using htB
        have hdist : dist (φ t) t < θ := by
          rw [Real.dist_eq, show φ t - t = (lam - 1) * (t - m) by simp [φ]; ring, abs_mul]
          exact (mul_le_mul_of_nonneg_left htm (abs_nonneg _)).trans_lt hlam_close
        simp [htB, Real.norm_of_nonneg hη_pos.le,
          (show ‖g (φ t) - g t‖ < η by simpa [dist_eq_norm] using hθ_uc hdist).le]
      · have htm : M < |t - m| := by simpa [B, Metric.mem_closedBall, Real.dist_eq] using htB
        have hzero {x : ℝ} (hx : R' < |x|) : g x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have := hKsub' hm
            rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this; linarith
        have ht_big : R' < |t| := by
          have := abs_sub t m; linarith [show M = 2 * (R' + |m| + 1) from rfl]
        have hφ_big : R' < |φ t| := by
          have h1 : |φ t - m| = lam * |t - m| := by simp [φ, abs_mul, abs_of_pos hlam_pos]
          have h2 : |φ t - m| ≤ |φ t| + |m| := abs_sub (φ t) m
          nlinarith [show M = 2 * (R' + |m| + 1) from rfl]
        simp [htB, hzero ht_big, hzero hφ_big]
    have hind_eq : eLpNorm (B.indicator (fun _ ↦ η)) r volume = ENNReal.ofReal η * Cvol := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall.nullMeasurableSet,
        eLpNorm_const' η hr0 hrt, Measure.restrict_apply_univ, Real.eNorm_eq_ofReal hη_pos.le]
    exact (eLpNorm_mono
      ((hg_cont.comp (by fun_prop : Continuous φ)).sub hg_cont).aestronglyMeasurable hpt).trans
      (hind_eq.le.trans hη_le)
  rw [show (fun t ↦ F (φ t) - F t) =
      ((fun t ↦ (F - g) (φ t)) + (fun t ↦ g (φ t) - g t)) + (-(F - g)) from
      funext fun _ ↦ by simp [Pi.sub_apply, Pi.add_apply]]
  calc eLpNorm (((fun t ↦ (F - g) (φ t)) + fun t ↦ g (φ t) - g t) + -(F - g)) r volume
      ≤ eLpNorm ((fun t ↦ (F - g) (φ t)) + fun t ↦ g (φ t) - g t) r volume +
          eLpNorm (-(F - g)) r volume := eLpNorm_add_le hr1
    _ ≤ (eLpNorm (fun t ↦ (F - g) (φ t)) r volume + eLpNorm (fun t ↦ g (φ t) - g t) r volume) +
          eLpNorm (F - g) r volume := by rw [eLpNorm_neg]; gcongr; exact eLpNorm_add_le hr1
    _ ≤ (2 * δ + δ) + δ := by gcongr
    _ = (δ + δ) + (δ + δ) := by ring
    _ ≤ δ₀ + δ₀ := add_le_add hδ_le hδ_le
    _ ≤ ε := hδ₀_le

private lemma affine_mem_Ioo_iff {a b lam t : ℝ} (hlam : 0 < lam) :
    let m := (a + b) / 2; let r := (b - a) / 2
    t ∈ Ioo (m - r / lam) (m + r / lam) ↔ m + lam * (t - m) ∈ Ioo a b := by
  intro m r; simp only [mem_Ioo, m, r]
  constructor <;> rintro ⟨h1, h2⟩
  · have ha : -((b - a) / 2) < lam * (t - (a + b) / 2) := by
      have := mul_lt_mul_of_pos_left (show -((b - a) / 2 / lam) < t - (a + b) / 2 by linarith) hlam
      rwa [mul_neg, mul_div_cancel₀ _ hlam.ne'] at this
    have hb : lam * (t - (a + b) / 2) < (b - a) / 2 := by
      have := mul_lt_mul_of_pos_left (show t - (a + b) / 2 < (b - a) / 2 / lam by linarith) hlam
      rwa [mul_div_cancel₀ _ hlam.ne'] at this
    exact ⟨by linarith, by linarith⟩
  · have ha : -((b - a) / 2 / lam) < t - (a + b) / 2 := by
      rw [← neg_div, div_lt_iff₀ hlam]; linarith
    have hb : t - (a + b) / 2 < (b - a) / 2 / lam := by rw [lt_div_iff₀ hlam]; linarith
    exact ⟨by linarith, by linarith⟩

private lemma indicator_comp_affine {E : Type*} [Zero E] {a b lam : ℝ} (hlam : 0 < lam)
    (f : ℝ → E) :
    let m := (a + b) / 2; let r := (b - a) / 2
    (Ioo (m - r / lam) (m + r / lam)).indicator (fun t ↦ f (m + lam * (t - m))) =
      fun t ↦ (Ioo a b).indicator f (m + lam * (t - m)) := by
  intro m r; funext t
  have hm : m + lam * (t - m) ∈ Ioo a b ↔ t ∈ Ioo (m - r / lam) (m + r / lam) :=
    (affine_mem_Ioo_iff hlam).symm
  by_cases ht : t ∈ Ioo (m - r / lam) (m + r / lam)
  · rw [indicator_of_mem ht, indicator_of_mem (hm.mpr ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt hm.mp ht)]

private lemma hasWeakTimeDerivOn_affine {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f f' : ℝ → X} {a b lam : ℝ} (hlam : 0 < lam) (hf : HasWeakTimeDerivOn f f' a b)
    (hf_int : IntegrableOn f (Ioo a b) volume) (hf'_int : IntegrableOn f' (Ioo a b) volume) :
    let m := (a + b) / 2; let r := (b - a) / 2
    HasWeakTimeDerivOn
      ((Ioo (m - r / lam) (m + r / lam)).indicator fun t ↦ f (m + lam * (t - m)))
      ((Ioo (m - r / lam) (m + r / lam)).indicator fun t ↦ lam • f' (m + lam * (t - m)))
      (m - r / lam) (m + r / lam) := by
  intro m r; let a' := m - r / lam; let b' := m + r / lam
  let φ : ℝ → ℝ := fun t ↦ m + lam * (t - m); let φinv : ℝ → ℝ := fun s ↦ m + lam⁻¹ * (s - m)
  have hφ_inv (s : ℝ) : φ (φinv s) = s := by simp only [φ, φinv]; field_simp [hlam.ne']; ring
  have hinv_φ (t : ℝ) : φinv (φ t) = t := by simp only [φ, φinv]; field_simp [hlam.ne']; ring
  have hind_f := indicator_comp_affine (a := a) (b := b) hlam f
  have hind_f' : (Ioo a' b').indicator (fun t ↦ lam • f' (φ t)) =
      fun t ↦ lam • ((Ioo a b).indicator f') (φ t) := by
    have h0 := congr_fun (indicator_comp_affine (a := a) (b := b) hlam f')
    funext t; have ht := h0 t; dsimp [a', b', m, r, φ] at ht ⊢
    by_cases hx : t ∈ Ioo (m - r / lam) (m + r / lam)
    · rw [indicator_of_mem hx, ← ht, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ← ht, indicator_of_notMem hx, smul_zero]
  have h1_int : Integrable ((Ioo a' b').indicator fun t ↦ f (φ t)) volume := by
    rw [hind_f]; exact memLp_one_iff_integrable.mp (memLp_comp_affine hlam
      (memLp_one_iff_integrable.mpr ((integrable_indicator_iff measurableSet_Ioo).mpr hf_int)))
  have h2_int : Integrable ((Ioo a' b').indicator fun t ↦ lam • f' (φ t)) volume := by
    rw [hind_f']; exact (memLp_one_iff_integrable.mp (memLp_comp_affine hlam
      (memLp_one_iff_integrable.mpr
        ((integrable_indicator_iff measurableSet_Ioo).mpr hf'_int)))).smul lam
  rw [hasWeakTimeDerivOn_iff_testFunction]
  refine ⟨h1_int.locallyIntegrable.locallyIntegrableOn _,
    h2_int.locallyIntegrable.locallyIntegrableOn _, fun ψ hψ hψc hψs ↦ ?_⟩
  let η : ℝ → ℝ := fun s ↦ ψ (φinv s)
  have hη_cd : ContDiff ℝ (∞ : ℕ∞ω) η := hψ.comp (by unfold φinv; fun_prop)
  have hη_cpt : HasCompactSupport η := hψc.comp_homeomorph
    ⟨⟨φinv, φ, hφ_inv, hinv_φ⟩, by unfold φinv; fun_prop, by unfold φ; fun_prop⟩
  have hη_supp : tsupport η ⊆ Ioo a b := fun s hs ↦ by
    have hmem := hψs (tsupport_comp_subset_preimage ψ (f := φinv) (by unfold φinv; fun_prop) hs)
    have hmem' := (affine_mem_Ioo_iff hlam).mp hmem
    change φ (φinv s) ∈ Ioo a b at hmem'; rwa [hφ_inv s] at hmem'
  have hderiv_ψ (t : ℝ) : deriv ψ t = lam * deriv η (φ t) := by
    have hφ_d : HasDerivAt φ lam t := by
      simpa [φ] using (((hasDerivAt_id t).sub_const m).const_mul lam).const_add m
    have hcomp := (((hη_cd.differentiable (by simp)) (φ t)).hasDerivAt.comp t hφ_d)
    rw [show η ∘ φ = ψ from funext fun x ↦ by simp [η, hinv_φ x]] at hcomp; linarith [hcomp.deriv]
  have hind_int (c : ℝ → ℝ) (g : ℝ → X) :
      ∫ s : ℝ, c s • (Ioo a b).indicator g s = ∫ s in Ioo a b, c s • g s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) fun s hs ↦ by
      rw [indicator_of_notMem hs, smul_zero]]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [indicator_of_mem hs]
  have hL : ∫ t in Ioo a' b', deriv ψ t • ((Ioo a' b').indicator (fun x ↦ f (φ x)) t) =
      ∫ s in Ioo a b, deriv η s • f s := by
    rw [hind_f, setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        have hz : ψ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ ht (hψs hm))
        rw [show deriv ψ t = 0 by rw [hz.deriv_eq]; simp, zero_smul],
      show (fun t : ℝ ↦ deriv ψ t • ((Ioo a b).indicator f (φ t))) =
        fun t ↦ lam • (deriv η (φ t) • ((Ioo a b).indicator f (φ t))) from
          funext fun t ↦ by rw [hderiv_ψ t, mul_smul],
      integral_smul, integral_comp_affine (fun s ↦ deriv η s • (Ioo a b).indicator f s) hlam,
      ← mul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    exact hind_int (deriv η) f
  have hR : ∫ t in Ioo a' b', ψ t • ((Ioo a' b').indicator (fun x ↦ lam • f' (φ x)) t) =
      ∫ s in Ioo a b, η s • f' s := by
    rw [hind_f', setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hψs hm)), zero_smul],
      show (fun t : ℝ ↦ ψ t • (lam • ((Ioo a b).indicator f' (φ t)))) =
        fun t ↦ lam • (η (φ t) • ((Ioo a b).indicator f' (φ t))) from
          funext fun t ↦ by simp only [η, hinv_φ t]; rw [smul_comm],
      integral_smul, integral_comp_affine (fun s ↦ η s • (Ioo a b).indicator f' s) hlam,
      ← mul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    exact hind_int η f'
  rw [hL, hR, hf.integral_deriv_smul_eq_neg_integral_smul hη_cd hη_cpt hη_supp]

private lemma hasLineDerivAt_one_to_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {y : E} {t : ℝ} (h : HasLineDerivAt ℝ f y t 1) : HasDerivAt f y t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa [smul_eq_mul, mul_one] using hasLineDerivAt_iff_isLittleO_nhds_zero.mp h

private lemma exists_affine_dilation_approx {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (hp1 : 1 < p) (hp : p ≠ ⊤) [hpq : p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') {δ : ℝ≥0∞} (hδ : 0 < δ) :
    let m := (a + b) / 2
    ∃ lam : ℝ, (1 / 2 : ℝ) < lam ∧ lam < 1 ∧
      eLpNorm (fun t ↦ (Ioo a b).indicator u (m + lam * (t - m)) - u t) p
        (volume.restrict (Ioo a b)) ≤ δ ∧
      eLpNorm (fun t ↦ lam • (Ioo a b).indicator u' (m + lam * (t - m)) - u' t) q
        (volume.restrict (Ioo a b)) ≤ δ := by
  intro m
  have hq1 : 1 < q := hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp)
  have hqt : q ≠ ⊤ := (hpq.symm.lt_top_iff_one_lt.mpr hp1).ne
  let u_ext : ℝ → V := (Ioo a b).indicator u
  let u'_ext : ℝ → StrongDual ℝ V := (Ioo a b).indicator u'
  have hu_ext : MemLp u_ext p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr h.1
  have hu'_ext : MemLp u'_ext q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr h.2.1
  obtain ⟨δ', hδ'0, hδ'_le⟩ := exists_half_ennreal hδ
  have htu_ev := (ENNReal.tendsto_nhds_zero.mp
    (tendsto_eLpNorm_comp_affine_sub (m := m) hp1.le hp hu_ext)) δ hδ
  have htu'_ev := (ENNReal.tendsto_nhds_zero.mp
    (tendsto_eLpNorm_comp_affine_sub (m := m) hq1.le hqt hu'_ext)) δ' hδ'0
  have hsmul_ev : ∀ᶠ lam in 𝓝 (1 : ℝ),
      ENNReal.ofReal |lam - 1| * (2 * eLpNorm u'_ext q volume) ≤ δ' := by
    have h0 : Tendsto (fun lam : ℝ ↦ |lam - 1|) (𝓝 (1 : ℝ)) (𝓝 0) := by
      simpa using (continuous_id.sub (continuous_const (y := (1 : ℝ)))).abs.tendsto (1 : ℝ)
    have hcont : Tendsto (fun lam : ℝ ↦ ENNReal.ofReal |lam - 1| * (2 * eLpNorm u'_ext q volume))
        (𝓝 (1 : ℝ)) (𝓝 (0 * (2 * eLpNorm u'_ext q volume))) :=
      ENNReal.Tendsto.mul_const (by simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h0)
        (Or.inr (ENNReal.mul_ne_top (by norm_num) hu'_ext.eLpNorm_lt_top.ne))
    rw [zero_mul] at hcont; exact (ENNReal.tendsto_nhds_zero.mp hcont) δ' hδ'0
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.eventually_nhds_iff.mp (htu_ev.and (htu'_ev.and hsmul_ev))
  let lam : ℝ := 1 - min (ρ₀ / 2) (1 / 4)
  have hmin_pos : 0 < min (ρ₀ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have hlam_dist : dist lam 1 < ρ₀ := by
    rw [Real.dist_eq, show lam - 1 = -min (ρ₀ / 2) (1 / 4) by simp [lam], abs_neg,
      abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hlam_lt1 : lam < 1 := by simp only [lam]; linarith
  have hlam_half : (1 / 2 : ℝ) < lam := by
    have : min (ρ₀ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _; simp only [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨hlam_u, hlam_u', hlam_smul⟩ := hρ₀ hlam_dist
  refine ⟨lam, hlam_half, hlam_lt1, ?_, ?_⟩
  · rw [eLpNorm_congr_ae (g := fun t ↦ u_ext (m + lam * (t - m)) - u_ext t)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; simp [u_ext, ht])]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hlam_u
  · rw [eLpNorm_congr_ae (g := (fun t ↦ (lam - 1) • u'_ext (m + lam * (t - m))) +
        (fun t ↦ u'_ext (m + lam * (t - m)) - u'_ext t)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [u'_ext, indicator_of_mem ht, Pi.add_apply, sub_smul, one_smul]; abel)]
    have h1 : eLpNorm (fun t ↦ (lam - 1) • u'_ext (m + lam * (t - m))) q
        (volume.restrict (Ioo a b)) ≤ δ' := by
      have hle : eLpNorm (fun t ↦ (lam - 1) • u'_ext (m + lam * (t - m))) q
            (volume.restrict (Ioo a b)) ≤
          eLpNorm ((lam - 1) • fun t ↦ u'_ext (m + lam * (t - m))) q volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      rw [eLpNorm_const_smul,
        eLpNorm_comp_affine (f := u'_ext) (r := q) (m := m) hlam_pos hu'_ext.aestronglyMeasurable,
        Real.eNorm_eq_ofReal_abs] at hle
      refine hle.trans (le_trans ?_ hlam_smul)
      have hinv := inv_rpow_le_two hq1.le hqt hlam_half; gcongr
    exact (eLpNorm_add_le hq1.le).trans
      ((add_le_add h1
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hlam_u')).trans hδ'_le)

private lemma exists_mollifier_approx {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b a' b' : ℝ}
    {v : ℝ → V} {v' : ℝ → StrongDual ℝ V}
    (hp1 : 1 < p) (hp : p ≠ ⊤) [hpq : p.HolderConjugate q] (ha' : a' < a) (hb' : b < b')
    (hv_mem : MemLp v p volume) (hv'_mem : MemLp v' q volume) (hv_int : Integrable v volume)
    (hweak : HasWeakTimeDerivOn (fun t ↦ G.embedDual (v t)) v' a' b')
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ w : ℝ → V,
      ContDiff ℝ (∞ : ℕ∞ω) w ∧
      eLpNorm (fun t ↦ w t - v t) p (volume.restrict (Ioo a b)) ≤ δ ∧
      eLpNorm (fun t ↦ G.embedDual (deriv w t) - v' t) q (volume.restrict (Ioo a b)) ≤ δ := by
  have hq1 : 1 < q := hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp)
  have hqt : q ≠ ⊤ := (hpq.symm.lt_top_iff_one_lt.mpr hp1).ne
  have : Fact (1 ≤ p) := ⟨hp1.le⟩; have : Fact (1 ≤ q) := ⟨hq1.le⟩
  let η : ℝ := min (a - a') (b' - b); have hη : 0 < η := lt_min (sub_pos.mpr ha') (sub_pos.mpr hb')
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦
    { rIn := min (η / 4) (1 / (2 * (k + 1 : ℝ))), rOut := min (η / 2) (1 / (k + 1 : ℝ))
      rIn_pos := lt_min (by positivity) (by positivity)
      rIn_lt_rOut := lt_min ((min_le_left _ _).trans_lt (by linarith))
        ((min_le_right _ _).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))) }
  have hρ_tendsto : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ρ k).rOut_pos.le) (fun k ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hmoll_v := TauCeti.tendsto_eLpNorm_normed_convolution_sub (E := ℝ) (F := V) (mu := volume)
    hp hρ_tendsto hv_mem
  have hmoll_v' := TauCeti.tendsto_eLpNorm_normed_convolution_sub (E := ℝ) (F := StrongDual ℝ V)
    (mu := volume) hqt hρ_tendsto hv'_mem
  obtain ⟨k, hk_v, hk_v'⟩ := (((ENNReal.tendsto_nhds_zero.mp hmoll_v) δ hδ).and
    ((ENNReal.tendsto_nhds_zero.mp hmoll_v') δ hδ)).exists
  let K : ℝ → ℝ := (ρ k).normed volume
  have hK_cd : ContDiff ℝ (∞ : ℕ∞ω) K := (ρ k).contDiff_normed
  have hK_cpt : HasCompactSupport K := (ρ k).hasCompactSupport_normed
  let w : ℝ → V := K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hw_cd : ContDiff ℝ (∞ : ℕ∞ω) w :=
    hK_cpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρ k).contDiff_normed (n := (⊤ : ℕ∞))) hv_int.locallyIntegrable
  have hgw_eq : (fun t ↦ G.embedDual (w t)) =
      (fun t ↦ G.embedDual (v t)) ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] K := by
    rw [convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)]; funext x
    have hconv_ex := (hK_cpt.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hK_cd.continuous hv_int.locallyIntegrable x).integrable
    simp only [w, convolution_def]
    rw [← G.embedDual.integral_comp_comm hconv_ex]; congr 1 with s; simp
  have hderiv_w (t : ℝ) (ht : t ∈ Ioo a b) :
      G.embedDual (deriv w t) = (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v') t := by
    have hd1 : HasDerivAt (fun x ↦ G.embedDual (w x)) (G.embedDual (deriv w t)) t :=
      G.embedDual.hasFDerivAt.comp_hasDerivAt t ((hw_cd.differentiable (by simp)) t).hasDerivAt
    have htsupp : ∀ y ∈ tsupport K, t - y ∈ Ioo a' b' := fun y hy ↦ by
      have hy_cl : y ∈ closedBall (0 : ℝ) (ρ k).rOut :=
        (by rw [tsupport, ContDiffBump.support_normed_eq]; exact closure_ball_subset_closedBall :
          tsupport K ⊆ closedBall (0 : ℝ) (ρ k).rOut) hy
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy_cl
      have hy_bd := abs_lt.mp (hy_cl.trans_lt
        ((min_le_left _ _).trans_lt (show η / 2 < η by linarith)))
      have h1 : η ≤ a - a' := min_le_left _ _; have h2 : η ≤ b' - b := min_le_right _ _
      exact ⟨by linarith [ht.1, hy_bd.2], by linarith [ht.2, hy_bd.1]⟩
    have hline := ((hasWeakTimeDerivOn_def _ _ _ _).mp hweak).hasLineDerivAt_convolution_right
      (G.embedDual.integrable_comp hv_int).locallyIntegrable K hK_cd hK_cpt t htsupp
    rw [← hgw_eq] at hline
    rw [hd1.unique (hasLineDerivAt_one_to_hasDerivAt hline),
      convolution_flip (ContinuousLinearMap.lsmul ℝ ℝ)]
  refine ⟨w, hw_cd, (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hk_v, ?_⟩
  rw [eLpNorm_congr_ae (g := (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v') - v') (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; simp [hderiv_w t ht])]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hk_v'

end SmoothDensityHelpers

section MainTheorems

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_contDiff_eLpNorm_le {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [hpq : p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ w : ℝ → V,
      ContDiff ℝ (∞ : ℕ∞ω) w ∧
      eLpNorm (fun t ↦ w t - u t) p (volume.restrict (Ioo a b)) ≤ ε ∧
      eLpNorm (fun t ↦ G.embedDual (deriv w t) - u' t) q (volume.restrict (Ioo a b)) ≤ ε := by
  have hq1 : 1 < q := hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp)
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨δ, hδ0, hδ_le⟩ := exists_half_ennreal hε
  obtain ⟨lam, hlam_half, hlam_lt1, hdil_u, hdil_u'⟩ := exists_affine_dilation_approx hp1 hp h hδ0
  have hlam_pos : 0 < lam := by linarith
  let m : ℝ := (a + b) / 2; let r : ℝ := (b - a) / 2
  let a' : ℝ := m - r / lam; let b' : ℝ := m + r / lam
  have hmargin : 0 < r * (lam⁻¹ - 1) :=
    mul_pos (by simp only [r]; linarith) (sub_pos.mpr ((one_lt_inv₀ hlam_pos).mpr hlam_lt1))
  have ha' : a' < a := by linarith [show a - a' = r * (lam⁻¹ - 1) by simp only [a', m, r]; ring]
  have hb' : b < b' := by linarith [show b' - b = r * (lam⁻¹ - 1) by simp only [b', m, r]; ring]
  let v : ℝ → V := (Ioo a' b').indicator fun t ↦ u (m + lam * (t - m))
  let v' : ℝ → StrongDual ℝ V := (Ioo a' b').indicator fun t ↦ lam • u' (m + lam * (t - m))
  have hv_eq : v = fun t ↦ (Ioo a b).indicator u (m + lam * (t - m)) := by
    have h0 := congr_fun (indicator_comp_affine (a := a) (b := b) hlam_pos u)
    funext t; simpa [v, a', b', m, r] using h0 t
  have hv'_eq : v' = fun t ↦ lam • (Ioo a b).indicator u' (m + lam * (t - m)) := by
    have h0 := congr_fun (indicator_comp_affine (a := a) (b := b) hlam_pos u')
    funext t; have ht := h0 t; dsimp [v', a', b', m, r] at ht ⊢
    by_cases hx : t ∈ Ioo (m - r / lam) (m + r / lam)
    · rw [indicator_of_mem hx, ← ht, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ← ht, indicator_of_notMem hx, smul_zero]
  have hv_mem : MemLp v p volume := by
    rw [hv_eq]; exact memLp_comp_affine hlam_pos
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr h.1)
  have hv'_mem : MemLp v' q volume := by
    rw [hv'_eq]; exact (memLp_comp_affine hlam_pos
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr h.2.1)).const_smul lam
  have hv_int : Integrable v volume := by
    rw [hv_eq]; exact memLp_one_iff_integrable.mp (memLp_comp_affine hlam_pos
      (memLp_one_iff_integrable.mpr ((integrable_indicator_iff measurableSet_Ioo).mpr
        (h.1.integrable hp1.le))))
  have hweak_v : HasWeakTimeDerivOn (fun t ↦ G.embedDual (v t)) v' a' b' := by
    rw [show (fun t ↦ G.embedDual (v t)) =
        (Ioo a' b').indicator fun t ↦ G.embedDual (u (m + lam * (t - m))) from
        funext fun t ↦ by by_cases ht : t ∈ Ioo a' b' <;> simp [v, ht]]
    exact hasWeakTimeDerivOn_affine hlam_pos h.2.2
      (G.embedDual.integrable_comp (h.1.integrable hp1.le)) (h.2.1.integrable hq1.le)
  obtain ⟨w, hw_cd, hwu, hwu'⟩ :=
    exists_mollifier_approx hp1 hp ha' hb' hv_mem hv'_mem hv_int hweak_v hδ0
  refine ⟨w, hw_cd, ?_, ?_⟩
  · rw [show (fun t ↦ w t - u t) = (fun t ↦ w t - v t) + (fun t ↦ v t - u t) from
      funext fun _ ↦ by simp [Pi.add_apply]]
    exact (eLpNorm_add_le hp1.le).trans
      ((add_le_add hwu (by simpa [hv_eq] using hdil_u)).trans hδ_le)
  · rw [show (fun t ↦ G.embedDual (deriv w t) - u' t) =
      (fun t ↦ G.embedDual (deriv w t) - v' t) + (fun t ↦ v' t - u' t) from
      funext fun _ ↦ by simp [Pi.add_apply]]
    exact (eLpNorm_add_le hq1.le).trans
      ((add_le_add hwu' (by simpa [hv'_eq] using hdil_u')).trans hδ_le)

/-- **Smooth density in the Lions--Magenes space `W(a, b; V, V*)`.** For `a < b` and conjugate
exponents `1 < p < ∞`, `1/p + 1/q = 1`, every `(u, u')` in `InLionsSpace G p q a b` is the
simultaneous limit in `L^p(a, b; V)` and `L^q(a, b; V*)` of a sequence of global `C^∞(ℝ; V)`
functions. -/
theorem exists_seq_contDiff_tendsto_lionsSpace
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') :
    ∃ w : ℕ → ℝ → V,
      (∀ n, ContDiff ℝ (∞ : ℕ∞ω) (w n)) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ w n t - u t) p (volume.restrict (Ioo a b)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ G.embedDual (deriv (w n) t) - u' t) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
  have hex (n : ℕ) : ∃ f : ℝ → V, ContDiff ℝ (∞ : ℕ∞ω) f ∧
      eLpNorm (fun t ↦ f t - u t) p (volume.restrict (Ioo a b)) ≤
        ENNReal.ofReal (1 / (n + 1 : ℝ)) ∧
      eLpNorm (fun t ↦ G.embedDual (deriv f t) - u' t) q (volume.restrict (Ioo a b)) ≤
        ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
    exists_contDiff_eLpNorm_le hab hp1 hp h (ENNReal.ofReal_pos.mpr (by positivity))
  choose w hw_cd hw_u hw_u' using hex
  have ht0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨w, hw_cd,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 (fun _ ↦ bot_le) hw_u,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 (fun _ ↦ bot_le) hw_u'⟩

omit [CompleteSpace V] in
private lemma eLpNorm_pairing_le {p q : ℝ≥0∞} {a b : ℝ} {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    [hpq : p.HolderConjugate q]
    (hu : MemLp u p (volume.restrict (Ioo a b))) (hu' : MemLp u' q (volume.restrict (Ioo a b))) :
    ∫ τ in Ioo a b, ‖u' τ (u τ)‖ ≤
      (eLpNorm u' q (volume.restrict (Ioo a b))).toReal *
        (eLpNorm u p (volume.restrict (Ioo a b))).toReal := by
  have hqp : q.HolderConjugate p := hpq.symm
  have hp_int : IntegrableOn (fun τ ↦ u' τ (u τ)) (Ioo a b) volume := hu'.integrable_apply hu
  rw [show ∫ τ in Ioo a b, ‖u' τ (u τ)‖ =
      (eLpNorm (fun τ ↦ u' τ (u τ)) 1 (volume.restrict (Ioo a b))).toReal by
    rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hp_int,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hp_int.aestronglyMeasurable]
  have hle : eLpNorm (fun τ ↦ u' τ (u τ)) 1 (volume.restrict (Ioo a b)) ≤
      eLpNorm u' q (volume.restrict (Ioo a b)) * eLpNorm u p (volume.restrict (Ioo a b)) := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume.restrict (Ioo a b))
      (p := q) (q := p) (r := 1) (fun (L : StrongDual ℝ V) (x : V) ↦ L x) 1
      isBoundedBilinearMap_apply.continuous hu'.aestronglyMeasurable hu.aestronglyMeasurable
      (Eventually.of_forall fun τ ↦ by simpa using (u' τ).le_opNNNorm (u τ))
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hu'.eLpNorm_lt_top.ne hu.eLpNorm_lt_top.ne)
    hle).trans_eq ENNReal.toReal_mul

private lemma rpow_neg_inv_sq {x c : ℝ} (hx : 0 < x) : (x ^ (-c⁻¹)) ^ 2 = x ^ (-(2 / c)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

private lemma linear_bound_of_quad {x A X Y : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : x ^ 2 ≤ A ^ 2 * X ^ 2 + 2 * Y * X) : x ≤ (A + 1) * X + Y := by
  have : x ^ 2 ≤ ((A + 1) * X + Y) ^ 2 := by
    nlinarith [mul_nonneg hA (sq_nonneg X), mul_nonneg (mul_nonneg hA hX) hY,
      sq_nonneg X, sq_nonneg Y]
  nlinarith [mul_nonneg hA hX]

private lemma smooth_energy_and_sup_bound
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ} {d : ℝ → V}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [p.HolderConjugate q]
    (hd : ContDiff ℝ (∞ : ℕ∞ω) d) :
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖G.embed (d t)‖ ^ 2 - ‖G.embed (d s)‖ ^ 2 =
        2 * ∫ τ in s..t, G.embedDual (deriv d τ) (d τ)) ∧
    (∀ t ∈ Icc a b,
      ‖G.embed (d t)‖ ^ 2 ≤
        ‖G.embed‖ ^ 2 * (b - a) ^ (-(2 / p.toReal)) *
          (eLpNorm d p (volume.restrict (Ioo a b))).toReal ^ 2 +
        2 * (eLpNorm (fun τ ↦ G.embedDual (deriv d τ)) q (volume.restrict (Ioo a b))).toReal *
          (eLpNorm d p (volume.restrict (Ioo a b))).toReal) := by
  have hd_cont : Continuous d := hd.continuous
  have hd'_cont : Continuous (deriv d) := hd.continuous_deriv (by simp)
  have hderiv_sq (τ : ℝ) :
      HasDerivAt (fun t ↦ ‖G.embed (d t)‖ ^ 2) (2 * G.embedDual (deriv d τ) (d τ)) τ := by
    have h1 := G.embed.hasFDerivAt.comp_hasDerivAt τ ((hd.differentiable (by simp)) τ).hasDerivAt
    have h2 := h1.inner ℝ h1
    rw [show (fun t ↦ ⟪(⇑G.embed ∘ d) t, (⇑G.embed ∘ d) t⟫_ℝ) = fun t ↦ ‖G.embed (d t)‖ ^ 2 from
      funext fun _ ↦ real_inner_self_eq_norm_sq _] at h2
    convert h2 using 1
    simp only [Function.comp_apply, G.embedDual_apply,
      real_inner_comm (G.embed (d τ)) (G.embed (deriv d τ))]; ring
  have hpair_cont : Continuous (fun τ ↦ 2 * G.embedDual (deriv d τ) (d τ)) :=
    continuous_const.mul (isBoundedBilinearMap_apply.continuous.comp
      ((G.embedDual.continuous.comp hd'_cont).prodMk hd_cont))
  have hftc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖G.embed (d t)‖ ^ 2 - ‖G.embed (d s)‖ ^ 2 =
        2 * ∫ τ in s..t, G.embedDual (deriv d τ) (d τ) := fun s _ t _ ↦ by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv_sq τ) (hpair_cont.intervalIntegrable s t)
    rw [intervalIntegral.integral_const_mul] at hint; exact hint.symm
  refine ⟨hftc, fun t ht ↦ ?_⟩
  obtain ⟨s₀, hs₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hd_cont.norm.continuousOn
  have hba : 0 < b - a := sub_pos.mpr hab; have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hd_mem : MemLp d p (volume.restrict (Ioo a b)) := memLp_of_continuous_Ioo hd_cont
  have hd'_mem : MemLp (fun τ ↦ G.embedDual (deriv d τ)) q (volume.restrict (Ioo a b)) :=
    memLp_of_continuous_Ioo (G.embedDual.continuous.comp hd'_cont)
  have hconst_le : ‖d s₀‖ * (b - a) ^ p.toReal⁻¹ ≤
      (eLpNorm d p (volume.restrict (Ioo a b))).toReal := by
    have hmono : eLpNorm (fun _ : ℝ ↦ ‖d s₀‖) p (volume.restrict (Ioo a b)) ≤
        eLpNorm d p (volume.restrict (Ioo a b)) :=
      eLpNorm_mono_ae aestronglyMeasurable_const (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hmin (Ioo_subset_Icc_self hs))
    rw [eLpNorm_const' ‖d s₀‖ hp0 hp, Measure.restrict_apply_univ, Real.volume_Ioo] at hmono
    have h1 := ENNReal.toReal_mono hd_mem.eLpNorm_lt_top.ne hmono
    rwa [ENNReal.toReal_mul, Real.eNorm_eq_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (norm_nonneg _), ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hba.le, one_div] at h1
  have hs₀_le : ‖d s₀‖ ≤ (b - a) ^ (-p.toReal⁻¹) *
      (eLpNorm d p (volume.restrict (Ioo a b))).toReal := by
    have hpos : 0 < (b - a) ^ p.toReal⁻¹ := Real.rpow_pos_of_pos hba _
    calc ‖d s₀‖ = (b - a) ^ (-p.toReal⁻¹) * (‖d s₀‖ * (b - a) ^ p.toReal⁻¹) := by
            rw [Real.rpow_neg hba.le]; field_simp [hpos.ne']
      _ ≤ (b - a) ^ (-p.toReal⁻¹) * (eLpNorm d p (volume.restrict (Ioo a b))).toReal := by gcongr
  have hgs₀_sq : ‖G.embed (d s₀)‖ ^ 2 ≤
      ‖G.embed‖ ^ 2 * (b - a) ^ (-(2 / p.toReal)) *
        (eLpNorm d p (volume.restrict (Ioo a b))).toReal ^ 2 := by
    have h1 := (G.embed.le_opNorm (d s₀)).trans (mul_le_mul_of_nonneg_left hs₀_le (norm_nonneg _))
    rw [← rpow_neg_inv_sq hba]; nlinarith [norm_nonneg (G.embed (d s₀))]
  have hint_le : ∫ τ in s₀..t, G.embedDual (deriv d τ) (d τ) ≤
      (eLpNorm (fun τ ↦ G.embedDual (deriv d τ)) q (volume.restrict (Ioo a b))).toReal *
        (eLpNorm d p (volume.restrict (Ioo a b))).toReal := by
    have hsub : uIoc s₀ t ⊆ Icc a b :=
      uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hs₀ ht)
    have hp_int : IntegrableOn (fun τ ↦ ‖G.embedDual (deriv d τ) (d τ)‖) (Icc a b) volume := by
      have : q.HolderConjugate p := ‹p.HolderConjugate q›.symm
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact (hd'_mem.integrable_apply hd_mem).norm
    calc ∫ τ in s₀..t, G.embedDual (deriv d τ) (d τ)
        ≤ ‖∫ τ in s₀..t, G.embedDual (deriv d τ) (d τ)‖ := le_abs_self _
      _ ≤ ∫ τ in uIoc s₀ t, ‖G.embedDual (deriv d τ) (d τ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ τ in Icc a b, ‖G.embedDual (deriv d τ) (d τ)‖ :=
            setIntegral_mono_set hp_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall hsub)
      _ = ∫ τ in Ioo a b, ‖G.embedDual (deriv d τ) (d τ)‖ :=
            setIntegral_congr_set Ioo_ae_eq_Icc.symm
      _ ≤ _ := eLpNorm_pairing_le hd_mem hd'_mem
  linarith [hftc s₀ hs₀ t ht]

private lemma toReal_eLpNorm_sub_le_add {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞}
    {μ : Measure ℝ} {f g h : ℝ → E} (hr1 : 1 ≤ r)
    (hfh : eLpNorm (fun t ↦ f t - h t) r μ ≠ ⊤) (hgh : eLpNorm (fun t ↦ g t - h t) r μ ≠ ⊤) :
    (eLpNorm (fun t ↦ f t - g t) r μ).toReal ≤
      (eLpNorm (fun t ↦ f t - h t) r μ).toReal + (eLpNorm (fun t ↦ g t - h t) r μ).toReal := by
  have hle : eLpNorm (fun t ↦ f t - g t) r μ ≤
      eLpNorm (fun t ↦ f t - h t) r μ + eLpNorm (fun t ↦ g t - h t) r μ := by
    rw [show (fun t ↦ f t - g t) = (fun t ↦ f t - h t) + -(fun t ↦ g t - h t) from
      funext fun _ ↦ by simp [Pi.add_apply]]
    exact (eLpNorm_add_le hr1).trans_eq (by rw [eLpNorm_neg])
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfh, hgh⟩) hle).trans_eq
    (ENNReal.toReal_add hfh hgh)

private lemma tendsto_toReal_eLpNorm_of_sub_zero {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞}
    {μ : Measure ℝ} {f : ℕ → ℝ → E} {g : ℝ → E} (hr1 : 1 ≤ r) (hg : eLpNorm g r μ ≠ ⊤)
    (ht : Tendsto (fun n ↦ eLpNorm (fun t ↦ f n t - g t) r μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (f n) r μ).toReal) atTop (𝓝 (eLpNorm g r μ).toReal) := by
  have hd0 : Tendsto (fun n ↦ (eLpNorm (fun t ↦ f n t - g t) r μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hd0) ε hε
  obtain ⟨N₂, hN₂⟩ := (ENNReal.tendsto_nhds_zero.mp ht 1 one_pos).exists_forall_of_atTop
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hfin_d : eLpNorm (fun t ↦ f n t - g t) r μ ≠ ⊤ :=
    ((hN₂ n (le_of_max_le_right hn)).trans_lt ENNReal.one_lt_top).ne
  have hle1 : eLpNorm (f n) r μ ≤ eLpNorm g r μ + eLpNorm (fun t ↦ f n t - g t) r μ := by
    have h := eLpNorm_add_le (f := g) (g := fun t ↦ f n t - g t) (μ := μ) hr1
    rwa [show g + (fun t ↦ f n t - g t) = f n from funext fun _ ↦ add_sub_cancel _ _] at h
  have hfin_f : eLpNorm (f n) r μ ≠ ⊤ :=
    (hle1.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hg,
      lt_top_iff_ne_top.mpr hfin_d⟩)).ne
  have hle2 : eLpNorm g r μ ≤ eLpNorm (f n) r μ + eLpNorm (fun t ↦ f n t - g t) r μ := by
    have h := eLpNorm_add_le (f := f n) (g := -(fun t ↦ f n t - g t)) (μ := μ) hr1
    rwa [show f n + -(fun t ↦ f n t - g t) = g from funext fun _ ↦ by simp [Pi.add_apply],
      eLpNorm_neg] at h
  have hr1' := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg, hfin_d⟩) hle1).trans_eq
    (ENNReal.toReal_add hg hfin_d)
  have hr2' := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_f, hfin_d⟩) hle2).trans_eq
    (ENNReal.toReal_add hfin_f hfin_d)
  have hlt : (eLpNorm (fun t ↦ f n t - g t) r μ).toReal < ε := by
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN₁ n (le_of_max_le_left hn)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma exists_seq_contDiff_and_uniform_limit
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [hpq : p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') :
    ∃ (w_seq : ℕ → ℝ → V) (w₀ : C(Icc a b, H)),
      (∀ n, ContDiff ℝ (∞ : ℕ∞ω) (w_seq n)) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ w_seq n t - u t) p (volume.restrict (Ioo a b)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ G.embedDual (deriv (w_seq n) t) - u' t) q
        (volume.restrict (Ioo a b))) atTop (𝓝 0) ∧
      (∀ t : Icc a b, Tendsto (fun n ↦ G.embed (w_seq n t.1)) atTop (𝓝 (w₀ t))) ∧
      ((fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ w₀ (projIcc a b hab.le t)) := by
  obtain ⟨w_seq, hcd, htu, htu'⟩ := exists_seq_contDiff_tendsto_lionsSpace hab hp1 hp h
  have hq1 : 1 < q := hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp)
  have hba : 0 < b - a := sub_pos.mpr hab
  let W : ℕ → C(Icc a b, H) := fun n ↦
    ⟨fun t ↦ G.embed (w_seq n t.1),
      (G.embed.continuous.comp (hcd n).continuous).comp continuous_subtype_val⟩
  let C₁ : ℝ := ‖G.embed‖ * (b - a) ^ (-p.toReal⁻¹) + 1; have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hW_diff (n m : ℕ) :
      ‖W n - W m‖ ≤
        C₁ * (eLpNorm (fun t ↦ w_seq n t - w_seq m t) p (volume.restrict (Ioo a b))).toReal +
        (eLpNorm (fun t ↦ G.embedDual (deriv (w_seq n) t) - G.embedDual (deriv (w_seq m) t)) q
          (volume.restrict (Ioo a b))).toReal := by
    have hbound := (smooth_energy_and_sup_bound (G := G) (q := q) hab hp1 hp
      ((hcd n).sub (hcd m))).2
    have hderiv_eq : (fun τ ↦ G.embedDual (deriv (fun x ↦ w_seq n x - w_seq m x) τ)) =
        (fun τ ↦ G.embedDual (deriv (w_seq n) τ) - G.embedDual (deriv (w_seq m) τ)) :=
      funext fun τ ↦ by
        rw [show (fun x ↦ w_seq n x - w_seq m x) = w_seq n - w_seq m from rfl,
          (((hcd n).differentiable (by simp) τ).hasDerivAt.sub
            ((hcd m).differentiable (by simp) τ).hasDerivAt).deriv, map_sub]
    refine (ContinuousMap.norm_le (W n - W m) (by positivity)).mpr fun t ↦ ?_
    have hqt := hbound t.1 t.2; rw [hderiv_eq, ← rpow_neg_inv_sq hba, ← mul_pow] at hqt
    rw [show (W n - W m) t = G.embed (w_seq n t.1 - w_seq m t.1) by simp [W, map_sub]]
    exact linear_bound_of_quad (by positivity) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hqt
  have hCauchy : CauchySeq W := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have htu_r : Tendsto (fun n ↦ (eLpNorm (fun t ↦ w_seq n t - u t) p
        (volume.restrict (Ioo a b))).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htu
    have htu'_r : Tendsto (fun n ↦ (eLpNorm (fun t ↦ G.embedDual (deriv (w_seq n) t) - u' t) q
        (volume.restrict (Ioo a b))).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htu'
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htu_r) (ε / (4 * (C₁ + 1))) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htu'_r) (ε / 4) (by positivity)
    obtain ⟨N₃, hN₃⟩ := (ENNReal.tendsto_nhds_zero.mp htu 1 one_pos).exists_forall_of_atTop
    obtain ⟨N₄, hN₄⟩ := (ENNReal.tendsto_nhds_zero.mp htu' 1 one_pos).exists_forall_of_atTop
    have hbu {k : ℕ} (hk : N₁ ≤ k) : (eLpNorm (fun t ↦ w_seq k t - u t) p
        (volume.restrict (Ioo a b))).toReal < ε / (4 * (C₁ + 1)) := by
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN₁ k hk
    have hbu' {k : ℕ} (hk : N₂ ≤ k) : (eLpNorm (fun t ↦ G.embedDual (deriv (w_seq k) t) - u' t) q
        (volume.restrict (Ioo a b))).toReal < ε / 4 := by
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN₂ k hk
    refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn m hm ↦ ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hm1 : N₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hm2 : N₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hm3 : N₃ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hm4 : N₄ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have htu_nm := toReal_eLpNorm_sub_le_add hp1.le
      ((hN₃ n hn3).trans_lt ENNReal.one_lt_top).ne ((hN₃ m hm3).trans_lt ENNReal.one_lt_top).ne
    have htu'_nm := toReal_eLpNorm_sub_le_add hq1.le
      ((hN₄ n hn4).trans_lt ENNReal.one_lt_top).ne ((hN₄ m hm4).trans_lt ENNReal.one_lt_top).ne
    have hnu := hbu hn1; have hmu := hbu hm1; have hnu' := hbu' hn2; have hmu' := hbu' hm2
    have hC1_part : C₁ * (ε / (4 * (C₁ + 1)) + ε / (4 * (C₁ + 1))) ≤ ε / 2 := by
      have hpos : 0 < C₁ + 1 := by positivity
      calc C₁ * (ε / (4 * (C₁ + 1)) + ε / (4 * (C₁ + 1)))
          = (ε / 2) * (C₁ / (C₁ + 1)) := by field_simp [hpos.ne']; ring
        _ ≤ (ε / 2) * 1 := by gcongr; exact (div_le_one hpos).mpr (by linarith)
        _ = ε / 2 := mul_one _
    rw [dist_eq_norm]
    have h1 := (mul_le_mul_of_nonneg_left (htu_nm.trans (by linarith)) hC₁_nonneg).trans hC1_part
    linarith [hW_diff n m]
  obtain ⟨w₀, hw₀_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hpt_lim (t : Icc a b) : Tendsto (fun n ↦ G.embed (w_seq n t.1)) atTop (𝓝 (w₀ t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [W] using ContinuousMap.norm_coe_le_norm (W n - w₀) t)
      (tendsto_iff_norm_sub_tendsto_zero.mp hw₀_lim)
  have hae : (fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ w₀ (projIcc a b hab.le t) := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hzero : eLpNorm (fun t ↦ G.embed (u t) - w₀ (projIcc a b hab.le t)) p
        (volume.restrict (Ioo a b)) = 0 := by
      refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := atTop))
        (g := fun n ↦ ENNReal.ofReal ‖G.embed‖ *
            eLpNorm (fun t ↦ w_seq n t - u t) p (volume.restrict (Ioo a b)) +
          ENNReal.ofReal ‖W n - w₀‖ * (volume (Ioo a b)) ^ (1 / p.toReal)) ?_ ?_) bot_le
      · have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖G.embed‖) htu
          (Or.inr ENNReal.ofReal_ne_top)
        have h2 := ENNReal.Tendsto.mul_const (b := (volume (Ioo a b)) ^ (1 / p.toReal))
          ((ENNReal.continuous_ofReal.tendsto 0).comp
            (tendsto_iff_norm_sub_tendsto_zero.mp hw₀_lim))
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / p.toReal)
            (measure_Ioo_lt_top (μ := (volume : Measure ℝ)) (a := a) (b := b)).ne))
        simpa [Function.comp_def] using h1.add h2
      · intro n
        rw [show (fun t ↦ G.embed (u t) - w₀ (projIcc a b hab.le t)) =
            (fun t ↦ G.embed (u t) - G.embed (w_seq n t)) +
            (fun t ↦ G.embed (w_seq n t) - w₀ (projIcc a b hab.le t)) from
            funext fun _ ↦ by simp [Pi.add_apply]]
        refine (eLpNorm_add_le hp1.le).trans (add_le_add ?_ ?_)
        · have hle1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume.restrict (Ioo a b))
            (f := fun t ↦ G.embed (u t) - G.embed (w_seq n t))
            (g := fun t ↦ u t - w_seq n t)
            ((G.embed.continuous.comp_aestronglyMeasurable h.1.aestronglyMeasurable).sub
              (G.embed.continuous.comp (hcd n).continuous).aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by rw [← map_sub]; exact G.embed.le_opNorm _) p
          have hneg : eLpNorm (fun t ↦ u t - w_seq n t) p (volume.restrict (Ioo a b)) =
              eLpNorm (fun t ↦ w_seq n t - u t) p (volume.restrict (Ioo a b)) := by
            rw [show (fun t ↦ u t - w_seq n t) = -(fun t ↦ w_seq n t - u t) from
              funext fun t ↦ by simp, eLpNorm_neg]
          rwa [hneg] at hle1
        · have hle2 : eLpNorm (fun t ↦ G.embed (w_seq n t) - w₀ (projIcc a b hab.le t)) p
              (volume.restrict (Ioo a b)) ≤
              eLpNorm (fun _ : ℝ ↦ ‖W n - w₀‖) p (volume.restrict (Ioo a b)) := by
            refine eLpNorm_mono_ae (((G.embed.continuous.comp (hcd n).continuous).sub
              (w₀.continuous.comp continuous_projIcc)).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hmem : t ∈ Icc a b := Ioo_subset_Icc_self ht
            rw [projIcc_of_mem hab.le hmem, Real.norm_of_nonneg (norm_nonneg _)]
            simpa [W] using ContinuousMap.norm_coe_le_norm (W n - w₀) ⟨t, hmem⟩
          rwa [eLpNorm_const' ‖W n - w₀‖ hp0 hp, Measure.restrict_apply_univ,
            Real.eNorm_eq_ofReal (norm_nonneg _)] at hle2
    filter_upwards [(eLpNorm_eq_zero_iff hp0).mp hzero] with t ht; exact sub_eq_zero.mp ht
  exact ⟨w_seq, w₀, hcd, htu, htu', hpt_lim, hae⟩

/-- **Lions--Magenes continuous embedding into the pivot Hilbert space.** For `a < b` and conjugate
exponents `1 < p < ∞`, `1/p + 1/q = 1`, every `(u, u')` in `InLionsSpace G p q a b` admits a unique
continuous representative `w : C(Icc a b, H)` agreeing almost everywhere on `(a, b)` with
`G.embed ∘ u`, together with quantitative quadratic and linear supremum-norm bounds. -/
theorem lionsMagenes_continuous_into_pivot
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [hpq : p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') :
    ∃! w : C(Icc a b, H),
      ((fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ w (projIcc a b hab.le t)) ∧
      (∀ t : Icc a b, ‖w t‖ ^ 2 ≤
        ‖G.embed‖ ^ 2 * (b - a) ^ (-(2 / p.toReal)) *
          (eLpNorm u p (volume.restrict (Ioo a b))).toReal ^ 2 +
        2 * (eLpNorm u' q (volume.restrict (Ioo a b))).toReal *
          (eLpNorm u p (volume.restrict (Ioo a b))).toReal) ∧
      ‖w‖ ≤ (‖G.embed‖ * (b - a) ^ (-p.toReal⁻¹) + 1) *
          (eLpNorm u p (volume.restrict (Ioo a b))).toReal +
        (eLpNorm u' q (volume.restrict (Ioo a b))).toReal := by
  obtain ⟨w_seq, w₀, hcd, htu, htu', hpt_lim, hae⟩ :=
    exists_seq_contDiff_and_uniform_limit hab hp1 hp h
  have hq1 : 1 < q := hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp)
  have hnorm_u_lim := tendsto_toReal_eLpNorm_of_sub_zero hp1.le h.1.eLpNorm_lt_top.ne htu
  have hnorm_u'_lim := tendsto_toReal_eLpNorm_of_sub_zero hq1.le h.2.1.eLpNorm_lt_top.ne htu'
  have hquad (t : Icc a b) : ‖w₀ t‖ ^ 2 ≤
      ‖G.embed‖ ^ 2 * (b - a) ^ (-(2 / p.toReal)) *
        (eLpNorm u p (volume.restrict (Ioo a b))).toReal ^ 2 +
      2 * (eLpNorm u' q (volume.restrict (Ioo a b))).toReal *
        (eLpNorm u p (volume.restrict (Ioo a b))).toReal :=
    le_of_tendsto_of_tendsto' ((hpt_lim t).norm.pow 2)
      (((hnorm_u_lim.pow 2).const_mul (‖G.embed‖ ^ 2 * (b - a) ^ (-(2 / p.toReal)))).add
        ((hnorm_u'_lim.const_mul 2).mul hnorm_u_lim))
      fun n ↦ (smooth_energy_and_sup_bound (G := G) hab hp1 hp (hcd n)).2 t.1 t.2
  have hlin : ‖w₀‖ ≤ (‖G.embed‖ * (b - a) ^ (-p.toReal⁻¹) + 1) *
      (eLpNorm u p (volume.restrict (Ioo a b))).toReal +
      (eLpNorm u' q (volume.restrict (Ioo a b))).toReal := by
    refine (ContinuousMap.norm_le w₀ (by positivity)).mpr fun t ↦ ?_
    have hqt := hquad t; rw [← rpow_neg_inv_sq (sub_pos.mpr hab), ← mul_pow] at hqt
    exact linear_bound_of_quad (by positivity) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hqt
  refine ⟨w₀, ⟨hae, hquad, hlin⟩, fun w₁ ⟨hae₁, _, _⟩ ↦ ?_⟩
  ext t
  have heq := eqOn_of_continuousOn_of_ae_eq hab
    (w₁.continuous.comp continuous_projIcc).continuousOn
    (w₀.continuous.comp continuous_projIcc).continuousOn (hae₁.symm.trans hae)
  simpa [projIcc_of_mem hab.le t.2] using heq t.2

/-- **Lions--Magenes energy identity.** For `a < b`, conjugate exponents `1 < p < ∞`,
`1/p + 1/q = 1`, `(u, u')` in `InLionsSpace G p q a b`, and any continuous representative `w` of
`G.embed ∘ u` on `[a, b]`, we have `‖w t‖² - ‖w s‖² = 2 ∫_s^t u'(τ)(u(τ)) dτ` for all
`s, t ∈ [a, b]`. -/
theorem lionsMagenes_energy_identity
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [hpq : p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ τ in s..t, u' τ (u τ) := by
  obtain ⟨w_seq, w₀, hcd, htu, htu', hpt_lim, hae₀⟩ :=
    exists_seq_contDiff_and_uniform_limit hab hp1 hp h
  have hq1 : 1 < q := hpq.lt_top_iff_one_lt.mp (lt_top_iff_ne_top.mpr hp)
  have hw_eq : EqOn w (fun t ↦ w₀ (projIcc a b hab.le t)) (Icc a b) :=
    eqOn_of_continuousOn_of_ae_eq hab hw (w₀.continuous.comp continuous_projIcc).continuousOn
      (hae.symm.trans hae₀)
  intro s hs t ht
  have hLHS : Tendsto (fun n ↦ ‖G.embed (w_seq n t)‖ ^ 2 - ‖G.embed (w_seq n s)‖ ^ 2) atTop
      (𝓝 (‖w t‖ ^ 2 - ‖w s‖ ^ 2)) := by
    rw [show w t = w₀ ⟨t, ht⟩ by simpa [projIcc_of_mem hab.le ht] using hw_eq ht,
      show w s = w₀ ⟨s, hs⟩ by simpa [projIcc_of_mem hab.le hs] using hw_eq hs]
    exact ((hpt_lim ⟨t, ht⟩).norm.pow 2).sub ((hpt_lim ⟨s, hs⟩).norm.pow 2)
  have hRHS : Tendsto (fun n ↦ 2 * ∫ τ in s..t, G.embedDual (deriv (w_seq n) τ) (w_seq n τ))
      atTop (𝓝 (2 * ∫ τ in s..t, u' τ (u τ))) := by
    refine Tendsto.const_mul 2 ?_
    have hsub : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hs ht)
    have hvol_eq : volume.restrict (Ioo a b) = volume.restrict (Icc a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    have hu_pair_int : IntervalIntegrable (fun τ ↦ u' τ (u τ)) volume s t :=
      intervalIntegrable_iff.mpr ((by rw [IntegrableOn, ← hvol_eq]; exact h.integrableOn_pairing :
        IntegrableOn (fun τ ↦ u' τ (u τ)) (Icc a b) volume).mono_set hsub)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let M' : ℝ := (eLpNorm u' q (volume.restrict (Ioo a b))).toReal + 1
    have htu_r : Tendsto (fun n ↦ (eLpNorm (fun τ ↦ w_seq n τ - u τ) p
        (volume.restrict (Ioo a b))).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htu
    have htu'_r : Tendsto (fun n ↦ (eLpNorm (fun τ ↦ G.embedDual (deriv (w_seq n) τ) - u' τ) q
        (volume.restrict (Ioo a b))).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htu'
    have hlim : Tendsto (fun n ↦ M' * (eLpNorm (fun τ ↦ w_seq n τ - u τ) p
        (volume.restrict (Ioo a b))).toReal +
        (eLpNorm (fun τ ↦ G.embedDual (deriv (w_seq n) τ) - u' τ) q
          (volume.restrict (Ioo a b))).toReal *
          (eLpNorm u p (volume.restrict (Ioo a b))).toReal) atTop (𝓝 0) := by
      simpa using (htu_r.const_mul M').add
        (htu'_r.mul_const (eLpNorm u p (volume.restrict (Ioo a b))).toReal)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp htu' 1 one_pos)] with n hn
    have hwn_cont : Continuous (w_seq n) := (hcd n).continuous
    have hwn'_cont : Continuous (fun τ ↦ G.embedDual (deriv (w_seq n) τ)) :=
      G.embedDual.continuous.comp ((hcd n).continuous_deriv (by simp))
    have hwn_pair_int : IntervalIntegrable
        (fun τ ↦ G.embedDual (deriv (w_seq n) τ) (w_seq n τ)) volume s t :=
      (isBoundedBilinearMap_apply.continuous.comp
        (hwn'_cont.prodMk hwn_cont)).intervalIntegrable s t
    have hwn_mem : MemLp (w_seq n) p (volume.restrict (Ioo a b)) := memLp_of_continuous_Ioo hwn_cont
    have hwn'_mem : MemLp (fun τ ↦ G.embedDual (deriv (w_seq n) τ)) q
        (volume.restrict (Ioo a b)) := memLp_of_continuous_Ioo hwn'_cont
    have : q.HolderConjugate p := hpq.symm
    have ht1_int : IntegrableOn
        (fun τ ↦ ‖G.embedDual (deriv (w_seq n) τ) (w_seq n τ - u τ)‖) (Ioo a b) volume :=
      (hwn'_mem.integrable_apply (hwn_mem.sub h.1)).norm
    have ht2_int : IntegrableOn
        (fun τ ↦ ‖(G.embedDual (deriv (w_seq n) τ) - u' τ) (u τ)‖) (Ioo a b) volume :=
      ((hwn'_mem.sub h.2.1).integrable_apply h.1).norm
    have hsum_int : IntegrableOn (fun τ ↦
        ‖G.embedDual (deriv (w_seq n) τ) (w_seq n τ - u τ)‖ +
        ‖(G.embedDual (deriv (w_seq n) τ) - u' τ) (u τ)‖) (Icc a b) volume := by
      rw [IntegrableOn, ← hvol_eq]; exact ht1_int.add ht2_int
    have hnorm_wn' : (eLpNorm (fun τ ↦ G.embedDual (deriv (w_seq n) τ)) q
        (volume.restrict (Ioo a b))).toReal ≤ M' := by
      have hle : eLpNorm (fun τ ↦ G.embedDual (deriv (w_seq n) τ)) q
          (volume.restrict (Ioo a b)) ≤ eLpNorm u' q (volume.restrict (Ioo a b)) + 1 := by
        rw [show (fun τ ↦ G.embedDual (deriv (w_seq n) τ)) =
            u' + fun τ ↦ G.embedDual (deriv (w_seq n) τ) - u' τ from funext fun _ ↦ by simp]
        exact (eLpNorm_add_le hq1.le).trans (add_le_add le_rfl hn)
      simpa [M', ENNReal.toReal_add h.2.1.eLpNorm_lt_top.ne ENNReal.one_ne_top] using
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h.2.1.eLpNorm_lt_top.ne, by simp⟩) hle
    calc ‖(∫ τ in s..t, G.embedDual (deriv (w_seq n) τ) (w_seq n τ)) -
            (∫ τ in s..t, u' τ (u τ))‖
        = ‖∫ τ in s..t, (G.embedDual (deriv (w_seq n) τ) (w_seq n τ) - u' τ (u τ))‖ := by
            rw [intervalIntegral.integral_sub hwn_pair_int hu_pair_int]
      _ ≤ ∫ τ in uIoc s t, ‖G.embedDual (deriv (w_seq n) τ) (w_seq n τ) - u' τ (u τ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ τ in uIoc s t, (‖G.embedDual (deriv (w_seq n) τ) (w_seq n τ - u τ)‖ +
            ‖(G.embedDual (deriv (w_seq n) τ) - u' τ) (u τ)‖) := by
            refine setIntegral_mono_on
              (intervalIntegrable_iff.mp (hwn_pair_int.sub hu_pair_int)).norm
              (hsum_int.mono_set hsub) measurableSet_uIoc fun τ _ ↦ ?_
            rw [show G.embedDual (deriv (w_seq n) τ) (w_seq n τ) - u' τ (u τ) =
                G.embedDual (deriv (w_seq n) τ) (w_seq n τ - u τ) +
                (G.embedDual (deriv (w_seq n) τ) - u' τ) (u τ) by simp [map_sub]]
            exact norm_add_le _ _
      _ ≤ ∫ τ in Icc a b, (‖G.embedDual (deriv (w_seq n) τ) (w_seq n τ - u τ)‖ +
            ‖(G.embedDual (deriv (w_seq n) τ) - u' τ) (u τ)‖) :=
            setIntegral_mono_set hsum_int (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall hsub)
      _ = (∫ τ in Ioo a b, ‖G.embedDual (deriv (w_seq n) τ) (w_seq n τ - u τ)‖) +
          (∫ τ in Ioo a b, ‖(G.embedDual (deriv (w_seq n) τ) - u' τ) (u τ)‖) := by
            rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm, integral_add ht1_int ht2_int]
      _ ≤ (eLpNorm (fun τ ↦ G.embedDual (deriv (w_seq n) τ)) q (volume.restrict (Ioo a b))).toReal *
            (eLpNorm (fun τ ↦ w_seq n τ - u τ) p (volume.restrict (Ioo a b))).toReal +
          (eLpNorm (fun τ ↦ G.embedDual (deriv (w_seq n) τ) - u' τ) q
            (volume.restrict (Ioo a b))).toReal *
            (eLpNorm u p (volume.restrict (Ioo a b))).toReal :=
            add_le_add (eLpNorm_pairing_le (hwn_mem.sub h.1) hwn'_mem)
              (eLpNorm_pairing_le h.1 (hwn'_mem.sub h.2.1))
      _ ≤ M' * (eLpNorm (fun τ ↦ w_seq n τ - u τ) p (volume.restrict (Ioo a b))).toReal +
          (eLpNorm (fun τ ↦ G.embedDual (deriv (w_seq n) τ) - u' τ) q
            (volume.restrict (Ioo a b))).toReal *
            (eLpNorm u p (volume.restrict (Ioo a b))).toReal := by gcongr
  have heq_n (n : ℕ) :=
    (smooth_energy_and_sup_bound (G := G) (q := q) hab hp1 hp (hcd n)).1 s hs t ht
  exact tendsto_nhds_unique hLHS (by simpa only [heq_n] using hRHS)

private lemma hasWeakTimeDerivOn_norm_sq
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    HasWeakTimeDerivOn (fun t ↦ ‖w t‖ ^ 2) (fun τ ↦ 2 * u' τ (u τ)) a b := by
  refine hasWeakTimeDerivOn_of_integral_rep (h.integrableOn_pairing.const_mul 2) (‖w a‖ ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have henergy := lionsMagenes_energy_identity hab hp1 hp h hw hae
    a (left_mem_Icc.mpr hab.le) t (Ioo_subset_Icc_self ht)
  rw [intervalIntegral.integral_const_mul]; linarith

/-- **Absolute continuity of the squared pivot norm.** For `(u, u')` in `InLionsSpace G p q a b`
with continuous pivot representative `w` on `[a, b]`, `t ↦ ‖w t‖²` is absolutely continuous on
`[a, b]`. -/
theorem lionsMagenes_absolutelyContinuous_norm_sq
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖w t‖ ^ 2) a b :=
  ((hasWeakTimeDerivOn_def _ _ _ _).mp
    (hasWeakTimeDerivOn_norm_sq hab hp1 hp h hw hae)).absolutelyContinuousOnInterval
    (h.integrableOn_pairing.const_mul 2) (hw.norm.pow 2) EventuallyEq.rfl hab.le

/-- **Lions--Magenes bilinear integration by parts.** For two trajectories `(u, u')` and `(v, v')`
in `InLionsSpace G p q a b` with continuous pivot representatives `w_u, w_v` on `[a, b]`,
`⟪w_u t, w_v t⟫_ℝ - ⟪w_u s, w_v s⟫_ℝ = ∫_s^t (u'(τ)(v(τ)) + v'(τ)(u(τ))) dτ` for all
`s, t ∈ [a, b]`. -/
theorem lionsMagenes_bilinear_ibp
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u v : ℝ → V} {u' v' : ℝ → StrongDual ℝ V} {w_u w_v : ℝ → H}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [p.HolderConjugate q]
    (hu : InLionsSpace G p q a b u u') (hv : InLionsSpace G p q a b v v')
    (hwu : ContinuousOn w_u (Icc a b)) (hwv : ContinuousOn w_v (Icc a b))
    (haeu : (fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)] w_u)
    (haev : (fun t ↦ G.embed (v t)) =ᵐ[volume.restrict (Ioo a b)] w_v) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ⟪w_u t, w_v t⟫_ℝ - ⟪w_u s, w_v s⟫_ℝ = ∫ τ in s..t, (u' τ (v τ) + v' τ (u τ)) := by
  have hadd := lionsMagenes_energy_identity hab hp1 hp (hu.add hv) (hwu.add hwv) (by
    filter_upwards [haeu, haev] with τ hτu hτv; simp [Pi.add_apply, map_add, hτu, hτv])
  have hsub := lionsMagenes_energy_identity hab hp1 hp (hu.sub hv) (hwu.sub hwv) (by
    filter_upwards [haeu, haev] with τ hτu hτv; simp [Pi.sub_apply, map_sub, hτu, hτv])
  have hvol_eq : volume.restrict (Ioo a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hadd_int : IntegrableOn (fun τ ↦ (u' + v') τ ((u + v) τ)) (Icc a b) volume := by
    rw [IntegrableOn, ← hvol_eq]; exact (hu.add hv).integrableOn_pairing
  have hsub_int : IntegrableOn (fun τ ↦ (u' - v') τ ((u - v) τ)) (Icc a b) volume := by
    rw [IntegrableOn, ← hvol_eq]; exact (hu.sub hv).integrableOn_pairing
  intro s hs t ht
  have hst : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hs ht)
  have hpol_t : ‖(w_u + w_v) t‖ ^ 2 - ‖(w_u - w_v) t‖ ^ 2 = 4 * ⟪w_u t, w_v t⟫_ℝ := by
    simp only [Pi.add_apply, Pi.sub_apply, norm_add_sq_real, norm_sub_sq_real]; ring
  have hpol_s : ‖(w_u + w_v) s‖ ^ 2 - ‖(w_u - w_v) s‖ ^ 2 = 4 * ⟪w_u s, w_v s⟫_ℝ := by
    simp only [Pi.add_apply, Pi.sub_apply, norm_add_sq_real, norm_sub_sq_real]; ring
  have hdiff_int : (∫ τ in s..t, (u' + v') τ ((u + v) τ)) -
      (∫ τ in s..t, (u' - v') τ ((u - v) τ)) =
      2 * ∫ τ in s..t, (u' τ (v τ) + v' τ (u τ)) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_iff.mpr (hadd_int.mono_set hst))
      (intervalIntegrable_iff.mpr (hsub_int.mono_set hst)), ← intervalIntegral.integral_const_mul]
    congr 1 with τ
    simp only [Pi.add_apply, Pi.sub_apply, add_apply, sub_apply, map_add, map_sub]; ring
  linarith [hadd s hs t ht, hsub s hs t ht]

/-- **Differential Grönwall a priori estimate in a Gelfand triple.** If `(u, u')` lies in
`InLionsSpace G p q a b` with continuous pivot representative `w` on `[a, b]`, `g ∈ L¹(a, b)`, and
`2 u'(τ)(u(τ)) ≤ K ‖G.embed (u τ)‖² + g(τ)` almost everywhere on `(a, b)`, then
`‖w t‖² ≤ exp(K(t - a)) ‖w a‖² + ∫_a^t exp(K(t - τ)) g(τ) dτ` for all `t ∈ [a, b]`. -/
theorem lionsMagenes_gronwall_apriori
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (K : ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume)
    (hineq : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      2 * u' τ (u τ) ≤ K * ‖G.embed (u τ)‖ ^ 2 + g τ) :
    ∀ t ∈ Icc a b,
      ‖w t‖ ^ 2 ≤ Real.exp (K * (t - a)) * ‖w a‖ ^ 2 +
        ∫ τ in a..t, Real.exp (K * (t - τ)) * g τ := by
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-K * (τ - a))
  let φ' : ℝ → ℝ := fun τ ↦ -K * Real.exp (-K * (τ - a))
  have hφ_cont : Continuous φ := by unfold φ; fun_prop
  have hφ'_cont : Continuous φ' := by unfold φ'; fun_prop
  have hφ_wd : HasWeakTimeDerivOn φ φ' a b :=
    hasWeakTimeDerivOn_of_hasDerivAt (hφ_cont.locallyIntegrable.locallyIntegrableOn _)
      (hφ'_cont.locallyIntegrable.locallyIntegrableOn _) fun τ _ ↦ by
        simpa [φ, φ', mul_comm] using (((hasDerivAt_id τ).sub_const a).const_mul (-K)).exp
  have hw_wd := hasWeakTimeDerivOn_norm_sq hab hp1 hp h hw hae
  have hvol_eq : volume.restrict (Ioo a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont.continuousOn
  intro t ht
  have hibp := bochner_integration_by_parts_smul hφ_wd hw_wd
    (hφ'_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (h.integrableOn_pairing.const_mul 2) hφ_cont.continuousOn (hw.norm.pow 2)
    EventuallyEq.rfl EventuallyEq.rfl (left_mem_Icc.mpr hab.le) ht
  simp only [smul_eq_mul, Pi.pow_apply, show φ a = 1 by simp [φ], one_mul] at hibp
  have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hmeas_Icc : volume.restrict (Icc a t) ≤ volume.restrict (Ioo a b) := by
    rw [hvol_eq]; exact Measure.restrict_mono hsub_Icc le_rfl
  have hmeas_Ioc : volume.restrict (Ioc a t) ≤ volume.restrict (Ioo a b) :=
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl).trans hmeas_Icc
  have hmul_int {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b) volume) :
      IntegrableOn (fun τ ↦ φ τ * f τ) (Ioc a t) volume := by
    have hf' : Integrable f (volume.restrict (Ioc a t)) := Integrable.mono_measure hf hmeas_Ioc
    refine (hf'.norm.const_mul (max M 0)).mono'
      (hφ_cont.aestronglyMeasurable.mul hf'.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hM τ (hsub_Icc (Ioc_subset_Icc_self hτ))).trans (le_max_left _ _)) (norm_nonneg _)
  have hLHS_int : IntervalIntegrable (fun τ ↦ φ' τ * ‖w τ‖ ^ 2 + φ τ * (2 * u' τ (u τ)))
      volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      ((((hφ'_cont.continuousOn.mul (hw.norm.pow 2)).integrableOn_Icc).mono_set
        (Ioc_subset_Icc_self.trans hsub_Icc)).add (hmul_int (h.integrableOn_pairing.const_mul 2)))
  have hint_le : ∫ τ in a..t, (φ' τ * ‖w τ‖ ^ 2 + φ τ * (2 * u' τ (u τ))) ≤
      ∫ τ in a..t, φ τ * g τ := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hLHS_int
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hmul_int hg)) ?_
    filter_upwards [ae_mono hmeas_Icc hineq, ae_mono hmeas_Icc hae] with τ hτ_in hτ_ae
    rw [show φ' τ * ‖w τ‖ ^ 2 + φ τ * (2 * u' τ (u τ)) =
        φ τ * (2 * u' τ (u τ) - K * ‖w τ‖ ^ 2) by simp only [φ, φ']; ring, ← hτ_ae]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hmul_le := mul_le_mul_of_nonneg_left
    (show φ t * ‖w t‖ ^ 2 ≤ ‖w a‖ ^ 2 + ∫ τ in a..t, φ τ * g τ by linarith)
    (Real.exp_pos (K * (t - a))).le
  have h_id (τ : ℝ) : Real.exp (K * (t - a)) * φ τ = Real.exp (K * (t - τ)) := by
    simp only [φ, ← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, h_id t, show K * (t - t) = 0 by ring, Real.exp_zero, one_mul,
    mul_add, ← intervalIntegral.integral_const_mul] at hmul_le
  simpa only [← mul_assoc, h_id] using hmul_le

/-- **Uniqueness corollary for zero initial data.** If `(u, u')` lies in `InLionsSpace G p q a b`
with continuous pivot representative `w` on `[a, b]` satisfying `w a = 0` and
`2 u'(τ)(u(τ)) ≤ K ‖G.embed (u τ)‖²` almost everywhere on `(a, b)`, then `w` vanishes identically on
`[a, b]` and `u = 0` almost everywhere on `(a, b)`. -/
theorem lionsMagenes_eq_zero_of_energy_le
    {G : EvolutionGelfandTriple V H} {p q : ℝ≥0∞} {a b : ℝ}
    {u : ℝ → V} {u' : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (hab : a < b) (hp1 : 1 < p) (hp : p ≠ ⊤) [p.HolderConjugate q]
    (h : InLionsSpace G p q a b u u') (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ G.embed (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (K : ℝ) (hwa : w a = 0)
    (hineq : ∀ᵐ τ ∂volume.restrict (Ioo a b), 2 * u' τ (u τ) ≤ K * ‖G.embed (u τ)‖ ^ 2) :
    (∀ t ∈ Icc a b, w t = 0) ∧ u =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have hgron := lionsMagenes_gronwall_apriori hab hp1 hp h hw hae K
    (g := fun _ ↦ (0 : ℝ)) integrableOn_zero
    (by filter_upwards [hineq] with τ hτ; simpa using hτ)
  have hw0 : ∀ t ∈ Icc a b, w t = 0 := fun t ht ↦ by
    have hle := hgron t ht
    simp only [hwa, norm_zero, zero_pow two_ne_zero, mul_zero, intervalIntegral.integral_zero,
      add_zero] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  refine ⟨hw0, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
  exact G.injective_embed (by rw [ht, hw0 t (Ioo_subset_Icc_self htIoo), Pi.zero_apply, map_zero])

end MainTheorems

end Analysis.EvolutionSobolev
