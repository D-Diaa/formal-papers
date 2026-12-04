module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.EllipticPDE.DirichletLocal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.HigherOrder
import TauCeti.Analysis.PDE.Regularity.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Interior `W^{2,q}_{loc}` and `H^m_{loc}` Elliptic Bootstrap Regularity

This module develops interior Sobolev regularity for weak solutions `u ∈ H¹(Ω)` of constant
principal-part second-order linear elliptic equations in divergence form on an arbitrary open
set `Ω ⊆ ℝⁿ`, proving both the Calderón–Zygmund `W^{2,q}_{loc}(Ω)` bootstrap (`1 ≤ q < ∞`)
and the arbitrary-order `H^{k+2}_{loc}(Ω)` bootstrap with smooth or `W^{k,∞}` lower-order
coefficients.

## Main declarations

* `EllipticRegularity.IsInteriorWkp`: predicate asserting `u ∈ W^{k,p}_{loc}(Ω)`, i.e. `u`
  admits a `W^{k,p}(V)` representative on every precompact open subset `V ⋐ Ω`.
* `EllipticRegularity.weakDiv_to_strongNonDivergence_ae`: a `W^{2,2}` weak solution of a
  divergence-form PDE solves the transposed strong non-divergence PDE almost everywhere.
* `EllipticRegularity.isInteriorWkp_two_of_weakDiv`: interior `W^{2,q}_{loc}(Ω)` regularity
  (`1 ≤ q < ∞`) for weak `H¹(Ω)` solutions with `L^∞` lower-order coefficients and
  `L²_{loc} ∩ L^q_{loc}` forcing.
* `EllipticRegularity.exists_wkp2_mul_of_mem_wkpInfty`: `W^{k,∞}(Ω)` acts as a pointwise
  multiplier on `W^{k,2}(Ω)`.
* `EllipticRegularity.isInteriorWkp_succ_of_weakDiv`: interior `H^{k+2}_{loc}(Ω)` regularity
  for constant uniformly elliptic principal part and `H^k_{loc}(Ω)` forcing.
* `EllipticRegularity.isInteriorWkp_of_weakDiv_lowerOrder`: full `H^{k+2}_{loc}(Ω)` interior
  bootstrap in the presence of `W^{k,∞}(Ω)` drift and mass coefficients.
* `EllipticRegularity.exists_isInteriorWkp_halfNormSq_unitBall`: explicit non-degenerate witness
  on the Euclidean unit ball.
-/

public section

noncomputable section

namespace EllipticRegularity

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace Filter TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal NNReal Gradient RealInnerProductSpace Matrix

/-! ### Local Sobolev spaces `W^{k,p}_{loc}(Ω)` -/

section IsInteriorWkp

section
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def lowerOrderAdd (k₁ : ℕ) : ∀ m : ℕ, Wkp mu Omega p (k₁ + m) → Wkp mu Omega p k₁
  | 0, w => w
  | m + 1, w => lowerOrderAdd k₁ m (Wkp.lowerOrder (k₁ + m) w)

private lemma value_lowerOrderAdd (k₁ : ℕ) : ∀ (m : ℕ) (w : Wkp mu Omega p (k₁ + m)),
    Wkp.value k₁ (lowerOrderAdd k₁ m w) = Wkp.value (k₁ + m) w
  | 0, _ => rfl
  | m + 1, w => (value_lowerOrderAdd k₁ m _).trans (Wkp.value_succ (k₁ + m) w).symm

private lemma value_cast {k k' : ℕ} (h : k' = k) (w : Wkp mu Omega p k') :
    Wkp.value k (h ▸ w) = Wkp.value k' w := by subst h; rfl

private def lowerOrderLe {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (w : Wkp mu Omega p k₂) : Wkp mu Omega p k₁ :=
  lowerOrderAdd k₁ (k₂ - k₁) ((Nat.add_sub_cancel' h).symm ▸ w)

private lemma value_lowerOrderLe {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (w : Wkp mu Omega p k₂) :
    Wkp.value k₁ (lowerOrderLe h w) = Wkp.value k₂ w := by
  dsimp [lowerOrderLe]; rw [value_lowerOrderAdd, value_cast]

private lemma value_neg_eq (k : ℕ) (w : Wkp mu Omega p k) : Wkp.value k (-w) = -Wkp.value k w := by
  rw [← neg_one_smul ℝ w, Wkp.value_smul, neg_one_smul]

private lemma value_sub_eq (k : ℕ) (u v : Wkp mu Omega p k) :
    Wkp.value k (u - v) = Wkp.value k u - Wkp.value k v := by
  rw [sub_eq_add_neg, Wkp.value_add, value_neg_eq, ← sub_eq_add_neg]

end

/-- Local Sobolev regularity `u ∈ W^{k,p}_{loc}(Ω)`: on every open set `V ⊆ Ω` with compact
closure contained in `Ω`, `u` agrees `volume`-almost everywhere on `V` with the value of an
element of `W^{k,p}(V)`. -/
def IsInteriorWkp {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
    V ≤ Ω →
    IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) →
    closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V p k,
      (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set _)] u

/-- Unfolding characterization of `EllipticRegularity.IsInteriorWkp`. -/
theorem isInteriorWkp_def {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (k : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsInteriorWkp Ω p k u ↔
      ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
        V ≤ Ω →
        IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) →
        closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V p k,
          (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set _)] u :=
  Iff.rfl

/-- `u ∈ W^{k,p}_{loc}(Ω)` if and only if every compact subset `K ⊆ Ω` is contained in an open
set `V ⊆ Ω` on which `u` agrees almost everywhere with an element of `W^{k,p}(V)`. -/
theorem isInteriorWkp_iff_forall_isCompact_subset {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsInteriorWkp Ω p k u ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ (Ω : Set _) →
        ∃ V : Opens (EuclideanSpace ℝ (Fin n)), K ⊆ (V : Set _) ∧ V ≤ Ω ∧
          ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V p k,
            (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set _)] u := by
  constructor
  · intro hu K hK hKΩ
    obtain ⟨V₀, hV₀, hKV₀, hVΩ₀, hVc⟩ :=
      exists_open_between_and_isCompact_closure hK Ω.isOpen hKΩ
    let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨V₀, hV₀⟩
    have hVΩ : V ≤ Ω := subset_closure.trans hVΩ₀
    exact ⟨V, hKV₀, hVΩ, hu V hVΩ hVc hVΩ₀⟩
  · intro h V _ hVc hVΩ
    obtain ⟨U, hclU, -, wU, hwU⟩ := h (closure (V : Set _)) hVc hVΩ
    have hVU : V ≤ U := subset_closure.trans hclU
    refine ⟨Wkp.restrictL hVU k wU, ?_⟩
    exact (Wkp.value_restrictL_ae hVU k wU).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVU) hwU)

/-- Any global Sobolev function `w ∈ W^{k,p}(Ω)` whose value agrees a.e. with `u` on `Ω`
places `u` in `W^{k,p}_{loc}(Ω)`. -/
theorem isInteriorWkp_of_wkp {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {k : ℕ} (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p k)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwu : (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] u) :
    IsInteriorWkp Ω p k u := by
  intro V hVΩ _ _
  exact ⟨Wkp.restrictL hVΩ k w, (Wkp.value_restrictL_ae hVΩ k w).trans
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVΩ) hwu)⟩

/-- Local Sobolev regularity is downward monotone in the differentiability order `k`. -/
theorem isInteriorWkp_mono_order {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInteriorWkp Ω p k₂ u) : IsInteriorWkp Ω p k₁ u := by
  intro V hVΩ hVc hVcl
  obtain ⟨w, hw⟩ := hu V hVΩ hVc hVcl
  exact ⟨lowerOrderLe hk w, by rw [value_lowerOrderLe]; exact hw⟩

/-- Local Sobolev regularity restricts to smaller open domains. -/
theorem isInteriorWkp_mono_domain {n : ℕ} {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} (hΩ : Ω' ≤ Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInteriorWkp Ω p k u) : IsInteriorWkp Ω' p k u :=
  fun V hVΩ' hVc hVcl ↦ hu V (hVΩ'.trans hΩ) hVc (hVcl.trans (SetLike.coe_subset_coe.mpr hΩ))

/-- `W^{k,p}_{loc}(Ω)` is closed under addition. -/
theorem isInteriorWkp_add {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {k : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInteriorWkp Ω p k u) (hv : IsInteriorWkp Ω p k v) :
    IsInteriorWkp Ω p k (u + v) := by
  intro V hVΩ hVc hVcl
  obtain ⟨wu, hwu⟩ := hu V hVΩ hVc hVcl
  obtain ⟨wv, hwv⟩ := hv V hVΩ hVc hVcl
  refine ⟨wu + wv, ?_⟩
  rw [Wkp.value_add]
  filter_upwards [Lp.coeFn_add (Wkp.value k wu) (Wkp.value k wv), hwu, hwv] with x h1 h2 h3
  rw [h1, Pi.add_apply, Pi.add_apply, h2, h3]

/-- `W^{k,p}_{loc}(Ω)` is closed under real scalar multiplication. -/
theorem isInteriorWkp_smul {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {k : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInteriorWkp Ω p k u) : IsInteriorWkp Ω p k (c • u) := by
  intro V hVΩ hVc hVcl
  obtain ⟨wu, hwu⟩ := hu V hVΩ hVc hVcl
  refine ⟨c • wu, ?_⟩
  rw [Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (Wkp.value k wu), hwu] with x h1 h2
  rw [h1, Pi.smul_apply, Pi.smul_apply, h2]

/-- The zero function lies in `W^{k,p}_{loc}(Ω)`. -/
@[simp]
theorem isInteriorWkp_zero {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (k : ℕ) : IsInteriorWkp Ω p k 0 := by
  intro V _ _ _
  refine ⟨0, ?_⟩
  rw [show Wkp.value k (0 : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V p k) = 0 from by
    rw [← Wkp.valueL_apply]; exact map_zero _]
  exact Lp.coeFn_zero ℝ p (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n))))

/-- `W^{k,p}_{loc}(Ω)` is closed under negation. -/
theorem isInteriorWkp_neg {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInteriorWkp Ω p k u) : IsInteriorWkp Ω p k (-u) := by
  simpa only [neg_one_smul] using isInteriorWkp_smul (-1 : ℝ) hu

/-- `W^{k,p}_{loc}(Ω)` is closed under subtraction. -/
theorem isInteriorWkp_sub {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {k : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInteriorWkp Ω p k u) (hv : IsInteriorWkp Ω p k v) :
    IsInteriorWkp Ω p k (u - v) := by
  simpa only [sub_eq_add_neg] using isInteriorWkp_add hu (isInteriorWkp_neg hv)

/-- `W^{k,p}_{loc}(Ω)` depends only on the `volume`-almost-everywhere equivalence class on `Ω`. -/
theorem isInteriorWkp_congr_ae {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {k : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : u =ᵐ[volume.restrict (Ω : Set _)] v) :
    IsInteriorWkp Ω p k u ↔ IsInteriorWkp Ω p k v := by
  have hmono : ∀ {a b : EuclideanSpace ℝ (Fin n) → ℝ},
      a =ᵐ[volume.restrict (Ω : Set _)] b → IsInteriorWkp Ω p k a → IsInteriorWkp Ω p k b :=
    fun hab ha V hVΩ hVc hVcl ↦
      let ⟨w, hw⟩ := ha V hVΩ hVc hVcl
      ⟨w, hw.trans (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVΩ) hab)⟩
  exact ⟨hmono huv, hmono huv.symm⟩

/-- At order `k = 0`, `IsInteriorWkp Ω p 0 u` is equivalent to `MemLp u p (volume.restrict V)`
on every precompact open subset `V ⋐ Ω`. -/
theorem isInteriorWkp_zero_iff_forall_memLp {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsInteriorWkp Ω p 0 u ↔
      ∀ V : Opens (EuclideanSpace ℝ (Fin n)),
        V ≤ Ω →
        IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) →
        closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        MemLp u p (volume.restrict (V : Set _)) := by
  constructor
  · intro hu V hVΩ hVc hVcl
    obtain ⟨w, hw⟩ := hu V hVΩ hVc hVcl
    rw [Wkp.value_zero] at hw
    exact (Lp.memLp w).ae_eq hw
  · intro h V hVΩ hVc hVcl
    have hmem := h V hVΩ hVc hVcl
    refine ⟨hmem.toLp u, ?_⟩
    rw [Wkp.value_zero]
    exact hmem.coeFn_toLp

private lemma isInteriorWkp_congr_exponent {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p = q) {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInteriorWkp Ω p k u) : IsInteriorWkp Ω q k u := by
  subst hpq
  exact hu

private lemma isFiniteMeasure_restrict_of_isCompact_closure {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n))))) :
    IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (hVc.isBounded.subset subset_closure).measure_lt_top⟩

private lemma isInteriorWkp_zero_mono_exponent {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {s q : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ q)]
    (hsq : s ≤ q) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsInteriorWkp Ω q 0 u) : IsInteriorWkp Ω s 0 u := by
  rw [isInteriorWkp_zero_iff_forall_memLp] at hu ⊢
  intro V hVΩ hVc hVcl
  let _ : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isCompact_closure hVc
  exact (hu V hVΩ hVc hVcl).mono_exponent hsq

end IsInteriorWkp

/-! ### Weak-divergence to strong non-divergence conversion -/

section WeakToStrong

private lemma ae_norm_le_eLpNorm_top {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {f : E → F} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  have heq : eLpNorm f ⊤ μ = eLpNormEssSup f μ := eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  simpa only [heq, toReal_eNorm] using ENNReal.toReal_mono (heq ▸ hf.eLpNorm_ne_top) hx

private lemma memLp_mul_of_top_two {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g f : E → ℝ} (hg : MemLp g ⊤ μ) (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ g x * f x) 2 μ := by
  refine hf.of_le_mul (c := (eLpNorm g ⊤ μ).toReal)
    (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_le_eLpNorm_top hg] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma memLp_inner_of_top_two {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure E}
    {b v : E → F} (hb : MemLp b ⊤ μ) (hv : MemLp v 2 μ) :
    MemLp (fun x ↦ ⟪b x, v x⟫_ℝ) 2 μ := by
  refine hv.of_le_mul (c := (eLpNorm b ⊤ μ).toReal)
    (hb.aestronglyMeasurable.inner hv.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_le_eLpNorm_top hb] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private lemma locallyIntegrableOn_of_memLp_two {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f 2 (volume.restrict (V : Set _))) :
    LocallyIntegrableOn f (V : Set _) volume :=
  LocallyIntegrableOn.congr hf.coeFn_toLp (Lp.locallyIntegrableOn (hf.toLp f) one_le_two)

private lemma locallyIntegrableOn_iteratedGradient_inner {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V 2 2)
    (v w : EuclideanSpace ℝ (Fin n)) :
    LocallyIntegrableOn (fun x ↦ ⟪Wkp.iteratedGradient 1 u x v, w⟫_ℝ) (V : Set _) volume := by
  have h1 : LocallyIntegrableOn (fun x ↦ Wkp.iteratedGradient 1 u x v) (V : Set _) volume :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) v).locallyIntegrableOn_comp
      (Lp.locallyIntegrableOn (Wkp.iteratedGradient 1 u) one_le_two)
  have h2 := (innerSL ℝ w).locallyIntegrableOn_comp h1
  refine LocallyIntegrableOn.congr (Filter.Eventually.of_forall fun x ↦ ?_) h2
  simp [real_inner_comm]

private lemma memLp_energyIntegrand_of_memLp_top {n : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : Matrix (Fin n) (Fin n) ℝ)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : MemLp b ⊤ (mu.restrict (Ω : Set _)))
    (hc : MemLp c ⊤ (mu.restrict (Ω : Set _))) :
    MemLp (fun x ↦ energyIntegrand A (b x) (c x)) ⊤ (mu.restrict (Ω : Set _)) := by
  let Lam : ℝ := ‖matrixBilinearForm A‖
  let β : ℝ := (eLpNorm b ⊤ (mu.restrict (Ω : Set _))).toReal
  let γ : ℝ := (eLpNorm c ⊤ (mu.restrict (Ω : Set _))).toReal
  refine memLp_top_of_bound
    (aestronglyMeasurable_energyIntegrand aestronglyMeasurable_const
      hb.aestronglyMeasurable hc.aestronglyMeasurable)
    (Lam + β + γ) ?_
  filter_upwards [ae_norm_le_eLpNorm_top hb, ae_norm_le_eLpNorm_top hc] with x hbx hcx
  refine opNorm_energyIntegrand_le_of_bounds (norm_nonneg _) (fun η ξ ↦ ?_) hbx
    (by simpa [Real.norm_eq_abs] using hcx)
  simpa only [matrixBilinearForm_apply, Real.norm_eq_abs] using
    (matrixBilinearForm A).le_opNorm₂ η ξ

private lemma restrict_volume_le {n : ℕ} {W Ω : Opens (EuclideanSpace ℝ (Fin n))} (hWΩ : W ≤ Ω) :
    volume.restrict (W : Set (EuclideanSpace ℝ (Fin n))) ≤
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  Measure.restrict_mono (SetLike.coe_subset_coe.mpr hWΩ) le_rfl

private lemma energyFormH1_restrictL_ofTestFunctionₗ {n : ℕ}
    {Ω W : Opens (EuclideanSpace ℝ (Fin n))} (hWΩ : W ≤ Ω)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A) b c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set _), f x * φ x ∂volume)
    (φ : 𝓓(W, ℝ)) :
    energyFormH1 (fun _ ↦ A) b c (W1p.restrictL hWΩ u) (W1p.ofTestFunctionₗ volume W 2 φ) =
      ∫ x in (W : Set _), f x * φ x ∂volume := by
  have hext : ((W1p0.extendByZeroL hWΩ
      (⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : W1p0 volume W 2) : W1p0 volume Ω 2) :
      W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.monoCLM ℝ φ) := by
    apply Subtype.ext
    rw [W1p0.coe_extendByZeroL]
    exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hWΩ φ
  rw [energyFormH1_restrictL _ _ _ hWΩ u ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, hext, hu]
  have hcoe : ((TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) : EuclideanSpace ℝ (Fin n) → ℝ) = φ := by
    ext x
    rw [TestFunction.monoCLM_apply]
    simp [hWΩ]
  rw [hcoe]
  have hsupp : ∀ x ∉ (W : Set _), f x * φ x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ hsupp x fun h ↦ hx (hWΩ h)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]

private lemma forall_energyFormH1_restrictL_general {n : ℕ}
    {Ω W : Opens (EuclideanSpace ℝ (Fin n))} (hWΩ : W ≤ Ω)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ω : Set _)))
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set _)))
    (hfW : MemLp f 2 (volume.restrict (W : Set _)))
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A) b c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set _), f x * φ x ∂volume) :
    ∀ v : W1p0 volume W 2,
      energyFormH1 (fun _ ↦ A) b c (W1p.restrictL hWΩ u) (v : W1p volume W 2) =
        ∫ x in (W : Set _), hfW.toLp f x * W1p.value (v : W1p volume W 2) x ∂volume := by
  have hle := restrict_volume_le hWΩ
  have hcoeff : MemLp (fun x ↦ energyIntegrand A (b x) (c x)) ⊤ (volume.restrict (W : Set _)) :=
    memLp_energyIntegrand_of_memLp_top A (hb.mono_measure hle) (hc.mono_measure hle)
  refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff (hfW.toLp f)
    (W1p.restrictL hWΩ u)).2 fun φ ↦ ?_
  rw [energyFormH1_restrictL_ofTestFunctionₗ hWΩ hu φ]
  exact integral_congr_ae (hfW.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])

private lemma integrable_mul_testFunction_restrict {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : LocallyIntegrableOn g (V : Set _) volume) (φ : 𝓓(V, ℝ)) :
    Integrable (fun x ↦ g x * φ x) (volume.restrict (V : Set _)) :=
  ((hg.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
    φ.tsupport_subset).restrict (s := (V : Set _))).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])

private lemma energyFormH1_split_principal {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ω : Set _)))
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set _)))
    (w v : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    energyFormH1 (fun _ ↦ A) b c w v =
      energyFormH1 (fun _ ↦ A) 0 0 w v + energyFormH1 0 b c w v := by
  have hsub := energyFormH1_sub (memLp_energyIntegrand_of_memLp_top A hb hc)
    (memLp_top_const (energyIntegrand A 0 0)) w v
  have h0 : (fun _ : EuclideanSpace ℝ (Fin n) ↦ A) - (fun _ ↦ A) = 0 := sub_self _
  have hb0 : (b - fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) = b := by ext x; simp
  have hc0 : (c - fun _ ↦ (0 : ℝ)) = c := by ext x; simp
  rw [h0, hb0, hc0] at hsub
  change energyFormH1 0 b c w v =
    energyFormH1 (fun _ ↦ A) b c w v - energyFormH1 (fun _ ↦ A) 0 0 w v at hsub
  linarith

/-- **Weak-to-strong PDE conversion on `W^{2,2}(V)`.** If `u ∈ W^{2,2}(V)` solves the
divergence-form weak equation with constant principal matrix `A`, `L^∞` drift `b` and mass `c`,
and `L²` forcing `f`, then `u` satisfies `strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u = -f`
almost everywhere on `V`. -/
theorem weakDiv_to_strongNonDivergence_ae {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hc : MemLp c ⊤ (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hf : MemLp f 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V 2 2}
    (hu : ∀ φ : 𝓓(V, ℝ),
      energyFormH1 (fun _ ↦ A) b c (Wkp.lowerOrder 1 u)
        (W1p.ofTestFunctionₗ volume V 2 φ) =
        ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume) :
    strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u
      =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] -f := by
  let w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) V 2 := Wkp.lowerOrder 1 u
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hcol : ∀ j : Fin n, WithLp.toLp 2 (Aᵀ j) = ∑ i : Fin n, A i j • e i := fun j ↦ by
    ext k
    simp [e, Matrix.transpose_apply, EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
  have hprin_loc : LocallyIntegrableOn (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, Aᵀ i j *
      ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) (V : Set _) volume :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦
      locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦
        (locallyIntegrableOn_iteratedGradient_inner u (e i) (e j)).smul (Aᵀ i j)
  have hdrift_loc : LocallyIntegrableOn
      (fun x ↦ ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ) (V : Set _) volume :=
    locallyIntegrableOn_of_memLp_two (memLp_inner_of_top_two hb (Lp.memLp _))
  have hmass_loc : LocallyIntegrableOn (fun x ↦ c x * Wkp.value 2 u x) (V : Set _) volume :=
    locallyIntegrableOn_of_memLp_two (memLp_mul_of_top_two hc (Lp.memLp _))
  have hf_loc : LocallyIntegrableOn f (V : Set _) volume := locallyIntegrableOn_of_memLp_two hf
  have hloc_res : LocallyIntegrableOn (fun x ↦
      strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u x + f x) (V : Set _) volume := by
    have hdrift' : LocallyIntegrableOn
        (fun x ↦ ⟪-b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ) (V : Set _) volume :=
      locallyIntegrableOn_of_memLp_two (memLp_inner_of_top_two hb.neg (Lp.memLp _))
    have hmass' : LocallyIntegrableOn (fun x ↦ (-c x) * Wkp.value 2 u x) (V : Set _) volume :=
      locallyIntegrableOn_of_memLp_two (memLp_mul_of_top_two hc.neg (Lp.memLp _))
    have hsnd_eq : strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u =
        (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, Aᵀ i j *
          ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) +
        (fun x ↦ ⟪-b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ) +
        (fun x ↦ (-c x) * Wkp.value 2 u x) := by
      ext x; simp [strongNonDivergenceOp_apply, e]
    exact (by rw [hsnd_eq]; exact (hprin_loc.add hdrift').add hmass' :
      LocallyIntegrableOn (strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u)
        (V : Set _) volume).add hf_loc
  have hzero : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ (V : Set _) →
      ∫ x, g x • (strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u x + f x) ∂volume = 0 := by
    intro g hg hgc hgs
    let φ : 𝓓(V, ℝ) := ⟨g, hg, hgc, hgs⟩
    have hlow : energyFormH1 0 b c w (W1p.ofTestFunctionₗ volume V 2 φ) =
        ∫ x in (V : Set _), (⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
          c x * Wkp.value 2 u x) * φ x ∂volume := by
      rw [energyFormH1_def]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hφ
      simp only [energyIntegrand_apply, jetField_apply, Pi.zero_apply, matrixBilinearForm_apply,
        Matrix.zero_mulVec, dotProduct_zero, zero_add, driftForm_apply, massForm_apply, hφ]
      dsimp only [w]; rw [Wkp.iteratedGradient_zero, Wkp.value_lowerOrder_one]; ring
    have hprin_ibp : energyFormH1 (fun _ ↦ A) 0 0 w (W1p.ofTestFunctionₗ volume V 2 φ) =
        -∫ x in (V : Set _), (∑ i : Fin n, ∑ j : Fin n, Aᵀ i j *
          ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) * φ x ∂volume := by
      rw [energyFormH1_ofTestFunctionₗ_eq_sum]
      have hweak_j : ∀ j : Fin n,
          ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (WithLp.toLp 2 (Aᵀ j)) •
            innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun (Fin n) ℝ j) ∂volume =
          -∫ x, φ x * (∑ i : Fin n, A i j *
            ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) ∂volume := fun j ↦ by
        let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
          (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j)).comp
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (Aᵀ j)))
        have hweak : HasWeakLineDerivOn volume V
            (fun x ↦ innerSL ℝ (W1p.gradient w x) (EuclideanSpace.basisFun (Fin n) ℝ j))
            (fun x ↦ L (Wkp.iteratedGradient 1 u x)) (WithLp.toLp 2 (Aᵀ j)) := by
          have h0 := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 u).hasWeakLineDerivOn
            (WithLp.toLp 2 (Aᵀ j))).clm_comp (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ j))
          exact (h0.congr_ae (Filter.Eventually.of_forall fun _ ↦ by
              simp [w, Wkp.iteratedGradient_zero, real_inner_comm])).congr_ae_deriv
            (Filter.Eventually.of_forall fun _ ↦ by simp [L])
        rw [hweak.integral_lineDeriv_smul_eq_neg_integral_smul φ]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          innerSL_apply_apply, real_inner_comm, smul_eq_mul]
        congr 1; rw [hcol j, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, inner_smul_right, real_inner_comm, EuclideanSpace.basisFun_apply]
        simp [e, real_inner_comm]
      simp_rw [hweak_j]
      have hint_j : ∀ j : Fin n, Integrable (fun x ↦ φ x * (∑ i : Fin n, A i j *
          ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ)) volume := fun j ↦ by
        have hloc_j : LocallyIntegrableOn (fun x ↦ ∑ i : Fin n, A i j *
            ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) (V : Set _) volume :=
          locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦
            (locallyIntegrableOn_iteratedGradient_inner u (e i) (e j)).smul (A i j)
        simpa only [smul_eq_mul] using hloc_j.integrable_smul_left_of_hasCompactSupport
          φ.continuous φ.hasCompactSupport φ.tsupport_subset
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ ↦ hint_j j]
      congr 1
      have hLHS_s : ∫ x, ∑ j : Fin n, φ x * (∑ i : Fin n, A i j *
          ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) ∂volume =
          ∫ x in (V : Set _), (∑ j : Fin n, ∑ i : Fin n, A i j *
            ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) * φ x ∂volume := by
        have hset := setIntegral_smul_eq_integral_smul (μ := volume)
          (w := fun x ↦ ∑ j : Fin n, ∑ i : Fin n, A i j *
            ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) φ
        simp only [smul_eq_mul] at hset
        rw [show (fun x ↦ ∑ j : Fin n, φ x * ∑ i : Fin n, A i j *
            ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) = fun x ↦ φ x * ∑ j : Fin n,
              ∑ i : Fin n, A i j * ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ from
            funext fun _ ↦ (Finset.mul_sum _ _ _).symm, ← hset]
        exact setIntegral_congr_fun V.isOpen.measurableSet fun _ _ ↦ mul_comm _ _
      rw [hLHS_s]
      refine setIntegral_congr_ae V.isOpen.measurableSet ?_
      have hsymm : ∀ᵐ x ∂volume, ∀ i j : Fin n, x ∈ (V : Set _) →
          ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ = ⟪Wkp.iteratedGradient 1 u x (e j), e i⟫_ℝ :=
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
          (ae_restrict_iff' V.isOpen.measurableSet).1
            (Wkp.inner_iteratedGradient_one_apply_ae_eq u (e i) (e j))
      filter_upwards [hsymm] with x hx hxV
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.transpose_apply, hx j i hxV]
    let F₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      (∑ i : Fin n, ∑ j : Fin n, Aᵀ i j * ⟪Wkp.iteratedGradient 1 u x (e i), e j⟫_ℝ) * φ x
    let F₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      (⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x) * φ x
    let F₃ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x * φ x
    have hint1 : Integrable F₁ (volume.restrict (V : Set _)) :=
      integrable_mul_testFunction_restrict hprin_loc φ
    have hint2 : Integrable F₂ (volume.restrict (V : Set _)) :=
      integrable_mul_testFunction_restrict (hdrift_loc.add hmass_loc) φ
    have hint3 : Integrable F₃ (volume.restrict (V : Set _)) :=
      integrable_mul_testFunction_restrict hf_loc φ
    have hsplit := energyFormH1_split_principal (A := A) hb hc w (W1p.ofTestFunctionₗ volume V 2 φ)
    have htot := hu φ
    rw [hsplit, hprin_ibp, hlow] at htot
    have heq : ∫ x in (V : Set _), φ x * (strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u x +
        f x) ∂volume = 0 := by
      have hcomb : (fun x ↦ φ x * (strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u x + f x)) =
          fun x ↦ (F₁ x - F₂ x) + F₃ x := by
        ext x; simp only [F₁, F₂, F₃, strongNonDivergenceOp_apply, Pi.neg_apply,
          inner_neg_left, neg_mul, e]; ring
      rw [hcomb, integral_add (f := fun x ↦ F₁ x - F₂ x) (hint1.sub hint2) hint3,
        integral_sub hint1 hint2]; linarith
    have hset := setIntegral_smul_eq_integral_smul (μ := volume)
      (w := fun x ↦ strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u x + f x) φ
    change ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
      (strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) u x + f x) ∂volume = 0
    rw [← hset]; simpa only [smul_eq_mul] using heq
  have hae := V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_res hzero
  filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).2 hae] with x hx
  rw [Pi.neg_apply]; linarith

/-- Symmetric principal-part corollary of `weakDiv_to_strongNonDivergence_ae`. -/
theorem weakDiv_to_strongNonDivergence_ae_of_isSymm {n : ℕ}
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hc : MemLp c ⊤ (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hf : MemLp f 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))))
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V 2 2}
    (hu : ∀ φ : 𝓓(V, ℝ),
      energyFormH1 (fun _ ↦ A) b c (Wkp.lowerOrder 1 u)
        (W1p.ofTestFunctionₗ volume V 2 φ) =
        ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume) :
    strongNonDivergenceOp (fun _ ↦ A) (-b) (-c) u
      =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] -f := by
  simpa only [hA.eq] using weakDiv_to_strongNonDivergence_ae hb hc hf hu

end WeakToStrong

/-! ### Interior `W^{2,q}_{loc}(Ω)` regularity (`1 ≤ q < ∞`) -/

section InteriorW2q

private lemma exists_precompact_between {n : ℕ} {Ω V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVcl : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ W : Opens (EuclideanSpace ℝ (Fin n)),
      closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) ∧
        W ≤ Ω ∧
        closure (W : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
    exists_open_between_and_isCompact_closure hVc Ω.isOpen hVcl
  exact ⟨⟨W₀, hW₀⟩, hVW₀, subset_closure.trans hWΩ₀, hWΩ₀, hWc⟩

private lemma isInteriorWkp_two_base {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf2 : IsInteriorWkp Ω 2 0 f)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A) b c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume) :
    IsInteriorWkp Ω 2 2 (W1p.value u) := by
  intro V hVΩ hVc hVcl
  obtain ⟨W, hVW₀, hWΩ, hWΩ₀, hWc⟩ := exists_precompact_between hVc hVcl
  have hfW2 : MemLp f 2 (volume.restrict (W : Set _)) :=
    (isInteriorWkp_zero_iff_forall_memLp.1 hf2) W hWΩ hWc hWΩ₀
  have huW := forall_energyFormH1_restrictL_general hWΩ hb hc hfW2 hu
  have hle := restrict_volume_le hWΩ
  obtain ⟨U, hU⟩ := UniformlyEllipticOn.exists_lowerOrder_eq_restrictL hlam hA
    (hb.mono_measure hle) (hc.mono_measure hle) huW hVc hVW₀
  refine ⟨U, ?_⟩
  rw [Wkp.value_succ, Wkp.value_one, hU, W1p.restrictL_restrictL]
  exact W1p.value_restrictL_ae hVΩ u

private lemma isInteriorWkp_two_step {n : ℕ} {p s : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (s : ℝ≥0∞))]
    (hp : 1 < (p : ℝ≥0∞)) (hs : 1 < (s : ℝ≥0∞))
    (hp2 : (2 : ℝ≥0∞) ≤ (p : ℝ≥0∞))
    (hps : p ≤ s) (hgap : (p : ℝ)⁻¹ - (s : ℝ)⁻¹ < (n : ℝ)⁻¹)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hfs : IsInteriorWkp Ω (s : ℝ≥0∞) 0 f)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A) b c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume)
    (hup : IsInteriorWkp Ω (p : ℝ≥0∞) 2 (W1p.value u)) :
    IsInteriorWkp Ω (s : ℝ≥0∞) 2 (W1p.value u) := by
  intro V hVΩ hVc hVcl
  obtain ⟨W, hVW₀, hWΩ, hWΩ₀, hWc⟩ := exists_precompact_between hVc hVcl
  have hWb : Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin n))) :=
    hWc.isBounded.subset subset_closure
  obtain ⟨w, hw⟩ := hup W hWΩ hWc hWΩ₀
  obtain ⟨w₂, hw₂_val, -⟩ := DirichletW2p.exists_wkp2_of_le_of_isBounded hWb hp2 w
  have hw₂_lo : Wkp.lowerOrder 1 w₂ = W1p.restrictL hWΩ u := by
    refine W1p.ext_value (Lp.ext ?_)
    rw [Wkp.value_lowerOrder_one]
    exact hw₂_val.trans (hw.trans (W1p.value_restrictL_ae hWΩ u).symm)
  have hw₂_weak : ∀ φ : 𝓓(W, ℝ),
      energyFormH1 (fun _ ↦ A) b c (Wkp.lowerOrder 1 w₂)
        (W1p.ofTestFunctionₗ volume W 2 φ) =
        ∫ x in (W : Set _), f x * φ x ∂volume := fun φ ↦ by
    rw [hw₂_lo]
    exact energyFormH1_restrictL_ofTestFunctionₗ hWΩ hu φ
  have hle := restrict_volume_le hWΩ
  have hbW : MemLp b ⊤ (volume.restrict (W : Set _)) := hb.mono_measure hle
  have hcW : MemLp c ⊤ (volume.restrict (W : Set _)) := hc.mono_measure hle
  have hfsW : MemLp f (s : ℝ≥0∞) (volume.restrict (W : Set _)) :=
    (isInteriorWkp_zero_iff_forall_memLp.1 hfs) W hWΩ hWc hWΩ₀
  let _ : IsFiniteMeasure (volume.restrict (W : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isCompact_closure hWc
  have hs2 : (2 : ℝ≥0∞) ≤ (s : ℝ≥0∞) := hp2.trans (ENNReal.coe_le_coe.2 hps)
  have hf2W : MemLp f 2 (volume.restrict (W : Set _)) := hfsW.mono_exponent hs2
  have hw₂_strong := weakDiv_to_strongNonDivergence_ae hbW hcW hf2W hw₂_weak
  have hw_strong : strongNonDivergenceOp (fun _ ↦ Aᵀ) (-b) (-c) w
      =ᵐ[volume.restrict (W : Set _)] -f := by
    obtain ⟨hgr, hhe⟩ := DirichletW2p.wkp2_ae_eq_of_value_ae_eq hw₂_val
    filter_upwards [hw₂_strong, hw₂_val, hgr, hhe] with x h1 h2 h3 h4
    rw [strongNonDivergenceOp_apply, ← h1, strongNonDivergenceOp_apply, h2, h3, h4]
  let β : ℝ := (eLpNorm b ⊤ (volume.restrict (W : Set _))).toReal
  let γ : ℝ := (eLpNorm c ⊤ (volume.restrict (W : Set _))).toReal
  have hbβ : ∀ᵐ x ∂volume.restrict (W : Set _), ‖-b x‖ ≤ β := by
    filter_upwards [ae_norm_le_eLpNorm_top hbW] with x hx; rwa [norm_neg]
  have hcγ : ∀ᵐ x ∂volume.restrict (W : Set _), |-c x| ≤ γ := by
    filter_upwards [ae_norm_le_eLpNorm_top hcW] with x hx; rwa [abs_neg, ← Real.norm_eq_abs]
  have hloc : ∀ x ∈ closure (V : Set (EuclideanSpace ℝ (Fin n))),
      ∃ U : Opens (EuclideanSpace ℝ (Fin n)), x ∈ (U : Set _) ∧ U ≤ W ∧
        ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) U (s : ℝ≥0∞) 2,
          (Wkp.value 2 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set _)]
            W1p.value u := fun x hx ↦ by
    obtain ⟨U, hxU, hUW, v, hv⟩ := DirichletW2p.exists_interior_bootstrap_step hp hs hps hgap
      continuousOn_const ((uniformlyEllipticOn_const _ hlam hA).transpose)
      hbW.aestronglyMeasurable.neg hbβ hcW.aestronglyMeasurable.neg hcγ
      hfsW.neg w hw_strong (hVW₀ hx)
    exact ⟨U, hxU, hUW, v, hv.trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hUW) hw)⟩
  choose U hxU hUW wloc hwloc using
    fun x : closure (V : Set (EuclideanSpace ℝ (Fin n))) ↦ hloc x.1 x.2
  let Uset : closure (V : Set (EuclideanSpace ℝ (Fin n))) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ (U x : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨t, ht⟩ := hVc.elim_finite_subcover Uset (fun x ↦ (U x).isOpen)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let eFin := t.equivFin
  let G : Fin t.card → Opens (EuclideanSpace ℝ (Fin n)) := fun i ↦ U (eFin.symm i).1
  have hcov : V ≤ ⨆ i : Fin t.card, (V ⊓ G i) := fun x hxV ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (subset_closure hxV))
    exact Opens.mem_iSup.2 ⟨eFin ⟨y, hy⟩, hxV, by simpa [G, Uset] using hxy⟩
  obtain ⟨w, hw, -⟩ := Wkp.exists_glue (mu := volume) (Omega := V)
    (V := fun i : Fin t.card ↦ V ⊓ G i) (fun _ ↦ inf_le_left) hcov 2
    (fun i ↦ Wkp.restrictL inf_le_right 2 (wloc (eFin.symm i).1))
    (fun i ↦ (Wkp.value_restrictL_ae inf_le_right 2 _).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_right)
        (hwloc (eFin.symm i).1)))
  exact ⟨w, hw⟩

/-- **Interior `W^{2,q}_{loc}(Ω)` elliptic regularity.** If `u ∈ H¹(Ω)` solves the constant
principal-part uniformly elliptic divergence equation `-div(A ∇u) + ⟨b, ∇u⟩ + c u = f` in `Ω`,
with `b, c ∈ L^∞(Ω)` and `f ∈ L²_{loc}(Ω) ∩ L^q_{loc}(Ω)` for `1 ≤ q < ∞`, then
`u ∈ W^{2,q}_{loc}(Ω)`. -/
theorem isInteriorWkp_two_of_weakDiv {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    (hf2 : IsInteriorWkp Ω 2 0 f) (hfq : IsInteriorWkp Ω q 0 f)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A) b c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume) :
    IsInteriorWkp Ω q 2 (W1p.value u) := by
  have hu2 := isInteriorWkp_two_base hlam hA hb hc hf2 hu
  by_cases hq2 : q ≤ 2
  · intro V hVΩ hVc hVcl
    obtain ⟨w, hw⟩ := hu2 V hVΩ hVc hVcl
    obtain ⟨wq, hwq, -⟩ := DirichletW2p.exists_wkp2_of_le_of_isBounded
      (hVc.isBounded.subset subset_closure) hq2 w
    exact ⟨wq, hwq.trans hw⟩
  · push Not at hq2
    let q₀ : ℝ := q.toReal
    have hq₀_gt2 : 2 < q₀ := by simpa [q₀] using ENNReal.toReal_strict_mono hq_top hq2
    let invR : ℕ → ℝ := fun k ↦ max q₀⁻¹ (2⁻¹ - (k : ℝ) / (2 * (n : ℝ)))
    have hinvR_pos : ∀ k, 0 < invR k := fun k ↦
      lt_of_lt_of_le (inv_pos.2 (by linarith)) (le_max_left _ _)
    have hinvR_le_half : ∀ k, invR k ≤ 2⁻¹ := fun k ↦
      max_le (inv_anti₀ (by norm_num) hq₀_gt2.le) (sub_le_self _ (by positivity))
    let rNN : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (invR k)⁻¹
    have hrNN_coe : ∀ k, (rNN k : ℝ) = (invR k)⁻¹ := fun k ↦
      Real.coe_toNNReal _ (inv_nonneg.2 (hinvR_pos k).le)
    have hrNN_ge2 : ∀ k, (2 : ℝ≥0∞) ≤ (rNN k : ℝ≥0∞) := fun k ↦ by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_eq_coe_nnreal (by norm_num), ENNReal.coe_le_coe]
      change (2 : ℝ) ≤ (rNN k : ℝ); rw [hrNN_coe k]
      exact (le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) (hinvR_pos k)).2 (hinvR_le_half k)
    have hrNN_gt1 : ∀ k, 1 < (rNN k : ℝ≥0∞) := fun k ↦ lt_of_lt_of_le (by norm_num) (hrNN_ge2 k)
    have hrNN_le_q : ∀ k, (rNN k : ℝ≥0∞) ≤ q := fun k ↦ by
      rw [← ENNReal.ofReal_toReal hq_top, ENNReal.ofReal_eq_coe_nnreal (by linarith),
        ENNReal.coe_le_coe]
      change (rNN k : ℝ) ≤ q₀; rw [hrNN_coe k]
      exact (inv_le_comm₀ (hinvR_pos k) (by linarith)).2 (le_max_left _ _)
    have hstep : ∀ k : ℕ,
        let _ : Fact (1 ≤ (rNN k : ℝ≥0∞)) := Fact.mk (hrNN_gt1 k).le
        IsInteriorWkp Ω (rNN k : ℝ≥0∞) 2 (W1p.value u) := by
      intro k
      induction k with
      | zero =>
        let _ : Fact (1 ≤ (rNN 0 : ℝ≥0∞)) := Fact.mk (hrNN_gt1 0).le
        have hr0 : (rNN 0 : ℝ≥0∞) = 2 := by
          have hinv0 : invR 0 = 2⁻¹ := by
            simp only [invR, Nat.cast_zero, zero_div, sub_zero]
            exact max_eq_right (inv_anti₀ (by norm_num) hq₀_gt2.le)
          rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_eq_coe_nnreal (by norm_num),
            ENNReal.coe_inj]
          ext; change (rNN 0 : ℝ) = 2; rw [hrNN_coe 0, hinv0, inv_inv]
        exact isInteriorWkp_congr_exponent hr0.symm hu2
      | succ k ih =>
        let _ : Fact (1 ≤ (rNN k : ℝ≥0∞)) := Fact.mk (hrNN_gt1 k).le
        let _ : Fact (1 ≤ (rNN (k + 1) : ℝ≥0∞)) := Fact.mk (hrNN_gt1 (k + 1)).le
        have hle : rNN k ≤ rNN (k + 1) := by
          change (rNN k : ℝ) ≤ (rNN (k + 1) : ℝ)
          rw [hrNN_coe k, hrNN_coe (k + 1)]
          refine inv_anti₀ (hinvR_pos (k + 1)) (max_le_max_left _ ?_)
          have : (k : ℝ) / (2 * (n : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
            gcongr; omega
          linarith
        have hgap : ((rNN k : ℝ))⁻¹ - ((rNN (k + 1) : ℝ))⁻¹ < (n : ℝ)⁻¹ := by
          rw [hrNN_coe k, hrNN_coe (k + 1), inv_inv, inv_inv]
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
          have h1 : invR k - invR (k + 1) ≤ (2 * (n : ℝ))⁻¹ := by
            dsimp only [invR]
            have hdiff : (2⁻¹ - (k : ℝ) / (2 * (n : ℝ))) -
                (2⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) = (2 * (n : ℝ))⁻¹ := by
              push_cast; field_simp [hn0]; ring
            rcases max_cases q₀⁻¹ (2⁻¹ - (k : ℝ) / (2 * (n : ℝ))) with ⟨hL, _⟩ | ⟨hL, _⟩
            · rw [hL]
              have hge := le_max_left q₀⁻¹ (2⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
              have : (0 : ℝ) ≤ (2 * (n : ℝ))⁻¹ := by positivity
              linarith
            · rw [hL]
              have hge := le_max_right q₀⁻¹ (2⁻¹ - ((k + 1 : ℕ) : ℝ) / (2 * (n : ℝ)))
              linarith
          have hlt : (2 * (n : ℝ))⁻¹ < (n : ℝ)⁻¹ :=
            (inv_lt_inv₀ (by positivity) hn_pos).2 (by linarith)
          linarith
        exact isInteriorWkp_two_step (hrNN_gt1 k) (hrNN_gt1 (k + 1)) (hrNN_ge2 k) hle hgap
          hlam hA hb hc (isInteriorWkp_zero_mono_exponent (hrNN_le_q (k + 1)) hfq) hu ih
    let _ : Fact (1 ≤ (rNN (2 * n) : ℝ≥0∞)) := Fact.mk (hrNN_gt1 (2 * n)).le
    have hrN : (rNN (2 * n) : ℝ≥0∞) = q := by
      have hinvN : invR (2 * n) = q₀⁻¹ := by
        dsimp only [invR]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        have hdiv : ((2 * n : ℕ) : ℝ) / (2 * (n : ℝ)) = 1 := by push_cast; field_simp [hn0]
        rw [hdiv]; have h2 : 0 < q₀⁻¹ := inv_pos.2 (by linarith); exact max_eq_left (by linarith)
      rw [← ENNReal.ofReal_toReal hq_top, ENNReal.ofReal_eq_coe_nnreal (by linarith),
        ENNReal.coe_inj]
      ext; change (rNN (2 * n) : ℝ) = q₀; rw [hrNN_coe (2 * n), hinvN, inv_inv]
    exact isInteriorWkp_congr_exponent hrN (hstep (2 * n))

end InteriorW2q

/-! ### Higher-order interior `H^{k+2}_{loc}(Ω)` regularity -/

section HigherOrder

private lemma hasWeakLineDerivOn_mul_succ {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ⊤ (k + 1))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 (k + 1))
    (ih : ∀ (g' : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ⊤ k)
        (u' : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k),
      ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k,
        (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun x ↦ Wkp.value k g' x * Wkp.value k u' x)
    (hprod_mem : MemLp (fun x ↦ Wkp.value (k + 1) g x * Wkp.value (k + 1) u x) 2
      (volume.restrict (Ω : Set _)))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ d : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k,
      HasWeakLineDerivOn volume Ω (fun x ↦ Wkp.value (k + 1) g x * Wkp.value (k + 1) u x)
        (Wkp.value k d) v := by
  obtain ⟨dg, hdg⟩ := Wkp.exists_hasWeakLineDerivOn_value k g v
  obtain ⟨du, hdu⟩ := Wkp.exists_hasWeakLineDerivOn_value k u v
  obtain ⟨p₁, hp₁⟩ := ih (Wkp.lowerOrder k g) du
  obtain ⟨p₂, hp₂⟩ := ih dg (Wkp.lowerOrder k u)
  refine ⟨p₁ + p₂, ?_⟩
  have hp_ae : (Wkp.value k (p₁ + p₂) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ Wkp.value (k + 1) g x * Wkp.value k du x +
          Wkp.value k dg x * Wkp.value (k + 1) u x := by
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add (Wkp.value k p₁) (Wkp.value k p₂), hp₁, hp₂] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Wkp.value_succ, Wkp.value_succ]
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    locallyIntegrableOn_of_memLp_two hprod_mem, Lp.locallyIntegrableOn _ one_le_two, fun φ ↦ ?_⟩
  let u₁' : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 1 :=
    lowerOrderLe (Nat.succ_le_succ (Nat.zero_le k)) u
  let u₁ : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 := Wkp.firstOrderL 0 u₁'
  have hu₁_val : W1p.value u₁ = Wkp.value (k + 1) u := by
    dsimp only [u₁]; rw [Wkp.firstOrderL_apply, Wkp.value_firstOrder, value_lowerOrderLe]
  have hdu_grad : (Wkp.value k du : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ⟪W1p.gradient u₁ x, v⟫_ℝ :=
    hdu.ae_eq ((((W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn v).congr_ae
      (by rw [hu₁_val])).congr_ae_deriv
        (Filter.Eventually.of_forall fun x ↦ by simp [real_inner_comm]))
  obtain ⟨useq, fseq, hf_cd, huf, htend⟩ :=
    Wkp.exists_contDiffOn_approximation (mu := volume) (Omega := Ω)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) 1 u₁'
  let wseq : ℕ → W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 :=
    fun j ↦ Wkp.firstOrderL 0 (useq j)
  have hwtend : Tendsto wseq atTop (nhds u₁) :=
    ((Wkp.firstOrderL 0).continuous.tendsto u₁').comp htend
  have hwseq_val : ∀ j : ℕ, (W1p.value (wseq j) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fseq j := fun j ↦ by
    dsimp only [wseq]; rw [Wkp.firstOrderL_apply, Wkp.value_firstOrder]; exact huf j
  have hg_mem : MemLp (Wkp.value (k + 1) g) ⊤ (volume.restrict (Ω : Set _)) := Lp.memLp _
  have hdg_mem : MemLp (Wkp.value k dg) ⊤ (volume.restrict (Ω : Set _)) := Lp.memLp _
  have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin n) → ℝ) 2 (volume.restrict (Ω : Set _)) :=
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hdφ_mem : MemLp (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v) 2
      (volume.restrict (Ω : Set _)) :=
    (((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).continuous.memLp_of_hasCompactSupport
      (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).hasCompactSupport).restrict _).ae_eq
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hmem1 : MemLp (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v *
      Wkp.value (k + 1) g x) 2 (volume.restrict (Ω : Set _)) :=
    (memLp_mul_of_top_two hg_mem hdφ_mem).ae_eq (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hsc : MemLp (fun x ↦ φ x * Wkp.value (k + 1) g x) 2 (volume.restrict (Ω : Set _)) :=
    (memLp_mul_of_top_two hg_mem hφ_mem).ae_eq (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hmem2 : MemLp (fun x ↦ (φ x * Wkp.value (k + 1) g x) • v) 2
      (volume.restrict (Ω : Set _)) :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).comp_memLp' hsc
  have hmem3 : MemLp (fun x ↦ φ x * Wkp.value k dg x) 2 (volume.restrict (Ω : Set _)) :=
    (memLp_mul_of_top_two hdg_mem hφ_mem).ae_eq (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have h_app_eq : ∀ j : ℕ,
      ∫ x in (Ω : Set _), lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v *
          (Wkp.value (k + 1) g x * W1p.value (wseq j) x) ∂volume +
        ∫ x in (Ω : Set _), φ x *
          (Wkp.value (k + 1) g x * ⟪W1p.gradient (wseq j) x, v⟫_ℝ) ∂volume =
      -∫ x in (Ω : Set _), φ x * (Wkp.value k dg x * W1p.value (wseq j) x) ∂volume := fun j ↦ by
    obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn (hf_cd j) φ
    have hibp := hdg.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hψ_val : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ fseq j x * φ x := hψ
    have hψ_deriv : ∀ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x v =
        fseq j x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v +
          fderiv ℝ (fseq j) x v * φ x := fun x ↦ by
      rw [hψ_val]
      exact TestFunction.lineDeriv_fun_smul_of_differentiableOn
        ((hf_cd j).differentiableOn (by simp)) φ x v
    have hgrad_fj : (fun x ↦ fderiv ℝ (fseq j) x v)
        =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ⟪W1p.gradient (wseq j) x, v⟫_ℝ := by
      have hf_diff : ∀ x ∈ (Ω : Set _), DifferentiableAt ℝ (fseq j) x := fun x hx ↦
        ((hf_cd j).differentiableOn (by simp) x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
      have hf_loc : LocallyIntegrableOn (fderiv ℝ (fseq j)) (Ω : Set _) volume :=
        (((hf_cd j).of_le (by simp)).continuousOn_fderiv_of_isOpen Ω.isOpen
          le_rfl).locallyIntegrableOn Ω.isOpen.measurableSet
      filter_upwards [((W1p.hasWeakFDerivOn (wseq j)).congr_ae (hwseq_val j)).ae_eq_fderiv
        hf_loc hf_diff] with x hx
      simpa [real_inner_comm] using congrArg (fun T : _ →L[ℝ] ℝ ↦ T v) hx.symm
    have hL_tot : ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x v •
          Wkp.value (k + 1) g x ∂volume =
        ∫ x in (Ω : Set _), (lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v *
            (Wkp.value (k + 1) g x * W1p.value (wseq j) x) +
          φ x * (Wkp.value (k + 1) g x * ⟪W1p.gradient (wseq j) x, v⟫_ℝ)) ∂volume := by
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
        (w := fun x ↦ Wkp.value (k + 1) g x) ψ v]
      refine integral_congr_ae ?_
      filter_upwards [hwseq_val j, hgrad_fj] with x h1 h2
      rw [hψ_deriv x, smul_eq_mul, ← h1, h2]; ring
    have hR_tot : ∫ x, (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x • Wkp.value k dg x ∂volume =
        ∫ x in (Ω : Set _), φ x * (Wkp.value k dg x * W1p.value (wseq j) x) ∂volume := by
      rw [← setIntegral_smul_eq_integral_smul (μ := volume) (w := fun x ↦ Wkp.value k dg x) ψ]
      refine integral_congr_ae ?_
      filter_upwards [hwseq_val j] with x h1
      rw [hψ_val, smul_eq_mul]; dsimp only; rw [← h1]; ring
    have hI1 : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v *
        (Wkp.value (k + 1) g x * W1p.value (wseq j) x)) (volume.restrict (Ω : Set _)) :=
      (hmem1.integrable_mul (Lp.memLp (W1p.value (wseq j)))).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, mul_assoc])
    have hI2 : Integrable (fun x ↦ φ x * (Wkp.value (k + 1) g x * ⟪W1p.gradient (wseq j) x, v⟫_ℝ))
        (volume.restrict (Ω : Set _)) :=
      (hsc.integrable_mul ((Lp.memLp (W1p.gradient (wseq j))).inner_const v)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, mul_assoc])
    rw [hL_tot, integral_add hI1 hI2, hR_tot] at hibp
    exact hibp
  let ΦL : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 →L[ℝ] ℝ :=
    ((innerSL ℝ (hmem1.toLp _)).comp W1p.valueL) + ((innerSL ℝ (hmem2.toLp _)).comp W1p.gradientL)
  let ΦR : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 →L[ℝ] ℝ :=
    -((innerSL ℝ (hmem3.toLp _)).comp W1p.valueL)
  have hΦL : ∀ w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      ΦL w = ∫ x in (Ω : Set _), lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v *
          (Wkp.value (k + 1) g x * W1p.value w x) ∂volume +
        ∫ x in (Ω : Set _), φ x * (Wkp.value (k + 1) g x * ⟪W1p.gradient w x, v⟫_ℝ) ∂volume :=
    fun w ↦ by
      simp only [ΦL, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        W1p.valueL_apply, W1p.gradientL_apply, L2.inner_def]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [hmem1.coeFn_toLp] with x hx
        simp only [hx, RCLike.inner_apply, conj_trivial]; ring
      · refine integral_congr_ae ?_
        filter_upwards [hmem2.coeFn_toLp] with x hx
        rw [hx, real_inner_comm, inner_smul_right]; ring
  have hΦR : ∀ w : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      ΦR w = -∫ x in (Ω : Set _), φ x * (Wkp.value k dg x * W1p.value w x) ∂volume := fun w ↦ by
    simp only [ΦR, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.valueL_apply, L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hmem3.coeFn_toLp] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial]; ring
  have h_lim : ΦL u₁ = ΦR u₁ := tendsto_nhds_unique ((ΦL.continuous.tendsto u₁).comp hwtend)
    (((ΦR.continuous.tendsto u₁).comp hwtend).congr fun j ↦ by
      dsimp only [Function.comp_apply]; rw [hΦL (wseq j), hΦR (wseq j), h_app_eq j])
  rw [hΦL u₁, hΦR u₁] at h_lim
  have hLHS_set : ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v •
      (Wkp.value (k + 1) g x * Wkp.value (k + 1) u x) ∂volume =
      ∫ x in (Ω : Set _), lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x v *
        (Wkp.value (k + 1) g x * W1p.value u₁ x) ∂volume := by
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
      (w := fun x ↦ Wkp.value (k + 1) g x * Wkp.value (k + 1) u x) φ v]
    simp only [smul_eq_mul, hu₁_val]
  have hRHS_set : -∫ x, φ x • Wkp.value k (p₁ + p₂) x ∂volume =
      -(∫ x in (Ω : Set _), φ x * (Wkp.value (k + 1) g x * ⟪W1p.gradient u₁ x, v⟫_ℝ) ∂volume +
        ∫ x in (Ω : Set _), φ x * (Wkp.value k dg x * W1p.value u₁ x) ∂volume) := by
    rw [← setIntegral_smul_eq_integral_smul (μ := volume) (w := fun x ↦ Wkp.value k (p₁ + p₂) x) φ]
    have hint_a : Integrable (fun x ↦ φ x * (Wkp.value (k + 1) g x * ⟪W1p.gradient u₁ x, v⟫_ℝ))
        (volume.restrict (Ω : Set _)) :=
      (hsc.integrable_mul ((Lp.memLp (W1p.gradient u₁)).inner_const v)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, mul_assoc])
    have hint_b : Integrable (fun x ↦ φ x * (Wkp.value k dg x * W1p.value u₁ x))
        (volume.restrict (Ω : Set _)) :=
      (hmem3.integrable_mul (Lp.memLp (W1p.value u₁))).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, mul_assoc])
    congr 1; rw [← integral_add hint_a hint_b]
    refine integral_congr_ae ?_
    filter_upwards [hp_ae, hdu_grad] with x hpx hdux
    rw [smul_eq_mul, hpx, hdux, hu₁_val]; ring
  rw [hLHS_set, hRHS_set]; linarith

/-- **`W^{k,∞}(Ω)` acts as a pointwise multiplier on `W^{k,2}(Ω)`.** For any `Ω ⊆ ℝⁿ`,
`k : ℕ`, `g ∈ W^{k,∞}(Ω)`, and `u ∈ W^{k,2}(Ω)`, there exists `w ∈ W^{k,2}(Ω)` whose value
agrees `volume`-almost everywhere on `Ω` with `x ↦ g(x) u(x)`. -/
theorem exists_wkp2_mul_of_mem_wkpInfty {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ⊤ k)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k) :
    ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2 k,
      (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ Wkp.value k g x * Wkp.value k u x := by
  induction k with
  | zero =>
    have hmem : MemLp (fun x ↦ Wkp.value 0 g x * Wkp.value 0 u x) 2
        (volume.restrict (Ω : Set _)) := by
      rw [Wkp.value_zero, Wkp.value_zero]; exact memLp_mul_of_top_two (Lp.memLp g) (Lp.memLp u)
    refine ⟨hmem.toLp _, ?_⟩
    rw [Wkp.value_zero]; exact hmem.coeFn_toLp
  | succ k ih =>
    obtain ⟨w₀, hw₀⟩ := ih (Wkp.lowerOrder k g) (Wkp.lowerOrder k u)
    have hprod_mem : MemLp (fun x ↦ Wkp.value (k + 1) g x * Wkp.value (k + 1) u x) 2
        (volume.restrict (Ω : Set _)) := by
      refine (Lp.memLp (Wkp.value k w₀)).ae_eq ?_
      filter_upwards [hw₀] with x hx; rw [hx, Wkp.value_succ, Wkp.value_succ]
    choose d hd using hasWeakLineDerivOn_mul_succ Ω k g u ih hprod_mem
    exact Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn k hprod_mem d hd

/-- **Higher-order interior `H^{k+2}_{loc}(Ω)` regularity (principal-part equation).**
If `A` is constant and uniformly elliptic, `g ∈ W^{k,2}_{loc}(Ω)`, and `u ∈ H¹(Ω)` solves
`∫_Ω ⟨∇φ, A ∇u⟩ = ∫_Ω g φ` for every test function `φ ∈ 𝓓(Ω, ℝ)`, then `u ∈ W^{k+2,2}_{loc}(Ω)`.
-/
theorem isInteriorWkp_succ_of_weakDiv {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    (k : ℕ) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsInteriorWkp Ω 2 k g)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x * φ x ∂volume) :
    IsInteriorWkp Ω 2 (k + 2) (W1p.value u) := by
  intro V hVΩ hVc hVcl
  obtain ⟨W, hVW₀, hWΩ, hWΩ₀, hWc⟩ := exists_precompact_between hVc hVcl
  obtain ⟨F, hFg⟩ := hg W hWΩ hWc hWΩ₀
  have hcoeff : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦ energyIntegrand A 0 0) ⊤
      (volume.restrict (W : Set _)) := memLp_top_const (energyIntegrand A 0 0)
  have huW : ∀ v : W1p0 volume W 2,
      energyFormH1 (fun _ ↦ A) 0 0 (W1p.restrictL hWΩ u) (v : W1p volume W 2) =
        ∫ x in (W : Set _), Wkp.value k F x * W1p.value (v : W1p volume W 2) x ∂volume := by
    have hfW2 : MemLp g 2 (volume.restrict (W : Set _)) := (Lp.memLp (Wkp.value k F)).ae_eq hFg
    intro v
    rw [forall_energyFormH1_restrictL_eq_setIntegral hWΩ hcoeff hu hfW2 v]
    refine integral_congr_ae ?_; filter_upwards [hFg] with x hx; rw [hx]
  obtain ⟨U, hU⟩ := UniformlyEllipticOn.exists_value_eq_value_restrictL hlam hA
    contDiffOn_const contDiffOn_const k huW hVc hVW₀
  refine ⟨U, ?_⟩
  rw [hU, W1p.restrictL_restrictL]
  exact W1p.value_restrictL_ae hVΩ u

private lemma memLp_toLp2_wkpInfty {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    (b : Fin n → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ⊤ k) :
    MemLp (fun x ↦ WithLp.toLp 2 (fun i ↦ Wkp.value k (b i) x)) ⊤
      (volume.restrict (Ω : Set _)) := by
  have hcoord : ∀ i : Fin n, MemLp (fun x ↦ Wkp.value k (b i) x •
      EuclideanSpace.single i (1 : ℝ)) ⊤ (volume.restrict (Ω : Set _)) := fun i ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp_memLp'
      (Lp.memLp (Wkp.value k (b i)))
  have hsum : ∀ s : Finset (Fin n), MemLp (fun x ↦ ∑ i ∈ s, Wkp.value k (b i) x •
      EuclideanSpace.single i (1 : ℝ)) ⊤ (volume.restrict (Ω : Set _)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, Wkp.value k (b i) x •
          EuclideanSpace.single i (1 : ℝ)) = fun x ↦ Wkp.value k (b a) x •
          EuclideanSpace.single a (1 : ℝ) + ∑ i ∈ s, Wkp.value k (b i) x •
          EuclideanSpace.single i (1 : ℝ) := by ext x; simp [Finset.sum_insert ha]
      rw [heq]; exact (hcoord a).add ih
  refine (hsum Finset.univ).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
  ext j; simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]

private lemma lowerOrder_principal_weakDiv {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {A : Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (b : Fin n → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ⊤ k)
    (c : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ⊤ k)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsInteriorWkp Ω 2 k f)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A) (fun x ↦ WithLp.toLp 2 (fun i ↦ Wkp.value k (b i) x))
          (Wkp.value k c) u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set _), f x * φ x ∂volume) :
    ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set _), (f x - (∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) -
          Wkp.value k c x * W1p.value u x) * φ x ∂volume := fun φ ↦ by
  let bVal : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ Wkp.value k (b i) x)
  have hb_mem : MemLp bVal ⊤ (volume.restrict (Ω : Set _)) := memLp_toLp2_wkpInfty b
  have hc_mem : MemLp (Wkp.value k c) ⊤ (volume.restrict (Ω : Set _)) := Lp.memLp _
  have hdot_eq : (fun x ↦ ∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) =
      fun x ↦ ⟪bVal x, W1p.gradient u x⟫_ℝ := by
    ext x; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [bVal, RCLike.inner_apply, conj_trivial, mul_comm]
  have hsplit := energyFormH1_split_principal (A := A) hb_mem hc_mem u
    (W1p.ofTestFunctionₗ volume Ω 2 φ)
  rw [hu φ] at hsplit
  have hlow : energyFormH1 0 bVal (Wkp.value k c) u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in (Ω : Set _), ((∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) +
        Wkp.value k c x * W1p.value u x) * φ x ∂volume := by
    rw [energyFormH1_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hφ
    simp only [energyIntegrand_apply, jetField_apply, Pi.zero_apply, matrixBilinearForm_apply,
      Matrix.zero_mulVec, dotProduct_zero, zero_add, driftForm_apply, massForm_apply, hφ]
    rw [← congrFun hdot_eq x]; ring
  have hint_low : Integrable (fun x ↦ ((∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) +
      Wkp.value k c x * W1p.value u x) * φ x) (volume.restrict (Ω : Set _)) := by
    have hm_b : MemLp (fun x ↦ ∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) 2
        (volume.restrict (Ω : Set _)) := by
      rw [hdot_eq]; exact memLp_inner_of_top_two hb_mem (Lp.memLp (W1p.gradient u))
    exact (hm_b.add (memLp_mul_of_top_two hc_mem (Lp.memLp (W1p.value u)))).integrable_mul
      ((φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).restrict _)
  have hint_f : Integrable (fun x ↦ f x * φ x) (volume.restrict (Ω : Set _)) := by
    refine integrable_mul_testFunction_restrict ?_ φ
    rw [locallyIntegrableOn_iff_forall_isCompact_closure]
    exact fun V hVc hVcl ↦ locallyIntegrableOn_of_memLp_two ((isInteriorWkp_zero_iff_forall_memLp.1
      (isInteriorWkp_mono_order (Nat.zero_le k) hf)) V (subset_closure.trans hVcl) hVc hVcl)
  have hsub_int : ∫ x in (Ω : Set _), (f x - (∑ i : Fin n, Wkp.value k (b i) x *
        W1p.gradient u x i) - Wkp.value k c x * W1p.value u x) * φ x ∂volume =
      ∫ x in (Ω : Set _), f x * φ x ∂volume -
        ∫ x in (Ω : Set _), ((∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) +
          Wkp.value k c x * W1p.value u x) * φ x ∂volume := by
    rw [← integral_sub hint_f hint_low]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  linarith

/-- **Full interior `H^{k+2}_{loc}(Ω)` bootstrap with `W^{k,∞}(Ω)` lower-order coefficients.**
If `A` is constant and uniformly elliptic, `b : Fin n → W^{k,∞}(Ω)`, `c ∈ W^{k,∞}(Ω)`,
`f ∈ W^{k,2}_{loc}(Ω)`, and `u ∈ H¹(Ω)` solves the weak divergence-form PDE with `(A, b, c, f)`,
then `u ∈ W^{k+2,2}_{loc}(Ω)`. -/
theorem isInteriorWkp_of_weakDiv_lowerOrder {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec A ξ))
    (k : ℕ)
    (b : Fin n → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ⊤ k)
    (c : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω ⊤ k)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsInteriorWkp Ω 2 k f)
    {u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ A)
          (fun x ↦ WithLp.toLp 2 (fun i ↦ Wkp.value k (b i) x))
          (Wkp.value k c) u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), f x * φ x ∂volume) :
    IsInteriorWkp Ω 2 (k + 2) (W1p.value u) := by
  let bVal : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ Wkp.value k (b i) x)
  let cVal : EuclideanSpace ℝ (Fin n) → ℝ := Wkp.value k c
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ f x - (∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) - cVal x * W1p.value u x
  have hb_mem : MemLp bVal ⊤ (volume.restrict (Ω : Set _)) := memLp_toLp2_wkpInfty b
  have hc_mem : MemLp cVal ⊤ (volume.restrict (Ω : Set _)) := Lp.memLp _
  have hdot_eq : (fun x ↦ ∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) =
      fun x ↦ ⟪bVal x, W1p.gradient u x⟫_ℝ := by
    ext x; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [bVal, RCLike.inner_apply, conj_trivial, mul_comm]
  have hu_prin := lowerOrder_principal_weakDiv b c hf hu
  have hstep : ∀ j : ℕ, j ≤ k → IsInteriorWkp Ω 2 (j + 2) (W1p.value u) := fun j ↦ by
    induction j with
    | zero =>
      intro _
      have hg0 : IsInteriorWkp Ω 2 0 g := by
        rw [isInteriorWkp_zero_iff_forall_memLp]
        intro V hVΩ hVc hVcl
        have hf0 := (isInteriorWkp_zero_iff_forall_memLp.1
          (isInteriorWkp_mono_order (Nat.zero_le k) hf)) V hVΩ hVc hVcl
        have hle := restrict_volume_le hVΩ
        have hguV : MemLp (fun x ↦ ∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i) 2
            (volume.restrict (V : Set _)) := by
          rw [hdot_eq]; exact memLp_inner_of_top_two (hb_mem.mono_measure hle)
            ((Lp.memLp (W1p.gradient u)).mono_measure hle)
        exact (hf0.sub hguV).sub (memLp_mul_of_top_two (hc_mem.mono_measure hle)
          ((Lp.memLp (W1p.value u)).mono_measure hle))
      exact isInteriorWkp_succ_of_weakDiv hlam hA 0 hg0 hu_prin
    | succ j ih =>
      intro hj
      have huj := ih (Nat.le_of_succ_le hj)
      have hg_succ : IsInteriorWkp Ω 2 (j + 1) g := by
        intro V hVΩ hVc hVcl
        obtain ⟨fV, hfV⟩ := (isInteriorWkp_mono_order hj hf) V hVΩ hVc hVcl
        obtain ⟨uV, huV⟩ := huj V hVΩ hVc hVcl
        let _ : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
        let cV := Wkp.restrictL hVΩ (j + 1) (lowerOrderLe hj c)
        have hcV : (Wkp.value (j + 1) cV : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (V : Set _)] cVal := by
          have h := Wkp.value_restrictL_ae hVΩ (j + 1) (lowerOrderLe hj c)
          rwa [value_lowerOrderLe] at h
        let bV : Fin n → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V ⊤ (j + 1) :=
          fun i ↦ Wkp.restrictL hVΩ (j + 1) (lowerOrderLe hj (b i))
        have hbV : ∀ i : Fin n, (Wkp.value (j + 1) (bV i) : EuclideanSpace ℝ (Fin n) → ℝ)
            =ᵐ[volume.restrict (V : Set _)] fun x ↦ Wkp.value k (b i) x := fun i ↦ by
          have h := Wkp.value_restrictL_ae hVΩ (j + 1) (lowerOrderLe hj (b i))
          rwa [value_lowerOrderLe] at h
        obtain ⟨cuV, hcuV⟩ := exists_wkp2_mul_of_mem_wkpInfty V (j + 1) cV
          (Wkp.lowerOrder (j + 1) uV)
        let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
        have hdu_exists : ∀ i : Fin n,
            ∃ du : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) V 2 (j + 1),
              (Wkp.value (j + 1) du : EuclideanSpace ℝ (Fin n) → ℝ)
                =ᵐ[volume.restrict (V : Set _)] fun x ↦ W1p.gradient u x i := fun i ↦ by
          obtain ⟨du, hdu⟩ := Wkp.exists_hasWeakLineDerivOn_value (j + 1) uV (e i)
          have hweak_u : HasWeakLineDerivOn volume V (Wkp.value (j + 2) uV)
              (fun x ↦ ⟪W1p.gradient u x, e i⟫_ℝ) (e i) := by
            have h1 := ((W1p.hasWeakFDerivOn (W1p.restrictL hVΩ u)).hasWeakLineDerivOn
              (e i)).congr_ae ((W1p.value_restrictL_ae hVΩ u).trans huV.symm)
            refine h1.congr_ae_deriv ?_
            filter_upwards [W1p.gradient_restrictL_ae hVΩ u] with x hx
            rw [innerSL_apply_apply, hx, real_inner_comm]
          exact ⟨du, (hdu.ae_eq hweak_u).trans (Filter.Eventually.of_forall fun _ ↦ by
            simp [e, EuclideanSpace.inner_single_right])⟩
        choose du hdu using hdu_exists
        choose buV hbuV using fun i : Fin n ↦
          exists_wkp2_mul_of_mem_wkpInfty V (j + 1) (bV i) (du i)
        refine ⟨fV - (∑ i : Fin n, buV i) - cuV, ?_⟩
        rw [value_sub_eq, value_sub_eq]
        filter_upwards [
          Lp.coeFn_sub (Wkp.value (j + 1) fV - Wkp.value (j + 1) (∑ i : Fin n, buV i))
            (Wkp.value (j + 1) cuV),
          Lp.coeFn_sub (Wkp.value (j + 1) fV) (Wkp.value (j + 1) (∑ i : Fin n, buV i)),
          Wkp.value_finsetSum_ae (j + 1) Finset.univ buV,
          ae_all_iff.2 hbuV, ae_all_iff.2 hbV, ae_all_iff.2 hdu, hfV, hcuV, hcV, huV]
          with x hs1 hs2 hsum hbu hxbi hxdu hfx hcu hcx hux
        rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsum, hfx, hcu, hcx, ← Wkp.value_succ, hux]
        have hsum_eq : ∑ i : Fin n, Wkp.value (j + 1) (buV i) x =
            ∑ i : Fin n, Wkp.value k (b i) x * W1p.gradient u x i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hbu i, hxbi i, hxdu i]
        rw [hsum_eq]
      exact isInteriorWkp_succ_of_weakDiv hlam hA (j + 1) hg_succ hu_prin
  exact hstep k le_rfl

end HigherOrder

/-! ### Non-degenerate witness on the unit ball -/

section Witness

/-- Explicit non-degenerate witness on the Euclidean unit ball `B(0, 1) ⊆ ℝⁿ` (`0 < n`):
`u(x) = (1 / 2) ‖x‖²` solves `-Δ u = -n` weakly in `H¹(B(0, 1))`, lies in
`W^{2,q}_{loc}(B(0, 1))` for every `1 ≤ q < ∞`, and lies in `W^{k+2,2}_{loc}(B(0, 1))` for
every `k : ℕ`. -/
theorem exists_isInteriorWkp_halfNormSq_unitBall {n : ℕ} (hn : 0 < n)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.ball 0 1, isOpen_ball⟩
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2,
      (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
            (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
        (∀ φ : 𝓓(Ω, ℝ),
          energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u
              (W1p.ofTestFunctionₗ volume Ω 2 φ) =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (-(n : ℝ)) * φ x ∂volume) ∧
        IsInteriorWkp Ω q 2 (W1p.value u) ∧
        ∀ k : ℕ, IsInteriorWkp Ω 2 (k + 2) (W1p.value u) := by
  intro Ω
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hu₀_cd : ContDiff ℝ ∞ u₀ := by
    rw [show u₀ = fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ from
      funext fun x ↦ by rw [real_inner_self_eq_norm_sq]]
    exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) (u := u₀) isOpen_univ
    (hu₀_cd.of_le (by simp)).contDiffOn (isCompact_closedBall 0 1)
    ball_subset_closedBall (subset_univ _)
  have hu_pde : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (-(n : ℝ)) * φ x ∂volume := fun φ ↦ by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have h1 : ∫ x in (Ω : Set _), matrixBilinearForm (1 : Matrix (Fin n) (Fin n) ℝ)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient u x) ∂volume =
        ∫ x, matrixBilinearForm (1 : Matrix (Fin n) (Fin n) ℝ)
          (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) (∇ u₀ x) ∂volume := by
      rw [show ∫ x in (Ω : Set _), matrixBilinearForm (1 : Matrix (Fin n) (Fin n) ℝ)
          (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient u x) ∂volume =
          ∫ x in (Ω : Set _), matrixBilinearForm (1 : Matrix (Fin n) (Fin n) ℝ)
            (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) (∇ u₀ x) ∂volume from by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hu_grad] with x hφx hux
        rw [W1p.gradient_ofTestFunctionₗ, hφx, hux]]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      rw [gradient_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), map_zero, zero_apply]
    rw [h1, (hu₀_cd.of_le (by simp)).contDiffOn
      |>.integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient
        (A := 1) (Omega := Ω) φ]
    have hset := setIntegral_smul_eq_integral_smul (μ := volume)
      (w := fun x ↦ divMatrixGradient (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) u₀ x) φ
    simp only [smul_eq_mul] at hset
    have hdiv : ∀ x ∈ (Ω : Set _),
        divMatrixGradient (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) u₀ x = (n : ℝ) :=
      fun x hx ↦ by
        rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply ((hu₀_cd.of_le (by simp)).contDiffOn) hx]
        have hnd := nonDivergenceOp_one_zero_zero_half_norm_sq n x
        rw [nonDivergenceOp_apply] at hnd
        simp only [Pi.zero_apply, ContinuousLinearMap.map_zero, zero_mul, add_zero,
          Matrix.one_apply, ite_mul, one_mul] at hnd ⊢
        have he_sum : ∑ j : Fin n, ∑ i : Fin n, (if j = i then
              fderiv ℝ (fun y ↦ fderiv ℝ u₀ y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
                (EuclideanSpace.basisFun (Fin n) ℝ j) else 0) =
            ∑ i : Fin n, ∑ j : Fin n, (if i = j then fderiv ℝ (fderiv ℝ u₀) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · subst hij
            have hd : DifferentiableAt ℝ (fderiv ℝ u₀) x :=
              (hu₀_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable one_ne_zero x
            simp [EuclideanSpace.basisFun_apply, fderiv_clm_apply hd (differentiableAt_const _)]
          · simp [hij, Ne.symm hij]
        rw [he_sum]; simpa [u₀] using hnd
    rw [← hset, ← integral_neg]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [hdiv x hx]; ring
  have hlam : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℝ) ξ) :=
    fun ξ ↦ by
      rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hf_const : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
      IsInteriorWkp Ω p 0 (fun _ : EuclideanSpace ℝ (Fin n) ↦ -(n : ℝ)) := fun p _ ↦ by
    rw [isInteriorWkp_zero_iff_forall_memLp]
    intro V _ hVc _
    let _ : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
      isFiniteMeasure_restrict_of_isCompact_closure hVc
    exact memLp_const (-(n : ℝ))
  have h2q : IsInteriorWkp Ω q 2 (W1p.value u) :=
    isInteriorWkp_two_of_weakDiv hn zero_lt_one hlam MemLp.zero MemLp.zero hq_top
      (hf_const 2) (hf_const q) hu_pde
  have hhk : ∀ k : ℕ, IsInteriorWkp Ω 2 (k + 2) (W1p.value u) := fun k ↦ by
    have hfk : IsInteriorWkp Ω 2 k (fun _ : EuclideanSpace ℝ (Fin n) ↦ -(n : ℝ)) := fun V _ hVc _ ↦
      Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := V) (p := 2) k
        isOpen_univ (contDiffOn_const : ContDiffOn ℝ k (fun _ ↦ -(n : ℝ)) Set.univ) hVc
        subset_closure (subset_univ _)
    exact isInteriorWkp_succ_of_weakDiv zero_lt_one hlam k hfk hu_pde
  exact ⟨u, hu_val, hu_pde, h2q, hhk⟩

end Witness

end EllipticRegularity
