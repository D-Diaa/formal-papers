module

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# Modulated Haar Measures and Canonical Normalizations on Local Multiplicative Groups

This module develops canonical normalizations of Haar measures on the multiplicative
group $F_v^\times$ of a local field $F_v$ as a modulated locally compact abelian group.

For a non-Archimedean local field $K$ with residue cardinality $q_K = \lvert \kappa_K \rvert$,
the normalized absolute value $\lvert \cdot \rvert_K : K^\times \to q_K^{\mathbb{Z}}$ promotes
$K^\times$ to a $q_K^{\mathbb{Z}}$-modulated group. For any multiplicative Haar measure $\mu$ on
$K^\times$, the canonical modulated measure
$$\mu_{\mathrm{can}} = \frac{\log q_K}{\mu(\mathcal{O}_K^\times)}\,\mu$$
gives the annulus $A_T = \{u \in K^\times : 1 \le \lvert u \rvert_K < T\}$ ($T > 1$) exact volume
$\lceil \log_{q_K} T \rceil \log q_K$, which satisfies
$$\log T \le \mu_{\mathrm{can}}(A_T) < \log T + \log q_K.$$

For an Archimedean local field ($\mathbb{R}$ or $\mathbb{C}$, and hence any infinite completion
$K_w$ of a number field $K$), the standard multiplicative Haar measure equals
$dx / \lvert x \rvert$ on $\mathbb{R}^\times$ and
$2\,d\mathrm{vol}_{\mathbb{C}}(z) / \lvert z \rvert^2$ on $\mathbb{C}^\times$ (matching Tate's
normalized modulus $\lvert z \rvert_{\mathbb{C}} = \lVert z \rVert^2$). Rescaling by $M_v^{-1}$
with $M_v = 2$ (real) and $M_v = 2\pi$ (complex) gives $\mu_{\mathrm{can}}(A_T) = \log T$ for
every $T > 1$.

## Main declarations

* `HeckeAnalytic.nonarchAnnulus`, `HeckeAnalytic.nonarchCanonicalMulHaar`:
  the annulus $A_T = \{u \in K^\times : 1 \le \lvert u \rvert_K < T\}$ and canonical modulated
  Haar measure $\mu_{\mathrm{can}} = (\log q_K / \mu(\mathcal{O}_K^\times))\,\mu$.
* `HeckeAnalytic.nonarchCanonicalMulHaar_eq_log_smul_localMulHaar`:
  $\mu_{\mathrm{can}}$ is independent of the choice of Haar measure $\mu$ and equals
  $(\log q_K) \cdot \mu_K^\times$.
* `HeckeAnalytic.nonarchCanonicalMulHaar_annulus_bounds`:
  exact shell count and bounds $\log T \le \mu_{\mathrm{can}}(A_T) < \log T + \log q_K$ for $T > 1$.
* `HeckeAnalytic.realMulHaar`, `HeckeAnalytic.realCanonicalMulHaar`,
  `HeckeAnalytic.complexSelfDualAddHaar`, `HeckeAnalytic.complexMulHaar`,
  `HeckeAnalytic.complexCanonicalMulHaar`:
  Archimedean multiplicative Haar measures, $M_v \in \{2, 2\pi\}$, and exact annulus volume
  $\mu_{\mathrm{can}}(A_T) = \log T$ for $T > 1$.
* `HeckeAnalytic.infinitePlaceUnitVolume`, `HeckeAnalytic.finitePlace_annulus_bounds`:
  number-field place specializations for finite and infinite places.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal Real

namespace HeckeAnalytic

/-! ### Non-Archimedean Modulated Haar Measure -/

section NonArchimedeanModulated

/-- The multiplicative annulus $A_T = \{u \in K^\times \mid 1 \le \lvert u \rvert_K < T\}$
in a non-Archimedean local field $K$. -/
def nonarchAnnulus (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (T : ℝ) : Set Kˣ :=
  {u : Kˣ | 1 ≤ (TauCeti.normalizedAbsoluteValue K u : ℝ) ∧
    (TauCeti.normalizedAbsoluteValue K u : ℝ) < T}

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Membership characterization for `nonarchAnnulus`. -/
@[simp, grind =]
theorem mem_nonarchAnnulus_iff {T : ℝ} {u : Kˣ} :
    u ∈ nonarchAnnulus K T ↔
      1 ≤ (TauCeti.normalizedAbsoluteValue K u : ℝ) ∧
        (TauCeti.normalizedAbsoluteValue K u : ℝ) < T :=
  Iff.rfl

private lemma one_lt_residueCard_real : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma log_residueCard_pos : 0 < Real.log (Nat.card 𝓀[K] : ℝ) :=
  Real.log_pos (one_lt_residueCard_real (K := K))

/-- A unit $u \in K^\times$ belongs to $A_T$ iff $-v_K(u) = m \in \mathbb{N}$ with
$q_K^m < T$. -/
theorem nonarchAnnulus_eq_biUnion_shells {T : ℝ} :
    nonarchAnnulus K T =
      ⋃ (m : ℕ) (_ : (Nat.card 𝓀[K] : ℝ) ^ m < T),
        {u : Kˣ | (TauCeti.normalizedValuation K u).toAdd = -(m : ℤ)} := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real (K := K)
  ext u
  simp only [mem_nonarchAnnulus_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  have habs : (TauCeti.normalizedAbsoluteValue K u : ℝ) =
      (Nat.card 𝓀[K] : ℝ) ^ (-(TauCeti.normalizedValuation K u).toAdd) := by
    rw [TauCeti.normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast]
  rw [habs]
  constructor
  · rintro ⟨h1, hT⟩
    have hnonneg : 0 ≤ -(TauCeti.normalizedValuation K u).toAdd := by
      have h1' : (Nat.card 𝓀[K] : ℝ) ^ (0 : ℤ) ≤
          (Nat.card 𝓀[K] : ℝ) ^ (-(TauCeti.normalizedValuation K u).toAdd) := by
        simpa using h1
      exact (zpow_le_zpow_iff_right₀ hq).mp h1'
    set m : ℕ := (-(TauCeti.normalizedValuation K u).toAdd).toNat
    have hm : (m : ℤ) = -(TauCeti.normalizedValuation K u).toAdd :=
      Int.toNat_of_nonneg hnonneg
    refine ⟨m, ?_, by linarith⟩
    rwa [← hm, zpow_natCast] at hT
  · rintro ⟨m, hmT, hval⟩
    rw [hval, neg_neg, zpow_natCast]
    exact ⟨one_le_pow₀ hq.le, hmT⟩

/-- Exact finite shell decomposition of $A_T$ for $T > 1$:
$A_T = \bigsqcup_{0 \le m < M} \{u \in K^\times : v_K(u) = -m\}$ with
$M = \lceil \log_{q_K} T \rceil$. -/
theorem nonarchAnnulus_eq_biUnion_range {T : ℝ} (hT : 1 < T) :
    nonarchAnnulus K T =
      ⋃ m ∈ Finset.range (Nat.ceil (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ))),
        {u : Kˣ | (TauCeti.normalizedValuation K u).toAdd = -(m : ℤ)} := by
  have hq : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real (K := K)
  have hlogq : 0 < Real.log (Nat.card 𝓀[K] : ℝ) := log_residueCard_pos (K := K)
  have hT_pos : 0 < T := zero_lt_one.trans hT
  rw [nonarchAnnulus_eq_biUnion_shells]
  ext u
  simp only [mem_iUnion, mem_ofPred_eq, Finset.mem_range, exists_prop]
  refine exists_congr fun m ↦ and_congr_left fun _ ↦ ?_
  rw [Nat.lt_ceil, lt_div_iff₀ hlogq, ← Real.log_pow,
    Real.log_lt_log_iff (pow_pos (zero_lt_one.trans hq) m) hT_pos]

/-- The canonical modulated Haar measure on $K^\times$ associated to a multiplicative Haar
measure $\mu$, given by $\mu_{\mathrm{can}} = \frac{\log q_K}{\mu(\mathcal{O}_K^\times)}\,\mu$. -/
noncomputable def nonarchCanonicalMulHaar [MeasurableSpace Kˣ] (μ : Measure Kˣ) : Measure Kˣ :=
  (ENNReal.ofReal (Real.log (Nat.card 𝓀[K] : ℝ)) /
    μ (TauCeti.unitFiltration K 0 : Set Kˣ)) • μ

/-- Definitional formula for `nonarchCanonicalMulHaar`. -/
theorem nonarchCanonicalMulHaar_def [MeasurableSpace Kˣ] (μ : Measure Kˣ) :
    nonarchCanonicalMulHaar (K := K) μ =
      (ENNReal.ofReal (Real.log (Nat.card 𝓀[K] : ℝ)) /
        μ (TauCeti.unitFiltration K 0 : Set Kˣ)) • μ :=
  rfl

variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- `nonarchCanonicalMulHaar μ` is independent of the choice of multiplicative Haar measure $\mu$
and equals $(\log q_K) \cdot \mu_K^\times$. -/
theorem nonarchCanonicalMulHaar_eq_log_smul_localMulHaar (μ : Measure Kˣ) [μ.IsHaarMeasure] :
    nonarchCanonicalMulHaar (K := K) μ =
      ENNReal.ofReal (Real.log (Nat.card 𝓀[K] : ℝ)) • TauCeti.localMulHaar K := by
  have hU_open : IsOpen (TauCeti.unitFiltration K 0 : Set Kˣ) := TauCeti.isOpen_unitFiltration 0
  have hU_comp : IsCompact (TauCeti.unitFiltration K 0 : Set Kˣ) :=
    TauCeti.isCompact_unitFiltration 0
  have hU0 : μ (TauCeti.unitFiltration K 0 : Set Kˣ) ≠ 0 :=
    hU_open.measure_ne_zero μ ⟨1, one_mem _⟩
  have hUtop : μ (TauCeti.unitFiltration K 0 : Set Kˣ) ≠ ∞ := hU_comp.measure_lt_top.ne
  have hμ : μ = μ (TauCeti.unitFiltration K 0 : Set Kˣ) • TauCeti.localMulHaar K := by
    have huniq := haarMeasure_unique μ (TauCeti.unitFiltrationZeroPositiveCompacts K)
    simpa [TauCeti.localMulHaar_def] using huniq
  set c := μ (TauCeti.unitFiltration K 0 : Set Kˣ)
  rw [nonarchCanonicalMulHaar_def]
  calc (ENNReal.ofReal (Real.log (Nat.card 𝓀[K] : ℝ)) / c) • μ
    _ = (ENNReal.ofReal (Real.log (Nat.card 𝓀[K] : ℝ)) / c) • (c • TauCeti.localMulHaar K) := by
          rw [← hμ]
    _ = ((ENNReal.ofReal (Real.log (Nat.card 𝓀[K] : ℝ)) / c) * c) • TauCeti.localMulHaar K := by
          rw [smul_smul]
    _ = ENNReal.ofReal (Real.log (Nat.card 𝓀[K] : ℝ)) • TauCeti.localMulHaar K := by
          rw [ENNReal.div_mul_cancel hU0 hUtop]

/-- `nonarchCanonicalMulHaar μ` is a multiplicative Haar measure on $K^\times$. -/
theorem isHaarMeasure_nonarchCanonicalMulHaar (μ : Measure Kˣ) [μ.IsHaarMeasure] :
    (nonarchCanonicalMulHaar (K := K) μ).IsHaarMeasure := by
  rw [nonarchCanonicalMulHaar_eq_log_smul_localMulHaar]
  have hlog : (Real.log (Nat.card 𝓀[K] : ℝ)).toNNReal ≠ 0 := by
    intro h0
    have := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal _ (log_residueCard_pos (K := K)).le, NNReal.coe_zero] at this
    exact (log_residueCard_pos (K := K)).ne' this
  have hcast : ENNReal.ofReal (Real.log (Nat.card 𝓀[K] : ℝ)) =
      ((Real.log (Nat.card 𝓀[K] : ℝ)).toNNReal : ℝ≥0∞) := rfl
  rw [hcast]
  exact IsHaarMeasure.nnreal_smul (TauCeti.localMulHaar K) hlog

/-- Exact formula for the canonical modulated volume of the annulus $A_T$ ($T > 1$):
$\mu_{\mathrm{can}}(A_T) = \lceil \log_{q_K} T \rceil \cdot \log q_K$. -/
theorem nonarchCanonicalMulHaar_annulus (μ : Measure Kˣ) [μ.IsHaarMeasure] {T : ℝ} (hT : 1 < T) :
    nonarchCanonicalMulHaar (K := K) μ (nonarchAnnulus K T) =
      ENNReal.ofReal ((Nat.ceil (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ)) : ℝ) *
        Real.log (Nat.card 𝓀[K] : ℝ)) := by
  rw [nonarchCanonicalMulHaar_eq_log_smul_localMulHaar, nonarchAnnulus_eq_biUnion_range hT]
  set M := Nat.ceil (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ))
  have hmeas : ∀ m : ℕ,
      MeasurableSet {u : Kˣ | (TauCeti.normalizedValuation K u).toAdd = -(m : ℤ)} := by
    intro m
    have hpre : {u : Kˣ | (TauCeti.normalizedValuation K u).toAdd = -(m : ℤ)} =
        (TauCeti.normalizedValuation K) ⁻¹' {Multiplicative.ofAdd (-(m : ℤ))} := by
      ext u; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm),
        fun h ↦ by rw [h, toAdd_ofAdd]⟩
    rw [hpre]
    exact ((isOpen_discrete _).preimage (TauCeti.continuous_normalizedValuation K)).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun m : ℕ ↦ {u : Kˣ | (TauCeti.normalizedValuation K u).toAdd = -(m : ℤ)}) := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun u ha hb ↦ hab ?_
    have h1 : (-(a : ℤ)) = -(b : ℤ) := ha.symm.trans hb
    exact Int.ofNat.inj (neg_inj.mp h1)
  rw [smul_apply, smul_eq_mul,
    measure_biUnion_finset hdisj (fun m _ ↦ hmeas m)]
  have hterm : ∀ m ∈ Finset.range M,
      TauCeti.localMulHaar K {u : Kˣ | (TauCeti.normalizedValuation K u).toAdd = -(m : ℤ)} = 1 :=
    fun m _ ↦ TauCeti.localMulHaar_setOf_toAdd_eq (K := K) (-(m : ℤ))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    mul_comm, ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]

/-- Non-Archimedean annulus volume estimate: for any multiplicative Haar
measure $\mu$ on $K^\times$ and any $T > 1$, the canonical measure
$\mu_{\mathrm{can}} = \frac{\log q_K}{\mu(\mathcal{O}_K^\times)}\,\mu$ satisfies
$$\log T \le \mu_{\mathrm{can}}^{\mathrm{real}}(A_T) < \log T + \log q_K.$$ -/
theorem nonarchCanonicalMulHaar_annulus_bounds (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {T : ℝ} (hT : 1 < T) :
    Real.log T ≤ (nonarchCanonicalMulHaar (K := K) μ).real (nonarchAnnulus K T) ∧
    (nonarchCanonicalMulHaar (K := K) μ).real (nonarchAnnulus K T) <
      Real.log T + Real.log (Nat.card 𝓀[K] : ℝ) := by
  have hlogq : 0 < Real.log (Nat.card 𝓀[K] : ℝ) := log_residueCard_pos (K := K)
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hdiv_nonneg : 0 ≤ Real.log T / Real.log (Nat.card 𝓀[K] : ℝ) := div_nonneg hlogT.le hlogq.le
  rw [Measure.real, nonarchCanonicalMulHaar_annulus μ hT,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hlogq.le)]
  constructor
  · have hle : Real.log T / Real.log (Nat.card 𝓀[K] : ℝ) ≤
        (Nat.ceil (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ)) : ℝ) :=
      Nat.le_ceil _
    calc Real.log T
      _ = (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ)) * Real.log (Nat.card 𝓀[K] : ℝ) :=
            (div_mul_cancel₀ _ hlogq.ne').symm
      _ ≤ (Nat.ceil (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ)) : ℝ) *
            Real.log (Nat.card 𝓀[K] : ℝ) :=
            mul_le_mul_of_nonneg_right hle hlogq.le
  · have hlt : (Nat.ceil (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ)) : ℝ) <
        Real.log T / Real.log (Nat.card 𝓀[K] : ℝ) + 1 :=
      Nat.ceil_lt_add_one hdiv_nonneg
    calc (Nat.ceil (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ)) : ℝ) *
          Real.log (Nat.card 𝓀[K] : ℝ)
      _ < (Real.log T / Real.log (Nat.card 𝓀[K] : ℝ) + 1) * Real.log (Nat.card 𝓀[K] : ℝ) :=
            mul_lt_mul_of_pos_right hlt hlogq
      _ = Real.log T + Real.log (Nat.card 𝓀[K] : ℝ) := by
            rw [add_mul, div_mul_cancel₀ _ hlogq.ne', one_mul]

end NonArchimedeanModulated

/-! ### Archimedean Modulated Haar Measures ($\mathbb{R}^\times$ and $\mathbb{C}^\times$) -/

section ArchimedeanModulated

/-- The volume $M_{\mathbb{R}} = 2$ of the real unit sphere
$\{\pm 1\} \subset \mathbb{R}^\times$. -/
def realUnitVolume : ℝ := 2

/-- The volume $M_{\mathbb{C}} = 2\pi$ of the complex unit circle
$S^1 \subset \mathbb{C}^\times$. -/
noncomputable def complexUnitVolume : ℝ := 2 * Real.pi

/-- The annulus $A_T^{\mathbb{R}} = \{x \in \mathbb{R} : 1 \le \lvert x \rvert < T\}$. -/
def realAnnulus (T : ℝ) : Set ℝ := {x : ℝ | 1 ≤ |x| ∧ |x| < T}

/-- The annulus $A_T^{\mathbb{C}} = \{z \in \mathbb{C} : 1 \le \lvert z \rvert_{\mathbb{C}} < T\}$
with respect to the normalized absolute value $\lvert z \rvert_{\mathbb{C}} = \lVert z \rVert^2$. -/
def complexAnnulus (T : ℝ) : Set ℂ := {z : ℂ | 1 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < T}

/-- The standard multiplicative Haar measure $dx / \lvert x \rvert$ on $\mathbb{R}$ (supported
on $\mathbb{R}^\times$ since $\{0\}$ has Lebesgue measure zero). -/
noncomputable def realMulHaar : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (|x|⁻¹))

/-- The canonical modulated Haar measure $\mu_{\mathrm{can}} = \frac{1}{2}\,dx/\lvert x \rvert$
on $\mathbb{R}^\times$. -/
noncomputable def realCanonicalMulHaar : Measure ℝ :=
  ENNReal.ofReal (realUnitVolume⁻¹) • realMulHaar

/-- The self-dual additive Haar measure $2\,d\mathrm{vol}_{\mathbb{C}} = 2\,du\,dv$ on $\mathbb{C}$
with respect to the standard additive character $z \mapsto e^{-2\pi i (z + \bar z)} =
e^{-4\pi i \mathrm{Re}(z)}$ (Tate's normalization). -/
noncomputable def complexSelfDualAddHaar : Measure ℂ :=
  (2 : ℝ≥0∞) • (volume : Measure ℂ)

/-- The standard multiplicative Haar measure $2\,d\mathrm{vol}_{\mathbb{C}}(z)/\lvert z \rvert^2$
on $\mathbb{C}$ (corresponding to Tate's self-dual additive measure $2\,du\,dv$ divided by the
normalized modulus $\lvert z \rvert_{\mathbb{C}} = \lVert z \rVert^2$). -/
noncomputable def complexMulHaar : Measure ℂ :=
  complexSelfDualAddHaar.withDensity (fun z ↦ ENNReal.ofReal ((‖z‖ ^ 2)⁻¹))

/-- The canonical modulated Haar measure $\mu_{\mathrm{can}} = \frac{1}{2\pi}\,\mu_{\mathbb{C}}$
on $\mathbb{C}^\times$. -/
noncomputable def complexCanonicalMulHaar : Measure ℂ :=
  ENNReal.ofReal (complexUnitVolume⁻¹) • complexMulHaar

/-- Measurability of the real annulus $A_T^{\mathbb{R}}$. -/
theorem measurableSet_realAnnulus (T : ℝ) : MeasurableSet (realAnnulus T) :=
  (isClosed_le continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet

/-- Measurability of the complex annulus $A_T^{\mathbb{C}}$. -/
theorem measurableSet_complexAnnulus (T : ℝ) : MeasurableSet (complexAnnulus T) :=
  (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet.inter
    (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet

/-- **Real annulus volume under $dx / \lvert x \rvert$:** for $T > 1$,
$\int_{1 \le |x| < T} |x|^{-1}\,dx = 2 \log T$. -/
theorem realMulHaar_realAnnulus {T : ℝ} (hT : 1 < T) :
    realMulHaar (realAnnulus T) = ENNReal.ofReal (realUnitVolume * Real.log T) := by
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hlog_nonneg : 0 ≤ Real.log T := Real.log_nonneg hT.le
  rw [realMulHaar, withDensity_apply _ (measurableSet_realAnnulus T)]
  have hsplit : realAnnulus T = Set.Ico 1 T ∪ Set.Ioc (-T) (-1) := by
    ext x
    simp only [realAnnulus, mem_ofPred_eq, mem_union, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 x with hx | hx
      · left; rw [abs_of_nonneg hx] at h1 h2; exact ⟨h1, h2⟩
      · right; rw [abs_of_neg hx] at h1 h2; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Set.Ico (1 : ℝ) T) (Set.Ioc (-T) (-1)) :=
    disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.1, h2.2]
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj]
  have hpos_int :
      ∫⁻ x in Set.Ico (1 : ℝ) T, ENNReal.ofReal |x|⁻¹ = ENNReal.ofReal (Real.log T) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.uIcc 1 T) := by
      refine continuousOn_inv₀.mono fun x hx ↦ ?_
      rw [Set.uIcc_of_le hT.le] at hx
      exact ne_of_gt (zero_lt_one.trans_le hx.1)
    have hint_ioc : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 1 T) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hcont.intervalIntegrable
    have hint : IntegrableOn (fun x : ℝ ↦ |x|⁻¹) (Set.Ico 1 T) :=
      (hint_ioc.congr_set_ae MeasureTheory.Ico_ae_eq_Ioc).congr_fun
        (fun x hx ↦ by rw [abs_of_pos (zero_lt_one.trans_le hx.1)]) measurableSet_Ico
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ inv_nonneg.mpr (abs_nonneg x)),
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT.le]
    have hcongr : ∫ x in (1 : ℝ)..T, |x|⁻¹ = ∫ x in (1 : ℝ)..T, x⁻¹ :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hT.le] at hx
        rw [abs_of_pos (zero_lt_one.trans_le hx.1)]
    rw [hcongr, integral_inv_of_pos zero_lt_one hT_pos, div_one]
  have hneg_int : ∫⁻ x in Set.Ioc (-T) (-1 : ℝ), ENNReal.ofReal |x|⁻¹ =
      ENNReal.ofReal (Real.log T) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ |x|⁻¹) (Set.uIcc (-T) (-1)) := by
      refine (continuous_abs.continuousOn.inv₀ fun x hx ↦ ?_)
      rw [Set.uIcc_of_le (by linarith : -T ≤ -1)] at hx
      exact abs_ne_zero.mpr (by linarith [hx.2])
    have hint : IntegrableOn (fun x : ℝ ↦ |x|⁻¹) (Set.Ioc (-T) (-1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hcont.intervalIntegrable
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ inv_nonneg.mpr (abs_nonneg x)),
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ -1)]
    have hcomp : ∫ x in (-T)..(-1 : ℝ), |x|⁻¹ = ∫ x in (1 : ℝ)..T, |x|⁻¹ := by
      have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ ↦ |x|⁻¹) (a := 1) (b := T)
      simpa only [abs_neg] using h.symm
    have hcongr : ∫ x in (1 : ℝ)..T, |x|⁻¹ = ∫ x in (1 : ℝ)..T, x⁻¹ :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hT.le] at hx
        rw [abs_of_pos (zero_lt_one.trans_le hx.1)]
    rw [hcomp, hcongr, integral_inv_of_pos zero_lt_one hT_pos, div_one]
  rw [hpos_int, hneg_int, ← ENNReal.ofReal_add hlog_nonneg hlog_nonneg, realUnitVolume, two_mul]

/-- Real canonical annulus volume: for every $T > 1$,
$\mu_{\mathrm{can}}(A_T^{\mathbb{R}}) = \log T$. -/
theorem realCanonicalMulHaar_realAnnulus {T : ℝ} (hT : 1 < T) :
    realCanonicalMulHaar (realAnnulus T) = ENNReal.ofReal (Real.log T) := by
  rw [realCanonicalMulHaar, smul_apply, smul_eq_mul, realMulHaar_realAnnulus hT,
    ← ENNReal.ofReal_mul (by norm_num [realUnitVolume]), ← mul_assoc,
    inv_mul_cancel₀ (by norm_num [realUnitVolume]), one_mul]

/-- Complex annulus volume under $2\,d\mathrm{vol}_{\mathbb{C}}(z) / \lvert z \rvert^2$:
for $T > 1$, $\mu_{\mathbb{C}}(A_T^{\mathbb{C}}) = 2\pi \log T$. -/
theorem complexMulHaar_complexAnnulus {T : ℝ} (hT : 1 < T) :
    complexMulHaar (complexAnnulus T) = ENNReal.ofReal (complexUnitVolume * Real.log T) := by
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hsqrtT_gt : 1 < Real.sqrt T := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hT
  have hsqrtT_pos : 0 < Real.sqrt T := zero_lt_one.trans hsqrtT_gt
  rw [complexMulHaar, complexSelfDualAddHaar, withDensity_smul_measure,
    smul_apply, smul_eq_mul,
    withDensity_apply _ (measurableSet_complexAnnulus T)]
  have hpolar :
      ∫⁻ z in complexAnnulus T, ENNReal.ofReal (‖z‖ ^ 2)⁻¹ ∂(volume : Measure ℂ) =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 *
            ((complexAnnulus T).indicator (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹)
              (Complex.equivRealProd.symm (polarCoord.symm p))) := by
    rw [← lintegral_indicator (measurableSet_complexAnnulus T)]
    have hvol :
        ∫⁻ q : ℝ × ℝ,
            (complexAnnulus T).indicator (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹)
              (Complex.equivRealProd.symm q) =
          ∫⁻ z : ℂ, (complexAnnulus T).indicator (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹) z := by
      have hvol := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun q : ℝ × ℝ ↦ (complexAnnulus T).indicator (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹)
          (Complex.equivRealProd.symm q))
      simpa [Complex.measurableEquivRealProd] using hvol.symm
    rw [← hvol]
    exact (lintegral_comp_polarCoord_symm
      (fun q : ℝ × ℝ ↦ (complexAnnulus T).indicator (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹)
        (Complex.equivRealProd.symm q))).symm
  rw [hpolar]
  have hnorm_polar : ∀ p : ℝ × ℝ, 0 < p.1 →
      ‖Complex.equivRealProd.symm (polarCoord.symm p)‖ = p.1 := by
    intro ⟨r, θ⟩ hr
    simp only [polarCoord_symm_apply, Complex.equivRealProd_symm_apply, Complex.norm_def,
      Complex.normSq_add_mul_I]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, Real.sqrt_sq hr.le]
  have htarget_eq :
      ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 *
          ((complexAnnulus T).indicator (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)⁻¹)
            (Complex.equivRealProd.symm (polarCoord.symm p))) =
      ∫⁻ p in (Set.Ico (1 : ℝ) (Real.sqrt T)) ×ˢ (Set.Ioo (-Real.pi) Real.pi),
        ENNReal.ofReal p.1⁻¹ := by
    rw [← lintegral_indicator (polarCoord.open_target.measurableSet),
      ← lintegral_indicator (measurableSet_Ico.prod measurableSet_Ioo)]
    congr 1; ext ⟨r, θ⟩
    by_cases hmem : (r, θ) ∈ Set.Ico (1 : ℝ) (Real.sqrt T) ×ˢ Set.Ioo (-Real.pi) Real.pi
    · rcases hmem with ⟨⟨hr1, hrT⟩, hθ⟩
      have hr0 : 0 < r := zero_lt_one.trans_le hr1
      have htar : (r, θ) ∈ polarCoord.target := ⟨hr0, hθ⟩
      have hann : Complex.equivRealProd.symm (polarCoord.symm (r, θ)) ∈ complexAnnulus T := by
        rw [complexAnnulus, mem_ofPred_eq, hnorm_polar (r, θ) hr0]
        refine ⟨by nlinarith, ?_⟩
        calc r ^ 2 < (Real.sqrt T) ^ 2 := sq_lt_sq' (by linarith) hrT
          _ = T := Real.sq_sqrt hT_pos.le
      have hmem' : (r, θ) ∈ Set.Ico (1 : ℝ) (Real.sqrt T) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        ⟨⟨hr1, hrT⟩, hθ⟩
      rw [Set.indicator_of_mem htar, Set.indicator_of_mem hmem',
        Set.indicator_of_mem hann, hnorm_polar (r, θ) hr0,
        ← ENNReal.ofReal_mul hr0.le, show r * (r ^ 2)⁻¹ = r⁻¹ by field_simp]
    · rw [Set.indicator_of_notMem hmem]
      by_cases htar : (r, θ) ∈ polarCoord.target
      · rw [Set.indicator_of_mem htar]
        have hr0 : 0 < r := htar.1
        have hnotann : Complex.equivRealProd.symm (polarCoord.symm (r, θ)) ∉ complexAnnulus T := by
          intro hann
          rw [complexAnnulus, mem_ofPred_eq, hnorm_polar (r, θ) hr0] at hann
          apply hmem
          refine ⟨⟨?_, ?_⟩, htar.2⟩
          · nlinarith
          · have : r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0.le).symm
            rw [this]; exact Real.sqrt_lt_sqrt (sq_nonneg r) hann.2
        rw [Set.indicator_of_notMem hnotann, mul_zero]
      · rw [Set.indicator_of_notMem htar]
  rw [htarget_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1⁻¹).aemeasurable]
  have hinner : ∀ θ : ℝ,
      ∫⁻ r in Set.Ico (1 : ℝ) (Real.sqrt T), ENNReal.ofReal r⁻¹ =
        ENNReal.ofReal (Real.log (Real.sqrt T)) := by
    intro _
    have hcont : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.uIcc 1 (Real.sqrt T)) := by
      refine continuousOn_inv₀.mono fun r hr ↦ ?_
      rw [Set.uIcc_of_le hsqrtT_gt.le] at hr
      exact ne_of_gt (zero_lt_one.trans_le hr.1)
    have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ico 1 (Real.sqrt T)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsqrtT_gt.le).mp
        hcont.intervalIntegrable).congr_set_ae MeasureTheory.Ico_ae_eq_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ico).mono fun r hr ↦ inv_nonneg.mpr (by linarith [hr.1])),
      MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hsqrtT_gt.le,
      integral_inv_of_pos zero_lt_one hsqrtT_pos, div_one]
  rw [lintegral_congr hinner, setLIntegral_const, Real.volume_Ioo]
  have hlogT_nn : 0 ≤ Real.log T / 2 := div_nonneg (Real.log_nonneg hT.le) zero_le_two
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring,
    Real.log_sqrt hT_pos.le,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul hlogT_nn,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  rw [complexUnitVolume]
  ring

/-- Complex canonical annulus volume: for every $T > 1$,
$\mu_{\mathrm{can}}(A_T^{\mathbb{C}}) = \log T$. -/
theorem complexCanonicalMulHaar_complexAnnulus {T : ℝ} (hT : 1 < T) :
    complexCanonicalMulHaar (complexAnnulus T) = ENNReal.ofReal (Real.log T) := by
  have hpi : 0 < complexUnitVolume := by rw [complexUnitVolume]; positivity
  rw [complexCanonicalMulHaar, smul_apply, smul_eq_mul, complexMulHaar_complexAnnulus hT,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpi.le), ← mul_assoc,
    inv_mul_cancel₀ hpi.ne', one_mul]

end ArchimedeanModulated

/-! ### Number-Field Place Specializations -/

section NumberFieldPlaces

variable {F : Type*} [Field F]

/-- The local unit-sphere volume $M_w$ at an infinite place $w$ of a number field $F$:
$M_w = 2$ if $w$ is real and $M_w = 2\pi$ if $w$ is complex. -/
noncomputable def infinitePlaceUnitVolume (w : NumberField.InfinitePlace F) : ℝ :=
  @ite _ w.IsReal (Classical.propDecidable _) realUnitVolume complexUnitVolume

/-- At a real place, $M_w = 2$. -/
@[simp]
theorem infinitePlaceUnitVolume_of_isReal {w : NumberField.InfinitePlace F} (hw : w.IsReal) :
    infinitePlaceUnitVolume w = 2 := by
  simp [infinitePlaceUnitVolume, hw, realUnitVolume]

/-- At a complex place, $M_w = 2\pi$. -/
@[simp]
theorem infinitePlaceUnitVolume_of_isComplex {w : NumberField.InfinitePlace F} (hw : w.IsComplex) :
    infinitePlaceUnitVolume w = 2 * Real.pi := by
  have hnr : ¬ w.IsReal := NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw
  simp [infinitePlaceUnitVolume, hnr, complexUnitVolume]

/-- $M_w > 0$ for every infinite place $w$ of a number field $F$. -/
theorem infinitePlaceUnitVolume_pos (w : NumberField.InfinitePlace F) :
    0 < infinitePlaceUnitVolume w := by
  by_cases hw : w.IsReal
  · rw [infinitePlaceUnitVolume_of_isReal hw]; positivity
  · rw [infinitePlaceUnitVolume_of_isComplex
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw)]
    positivity

/-- For any finite place $v$ of a number field $F$, the residue field cardinality of $F_v$
is the ideal norm $N(\mathfrak{p}_v) = \mathrm{Ideal.absNorm}(v.\mathrm{asIdeal})$, so the
canonical modulated measure on $F_v^\times$ satisfies the annulus volume bounds with
$q_v = N(\mathfrak{p}_v)$. -/
theorem finitePlace_annulus_bounds [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ]
    (μ : Measure (v.adicCompletion F)ˣ) [μ.IsHaarMeasure] {T : ℝ} (hT : 1 < T) :
    Real.log T ≤ (nonarchCanonicalMulHaar (K := v.adicCompletion F) μ).real
        (nonarchAnnulus (v.adicCompletion F) T) ∧
    (nonarchCanonicalMulHaar (K := v.adicCompletion F) μ).real
        (nonarchAnnulus (v.adicCompletion F) T) <
      Real.log T + Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have h := nonarchCanonicalMulHaar_annulus_bounds (K := v.adicCompletion F) μ hT
  rwa [IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm] at h

end NumberFieldPlaces

end HeckeAnalytic
