module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Fourier.BochnerMultiplier
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Band-Limited Wavelet Atoms, Dyadic Annulus Overlap, and Sobolev–Bessel Bounds

This module develops unitary translations and dyadic wavelet atoms in $L^2(\mathbb{R}; \mathbb{C})$,
Fourier frequency-band localization on dyadic annuli, finite dyadic annulus overlap bounds, and
weighted Bessel-potential Sobolev estimates for band-limited Bessel families on
$H^{p, 2}(\mathbb{R}; \mathbb{C})$. All results are proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.dyadicAnnulus`, `MeasureTheory.mem_dyadicAnnulus`,
  `MeasureTheory.measurableSet_dyadicAnnulus`: closed dyadic frequency annuli
  $G(j) = \{\omega \in \mathbb{R} : 2^j a_u \le |\omega| \le 2^j b_u\}$.
* `MeasureTheory.Lp.translateLinearIsometryEquiv`, `MeasureTheory.Lp.dyadicWaveletAtom`,
  `MeasureTheory.Lp.bochnerPlancherelEquiv_dyadicWaveletAtom`,
  `MeasureTheory.Lp.bochnerPlancherelEquiv_dyadicWaveletAtom_eq_zero_ae`: unitary translation,
  dyadic wavelet atoms $\psi_{j, k}(x) = 2^{j/2} \psi(2^j x - k)$, angular Fourier formula, and
  dyadic frequency support propagation.
* `MeasureTheory.finite_mem_dyadicAnnulus`, `MeasureTheory.natCard_mem_dyadicAnnulus_le`,
  `MeasureTheory.summable_indicator_dyadicAnnulus`, `MeasureTheory.tsum_indicator_dyadicAnnulus_le`,
  `MeasureTheory.tsum_indicator_dyadicAnnulus_le_ae`: bounded dyadic annulus overlap
  $\sum_{j \in \mathbb{Z}} \mathbf{1}_{G(j)}(\omega) \le \lfloor \log_2(b_u / a_u) \rfloor + 1$
  for $\omega \ne 0$.
* `MeasureTheory.Lp.summable_and_tsum_one_add_zpow_max_rpow_mul_inner_sq_le`,
  `MeasureTheory.Lp.summable_one_add_zpow_max_rpow_mul_inner_sq`,
  `MeasureTheory.Lp.tsum_one_add_zpow_max_rpow_mul_inner_sq_le`: weighted Sobolev–Bessel inequality
  for band-limited Bessel families on $H^{p, 2}(\mathbb{R}; \mathbb{C})$.
-/

public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap Function
open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace InnerProductSpace
open scoped SchwartzMap BesselPotentialSpace Topology

namespace MeasureTheory

/-! ### Closed dyadic frequency annuli and overlap bounds -/

/-- The closed symmetric dyadic frequency annulus
`G(j) = {ω : ℝ | 2 ^ j * au ≤ |ω| ∧ |ω| ≤ 2 ^ j * bu}` at scale `j : ℤ`. -/
def dyadicAnnulus (au bu : ℝ) (j : ℤ) : Set ℝ :=
  {ω : ℝ | (2 : ℝ) ^ j * au ≤ |ω| ∧ |ω| ≤ (2 : ℝ) ^ j * bu}

/-- Definitional unfolding of `dyadicAnnulus`. -/
theorem dyadicAnnulus_def (au bu : ℝ) (j : ℤ) :
    dyadicAnnulus au bu j = {ω : ℝ | (2 : ℝ) ^ j * au ≤ |ω| ∧ |ω| ≤ (2 : ℝ) ^ j * bu} := by
  rfl

/-- Membership characterization for `dyadicAnnulus`. -/
@[simp, grind =]
theorem mem_dyadicAnnulus {au bu : ℝ} {j : ℤ} {ω : ℝ} :
    ω ∈ dyadicAnnulus au bu j ↔ (2 : ℝ) ^ j * au ≤ |ω| ∧ |ω| ≤ (2 : ℝ) ^ j * bu := by
  rfl

/-- At scale `j = 0`, `dyadicAnnulus au bu 0` is `{ω : ℝ | au ≤ |ω| ∧ |ω| ≤ bu}`. -/
@[simp, grind =]
theorem dyadicAnnulus_zero (au bu : ℝ) :
    dyadicAnnulus au bu 0 = {ω : ℝ | au ≤ |ω| ∧ |ω| ≤ bu} := by
  ext ω
  simp [dyadicAnnulus_def]

/-- Every dyadic annulus `dyadicAnnulus au bu j` is Borel measurable. -/
theorem measurableSet_dyadicAnnulus (au bu : ℝ) (j : ℤ) :
    MeasurableSet (dyadicAnnulus au bu j) :=
  ((isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)).measurableSet

/-- Frequency rescaling characterization: `ω ∈ dyadicAnnulus au bu j` iff
`2 ^ (-j) * ω ∈ dyadicAnnulus au bu 0`. -/
theorem mem_dyadicAnnulus_iff_zpow_neg_mul {au bu : ℝ} (j : ℤ) (ω : ℝ) :
    ω ∈ dyadicAnnulus au bu j ↔ (2 : ℝ) ^ (-j) * ω ∈ dyadicAnnulus au bu 0 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hneg_pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := by positivity
  rw [mem_dyadicAnnulus, mem_dyadicAnnulus, zpow_zero, one_mul, one_mul, abs_mul,
    abs_of_pos hneg_pos, zpow_neg]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · exact (le_inv_mul_iff₀ hpos).mpr h₁
    · exact (inv_mul_le_iff₀ hpos).mpr h₂
  · rintro ⟨h₁, h₂⟩
    exact ⟨(le_inv_mul_iff₀ hpos).mp h₁, (inv_mul_le_iff₀ hpos).mp h₂⟩

private lemma mem_Icc_of_mem_dyadicAnnulus {au bu ω : ℝ} (hau : 0 < au) (hab : au ≤ bu)
    (hω : ω ≠ 0) {j : ℤ} (hj : ω ∈ dyadicAnnulus au bu j) :
    j ∈ Finset.Icc ⌈Real.log (|ω| / bu) / Real.log 2⌉ ⌊Real.log (|ω| / au) / Real.log 2⌋ := by
  have hbu : 0 < bu := hau.trans_le hab
  have habs : 0 < |ω| := abs_pos.mpr hω
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hjpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [mem_dyadicAnnulus] at hj
  rw [Finset.mem_Icc]
  refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
  · rw [div_le_iff₀ hlog2]
    have hdiv : |ω| / bu ≤ (2 : ℝ) ^ j := (div_le_iff₀ hbu).mpr hj.2
    simpa [Real.log_zpow] using Real.log_le_log (div_pos habs hbu) hdiv
  · rw [le_div_iff₀ hlog2]
    have hdiv : (2 : ℝ) ^ j ≤ |ω| / au := (le_div_iff₀ hau).mpr hj.1
    simpa [Real.log_zpow] using Real.log_le_log hjpos hdiv

private lemma card_Icc_dyadicAnnulus_le {au bu ω : ℝ} (hau : 0 < au) (hab : au ≤ bu)
    (hω : ω ≠ 0) :
    (Finset.Icc ⌈Real.log (|ω| / bu) / Real.log 2⌉ ⌊Real.log (|ω| / au) / Real.log 2⌋).card ≤
      ⌊Real.log (bu / au) / Real.log 2⌋₊ + 1 := by
  set α : ℝ := Real.log (|ω| / bu) / Real.log 2
  set β : ℝ := Real.log (|ω| / au) / Real.log 2
  have hbu : 0 < bu := hau.trans_le hab
  have habs : 0 < |ω| := abs_pos.mpr hω
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiff : β - α = Real.log (bu / au) / Real.log 2 := by
    dsimp only [α, β]
    rw [← sub_div, ← Real.log_div (div_pos habs hau).ne' (div_pos habs hbu).ne']
    congr 2
    field_simp [habs.ne', hau.ne', hbu.ne']
  by_cases hle : ⌈α⌉ ≤ ⌊β⌋
  · have hsub_nonneg : 0 ≤ ⌊β⌋ - ⌈α⌉ := sub_nonneg.mpr hle
    set m : ℕ := (⌊β⌋ - ⌈α⌉).toNat
    have hm_int : (m : ℤ) = ⌊β⌋ - ⌈α⌉ := Int.toNat_of_nonneg hsub_nonneg
    have hcard : (Finset.Icc ⌈α⌉ ⌊β⌋).card = m + 1 := by
      rw [Int.card_Icc]
      have h1 : ⌊β⌋ + 1 - ⌈α⌉ = (m : ℤ) + 1 := by omega
      rw [h1]
      exact Int.toNat_add_nat (Nat.cast_nonneg m) 1
    rw [hcard]
    refine Nat.add_le_add_right (Nat.le_floor ?_) 1
    have hm_real : (m : ℝ) = (⌊β⌋ : ℝ) - (⌈α⌉ : ℝ) := by
      exact_mod_cast hm_int
    rw [hm_real, ← hdiff]
    exact sub_le_sub (Int.floor_le β) (Int.le_ceil α)
  · rw [Finset.Icc_eq_empty hle, Finset.card_empty]
    exact Nat.zero_le _

/-- For `0 < au ≤ bu` and `ω ≠ 0`, the set of dyadic scales `j : ℤ` with
`ω ∈ dyadicAnnulus au bu j` is finite. -/
theorem finite_mem_dyadicAnnulus {au bu ω : ℝ} (hau : 0 < au) (hab : au ≤ bu) (hω : ω ≠ 0) :
    {j : ℤ | ω ∈ dyadicAnnulus au bu j}.Finite :=
  (Finset.Icc ⌈Real.log (|ω| / bu) / Real.log 2⌉
    ⌊Real.log (|ω| / au) / Real.log 2⌋).finite_toSet.subset
    fun _ hj ↦ mem_Icc_of_mem_dyadicAnnulus hau hab hω hj

/-- **Bounded dyadic annulus overlap (cardinality form)**: for `0 < au ≤ bu` and `ω ≠ 0`, at most
`⌊log₂(bu / au)⌋ + 1` dyadic annuli `dyadicAnnulus au bu j` contain `ω`. -/
theorem natCard_mem_dyadicAnnulus_le {au bu ω : ℝ} (hau : 0 < au) (hab : au ≤ bu) (hω : ω ≠ 0) :
    Nat.card {j : ℤ | ω ∈ dyadicAnnulus au bu j} ≤ ⌊Real.log (bu / au) / Real.log 2⌋₊ + 1 := by
  have hfin := finite_mem_dyadicAnnulus hau hab hω
  let _ : Fintype {j : ℤ | ω ∈ dyadicAnnulus au bu j} := hfin.fintype
  rw [Nat.card_eq_fintype_card, ← hfin.card_toFinset]
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (card_Icc_dyadicAnnulus_le hau hab hω)
  exact mem_Icc_of_mem_dyadicAnnulus hau hab hω (hfin.mem_toFinset.mp hj)

/-- For `0 < au ≤ bu` and `ω ≠ 0`, the dyadic annulus indicator family
`j ↦ (dyadicAnnulus au bu j).indicator 1 ω` is summable over `ℤ`. -/
theorem summable_indicator_dyadicAnnulus {au bu ω : ℝ} (hau : 0 < au) (hab : au ≤ bu)
    (hω : ω ≠ 0) :
    Summable (fun j : ℤ ↦ (dyadicAnnulus au bu j).indicator (fun _ ↦ (1 : ℝ)) ω) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc ⌈Real.log (|ω| / bu) / Real.log 2⌉
    ⌊Real.log (|ω| / au) / Real.log 2⌋) fun j hj ↦ ?_
  exact indicator_of_notMem (fun hmem ↦ hj (mem_Icc_of_mem_dyadicAnnulus hau hab hω hmem)) _

/-- **Bounded dyadic annulus overlap (indicator `tsum` form)**: for `0 < au ≤ bu` and `ω ≠ 0`,
`∑' j : ℤ, (dyadicAnnulus au bu j).indicator 1 ω ≤ ⌊log₂(bu / au)⌋ + 1`. -/
theorem tsum_indicator_dyadicAnnulus_le {au bu ω : ℝ} (hau : 0 < au) (hab : au ≤ bu)
    (hω : ω ≠ 0) :
    (∑' j : ℤ, (dyadicAnnulus au bu j).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
      ((⌊Real.log (bu / au) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) := by
  set I : Finset ℤ :=
    Finset.Icc ⌈Real.log (|ω| / bu) / Real.log 2⌉ ⌊Real.log (|ω| / au) / Real.log 2⌋
  rw [tsum_eq_sum (s := I) fun j hj ↦
    indicator_of_notMem (fun hmem ↦ hj (mem_Icc_of_mem_dyadicAnnulus hau hab hω hmem)) _]
  calc
    (∑ j ∈ I, (dyadicAnnulus au bu j).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
        ∑ _j ∈ I, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hmem : ω ∈ dyadicAnnulus au bu j <;> simp [hmem]
    _ = (I.card : ℝ) := by simp
    _ ≤ ((⌊Real.log (bu / au) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_Icc_dyadicAnnulus_le hau hab hω

/-- Almost-everywhere dyadic annulus overlap bound on `ℝ` with respect to Lebesgue measure. -/
theorem tsum_indicator_dyadicAnnulus_le_ae {au bu : ℝ} (hau : 0 < au) (hab : au ≤ bu) :
    ∀ᵐ ω ∂(volume : Measure ℝ),
      (∑' j : ℤ, (dyadicAnnulus au bu j).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
        ((⌊Real.log (bu / au) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) := by
  have hzero : ∀ᵐ ω ∂(volume : Measure ℝ), ω ≠ 0 := by
    rw [ae_iff]
    simp
  exact hzero.mono fun ω hω ↦ tsum_indicator_dyadicAnnulus_le hau hab hω

namespace Lp

/-! ### Unitary translations, dyadic wavelet atoms, and Fourier support localization -/

/-- Unitary right-translation equivalence `T_a : L²(ℝ; ℂ) ≃ₗᵢ[ℂ] L²(ℝ; ℂ)` acting almost
everywhere by `(T_a f) x = f (x - a)`. -/
def translateLinearIsometryEquiv (a : ℝ) :
    Lp (α := ℝ) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume a)
    (measurePreserving_sub_right volume (-a)) (.of_eq (funext fun x ↦ by simp))

/-- Definitional characterization of `translateLinearIsometryEquiv`. -/
theorem translateLinearIsometryEquiv_def (a : ℝ) :
    translateLinearIsometryEquiv a =
      Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume a)
        (measurePreserving_sub_right volume (-a)) (.of_eq (funext fun x ↦ by simp)) := by
  rfl

/-- Almost-everywhere evaluation formula for `translateLinearIsometryEquiv`. -/
theorem coeFn_translateLinearIsometryEquiv (a : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    (⇑(translateLinearIsometryEquiv a f) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ f (x - a) := by
  simpa only [translateLinearIsometryEquiv_def, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume a)
      (measurePreserving_sub_right volume (-a)) (.of_eq (funext fun x ↦ by simp)) f

/-- Unitary translation preserves `L²` norms. -/
theorem norm_translateLinearIsometryEquiv (a : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    ‖translateLinearIsometryEquiv a f‖ = ‖f‖ :=
  (translateLinearIsometryEquiv a).norm_map f

/-- Translation by `0` is the identity equivalence on `L²(ℝ; ℂ)`. -/
@[simp, grind =]
theorem translateLinearIsometryEquiv_zero :
    translateLinearIsometryEquiv 0 = LinearIsometryEquiv.refl ℂ _ := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  filter_upwards [coeFn_translateLinearIsometryEquiv 0 f] with x hx
  simpa using hx

/-- Group law `T_{a + b} f = T_a (T_b f)` on `L²(ℝ; ℂ)`. -/
theorem translateLinearIsometryEquiv_add (a b : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    translateLinearIsometryEquiv (a + b) f =
      translateLinearIsometryEquiv a (translateLinearIsometryEquiv b f) := by
  apply Lp.ext
  filter_upwards [coeFn_translateLinearIsometryEquiv (a + b) f,
    coeFn_translateLinearIsometryEquiv a (translateLinearIsometryEquiv b f),
    (measurePreserving_sub_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLinearIsometryEquiv b f)] with x h₁₂ h₁ h₂
  dsimp only [Function.comp_apply] at h₁₂ h₁ h₂ ⊢
  rw [h₁₂, h₁, h₂, sub_add_eq_sub_sub]

/-- The inverse of `translateLinearIsometryEquiv a` is `translateLinearIsometryEquiv (-a)`. -/
@[simp, grind =]
theorem translateLinearIsometryEquiv_symm (a : ℝ) :
    (translateLinearIsometryEquiv a).symm = translateLinearIsometryEquiv (-a) := by
  apply LinearIsometryEquiv.ext
  intro f
  apply (translateLinearIsometryEquiv a).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← translateLinearIsometryEquiv_add, add_neg_cancel,
    translateLinearIsometryEquiv_zero]
  rfl

private lemma memLp_top_phase (a : ℝ) :
    MemLp (fun ω : ℝ ↦ Complex.exp (-(a : ℂ) * ω * Complex.I)) ∞ volume := by
  refine memLp_top_of_bound (by fun_prop) 1 (.of_forall fun ω ↦ ?_)
  have hexp : (-(a : ℂ) * ω * Complex.I : ℂ) = ↑(-(a * ω) : ℝ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma bochnerFourier_sub_right (a : ℝ) (f : ℝ → ℂ) (ω : ℝ) :
    bochnerFourier (fun x : ℝ ↦ f (x - a)) ω =
      Complex.exp (-(a : ℂ) * ω * Complex.I) * bochnerFourier f ω := by
  simp only [bochnerFourier_apply, Module.finrank_self, Nat.cast_one, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, Complex.real_smul]
  rw [← integral_add_right_eq_self
      (fun x : ℝ ↦ Complex.exp (-((ω * x : ℝ) : ℂ) * Complex.I) * f (x - a)) a,
    ← mul_assoc, mul_comm (Complex.exp (-(a : ℂ) * ω * Complex.I)), mul_assoc,
    ← integral_const_mul (Complex.exp (-(a : ℂ) * ω * Complex.I))]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Angular Bochner–Plancherel transform of a translated `L²(ℝ; ℂ)` function:
`(bochnerPlancherelEquiv ℝ ℂ (T_a f)) ω = exp (-i a ω) * (bochnerPlancherelEquiv ℝ ℂ f) ω` a.e. -/
theorem bochnerPlancherelEquiv_translateLinearIsometryEquiv (a : ℝ)
    (f : Lp (α := ℝ) ℂ 2 volume) :
    (⇑(bochnerPlancherelEquiv ℝ ℂ (translateLinearIsometryEquiv a f)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦
        Complex.exp (-(a : ℂ) * ω * Complex.I) * (bochnerPlancherelEquiv ℝ ℂ f) ω := by
  let m : Lp (α := ℝ) ℂ ∞ volume := (memLp_top_phase a).toLp _
  let M : Lp (α := ℝ) ℂ 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume :=
    (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 m
  have heq : bochnerPlancherelEquiv ℝ ℂ (translateLinearIsometryEquiv a f) =
      M (bochnerPlancherelEquiv ℝ ℂ f) := by
    refine DenseRange.induction_on
      (p := fun g : Lp (α := ℝ) ℂ 2 volume ↦
        bochnerPlancherelEquiv ℝ ℂ (translateLinearIsometryEquiv a g) =
          M (bochnerPlancherelEquiv ℝ ℂ g))
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
    dsimp only [SchwartzMap.toLpCLM_apply]
    have hφ₁ : Integrable (φ : ℝ → ℂ) volume := φ.integrable
    have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
    have htr₁ : Integrable (fun x : ℝ ↦ (φ : ℝ → ℂ) (x - a)) volume := hφ₁.comp_sub_right a
    have htr₂ : MemLp (fun x : ℝ ↦ (φ : ℝ → ℂ) (x - a)) 2 volume :=
      hφ₂.comp_measurePreserving (measurePreserving_sub_right volume a)
    have htr_lp : translateLinearIsometryEquiv a (φ.toLp 2 volume) =
        htr₂.toLp (fun x : ℝ ↦ (φ : ℝ → ℂ) (x - a)) := by
      apply Lp.ext
      have hcoe : (⇑(φ.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume] (φ : ℝ → ℂ) := hφ₂.coeFn_toLp
      exact (coeFn_translateLinearIsometryEquiv a (φ.toLp 2 volume)).trans
        (((measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp hcoe).trans
          htr₂.coeFn_toLp.symm)
    have hφ_lp : φ.toLp 2 volume = hφ₂.toLp (φ : ℝ → ℂ) := rfl
    rw [htr_lp, hφ_lp]
    apply Lp.ext
    filter_upwards [htr₁.coeFn_bochnerPlancherelEquiv_toLp htr₂,
      (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) m
        (bochnerPlancherelEquiv ℝ ℂ (hφ₂.toLp (φ : ℝ → ℂ))),
      (memLp_top_phase a).coeFn_toLp,
      hφ₁.coeFn_bochnerPlancherelEquiv_toLp hφ₂] with ω h₁ h₂ hm h₃
    have hM : (M (bochnerPlancherelEquiv ℝ ℂ (hφ₂.toLp (φ : ℝ → ℂ))) : ℝ → ℂ) ω =
        ((lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 m
          (bochnerPlancherelEquiv ℝ ℂ (hφ₂.toLp (φ : ℝ → ℂ))) : ℝ → ℂ) ω := by
      simp [M]
    rw [h₁, hM, h₂, lsmul_apply, smul_eq_mul, hm, h₃, bochnerFourier_sub_right]
  rw [heq]
  filter_upwards [(lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) m
      (bochnerPlancherelEquiv ℝ ℂ f),
    (memLp_top_phase a).coeFn_toLp] with ω h₁ hm
  have hM : (M (bochnerPlancherelEquiv ℝ ℂ f) : ℝ → ℂ) ω =
      ((lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 m
        (bochnerPlancherelEquiv ℝ ℂ f) : ℝ → ℂ) ω := by
    simp [M]
  rw [hM, h₁, lsmul_apply, smul_eq_mul, hm]

private lemma bochnerFourier_unitaryDilate {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℂ) (ω : ℝ) :
    bochnerFourier (fun x : ℝ ↦ (|c| ^ ((1 : ℝ) / 2) : ℝ) • f (c * x)) ω =
      (|c⁻¹| ^ ((1 : ℝ) / 2) : ℝ) • bochnerFourier f (c⁻¹ * ω) := by
  have habs : 0 < |c| := abs_pos.mpr hc
  simp only [bochnerFourier_apply, Module.finrank_self, Nat.cast_one, RCLike.inner_apply,
    conj_trivial, smul_eq_mul, Complex.real_smul]
  have hcomp :
      (∫ x : ℝ, Complex.exp (-((ω * x : ℝ) : ℂ) * Complex.I) *
          (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * f (c * x))) =
        |c⁻¹| • ∫ y : ℝ, Complex.exp (-((ω * (c⁻¹ * y) : ℝ) : ℂ) * Complex.I) *
          (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * f y) := by
    rw [← Measure.integral_comp_mul_left
      (fun y : ℝ ↦ Complex.exp (-((ω * (c⁻¹ * y) : ℝ) : ℂ) * Complex.I) *
        (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * f y)) c]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [inv_mul_cancel_left₀ hc x]
  rw [hcomp, Complex.real_smul]
  have hpull :
      (∫ y : ℝ, Complex.exp (-((ω * (c⁻¹ * y) : ℝ) : ℂ) * Complex.I) *
          (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * f y)) =
        ((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ y : ℝ, Complex.exp (-((c⁻¹ * ω * y : ℝ) : ℂ) * Complex.I) * f y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [show ω * (c⁻¹ * y) = c⁻¹ * ω * y by ring]
    ring
  rw [hpull]
  have hscale : |c⁻¹| * |c| ^ ((1 : ℝ) / 2) = |c⁻¹| ^ ((1 : ℝ) / 2) := by
    rw [abs_inv, Real.inv_rpow habs.le]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, ← Real.rpow_add habs, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
      Real.rpow_one, inv_mul_cancel₀ habs.ne']
  have hscale_c : ((|c⁻¹| : ℝ) : ℂ) * ((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
      ((|c⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    exact_mod_cast hscale
  calc
    (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        (((|c⁻¹| : ℝ) : ℂ) * (((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ y : ℝ, Complex.exp (-((c⁻¹ * ω * y : ℝ) : ℂ) * Complex.I) * f y))
      = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ((((|c⁻¹| : ℝ) : ℂ) * ((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) *
            ∫ y : ℝ, Complex.exp (-((c⁻¹ * ω * y : ℝ) : ℂ) * Complex.I) * f y) := by ring
    _ = ((|c⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ y : ℝ, Complex.exp (-((c⁻¹ * ω * y : ℝ) : ℂ) * Complex.I) * f y) := by
        rw [hscale_c]
        ring

/-- Angular Bochner–Plancherel intertwining with unitary dilation on `L²(ℝ; ℂ)`:
`bochnerPlancherelEquiv (D_c f) = D_{c⁻¹} (bochnerPlancherelEquiv f)`. -/
theorem bochnerPlancherelEquiv_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (f : Lp (α := ℝ) ℂ 2 volume) :
    bochnerPlancherelEquiv ℝ ℂ (dilateLinearIsometryEquiv ℝ ℂ c hc f) =
      dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (bochnerPlancherelEquiv ℝ ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp (α := ℝ) ℂ 2 volume ↦
      bochnerPlancherelEquiv ℝ ℂ (dilateLinearIsometryEquiv ℝ ℂ c hc g) =
        dilateLinearIsometryEquiv ℝ ℂ c⁻¹ (inv_ne_zero hc) (bochnerPlancherelEquiv ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ₁ : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  let ψ : ℝ → ℂ := fun x ↦ (|c| ^ ((1 : ℝ) / 2) : ℝ) • (φ : ℝ → ℂ) (c * x)
  have hψ₁ : Integrable ψ volume := (hφ₁.comp_mul_left' hc).smul (|c| ^ ((1 : ℝ) / 2))
  have hψ₂ : MemLp ψ 2 volume := by
    simpa [ψ, Module.finrank_self] using hφ₂.unitaryDilate hc
  have hφ_lp : φ.toLp 2 volume = hφ₂.toLp (φ : ℝ → ℂ) := rfl
  have hdil_lp : dilateLinearIsometryEquiv ℝ ℂ c hc (hφ₂.toLp (φ : ℝ → ℂ)) = hψ₂.toLp ψ := by
    apply Lp.ext
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
    filter_upwards [coeFn_dilateLinearIsometryEquiv c hc (hφ₂.toLp (φ : ℝ → ℂ)),
      hqmp.ae_eq_comp hφ₂.coeFn_toLp, hψ₂.coeFn_toLp] with x h₁ h₂ h₃
    simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul, Function.comp_apply, ψ] at h₁ h₂ h₃ ⊢
    rw [h₁, h₂, h₃]
  rw [hφ_lp, hdil_lp]
  apply Lp.ext
  have hqmp_inv := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)
  filter_upwards [hψ₁.coeFn_bochnerPlancherelEquiv_toLp hψ₂,
    coeFn_dilateLinearIsometryEquiv c⁻¹ (inv_ne_zero hc)
      (bochnerPlancherelEquiv ℝ ℂ (hφ₂.toLp (φ : ℝ → ℂ))),
    hqmp_inv.ae_eq_comp (hφ₁.coeFn_bochnerPlancherelEquiv_toLp hφ₂)] with ω h₁ h₂ h₃
  simp only [Module.finrank_self, Nat.cast_one, Function.comp_apply, smul_eq_mul] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]
  exact bochnerFourier_unitaryDilate hc (φ : ℝ → ℂ) ω

/-- The unitary dyadic wavelet atom `ψ_{j, k} ∈ L²(ℝ; ℂ)` generated by `ψ ∈ L²(ℝ; ℂ)` at scale
`j : ℤ` and shift `k : ℤ`, acting almost everywhere by `x ↦ 2 ^ (j / 2) • ψ (2 ^ j * x - k)`. -/
def dyadicWaveletAtom (ψ : Lp (α := ℝ) ℂ 2 volume) (j k : ℤ) : Lp (α := ℝ) ℂ 2 volume :=
  dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ j) (zpow_ne_zero j two_ne_zero)
    (translateLinearIsometryEquiv (k : ℝ) ψ)

/-- Definitional unfolding of `dyadicWaveletAtom`. -/
theorem dyadicWaveletAtom_def (ψ : Lp (α := ℝ) ℂ 2 volume) (j k : ℤ) :
    dyadicWaveletAtom ψ j k =
      dilateLinearIsometryEquiv ℝ ℂ ((2 : ℝ) ^ j) (zpow_ne_zero j two_ne_zero)
        (translateLinearIsometryEquiv (k : ℝ) ψ) := by
  rfl

/-- At `(j, k) = (0, 0)`, `dyadicWaveletAtom ψ 0 0 = ψ`. -/
@[simp, grind =]
theorem dyadicWaveletAtom_zero_zero (ψ : Lp (α := ℝ) ℂ 2 volume) :
    dyadicWaveletAtom ψ 0 0 = ψ := by
  simp [dyadicWaveletAtom_def]

/-- Almost-everywhere spatial evaluation formula for `dyadicWaveletAtom`:
`(dyadicWaveletAtom ψ j k) x = 2 ^ (j / 2) • ψ (2 ^ j * x - k)`. -/
theorem coeFn_dyadicWaveletAtom (ψ : Lp (α := ℝ) ℂ 2 volume) (j k : ℤ) :
    (⇑(dyadicWaveletAtom ψ j k) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((2 : ℝ) ^ ((j : ℝ) / 2) : ℝ) • ψ ((2 : ℝ) ^ j * x - k) := by
  have hc : ((2 : ℝ) ^ j) ≠ 0 := zpow_ne_zero j two_ne_zero
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hscale : |(2 : ℝ) ^ j| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) = (2 : ℝ) ^ ((j : ℝ) / 2) := by
    rw [Module.finrank_self, Nat.cast_one, abs_of_pos hpos, ← Real.rpow_intCast,
      ← Real.rpow_mul zero_le_two]
    congr 1
    ring
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
  rw [dyadicWaveletAtom_def]
  filter_upwards [coeFn_dilateLinearIsometryEquiv ((2 : ℝ) ^ j) hc
      (translateLinearIsometryEquiv (k : ℝ) ψ),
    hqmp.ae_eq_comp (coeFn_translateLinearIsometryEquiv (k : ℝ) ψ)] with x h₁ h₂
  simp only [Function.comp_apply, smul_eq_mul] at h₁ h₂ ⊢
  rw [h₁, hscale, h₂]

/-- Unitary norm preservation for `dyadicWaveletAtom`. -/
@[simp, grind =]
theorem norm_dyadicWaveletAtom (ψ : Lp (α := ℝ) ℂ 2 volume) (j k : ℤ) :
    ‖dyadicWaveletAtom ψ j k‖ = ‖ψ‖ := by
  rw [dyadicWaveletAtom_def, LinearIsometryEquiv.norm_map, norm_translateLinearIsometryEquiv]

/-- Almost-everywhere angular Bochner–Plancherel formula for `dyadicWaveletAtom`:
`(bochnerPlancherelEquiv ℝ ℂ (dyadicWaveletAtom ψ j k)) ω` equals
`2 ^ (-j / 2) • exp (-i k 2 ^ (-j) ω) * (bochnerPlancherelEquiv ℝ ℂ ψ) (2 ^ (-j) * ω)` a.e. -/
theorem bochnerPlancherelEquiv_dyadicWaveletAtom (ψ : Lp (α := ℝ) ℂ 2 volume) (j k : ℤ) :
    (⇑(bochnerPlancherelEquiv ℝ ℂ (dyadicWaveletAtom ψ j k)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦
        ((2 : ℝ) ^ (-(j : ℝ) / 2) : ℝ) •
          Complex.exp (-(k : ℂ) * (2 : ℝ) ^ (-j) * ω * Complex.I) *
            (bochnerPlancherelEquiv ℝ ℂ ψ) ((2 : ℝ) ^ (-j) * ω) := by
  have hc : ((2 : ℝ) ^ j) ≠ 0 := zpow_ne_zero j two_ne_zero
  have hneg_pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := by positivity
  have hscale :
      |((2 : ℝ) ^ j)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
    rw [Module.finrank_self, Nat.cast_one, ← zpow_neg, abs_of_pos hneg_pos, ← Real.rpow_intCast,
      Int.cast_neg, ← Real.rpow_mul zero_le_two]
    congr 1
    ring
  rw [dyadicWaveletAtom_def, bochnerPlancherelEquiv_dilateLinearIsometryEquiv]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hc)
  filter_upwards [coeFn_dilateLinearIsometryEquiv ((2 : ℝ) ^ j)⁻¹ (inv_ne_zero hc)
      (bochnerPlancherelEquiv ℝ ℂ (translateLinearIsometryEquiv (k : ℝ) ψ)),
    hqmp.ae_eq_comp (bochnerPlancherelEquiv_translateLinearIsometryEquiv (k : ℝ) ψ)] with ω h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂ ⊢
  have harg : (((2 : ℝ) ^ j)⁻¹ • ω : ℝ) = (2 : ℝ) ^ (-j) * ω := by
    rw [smul_eq_mul, zpow_neg]
  rw [h₁, hscale]
  rw [harg] at h₂ ⊢
  rw [h₂, smul_mul_assoc]
  congr 2
  push_cast
  ring_nf

/-- **Fourier localization of dyadic wavelet atoms**: if `bochnerPlancherelEquiv ℝ ℂ ψ` vanishes
almost everywhere outside `dyadicAnnulus au bu 0`, then for all `(j, k) ∈ ℤ × ℤ`,
`bochnerPlancherelEquiv ℝ ℂ (dyadicWaveletAtom ψ j k)` vanishes almost everywhere outside
`dyadicAnnulus au bu j`. -/
theorem bochnerPlancherelEquiv_dyadicWaveletAtom_eq_zero_ae
    {ψ : Lp (α := ℝ) ℂ 2 volume} {au bu : ℝ}
    (hψ : ∀ᵐ ω ∂volume, ω ∉ dyadicAnnulus au bu 0 → (bochnerPlancherelEquiv ℝ ℂ ψ) ω = 0)
    (j k : ℤ) :
    ∀ᵐ ω ∂volume,
      ω ∉ dyadicAnnulus au bu j →
        (bochnerPlancherelEquiv ℝ ℂ (dyadicWaveletAtom ψ j k)) ω = 0 := by
  have hc : ((2 : ℝ) ^ (-j)) ≠ 0 := zpow_ne_zero (-j) two_ne_zero
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
  have hψ_scaled : ∀ᵐ ω ∂(volume : Measure ℝ),
      (2 : ℝ) ^ (-j) * ω ∉ dyadicAnnulus au bu 0 →
        (bochnerPlancherelEquiv ℝ ℂ ψ) ((2 : ℝ) ^ (-j) * ω) = 0 :=
    hqmp.ae hψ
  filter_upwards [bochnerPlancherelEquiv_dyadicWaveletAtom ψ j k, hψ_scaled] with ω h₁ h₂ hnot
  rw [h₁, h₂ ((mem_dyadicAnnulus_iff_zpow_neg_mul j ω).not.mp hnot), mul_zero]

/-! ### Weighted Sobolev–Bessel inequality for band-limited Bessel families -/

private lemma one_add_zpow_max_mul_sq_rpow_le {au ω p : ℝ} (hp : 0 ≤ p) (j : ℤ)
    (hω : (2 : ℝ) ^ j * au ≤ |ω|) (hau : 0 < au) :
    (1 + (2 : ℝ) ^ (2 * max j 0) * au ^ 2) ^ p ≤ (1 + au ^ 2) ^ p * (1 + ω ^ 2) ^ p := by
  have hbase : 1 + (2 : ℝ) ^ (2 * max j 0) * au ^ 2 ≤ (1 + au ^ 2) * (1 + ω ^ 2) := by
    by_cases hj : j ≤ 0
    · rw [max_eq_right hj, mul_zero, zpow_zero, one_mul]
      nlinarith [sq_nonneg ω, sq_nonneg au]
    · push Not at hj
      rw [max_eq_left hj.le]
      have hpos : 0 ≤ (2 : ℝ) ^ j * au := by positivity
      have hsq : ((2 : ℝ) ^ j * au) ^ 2 ≤ |ω| ^ 2 :=
        pow_le_pow_left₀ hpos hω 2
      have hzpow : ((2 : ℝ) ^ j * au) ^ 2 = (2 : ℝ) ^ (2 * j) * au ^ 2 := by
        rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ j) 2, ← zpow_mul, mul_comm j]
        rfl
      rw [sq_abs, hzpow] at hsq
      nlinarith [sq_nonneg au, sq_nonneg ω]
  calc
    (1 + (2 : ℝ) ^ (2 * max j 0) * au ^ 2) ^ p ≤ ((1 + au ^ 2) * (1 + ω ^ 2)) ^ p :=
      Real.rpow_le_rpow (by positivity) hbase hp
    _ = (1 + au ^ 2) ^ p * (1 + ω ^ 2) ^ p :=
      Real.mul_rpow (by positivity) (by positivity)

private lemma memLp_top_indicator_dyadicAnnulus (au bu : ℝ) (j : ℤ) :
    MemLp ((dyadicAnnulus au bu j).indicator (fun _ ↦ (1 : ℂ))) ∞ volume := by
  refine memLp_top_of_bound
    (measurable_const.indicator (measurableSet_dyadicAnnulus au bu j)).aestronglyMeasurable 1
    (.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ dyadicAnnulus au bu j <;> simp [hω]

private lemma summable_and_tsum_slice_le
    {u : ℤ × ℤ → Lp (α := ℝ) ℂ 2 volume} {Bu au bu : ℝ}
    (hu : InnerProductSpace.IsBesselFamily ℂ u Bu)
    (hsupp : ∀ j k : ℤ, ∀ᵐ ω ∂volume,
      ω ∉ dyadicAnnulus au bu j → (bochnerPlancherelEquiv ℝ ℂ (u (j, k))) ω = 0)
    (f : Lp (α := ℝ) ℂ 2 volume) (j : ℤ) :
    Summable (fun k : ℤ ↦ ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) ∧
      (∑' k : ℤ, ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) ≤
        Bu * ∫ ω in dyadicAnnulus au bu j, ‖(bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2 := by
  let hm := memLp_top_indicator_dyadicAnnulus au bu j
  let m : Lp (α := ℝ) ℂ ∞ volume := hm.toLp _
  let P : Lp (α := ℝ) ℂ 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume :=
    bochnerFourierMultiplierCLM ℂ m
  have hm_ae : (m : ℝ → ℂ) =ᵐ[volume] (dyadicAnnulus au bu j).indicator (fun _ ↦ (1 : ℂ)) :=
    hm.coeFn_toLp
  have hm_real : ∀ᵐ ω ∂(volume : Measure ℝ), (m ω).im = 0 := by
    filter_upwards [hm_ae] with ω hω
    rw [hω]
    by_cases hmem : ω ∈ dyadicAnnulus au bu j <;> simp [hmem]
  have hsa : IsSelfAdjoint P := isSelfAdjoint_bochnerFourierMultiplierCLM_of_ae_real hm_real
  have hinner : ∀ k : ℤ, ⟪u (j, k), f⟫_ℂ = ⟪u (j, k), P f⟫_ℂ := fun k ↦ by
    have hfix : P (u (j, k)) = u (j, k) :=
      bochnerFourierMultiplierCLM_indicator_eq_self hm_ae (hsupp j k)
    calc
      ⟪u (j, k), f⟫_ℂ = ⟪P (u (j, k)), f⟫_ℂ := by rw [hfix]
      _ = ⟪u (j, k), P f⟫_ℂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa (u (j, k)) f
  have hinj : Function.Injective (fun k : ℤ ↦ (j, k)) := Prod.mk_right_injective j
  have hsum_P : Summable (fun k : ℤ ↦ ‖⟪u (j, k), P f⟫_ℂ‖ ^ 2) :=
    (hu.summable (P f)).comp_injective hinj
  have hsum : Summable (fun k : ℤ ↦ ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) := by
    simpa only [hinner] using hsum_P
  refine ⟨hsum, ?_⟩
  calc
    (∑' k : ℤ, ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) = ∑' k : ℤ, ‖⟪u (j, k), P f⟫_ℂ‖ ^ 2 := by
      simp only [hinner]
    _ ≤ ∑' jk : ℤ × ℤ, ‖⟪u jk, P f⟫_ℂ‖ ^ 2 :=
      hsum_P.tsum_le_tsum_of_inj (fun k : ℤ ↦ (j, k)) hinj
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) (hu.summable (P f))
    _ ≤ Bu * ‖P f‖ ^ 2 := hu.tsum_le (P f)
    _ = Bu * ∫ ω in dyadicAnnulus au bu j, ‖(bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2 := by
      rw [norm_sq_bochnerFourierMultiplierCLM_indicator (measurableSet_dyadicAnnulus au bu j)
        hm_ae f]

/-- **Sobolev–Bessel bound for band-limited Bessel families**: if `(u_{j, k})` is a `Bu`-Bessel
family in `L²(ℝ; ℂ)` whose angular Fourier transforms vanish a.e. outside `dyadicAnnulus au bu j`
for `0 < au ≤ bu`, then for every `p ≥ 0` and `f ∈ L²(ℝ; ℂ) ∩ H^{p, 2}(ℝ; ℂ)` the weighted
coefficient family `(1 + 2 ^ (2 * max j 0) * au ^ 2) ^ p * ‖⟪u (j, k), f⟫_ℂ‖ ^ 2` is summable on
`ℤ × ℤ` with sum bounded by
`Bu * (⌊log₂(bu / au)⌋ + 1) * (1 + au ^ 2) ^ p * (2π) ^ (2p) * ‖f‖_{H^{p, 2}} ^ 2`. -/
theorem summable_and_tsum_one_add_zpow_max_rpow_mul_inner_sq_le
    {u : ℤ × ℤ → Lp (α := ℝ) ℂ 2 volume} {Bu au bu p : ℝ}
    (hu : InnerProductSpace.IsBesselFamily ℂ u Bu) (hau : 0 < au) (hab : au ≤ bu)
    (hsupp : ∀ j k : ℤ, ∀ᵐ ω ∂volume,
      ω ∉ dyadicAnnulus au bu j → (bochnerPlancherelEquiv ℝ ℂ (u (j, k))) ω = 0)
    (hp : 0 ≤ p) {f : Lp (α := ℝ) ℂ 2 volume}
    (hf : TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))) :
    Summable (fun jk : ℤ × ℤ ↦
        (1 + (2 : ℝ) ^ (2 * max jk.1 0) * au ^ 2) ^ p * ‖⟪u jk, f⟫_ℂ‖ ^ 2) ∧
      (∑' jk : ℤ × ℤ,
          (1 + (2 : ℝ) ^ (2 * max jk.1 0) * au ^ 2) ^ p * ‖⟪u jk, f⟫_ℂ‖ ^ 2) ≤
        Bu * ((⌊Real.log (bu / au) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) *
          (1 + au ^ 2) ^ p * (2 * Real.pi) ^ (2 * p) * ‖hf.toBesselPotentialSpace‖ ^ 2 := by
  let N₀ : ℝ := ((⌊Real.log (bu / au) / Real.log 2⌋₊ + 1 : ℕ) : ℝ)
  let w : ℤ → ℝ := fun j ↦ (1 + (2 : ℝ) ^ (2 * max j 0) * au ^ 2) ^ p
  let F : ℝ → ℝ := fun ω ↦ (1 + ω ^ 2) ^ p * ‖(bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2
  obtain ⟨hF_int, hF_le⟩ := integral_one_add_sq_rpow_mul_norm_bochnerPlancherel_le hp hf
  have hw_nonneg : ∀ j : ℤ, 0 ≤ w j := fun j ↦ by positivity
  have hF_nonneg : ∀ ω : ℝ, 0 ≤ F ω := fun ω ↦ by positivity
  have hrow_sum : ∀ j : ℤ, Summable (fun k : ℤ ↦ w j * ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) := fun j ↦
    (summable_and_tsum_slice_le hu hsupp f j).1.mul_left (w j)
  have hrow_le : ∀ j : ℤ,
      (∑' k : ℤ, w j * ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) ≤
        Bu * (1 + au ^ 2) ^ p * ∫ ω : ℝ, (dyadicAnnulus au bu j).indicator F ω := fun j ↦ by
    have hslice := (summable_and_tsum_slice_le hu hsupp f j).2
    have hf_int : IntegrableOn (fun ω : ℝ ↦ ‖(bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2)
        (dyadicAnnulus au bu j) volume :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
        (Lp.memLp _)).integrableOn
    calc
      (∑' k : ℤ, w j * ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) =
          w j * ∑' k : ℤ, ‖⟪u (j, k), f⟫_ℂ‖ ^ 2 := tsum_mul_left
      _ ≤ w j * (Bu * ∫ ω in dyadicAnnulus au bu j, ‖(bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hslice (hw_nonneg j)
      _ = Bu * ∫ ω in dyadicAnnulus au bu j, w j * ‖(bochnerPlancherelEquiv ℝ ℂ f) ω‖ ^ 2 := by
        rw [mul_left_comm (w j) Bu, ← integral_const_mul]
      _ ≤ Bu * ∫ ω in dyadicAnnulus au bu j, (1 + au ^ 2) ^ p * F ω := by
        refine mul_le_mul_of_nonneg_left ?_ hu.nonneg
        refine setIntegral_mono_on (hf_int.const_mul (w j))
          (hF_int.integrableOn.const_mul ((1 + au ^ 2) ^ p))
          (measurableSet_dyadicAnnulus au bu j) fun ω hω ↦ ?_
        dsimp only [w, F]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (one_add_zpow_max_mul_sq_rpow_le hp j (mem_dyadicAnnulus.mp hω).1 hau)
          (sq_nonneg _)
      _ = Bu * (1 + au ^ 2) ^ p * ∫ ω : ℝ, (dyadicAnnulus au bu j).indicator F ω := by
        rw [integral_const_mul, integral_indicator (measurableSet_dyadicAnnulus au bu j)]
        ring
  have hfin_le : ∀ S : Finset ℤ,
      (∑ j ∈ S, ∑' k : ℤ, w j * ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) ≤
        Bu * N₀ * (1 + au ^ 2) ^ p * ∫ ω : ℝ, F ω := fun S ↦ by
    have hind_int : ∀ j : ℤ, Integrable ((dyadicAnnulus au bu j).indicator F) volume := fun j ↦
      hF_int.indicator (measurableSet_dyadicAnnulus au bu j)
    have hind_sum_le :
        (∫ ω : ℝ, ∑ j ∈ S, (dyadicAnnulus au bu j).indicator F ω) ≤
          N₀ * ∫ ω : ℝ, F ω := by
      rw [← integral_const_mul]
      refine integral_mono_ae (integrable_finsetSum S fun j _ ↦ hind_int j)
        (hF_int.const_mul N₀) ?_
      filter_upwards [tsum_indicator_dyadicAnnulus_le_ae hau hab] with ω hω_ae
      rcases ne_or_eq ω 0 with hne | rfl
      · have hsum_ind :
            (∑ j ∈ S, (dyadicAnnulus au bu j).indicator F ω) =
              (∑ j ∈ S, (dyadicAnnulus au bu j).indicator (fun _ ↦ (1 : ℝ)) ω) * F ω := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hmem : ω ∈ dyadicAnnulus au bu j <;> simp [hmem]
        rw [hsum_ind]
        refine mul_le_mul_of_nonneg_right ?_ (hF_nonneg ω)
        exact ((summable_indicator_dyadicAnnulus hau hab hne).sum_le_tsum S
          fun j _ ↦ by by_cases hmem : ω ∈ dyadicAnnulus au bu j <;> simp [hmem]).trans hω_ae
      · have hnot : ∀ j : ℤ, (0 : ℝ) ∉ dyadicAnnulus au bu j := fun j hj ↦ by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ j * au := by positivity
          have h0 : (2 : ℝ) ^ j * au ≤ |(0 : ℝ)| := (mem_dyadicAnnulus.mp hj).1
          rw [abs_zero] at h0
          linarith
        have hsum_zero : (∑ j ∈ S, (dyadicAnnulus au bu j).indicator F 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hnot j) F
        rw [hsum_zero]
        positivity
    calc
      (∑ j ∈ S, ∑' k : ℤ, w j * ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) ≤
          ∑ j ∈ S, Bu * (1 + au ^ 2) ^ p * ∫ ω : ℝ, (dyadicAnnulus au bu j).indicator F ω :=
        Finset.sum_le_sum fun j _ ↦ hrow_le j
      _ = Bu * (1 + au ^ 2) ^ p * ∫ ω : ℝ, ∑ j ∈ S, (dyadicAnnulus au bu j).indicator F ω := by
        rw [← Finset.mul_sum, integral_finsetSum S fun j _ ↦ hind_int j]
      _ ≤ Bu * (1 + au ^ 2) ^ p * (N₀ * ∫ ω : ℝ, F ω) :=
        mul_le_mul_of_nonneg_left hind_sum_le (mul_nonneg hu.nonneg (by positivity))
      _ = Bu * N₀ * (1 + au ^ 2) ^ p * ∫ ω : ℝ, F ω := by ring
  have hcol_sum : Summable (fun j : ℤ ↦ ∑' k : ℤ, w j * ‖⟪u (j, k), f⟫_ℂ‖ ^ 2) :=
    summable_of_sum_le (fun j ↦ tsum_nonneg fun k ↦ mul_nonneg (hw_nonneg j) (sq_nonneg _)) hfin_le
  have hprod_sum : Summable (fun jk : ℤ × ℤ ↦ w jk.1 * ‖⟪u jk, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg fun jk ↦ mul_nonneg (hw_nonneg jk.1) (sq_nonneg _)).mpr
      ⟨hrow_sum, hcol_sum⟩
  refine ⟨hprod_sum, ?_⟩
  calc
    (∑' jk : ℤ × ℤ, w jk.1 * ‖⟪u jk, f⟫_ℂ‖ ^ 2) =
        ∑' j : ℤ, ∑' k : ℤ, w j * ‖⟪u (j, k), f⟫_ℂ‖ ^ 2 :=
      hprod_sum.tsum_prod' hrow_sum
    _ ≤ Bu * N₀ * (1 + au ^ 2) ^ p * ∫ ω : ℝ, F ω :=
      hcol_sum.tsum_le_of_sum_le hfin_le
    _ ≤ Bu * N₀ * (1 + au ^ 2) ^ p *
          ((2 * Real.pi) ^ (2 * p) * ‖hf.toBesselPotentialSpace‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hF_le
        (mul_nonneg (mul_nonneg hu.nonneg (by positivity)) (by positivity))
    _ = Bu * N₀ * (1 + au ^ 2) ^ p * (2 * Real.pi) ^ (2 * p) *
          ‖hf.toBesselPotentialSpace‖ ^ 2 := by ring

/-- Summability half of `summable_and_tsum_one_add_zpow_max_rpow_mul_inner_sq_le`. -/
theorem summable_one_add_zpow_max_rpow_mul_inner_sq
    {u : ℤ × ℤ → Lp (α := ℝ) ℂ 2 volume} {Bu au bu p : ℝ}
    (hu : InnerProductSpace.IsBesselFamily ℂ u Bu) (hau : 0 < au) (hab : au ≤ bu)
    (hsupp : ∀ j k : ℤ, ∀ᵐ ω ∂volume,
      ω ∉ dyadicAnnulus au bu j → (bochnerPlancherelEquiv ℝ ℂ (u (j, k))) ω = 0)
    (hp : 0 ≤ p) {f : Lp (α := ℝ) ℂ 2 volume}
    (hf : TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))) :
    Summable (fun jk : ℤ × ℤ ↦
      (1 + (2 : ℝ) ^ (2 * max jk.1 0) * au ^ 2) ^ p * ‖⟪u jk, f⟫_ℂ‖ ^ 2) :=
  (summable_and_tsum_one_add_zpow_max_rpow_mul_inner_sq_le hu hau hab hsupp hp hf).1

/-- `tsum` inequality half of `summable_and_tsum_one_add_zpow_max_rpow_mul_inner_sq_le`. -/
theorem tsum_one_add_zpow_max_rpow_mul_inner_sq_le
    {u : ℤ × ℤ → Lp (α := ℝ) ℂ 2 volume} {Bu au bu p : ℝ}
    (hu : InnerProductSpace.IsBesselFamily ℂ u Bu) (hau : 0 < au) (hab : au ≤ bu)
    (hsupp : ∀ j k : ℤ, ∀ᵐ ω ∂volume,
      ω ∉ dyadicAnnulus au bu j → (bochnerPlancherelEquiv ℝ ℂ (u (j, k))) ω = 0)
    (hp : 0 ≤ p) {f : Lp (α := ℝ) ℂ 2 volume}
    (hf : TemperedDistribution.MemSobolev p 2 (f : 𝓢'(ℝ, ℂ))) :
    (∑' jk : ℤ × ℤ,
        (1 + (2 : ℝ) ^ (2 * max jk.1 0) * au ^ 2) ^ p * ‖⟪u jk, f⟫_ℂ‖ ^ 2) ≤
      Bu * ((⌊Real.log (bu / au) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) *
        (1 + au ^ 2) ^ p * (2 * Real.pi) ^ (2 * p) * ‖hf.toBesselPotentialSpace‖ ^ 2 :=
  (summable_and_tsum_one_add_zpow_max_rpow_mul_inner_sq_le hu hau hab hsupp hp hf).2

end Lp

end MeasureTheory
