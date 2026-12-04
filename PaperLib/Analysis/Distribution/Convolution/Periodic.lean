module

public import PaperLib.Analysis.Distribution.Convolution.CompactSupport
public import PaperLib.Analysis.Distribution.Convolution.TemperedSequence

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Periodic Distributions and Fourier Series Convolution Algebra

This module formalizes the space $\mathcal{D}'_v(\mathbb{R})$ of $v$-periodic complex
distributions (`PaperLib.PeriodicDistribution`), smooth $v$-periodic partitions of unity on
$\mathbb{R}$, the Fourier series $\mathbb{C}$-linear isomorphism
$\mathcal{D}'_v(\mathbb{R}) \simeq_{\mathbb{C}} \mathcal{S}'(\mathbb{Z})$ with the tempered
sequence algebra `PaperLib.TemperedSequence` for every $v \neq 0$, and the induced periodic
convolution $\mathbb{C}$-algebra structure on $\mathcal{D}'_v(\mathbb{R})$ with identity given by
the $v$-periodic Dirac comb $\sum_{k \in \mathbb{Z}} \delta_{kv}$.

## Main declarations

* `PaperLib.PeriodicDistribution`, `PaperLib.PeriodicDistribution.unitPartition`: the
  $\mathbb{C}$-vector space $\mathcal{D}'_v(\mathbb{R})$ of $v$-periodic distributions and
  constructive smooth compactly supported $v$-periodic partitions of unity
  $\eta \in \mathcal{D}(\mathbb{R})$.
* `PaperLib.PeriodicDistribution.fourierCoeff`,
  `PaperLib.PeriodicDistribution.fourierCoeffSeq`,
  `PaperLib.PeriodicDistribution.ofTemperedSequence`,
  `PaperLib.PeriodicDistribution.fourierLinearEquiv`,
  `PaperLib.PeriodicDistribution.instCommRing`,
  `PaperLib.PeriodicDistribution.instAlgebra`,
  `PaperLib.PeriodicDistribution.diracComb`,
  `PaperLib.PeriodicDistribution.one_apply`,
  `PaperLib.PeriodicDistribution.fourierAlgEquiv`: Fourier series $\mathbb{C}$-algebra
  isomorphism $\mathcal{D}'_v(\mathbb{R}) \simeq_{\mathbb{C}} \mathcal{S}'(\mathbb{Z})$ for
  $v \neq 0$.
-/

public noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ### 1. Periodic Distributions `𝓓'_v(ℝ)` -/

namespace PaperLib

/-- Distributions `t : 𝓓'((⊤ : Opens ℝ), ℂ)` invariant under translation by `v` (`𝓓'_v(ℝ)`). -/
@[ext] structure PeriodicDistribution (v : ℝ) where
  /-- The underlying classical complex-valued distribution on `ℝ`. -/
  toDistribution : 𝓓'((⊤ : Opens ℝ), ℂ)
  /-- Translation invariance
  `PaperLib.Distribution.translateRealCLM (-v) toDistribution = toDistribution`. -/
  translateRealCLM_neg_eq : Distribution.translateRealCLM (-v) toDistribution = toDistribution

end PaperLib

namespace PaperLib.PeriodicDistribution

private def topTranslate (h : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := h) (mapsTo_univ _ _) φ
private lemma topTranslate_apply (h : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    topTranslate h φ x = φ (x - h) := TauCeti.translateTestFunction_apply (mapsTo_univ _ _) φ x
private lemma periodic_add_zsmul {α : Type*} {w : ℝ} {f : ℝ → α}
    (hf : ∀ x : ℝ, f (x + w) = f x) (x : ℝ) (k : ℤ) : f (x + (k : ℝ) * w) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show x + ((k + 1 : ℤ) : ℝ) * w = x + (k : ℝ) * w + w by push_cast; ring, hf]; exact ih
  | pred k ih =>
    rw [← ih, ← show x + ((-k - 1 : ℤ) : ℝ) * w + w = x + ((-k : ℤ) : ℝ) * w by push_cast; ring, hf]
private def zsmulCutoffIdx (v R r : ℝ) : ℤ := (Nat.ceil ((R + max r 0 + 1) / |v|) : ℤ)
private lemma abs_le_of_mem_closedBall {x r : ℝ} (hx : x ∈ Metric.closedBall (0 : ℝ) r) :
    |x| ≤ max r 0 := by
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add, Set.mem_Icc] at hx
  exact (abs_le.mpr hx).trans (le_max_left r 0)
private lemma notMem_tsupport_add_zsmul {v R r x : ℝ} (hv : v ≠ 0) (hx : |x| ≤ R)
    {g : ℝ → ℝ} (hg : tsupport g ⊆ Metric.closedBall 0 r) {k : ℤ}
    (hk : k ∉ Finset.Icc (-zsmulCutoffIdx v R r) (zsmulCutoffIdx v R r)) :
    x + (k : ℝ) * v ∉ tsupport g := by
  intro hmem; have hsub_abs := abs_le_of_mem_closedBall (hg hmem)
  have h1 : (|k| : ℝ) * |v| ≤ |x + (k : ℝ) * v| + |x| := by
    have h2 : |(k : ℝ) * v| ≤ |x + (k : ℝ) * v| + |x| := by
      calc |(k : ℝ) * v| = |(x + (k : ℝ) * v) - x| := by ring_nf
        _ ≤ |x + (k : ℝ) * v| + |x| := abs_sub _ _
    simpa [abs_mul, Int.cast_abs] using h2
  have hleN : |k| ≤ zsmulCutoffIdx v R r := by
    have hlt : (|k| : ℝ) < (R + max r 0 + 1) / |v| :=
      (lt_div_iff₀ (abs_pos.mpr hv)).mpr (by linarith)
    exact_mod_cast hlt.le.trans (Nat.le_ceil _)
  exact hk (Finset.mem_Icc.mpr (abs_le.mp hleN))

section Linear

variable {v : ℝ}

instance instCoeOutDistribution : CoeOut (PeriodicDistribution v) 𝓓'((⊤ : Opens ℝ), ℂ) :=
  ⟨toDistribution⟩
instance instFunLike : FunLike (PeriodicDistribution v) (𝓓((⊤ : Opens ℝ), ℝ)) ℂ where
  coe t φ := t.toDistribution φ; coe_injective _ _ h := PeriodicDistribution.ext (DFunLike.ext' h)
/-- `toDistribution` is injective on `PeriodicDistribution v`. -/
theorem toDistribution_injective :
    Function.Injective (toDistribution : PeriodicDistribution v → 𝓓'((⊤ : Opens ℝ), ℂ)) :=
  fun _ _ h ↦ PeriodicDistribution.ext h
@[simp, grind =] theorem toDistribution_apply (t : PeriodicDistribution v)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : t.toDistribution φ = t φ := rfl
@[simp] theorem toDistribution_mk (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : Distribution.translateRealCLM (-v) t = t) : toDistribution ⟨t, ht⟩ = t := rfl
@[simp, grind =] theorem mk_apply (t : 𝓓'((⊤ : Opens ℝ), ℂ))
    (ht : Distribution.translateRealCLM (-v) t = t) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    PeriodicDistribution.mk t ht φ = t φ := rfl
/-- Forward translation invariance `Distribution.translateRealCLM v t = t`. -/
theorem translateRealCLM_eq (t : PeriodicDistribution v) :
    Distribution.translateRealCLM v t.toDistribution = t.toDistribution := by
  conv_lhs => rw [← t.translateRealCLM_neg_eq]
  rw [← Distribution.translateRealCLM_add_apply, add_neg_cancel,
    Distribution.translateRealCLM_zero, ContinuousLinearMap.id_apply]
/-- Evaluating a `v`-periodic distribution on `y ↦ φ (y + v)` equals `t φ`. -/
theorem apply_translate_add (t : PeriodicDistribution v) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    t (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -v) (mapsTo_univ _ _) φ) =
      t φ := by
  have h := congrArg (fun s : 𝓓'((⊤ : Opens ℝ), ℂ) ↦ s φ) t.translateRealCLM_eq
  rwa [Distribution.translateRealCLM_apply] at h
/-- Evaluating a `v`-periodic distribution on `y ↦ φ (y - v)` equals `t φ`. -/
theorem apply_translate_sub (t : PeriodicDistribution v) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    t (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := v) (mapsTo_univ _ _) φ) =
      t φ := by
  have h := congrArg (fun s : 𝓓'((⊤ : Opens ℝ), ℂ) ↦ s φ) t.translateRealCLM_neg_eq
  rw [Distribution.translateRealCLM_apply] at h; rwa [neg_neg] at h
private lemma topTranslate_add (a b : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    topTranslate (a + b) φ = topTranslate a (topTranslate b φ) := by
  ext x; simp only [topTranslate_apply]; ring_nf
/-- For every `k : ℤ`, a `v`-periodic distribution satisfies `t (φ(· - k v)) = t φ`. -/
theorem apply_translate_zsmul (t : PeriodicDistribution v) (k : ℤ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    t (TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := (k : ℝ) * v)
        (mapsTo_univ _ _) φ) = t φ := by
  change t (topTranslate ((k : ℝ) * v) φ) = t φ
  induction k using Int.induction_on with
  | zero => rw [show topTranslate (((0 : ℤ) : ℝ) * v) φ = φ by ext x; simp [topTranslate_apply]]
  | succ k ih =>
    rw [show ((k + 1 : ℤ) : ℝ) * v = v + (k : ℝ) * v by push_cast; ring, topTranslate_add]
    exact (apply_translate_sub t _).trans ih
  | pred k ih =>
    rw [show ((-k - 1 : ℤ) : ℝ) * v = -v + ((-k : ℤ) : ℝ) * v by push_cast; ring, topTranslate_add]
    exact (apply_translate_add t _).trans ih
instance instZero : Zero (PeriodicDistribution v) := ⟨⟨0, map_zero _⟩⟩
instance instInhabited : Inhabited (PeriodicDistribution v) := ⟨0⟩
instance instAdd : Add (PeriodicDistribution v) :=
  ⟨fun t₁ t₂ ↦ ⟨t₁.1 + t₂.1, by rw [map_add, t₁.2, t₂.2]⟩⟩
instance instNeg : Neg (PeriodicDistribution v) := ⟨fun t ↦ ⟨-t.1, by rw [map_neg, t.2]⟩⟩
instance instSub : Sub (PeriodicDistribution v) :=
  ⟨fun t₁ t₂ ↦ ⟨t₁.1 - t₂.1, by rw [map_sub, t₁.2, t₂.2]⟩⟩
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ]
    [ContinuousConstSMul R ℂ] : SMul R (PeriodicDistribution v) :=
  ⟨fun r t ↦ ⟨r • t.1, by
    have hsmul : Distribution.translateRealCLM (-v) (r • t.1) =
        r • Distribution.translateRealCLM (-v) t.1 := by
      ext φ; simp only [Distribution.translateRealCLM_apply, smul_apply]
    rw [hsmul, t.2]⟩⟩
@[simp, grind =] theorem toDistribution_zero :
    (0 : PeriodicDistribution v).toDistribution = 0 := rfl
@[simp, grind =] theorem toDistribution_add (t₁ t₂ : PeriodicDistribution v) :
    (t₁ + t₂).toDistribution = t₁.toDistribution + t₂.toDistribution := rfl
@[simp, grind =] theorem toDistribution_neg (t : PeriodicDistribution v) :
    (-t).toDistribution = -t.toDistribution := rfl
@[simp, grind =] theorem toDistribution_sub (t₁ t₂ : PeriodicDistribution v) :
    (t₁ - t₂).toDistribution = t₁.toDistribution - t₂.toDistribution := rfl
@[simp, grind =] theorem toDistribution_smul {R : Type*} [Semiring R] [Module R ℂ]
    [SMulCommClass ℝ R ℂ] [ContinuousConstSMul R ℂ] (r : R) (t : PeriodicDistribution v) :
    (r • t).toDistribution = r • t.toDistribution := rfl
@[simp, grind =] theorem zero_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (0 : PeriodicDistribution v) φ = 0 := rfl
@[simp, grind =] theorem add_apply (t₁ t₂ : PeriodicDistribution v) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (t₁ + t₂) φ = t₁ φ + t₂ φ := rfl
@[simp, grind =] theorem neg_apply (t : PeriodicDistribution v) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (-t) φ = -t φ := rfl
@[simp, grind =] theorem sub_apply (t₁ t₂ : PeriodicDistribution v) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (t₁ - t₂) φ = t₁ φ - t₂ φ := rfl
@[simp, grind =] theorem smul_apply {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ]
    [ContinuousConstSMul R ℂ] (r : R) (t : PeriodicDistribution v) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (r • t) φ = r • t φ := rfl
instance instAddCommGroup : AddCommGroup (PeriodicDistribution v) :=
  toDistribution_injective.addCommGroup toDistribution rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [SMulCommClass ℝ R ℂ]
    [ContinuousConstSMul R ℂ] : Module R (PeriodicDistribution v) :=
  toDistribution_injective.module R ⟨⟨toDistribution, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
instance instIsScalarTower : IsScalarTower ℝ ℂ (PeriodicDistribution v) where
  smul_assoc r c t := toDistribution_injective (smul_assoc r c t.1)

end Linear

/-! ### 3. Smooth `v`-Periodic Partition of Unity on `ℝ` -/

section UnitPartition

private def baseBumpAux (v : ℝ) (hv : v ≠ 0) : {χ : 𝓓((⊤ : Opens ℝ), ℝ) //
      (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ (Set.Icc (-|v| / 2) (|v| / 2)), χ x = 1) ∧
      tsupport (χ : ℝ → ℝ) ⊆ Set.Ioo (-|v|) (|v|)} :=
  let hv_pos : 0 < |v| := abs_pos.mpr hv
  let h := TestFunction.exists_cutoff_tsupport_subset (Ω := (⊤ : Opens ℝ)) (n := ⊤)
    isCompact_Icc isOpen_Ioo (Icc_subset_Ioo (by linarith) (by linarith)) (subset_univ _)
  ⟨h.choose, h.choose_spec⟩
private def baseBump (v : ℝ) (hv : v ≠ 0) : 𝓓((⊤ : Opens ℝ), ℝ) := (baseBumpAux v hv).1
private lemma baseBump_translate_eq_zero {v R x : ℝ} (hv : v ≠ 0) (hxR : x ∈ Set.Icc (-R) R)
    {k : ℤ} (hk : k ∉ Finset.Icc (-zsmulCutoffIdx v |R| |v|) (zsmulCutoffIdx v |R| |v|)) :
    baseBump v hv (x - (k : ℝ) * v) = 0 := by
  refine image_eq_zero_of_notMem_tsupport ?_
  rw [show x - (k : ℝ) * v = x + ((-k : ℤ) : ℝ) * v by push_cast; ring]
  refine notMem_tsupport_add_zsmul hv (r := |v|) ((abs_le.mpr hxR).trans (le_abs_self R))
    (fun y hy ↦ ?_) (fun hk' ↦ hk (by rw [Finset.mem_Icc] at hk' ⊢; omega))
  have h := Set.mem_Ioo.mp ((baseBumpAux v hv).2.2.2 hy)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add]; exact ⟨h.1.le, h.2.le⟩
private lemma summable_baseBump_translate (v : ℝ) (hv : v ≠ 0) (x : ℝ) :
    Summable (fun k : ℤ ↦ baseBump v hv (x - (k : ℝ) * v)) :=
  summable_of_ne_finset_zero
    (s := Finset.Icc (-zsmulCutoffIdx v |x| |v|) (zsmulCutoffIdx v |x| |v|)) fun _ hk ↦
      baseBump_translate_eq_zero hv (abs_le.mp le_rfl) (by rwa [abs_abs])
private def baseBumpSum (v : ℝ) (hv : v ≠ 0) (x : ℝ) : ℝ :=
  ∑' k : ℤ, baseBump v hv (x - (k : ℝ) * v)
private lemma one_le_baseBumpSum (v : ℝ) (hv : v ≠ 0) (x : ℝ) : 1 ≤ baseBumpSum v hv x := by
  let k₀ : ℤ := round (x / v); have hv_pos : 0 < |v| := abs_pos.mpr hv
  have hround : |x / v - (k₀ : ℝ)| ≤ 1 / 2 := abs_sub_round (x / v)
  have habs : |x - (k₀ : ℝ) * v| ≤ |v| / 2 := by
    rw [show x - (k₀ : ℝ) * v = (x / v - (k₀ : ℝ)) * v by rw [sub_mul, div_mul_cancel₀ x hv],
      abs_mul]; nlinarith
  have hpair := abs_le.mp habs
  exact ((baseBumpAux v hv).2.2.1.self_of_nhdsSet _ ⟨by linarith, by linarith⟩).symm.trans_le
    ((summable_baseBump_translate v hv x).le_tsum k₀ fun k _ ↦ ((baseBumpAux v hv).2.1 _).1)

/-- Existence of a smooth compactly supported `v`-periodic partition of unity supported in
`(-|v|, |v|)` whose `vℤ`-translates sum to `1`. -/
theorem exists_unitPartition (v : ℝ) (hv : v ≠ 0) : ∃ η : 𝓓((⊤ : Opens ℝ), ℝ),
      tsupport (η : ℝ → ℝ) ⊆ Set.Ioo (-|v|) (|v|) ∧ (∀ x : ℝ, 0 ≤ η x) ∧
      (∀ x : ℝ, Summable (fun k : ℤ ↦ η (x - (k : ℝ) * v))) ∧
      (∀ x : ℝ, ∑' k : ℤ, η (x - (k : ℝ) * v) = 1) := by
  have hsum_cd : ContDiff ℝ ∞ (baseBumpSum v hv) := by
    rw [contDiff_iff_contDiffAt]; intro x₀; let R := |x₀| + 1
    refine (ContDiff.sum (s := Finset.Icc (-zsmulCutoffIdx v |R| |v|) (zsmulCutoffIdx v |R| |v|))
      fun k _ ↦ (baseBump v hv).contDiff.comp
        (contDiff_id.sub (contDiff_const (c := (k : ℝ) * v)))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds
      (by simp only [R]; linarith [abs_nonneg x₀, neg_le_abs x₀] : -R < x₀)
      (by simp only [R]; linarith [le_abs_self x₀] : x₀ < R)] with x hx
    exact tsum_eq_sum fun _ hk ↦ baseBump_translate_eq_zero hv (Ioo_subset_Icc_self hx) hk
  have hsum_sub (x : ℝ) (k : ℤ) : baseBumpSum v hv (x - (k : ℝ) * v) = baseBumpSum v hv x := by
    have hadd (y : ℝ) : baseBumpSum v hv (y + v) = baseBumpSum v hv y := by
      unfold baseBumpSum; rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]; refine tsum_congr fun j ↦ ?_
      simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]; congr 1; ring
    rw [show x - (k : ℝ) * v = x + ((-k : ℤ) : ℝ) * v by push_cast; ring]
    exact periodic_add_zsmul hadd x (-k)
  let η : 𝓓((⊤ : Opens ℝ), ℝ) :=
    { toFun x := baseBump v hv x / baseBumpSum v hv x
      contDiff' := (baseBump v hv).contDiff.div hsum_cd
        fun x ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_baseBumpSum v hv x))
      hasCompactSupport' := (baseBump v hv).hasCompactSupport.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢; exact left_ne_zero_of_mul hx
      tsupport_subset' _ _ := trivial }
  have hη_eq (x : ℝ) (k : ℤ) :
      η (x - (k : ℝ) * v) = baseBump v hv (x - (k : ℝ) * v) / baseBumpSum v hv x := by
    change baseBump v hv _ / baseBumpSum v hv _ = _; rw [hsum_sub]
  refine ⟨η, (closure_mono fun x hx ↦ ?_).trans (baseBumpAux v hv).2.2.2,
    fun x ↦ div_nonneg ((baseBumpAux v hv).2.1 x).1 (zero_le_one.trans (one_le_baseBumpSum v hv x)),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · change η x ≠ 0 at hx; rw [Function.mem_support]; intro h0
    exact hx (by
      change (baseBumpAux v hv).1 x / baseBumpSum v hv x = 0; rw [h0, zero_div])
  · simp_rw [hη_eq x, div_eq_mul_inv]; exact (summable_baseBump_translate v hv x).mul_right _
  · simp_rw [hη_eq x]; rw [tsum_div_const]
    exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_baseBumpSum v hv x)))

/-- Constructive smooth compactly supported `v`-periodic partition of unity
`η ∈ 𝓓((⊤ : Opens ℝ), ℝ)` supported in `(-|v|, |v|)` with `∑' k : ℤ, η (x - k * v) = 1`. -/
def unitPartition (v : ℝ) (hv : v ≠ 0) : 𝓓((⊤ : Opens ℝ), ℝ) := (exists_unitPartition v hv).choose
/-- The support of `PeriodicDistribution.unitPartition v hv` lies in `(-|v|, |v|)`. -/
theorem tsupport_unitPartition_subset_Ioo (v : ℝ) (hv : v ≠ 0) :
    tsupport (unitPartition v hv : ℝ → ℝ) ⊆ Set.Ioo (-|v|) (|v|) :=
  (exists_unitPartition v hv).choose_spec.1
/-- `unitPartition v hv` is pointwise nonnegative. -/
theorem unitPartition_nonneg (v : ℝ) (hv : v ≠ 0) (x : ℝ) : 0 ≤ unitPartition v hv x :=
  (exists_unitPartition v hv).choose_spec.2.1 x
/-- Summability of `k ↦ unitPartition v hv (x - k * v)` for every `x : ℝ`. -/
theorem summable_unitPartition_sub_zsmul (v : ℝ) (hv : v ≠ 0) (x : ℝ) :
    Summable (fun k : ℤ ↦ unitPartition v hv (x - (k : ℝ) * v)) :=
  (exists_unitPartition v hv).choose_spec.2.2.1 x
/-- Partition of unity property: `∑' k : ℤ, unitPartition v hv (x - k * v) = 1` for `x : ℝ`. -/
theorem tsum_unitPartition_sub_zsmul (v : ℝ) (hv : v ≠ 0) (x : ℝ) :
    ∑' k : ℤ, unitPartition v hv (x - (k : ℝ) * v) = 1 :=
  (exists_unitPartition v hv).choose_spec.2.2.2 x
private lemma periodic_sub_abs_of_periodic_add {α : Type*} {v : ℝ} {g : ℝ → α}
    (hg : ∀ x : ℝ, g (x + v) = g x) (x : ℝ) : g (x - |v|) = g x := by
  rcases le_or_gt 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0]; have h := hg (x - v); rw [sub_add_cancel] at h; exact h.symm
  · rw [abs_of_neg hv0, sub_neg_eq_add]; exact hg x

/-- Period-folding integral identity: for any continuous `v`-periodic function `g : ℝ → ℂ`,
integrating `unitPartition v hv * g` over `ℝ` equals `∫ x in (0 : ℝ)..|v|, g x`. -/
theorem integral_unitPartition_mul_eq_intervalIntegral (v : ℝ) (hv : v ≠ 0) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_per : ∀ x : ℝ, g (x + v) = g x) :
    ∫ x : ℝ, ((unitPartition v hv x : ℝ) : ℂ) * g x = ∫ x in (0 : ℝ)..|v|, g x := by
  have hv_pos : 0 < |v| := abs_pos.mpr hv
  let f : ℝ → ℂ := fun x ↦ ((unitPartition v hv x : ℝ) : ℂ) * g x
  let f_shift : ℝ → ℂ := fun u ↦ ((unitPartition v hv (u - |v|) : ℝ) : ℂ) * g u
  have hf_cont : Continuous f :=
    (Complex.ofRealCLM.continuous.comp (unitPartition v hv).continuous).mul hg_cont
  have hf_shift_cont : Continuous f_shift := (Complex.ofRealCLM.continuous.comp
    ((unitPartition v hv).continuous.comp (continuous_sub_right |v|))).mul hg_cont
  have hint_full : ∫ x : ℝ, f x = ∫ x in (-|v|)..|v|, f x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp [f, image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx (Ioo_subset_Ioc_self (tsupport_unitPartition_subset_Ioo v hv hmem))]
  have hint_shift : ∫ x in (-|v|)..(0 : ℝ), f x = ∫ u in (0 : ℝ)..|v|, f_shift u := by
    have hsub := intervalIntegral.integral_comp_add_right f (-|v|) (a := 0) (b := |v|)
    simp only [zero_add, add_neg_cancel] at hsub; rw [← hsub]
    exact intervalIntegral.integral_congr fun u _ ↦ by
      simp only [f, f_shift, ← sub_eq_add_neg, periodic_sub_abs_of_periodic_add hg_per u]
  rw [hint_full, ← intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _), hint_shift,
    ← intervalIntegral.integral_add
      (hf_shift_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [Set.uIcc_of_le hv_pos.le] at hu
  have hpart : ((unitPartition v hv (u - |v|) : ℝ) : ℂ) + ((unitPartition v hv u : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_add, add_comm]
    have htsum_abs : ∑' k : ℤ, unitPartition v hv (u - (k : ℝ) * |v|) = 1 := by
      rcases le_or_gt 0 v with hv0 | hv0
      · simpa [abs_of_nonneg hv0] using tsum_unitPartition_sub_zsmul v hv u
      · rw [← (Equiv.neg ℤ).tsum_eq]
        refine (tsum_congr fun k ↦ ?_).trans (tsum_unitPartition_sub_zsmul v hv u)
        simp only [Equiv.neg_apply, Int.cast_neg, abs_of_neg hv0]; congr 1; ring
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun k hk ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hk (by
        have hIoo := Set.mem_Ioo.mp (tsupport_unitPartition_subset_Ioo v hv hmem)
        rw [Set.mem_Icc] at hu
        have : k < 2 := by exact_mod_cast (by nlinarith : (k : ℝ) < 2)
        have : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith : (-1 : ℝ) < (k : ℝ))
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega)] at htsum_abs
    exact_mod_cast
      (by simpa using htsum_abs : unitPartition v hv u + unitPartition v hv (u - |v|) = 1)
  dsimp [f_shift, f]; rw [← add_mul, hpart, one_mul]

end UnitPartition

/-! ### 4. Fourier Analysis and Synthesis on `PeriodicDistribution v` -/

section FourierSeries

private def fourierExp (v : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (v : ℂ))
private lemma contDiff_fourierExp (v : ℝ) (n : ℤ) : ContDiff ℝ ∞ (fourierExp v n) :=
  Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _)
private lemma norm_fourierExp (v : ℝ) (n : ℤ) (x : ℝ) : ‖fourierExp v n x‖ = 1 := by
  unfold fourierExp; rw [Complex.norm_exp, show -2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) /
    (v : ℂ) = ((-2 * Real.pi * (n : ℝ) * x / v : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
private lemma norm_two_pi_mul_int_div (v : ℝ) (n : ℤ) :
    ‖2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)‖ = 2 * Real.pi * (|n| : ℝ) / |v| := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
private lemma hasDerivAt_fourierExp (v : ℝ) (n : ℤ) (x : ℝ) : HasDerivAt (fourierExp v n)
      ((-2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)) * fourierExp v n x) x := by
  unfold fourierExp
  have hlin : HasDerivAt (fun z : ℝ ↦ -2 * Real.pi * Complex.I * (n : ℂ) * (z : ℂ) / (v : ℂ))
      (-2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)) x := by
    simpa [mul_div_assoc] using
      (Complex.ofRealCLM.hasDerivAt.const_mul (-2 * Real.pi * Complex.I * (n : ℂ))).div_const
        (v : ℂ)
  exact ((Complex.hasDerivAt_exp _).comp x hlin).congr_deriv (by ring)
private lemma fourierExp_add_v (v : ℝ) (hv : v ≠ 0) (n : ℤ) (x : ℝ) :
    fourierExp v n (x + v) = fourierExp v n x := by
  unfold fourierExp
  rw [show -2 * Real.pi * Complex.I * (n : ℂ) * ((x + v : ℝ) : ℂ) / (v : ℂ) =
      -2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (v : ℂ) +
        (-n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hv]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private def cutoffProdTestFunction (v : ℝ) (hv : v ≠ 0) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) :
    𝓓((⊤ : Opens ℝ), ℂ) where
  toFun x := ((unitPartition v hv x : ℝ) : ℂ) * g x
  contDiff' := (Complex.ofRealCLM.contDiff.comp (unitPartition v hv).contDiff).mul hg
  hasCompactSupport' := (unitPartition v hv).hasCompactSupport.mono fun x hx ↦ by
    rw [Function.mem_support] at hx ⊢; exact Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx)
  tsupport_subset' _ _ := trivial
private lemma cutoffProdTestFunction_apply (v : ℝ) (hv : v ≠ 0) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (x : ℝ) : cutoffProdTestFunction v hv g hg x = ((unitPartition v hv x : ℝ) : ℂ) * g x := rfl
private lemma tsupport_cutoffProdTestFunction_subset (v : ℝ) (hv : v ≠ 0) (g : ℝ → ℂ)
    (hg : ContDiff ℝ ∞ g) : tsupport (cutoffProdTestFunction v hv g hg : ℝ → ℂ) ⊆
      tsupport (unitPartition v hv : ℝ → ℝ) := by
  refine closure_mono fun x hx ↦ ?_; dsimp only [cutoffProdTestFunction, TestFunction.coe_mk] at hx
  rw [Function.mem_support] at hx ⊢; exact Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx)
private lemma exists_unitPartition_leibniz_bound (v : ℝ) (hv : v ≠ 0) (N : ℕ) :
    ∃ Bsum : ℝ, 0 ≤ Bsum ∧ ∀ (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (A : ℝ), 0 ≤ A →
        (∀ m ≤ N, ∀ x : ℝ, ‖iteratedDeriv m g x‖ ≤ A) → ∀ i ≤ N, ∀ x : ℝ,
          ‖iteratedFDeriv ℝ i (cutoffProdTestFunction v hv g hg : ℝ → ℂ) x‖ ≤ Bsum * A := by
  have hη_bound : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : ℝ, ‖iteratedDeriv j (fun y : ℝ ↦ ((unitPartition v hv y : ℝ) : ℂ)) x‖ ≤ B := fun j ↦ by
    have hcd := Complex.ofRealCLM.contDiff.comp (unitPartition v hv).contDiff
    obtain ⟨B, hB⟩ := ((hcd.continuous_iteratedFDeriv
      (mod_cast le_top)).norm).bddAbove_range_of_hasCompactSupport
      ((((unitPartition v hv).hasCompactSupport.comp_left Complex.ofReal_zero).iteratedFDeriv
        j).comp_left norm_zero)
    exact ⟨max 0 B, le_max_left 0 B, fun x ↦ by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (hB (mem_range_self x)).trans (le_max_right 0 B)⟩
  choose B hB_nonneg hB using hη_bound
  refine ⟨∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * B j,
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j),
    fun g hg A _ hgA i hi x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show (cutoffProdTestFunction v hv g hg : ℝ → ℂ) =
      (⇑Complex.ofRealCLM ∘ ⇑(unitPartition v hv)) * g from rfl,
    iteratedDeriv_mul (((Complex.ofRealCLM.contDiff.comp (unitPartition v hv).contDiff).of_le
      (by exact_mod_cast le_top)).contDiffAt) ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hi)) fun _ _ _ ↦ norm_nonneg _).trans ?_)
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [norm_mul, Complex.norm_natCast]
  exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.choose_le_choose j hi) (hB j x)
    (norm_nonneg _) (Nat.cast_nonneg _)) (hgA (i - j) (by omega) x) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (hB_nonneg j))

/-- Smooth compactly supported complex Fourier mode test function
`x ↦ unitPartition v hv x * exp(-2π i n x / v)` in `𝓓((⊤ : Opens ℝ), ℂ)`. -/
@[expose] def fourierModeTestFunction (v : ℝ) (hv : v ≠ 0) (n : ℤ) : 𝓓((⊤ : Opens ℝ), ℂ) where
  toFun x := ((unitPartition v hv x : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (v : ℂ))
  contDiff' := (Complex.ofRealCLM.contDiff.comp (unitPartition v hv).contDiff).mul
    (Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _))
  hasCompactSupport' := (unitPartition v hv).hasCompactSupport.mono fun x hx ↦ by
    rw [Function.mem_support] at hx ⊢; exact Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx)
  tsupport_subset' _ _ := trivial
private lemma fourierModeTestFunction_eq_cutoffProd (v : ℝ) (hv : v ≠ 0) (n : ℤ) :
    fourierModeTestFunction v hv n =
      cutoffProdTestFunction v hv (fourierExp v n) (contDiff_fourierExp v n) := by ext x; rfl
@[simp, grind =] theorem fourierModeTestFunction_apply (v : ℝ) (hv : v ≠ 0) (n : ℤ) (x : ℝ) :
    fourierModeTestFunction v hv n x = ((unitPartition v hv x : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (v : ℂ)) := rfl

/-- The `n`-th Fourier coefficient of a `v`-periodic distribution `t : PeriodicDistribution v`. -/
@[expose] def fourierCoeff (v : ℝ) (hv : v ≠ 0) (t : PeriodicDistribution v) (n : ℤ) : ℂ :=
  t.toDistribution.complexPairing (fourierModeTestFunction v hv n)
theorem fourierCoeff_def (v : ℝ) (hv : v ≠ 0) (t : PeriodicDistribution v) (n : ℤ) :
    fourierCoeff v hv t n = t.toDistribution.complexPairing (fourierModeTestFunction v hv n) := rfl
@[simp] theorem fourierCoeff_zero (v : ℝ) (hv : v ≠ 0) (n : ℤ) : fourierCoeff v hv 0 n = 0 := by
  simp [fourierCoeff_def, Distribution.complexPairing_apply]
theorem fourierCoeff_add (v : ℝ) (hv : v ≠ 0) (t₁ t₂ : PeriodicDistribution v) (n : ℤ) :
    fourierCoeff v hv (t₁ + t₂) n = fourierCoeff v hv t₁ n + fourierCoeff v hv t₂ n := by
  simp [fourierCoeff_def, Distribution.complexPairing_add]
theorem fourierCoeff_smul (v : ℝ) (hv : v ≠ 0) (c : ℂ) (t : PeriodicDistribution v) (n : ℤ) :
    fourierCoeff v hv (c • t) n = c * fourierCoeff v hv t n := by
  simp [fourierCoeff_def, Distribution.complexPairing_smul]
private lemma iteratedDeriv_exp_const_mul (c : ℂ) : ∀ (m : ℕ) (x : ℝ),
    iteratedDeriv m (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) x = c ^ m * Complex.exp (c * (x : ℂ))
  | 0, x => by simp
  | m + 1, x => by
    have hcd : ContDiff ℝ ∞ (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    rw [iteratedDeriv_succ', show deriv (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) =
        fun y : ℝ ↦ c * Complex.exp (c * (y : ℂ)) from funext fun y ↦
      ((Complex.hasDerivAt_exp _).comp y (Complex.ofRealCLM.hasDerivAt.const_mul c)).congr_deriv
        (by simp [mul_comm]) |>.deriv,
      iteratedDeriv_const_mul _ ((hcd.of_le (by exact_mod_cast le_top)).contDiffAt),
      iteratedDeriv_exp_const_mul c m x]; ring
private lemma iteratedDeriv_fourierExp (v : ℝ) (n : ℤ) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fourierExp v n) x =
      (-2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)) ^ m * fourierExp v n x := by
  unfold fourierExp
  have hfun : (fun y : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ) / (v : ℂ))) =
      fun y : ℝ ↦ Complex.exp ((-2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)) * (y : ℂ)) :=
    funext fun y ↦ by ring_nf
  rw [hfun, iteratedDeriv_exp_const_mul]; ring_nf
private lemma norm_iteratedDeriv_fourierExp_le (v : ℝ) (hv : v ≠ 0) (n : ℤ) (m : ℕ) (x : ℝ) :
    ‖iteratedDeriv m (fourierExp v n) x‖ ≤ ((2 * Real.pi / |v| + 1) * (2 + (|n| : ℝ))) ^ m := by
  rw [iteratedDeriv_fourierExp, norm_mul, norm_fourierExp, mul_one, norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
  rw [show -2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ) =
      -(2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)) by ring,
    norm_neg, norm_two_pi_mul_int_div, show 2 * Real.pi * (|n| : ℝ) / |v| =
      (2 * Real.pi / |v|) * (|n| : ℝ) by ring]
  have hn0 : (0 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast abs_nonneg n
  have hpi0 : 0 ≤ 2 * Real.pi / |v| := by positivity
  nlinarith [abs_pos.mpr hv]

/-- Polynomial growth bound on the Fourier coefficients `fourierCoeff v hv t n`. -/
theorem exists_norm_fourierCoeff_le (v : ℝ) (hv : v ≠ 0) (t : PeriodicDistribution v) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℤ, ‖fourierCoeff v hv t n‖ ≤ (2 + (|n| : ℝ)) ^ k := by
  let K : Compacts ℝ :=
    ⟨tsupport (unitPartition v hv : ℝ → ℝ), (unitPartition v hv).hasCompactSupport⟩
  obtain ⟨N, C, _, ht_bound⟩ :=
    t.toDistribution.exists_norm_complexPairing_le (K := K) (subset_univ _)
  obtain ⟨Bsum, hBsum, hleib⟩ := exists_unitPartition_leibniz_bound v hv N
  let C_α : ℝ := 2 * Real.pi / |v| + 1
  have hC_α : 1 ≤ C_α := by dsimp [C_α]; linarith [show 0 ≤ 2 * Real.pi / |v| by positivity]
  let K₀ : ℝ := C * Bsum * C_α ^ N
  obtain ⟨k₀, _, hk₀⟩ :=
    (TemperedSequence.ofBounded (fun _ ↦ (K₀ : ℂ)) fun _ ↦ le_rfl).exists_growth_bound
  refine ⟨N + k₀, by omega, fun n ↦ ?_⟩
  let A_n : ℝ := C_α ^ N * (2 + (|n| : ℝ)) ^ N
  have hn0 : (0 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast abs_nonneg n
  have hA_n : 0 ≤ A_n := by dsimp [A_n]; positivity
  rw [fourierCoeff_def, fourierModeTestFunction_eq_cutoffProd]
  have hpair := ht_bound _ (tsupport_cutoffProdTestFunction_subset v hv _ _)
    (Bsum * A_n) (mul_nonneg hBsum hA_n)
    (hleib (fourierExp v n) (contDiff_fourierExp v n) A_n hA_n fun m hm x ↦
      (norm_iteratedDeriv_fourierExp_le v hv n m x).trans
        ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC_α (by linarith)) hm).trans_eq
          (mul_pow _ _ N)))
  have hK₀_le : K₀ ≤ (2 + (|n| : ℝ)) ^ k₀ :=
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self K₀ : K₀ ≤ ‖(K₀ : ℂ)‖).trans
      (hk₀ n)
  calc ‖t.toDistribution.complexPairing _‖ ≤ C * (Bsum * A_n) := hpair
    _ = K₀ * (2 + (|n| : ℝ)) ^ N := by simp only [K₀, A_n]; ring
    _ ≤ (2 + (|n| : ℝ)) ^ k₀ * (2 + (|n| : ℝ)) ^ N :=
        mul_le_mul_of_nonneg_right hK₀_le (by positivity)
    _ = (2 + (|n| : ℝ)) ^ (N + k₀) := by rw [pow_add, mul_comm]

/-- Bundled Fourier coefficient sequence `fourierCoeffSeq v hv t : TemperedSequence`. -/
@[expose] def fourierCoeffSeq (v : ℝ) (hv : v ≠ 0) (t : PeriodicDistribution v) :
    TemperedSequence := ⟨fourierCoeff v hv t, exists_norm_fourierCoeff_le v hv t⟩
@[simp, grind =] theorem fourierCoeffSeq_apply (v : ℝ) (hv : v ≠ 0) (t : PeriodicDistribution v)
    (n : ℤ) : fourierCoeffSeq v hv t n = fourierCoeff v hv t n := rfl
private def fourierTransformTest (v : ℝ) (n : ℤ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℂ :=
  ∫ x : ℝ, (φ x : ℂ) * fourierExp v (-n) x
private lemma integrable_test_mul_fourierExp (v : ℝ) (n : ℤ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Integrable (fun x : ℝ ↦ (φ x : ℂ) * fourierExp v (-n) x) :=
  ((Complex.ofRealCLM.continuous.comp φ.continuous).mul
    (contDiff_fourierExp v (-n)).continuous).integrable_of_hasCompactSupport
    ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
private lemma fourierTransformTest_add (v : ℝ) (n : ℤ) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    fourierTransformTest v n (φ + ψ) =
      fourierTransformTest v n φ + fourierTransformTest v n ψ := by
  simpa [fourierTransformTest, add_mul] using MeasureTheory.integral_add
    (integrable_test_mul_fourierExp v n φ) (integrable_test_mul_fourierExp v n ψ)
private lemma fourierTransformTest_smul (v : ℝ) (n : ℤ) (c : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    fourierTransformTest v n (c • φ) = (c : ℂ) * fourierTransformTest v n φ := by
  simpa [fourierTransformTest, mul_assoc] using
    MeasureTheory.integral_const_mul (c : ℂ) (fun x : ℝ ↦ (φ x : ℂ) * fourierExp v (-n) x)
private lemma coe_iterate_lineDerivOp_one (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∀ m : ℕ, (((lineDerivOp (1 : ℝ))^[m] φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) =
      iteratedDeriv m (φ : ℝ → ℝ)
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply, iteratedDeriv_succ',
      coe_iterate_lineDerivOp_one (∂_{(1 : ℝ)} φ) m,
      funext (_root_.TestFunction.lineDerivOp_one_apply_eq_deriv φ)]
private lemma tsupport_iterate_deriv_subset (f : ℝ → ℝ) :
    ∀ m : ℕ, tsupport (iteratedDeriv m f) ⊆ tsupport f
  | 0 => by simp
  | m + 1 => by
    rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans (tsupport_iterate_deriv_subset f m)
private lemma fourierTransformTest_eq_intervalIntegral (v : ℝ) (n : ℤ) {R : ℝ} (hR : -R ≤ R)
    {ψ : 𝓓((⊤ : Opens ℝ), ℝ)} (hsupp : tsupport (ψ : ℝ → ℝ) ⊆ Set.Ioo (-R) R) :
    fourierTransformTest v n ψ = ∫ x in (-R)..R, (ψ x : ℂ) * fourierExp v (-n) x := by
  unfold fourierTransformTest; rw [intervalIntegral.integral_of_le hR]
  refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (Ioo_subset_Ioc_self (hsupp h))]
private lemma fourierTransformTest_ibp (v : ℝ) (hv : v ≠ 0) {n : ℤ} (hn : n ≠ 0)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : fourierTransformTest v n φ =
      (-(2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)))⁻¹ *
        fourierTransformTest v n (∂_{(1 : ℝ)} φ) := by
  let α : ℂ := 2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)
  have hα : α ≠ 0 := by simp [α, hv, hn, Real.pi_ne_zero]
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ); let R := max r 0 + 1
  have hR : -R ≤ R := by dsimp [R]; linarith [le_max_right r 0]
  have hsupp_Ioo : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioo (-R) R := fun x hx ↦ by
    have hx' := abs_le.mp (abs_le_of_mem_closedBall (hr hx))
    exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
  have hsupp_dIoo : tsupport ((∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) ⊆ Set.Ioo (-R) R :=
    fun x hx ↦ hsupp_Ioo (tsupport_deriv_subset
      ((funext (_root_.TestFunction.lineDerivOp_one_apply_eq_deriv φ)) ▸ hx))
  have hφ_bdry (s : ℝ) (hs : s ∉ Set.Ioo (-R) R) : φ s = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hsupp_Ioo h)
  have hd_u : ∀ x ∈ Set.uIcc (-R) R,
      HasDerivAt (fun y : ℝ ↦ (φ y : ℂ)) (((∂_{(1 : ℝ)} φ) x : ℂ)) x := fun x _ ↦ by
    have h1 := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := x)).hasDerivAt
    refine ((Complex.ofRealCLM.hasDerivAt (x := φ x)).scomp x h1).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one, mul_one,
      _root_.TestFunction.lineDerivOp_one_apply_eq_deriv]
  have hd_exp : ∀ x ∈ Set.uIcc (-R) R,
      HasDerivAt (fourierExp v (-n)) (α * fourierExp v (-n) x) x := fun x _ ↦ by
    convert hasDerivAt_fourierExp v (-n) x using 2; simp only [α, Int.cast_neg]; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_u hd_exp
    ((Complex.ofRealCLM.continuous.comp (∂_{(1 : ℝ)} φ).continuous).intervalIntegrable _ _)
    ((continuous_const.mul (contDiff_fourierExp v (-n)).continuous).intervalIntegrable _ _)
  simp only [hφ_bdry R (by simp), hφ_bdry (-R) (by simp), Complex.ofReal_zero, zero_mul,
    sub_self] at hibp
  have hmul_α : α * fourierTransformTest v n φ = -fourierTransformTest v n (∂_{(1 : ℝ)} φ) := by
    rw [fourierTransformTest_eq_intervalIntegral v n hR hsupp_Ioo,
      fourierTransformTest_eq_intervalIntegral v n hR hsupp_dIoo,
      ← intervalIntegral.integral_const_mul,
      show (fun x : ℝ ↦ α * ((φ x : ℂ) * fourierExp v (-n) x)) =
        fun x : ℝ ↦ (φ x : ℂ) * (α * fourierExp v (-n) x) by ext x; ring, hibp]; ring
  calc fourierTransformTest v n φ = α⁻¹ * (α * fourierTransformTest v n φ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
    _ = (-α)⁻¹ * fourierTransformTest v n (∂_{(1 : ℝ)} φ) := by rw [hmul_α]; ring
private lemma fourierTransformTest_iterate_ibp (v : ℝ) (hv : v ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    ∀ (m : ℕ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)), fourierTransformTest v n φ =
        (-(2 * Real.pi * Complex.I * (n : ℂ) / (v : ℂ)))⁻¹ ^ m *
          fourierTransformTest v n ((lineDerivOp (1 : ℝ))^[m] φ)
  | 0, φ => by simp
  | m + 1, φ => by
    rw [fourierTransformTest_iterate_ibp v hv hn m φ, Function.iterate_succ_apply',
      fourierTransformTest_ibp v hv hn ((lineDerivOp (1 : ℝ))^[m] φ)]; ring
private lemma norm_fourierTransformTest_le_of_tsupport_subset (v : ℝ) (n : ℤ)
    {K : Set ℝ} (hK : IsCompact K) {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφK : tsupport (φ : ℝ → ℝ) ⊆ K) {B : ℝ} (hφB : ∀ x : ℝ, |φ x| ≤ B) :
    ‖fourierTransformTest v n φ‖ ≤ volume.real K * B := by
  unfold fourierTransformTest
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφK hmem)]]
  refine (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := B) hK.measure_lt_top
    fun x _ ↦ ?_).trans_eq (mul_comm _ _)
  rw [norm_mul, norm_fourierExp, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hφB x
private lemma norm_fourierTransformTest_decay (v : ℝ) (hv : v ≠ 0) {n : ℤ} (hn : n ≠ 0)
    (m : ℕ) {K : Set ℝ} (hK : IsCompact K) {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφK : tsupport (φ : ℝ → ℝ) ⊆ K) {B : ℝ}
    (hφB : ∀ x : ℝ, |iteratedDeriv m (φ : ℝ → ℝ) x| ≤ B) : ‖fourierTransformTest v n φ‖ ≤
      (|v| / (2 * Real.pi * (|n| : ℝ))) ^ m * (volume.real K * B) := by
  rw [fourierTransformTest_iterate_ibp v hv hn m φ, norm_mul, norm_pow, norm_inv, norm_neg,
    norm_two_pi_mul_int_div, inv_div]
  have hcoe_iter := coe_iterate_lineDerivOp_one φ m
  exact mul_le_mul_of_nonneg_left (norm_fourierTransformTest_le_of_tsupport_subset v n hK
    (hcoe_iter.symm ▸ (tsupport_iterate_deriv_subset _ m).trans hφK)
    fun x ↦ (congrFun hcoe_iter x).symm ▸ hφB x) (by positivity)
private def testSupSeminorm (K : Compacts ℝ) (m : ℕ) (f : 𝓓^{⊤}_{K}(ℝ, ℝ)) : ℝ :=
  ((Finset.range (m + 1)).sup fun i ↦ ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K i) f
private lemma abs_iteratedDeriv_le_testSupSeminorm (K : Compacts ℝ) (m : ℕ)
    (f : 𝓓^{⊤}_{K}(ℝ, ℝ)) {j : ℕ} (hj : j ≤ m) (x : ℝ) :
    |iteratedDeriv j (f : ℝ → ℝ) x| ≤ testSupSeminorm K m f := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (f := f) (by simp)).trans
    (Seminorm.le_def.mp (Finset.le_sup
      (f := fun i ↦ ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K i)
      (Finset.mem_range.mpr (by omega))) f)
private lemma continuous_testSupSeminorm (K : Compacts ℝ) :
    ∀ m : ℕ, Continuous (testSupSeminorm K m)
  | 0 => by
    rw [show testSupSeminorm K 0 = ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K 0 by
      ext f; simp [testSupSeminorm]]
    exact (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K).continuous_seminorm 0
  | m + 1 => by
    rw [show testSupSeminorm K (m + 1) =
        fun f ↦ testSupSeminorm K m f ⊔ ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K (m + 1) f by
      ext f; simp [testSupSeminorm, Finset.range_add_one, sup_comm]]
    exact (continuous_testSupSeminorm K m).sup
      ((ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K).continuous_seminorm (m + 1))
private lemma exists_testFunction_deriv_bound (m : ℕ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ x : ℝ, |iteratedDeriv j (φ : ℝ → ℝ) x| ≤ B := by
  let K : Compacts ℝ := ⟨tsupport (φ : ℝ → ℝ), φ.hasCompactSupport⟩
  let fK : 𝓓^{⊤}_{K}(ℝ, ℝ) := ⟨φ, φ.contDiff, fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx⟩
  exact ⟨testSupSeminorm K m fK, apply_nonneg _ _,
    fun j hj x ↦ abs_iteratedDeriv_le_testSupSeminorm K m fK hj x⟩
private lemma int_abs_pow_cancel {n : ℤ} (hn : n ≠ 0) (k : ℕ) :
    (|n| : ℝ) ^ k * ((|n| : ℝ) ^ (k + 2))⁻¹ = ((n : ℝ) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < (|n| : ℝ) := by exact_mod_cast abs_pos.mpr hn
  rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hn_pos.ne'), one_mul]
  congr 1; exact_mod_cast sq_abs n
private lemma summable_int_inv_sq_ite (c₀ C : ℝ) :
    Summable (fun m : ℤ ↦ if m = 0 then c₀ else C * ((m : ℝ) ^ 2)⁻¹) := by
  have hbase : Summable (fun m : ℤ ↦ C * ((m : ℝ) ^ 2)⁻¹) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).const_smul C |>.congr fun _ ↦ by simp [one_div]
  have hdelta : Summable (fun m : ℤ ↦ if m = 0 then c₀ - C * (((0 : ℤ) : ℝ) ^ 2)⁻¹ else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp only [Finset.mem_singleton] at hm; simp [hm]
  refine (hbase.add hdelta).congr fun m ↦ ?_; by_cases hm : m = 0 <;> simp [hm]
private lemma exists_summable_majorant_ofTemperedSequence (v : ℝ) (hv : v ≠ 0)
    (a : TemperedSequence) (K : Compacts ℝ) : ∃ (m : ℕ) (u : ℤ → ℝ), Summable u ∧
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ K →
        ∀ B : ℝ, (∀ j ≤ m, ∀ x : ℝ, |iteratedDeriv j (φ : ℝ → ℝ) x| ≤ B) →
        ∀ n : ℤ, ‖a n * fourierTransformTest v n φ‖ ≤ u n * B := by
  obtain ⟨k, _, hk⟩ := a.exists_growth_bound; let m := k + 2
  let C_geom : ℝ := (|v| / (2 * Real.pi)) ^ m * 3 ^ k * volume.real (K : Set ℝ)
  refine ⟨m, _, summable_int_inv_sq_ite (‖a 0‖ * volume.real (K : Set ℝ)) C_geom,
    fun φ hφK B hφB n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte, norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_fourierTransformTest_le_of_tsupport_subset v 0
      K.isCompact hφK fun x ↦ by simpa using hφB 0 (Nat.zero_le m) x) (norm_nonneg _)).trans_eq
      (by ring)
  · simp only [hn, ↓reduceIte, norm_mul]
    have hbase_le : 2 + (|n| : ℝ) ≤ 3 * (|n| : ℝ) := by
      have : (1 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast Int.one_le_abs hn
      linarith
    calc ‖a n‖ * ‖fourierTransformTest v n φ‖ ≤ (3 ^ k * (|n| : ℝ) ^ k) *
            ((|v| / (2 * Real.pi * (|n| : ℝ))) ^ m * (volume.real (K : Set ℝ) * B)) :=
          mul_le_mul ((hk n).trans ((pow_le_pow_left₀ (by positivity) hbase_le k).trans_eq
            (mul_pow 3 _ k))) (norm_fourierTransformTest_decay v hv hn m K.isCompact hφK
              (hφB m le_rfl)) (norm_nonneg _) (by positivity)
      _ = C_geom * ((n : ℝ) ^ 2)⁻¹ * B := by
          rw [div_mul_eq_div_div, div_pow, div_eq_mul_inv, show (3 ^ k * (|n| : ℝ) ^ k) *
            ((|v| / (2 * Real.pi)) ^ m * ((|n| : ℝ) ^ m)⁻¹ * (volume.real (K : Set ℝ) * B)) =
            C_geom * ((|n| : ℝ) ^ k * ((|n| : ℝ) ^ m)⁻¹) * B by simp only [C_geom]; ring,
            int_abs_pow_cancel hn k]
private lemma summable_a_mul_fourierTransformTest (v : ℝ) (hv : v ≠ 0) (a : TemperedSequence)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : Summable (fun n : ℤ ↦ a n * fourierTransformTest v n φ) := by
  let K : Compacts ℝ := ⟨tsupport (φ : ℝ → ℝ), φ.hasCompactSupport⟩
  obtain ⟨m, u, hu, hbound⟩ := exists_summable_majorant_ofTemperedSequence v hv a K
  obtain ⟨B, _, hB⟩ := exists_testFunction_deriv_bound m φ
  exact Summable.of_norm_bounded (hu.mul_right B) fun n ↦ hbound φ Subset.rfl B hB n
private lemma fourierTransformTest_eq_integral (v : ℝ) (n : ℤ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    fourierTransformTest v n φ = ∫ x : ℝ, (φ x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (v : ℂ)) := by
  unfold fourierTransformTest fourierExp; congr 3; ext x; push_cast; ring_nf

/-- Summability of the Fourier series `n ↦ a n * ∫ x, (φ x : ℂ) * exp(2π i n x / v)`. -/
theorem summable_ofTemperedSequence (v : ℝ) (hv : v ≠ 0) (a : TemperedSequence)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Summable (fun n : ℤ ↦ a n * ∫ x : ℝ, (φ x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (v : ℂ))) := by
  simpa only [fourierTransformTest_eq_integral] using summable_a_mul_fourierTransformTest v hv a φ
private def ofTemperedLM (v : ℝ) (hv : v ≠ 0) (a : TemperedSequence) :
    𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ where
  toFun φ := (((|v| : ℝ) : ℂ))⁻¹ * ∑' n : ℤ, a n * fourierTransformTest v n φ
  map_add' φ ψ := by
    simp_rw [fourierTransformTest_add, mul_add]
    rw [(summable_a_mul_fourierTransformTest v hv a φ).tsum_add
      (summable_a_mul_fourierTransformTest v hv a ψ), mul_add]
  map_smul' c φ := by
    simp_rw [fourierTransformTest_smul, show ∀ n : ℤ,
      a n * ((c : ℂ) * fourierTransformTest v n φ) =
        (c : ℂ) * (a n * fourierTransformTest v n φ) from fun _ ↦ by ring,
      tsum_mul_left, RingHom.id_apply, Complex.real_smul]; ring

private lemma continuous_supportedIn_of_bound (K : Compacts ℝ)
    (L : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ f : 𝓓^{⊤}_{K}(ℝ, ℝ), ‖L (TestFunction.ofSupportedIn (subset_univ _) f)‖ ≤
      C * (ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K 0) f) :
    Continuous (fun f : 𝓓^{⊤}_{K}(ℝ, ℝ) ↦ L (TestFunction.ofSupportedIn (subset_univ _) f)) := by
  rw [continuous_iff_continuousAt]; intro f₀
  change Filter.Tendsto _ _ _; rw [Metric.tendsto_nhds]; intro ε hε
  let s0 := ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ K 0
  have hs0 : Continuous (fun f : 𝓓^{⊤}_{K}(ℝ, ℝ) ↦ s0 (f - f₀)) :=
    ((ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K).continuous_seminorm 0).comp
      (continuous_id.sub continuous_const)
  filter_upwards [(isOpen_lt hs0 (continuous_const (y := ε / (C + 1)))).mem_nhds
    (by dsimp [s0]; rw [sub_self, map_zero]; positivity)] with f hf
  rw [dist_eq_norm, ← map_sub,
    show TestFunction.ofSupportedIn (subset_univ _) f -
      TestFunction.ofSupportedIn (subset_univ _) f₀ =
      TestFunction.ofSupportedIn (subset_univ _) (f - f₀) by ext; rfl]
  calc ‖L (TestFunction.ofSupportedIn (subset_univ _) (f - f₀))‖ ≤ C * s0 (f - f₀) := hbound _
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hf) hC
    _ < (C + 1) * (ε / (C + 1)) := by nlinarith [show 0 < ε / (C + 1) by positivity]
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Existence of the Fourier synthesis periodic distribution for `a : TemperedSequence`. -/
public theorem exists_ofTemperedSequence (v : ℝ) (hv : v ≠ 0) (a : TemperedSequence) :
    ∃ t : PeriodicDistribution v, ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      t φ = (((|v| : ℝ) : ℂ))⁻¹ * ∑' n : ℤ, a n * ∫ x : ℝ, (φ x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (v : ℂ)) := by
  have hcont0 : Continuous ⇑(ofTemperedLM v hv a) := by
    rw [TestFunction.continuous_iff_continuous_comp]; intro K _
    obtain ⟨m, u, hu, hbound⟩ := exists_summable_majorant_ofTemperedSequence v hv a K
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun f₀ ↦ ?_)
    let B₀ : ℝ := testSupSeminorm K m f₀ + 1
    refine (continuousOn_tsum (u := fun n ↦ u n * B₀) (fun n ↦ ?_) (hu.mul_right B₀)
      fun n f hf ↦ hbound (TestFunction.ofSupportedIn (subset_univ _) f) f.tsupport_subset B₀
        (fun j hj x ↦ (abs_iteratedDeriv_le_testSupSeminorm K m f hj x).trans (le_of_lt hf))
        n).continuousAt ((isOpen_lt (continuous_testSupSeminorm K m) continuous_const).mem_nhds
          (by simp [B₀]))
    let Ln : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ :=
      { toFun φ := a n * fourierTransformTest v n φ
        map_add' φ ψ := by rw [fourierTransformTest_add, mul_add]
        map_smul' c φ := by
          rw [fourierTransformTest_smul, RingHom.id_apply, Complex.real_smul]; ring }
    exact (continuous_supportedIn_of_bound K Ln (‖a n‖ * volume.real (K : Set ℝ)) (by positivity)
      fun f ↦ by
        change ‖a n * fourierTransformTest v n (TestFunction.ofSupportedIn (subset_univ _) f)‖ ≤ _
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left (norm_fourierTransformTest_le_of_tsupport_subset v n
          K.isCompact f.tsupport_subset fun x ↦ ?_) (norm_nonneg _)
        rw [← Real.norm_eq_abs]; exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ).continuousOn
  let t₀ : 𝓓'((⊤ : Opens ℝ), ℂ) := { toLinearMap := ofTemperedLM v hv a, cont := hcont0 }
  refine ⟨⟨t₀, ?_⟩, fun φ ↦ ?_⟩
  · ext φ; rw [Distribution.translateRealCLM_apply]
    change (((|v| : ℝ) : ℂ))⁻¹ *
        ∑' n : ℤ, a n * fourierTransformTest v n (topTranslate (-(-v)) φ) =
      (((|v| : ℝ) : ℂ))⁻¹ * ∑' n : ℤ, a n * fourierTransformTest v n φ
    rw [neg_neg]; congr 1; refine tsum_congr (α := ℂ) (β := ℤ) fun n ↦ ?_; congr 1
    unfold fourierTransformTest
    rw [show (fun x : ℝ ↦ (topTranslate v φ x : ℂ) * fourierExp v (-n) x) =
        fun x : ℝ ↦ (φ (x - v) : ℂ) * fourierExp v (-n) (x - v) by
      ext x; rw [topTranslate_apply]
      have hp := fourierExp_add_v v hv (-n) (x - v); rw [sub_add_cancel] at hp; rw [hp]]
    exact MeasureTheory.integral_sub_right_eq_self (fun x : ℝ ↦ (φ x : ℂ) * fourierExp v (-n) x) v
  · dsimp only [t₀, ofTemperedLM]; simp_rw [fourierTransformTest_eq_integral]; rfl

/-- Fourier synthesis sending `a : TemperedSequence` to `PeriodicDistribution v` (`v ≠ 0`). -/
def ofTemperedSequence (v : ℝ) (hv : v ≠ 0) (a : TemperedSequence) : PeriodicDistribution v :=
  (exists_ofTemperedSequence v hv a).choose
@[simp, grind =] theorem ofTemperedSequence_apply (v : ℝ) (hv : v ≠ 0) (a : TemperedSequence)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ofTemperedSequence v hv a φ =
      (((|v| : ℝ) : ℂ))⁻¹ * ∑' n : ℤ, a n * ∫ x : ℝ, (φ x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (v : ℂ)) :=
  (exists_ofTemperedSequence v hv a).choose_spec φ
private lemma re_add_I_im_test (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) (x : ℝ) :
    ((TestFunction.postcompCLM (𝕜 := ℝ) reCLM ψ x : ℝ) : ℂ) +
      Complex.I * ((TestFunction.postcompCLM (𝕜 := ℝ) imCLM ψ x : ℝ) : ℂ) = ψ x := by
  change ((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ) = ψ x
  simpa [mul_comm] using Complex.re_add_im (ψ x)
private lemma ofTemperedSequence_complexPairing (v : ℝ) (hv : v ≠ 0) (a : TemperedSequence)
    (ψ : 𝓓((⊤ : Opens ℝ), ℂ)) : (ofTemperedSequence v hv a).toDistribution.complexPairing ψ =
      (((|v| : ℝ) : ℂ))⁻¹ * ∑' n : ℤ, a n * ∫ x : ℝ, ψ x * fourierExp v (-n) x := by
  have hsum := summable_a_mul_fourierTransformTest v hv a
  rw [Distribution.complexPairing_apply, toDistribution_apply, toDistribution_apply,
    ofTemperedSequence_apply, ofTemperedSequence_apply]
  simp_rw [← fourierTransformTest_eq_integral]
  rw [← mul_assoc Complex.I, mul_comm Complex.I, mul_assoc, ← mul_add]
  congr 1; rw [← tsum_mul_left, ← (hsum _).tsum_add ((hsum _).mul_left Complex.I)]
  refine tsum_congr fun n ↦ ?_; unfold fourierTransformTest
  rw [← mul_assoc Complex.I, mul_comm Complex.I, mul_assoc, ← mul_add]; congr 1
  rw [← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (integrable_test_mul_fourierExp v n _)
      ((integrable_test_mul_fourierExp v n _).const_mul _)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  calc ((TestFunction.postcompCLM (𝕜 := ℝ) reCLM ψ x : ℝ) : ℂ) * fourierExp v (-n) x +
        Complex.I * (((TestFunction.postcompCLM (𝕜 := ℝ) imCLM ψ x : ℝ) : ℂ) *
          fourierExp v (-n) x) =
      (((TestFunction.postcompCLM (𝕜 := ℝ) reCLM ψ x : ℝ) : ℂ) +
        Complex.I * ((TestFunction.postcompCLM (𝕜 := ℝ) imCLM ψ x : ℝ) : ℂ)) *
        fourierExp v (-n) x := by ring
    _ = ψ x * fourierExp v (-n) x := by rw [re_add_I_im_test]
private lemma intervalIntegral_fourierExp_neg (v : ℝ) (hv : v ≠ 0) (k : ℤ) :
    ∫ x in (0 : ℝ)..|v|, fourierExp v (-k) x = if k = 0 then ((|v| : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [fourierExp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    let α : ℂ := 2 * Real.pi * Complex.I * (k : ℂ) / (v : ℂ)
    have hα : α ≠ 0 := by simp [α, hv, hk, Real.pi_ne_zero]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) |v|,
        HasDerivAt (fun y : ℝ ↦ α⁻¹ * fourierExp v (-k) y) (fourierExp v (-k) x) x := fun x _ ↦ by
      have h1 := (hasDerivAt_fourierExp v (-k) x).const_mul α⁻¹
      rw [show -2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) / (v : ℂ) = α by
        simp only [α, Int.cast_neg]; ring] at h1
      simpa [← mul_assoc, inv_mul_cancel₀ hα, one_mul] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((contDiff_fourierExp v (-k)).continuous.intervalIntegrable _ _),
      show fourierExp v (-k) |v| = fourierExp v (-k) 0 by
        simpa using (periodic_sub_abs_of_periodic_add (fourierExp_add_v v hv (-k)) |v|).symm,
      sub_self]

/-- Left inverse of Fourier synthesis: `fourierCoeffSeq v hv (ofTemperedSequence v hv a) = a`. -/
theorem fourierCoeffSeq_ofTemperedSequence (v : ℝ) (hv : v ≠ 0) (a : TemperedSequence) :
    fourierCoeffSeq v hv (ofTemperedSequence v hv a) = a := by
  ext m; change fourierCoeffSeq v hv (ofTemperedSequence v hv a) m = a m
  rw [fourierCoeffSeq_apply, fourierCoeff_def, ofTemperedSequence_complexPairing]
  have hterm : ∀ n : ℤ, a n * ∫ x : ℝ, (fourierModeTestFunction v hv m x) * fourierExp v (-n) x =
        if n = m then a m * ((|v| : ℝ) : ℂ) else 0 := fun n ↦ by
    rw [show (fun x : ℝ ↦ (fourierModeTestFunction v hv m x) * fourierExp v (-n) x) =
        fun x : ℝ ↦ ((unitPartition v hv x : ℝ) : ℂ) * fourierExp v (-(n - m)) x by
          ext x; rw [fourierModeTestFunction_apply, mul_assoc]; congr 1
          unfold fourierExp; rw [← Complex.exp_add]; congr 1; push_cast; ring,
      integral_unitPartition_mul_eq_intervalIntegral v hv
        (contDiff_fourierExp v (-(n - m))).continuous (fourierExp_add_v v hv (-(n - m))),
      intervalIntegral_fourierExp_neg v hv (n - m)]
    by_cases hnm : n = m <;> simp [hnm, sub_ne_zero.mpr]
  simp_rw [hterm]; rw [tsum_ite_eq m, mul_comm (a m), ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hv)), one_mul]

private def periodizeTestFunction (v : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) : ℂ :=
  ∑' k : ℤ, (φ (x + (k : ℝ) * v) : ℂ)
private lemma periodizeTestFunction_eq_sum_on_unit (v : ℝ) (hv : v ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    {r : ℝ} (hr : tsupport (φ : ℝ → ℝ) ⊆ Metric.closedBall 0 r) {x : ℝ}
    (hx : x ∈ Set.Icc (-|v|) |v|) : periodizeTestFunction v φ x =
      ∑ k ∈ Finset.Icc (-zsmulCutoffIdx v |v| r) (zsmulCutoffIdx v |v| r),
        (φ (x + (k : ℝ) * v) : ℂ) :=
  tsum_eq_sum fun k hk ↦ by
    simp [image_eq_zero_of_notMem_tsupport (notMem_tsupport_add_zsmul hv (abs_le.mpr hx) hr hk)]
private lemma contDiff_periodizeTestFunction (v : ℝ) (hv : v ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ContDiff ℝ ∞ (periodizeTestFunction v φ) := by
  rw [contDiff_iff_contDiffAt]; intro x₀; let R := |x₀| + 1
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  refine (ContDiff.sum (s := Finset.Icc (-zsmulCutoffIdx v R r) (zsmulCutoffIdx v R r))
    fun k _ ↦ (Complex.ofRealCLM.contDiff.comp φ.contDiff).comp
      (contDiff_id.add (contDiff_const (c := (k : ℝ) * v)))).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by simp only [R]; linarith [abs_nonneg x₀, neg_le_abs x₀] : -R < x₀)
    (by simp only [R]; linarith [le_abs_self x₀] : x₀ < R)] with x hx
  exact tsum_eq_sum fun k hk ↦ by
    simp [image_eq_zero_of_notMem_tsupport
      (notMem_tsupport_add_zsmul hv (abs_le.mpr (Ioo_subset_Icc_self hx)) hr hk)]
private def periodizeCircleMap (v : ℝ) (hv : v ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    C(AddCircle |v|, ℂ) where
  toFun := Quotient.lift (periodizeTestFunction v φ) fun a b hab ↦ by
    obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.mp hab
    have hk' : (k : ℝ) * |v| = -a + b := by simpa [zsmul_eq_mul] using hk
    rw [show b = a + (k : ℝ) * |v| by linarith]; refine (periodic_add_zsmul (fun x ↦ ?_) a k).symm
    have hadd (y : ℝ) : periodizeTestFunction v φ (y + v) = periodizeTestFunction v φ y := by
      unfold periodizeTestFunction
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ (φ (y + (j : ℝ) * v) : ℂ))]
      refine tsum_congr fun j ↦ ?_; simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
      congr 2; ring
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0]; exact hadd x
    · rw [abs_of_neg hv0]; have h := hadd (x + -v); rw [neg_add_cancel_right] at h; exact h.symm
  continuous_toFun := continuous_quot_lift _ (contDiff_periodizeTestFunction v hv φ).continuous
private def signNegIndex (v : ℝ) (m : ℤ) : ℤ := if 0 ≤ v then -m else m
private lemma signNegIndex_involutive (v : ℝ) (m : ℤ) :
    signNegIndex v (signNegIndex v m) = m := by
  unfold signNegIndex; by_cases hv0 : 0 ≤ v <;> simp [hv0]
private lemma fourier_coe_eq_fourierExp (v : ℝ) (hv : v ≠ 0) (m : ℤ) (x : ℝ) :
    fourier (T := |v|) m (x : AddCircle |v|) = fourierExp v (signNegIndex v m) x := by
  rw [fourier_coe_apply]; unfold fourierExp signNegIndex; congr 1; split_ifs with hv0
  · rw [abs_of_nonneg hv0]; push_cast; field_simp [hv]
  · rw [abs_of_neg (not_le.mp hv0)]; push_cast; field_simp [hv]
private lemma fourier_neg_coe_eq_fourierExp (v : ℝ) (hv : v ≠ 0) (m : ℤ) (x : ℝ) :
    fourier (T := |v|) (-m) (x : AddCircle |v|) = fourierExp v (-signNegIndex v m) x := by
  have h := fourier_coe_eq_fourierExp v hv (-m) x
  rwa [show signNegIndex v (-m) = -signNegIndex v m by
    unfold signNegIndex; by_cases hv0 : 0 ≤ v <;> simp [hv0]] at h
private lemma sum_Icc_neg_bij {α : Type*} [AddCommMonoid α] (N : ℤ) (σ : ℤ → ℤ)
    (hσ_inv : ∀ k, σ (σ k) = k) (hσ_mem : ∀ k ∈ Finset.Icc (-N) N, σ k ∈ Finset.Icc (-N) N)
    (f : ℤ → α) : ∑ k ∈ Finset.Icc (-N) N, f (σ k) = ∑ k ∈ Finset.Icc (-N) N, f k :=
  Finset.sum_bij (fun k _ ↦ σ k) hσ_mem (fun k₁ _ k₂ _ h ↦ by simpa [hσ_inv] using congrArg σ h)
    (fun j hj ↦ ⟨σ j, hσ_mem j hj, hσ_inv j⟩) (fun _ _ ↦ rfl)
private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x :=
  intervalIntegral.integral_finsetSum fun i hi ↦ (hf i hi).intervalIntegrable a b
private lemma sum_Icc_intervalIntegral_mul (g : ℝ → ℂ) (hg : Continuous g) (c : ℝ) :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∫ u in ((k : ℝ) * c)..(((k + 1 : ℤ) : ℝ) * c), g u =
    ∫ u in ((-(n : ℤ) : ℝ) * c)..(((n + 1 : ℤ) : ℝ) * c), g u
  | 0 => by simp
  | n + 1 => by
    have hsplit : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      sum_Icc_intervalIntegral_mul g hg c n]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one,
      Nat.cast_add, Nat.cast_one]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) ((-((n : ℝ) + 1)) * c) (-(n : ℝ) * c))
      (hg.intervalIntegrable (μ := volume) (-(n : ℝ) * c) (((n : ℝ) + 1) * c))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) ((-((n : ℝ) + 1)) * c) (((n : ℝ) + 1) * c))
      (hg.intervalIntegrable (μ := volume) (((n : ℝ) + 1) * c) (((n : ℝ) + 1 + 1) * c))
    have hidx : (-((n : ℝ) + 1) + 1) * c = -(n : ℝ) * c := by ring
    rw [hidx]
    linear_combination h1 + h2
private lemma intervalIntegral_fourier_mul_periodizeTestFunction (v : ℝ) (hv : v ≠ 0)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (m : ℤ) : ∫ x in (0 : ℝ)..|v|,
        fourier (T := |v|) (-m) (x : AddCircle |v|) * periodizeTestFunction v φ x =
      fourierTransformTest v (signNegIndex v m) φ := by
  have hv_pos : 0 < |v| := abs_pos.mpr hv; let σ := signNegIndex v m
  simp_rw [fourier_neg_coe_eq_fourierExp v hv m]
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  let N₀ : ℕ := Nat.ceil ((|v| + max r 0 + 1) / |v|)
  let N : ℤ := zsmulCutoffIdx v |v| r; let s := Finset.Icc (-N) N
  let g : ℝ → ℂ := fun u ↦ (φ u : ℂ) * fourierExp v (-σ) u
  have hg_cont : Continuous g :=
    (Complex.ofRealCLM.continuous.comp φ.continuous).mul (contDiff_fourierExp v (-σ)).continuous
  rw [show ∫ x in (0 : ℝ)..|v|, fourierExp v (-σ) x * periodizeTestFunction v φ x =
      ∫ x in (0 : ℝ)..|v|, ∑ k ∈ s, g (x + (k : ℝ) * v) by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_; rw [Set.uIcc_of_le hv_pos.le] at hx
    rw [periodizeTestFunction_eq_sum_on_unit v hv φ hr ⟨by linarith [hx.1], hx.2⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [g]; rw [periodic_add_zsmul (fourierExp_add_v v hv (-σ)) x k]; exact mul_comm _ _,
    intervalIntegral_finset_sum_cont s (fun k x ↦ g (x + (k : ℝ) * v))
      (fun k _ ↦ hg_cont.comp (continuous_add_const _)) 0 |v|]
  let sgn : ℤ := if 0 ≤ v then 1 else -1
  have hshift_k : ∀ k : ℤ, ∫ x in (0 : ℝ)..|v|, g (x + (k : ℝ) * v) =
      ∫ u in ((sgn * k : ℤ) : ℝ) * |v|..(((sgn * k + 1 : ℤ) : ℝ) * |v|), g u := fun k ↦ by
    rw [intervalIntegral.integral_comp_add_right g ((k : ℝ) * v) (a := 0) (b := |v|)]
    dsimp [sgn]; split_ifs with hv0
    · rw [abs_of_nonneg hv0]; congr 1 <;> (push_cast; ring)
    · rw [abs_of_neg (not_le.mp hv0)]; congr 1 <;> (push_cast; ring)
  simp_rw [hshift_k]; rw [sum_Icc_neg_bij N (fun k ↦ sgn * k)
    (fun k ↦ by dsimp [sgn]; by_cases hv0 : 0 ≤ v <;> simp [hv0])
    (fun k hk ↦ by simp only [Finset.mem_Icc, sgn] at hk ⊢; split_ifs <;> omega)
    (fun j ↦ ∫ u in ((j : ℝ) * |v|)..(((j + 1 : ℤ) : ℝ) * |v|), g u),
    show N = (N₀ : ℤ) from rfl,
    sum_Icc_intervalIntegral_mul g hg_cont |v| N₀]
  unfold fourierTransformTest
  rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by omega : -(N₀ : ℤ) ≤ N₀ + 1)) hv_pos.le)]
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ by
    have hx_pair := abs_le.mp (abs_le_of_mem_closedBall (hr hmem))
    have hN_ge : |v| + max r 0 + 1 ≤ ((N₀ : ℤ) : ℝ) * |v| := (div_le_iff₀ hv_pos).mp (Nat.le_ceil _)
    push_cast at hx hN_ge
    exact hx (Set.mem_Ioc.mpr ⟨by linarith, by linarith⟩)
  simp [g, image_eq_zero_of_notMem_tsupport hnot]
private noncomputable def circleCoeff (v : ℝ) (hv : v ≠ 0) (f : C(AddCircle |v|, ℂ))
    (m : ℤ) : ℂ := _root_.fourierCoeff (T := |v|) (hT := ⟨abs_pos.mpr hv⟩) f m
private lemma fourierCoeff_periodizeCircleMap (v : ℝ) (hv : v ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (m : ℤ) : circleCoeff v hv (periodizeCircleMap v hv φ) m =
      (((|v| : ℝ) : ℂ))⁻¹ * fourierTransformTest v (signNegIndex v m) φ := by
  unfold circleCoeff
  rw [fourierCoeff_eq_intervalIntegral (T := |v|) (hT := ⟨abs_pos.mpr hv⟩) _ m 0, zero_add,
    Complex.real_smul, one_div, Complex.ofReal_inv,
    show (fun x : ℝ ↦ fourier (T := |v|) (-m) (x : AddCircle |v|) •
        periodizeCircleMap v hv φ (x : AddCircle |v|)) =
      fun x : ℝ ↦ fourier (T := |v|) (-m) (x : AddCircle |v|) * periodizeTestFunction v φ x from
      funext fun _ ↦ smul_eq_mul _ _, intervalIntegral_fourier_mul_periodizeTestFunction v hv φ m]
private lemma summable_fourierCoeff_periodizeCircleMap_mul_pow (v : ℝ) (hv : v ≠ 0)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (j : ℕ) :
    Summable (fun m : ℤ ↦ ‖circleCoeff v hv (periodizeCircleMap v hv φ) m‖ *
        (2 * Real.pi * (|m| : ℝ) / |v|) ^ j) := by
  let d := j + 2; obtain ⟨B, _, hφB⟩ := exists_testFunction_deriv_bound d φ
  have hv_pos : 0 < |v| := abs_pos.mpr hv; let K : Set ℝ := tsupport (φ : ℝ → ℝ)
  let C : ℝ := |v|⁻¹ * ((|v| / (2 * Real.pi)) ^ d * (volume.real K * B)) * (2 * Real.pi / |v|) ^ j
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) j)) (fun m ↦ ?_)
    (summable_int_inv_sq_ite ‖circleCoeff v hv (periodizeCircleMap v hv φ) 0‖ C)
  by_cases hm : m = 0
  · subst hm; simp only [↓reduceIte, Int.cast_zero, abs_zero, mul_zero, zero_div]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (le_refl 0) zero_le_one)
  · simp only [hm, ↓reduceIte]
    have hσ : signNegIndex v m ≠ 0 := by unfold signNegIndex; split_ifs <;> omega
    have hdecay := norm_fourierTransformTest_decay v hv hσ d φ.hasCompactSupport Subset.rfl
      (hφB d le_rfl)
    rw [show (|signNegIndex v m| : ℝ) = (|m| : ℝ) by
      unfold signNegIndex; by_cases hv0 : 0 ≤ v <;> simp [hv0]] at hdecay
    rw [fourierCoeff_periodizeCircleMap v hv φ m, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hv_pos.le]
    calc |v|⁻¹ * ‖fourierTransformTest v (signNegIndex v m) φ‖ *
            (2 * Real.pi * (|m| : ℝ) / |v|) ^ j
        ≤ |v|⁻¹ * ((|v| / (2 * Real.pi * (|m| : ℝ))) ^ d * (volume.real K * B)) *
            (2 * Real.pi * (|m| : ℝ) / |v|) ^ j := by gcongr
      _ = C * (((|m| : ℝ) ^ d)⁻¹ * (|m| : ℝ) ^ j) := by
          rw [div_mul_eq_div_div, div_pow, div_eq_mul_inv, mul_div_right_comm, mul_pow]
          simp only [C]; ring
      _ = C * ((m : ℝ) ^ 2)⁻¹ := by rw [mul_comm (((|m| : ℝ) ^ d)⁻¹), int_abs_pow_cancel hm j]
private lemma contDiff_circleFourierMode (v : ℝ) (m : ℤ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ fourier (T := |v|) m (y : AddCircle |v|)) := by
  simp_rw [fourier_coe_apply]
  exact Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _)
private lemma iteratedDeriv_circleFourierMode (v : ℝ) (m : ℤ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y : ℝ ↦ fourier (T := |v|) m (y : AddCircle |v|)) x =
      (2 * Real.pi * Complex.I * (m : ℂ) / ((|v| : ℝ) : ℂ)) ^ j *
        fourier (T := |v|) m (x : AddCircle |v|) := by
  have hfun : (fun y : ℝ ↦ fourier (T := |v|) m (y : AddCircle |v|)) =
      fun y : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ) / ((|v| : ℝ) : ℂ)) * (y : ℂ)) :=
    funext fun y ↦ by rw [fourier_coe_apply]; congr 1; ring_nf
  rw [hfun, iteratedDeriv_exp_const_mul, fourier_coe_apply]; congr 1; ring_nf
private def periodizePartialSum (v : ℝ) (hv : v ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (N : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    circleCoeff v hv (periodizeCircleMap v hv φ) m * fourier (T := |v|) m (x : AddCircle |v|)
private lemma contDiff_periodizePartialSum (v : ℝ) (hv : v ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (N : ℕ) : ContDiff ℝ ∞ (periodizePartialSum v hv φ N) :=
  ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_circleFourierMode v m)
private lemma tendsto_atTop_finset_Icc_int :
    Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro s; rw [Filter.eventually_atTop]
  refine ⟨s.sup Int.natAbs, fun N hNM k hk ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
  have hk_le : (Int.natAbs k : ℤ) ≤ (N : ℤ) := by exact_mod_cast (Finset.le_sup hk).trans hNM
  simpa [Int.natCast_natAbs] using hk_le
private lemma tendstoUniformly_iteratedDeriv_periodizePartialSum (v : ℝ) (hv : v ≠ 0)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ∀ j : ℕ,
      TendstoUniformly (fun N : ℕ ↦ iteratedDeriv j (periodizePartialSum v hv φ N))
        (iteratedDeriv j (periodizeTestFunction v φ)) Filter.atTop
  | 0 => by
    have : Fact (0 < |v|) := ⟨abs_pos.mpr hv⟩
    have hunif := Metric.tendstoUniformly_iff.mp (ContinuousMap.tendsto_iff_tendstoUniformly.mp
      ((hasSum_fourier_series_of_summable (T := |v|) (hT := ⟨abs_pos.mpr hv⟩) (Summable.of_norm
        (by simpa [circleCoeff] using
          summable_fourierCoeff_periodizeCircleMap_mul_pow v hv φ 0))).comp
        tendsto_atTop_finset_Icc_int))
    rw [Metric.tendstoUniformly_iff]; intro ε hε; refine (hunif ε hε).mono fun N hN x ↦ ?_
    have hx := hN (QuotientAddGroup.mk x); simp only [iteratedDeriv_zero]
    change dist (periodizeCircleMap v hv φ (QuotientAddGroup.mk x))
      (periodizePartialSum v hv φ N x) < ε
    simpa only [periodizePartialSum, circleCoeff, Function.comp_apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul] using hx
  | j + 1 => by
    let u : ℤ → ℝ := fun m ↦ ‖circleCoeff v hv (periodizeCircleMap v hv φ) m‖ *
        (2 * Real.pi * (|m| : ℝ) / |v|) ^ (j + 1)
    let term : ℤ → ℝ → ℂ := fun m x ↦ circleCoeff v hv (periodizeCircleMap v hv φ) m *
        ((2 * Real.pi * Complex.I * (m : ℂ) / ((|v| : ℝ) : ℂ)) ^ (j + 1) *
          fourier (T := |v|) m (x : AddCircle |v|))
    have hterm_bound (m : ℤ) (x : ℝ) : ‖term m x‖ ≤ u m := by
      simp only [term, u, norm_mul, norm_pow, norm_two_pi_mul_int_div, abs_abs]
      rw [fourier_coe_apply, show 2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / ((|v| : ℝ) : ℂ) =
          ((2 * Real.pi * (m : ℝ) * x / |v| : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero, mul_one]
    have hderiv_eq (N : ℕ) (x : ℝ) : deriv (iteratedDeriv j (periodizePartialSum v hv φ N)) x =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), term m x := by
      rw [← iteratedDeriv_succ]; unfold periodizePartialSum
      rw [iteratedDeriv_fun_sum fun m _ ↦
        ((contDiff_const.mul (contDiff_circleFourierMode v m)).of_le
          (by exact_mod_cast le_top)).contDiffAt]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [iteratedDeriv_const_mul _ (((contDiff_circleFourierMode v m).of_le
        (by exact_mod_cast le_top)).contDiffAt), iteratedDeriv_circleFourierMode v m (j + 1) x]
    have hderiv_unif : TendstoUniformly
        (fun N : ℕ ↦ deriv (iteratedDeriv j (periodizePartialSum v hv φ N)))
        (fun x : ℝ ↦ ∑' m : ℤ, term m x) Filter.atTop := by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      simpa only [hderiv_eq] using tendsto_atTop_finset_Icc_int.eventually
        (Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum
          (summable_fourierCoeff_periodizeCircleMap_mul_pow v hv φ (j + 1)) hterm_bound) ε hε)
    have hhasDeriv (x : ℝ) := hasDerivAt_of_tendstoUniformly hderiv_unif
      (Filter.Eventually.of_forall fun N y ↦
        ((contDiff_periodizePartialSum v hv φ N).differentiable_iteratedDeriv j
          (by exact_mod_cast WithTop.coe_lt_top j) y).hasDerivAt)
      (fun y ↦ (tendstoUniformly_iteratedDeriv_periodizePartialSum v hv φ j).tendsto_at y) x
    simp_rw [iteratedDeriv_succ]
    rwa [show deriv (iteratedDeriv j (periodizeTestFunction v φ)) = fun x : ℝ ↦ ∑' m : ℤ, term m x
      from funext fun x ↦ (hhasDeriv x).deriv]
private lemma tendsto_complexPairing_cutoffProd_periodizePartialSum (v : ℝ) (hv : v ≠ 0)
    (t : PeriodicDistribution v) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : Filter.Tendsto
      (fun N : ℕ ↦ t.toDistribution.complexPairing
        (cutoffProdTestFunction v hv (periodizePartialSum v hv φ N)
          (contDiff_periodizePartialSum v hv φ N)))
      Filter.atTop (nhds (t.toDistribution.complexPairing
        (cutoffProdTestFunction v hv (periodizeTestFunction v φ)
          (contDiff_periodizeTestFunction v hv φ)))) := by
  let K : Compacts ℝ :=
    ⟨tsupport (unitPartition v hv : ℝ → ℝ), (unitPartition v hv).hasCompactSupport⟩
  obtain ⟨M, C, _, ht_bound⟩ :=
    t.toDistribution.exists_norm_complexPairing_le (K := K) (subset_univ _)
  obtain ⟨Bsum, hBsum, hleib⟩ := exists_unitPartition_leibniz_bound v hv M
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / ((C + 1) * (Bsum + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_all_finset (I := Finset.range (M + 1))).mpr fun j _ ↦
      (Metric.tendstoUniformly_iff.mp
        (tendstoUniformly_iteratedDeriv_periodizePartialSum v hv φ j) δ hδ).mono
        fun N hN x ↦ by simpa [dist_eq_norm, norm_sub_rev] using hN x)
  refine ⟨N₀, fun N hN ↦ ?_⟩; rw [dist_eq_norm, ← map_sub]
  let diff := periodizePartialSum v hv φ N - periodizeTestFunction v φ
  have hdiff_cd : ContDiff ℝ ∞ diff :=
    (contDiff_periodizePartialSum v hv φ N).sub (contDiff_periodizeTestFunction v hv φ)
  rw [show cutoffProdTestFunction v hv (periodizePartialSum v hv φ N)
        (contDiff_periodizePartialSum v hv φ N) -
      cutoffProdTestFunction v hv (periodizeTestFunction v φ)
        (contDiff_periodizeTestFunction v hv φ) = cutoffProdTestFunction v hv diff hdiff_cd by
      ext y; exact (mul_sub ((unitPartition v hv y : ℝ) : ℂ) _ _).symm]
  have hpair := ht_bound _ (tsupport_cutoffProdTestFunction_subset v hv diff hdiff_cd)
    (Bsum * δ) (mul_nonneg hBsum hδ.le) (hleib diff hdiff_cd δ hδ.le fun j hj x ↦ by
      rw [iteratedDeriv_sub
        (((contDiff_periodizePartialSum v hv φ N).of_le (by exact_mod_cast le_top)).contDiffAt)
        (((contDiff_periodizeTestFunction v hv φ).of_le (by exact_mod_cast le_top)).contDiffAt)]
      exact (hN₀ N hN j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) x).le)
  calc ‖t.toDistribution.complexPairing _‖ ≤ C * (Bsum * δ) := hpair
    _ < (C + 1) * ((Bsum + 1) * δ) := by nlinarith
    _ = ε := by simp only [δ]; field_simp [(by positivity : (C + 1) * (Bsum + 1) ≠ 0)]
private def mulRealTest (ψ₁ ψ₂ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  ⟨fun x ↦ ψ₁ x * ψ₂ x, ψ₁.contDiff.mul ψ₂.contDiff,
    ψ₂.hasCompactSupport.mul_left, fun _ _ ↦ trivial⟩
private def complexOfRealTest (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) : 𝓓((⊤ : Opens ℝ), ℂ) :=
  TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM ψ
private lemma testFunction_sum_apply {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι)
    (f : ι → 𝓓((⊤ : Opens ℝ), 𝕜)) (x : ℝ) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; change (f a) x + (∑ i ∈ s, f i) x = _; rw [ih, Finset.sum_insert ha]
private lemma periodicDistribution_sum_apply {ι : Type*} {v : ℝ} (t : PeriodicDistribution v)
    (s : Finset ι) (f : ι → 𝓓((⊤ : Opens ℝ), ℝ)) : t (∑ i ∈ s, f i) = ∑ i ∈ s, t (f i) := by
  classical
  change t.toDistribution (∑ i ∈ s, f i) = ∑ i ∈ s, t.toDistribution (f i); exact map_sum _ _ _
private lemma complexPairing_cutoffProd_periodizeTestFunction_eq (v : ℝ) (hv : v ≠ 0)
    (t : PeriodicDistribution v) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) : t.toDistribution.complexPairing
        (cutoffProdTestFunction v hv (periodizeTestFunction v φ)
          (contDiff_periodizeTestFunction v hv φ)) = t φ := by
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  let N : ℤ := zsmulCutoffIdx v |v| r; let s₁ := Finset.Icc (-N) N
  have h_eq_sum : cutoffProdTestFunction v hv (periodizeTestFunction v φ)
      (contDiff_periodizeTestFunction v hv φ) = ∑ k ∈ s₁, complexOfRealTest
        (mulRealTest (unitPartition v hv) (topTranslate (-(k : ℝ) * v) φ)) := by
    ext x; rw [cutoffProdTestFunction_apply, testFunction_sum_apply]
    simp_rw [show ∀ k : ℤ, (complexOfRealTest
        (mulRealTest (unitPartition v hv) (topTranslate (-(k : ℝ) * v) φ))) x =
        ((unitPartition v hv x : ℝ) : ℂ) * (φ (x + (k : ℝ) * v) : ℂ) from fun k ↦ by
      change (((unitPartition v hv x) * (topTranslate (-(k : ℝ) * v) φ x) : ℝ) : ℂ) = _
      rw [topTranslate_apply, Complex.ofReal_mul]; congr 2; ring_nf, ← Finset.mul_sum]
    by_cases hx : x ∈ tsupport (unitPartition v hv : ℝ → ℝ)
    · rw [periodizeTestFunction_eq_sum_on_unit v hv φ hr
        (Ioo_subset_Icc_self (tsupport_unitPartition_subset_Ioo v hv hx))]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [h_eq_sum, map_sum]
  simp_rw [show ∀ k : ℤ, t.toDistribution.complexPairing
      (complexOfRealTest (mulRealTest (unitPartition v hv) (topTranslate (-(k : ℝ) * v) φ))) =
      t (mulRealTest (topTranslate ((k : ℝ) * v) (unitPartition v hv)) φ) from fun k ↦ by
    unfold complexOfRealTest
    rw [Distribution.complexPairing_postcompCLM_ofRealCLM, toDistribution_apply,
      ← t.apply_translate_zsmul k]
    congr 1; ext x; simp only [mulRealTest, TestFunction.coe_mk, topTranslate_apply,
      TauCeti.translateTestFunction_apply]; congr 2; ring,
    ← periodicDistribution_sum_apply]
  congr 1; ext x; rw [testFunction_sum_apply, Finset.sum_congr rfl fun k _ ↦ by
    change topTranslate ((k : ℝ) * v) (unitPartition v hv) x * φ x = _; rw [topTranslate_apply],
    ← Finset.sum_mul]
  by_cases hxφ : x ∈ tsupport (φ : ℝ → ℝ)
  · suffices hsum1 : ∑ k ∈ s₁, unitPartition v hv (x - (k : ℝ) * v) = 1 by rw [hsum1, one_mul]
    rw [← tsum_unitPartition_sub_zsmul v hv x]
    refine (tsum_eq_sum fun k hk ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hk ?_).symm
    rw [show x - (k : ℝ) * v = x + ((-k : ℤ) : ℝ) * v by push_cast; ring] at hmem
    by_contra hnot_mem
    refine notMem_tsupport_add_zsmul hv (abs_le_of_mem_closedBall (hr hxφ)) (fun y hy ↦ by
      have h := Set.mem_Ioo.mp (tsupport_unitPartition_subset_Ioo v hv hy)
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add]; exact ⟨h.1.le, h.2.le⟩)
      (fun hk' ↦ hnot_mem ?_) hmem
    have hN_le : zsmulCutoffIdx v (max r 0) |v| ≤ N := by
      unfold N zsmulCutoffIdx
      refine Int.ofNat_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (abs_nonneg v)))
      rw [max_eq_left (abs_nonneg v)]; linarith
    rw [Finset.mem_Icc] at hk' ⊢; omega
  · simp [image_eq_zero_of_notMem_tsupport hxφ]

/-- Right inverse of Fourier synthesis: `ofTemperedSequence v hv (fourierCoeffSeq v hv t) = t`. -/
theorem ofTemperedSequence_fourierCoeffSeq (v : ℝ) (hv : v ≠ 0) (t : PeriodicDistribution v) :
    ofTemperedSequence v hv (fourierCoeffSeq v hv t) = t := by
  apply PeriodicDistribution.ext; ext φ
  have hlim1 := tendsto_complexPairing_cutoffProd_periodizePartialSum v hv t φ
  rw [complexPairing_cutoffProd_periodizeTestFunction_eq v hv t φ] at hlim1
  have hrewrite (N : ℕ) : t.toDistribution.complexPairing
        (cutoffProdTestFunction v hv (periodizePartialSum v hv φ N)
          (contDiff_periodizePartialSum v hv φ N)) =
      (((|v| : ℝ) : ℂ))⁻¹ * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fourierCoeff v hv t n * fourierTransformTest v n φ := by
    have hsum_fn : cutoffProdTestFunction v hv (periodizePartialSum v hv φ N)
          (contDiff_periodizePartialSum v hv φ N) =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circleCoeff v hv (periodizeCircleMap v hv φ) m •
          fourierModeTestFunction v hv (signNegIndex v m) := by
      ext x; rw [cutoffProdTestFunction_apply, testFunction_sum_apply]
      unfold periodizePartialSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      change ((unitPartition v hv x : ℝ) : ℂ) * (circleCoeff v hv (periodizeCircleMap v hv φ) m *
        fourier (T := |v|) m (x : AddCircle |v|)) =
        circleCoeff v hv (periodizeCircleMap v hv φ) m •
          fourierModeTestFunction v hv (signNegIndex v m) x
      rw [fourierModeTestFunction_apply, fourier_coe_eq_fourierExp v hv, smul_eq_mul]
      unfold fourierExp; ring
    rw [hsum_fn, map_sum]; simp_rw [map_smul, smul_eq_mul, fourierCoeff_periodizeCircleMap v hv φ,
      fourierCoeff_def, mul_assoc, ← Finset.mul_sum, mul_comm (t.toDistribution.complexPairing _)]
    congr 1; exact sum_Icc_neg_bij (N : ℤ) (signNegIndex v) (signNegIndex_involutive v)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; unfold signNegIndex; split_ifs <;> omega)
      (fun n ↦ fourierTransformTest v n φ *
        t.toDistribution.complexPairing (fourierModeTestFunction v hv n))
  simp_rw [hrewrite] at hlim1
  refine tendsto_nhds_unique (f := fun N : ℕ ↦ (((|v| : ℝ) : ℂ))⁻¹ *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      fourierCoeff v hv t n * fourierTransformTest v n φ) ?_ hlim1
  change Filter.Tendsto _ _ (nhds (ofTemperedSequence v hv (fourierCoeffSeq v hv t) φ))
  rw [ofTemperedSequence_apply]; simp_rw [← fourierTransformTest_eq_integral, fourierCoeffSeq_apply]
  exact ((summable_a_mul_fourierTransformTest v hv (fourierCoeffSeq v hv t) φ).hasSum.comp
    tendsto_atTop_finset_Icc_int).const_mul _

end FourierSeries

/-! ### 5. Periodic Convolution Algebra `PeriodicDistribution v` and `fourierAlgEquiv` -/

section ConvolutionAlgebra

/-- Canonical `ℂ`-linear isomorphism `PeriodicDistribution v ≃ₗ[ℂ] TemperedSequence` (`v ≠ 0`). -/
@[expose] def fourierLinearEquiv (v : ℝ) (hv : v ≠ 0) :
    PeriodicDistribution v ≃ₗ[ℂ] TemperedSequence where
  toFun := fourierCoeffSeq v hv
  map_add' t₁ t₂ := TemperedSequence.ext (funext fun n ↦ fourierCoeff_add v hv t₁ t₂ n)
  map_smul' c t := TemperedSequence.ext (funext fun n ↦ fourierCoeff_smul v hv c t n)
  invFun := ofTemperedSequence v hv; left_inv := ofTemperedSequence_fourierCoeffSeq v hv
  right_inv := fourierCoeffSeq_ofTemperedSequence v hv
@[simp, grind =] theorem fourierLinearEquiv_apply (v : ℝ) (hv : v ≠ 0)
    (t : PeriodicDistribution v) (n : ℤ) :
    fourierLinearEquiv v hv t n = fourierCoeff v hv t n := rfl
@[simp, grind =] theorem fourierLinearEquiv_symm_apply (v : ℝ) (hv : v ≠ 0)
    (a : TemperedSequence) : (fourierLinearEquiv v hv).symm a = ofTemperedSequence v hv a := rfl

/-- The `v`-periodic Dirac comb `∑_{k ∈ ℤ} δ_{kv}` in `PeriodicDistribution v` (`v ≠ 0`). -/
@[expose] def diracComb (v : ℝ) (hv : v ≠ 0) : PeriodicDistribution v := ofTemperedSequence v hv 1
theorem diracComb_def (v : ℝ) (hv : v ≠ 0) : diracComb v hv = ofTemperedSequence v hv 1 := rfl

/-- Summability of `k ↦ φ (k * v)` for any `φ : 𝓓((⊤ : Opens ℝ), ℝ)` when `v ≠ 0`. -/
theorem summable_apply_zsmul (v : ℝ) (hv : v ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Summable (fun k : ℤ ↦ (φ ((k : ℝ) * v) : ℂ)) := by
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  refine summable_of_ne_finset_zero
    (s := Finset.Icc (-zsmulCutoffIdx v 0 r) (zsmulCutoffIdx v 0 r)) fun k hk ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport
    (by simpa using notMem_tsupport_add_zsmul hv (x := 0) (by simp) hr hk)]

/-- Evaluation formula `⟨diracComb v hv, φ⟩ = ∑' k : ℤ, (φ (k * v) : ℂ)` (Poisson summation). -/
theorem diracComb_apply (v : ℝ) (hv : v ≠ 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    diracComb v hv φ = ∑' k : ℤ, (φ ((k : ℝ) * v) : ℂ) := by
  let L : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun ψ ↦ ∑' k : ℤ, (ψ ((k : ℝ) * v) : ℂ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, Complex.ofReal_add]
        exact (summable_apply_zsmul v hv ψ₁).tsum_add (summable_apply_zsmul v hv ψ₂)
      map_smul' := fun c ψ ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          RingHom.id_apply, Complex.real_smul]; exact tsum_mul_left }
  have hL_cont : Continuous ⇑L := by
    rw [TestFunction.continuous_iff_continuous_comp]; intro K _
    obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let s := Finset.Icc (-zsmulCutoffIdx v 0 r) (zsmulCutoffIdx v 0 r)
    rw [show ⇑L ∘ TestFunction.ofSupportedIn (subset_univ _) =
        fun f : 𝓓^{⊤}_{K}(ℝ, ℝ) ↦ ∑ k ∈ s, (f ((k : ℝ) * v) : ℂ) by
      ext f; change ∑' k : ℤ, (f ((k : ℝ) * v) : ℂ) = _; refine tsum_eq_sum fun k hk ↦ ?_
      simp [image_eq_zero_of_notMem_tsupport (by
        simpa using notMem_tsupport_add_zsmul hv (x := 0) (by simp)
          (f.tsupport_subset.trans hr) hk)]]
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]; let ev : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ℂ :=
        { toFun ψ := (ψ ((a : ℝ) * v) : ℂ), map_add' _ _ := by simp,
          map_smul' _ _ := by simp [Complex.real_smul] }
      exact (continuous_supportedIn_of_bound K ev 1 zero_le_one fun f ↦ by
        rw [one_mul]; change ‖(f ((a : ℝ) * v) : ℂ)‖ ≤ _
        rw [Complex.norm_real]; exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℝ).add ih
  let D₀ : 𝓓'((⊤ : Opens ℝ), ℂ) := { toLinearMap := L, cont := hL_cont }
  let D : PeriodicDistribution v :=
    { toDistribution := D₀
      translateRealCLM_neg_eq := by
        ext ψ; rw [Distribution.translateRealCLM_apply]
        change ∑' k : ℤ, ((TauCeti.translateTestFunction (Omega := (⊤ : Opens ℝ)) (h := -(-v))
          (mapsTo_univ _ _) ψ) ((k : ℝ) * v) : ℂ) = ∑' k : ℤ, (ψ ((k : ℝ) * v) : ℂ)
        rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq (fun k : ℤ ↦ (ψ ((k : ℝ) * v) : ℂ))]
        refine tsum_congr fun k ↦ ?_; rw [TauCeti.translateTestFunction_apply]
        simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]; congr 2; ring }
  have hcoeff : fourierCoeffSeq v hv D = 1 := by
    ext n; change fourierCoeff v hv D n = 1
    rw [fourierCoeff_def, Distribution.complexPairing_apply]
    let ψ := fourierModeTestFunction v hv n
    change (∑' k : ℤ, ((TestFunction.postcompCLM (𝕜 := ℝ) reCLM ψ) ((k : ℝ) * v) : ℂ)) +
        Complex.I * (∑' k : ℤ, ((TestFunction.postcompCLM (𝕜 := ℝ) imCLM ψ) ((k : ℝ) * v) : ℂ)) = 1
    rw [← tsum_mul_left (a := Complex.I) (f := fun k : ℤ ↦
          ((TestFunction.postcompCLM (𝕜 := ℝ) imCLM ψ) ((k : ℝ) * v) : ℂ)),
      ← (summable_apply_zsmul v hv _).tsum_add ((summable_apply_zsmul v hv _).mul_left _)]
    simp_rw [re_add_I_im_test, show ∀ k : ℤ, ψ ((k : ℝ) * v) =
        ((unitPartition v hv (0 - ((-k : ℤ) : ℝ) * v) : ℝ) : ℂ) from fun k ↦ by
      simp only [ψ, fourierModeTestFunction_apply]
      rw [show -2 * Real.pi * Complex.I * (n : ℂ) * (((k : ℝ) * v : ℝ) : ℂ) / (v : ℂ) =
          ((-n * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hv],
        Complex.exp_int_mul_two_pi_mul_I, mul_one]; congr 2; push_cast; ring]
    have htsum_neg : ∑' b : ℤ, ((unitPartition v hv (0 - ((-b : ℤ) : ℝ) * v) : ℝ) : ℂ) =
        ∑' k : ℤ, ((unitPartition v hv (0 - (k : ℝ) * v) : ℝ) : ℂ) :=
      (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ((unitPartition v hv (0 - (k : ℝ) * v) : ℝ) : ℂ))
    rw [htsum_neg, ← Complex.ofReal_tsum, tsum_unitPartition_sub_zsmul v hv 0, Complex.ofReal_one]
  exact congrArg (fun u : PeriodicDistribution v ↦ u φ)
    (by rw [diracComb_def, ← hcoeff, ofTemperedSequence_fourierCoeffSeq] : D = diracComb v hv).symm

instance instOne (v : ℝ) [Fact (v ≠ 0)] : One (PeriodicDistribution v) := ⟨diracComb v Fact.out⟩
instance instMul (v : ℝ) [Fact (v ≠ 0)] : Mul (PeriodicDistribution v) := ⟨fun t s ↦
    ofTemperedSequence v Fact.out (fourierCoeffSeq v Fact.out t * fourierCoeffSeq v Fact.out s)⟩
instance instNPow (v : ℝ) [Fact (v ≠ 0)] : Pow (PeriodicDistribution v) ℕ :=
  ⟨fun t m ↦ ofTemperedSequence v Fact.out (fourierCoeffSeq v Fact.out t ^ m)⟩
instance instNatCast (v : ℝ) [Fact (v ≠ 0)] : NatCast (PeriodicDistribution v) :=
  ⟨fun m ↦ ofTemperedSequence v Fact.out (m : TemperedSequence)⟩
instance instIntCast (v : ℝ) [Fact (v ≠ 0)] : IntCast (PeriodicDistribution v) :=
  ⟨fun m ↦ ofTemperedSequence v Fact.out (m : TemperedSequence)⟩
@[simp, grind =] theorem one_apply (v : ℝ) [Fact (v ≠ 0)] (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (1 : PeriodicDistribution v) φ = ∑' k : ℤ, (φ ((k : ℝ) * v) : ℂ) := diracComb_apply v Fact.out φ
@[simp, grind =] theorem fourierCoeffSeq_one (v : ℝ) [Fact (v ≠ 0)] :
    fourierCoeffSeq v Fact.out (1 : PeriodicDistribution v) = 1 :=
  fourierCoeffSeq_ofTemperedSequence v Fact.out 1
@[simp, grind =] theorem fourierCoeffSeq_mul (v : ℝ) [Fact (v ≠ 0)]
    (t s : PeriodicDistribution v) : fourierCoeffSeq v Fact.out (t * s) =
      fourierCoeffSeq v Fact.out t * fourierCoeffSeq v Fact.out s :=
  fourierCoeffSeq_ofTemperedSequence v Fact.out _
/-- Injectivity of `fourierCoeffSeq v hv` (`v ≠ 0`). -/
theorem fourierCoeffSeq_injective (v : ℝ) (hv : v ≠ 0) :
    Function.Injective (fourierCoeffSeq v hv) := (fourierLinearEquiv v hv).injective
instance instCommRing (v : ℝ) [Fact (v ≠ 0)] : CommRing (PeriodicDistribution v) :=
  Function.Injective.commRing (fourierCoeffSeq v Fact.out) (fourierCoeffSeq_injective v Fact.out)
    (map_zero (fourierLinearEquiv v Fact.out)) (fourierCoeffSeq_one v)
    (fun x y ↦ map_add (fourierLinearEquiv v Fact.out) x y) (fourierCoeffSeq_mul v)
    (fun x ↦ map_neg (fourierLinearEquiv v Fact.out) x)
    (fun x y ↦ map_sub (fourierLinearEquiv v Fact.out) x y)
    (fun n x ↦ map_nsmul (fourierLinearEquiv v Fact.out) n x)
    (fun n x ↦ map_zsmul (fourierLinearEquiv v Fact.out) n x)
    (fun x n ↦ fourierCoeffSeq_ofTemperedSequence v Fact.out (fourierCoeffSeq v Fact.out x ^ n))
    (fun n ↦ fourierCoeffSeq_ofTemperedSequence v Fact.out (n : TemperedSequence))
    (fun n ↦ fourierCoeffSeq_ofTemperedSequence v Fact.out (n : TemperedSequence))
instance instAlgebra (v : ℝ) [Fact (v ≠ 0)] : Algebra ℂ (PeriodicDistribution v) where
  algebraMap :=
    { toFun c := c • (1 : PeriodicDistribution v), map_one' := one_smul ℂ 1,
      map_mul' c d := fourierCoeffSeq_injective v Fact.out (TemperedSequence.ext (funext fun n ↦ by
        have hm := fourierCoeffSeq_mul v (c • (1 : PeriodicDistribution v))
          (d • (1 : PeriodicDistribution v))
        change (fourierCoeffSeq v Fact.out ((c * d) • (1 : PeriodicDistribution v))) n =
          (fourierCoeffSeq v Fact.out ((c • (1 : PeriodicDistribution v)) *
            (d • (1 : PeriodicDistribution v)))) n
        rw [hm, TemperedSequence.mul_apply, fourierCoeffSeq_apply, fourierCoeffSeq_apply,
          fourierCoeffSeq_apply, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_smul,
          ← fourierCoeffSeq_apply, fourierCoeffSeq_one, TemperedSequence.one_apply]; ring)),
      map_zero' := zero_smul ℂ 1, map_add' c d := add_smul c d 1 }
  commutes' _ _ := mul_comm _ _
  smul_def' c t := fourierCoeffSeq_injective v Fact.out (TemperedSequence.ext (funext fun n ↦ by
    have hm := fourierCoeffSeq_mul v (c • (1 : PeriodicDistribution v)) t
    have h1n : fourierCoeff v Fact.out 1 n = 1 :=
      congrArg (fun a : TemperedSequence ↦ a n) (fourierCoeffSeq_one v)
    change (fourierCoeffSeq v Fact.out (c • t)) n =
      (fourierCoeffSeq v Fact.out ((c • (1 : PeriodicDistribution v)) * t)) n
    rw [hm, TemperedSequence.mul_apply, fourierCoeffSeq_apply, fourierCoeffSeq_apply,
      fourierCoeffSeq_apply, fourierCoeff_smul, fourierCoeff_smul, h1n]; ring))
instance instNontrivial (v : ℝ) [Fact (v ≠ 0)] : Nontrivial (PeriodicDistribution v) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (by
    have h0 := congrArg (fun t : PeriodicDistribution v ↦ fourierCoeffSeq v Fact.out t 0) h
    have hz : fourierCoeffSeq v Fact.out (0 : PeriodicDistribution v) 0 = 0 :=
      congrArg (fun a : TemperedSequence ↦ a 0) (map_zero (fourierLinearEquiv v Fact.out))
    rw [hz, fourierCoeffSeq_one, TemperedSequence.one_apply] at h0; exact h0)⟩⟩

/-- The Fourier series `ℂ`-algebra isomorphism
`PeriodicDistribution v ≃ₐ[ℂ] TemperedSequence` (`𝓓'_v(ℝ) ≃ₐ[ℂ] 𝓢'(ℤ)`) for `[Fact (v ≠ 0)]`. -/
@[expose] def fourierAlgEquiv (v : ℝ) [Fact (v ≠ 0)] :
    PeriodicDistribution v ≃ₐ[ℂ] TemperedSequence :=
  { fourierLinearEquiv v Fact.out with
    map_mul' := fourierCoeffSeq_mul v
    commutes' c := TemperedSequence.ext (funext fun n ↦ by
      have h1n : fourierCoeff v Fact.out 1 n = 1 :=
        congrArg (fun a : TemperedSequence ↦ a n) (fourierCoeffSeq_one v)
      change fourierCoeff v Fact.out (c • (1 : PeriodicDistribution v)) n =
        (algebraMap ℂ TemperedSequence c) n
      rw [TemperedSequence.algebraMap_apply, fourierCoeff_smul, h1n, mul_one]) }
@[simp, grind =] theorem fourierAlgEquiv_apply (v : ℝ) [Fact (v ≠ 0)] (t : PeriodicDistribution v)
    (n : ℤ) : fourierAlgEquiv v t n = fourierCoeff v Fact.out t n := by simp [fourierAlgEquiv]
@[simp, grind =] theorem fourierAlgEquiv_symm_apply (v : ℝ) [Fact (v ≠ 0)]
    (a : TemperedSequence) : (fourierAlgEquiv v).symm a = ofTemperedSequence v Fact.out a := by
  simp [fourierAlgEquiv]

end ConvolutionAlgebra

end PaperLib.PeriodicDistribution

end
