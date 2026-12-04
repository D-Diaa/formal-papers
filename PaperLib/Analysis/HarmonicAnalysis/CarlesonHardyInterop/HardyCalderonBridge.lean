module

public import PaperLib.Analysis.HarmonicAnalysis.AtomicHardy
public import PaperLib.Analysis.HarmonicAnalysis.BMOMultiplier
public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHardyInterop.CarlesonTentBox
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHardyInterop.DyadicOscillation
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHardyInterop.HardyMolecule
public import TauCeti.Analysis.Fourier.Adjoint
public import TauCeti.Analysis.Fourier.AreaEnergy

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Atomic Hardy–BMO, Calderón–Zygmund Molecules, Fourier Area–Energy & Carleson Oscillation Bridges

This module links the Carleson box and tent-space framework (`CarlesonTentBox`), Hardy molecule
decay theory (`HardyMolecule`), and dyadic `BMO` oscillation measures (`DyadicOscillation`) with
atomic Hardy theory (`AtomicHardy`), real-line `BMO` multipliers (`BMOMultiplier`),
Calderón–Zygmund operators (`CalderonZygmund`), and Fourier adjoint and area–energy inequalities
(`TauCeti.Analysis.Fourier.{Adjoint,AreaEnergy}`).

## Main declarations

* `Analysis.CarlesonHardyInterop.finiteAtomicSum`,
  `Analysis.CarlesonHardyInterop.memAtomicHardy_finiteAtomicSum`,
  `Analysis.CarlesonHardyInterop.atomicHardy_bmo_pairing_bound`,
  `Analysis.CarlesonHardyInterop.atomicHardy_bmo_pairing_bound_real`,
  `Analysis.CarlesonHardyInterop.bmoMultiplier_atomicHardy_pairing_bound`,
  `Analysis.CarlesonHardyInterop.memBMO_iff_bdd_finiteAtomic_pairing`:
  finite `(1, q)`-atomic Hardy decompositions, Fefferman–Stein `H¹_at`–`BMO` duality pairing bounds,
  smooth compactly supported `BMO` multiplier bridge, and finite-atomic testing criterion for `BMO`.
* `Analysis.CarlesonHardyInterop.HasWeakAdjointOneZero`,
  `Analysis.CarlesonHardyInterop.calderonZygmund_maps_atom_to_molecule`,
  `Analysis.CarlesonHardyInterop.rieszTransform_maps_atom_to_molecule`,
  `Analysis.CarlesonHardyInterop.hilbertTransform_maps_atom_to_molecule`:
  Calderón–Zygmund atom-to-molecule mapping under `T^*(1) = 0` and unconditional Riesz and Hilbert
  transform atom-to-molecule theorems via Plancherel cancellation.
* `Analysis.CarlesonHardyInterop.fourier_adjoint_convolution_kernel`,
  `Analysis.CarlesonHardyInterop.closedCurveVelocityAtom`,
  `Analysis.CarlesonHardyInterop.isBallHardyAtom_closedCurveVelocityAtom_of_signedArea_ne_zero`,
  `Analysis.CarlesonHardyInterop.bmo_closedCurveVelocity_pairing_bound`:
  Fourier adjoint convolution reflection and closed-curve area–energy Hardy atom bridges.
* `Analysis.CarlesonHardyInterop.bmo_carleson_oscillation_bridge`,
  `Analysis.CarlesonHardyInterop.bmoOscillation_tentSpace_embedding`:
  Carleson box and tent-space embeddings for the dyadic martingale oscillation measure
  `bmoOscillationMeasure` induced by `BMO` functions on `ι → ℝ`.
* Non-vacuity and sharpness witnesses for atomic pairing, Hardy molecules, `T^*(1) = 0` necessity,
  closed-curve area–energy atoms, and nontrivial `BMO` Carleson oscillation measures.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace Analysis.CarlesonHardyInterop

/-! ### 1. Finite Atomic Hardy Sums and Fefferman–Stein $\mathcal{H}^1$–$\mathrm{BMO}$ Duality -/

section FiniteAtomic

variable {X F κ : Type*}

/-- A finite `(1, q)`-atomic linear combination `∑ k ∈ s, lam k • a k` on `X`. -/
@[expose] def finiteAtomicSum [AddCommMonoid F] [SMul ℝ F]
    (s : Finset κ) (lam : κ → ℝ) (a : κ → X → F) (x : X) : F :=
  ∑ k ∈ s, lam k • a k x

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.finiteAtomicSum`. -/
theorem finiteAtomicSum_def [AddCommMonoid F] [SMul ℝ F]
    (s : Finset κ) (lam : κ → ℝ) (a : κ → X → F) :
    finiteAtomicSum s lam a = fun x ↦ ∑ k ∈ s, lam k • a k x :=
  rfl

/-- Evaluation of `finiteAtomicSum` at a point `x : X`. -/
@[simp, grind =]
theorem finiteAtomicSum_apply [AddCommMonoid F] [SMul ℝ F]
    (s : Finset κ) (lam : κ → ℝ) (a : κ → X → F) (x : X) :
    finiteAtomicSum s lam a x = ∑ k ∈ s, lam k • a k x :=
  rfl

/-- The empty finite atomic sum vanishes identically. -/
@[simp]
theorem finiteAtomicSum_empty [AddCommMonoid F] [SMul ℝ F] (lam : κ → ℝ) (a : κ → X → F) :
    finiteAtomicSum (∅ : Finset κ) lam a = 0 := by
  ext x; simp

/-- Singleton finite atomic sum `lam k • a k`. -/
theorem finiteAtomicSum_singleton [AddCommMonoid F] [SMul ℝ F]
    (k : κ) (lam : κ → ℝ) (a : κ → X → F) :
    finiteAtomicSum ({k} : Finset κ) lam a = fun x ↦ lam k • a k x := by
  ext x; simp

/-- Scalar homogeneity of `finiteAtomicSum` in the real scalar `c`. -/
theorem finiteAtomicSum_const_smul [AddCommMonoid F] [Module ℝ F]
    (c : ℝ) (s : Finset κ) (lam : κ → ℝ) (a : κ → X → F) :
    c • finiteAtomicSum s lam a = finiteAtomicSum s (fun k ↦ c * lam k) a := by
  ext x; simp only [Pi.smul_apply, finiteAtomicSum_apply, smul_sum, mul_smul]

private lemma sum_equivFin_eq {M κ : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {s : Finset κ} (e : s ≃ Fin s.card) (g : ℕ → M) (f : κ → M)
    (h0 : ∀ n, s.card ≤ n → g n = 0) (h1 : ∀ k : Fin s.card, g k = f (e.symm k).1) :
    (∑' n, g n) = ∑ k ∈ s, f k := by
  rw [tsum_eq_sum (s := Finset.range s.card) fun n hn ↦
      h0 n (by simpa [Finset.mem_range, not_lt] using hn),
    Finset.sum_range, Finset.sum_congr rfl fun k _ ↦ h1 k,
    Equiv.sum_comp e.symm fun k : s ↦ f k.1, Finset.sum_coe_sort s f]

/-- Every nonempty finite `(1, q)`-atomic combination belongs to `MeasureTheory.MemAtomicHardy`
with extended atomic Hardy norm bounded by `∑ k ∈ s, ‖lam k‖ₑ`. -/
theorem memAtomicHardy_finiteAtomicSum [PseudoMetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {q : ℝ≥0∞}
    {s : Finset κ} (hs : s.Nonempty) (lam : κ → ℝ) (a : κ → X → F)
    (ha : ∀ k ∈ s, MeasureTheory.IsBallHardyAtom μ q (a k)) :
    MeasureTheory.MemAtomicHardy μ q (finiteAtomicSum s lam a) ∧
      MeasureTheory.eAtomicHardyNorm μ q (finiteAtomicSum s lam a) ≤ ∑ k ∈ s, ‖lam k‖ₑ := by
  classical
  obtain ⟨k₀, hk₀⟩ := hs
  let e : s ≃ Fin s.card := s.equivFin
  let lam' : ℕ → ℝ := fun n ↦ if h : n < s.card then lam (e.symm ⟨n, h⟩).1 else 0
  let a' : ℕ → X → F := fun n ↦ if h : n < s.card then a (e.symm ⟨n, h⟩).1 else a k₀
  have hsum_lam : Summable fun n ↦ |lam' n| :=
    summable_of_ne_finset_zero (s := Finset.range s.card) fun n hn ↦ by
      have hge : s.card ≤ n := by simpa using hn
      simp [lam', hge]
  have ha' : ∀ n, MeasureTheory.IsBallHardyAtom μ q (a' n) := fun n ↦ by
    by_cases hn : n < s.card
    · simpa [a', hn] using ha (e.symm ⟨n, hn⟩).1 (e.symm ⟨n, hn⟩).2
    · simpa [a', hn] using ha k₀ hk₀
  have heq : finiteAtomicSum s lam a =ᵐ[μ] fun x ↦ ∑' n, lam' n • a' n x :=
    .of_eq (funext fun x ↦ by
      rw [finiteAtomicSum_apply]
      exact (sum_equivFin_eq e (fun n ↦ lam' n • a' n x) (fun k ↦ lam k • a k x)
        (fun n hn ↦ by simp [lam', not_lt.2 hn])
        (fun k ↦ by simp [lam', a', k.isLt])).symm)
  have hdec : MeasureTheory.IsAtomicHardyDecomp μ q (finiteAtomicSum s lam a) lam' a' :=
    ⟨hsum_lam, ha', heq⟩
  have hnorm_sum : (∑' n, ‖lam' n‖ₑ) = ∑ k ∈ s, ‖lam k‖ₑ :=
    sum_equivFin_eq e (fun n ↦ ‖lam' n‖ₑ) (fun k ↦ ‖lam k‖ₑ)
      (fun n hn ↦ by simp [lam', not_lt.2 hn]) (fun k ↦ by simp [lam', k.isLt])
  exact ⟨⟨lam', a', hdec⟩, hdec.eAtomicHardyNorm_le.trans_eq hnorm_sum⟩

/-- General `(1, ∞)`-atomic finite-sum pairing bound on arbitrary pseudometric measure spaces
`(X, μ)` for any `b : X → ℝ` integrable on finite-measure balls. -/
theorem enorm_integral_mul_finiteAtomicSum_le_bmoSeminorm [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {b : X → ℝ}
    (hb : ∀ (c : X) {r : ℝ}, 0 < r → μ (Metric.ball c r) < ∞ → IntegrableOn b (Metric.ball c r) μ)
    (s : Finset κ) (lam : κ → ℝ) (a : κ → X → ℝ)
    (ha : ∀ k ∈ s, MeasureTheory.IsBallHardyAtom μ ∞ (a k)) :
    Integrable (fun x ↦ b x * finiteAtomicSum s lam a x) μ ∧
      ‖∫ x, b x * finiteAtomicSum s lam a x ∂μ‖ₑ ≤ TauCeti.bmoSeminorm b μ * ∑ k ∈ s, ‖lam k‖ₑ := by
  have hterm : ∀ k ∈ s, Integrable (fun x ↦ lam k * (b x * a k x)) μ := fun k hk ↦
    ((ha k hk).integrable_mul_of_top hb).const_mul (lam k)
  have hsum_eq : (fun x ↦ b x * finiteAtomicSum s lam a x) =
      fun x ↦ ∑ k ∈ s, lam k * (b x * a k x) := by
    ext x; simp [finiteAtomicSum_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  refine ⟨hsum_eq ▸ integrable_finsetSum s hterm, ?_⟩
  rw [hsum_eq, integral_finsetSum s hterm]
  calc ‖∑ k ∈ s, ∫ x, lam k * (b x * a k x) ∂μ‖ₑ
    _ ≤ ∑ k ∈ s, ‖∫ x, lam k * (b x * a k x) ∂μ‖ₑ := eNorm_sum_le _ _
    _ = ∑ k ∈ s, ‖lam k‖ₑ * ‖∫ x, b x * a k x ∂μ‖ₑ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, eNorm_mul]
    _ ≤ ∑ k ∈ s, ‖lam k‖ₑ * TauCeti.bmoSeminorm b μ :=
      Finset.sum_le_sum fun k hk ↦
        mul_le_mul_right ((ha k hk).enorm_integral_mul_le_bmoSeminorm hb) _
    _ = TauCeti.bmoSeminorm b μ * ∑ k ∈ s, ‖lam k‖ₑ := by rw [← Finset.sum_mul, mul_comm]

/-- **Fefferman–Stein finite-atomic $\mathcal{H}^1$–$\mathrm{BMO}$ pairing bound** (`1 < q ≤ ∞`):
on Euclidean space `EuclideanSpace ℝ ι` with Haar measure `μ`, for every `b ∈ BMO(μ)` (not
necessarily bounded!) and every finite `(1, q)`-atomic combination `∑ k ∈ s, lam k • a k`, the
product `b * ∑ k ∈ s, lam k • a k` is integrable and satisfies
`‖∫ b * ∑ k ∈ s, lam k • a k‖ₑ ≤ C * bmoSeminorm b μ * ∑ k ∈ s, ‖lam k‖ₑ`,
where `C > 0` depends only on `ι` and `q`. -/
theorem atomicHardy_bmo_pairing_bound (ι : Type*) [Fintype ι] {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
      {b : EuclideanSpace ℝ ι → ℝ}, TauCeti.MemBMO b μ →
      ∀ {κ : Type*} (s : Finset κ) (lam : κ → ℝ) (a : κ → EuclideanSpace ℝ ι → ℝ),
      (∀ k ∈ s, MeasureTheory.IsBallHardyAtom μ q (a k)) →
      Integrable (fun x ↦ b x * finiteAtomicSum s lam a x) μ ∧
        ‖∫ x, b x * finiteAtomicSum s lam a x ∂μ‖ₑ ≤
          C * TauCeti.bmoSeminorm b μ * ∑ k ∈ s, ‖lam k‖ₑ := by
  obtain ⟨C, hCpos, hC⟩ :=
    MeasureTheory.exists_enorm_integral_mul_le_bmoSeminorm_of_isBallHardyAtom ι hq
  refine ⟨C, hCpos, fun {μ} _ {b} hb {κ} s lam a ha ↦ ?_⟩
  have hterm : ∀ k ∈ s, Integrable (fun x ↦ b x * a k x) μ ∧
      ‖∫ x, b x * a k x ∂μ‖ₑ ≤ C * TauCeti.bmoSeminorm b μ := fun k hk ↦ hC hb (ha k hk)
  have hterm_int : ∀ k ∈ s, Integrable (fun x ↦ lam k * (b x * a k x)) μ := fun k hk ↦
    (hterm k hk).1.const_mul (lam k)
  have hsum_eq : (fun x ↦ b x * finiteAtomicSum s lam a x) =
      fun x ↦ ∑ k ∈ s, lam k * (b x * a k x) := by
    ext x; simp [finiteAtomicSum_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  refine ⟨hsum_eq ▸ integrable_finsetSum s hterm_int, ?_⟩
  rw [hsum_eq, integral_finsetSum s hterm_int]
  calc ‖∑ k ∈ s, ∫ x, lam k * (b x * a k x) ∂μ‖ₑ
    _ ≤ ∑ k ∈ s, ‖∫ x, lam k * (b x * a k x) ∂μ‖ₑ := eNorm_sum_le _ _
    _ = ∑ k ∈ s, ‖lam k‖ₑ * ‖∫ x, b x * a k x ∂μ‖ₑ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, eNorm_mul]
    _ ≤ ∑ k ∈ s, ‖lam k‖ₑ * ((C : ℝ≥0∞) * TauCeti.bmoSeminorm b μ) :=
      Finset.sum_le_sum fun k hk ↦ mul_le_mul_right (hterm k hk).2 _
    _ = (C : ℝ≥0∞) * TauCeti.bmoSeminorm b μ * ∑ k ∈ s, ‖lam k‖ₑ := by
      rw [← Finset.sum_mul, mul_comm]

/-- Real-line specialization of `atomicHardy_bmo_pairing_bound` via the canonical projection
isometry `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
theorem atomicHardy_bmo_pairing_bound_real {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {u : ℝ → ℝ}, TauCeti.MemBMO u volume →
      ∀ {κ : Type*} (s : Finset κ) (lam : κ → ℝ) (A : κ → ℝ → ℝ),
      (∀ k ∈ s, MeasureTheory.IsBallHardyAtom volume q (A k)) →
      Integrable (fun x ↦ u x * finiteAtomicSum s lam A x) volume ∧
        ‖∫ x, u x * finiteAtomicSum s lam A x ∂volume‖ₑ ≤
          C * TauCeti.bmoSeminorm u volume * ∑ k ∈ s, ‖lam k‖ₑ := by
  obtain ⟨C₂, hC₂pos, hC₂⟩ := atomicHardy_bmo_pairing_bound (Fin 1) hq
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun z ↦ z 0
      invFun := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ t)
      left_inv := fun z ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun z ↦ by
        change |z 0| = ‖z‖
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs] }
  let em : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ := e.toHomeomorph.toMeasurableEquiv
  have hem_mp : MeasurePreserving em volume volume :=
    TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) 0
  have hem_map : (volume : Measure (EuclideanSpace ℝ (Fin 1))).map em = (1 : ℝ≥0∞) • volume := by
    simpa using hem_mp.map_eq
  have hpre_ball : ∀ c : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ,
      (em : EuclideanSpace ℝ (Fin 1) → ℝ) ⁻¹' Metric.ball (em c) r = Metric.ball c r := fun c r ↦ by
    ext z
    simp only [Set.mem_preimage, Metric.mem_ball]
    change dist (e z) (e c) < r ↔ dist z c < r
    rw [e.isometry.dist_eq]
  have hball_vol : ∀ c : EuclideanSpace ℝ (Fin 1), ∀ r : ℝ,
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (Metric.ball c r) =
        (volume : Measure ℝ) (Metric.ball (em c) r) := fun c r ↦ by
    rw [← hpre_ball c r, ← hem_mp.measure_preimage (measurableSet_ball.nullMeasurableSet)]
  refine ⟨C₂, hC₂pos, fun {u} hu {κ} s lam A hA ↦ ?_⟩
  have hu_loc : LocallyIntegrable (u ∘ em) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    locallyIntegrable_iff.2 fun K hK ↦ by
      have h1 : IntegrableOn u (em '' K) volume :=
        hu.locallyIntegrable.integrableOn_isCompact (hK.image e.continuous)
      have h2 := (hem_mp.integrableOn_comp_preimage em.measurableEmbedding).2 h1
      rwa [em.preimage_image] at h2
  have hu_bmo_le : TauCeti.bmoSeminorm (u ∘ em) (volume : Measure (EuclideanSpace ℝ (Fin 1))) ≤
      TauCeti.bmoSeminorm u volume := TauCeti.bmoSeminorm_le fun c r ↦ by
    rw [← hpre_ball c r]
    have havg := TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
      hem_map one_ne_zero ENNReal.one_ne_top u (Metric.ball (em c) r)
    exact havg.le.trans (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm u volume (em c) r)
  have hu_bmo := TauCeti.memBMO_iff.2 ⟨hu_loc, hu_bmo_le.trans_lt hu.bmoSeminorm_lt_top⟩
  have hA' : ∀ k ∈ s, MeasureTheory.IsBallHardyAtom (volume : Measure (EuclideanSpace ℝ (Fin 1))) q
      (A k ∘ em) := fun k hk ↦ by
    obtain ⟨hk_int, c, r, hr, hB0, hBtop, hsupp_k, hmean_k, hnorm_k⟩ := hA k hk
    refine ⟨(hem_mp.integrable_comp_emb em.measurableEmbedding).2 hk_int, em.symm c, r, hr,
      by simpa [hball_vol] using hB0, by simpa [hball_vol] using hBtop, fun z hz ↦ ?_,
      by simpa only [Function.comp_apply] using hem_mp.integral_comp' (A k) |>.trans hmean_k, ?_⟩
    · refine hsupp_k (em z) ?_
      have hdist : dist (em z) c = dist z (em.symm c) := by
        change dist (e z) c = dist z (e.symm c)
        rw [← e.apply_symm_apply c]
        exact e.isometry.dist_eq z (e.symm c)
      rwa [Metric.mem_ball, hdist]
    · rw [MeasureTheory.eLpNorm_comp_measurePreserving hk_int.aestronglyMeasurable hem_mp,
        hball_vol (em.symm c) r]; simpa using hnorm_k
  obtain ⟨hint_e, hbd_e⟩ := hC₂ hu_bmo s lam (fun k ↦ A k ∘ em) hA'
  have hcomp_eq : (fun z ↦ (u ∘ em) z * finiteAtomicSum s lam (fun k ↦ A k ∘ em) z) =
      (fun x ↦ u x * finiteAtomicSum s lam A x) ∘ em := by ext z; simp [finiteAtomicSum_apply]
  rw [hcomp_eq] at hint_e
  have hint_val : ∫ z, (u ∘ em) z * finiteAtomicSum s lam (fun k ↦ A k ∘ em) z ∂volume =
      ∫ x, u x * finiteAtomicSum s lam A x ∂volume := by
    rw [hcomp_eq]; exact hem_mp.integral_comp' (fun x ↦ u x * finiteAtomicSum s lam A x)
  rw [hint_val] at hbd_e
  refine ⟨(hem_mp.integrable_comp_emb em.measurableEmbedding).1 hint_e, hbd_e.trans ?_⟩
  gcongr

/-- Bridge between smooth compactly supported `BMO(ℝ)` multipliers (`BMOMultiplier`) and finite
`(1, q)`-atomic Hardy pairings: for any `φ ∈ C¹_c(ℝ)` supported in `[a, b]` (`a < b`), any
`u ∈ BMO(ℝ)` yields a bounded pairing `‖∫ (φ * u) * ∑ k ∈ s, lam k • A k‖ₑ` controlled by
`C * (‖u‖_{BMO} + ⨍_{Ioo a b} |u|) * ∑ k ∈ s, ‖lam k‖ₑ`. -/
theorem bmoMultiplier_atomicHardy_pairing_bound {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Set.Icc a b) {q : ℝ≥0∞} (hq : 1 < q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ → ℝ, TauCeti.MemBMO u volume →
      ∀ {κ : Type*} (s : Finset κ) (lam : κ → ℝ) (A : κ → ℝ → ℝ),
      (∀ k ∈ s, MeasureTheory.IsBallHardyAtom volume q (A k)) →
      Integrable (fun x ↦ (φ x * u x) * finiteAtomicSum s lam A x) volume ∧
        ‖∫ x, (φ x * u x) * finiteAtomicSum s lam A x ∂volume‖ₑ ≤
          ENNReal.ofReal (K * ((TauCeti.bmoSeminorm u volume).toReal +
            ⨍ x in Set.Ioo a b, |u x|)) * ∑ k ∈ s, ‖lam k‖ₑ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := MeasureTheory.exists_bmoSeminorm_mul_le_of_contDiff hab hφ hsupp
  obtain ⟨C₂, _, hC₂⟩ := atomicHardy_bmo_pairing_bound_real hq
  refine ⟨(C₂ : ℝ) * C₁, mul_nonneg C₂.coe_nonneg hC₁_nn, fun u hu {κ} s lam A hA ↦ ?_⟩
  obtain ⟨hφu_bmo, hφu_bd⟩ := hC₁ u hu
  obtain ⟨hint, hbd⟩ := hC₂ hφu_bmo s lam A hA
  refine ⟨hint, hbd.trans ?_⟩
  calc (C₂ : ℝ≥0∞) * TauCeti.bmoSeminorm (fun x ↦ φ x * u x) volume * ∑ k ∈ s, ‖lam k‖ₑ
    _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (C₁ * ((TauCeti.bmoSeminorm u volume).toReal +
          ⨍ x in Set.Ioo a b, |u x|)) * ∑ k ∈ s, ‖lam k‖ₑ := by gcongr
    _ = ENNReal.ofReal (((C₂ : ℝ) * C₁) * ((TauCeti.bmoSeminorm u volume).toReal +
          ⨍ x in Set.Ioo a b, |u x|)) * ∑ k ∈ s, ‖lam k‖ₑ := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C₂.coe_nonneg, mul_assoc]

/-- Converse finite-atomic duality characterization of `TauCeti.MemBMO`: on `EuclideanSpace ℝ ι`,
a locally integrable function `b` belongs to `BMO` if and only if its pairing against all finite
`(1, ∞)`-atomic combinations is uniformly bounded by a constant multiple of `∑ k ∈ s, ‖lam k‖ₑ`. -/
theorem memBMO_iff_bdd_finiteAtomic_pairing {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {b : EuclideanSpace ℝ ι → ℝ} (hb : LocallyIntegrable b μ) :
    TauCeti.MemBMO b μ ↔ ∃ M : ℝ≥0, ∀ (s : Finset ℕ) (lam : ℕ → ℝ)
      (a : ℕ → EuclideanSpace ℝ ι → ℝ),
      (∀ k ∈ s, MeasureTheory.IsBallHardyAtom μ ∞ (a k)) →
      ‖∫ x, b x * finiteAtomicSum s lam a x ∂μ‖ₑ ≤ M * ∑ k ∈ s, ‖lam k‖ₑ := by
  constructor
  · intro hb_bmo
    obtain ⟨C, _, hC⟩ := atomicHardy_bmo_pairing_bound ι (q := ∞) ENNReal.one_lt_top
    refine ⟨C * (TauCeti.bmoSeminorm b μ).toNNReal, fun s lam a ha ↦ ?_⟩
    have hbd := (hC hb_bmo s lam a ha).2
    rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal hb_bmo.bmoSeminorm_ne_top]
  · rintro ⟨M, hM⟩
    refine (MeasureTheory.memBMO_iff_bdd_hardyAtom_pairing hb).2 ?_
    refine (sSup_le (a := (M : ℝ≥0∞)) ?_).trans_lt (ENNReal.coe_lt_top (r := M))
    rintro S ⟨a, ha, rfl⟩
    have hsingle := hM {0} (fun _ ↦ 1) (fun _ ↦ a) (fun _ _ ↦ ha)
    simpa [finiteAtomicSum_singleton] using hsingle

end FiniteAtomic

/-! ### 2. Calderón–Zygmund Atom-to-Molecule Mapping & Plancherel Cancellation -/

section CZMolecule

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G]

/-- Weak `T^*(1) = 0` adjoint cancellation condition for a bounded operator
`T : Lp H 2 volume →L[ℝ] Lp G 2 volume`: for every ball-supported `L²` function `f` with zero
integral and every constant vector `g₀ : G`, the inner product `⟪f, T† (1_{B(c, R)} g₀)⟫_{L²}`
converges to `0` as `R → ∞`. -/
@[expose] def HasWeakAdjointOneZero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)) : Prop :=
  ∀ (c : V) (r : ℝ), 0 < r → ∀ (f : Lp H 2 (volume : Measure V)),
    (∀ᵐ x, x ∉ Metric.ball c r → f x = 0) → Integrable (f : V → H) (volume : Measure V) →
    (∫ x, f x = 0) → ∀ (g₀ : G),
    Tendsto (fun R : ℝ ↦
      ⟪f, ContinuousLinearMap.adjoint T
        (indicatorConstLp 2 (measurableSet_ball : MeasurableSet (Metric.ball c R))
          measure_ball_lt_top.ne g₀)⟫_ℝ) atTop (𝓝 0)

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.HasWeakAdjointOneZero`. -/
theorem hasWeakAdjointOneZero_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)) :
    HasWeakAdjointOneZero T =
      (∀ (c : V) (r : ℝ), 0 < r → ∀ (f : Lp H 2 (volume : Measure V)),
        (∀ᵐ x, x ∉ Metric.ball c r → f x = 0) → Integrable (f : V → H) (volume : Measure V) →
        (∫ x, f x = 0) → ∀ (g₀ : G),
        Tendsto (fun R : ℝ ↦
          ⟪f, ContinuousLinearMap.adjoint T
            (indicatorConstLp 2 (measurableSet_ball : MeasurableSet (Metric.ball c R))
              measure_ball_lt_top.ne g₀)⟫_ℝ) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `HasWeakAdjointOneZero`. -/
@[simp, grind =]
theorem hasWeakAdjointOneZero_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)} :
    HasWeakAdjointOneZero T ↔
      ∀ (c : V) (r : ℝ), 0 < r → ∀ (f : Lp H 2 (volume : Measure V)),
        (∀ᵐ x, x ∉ Metric.ball c r → f x = 0) → Integrable (f : V → H) (volume : Measure V) →
        (∫ x, f x = 0) → ∀ (g₀ : G),
        Tendsto (fun R : ℝ ↦
          ⟪f, ContinuousLinearMap.adjoint T
            (indicatorConstLp 2 (measurableSet_ball : MeasurableSet (Metric.ball c R))
              measure_ball_lt_top.ne g₀)⟫_ℝ) atTop (𝓝 0) :=
  Iff.rfl

private lemma tendsto_inner_adjoint_indicatorConstLp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V))
    (f : Lp H 2 (volume : Measure V)) (c : V) (g₀ : G)
    (hInt : Integrable (T f : V → G) (volume : Measure V)) :
    Tendsto (fun R : ℝ ↦ ⟪f, ContinuousLinearMap.adjoint T
      (indicatorConstLp 2 (measurableSet_ball : MeasurableSet (Metric.ball c R))
        measure_ball_lt_top.ne g₀)⟫_ℝ)
      atTop (𝓝 ⟪∫ x, (T f : V → G) x, g₀⟫_ℝ) := by
  let χR : ℝ → Lp G 2 (volume : Measure V) := fun R ↦ indicatorConstLp 2
    (measurableSet_ball : MeasurableSet (Metric.ball c R)) measure_ball_lt_top.ne g₀
  have heq_inner : ∀ R : ℝ,
      ⟪f, ContinuousLinearMap.adjoint T (χR R)⟫_ℝ =
        ∫ x in Metric.ball c R, ⟪(T f : V → G) x, g₀⟫_ℝ := fun R ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    calc ∫ x, ⟪(T f : V → G) x, (χR R) x⟫_ℝ
      _ = ∫ x, ⟪(T f : V → G) x, (Metric.ball c R).indicator (fun _ ↦ g₀) x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (μ := (volume : Measure V)) (p := 2)
          (hs := (measurableSet_ball : MeasurableSet (Metric.ball c R)))
          (hμs := measure_ball_lt_top.ne) (c := g₀)] with x hx
        rw [hx]
      _ = ∫ x, (Metric.ball c R).indicator (fun x ↦ ⟪(T f : V → G) x, g₀⟫_ℝ) x :=
        integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x ∈ Metric.ball c R <;> simp [hx])
      _ = ∫ x in Metric.ball c R, ⟪(T f : V → G) x, g₀⟫_ℝ :=
        integral_indicator measurableSet_ball
  have hinner_int : Integrable (fun x ↦ ⟪(T f : V → G) x, g₀⟫_ℝ) (volume : Measure V) := by
    let L : G →L[ℝ] ℝ := innerSL ℝ g₀
    have hL : (fun x ↦ ⟪(T f : V → G) x, g₀⟫_ℝ) = fun x ↦ L ((T f : V → G) x) := by
      ext x; simp [L, real_inner_comm]
    exact hL ▸ L.integrable_comp hInt
  have hdom : Tendsto (fun R : ℝ ↦
      ∫ x, (Metric.ball c R).indicator (fun y ↦ ⟪(T f : V → G) y, g₀⟫_ℝ) x)
      atTop (𝓝 (∫ x, ⟪(T f : V → G) x, g₀⟫_ℝ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖⟪(T f : V → G) x, g₀⟫_ℝ‖)
      (Eventually.of_forall fun _ ↦ hinner_int.aestronglyMeasurable.indicator measurableSet_ball)
      (.of_forall fun R ↦ .of_forall fun x ↦ by by_cases hx : x ∈ Metric.ball c R <;> simp [hx])
      hinner_int.norm ?_
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (dist x c)] with R hR
    simp [Metric.mem_ball.2 hR]
  have hcomm : ∫ x, ⟪(T f : V → G) x, g₀⟫_ℝ = ⟪(∫ x, (T f : V → G) x), g₀⟫_ℝ := by
    let L : G →L[ℝ] ℝ := innerSL ℝ g₀
    simpa [L, real_inner_comm] using L.integral_comp_comm hInt
  refine (hcomm ▸ hdom).congr fun R ↦ ?_
  rw [integral_indicator measurableSet_ball, ← heq_inner R]

/-- **Calderón–Zygmund atom-to-molecule theorem** (under `HasWeakAdjointOneZero`, i.e.,
`T^*(1) = 0`): every Calderón–Zygmund operator `T` satisfying `T^*(1) = 0` maps every `(1, 2)`-Hardy
atom supported in `ball c r` into a `(1, 2, ε)`-Hardy molecule `IsHardyMoleculeAt c r ε M` with
uniform bound `M` independent of `c`, `r`, and `a`. -/
theorem calderonZygmund_maps_atom_to_molecule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : Lp H 2 (volume : Measure V) →L[ℝ] Lp G 2 (volume : Measure V)}
    {K : V → V → H →L[ℝ] G} (hT : MeasureTheory.IsCalderonZygmundOperator T K)
    (hcancel : HasWeakAdjointOneZero T) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ≥0, ∀ {c : V} {r : ℝ} {a : V → H},
      Integrable a (volume : Measure V) → 0 < r → (∀ x ∉ Metric.ball c r, a x = 0) →
      ∫ x, a x = 0 → eLpNorm a 1 (volume : Measure V) ≤ 1 →
      eLpNorm a 2 (volume : Measure V) ≤ ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) →
      ∀ (ha_memLp : MemLp a 2 (volume : Measure V)),
      IsHardyMoleculeAt c r ε M (T (ha_memLp.toLp a) : V → G) := by
  obtain ⟨⟨C₀, C, δ, hK⟩, hrep, _⟩ := hT
  have hδ : 0 < δ := hK.2.2.1
  obtain ⟨M, hM⟩ := calderonZygmund_atom_weighted_decay T hK hrep (half_pos hδ) (half_lt_self hδ)
  refine ⟨δ / 2, half_pos hδ, M,
    fun {c} {r} {a} ha_int hr hsupp hmean hL1 hL2 ha_memLp ↦ ?_⟩
  let f_a : Lp H 2 (volume : Measure V) := ha_memLp.toLp a
  obtain ⟨hm_int, hm_wt⟩ := hM ha_int hr hsupp hmean hL1 hL2 ha_memLp
  refine ⟨hm_int, hr, half_pos hδ, ?_, hm_wt⟩
  have hfa_supp : ∀ᵐ x, x ∉ Metric.ball c r → f_a x = 0 :=
    ha_memLp.coeFn_toLp.mono fun x hx hxB ↦ hx ▸ hsupp x hxB
  have hfa_int : Integrable (f_a : V → H) (volume : Measure V) :=
    ha_int.congr ha_memLp.coeFn_toLp.symm
  have hfa_mean : ∫ x, f_a x = 0 := by rw [integral_congr_ae ha_memLp.coeFn_toLp]; exact hmean
  suffices hzero : ∀ g₀ : G, ⟪(∫ x, (T f_a : V → G) x), g₀⟫_ℝ = 0 by
    have hself := hzero (∫ x, (T f_a : V → G) x)
    rw [real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hself)
  intro g₀
  exact tendsto_nhds_unique (tendsto_inner_adjoint_indicatorConstLp T f_a c g₀ hm_int)
    (hcancel c r hr f_a hfa_supp hfa_int hfa_mean g₀)

/-- **Unconditional Riesz transform atom-to-molecule theorem**: on any `V` (`FiniteDimensional ℝ V`)
and complex Hilbert space `F`, `TauCeti.rieszTransform F v` maps every `(1, 2)`-Hardy atom on
`ball c r` into a `(1, 2, 1/2)`-Hardy molecule `IsHardyMoleculeAt c r (1/2) M` without any external
`T^*(1) = 0` hypothesis, proving `∫ rieszTransform F v f_a = 0` directly via Plancherel and
continuity of the `L¹` Fourier transform at `ξ = 0`. -/
theorem rieszTransform_maps_atom_to_molecule {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (v : V) :
    ∃ M : ℝ≥0, ∀ {c : V} {r : ℝ} {a : V → F},
      Integrable a (volume : Measure V) → 0 < r → (∀ x ∉ Metric.ball c r, a x = 0) →
      ∫ x, a x = 0 → eLpNorm a 1 (volume : Measure V) ≤ 1 →
      eLpNorm a 2 (volume : Measure V) ≤ ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) →
      ∀ (ha_memLp : MemLp a 2 (volume : Measure V)),
      IsHardyMoleculeAt c r (1 / 2) M (TauCeti.rieszTransform F v (ha_memLp.toLp a) : V → F) := by
  let := InnerProductSpace.rclikeToReal ℂ F
  have hCZ := MeasureTheory.isCalderonZygmundOperator_rieszTransform (V := V) (F := F) v
  obtain ⟨_, hrep, _⟩ := hCZ
  have hK := (MeasureTheory.isStandardCZKernel_rieszKernel (V := V) v).smul_id (𝕜 := ℝ) (F := F)
  obtain ⟨M, hM⟩ := calderonZygmund_atom_weighted_decay
    ((TauCeti.rieszTransform F v).restrictScalars ℝ) hK hrep
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨M, fun {c} {r} {a} ha_int hr hsupp hmean hL1 hL2 ha_memLp ↦ ?_⟩
  let f_a : Lp F 2 (volume : Measure V) := ha_memLp.toLp a
  let m : Lp F 2 (volume : Measure V) := TauCeti.rieszTransform F v f_a
  obtain ⟨hm_int, hm_wt⟩ := hM ha_int hr hsupp hmean hL1 hL2 ha_memLp
  refine ⟨hm_int, hr, by norm_num, ?_, hm_wt⟩
  by_cases hsub : Subsingleton V
  · have hball_univ : Metric.ball c r = Set.univ := by ext x; simp [Subsingleton.elim x c, hr]
    have ha_zero : ∀ x, a x = 0 := fun x ↦ by
      have hint_eq : ∫ y, a y = ((volume : Measure V).real Set.univ) • a c := by
        rw [show a = fun _ ↦ a c from funext fun y ↦ congrArg a (Subsingleton.elim y c),
          integral_const]
      rw [hmean, ← hball_univ] at hint_eq
      have hpos : (volume : Measure V).real (Metric.ball c r) ≠ 0 :=
        (ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨c, mem_ball_self hr⟩).ne'
          measure_ball_lt_top.ne).ne'
      rw [Subsingleton.elim x c, (smul_eq_zero.1 hint_eq.symm).resolve_left hpos]
    have hfa_zero : f_a = 0 := by
      ext1
      filter_upwards [ha_memLp.coeFn_toLp, Lp.coeFn_zero F 2 (volume : Measure V)] with x hx h0
      exact hx.trans ((ha_zero x).trans h0.symm)
    have hm_zero : (m : V → F) =ᵐ[volume] (0 : V → F) := by
      have hm0 : m = 0 := by simp [m, hfa_zero]
      exact hm0 ▸ Lp.coeFn_zero F 2 (volume : Measure V)
    rw [integral_congr_ae hm_zero]; exact integral_zero V F
  · have hm_int' : Integrable (m : V → F) (volume : Measure V) := hm_int
    have hm_eq : ((𝓕 m : Lp F 2 (volume : Measure V)) : V → F) =ᵐ[volume] 𝓕 (m : V → F) := by
      simpa only [Lp.toLp_coeFn] using hm_int'.coeFn_fourier_toLp (Lp.memLp m)
    have hfa_eq : ((𝓕 f_a : Lp F 2 (volume : Measure V)) : V → F) =ᵐ[volume] 𝓕 a :=
      ha_int.coeFn_fourier_toLp ha_memLp
    have hcoe_smul :
        ((TauCeti.rieszSymbolLp v • 𝓕 f_a : Lp F 2 (volume : Measure V)) : V → F) =ᵐ[volume]
          fun ξ ↦ TauCeti.rieszSymbol v ξ • 𝓕 a ξ := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp v) (𝓕 f_a),
        TauCeti.coeFn_rieszSymbolLp (E := V) v, hfa_eq] with ξ hξ1 hξ2 hξ3
      rw [hξ1]
      change (TauCeti.rieszSymbolLp v : V → ℂ) ξ •
        ((𝓕 f_a : Lp F 2 (volume : Measure V)) : V → F) ξ =
        TauCeti.rieszSymbol v ξ • 𝓕 a ξ
      rw [hξ2, hξ3]
    have hae_fourier : ∀ᵐ ξ, 𝓕 (m : V → F) ξ = TauCeti.rieszSymbol v ξ • 𝓕 a ξ := by
      have hsym : 𝓕 m = (TauCeti.rieszSymbolLp v • 𝓕 f_a : Lp F 2 (volume : Measure V)) :=
        TauCeti.fourier_rieszTransform v f_a
      filter_upwards [hm_eq, hsym ▸ hcoe_smul] with ξ h1 h2
      exact h1.symm.trans h2
    have hseq : ∀ n : ℕ, ∃ ξ ∈ Metric.ball (0 : V) (1 / ((n : ℝ) + 1)),
        𝓕 (m : V → F) ξ = TauCeti.rieszSymbol v ξ • 𝓕 a ξ := fun n ↦ by
      have hpos : (0 : ℝ≥0∞) < (volume : Measure V) (Metric.ball (0 : V) (1 / ((n : ℝ) + 1))) :=
        isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by positivity)⟩
      by_contra hne
      push Not at hne
      exact hpos.ne' (measure_mono_null (fun ξ hξ ↦ hne ξ hξ) (ae_iff.1 hae_fourier))
    choose ξ hξ_ball hξ_eq using hseq
    have hξ_lim : Tendsto ξ atTop (𝓝 (0 : V)) := Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : dist (ξ n) 0 < 1 / ((n : ℝ) + 1) := by simpa [Metric.mem_ball] using hξ_ball n
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact h1.trans_le (h2.trans hN.le)
    have hlim_m := (hm_int.continuous_fourier.tendsto 0).comp hξ_lim
    have hlim_a := (ha_int.continuous_fourier.tendsto 0).comp hξ_lim
    have hFa0 : 𝓕 a 0 = 0 := by simp [Real.fourier_eq, hmean]
    rw [hFa0] at hlim_a
    have hlim_rhs : Tendsto (fun n ↦ TauCeti.rieszSymbol v (ξ n) • 𝓕 a (ξ n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (tendsto_const_nhds (x := ‖v‖)).mul hlim_a.norm)
      calc ‖TauCeti.rieszSymbol v (ξ n) • 𝓕 a (ξ n)‖
        _ = ‖TauCeti.rieszSymbol v (ξ n)‖ * ‖𝓕 a (ξ n)‖ := norm_smul _ _
        _ ≤ ‖v‖ * ‖𝓕 a (ξ n)‖ :=
          mul_le_mul_of_nonneg_right (TauCeti.norm_rieszSymbol_le _ _) (norm_nonneg _)
    have hFm0 : 𝓕 (m : V → F) 0 = 0 :=
      tendsto_nhds_unique hlim_m (hlim_rhs.congr fun n ↦ (hξ_eq n).symm)
    simpa [Real.fourier_eq] using hFm0

/-- **Unconditional Hilbert transform atom-to-molecule theorem**: `MeasureTheory.hilbertTransform`
maps every `(1, 2)`-Hardy atom on `ℝ` into a `(1, 2, 1/2)`-Hardy molecule with uniform constant
`M`. -/
theorem hilbertTransform_maps_atom_to_molecule :
    ∃ M : ℝ≥0, ∀ {c : ℝ} {r : ℝ} {a : ℝ → ℂ},
      Integrable a (volume : Measure ℝ) → 0 < r → (∀ x ∉ Metric.ball c r, a x = 0) →
      ∫ x, a x = 0 → eLpNorm a 1 (volume : Measure ℝ) ≤ 1 →
      eLpNorm a 2 (volume : Measure ℝ) ≤ ((volume : Measure ℝ) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) →
      ∀ (ha_memLp : MemLp a 2 (volume : Measure ℝ)),
      IsHardyMoleculeAt c r (1 / 2) M
        (MeasureTheory.hilbertTransform (ha_memLp.toLp a) : ℝ → ℂ) := by
  simpa only [MeasureTheory.hilbertTransform_def] using
    rieszTransform_maps_atom_to_molecule (V := ℝ) (F := ℂ) (1 : ℝ)

/-- Every Riesz transform `TauCeti.rieszTransform F v` satisfies `HasWeakAdjointOneZero`
(`T^*(1) = 0`), deduced from `rieszTransform_maps_atom_to_molecule` and dominated convergence. -/
theorem hasWeakAdjointOneZero_rieszTransform {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (v : V) :
    let := InnerProductSpace.rclikeToReal ℂ F
    HasWeakAdjointOneZero ((TauCeti.rieszTransform F v).restrictScalars ℝ) := by
  let := InnerProductSpace.rclikeToReal ℂ F
  dsimp only
  intro c r hr f hf_supp hf_int hf_mean g₀
  obtain ⟨M, hM⟩ := rieszTransform_maps_atom_to_molecule (V := V) (F := F) v
  let a₀ : V → F := (Metric.ball c r).indicator (f : V → F)
  have ha₀_ae : a₀ =ᵐ[volume] (f : V → F) := by
    filter_upwards [hf_supp] with x hx
    by_cases hxb : x ∈ Metric.ball c r <;> simp [a₀, hxb, hx]
  have ha₀_int : Integrable a₀ volume := hf_int.congr ha₀_ae.symm
  have ha₀_mem : MemLp a₀ 2 volume := (Lp.memLp f).ae_eq ha₀_ae.symm
  let bvol : ℝ := ((volume : Measure V) (Metric.ball c r)).toReal
  let K : ℝ := max 1 (max (eLpNorm a₀ 1 volume).toReal
    ((eLpNorm a₀ 2 volume).toReal * bvol ^ (1 / 2 : ℝ)))
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  let a : V → F := K⁻¹ • a₀
  have ha_L1 : eLpNorm a 1 volume ≤ 1 := by
    have h1 : eLpNorm a 1 volume = ENNReal.ofReal K⁻¹ * eLpNorm a₀ 1 volume := by
      simpa [a, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hK_pos)] using
        eLpNorm_const_smul K⁻¹ a₀ 1 volume
    have htop : eLpNorm a₀ 1 volume ≠ ⊤ := by
      simpa using (memLp_one_iff_integrable.2 ha₀_int).eLpNorm_ne_top
    rw [h1, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (inv_nonneg.2 hK_pos.le)]
    exact (ENNReal.ofReal_le_ofReal ((inv_mul_le_one₀ hK_pos).2
      ((le_max_left _ _).trans (le_max_right _ _)))).trans_eq ENNReal.ofReal_one
  have ha_L2 : eLpNorm a 2 volume ≤ ((volume : Measure V) (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) := by
    have hbvol_pos : 0 < bvol := ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume ⟨c, mem_ball_self hr⟩).ne' measure_ball_lt_top.ne
    have h2 : eLpNorm a 2 volume = ENNReal.ofReal K⁻¹ * eLpNorm a₀ 2 volume := by
      simpa [a, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hK_pos)] using
        eLpNorm_const_smul K⁻¹ a₀ 2 volume
    rw [h2, ← ENNReal.ofReal_toReal ha₀_mem.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hK_pos.le),
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure V))).ne,
      ENNReal.ofReal_rpow_of_pos hbvol_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hK_pos, ← div_le_iff₀ (Real.rpow_pos_of_pos hbvol_pos _),
      div_eq_mul_inv, ← Real.rpow_neg hbvol_pos.le, neg_neg]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have ha_memLp : MemLp a 2 volume := ha₀_mem.const_smul K⁻¹
  have hmol := hM (ha₀_int.smul K⁻¹) hr
    (fun x hx ↦ by simp only [Pi.smul_apply, a₀, Set.indicator_of_notMem hx, smul_zero])
    (by
      change ∫ x, K⁻¹ • a₀ x = 0
      rw [integral_smul, integral_congr_ae ha₀_ae, hf_mean, smul_zero])
    ha_L1 ha_L2 ha_memLp
  have ha_toLp : ha_memLp.toLp a = K⁻¹ • f := by
    ext1; filter_upwards [ha_memLp.coeFn_toLp, Lp.coeFn_smul K⁻¹ f, ha₀_ae] with x h1 h2 h3
    rw [h1, h2]; simp [a, h3]
  have hT_eq : ((TauCeti.rieszTransform F v).restrictScalars ℝ f : V → F) =ᵐ[volume]
      fun x ↦ K • (TauCeti.rieszTransform F v (ha_memLp.toLp a) : V → F) x := by
    have hlin : K • TauCeti.rieszTransform F v (ha_memLp.toLp a) =
        TauCeti.rieszTransform F v f := by
      rw [ha_toLp]
      change K • ((TauCeti.rieszTransform F v).restrictScalars ℝ) (K⁻¹ • f) = _
      rw [ContinuousLinearMap.map_smul, smul_inv_smul₀ hK_pos.ne']; rfl
    exact hlin ▸ Lp.coeFn_smul K (TauCeti.rieszTransform F v (ha_memLp.toLp a))
  have hT_int : Integrable ((TauCeti.rieszTransform F v).restrictScalars ℝ f : V → F) volume :=
    (hmol.1.smul K).congr hT_eq.symm
  have hT_mean : ∫ x, ((TauCeti.rieszTransform F v).restrictScalars ℝ f : V → F) x = 0 := by
    rw [integral_congr_ae hT_eq, integral_smul, hmol.2.2.2.1, smul_zero]
  simpa only [hT_mean, inner_zero_left] using
    tendsto_inner_adjoint_indicatorConstLp ((TauCeti.rieszTransform F v).restrictScalars ℝ)
      f c g₀ hT_int

/-- `MeasureTheory.hilbertTransform` satisfies `HasWeakAdjointOneZero` (`H^*(1) = 0`). -/
theorem hasWeakAdjointOneZero_hilbertTransform :
    HasWeakAdjointOneZero (MeasureTheory.hilbertTransform.restrictScalars ℝ) := by
  simpa only [MeasureTheory.hilbertTransform_def] using
    hasWeakAdjointOneZero_rieszTransform (V := ℝ) (F := ℂ) (1 : ℝ)

end CZMolecule

/-! ### 3. Fourier Adjoint Convolution Reflection and Closed-Curve Area–Energy Atom Bridges -/

section FourierAreaBridge

/-- **Fourier adjoint convolution symbol identity**: if `k : E → V →L[ℂ] W` is an
operator-valued convolution kernel, the Fourier transform of the reflected pointwise adjoint
kernel `z ↦ (k (-z))†` equals the pointwise Hilbert space adjoint `(𝓕 k w)†` of the Fourier
multiplier symbol at the same frequency `w`. -/
theorem fourier_adjoint_convolution_kernel {E V W : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (k : E → V →L[ℂ] W) (w : E) :
    𝓕 (fun z ↦ ContinuousLinearMap.adjoint (k (-z))) w = ContinuousLinearMap.adjoint (𝓕 k w) := by
  rw [Real.fourier_adjoint (fun z ↦ k (-z)) w, Real.fourier_eq, Real.fourier_eq]
  congr 1
  calc ∫ v : E, Real.fourierChar (-⟪v, -w⟫_ℝ) • k (-v)
    _ = ∫ v : E, Real.fourierChar (-⟪-v, w⟫_ℝ) • k (-v) := by
      simp [inner_neg_left, inner_neg_right]
    _ = ∫ v : E, Real.fourierChar (-⟪v, w⟫_ℝ) • k v :=
      MeasureTheory.integral_neg_eq_self (fun v ↦ Real.fourierChar (-⟪v, w⟫_ℝ) • k v) volume

/-- The `L²`-normalized velocity `(1, 2)`-Hardy atom on `ball ((a + b)/2) ((b - a)/2) = Ioo a b`
associated to an interval velocity `γ' : ℝ → ℂ` on `[a, b]`. -/
@[expose] noncomputable def closedCurveVelocityAtom (a b : ℝ) (γ' : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Metric.ball ((a + b) / 2) ((b - a) / 2)).indicator
    (fun s ↦ ((b - a) * ∫ u in a..b, ‖γ' u‖ ^ 2) ^ (-(1 / 2 : ℝ)) • γ' s) t

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.closedCurveVelocityAtom`. -/
theorem closedCurveVelocityAtom_def (a b : ℝ) (γ' : ℝ → ℂ) (t : ℝ) :
    closedCurveVelocityAtom a b γ' t =
      (Metric.ball ((a + b) / 2) ((b - a) / 2)).indicator
        (fun s ↦ ((b - a) * ∫ u in a..b, ‖γ' u‖ ^ 2) ^ (-(1 / 2 : ℝ)) • γ' s) t :=
  rfl

/-- Evaluation of `closedCurveVelocityAtom` inside `Ioo a b`. -/
@[simp]
theorem closedCurveVelocityAtom_apply_mem {a b : ℝ} (γ' : ℝ → ℂ) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) :
    closedCurveVelocityAtom a b γ' t =
      ((b - a) * ∫ s in a..b, ‖γ' s‖ ^ 2) ^ (-(1 / 2 : ℝ)) • γ' t := by
  have hball : Metric.ball ((a + b) / 2) ((b - a) / 2) = Set.Ioo a b := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  rw [closedCurveVelocityAtom, hball]; simp [ht]

/-- Vanishing of `closedCurveVelocityAtom` outside `Ioo a b`. -/
@[simp]
theorem closedCurveVelocityAtom_apply_notMem {a b : ℝ} (γ' : ℝ → ℂ) {t : ℝ}
    (ht : t ∉ Set.Ioo a b) :
    closedCurveVelocityAtom a b γ' t = 0 := by
  have hball : Metric.ball ((a + b) / 2) ((b - a) / 2) = Set.Ioo a b := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  rw [closedCurveVelocityAtom, hball]; simp [ht]

private lemma closedCurveVelocityAtom_atom_data {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (γ' t) t) (hγab : γ a = γ b)
    (hL2 : MemLp γ' 2 (volume.restrict (Set.Ioc a b)))
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    Integrable (closedCurveVelocityAtom a b γ') (volume : Measure ℝ) ∧
      (∀ x ∉ Metric.ball ((a + b) / 2) ((b - a) / 2), closedCurveVelocityAtom a b γ' x = 0) ∧
      ∫ x, closedCurveVelocityAtom a b γ' x = 0 ∧
      eLpNorm (closedCurveVelocityAtom a b γ') 2 (volume : Measure ℝ) ≤
        ((volume : Measure ℝ) (Metric.ball ((a + b) / 2) ((b - a) / 2))) ^ (-(1 / 2 : ℝ)) := by
  let E₂ : ℝ := ∫ s in a..b, ‖γ' s‖ ^ 2
  let s₀ : ℝ := ((b - a) * E₂) ^ (-(1 / 2 : ℝ))
  have hE₂_lb : 4 * Real.pi * |TauCeti.signedArea γ a b| ≤ (b - a) * E₂ :=
    TauCeti.four_pi_mul_abs_signedArea_le hab hγ hγ' hγab hL2
  have hba_pos : 0 < b - a := sub_pos.2 hab
  have hprod_pos : 0 < (b - a) * E₂ := lt_of_lt_of_le (by positivity [abs_pos.2 harea]) hE₂_lb
  have hB_eq : Metric.ball ((a + b) / 2) ((b - a) / 2) = Set.Ioo a b := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  have hB_vol : (volume : Measure ℝ) (Metric.ball ((a + b) / 2) ((b - a) / 2)) =
      ENNReal.ofReal (b - a) := by rw [hB_eq, Real.volume_Ioo]
  have hB_top : (volume : Measure ℝ) (Metric.ball ((a + b) / 2) ((b - a) / 2)) < ∞ := by
    rw [hB_vol]; exact ENNReal.ofReal_lt_top
  have hL2_B : MemLp γ' 2 (volume.restrict (Metric.ball ((a + b) / 2) ((b - a) / 2))) := by
    rwa [hB_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have : IsFiniteMeasure (volume.restrict (Metric.ball ((a + b) / 2) ((b - a) / 2))) :=
    isFiniteMeasure_restrict.2 hB_top.ne
  have hint_γ' : IntegrableOn γ' (Metric.ball ((a + b) / 2) ((b - a) / 2)) volume :=
    hL2_B.integrable one_le_two
  have h_eq_ind : closedCurveVelocityAtom a b γ' =
      (Metric.ball ((a + b) / 2) ((b - a) / 2)).indicator (fun t ↦ s₀ • γ' t) :=
    rfl
  have hint : Integrable (closedCurveVelocityAtom a b γ') volume :=
    h_eq_ind ▸ MeasureTheory.IntegrableOn.integrable_indicator
      (MeasureTheory.Integrable.smul s₀ hint_γ') measurableSet_ball
  have hcoeff0 : fourierCoeffOn hab γ' 0 = 0 := by
    simpa using TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints hab hγ hγ' hγab 0
  have hint_zero : ∫ t in a..b, γ' t = 0 := by
    rw [fourierCoeffOn_eq_integral γ' 0 hab] at hcoeff0
    simp only [neg_zero, fourier_zero, one_smul] at hcoeff0
    exact (smul_eq_zero.1 hcoeff0).resolve_left (one_div_ne_zero hba_pos.ne')
  have hmean : ∫ t, closedCurveVelocityAtom a b γ' t = 0 := by
    rw [h_eq_ind, integral_indicator measurableSet_ball, integral_smul,
      hB_eq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le,
      hint_zero, smul_zero]
  have hL2_norm : eLpNorm (closedCurveVelocityAtom a b γ') 2 volume ≤
      ((volume : Measure ℝ) (Metric.ball ((a + b) / 2) ((b - a) / 2))) ^ (-(1 / 2 : ℝ)) := by
    have hnorm_sq : Integrable (fun t ↦ ‖γ' t‖ ^ 2) (volume.restrict (Set.Ioc a b)) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        hL2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hlint_γ' : ∫⁻ t in Set.Ioc a b, ‖γ' t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal E₂ := by
      have h1 : (fun t ↦ ‖γ' t‖ₑ ^ (2 : ℝ)) = fun t ↦ ENNReal.ofReal (‖γ' t‖ ^ 2) := by
        ext t
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          ← Real.rpow_two]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal hnorm_sq (.of_forall fun _ ↦ sq_nonneg _),
        ← intervalIntegral.integral_of_le hab.le]
    have hlint_atom : ∫⁻ t, ‖closedCurveVelocityAtom a b γ' t‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (b - a)⁻¹ := by
      have h_eq : (fun t ↦ ‖closedCurveVelocityAtom a b γ' t‖ₑ ^ (2 : ℝ)) =
          (Metric.ball ((a + b) / 2) ((b - a) / 2)).indicator
            (fun t ↦ ENNReal.ofReal (s₀ ^ 2) * ‖γ' t‖ₑ ^ (2 : ℝ)) := by
        have hs₀_nn : 0 ≤ s₀ := Real.rpow_nonneg hprod_pos.le _
        ext t; by_cases ht : t ∈ Metric.ball ((a + b) / 2) ((b - a) / 2)
        · rw [h_eq_ind, Set.indicator_of_mem ht, Set.indicator_of_mem ht, eNorm_smul,
            ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ofReal_norm,
            Real.norm_of_nonneg hs₀_nn,
            ENNReal.ofReal_rpow_of_nonneg hs₀_nn zero_le_two, Real.rpow_two]
        · simp [h_eq_ind, ht]
      rw [h_eq, lintegral_indicator measurableSet_ball,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hB_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc, hlint_γ',
        ← ENNReal.ofReal_mul (sq_nonneg s₀)]
      congr 1
      have hs₀_sq : s₀ ^ 2 = ((b - a) * E₂)⁻¹ := by
        dsimp [s₀]
        rw [← Real.rpow_two, ← Real.rpow_mul hprod_pos.le,
          show (-(1 / 2 : ℝ)) * 2 = -1 by ring, Real.rpow_neg_one]
      have hE₂_pos : 0 < E₂ := pos_of_mul_pos_right hprod_pos hba_pos.le
      rw [hs₀_sq, mul_inv, mul_assoc, inv_mul_cancel₀ hE₂_pos.ne', mul_one]
    have heq_lp := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := (volume : Measure ℝ))
      (p := 2) (by norm_num) (by norm_num) hint.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat, one_div] at heq_lp
    rw [heq_lp, hlint_atom, ENNReal.ofReal_inv_of_pos hba_pos, hB_vol, ← ENNReal.rpow_neg_one,
      ← ENNReal.rpow_mul, neg_one_mul, show -(1 / 2 : ℝ) = -(2 : ℝ)⁻¹ by norm_num]
  exact ⟨hint, fun x hx ↦ by simp [h_eq_ind, hx], hmean, hL2_norm⟩

/-- **Area–energy closed-curve velocity atom theorem**: for any closed absolutely continuous plane
curve `γ : ℝ → ℂ` on `[a, b]` (`a < b`, `γ a = γ b`) with square-integrable a.e. velocity
`γ' : ℝ → ℂ` and nonzero signed area `TauCeti.signedArea γ a b ≠ 0`, the energy-normalized velocity
`closedCurveVelocityAtom a b γ'` is a `(1, 2)`-Hardy atom on `ℝ` (`IsBallHardyAtom volume 2`). -/
theorem isBallHardyAtom_closedCurveVelocityAtom_of_signedArea_ne_zero {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (γ' t) t) (hγab : γ a = γ b)
    (hL2 : MemLp γ' 2 (volume.restrict (Set.Ioc a b)))
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    MeasureTheory.IsBallHardyAtom (volume : Measure ℝ) 2 (closedCurveVelocityAtom a b γ') := by
  obtain ⟨hint, hsupp, hmean, hL2_norm⟩ :=
    closedCurveVelocityAtom_atom_data hab hγ hγ' hγab hL2 harea
  have hB_eq : Metric.ball ((a + b) / 2) ((b - a) / 2) = Set.Ioo a b := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  have hB_vol : (volume : Measure ℝ) (Metric.ball ((a + b) / 2) ((b - a) / 2)) =
      ENNReal.ofReal (b - a) := by rw [hB_eq, Real.volume_Ioo]
  have hB_pos : 0 < (volume : Measure ℝ) (Metric.ball ((a + b) / 2) ((b - a) / 2)) := by
    rw [hB_vol]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  have hB_top : (volume : Measure ℝ) (Metric.ball ((a + b) / 2) ((b - a) / 2)) < ∞ := by
    rw [hB_vol]; exact ENNReal.ofReal_lt_top
  refine ⟨hint, (a + b) / 2, (b - a) / 2, by positivity, hB_pos, hB_top, hsupp, hmean, ?_⟩
  exact hL2_norm.trans_eq (by rw [show (1 / (2 : ℝ≥0∞)).toReal - 1 = -(1 / 2 : ℝ) by norm_num])

/-- The real part of `closedCurveVelocityAtom a b γ'` is a real `(1, 2)`-Hardy atom on `ℝ`. -/
theorem isBallHardyAtom_re_closedCurveVelocityAtom {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (γ' t) t) (hγab : γ a = γ b)
    (hL2 : MemLp γ' 2 (volume.restrict (Set.Ioc a b)))
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    MeasureTheory.IsBallHardyAtom (volume : Measure ℝ) 2
      (fun t ↦ (closedCurveVelocityAtom a b γ' t).re) := by
  obtain ⟨ha_int, c, r, hr, hB0, hBtop, hsupp, hmean, hnorm⟩ :=
    isBallHardyAtom_closedCurveVelocityAtom_of_signedArea_ne_zero hab hγ hγ' hγab hL2 harea
  refine ⟨Complex.reCLM.integrable_comp ha_int, c, r, hr, hB0, hBtop,
    fun x hx ↦ by simp [hsupp x hx], ?_, ?_⟩
  · change ∫ x, Complex.reCLM (closedCurveVelocityAtom a b γ' x) = 0
    rw [Complex.reCLM.integral_comp_comm ha_int, hmean, map_zero]
  · refine (MeasureTheory.eLpNorm_mono_eNorm
      (Complex.reCLM.integrable_comp ha_int).aestronglyMeasurable fun x ↦ ?_).trans hnorm
    simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)

/-- **Area–energy Hardy atom–BMO and Hilbert transform bridge**: for any closed AC curve `γ` with
nonzero signed area, `hilbertTransform` maps its normalized velocity atom into a `(1, 2, 1/2)`-Hardy
molecule and every `u ∈ BMO(ℝ)` pairs boundedly against
`fun t ↦ (closedCurveVelocityAtom a b γ' t).re`.
-/
theorem bmo_closedCurveVelocity_pairing_bound {a b : ℝ} (hab : a < b)
    {γ γ' : ℝ → ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (γ' t) t) (hγab : γ a = γ b)
    (hL2 : MemLp γ' 2 (volume.restrict (Set.Ioc a b)))
    (harea : TauCeti.signedArea γ a b ≠ 0) :
    (∃ M : ℝ≥0, ∀ (ha_memLp : MemLp (closedCurveVelocityAtom a b γ') 2 (volume : Measure ℝ)),
      IsHardyMoleculeAt ((a + b) / 2) ((b - a) / 2) (1 / 2) M
        (MeasureTheory.hilbertTransform
          (ha_memLp.toLp (closedCurveVelocityAtom a b γ')) : ℝ → ℂ)) ∧
      ∃ C : ℝ≥0, 0 < C ∧ ∀ {u : ℝ → ℝ}, TauCeti.MemBMO u volume →
        Integrable (fun t ↦ u t * (closedCurveVelocityAtom a b γ' t).re) volume ∧
          ‖∫ t, u t * (closedCurveVelocityAtom a b γ' t).re‖ₑ ≤
            C * TauCeti.bmoSeminorm u volume := by
  obtain ⟨ha_int, hsupp, hmean, hL2_norm⟩ :=
    closedCurveVelocityAtom_atom_data hab hγ hγ' hγab hL2 harea
  have hatom := isBallHardyAtom_closedCurveVelocityAtom_of_signedArea_ne_zero hab hγ hγ' hγab
    hL2 harea
  have hL1 : eLpNorm (closedCurveVelocityAtom a b γ') 1 (volume : Measure ℝ) ≤ 1 :=
    hatom.eLpNorm_one_le one_le_two
  constructor
  · obtain ⟨M, hM⟩ := hilbertTransform_maps_atom_to_molecule
    exact ⟨M, fun ha_memLp ↦ hM ha_int (by linarith) hsupp hmean hL1 hL2_norm ha_memLp⟩
  · obtain ⟨C, hCpos, hC⟩ := atomicHardy_bmo_pairing_bound_real (q := 2) (by norm_num)
    have hre_atom := isBallHardyAtom_re_closedCurveVelocityAtom hab hγ hγ' hγab hL2 harea
    refine ⟨C, hCpos, fun {u} hu ↦ ?_⟩
    have hp := hC hu ({0} : Finset ℕ) (fun _ ↦ 1) (fun _ t ↦ (closedCurveVelocityAtom a b γ' t).re)
      (fun _ _ ↦ hre_atom)
    simpa [finiteAtomicSum_singleton] using hp

end FourierAreaBridge

/-! ### 4. BMO-Induced Dyadic Martingale Oscillation Carleson Measures -/

section BMOCarleson

variable {ι E : Type*} [Fintype ι]

/-- **BMO–Carleson oscillation bridge**: for every `b ∈ BMO(ι → ℝ)`, `bmoOscillationMeasure b` is
a continuous Carleson measure on `(ι → ℝ, volume)` with
`carlesonConstant volume (bmoOscillationMeasure b) ≤`
`3 ^ Fintype.card ι * C_dyad(ι) * ‖b‖_{BMO} ^ 2`.
-/
theorem bmo_carleson_oscillation_bridge [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {b : (ι → ℝ) → E}
    (hb : TauCeti.MemBMO b (volume : Measure (ι → ℝ))) :
    let C_dyad : ℝ≥0 :=
      (14 * (2 : ℝ) ^ (4 * Fintype.card ι + 4) / (Real.log (3 / 2)) ^ 2 +
        (2 : ℝ) ^ (4 * Fintype.card ι + 2)).toNNReal + 1
    IsCarlesonMeasureWith
        (3 ^ Fintype.card ι * (C_dyad * (TauCeti.bmoSeminorm b volume).toNNReal ^ 2))
        (volume : Measure (ι → ℝ)) (bmoOscillationMeasure b) ∧
      IsCarlesonMeasure (volume : Measure (ι → ℝ)) (bmoOscillationMeasure b) ∧
      carlesonConstant (volume : Measure (ι → ℝ)) (bmoOscillationMeasure b) ≤
        (3 ^ Fintype.card ι * C_dyad : ℝ≥0) * TauCeti.bmoSeminorm b volume ^ 2 := by
  dsimp only
  have hdyad := isDyadicCubeCarlesonWith_bmoOscillationMeasure hb
  have hbox := isCarlesonMeasureWith_of_dyadicCube hdyad
  refine ⟨hbox, hbox.isCarlesonMeasure, hbox.carlesonConstant_le.trans_eq ?_⟩
  push_cast [ENNReal.coe_toNNReal hb.bmoSeminorm_ne_top]
  ring

/-- **BMO Carleson–tent space embedding**: integrating any measurable `F : (ι → ℝ) × ℝ → G`
against `bmoOscillationMeasure b` is bounded by `(carlesonConstant volume`
`(bmoOscillationMeasure b) * carlesonApertureFactor (2 ^ Fintype.card ι) β) ^ (1 / p.toReal)`
times the `L^p` tent-space norm of `F`. -/
theorem bmoOscillation_tentSpace_embedding [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {G : Type*} [TopologicalSpace G] [ContinuousENorm G]
    {b : (ι → ℝ) → E} (hb : TauCeti.MemBMO b (volume : Measure (ι → ℝ)))
    {β : ℝ} (hβ : 0 < β) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (F : (ι → ℝ) × ℝ → G) (hF : AEStronglyMeasurable F (bmoOscillationMeasure b)) :
    eLpNorm F p (bmoOscillationMeasure b) ≤
      (carlesonConstant (volume : Measure (ι → ℝ)) (bmoOscillationMeasure b) *
          (MeasureTheory.carlesonApertureFactor (2 ^ Fintype.card ι) β : ℝ≥0∞)) ^
          (1 / p.toReal) *
        tentSpaceInfENorm (volume : Measure (ι → ℝ)) β p F := by
  have hD : MeasureTheory.IsDoublingMeasureWith (2 ^ Fintype.card ι)
      (volume : Measure (ι → ℝ)) := by
    rw [MeasureTheory.isDoublingMeasureWith_iff]
    intro x r hr
    have hvol_cb : ∀ ρ : ℝ, 0 < ρ → (volume : Measure (ι → ℝ)) (Metric.closedBall x ρ) =
        ENNReal.ofReal ((2 * ρ) ^ Fintype.card ι) := fun ρ hρ ↦ by
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_closedBall (fun _ ↦ volume) x hρ.le]
      simp only [Real.volume_closedBall, Finset.prod_const, Finset.card_univ]
      rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * ρ)]
    rw [hvol_cb (2 * r) (by positivity), hvol_cb r hr, mul_left_comm 2 2 r, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    simp
  exact eLpNorm_le_carlesonConstant_mul_tentSpaceInfENorm hD
    (fun _ _ _ ↦ measure_ball_lt_top.ne) (bmo_carleson_oscillation_bridge hb).2.1 hβ
    hF hp0 hp_top

end BMOCarleson

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma realHaarAtom_ball_data :
    Integrable MeasureTheory.realHaarAtom (volume : Measure ℝ) ∧
      (∀ x ∉ Metric.ball (0 : ℝ) 1, MeasureTheory.realHaarAtom x = 0) ∧
      ∫ x, MeasureTheory.realHaarAtom x = 0 ∧
      eLpNorm MeasureTheory.realHaarAtom 2 (volume : Measure ℝ) ≤
        ((volume : Measure ℝ) (Metric.ball (0 : ℝ) 1)) ^ (-(1 / 2 : ℝ)) := by
  have hint := MeasureTheory.isBallHardyAtom_top_realHaarAtom.integrable
  have hmean := MeasureTheory.isBallHardyAtom_top_realHaarAtom.integral_eq_zero
  have hB : Metric.ball (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    rw [Real.ball_eq_Ioo]; norm_num
  have hB_vol : (volume : Measure ℝ) (Metric.ball (0 : ℝ) 1) = 2 := by
    rw [hB, Real.volume_Ioo]; norm_num
  have hsupp : ∀ x ∉ Metric.ball (0 : ℝ) 1, MeasureTheory.realHaarAtom x = 0 := fun x hx ↦ by
    rw [hB] at hx
    exact MeasureTheory.realHaarAtom_of_notMem (fun h ↦ hx ⟨h.1, h.2.trans zero_lt_one⟩)
      (fun h ↦ hx ⟨(neg_lt_zero.2 one_pos).trans h.1, h.2⟩)
  have hpt : ∀ x, ‖MeasureTheory.realHaarAtom x‖ₑ ^ (2 : ℝ) ≤
      (Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ ((2 : ℝ≥0∞)⁻¹) ^ 2) x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : ℝ) 1
    · simp only [hx, Set.indicator_of_mem]
      have hle : ‖MeasureTheory.realHaarAtom x‖ ≤ (2 : ℝ)⁻¹ := by
        by_cases h1 : x ∈ Set.Ioo (-1 : ℝ) 0
        · simp [h1]
        · by_cases h2 : x ∈ Set.Ioo (0 : ℝ) 1
          · simp [h2]
          · simp [MeasureTheory.realHaarAtom_of_notMem h1 h2]
      have he : ‖MeasureTheory.realHaarAtom x‖ₑ ≤ (2 : ℝ≥0∞)⁻¹ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos two_pos]
        exact ENNReal.ofReal_le_ofReal hle
      simpa [ENNReal.rpow_two] using ENNReal.rpow_le_rpow he zero_le_two
    · simp [hsupp x hx]
  have heq_lp := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := (volume : Measure ℝ))
    (p := 2) (by norm_num) (by norm_num) hint.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, one_div] at heq_lp
  have hlint : ∫⁻ x, ‖MeasureTheory.realHaarAtom x‖ₑ ^ (2 : ℝ) ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc ∫⁻ x, ‖MeasureTheory.realHaarAtom x‖ₑ ^ (2 : ℝ)
      _ ≤ ∫⁻ x, (Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ ((2 : ℝ≥0∞)⁻¹) ^ 2) x :=
        lintegral_mono hpt
      _ = ((2 : ℝ≥0∞)⁻¹) ^ 2 * (volume : Measure ℝ) (Metric.ball (0 : ℝ) 1) := by
        rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
      _ = (2 : ℝ≥0∞)⁻¹ := by
        rw [hB_vol, pow_two, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          mul_one]
  refine ⟨hint, hsupp, hmean, ?_⟩
  rw [heq_lp, hB_vol]
  refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul]
  norm_num

/-- Positive witness: `realHaarAtom` yields a nonzero atomic pairing against the bounded `BMO`
step function `b t := if t < 0 then 1 else -1`. -/
theorem exists_nonzero_finiteAtomic_bmo_pairing :
    ∃ (b : ℝ → ℝ), TauCeti.MemBMO b volume ∧
      Integrable (fun x ↦ b x * MeasureTheory.realHaarAtom x) volume ∧
      ∫ x, b x * MeasureTheory.realHaarAtom x = 1 := by
  let b : ℝ → ℝ := fun t ↦ if t < 0 then 1 else -1
  have hb_meas : Measurable b := measurable_const.ite measurableSet_Iio measurable_const
  have hb_memLp : MemLp b ∞ volume := memLp_top_of_bound hb_meas.aestronglyMeasurable 1
    (.of_forall fun t ↦ by by_cases ht : t < 0 <;> simp [b, ht])
  refine ⟨b, hb_memLp.memBMO, ?_, ?_⟩
  · exact MeasureTheory.isBallHardyAtom_top_realHaarAtom.integrable_mul_of_top
      fun c _ _ _ ↦ (hb_memLp.memBMO.locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  · have hfun : (fun x ↦ b x * MeasureTheory.realHaarAtom x) =
        fun x ↦ (Set.Ioo (-1 : ℝ) 0).indicator (fun _ ↦ (2 : ℝ)⁻¹) x +
          (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)⁻¹) x := by
      ext x
      by_cases hx1 : x ∈ Set.Ioo (-1 : ℝ) 0
      · have hnot : x ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hx1.2.not_gt h.1
        simp [b, hx1, hnot, hx1.2]
      · by_cases hx2 : x ∈ Set.Ioo (0 : ℝ) 1
        · simp [b, hx1, hx2, hx2.1.not_gt]
        · simp [b, hx1, hx2]
    have h1 : Integrable ((Set.Ioo (-1 : ℝ) 0).indicator fun _ : ℝ ↦ (2 : ℝ)⁻¹) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
    have h2 : Integrable ((Set.Ioo (0 : ℝ) 1).indicator fun _ : ℝ ↦ (2 : ℝ)⁻¹) volume :=
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
    rw [hfun, integral_add h1 h2, integral_indicator measurableSet_Ioo,
      integral_indicator measurableSet_Ioo, setIntegral_const, setIntegral_const]
    simp [Real.volume_real_Ioo]; norm_num

/-- Sharpness witness: `MeasureTheory.realHaarAtom` is a concrete nonzero `(1, 2, 1)`-Hardy
molecule at `(0, 1)`. -/
theorem isHardyMoleculeAt_realHaarAtom :
    MeasureTheory.realHaarAtom ≠ 0 ∧
      IsHardyMoleculeAt (0 : ℝ) 1 1
        (Real.sqrt (2 ^ (Module.finrank ℝ ℝ + 2 * (1 : ℝ)))).toNNReal
        MeasureTheory.realHaarAtom := by
  obtain ⟨hint, hsupp, hmean, hnorm⟩ := realHaarAtom_ball_data
  refine ⟨fun h ↦ ?_,
    isHardyMoleculeAt_of_isBallHardyAtom hint one_pos hsupp hmean hnorm one_pos⟩
  have hval := congrFun h (-1 / 2)
  have hm : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 := by constructor <;> norm_num
  simp [MeasureTheory.realHaarAtom_of_mem_Ioo_neg_one_zero hm] at hval

/-- Positive non-vacuity witness for `hilbertTransform_maps_atom_to_molecule`: `hilbertTransform`
maps `realHaarAtom` to a genuine nonzero `(1, 2, 1/2)`-Hardy molecule. -/
theorem exists_nonzero_hilbertTransform_molecule :
    ∃ (f : Lp ℂ 2 (volume : Measure ℝ)) (M : ℝ≥0),
      MeasureTheory.hilbertTransform f ≠ 0 ∧
      IsHardyMoleculeAt (0 : ℝ) 1 (1 / 2) M (MeasureTheory.hilbertTransform f : ℝ → ℂ) := by
  obtain ⟨hint, hsupp, hmean, hnorm⟩ := realHaarAtom_ball_data
  let a : ℝ → ℂ := fun t ↦ (MeasureTheory.realHaarAtom t : ℂ)
  have ha_int : Integrable a volume := Complex.ofRealCLM.integrable_comp hint
  have ha_supp : ∀ x ∉ Metric.ball (0 : ℝ) 1, a x = 0 := fun x hx ↦ by simp [a, hsupp x hx]
  have ha_mean : ∫ x, a x = 0 := by
    change ∫ x, Complex.ofRealCLM (MeasureTheory.realHaarAtom x) = 0
    rw [Complex.ofRealCLM.integral_comp_comm hint, hmean, map_zero]
  have ha_L2 : eLpNorm a 2 volume ≤
      ((volume : Measure ℝ) (Metric.ball (0 : ℝ) 1)) ^ (-(1 / 2 : ℝ)) := by
    refine (MeasureTheory.eLpNorm_mono_eNorm ha_int.aestronglyMeasurable fun x ↦ ?_).trans hnorm
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  have ha_memLp : MemLp a 2 volume := by
    refine ha_L2.trans_lt ?_
    have hB : (volume : Measure ℝ) (Metric.ball (0 : ℝ) 1) = 2 := by
      rw [Real.ball_eq_Ioo, Real.volume_Ioo]; norm_num
    rw [hB, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_top.2 (by positivity)
  have ha_atom : MeasureTheory.IsBallHardyAtom (volume : Measure ℝ) 2 a :=
    ⟨ha_int, 0, 1, one_pos, by rw [Real.ball_eq_Ioo, Real.volume_Ioo]; norm_num,
      measure_ball_lt_top, ha_supp, ha_mean,
      ha_L2.trans_eq (by rw [show (1 / (2 : ℝ≥0∞)).toReal - 1 = -(1 / 2 : ℝ) by norm_num])⟩
  have ha_L1 : eLpNorm a 1 volume ≤ 1 := ha_atom.eLpNorm_one_le one_le_two
  obtain ⟨M, hM⟩ := hilbertTransform_maps_atom_to_molecule
  refine ⟨ha_memLp.toLp a, M, ?_, hM ha_int one_pos ha_supp ha_mean ha_L1 ha_L2 ha_memLp⟩
  intro hzero
  have hfa0 : ha_memLp.toLp a = 0 := by
    have hnorm0 : ‖ha_memLp.toLp a‖ = 0 := by
      rw [← MeasureTheory.norm_hilbertTransform_apply, hzero, norm_zero]
    exact norm_eq_zero.1 hnorm0
  have hae0 : a =ᵐ[volume] 0 :=
    ha_memLp.coeFn_toLp.symm.trans (hfa0 ▸ Lp.coeFn_zero ℂ 2 volume)
  have hnull : (volume : Measure ℝ) (Set.Ioo (-1 : ℝ) 0) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hae0)
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, a, Complex.ofReal_eq_zero,
      MeasureTheory.realHaarAtom_of_mem_Ioo_neg_one_zero hx]
    norm_num
  simp [Real.volume_Ioo] at hnull

/-- Positive witness for `IsHardyMolecule`: `MeasureTheory.realHaarAtom` is a nonzero
`(1, 2, 1)`-Hardy molecule on `ℝ`. -/
theorem isHardyMolecule_realHaarAtom :
    MeasureTheory.realHaarAtom ≠ 0 ∧
      IsHardyMolecule 1 (Real.sqrt (2 ^ (Module.finrank ℝ ℝ + 2 * (1 : ℝ)))).toNNReal
        MeasureTheory.realHaarAtom :=
  ⟨isHardyMoleculeAt_realHaarAtom.1, isHardyMoleculeAt_realHaarAtom.2.isHardyMolecule⟩

/-- Non-degenerate joint witness for `calderonZygmund_maps_atom_to_molecule`:
`MeasureTheory.hilbertTransform.restrictScalars ℝ` is nonzero, is a Calderón–Zygmund operator,
and satisfies `HasWeakAdjointOneZero`. -/
theorem exists_nonzero_czo_hasWeakAdjointOneZero :
    MeasureTheory.hilbertTransform.restrictScalars ℝ ≠ 0 ∧
      MeasureTheory.IsCalderonZygmundOperator
        (MeasureTheory.hilbertTransform.restrictScalars ℝ)
        (fun x y : ℝ ↦ ((Real.pi * (x - y))⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) ∧
      HasWeakAdjointOneZero (MeasureTheory.hilbertTransform.restrictScalars ℝ) := by
  refine ⟨fun h ↦ ?_, MeasureTheory.isCalderonZygmundOperator_hilbertTransform,
    hasWeakAdjointOneZero_hilbertTransform⟩
  obtain ⟨f, _, hf_ne, _⟩ := exists_nonzero_hilbertTransform_molecule
  exact hf_ne (congrArg (fun S ↦ S f) h)

/-- Necessity witness for `HasWeakAdjointOneZero` (`T^*(1) = 0`): a bounded rank-one operator
`T₀ : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 volume` mapping `realHaarAtom` to `1_{(0, 1)}` fails
`HasWeakAdjointOneZero` and maps a `(1, 2)`-atom to a function with nonzero integral `≠ 0`. -/
theorem not_hasWeakAdjointOneZero_rankOne_haar_indicator :
    ∃ (T₀ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)),
      ¬ HasWeakAdjointOneZero T₀ ∧
      ∃ (a : ℝ → ℝ) (ha : MemLp a 2 (volume : Measure ℝ)),
        MeasureTheory.IsBallHardyAtom volume 2 a ∧
        ¬ IsHardyMoleculeAt (0 : ℝ) 1 (1 / 2) 10 (T₀ (ha.toLp a) : ℝ → ℝ) := by
  obtain ⟨hint, hsupp, hmean, hnorm⟩ := realHaarAtom_ball_data
  have hB : (volume : Measure ℝ) (Metric.ball (0 : ℝ) 1) = 2 := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]; norm_num
  have ha_memLp : MemLp MeasureTheory.realHaarAtom 2 (volume : Measure ℝ) := by
    refine hnorm.trans_lt ?_
    rw [hB, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_top.2 (by positivity)
  let ψ : Lp ℝ 2 (volume : Measure ℝ) := ha_memLp.toLp MeasureTheory.realHaarAtom
  have hχ_memLp : MemLp ((Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet 1
      (Or.inr (by simp [Real.volume_Ioo]))
  let χ : Lp ℝ 2 (volume : Measure ℝ) :=
    hχ_memLp.toLp ((Set.Ioo (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)))
  let T₀ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (innerSL ℝ ψ).smulRight χ
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hcoe : (ψ : ℝ → ℝ) =ᵐ[volume] 0 := h0 ▸ Lp.coeFn_zero ℝ 2 volume
    have hae : MeasureTheory.realHaarAtom =ᵐ[volume] 0 := ha_memLp.coeFn_toLp.symm.trans hcoe
    have hnull : (volume : Measure ℝ) (Set.Ioo (-1 : ℝ) 0) = 0 :=
      measure_mono_null (fun x hx ↦ by
        simp [MeasureTheory.realHaarAtom_of_mem_Ioo_neg_one_zero hx]) (ae_iff.1 hae)
    simp [Real.volume_Ioo] at hnull
  have hψ_sq_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hψ_ne)
  have hTψ : T₀ ψ = ‖ψ‖ ^ 2 • χ := by
    change ⟪ψ, ψ⟫_ℝ • χ = ‖ψ‖ ^ 2 • χ
    rw [real_inner_self_eq_norm_sq]
  have hχ_int : Integrable (χ : ℝ → ℝ) volume :=
    ((integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator
      measurableSet_Ioo).congr hχ_memLp.coeFn_toLp.symm
  have hχ_mean : ∫ x, (χ : ℝ → ℝ) x = 1 := by
    rw [integral_congr_ae hχ_memLp.coeFn_toLp, integral_indicator measurableSet_Ioo,
      setIntegral_const]
    simp [Real.volume_real_Ioo]
  have hTψ_mean : ∫ x, (T₀ ψ : ℝ → ℝ) x = ‖ψ‖ ^ 2 := by
    have hae : (T₀ ψ : ℝ → ℝ) =ᵐ[volume] fun x ↦ ‖ψ‖ ^ 2 * (χ : ℝ → ℝ) x := by
      rw [hTψ]; exact Lp.coeFn_smul (‖ψ‖ ^ 2) χ
    rw [integral_congr_ae hae, integral_const_mul, hχ_mean, mul_one]
  refine ⟨T₀, fun hcancel ↦ ?_, MeasureTheory.realHaarAtom, ha_memLp, ?_, fun hmol ↦ ?_⟩
  · have hlim := hcancel 0 1 one_pos ψ
      (ha_memLp.coeFn_toLp.mono fun x hx hxB ↦ hx ▸ hsupp x hxB)
      (hint.congr ha_memLp.coeFn_toLp.symm)
      (by rw [integral_congr_ae ha_memLp.coeFn_toLp]; exact hmean) 1
    have hev : ∀ᶠ R : ℝ in atTop,
        ⟪ψ, ContinuousLinearMap.adjoint T₀
          (indicatorConstLp 2 (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℝ) R))
            (measure_ball_lt_top (μ := (volume : Measure ℝ))).ne (1 : ℝ))⟫_ℝ = ‖ψ‖ ^ 2 := by
      refine eventually_atTop.2 ⟨2, fun R hR ↦ ?_⟩
      let gR : Lp ℝ 2 (volume : Measure ℝ) :=
        indicatorConstLp 2 (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℝ) R))
          (measure_ball_lt_top (μ := (volume : Measure ℝ))).ne (1 : ℝ)
      change ⟪ψ, ContinuousLinearMap.adjoint T₀ gR⟫_ℝ = ‖ψ‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
      have hae_gR : (fun x ↦ ⟪(T₀ ψ : ℝ → ℝ) x, gR x⟫_ℝ) =ᵐ[volume]
          fun x ↦ ‖ψ‖ ^ 2 * (χ : ℝ → ℝ) x := by
        filter_upwards [indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2)
          (hs := (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℝ) R)))
          (hμs := (measure_ball_lt_top (μ := (volume : Measure ℝ))).ne) (c := (1 : ℝ)),
          hTψ ▸ Lp.coeFn_smul (‖ψ‖ ^ 2) χ, hχ_memLp.coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, hx2]
        by_cases hx01 : x ∈ Set.Ioo (0 : ℝ) 1
        · have hxB : x ∈ Metric.ball (0 : ℝ) R := by
            rw [Real.ball_eq_Ioo]; constructor <;> linarith [hx01.1, hx01.2]
          simp [hxB]
        · have hχ0 : (χ : ℝ → ℝ) x = 0 := by rw [hx3]; simp [hx01]
          simp [hχ0]
      rw [integral_congr_ae hae_gR, integral_const_mul, hχ_mean, mul_one]
    have hlim2 : Tendsto (fun R : ℝ ↦
        ⟪ψ, ContinuousLinearMap.adjoint T₀
          (indicatorConstLp 2 (measurableSet_ball : MeasurableSet (Metric.ball (0 : ℝ) R))
            (measure_ball_lt_top (μ := (volume : Measure ℝ))).ne (1 : ℝ))⟫_ℝ)
        atTop (𝓝 (‖ψ‖ ^ 2)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have heq0 := tendsto_nhds_unique hlim2 hlim
    exact hψ_sq_pos.ne' heq0
  · refine ⟨hint, 0, 1, one_pos, by rw [hB]; norm_num, by rw [hB]; exact ENNReal.ofNat_lt_top,
      hsupp, hmean, ?_⟩
    exact hnorm.trans_eq (by rw [show (1 / (2 : ℝ≥0∞)).toReal - 1 = -(1 / 2 : ℝ) by norm_num])
  · exact hψ_sq_pos.ne' (hTψ_mean.symm.trans hmol.2.2.2.1)

/-- Positive witness for `isBallHardyAtom_closedCurveVelocityAtom_of_signedArea_ne_zero`: the unit
circle `t ↦ exp (2 * π * I * t)` on `[0, 1]` yields a nonzero `(1, 2)`-Hardy velocity atom. -/
theorem isBallHardyAtom_unitCircleVelocityAtom :
    let γ : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * t)
    let γ' : ℝ → ℂ := fun t ↦ (2 * Real.pi * Complex.I) * γ t
    closedCurveVelocityAtom 0 1 γ' ≠ 0 ∧
      MeasureTheory.IsBallHardyAtom (volume : Measure ℝ) 2 (closedCurveVelocityAtom 0 1 γ') := by
  intro γ γ'
  have hderiv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 * Real.pi * Complex.I) * (s : ℂ))
        (2 * Real.pi * Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * Complex.I)
    simpa [γ, γ', mul_comm] using hlin.cexp
  have hcont_γ : Continuous γ := (continuous_const.mul Complex.continuous_ofReal).cexp
  have hcont_γ' : Continuous γ' := continuous_const.mul hcont_γ
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 := by
    have hc : ContDiffOn ℝ 1 γ (uIcc 0 1) :=
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).contDiffOn
    exact hc.absolutelyContinuousOnInterval
  have hγ01 : γ 0 = γ 1 := by simp [γ, Complex.exp_two_pi_mul_I]
  have hL2 : MemLp γ' 2 (volume.restrict (Set.Ioc 0 1)) := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
    refine (memLp_top_of_bound hcont_γ'.aestronglyMeasurable.restrict (2 * Real.pi)
      (.of_forall fun t ↦ ?_)).mono_exponent le_top
    have hnorm_γ : ‖γ t‖ = 1 := by
      dsimp [γ]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    dsimp [γ']
    rw [norm_mul, hnorm_γ, mul_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have harea : TauCeti.signedArea γ 0 1 = Real.pi := by
    rw [TauCeti.signedArea_eq_of_ae_hasDerivAt (.of_forall fun t _ ↦ hderiv t)]
    have hpt : ∀ t : ℝ, (γ t).re * (γ' t).im - (γ t).im * (γ' t).re = 2 * Real.pi := fun t ↦ by
      have hre_γ : (γ t).re = Real.cos (2 * Real.pi * t) := by
        dsimp [γ]
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
      have him_γ : (γ t).im = Real.sin (2 * Real.pi * t) := by
        dsimp [γ]
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
          ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
      have hre_γ' : (γ' t).re = -(2 * Real.pi) * (γ t).im := by
        simp [γ', Complex.mul_re, Complex.I_re, Complex.I_im]
      have him_γ' : (γ' t).im = (2 * Real.pi) * (γ t).re := by
        simp [γ', Complex.mul_im, Complex.I_re, Complex.I_im]
      rw [hre_γ', him_γ', hre_γ, him_γ]
      calc Real.cos (2 * Real.pi * t) * (2 * Real.pi * Real.cos (2 * Real.pi * t)) -
            Real.sin (2 * Real.pi * t) * (-(2 * Real.pi) * Real.sin (2 * Real.pi * t))
        _ = (2 * Real.pi) * (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by
          ring
        _ = 2 * Real.pi := by rw [Real.cos_sq_add_sin_sq, mul_one]
    simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨fun h0 ↦ ?_,
    isBallHardyAtom_closedCurveVelocityAtom_of_signedArea_ne_zero zero_lt_one hγ_ac
      (.of_forall fun t _ ↦ hderiv t) hγ01 hL2 (harea ▸ Real.pi_ne_zero)⟩
  have hval := congrFun h0 (1 / 2)
  have hm : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rw [closedCurveVelocityAtom_apply_mem γ' hm] at hval
  have hE₂_pos : 0 < ((1 - 0) * ∫ s in (0 : ℝ)..1, ‖γ' s‖ ^ 2) := by
    have h4 := TauCeti.four_pi_mul_abs_signedArea_le zero_lt_one hγ_ac
      (.of_forall fun t _ ↦ hderiv t) hγ01 hL2
    rw [harea, abs_of_pos Real.pi_pos] at h4
    nlinarith [Real.pi_pos]
  have hs_ne : (((1 - 0) * ∫ s in (0 : ℝ)..1, ‖γ' s‖ ^ 2) ^ (-(1 / 2 : ℝ))) ≠ 0 :=
    (Real.rpow_pos_of_pos hE₂_pos _).ne'
  have hγ'_ne : γ' (1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.exp_ne_zero _)
  exact hγ'_ne ((smul_eq_zero.1 hval).resolve_left hs_ne)

private lemma dyadicChildren_zero_fin1 :
    dyadicChildren (fun _ : Fin 1 ↦ (0 : ℤ)) = {fun _ ↦ 0, fun _ ↦ 1} := by
  ext m
  simp only [mem_dyadicChildren_iff, Finset.mem_insert, Finset.mem_singleton, funext_iff,
    dyadicParent_apply, Fin.forall_fin_one]
  omega

private lemma bmoOscillationMeasure_point_le (b : (Fin 1 → ℝ) → ℝ) (k : ℤ)
    (m : Fin 1 → ℤ) :
    ENNReal.ofReal (‖(⨍ x in TauCeti.dyadicCube k m, b x) -
      ⨍ x in TauCeti.dyadicCube (k + 1) (dyadicParent m), b x‖ ^ 2 *
      (volume : Measure (Fin 1 → ℝ)).real (TauCeti.dyadicCube k m)) ≤
      bmoOscillationMeasure b (CarlesonBox (dyadicCubeCenter k m) ((2 : ℝ) ^ k)) := by
  have hin : (dyadicCubeCenter k m, (2 : ℝ) ^ k) ∈
      CarlesonBox (dyadicCubeCenter k m) ((2 : ℝ) ^ k) :=
    dyadicCarlesonBox_subset_carlesonBox k m (mem_dyadicCarlesonBox_iff.2
      ⟨TauCeti.centre_mem_dyadicCube k m, zpow_pos two_pos k, le_rfl⟩)
  have hle := (le_tsum (fun p : ℤ × (Fin 1 → ℤ) ↦
    (ENNReal.ofReal (‖(⨍ x in TauCeti.dyadicCube p.1 p.2, b x) -
      ⨍ x in TauCeti.dyadicCube (p.1 + 1) (dyadicParent p.2), b x‖ ^ 2 *
      (volume : Measure (Fin 1 → ℝ)).real (TauCeti.dyadicCube p.1 p.2)) •
      Measure.dirac (dyadicCubeCenter p.1 p.2, (2 : ℝ) ^ p.1))
    (CarlesonBox (dyadicCubeCenter k m) ((2 : ℝ) ^ k))) (k, m)).trans (Measure.le_sum_apply
    (fun p : ℤ × (Fin 1 → ℤ) ↦
      ENNReal.ofReal (‖(⨍ x in TauCeti.dyadicCube p.1 p.2, b x) -
        ⨍ x in TauCeti.dyadicCube (p.1 + 1) (dyadicParent p.2), b x‖ ^ 2 *
        (volume : Measure (Fin 1 → ℝ)).real (TauCeti.dyadicCube p.1 p.2)) •
        Measure.dirac (dyadicCubeCenter p.1 p.2, (2 : ℝ) ^ p.1))
    (CarlesonBox (dyadicCubeCenter k m) ((2 : ℝ) ^ k)))
  rw [← bmoOscillationMeasure_def] at hle
  simpa only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_carlesonBox _ _),
    Set.indicator_of_mem hin, Pi.one_apply, mul_one] using hle

/-- Positive non-vacuity witness for `bmo_carleson_oscillation_bridge`: the bounded indicator
`stepBMOWitness (x : Fin 1 → ℝ) := if 1 ≤ x 0 then 1 else 0` belongs to `BMO(Fin 1 → ℝ)` and
induces a nontrivial Carleson measure (`bmoOscillationMeasure ≠ 0`, `0 < carlesonConstant`). -/
theorem exists_nontrivial_bmoOscillationMeasure :
    ∃ b : (Fin 1 → ℝ) → ℝ,
      TauCeti.MemBMO b (volume : Measure (Fin 1 → ℝ)) ∧
      bmoOscillationMeasure b ≠ 0 ∧
      IsCarlesonMeasure (volume : Measure (Fin 1 → ℝ)) (bmoOscillationMeasure b) ∧
      0 < carlesonConstant (volume : Measure (Fin 1 → ℝ)) (bmoOscillationMeasure b) := by
  let b : (Fin 1 → ℝ) → ℝ := fun x ↦ if 1 ≤ x 0 then 1 else 0
  have hb_meas : Measurable b :=
    measurable_const.ite (measurableSet_Ici.preimage (measurable_pi_apply 0)) measurable_const
  have hb_bmo : TauCeti.MemBMO b (volume : Measure (Fin 1 → ℝ)) :=
    (memLp_top_of_bound hb_meas.aestronglyMeasurable 1 (.of_forall fun x ↦ by
      by_cases hx : 1 ≤ x 0 <;> simp [b, hx])).memBMO
  let m₀ : Fin 1 → ℤ := fun _ ↦ 0
  let m₁ : Fin 1 → ℤ := fun _ ↦ 1
  let Q₀ := TauCeti.dyadicCube (0 : ℤ) m₀
  let Q₁ := TauCeti.dyadicCube (0 : ℤ) m₁
  let P₀ := TauCeti.dyadicCube (1 : ℤ) m₀
  have hQ₀_zero : ∀ x ∈ Q₀, b x = 0 := fun x hx ↦ by
    dsimp only [Q₀] at hx; rw [TauCeti.dyadicCube_eq_pi] at hx
    have hx0 := hx 0 (Set.mem_univ 0)
    simp only [m₀, Int.cast_zero, zpow_zero, mul_one, zero_add, Set.mem_Ico] at hx0
    simp [b, hx0.2.not_ge]
  have hQ₀_avg : ⨍ x in Q₀, b x ∂volume = 0 := by
    rw [setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero hQ₀_zero, smul_zero]
  have hP₀_avg : ⨍ x in P₀, b x ∂volume = 1 / 2 := by
    have hP_union : Q₀ ∪ Q₁ = P₀ := by
      have hbi := biUnion_dyadicCube_dyadicChildren (1 : ℤ) m₀
      change (⋃ m' ∈ dyadicChildren (fun _ : Fin 1 ↦ (0 : ℤ)),
        TauCeti.dyadicCube ((1 : ℤ) - 1) m') = P₀ at hbi
      rw [dyadicChildren_zero_fin1] at hbi
      simpa [Q₀, Q₁] using hbi
    have hdisj : Disjoint Q₀ Q₁ := TauCeti.disjoint_dyadicCube.2 fun h ↦ by
      have := congrFun h 0; simp [m₀, m₁] at this
    have hb_intP : IntegrableOn b P₀ volume :=
      (hb_bmo.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
        (TauCeti.dyadicCube_subset_closedBall 1 m₀)
    have h_int_Q₁ : ∫ x in Q₁, b x = 1 := by
      have h1 : ∀ x ∈ Q₁, b x = 1 := fun x hx ↦ by
        dsimp only [Q₁] at hx; rw [TauCeti.dyadicCube_eq_pi] at hx
        have hx0 := hx 0 (Set.mem_univ 0)
        simp only [m₁, Int.cast_one, zpow_zero, mul_one, Set.mem_Ico] at hx0
        simp [b, hx0.1]
      rw [setIntegral_congr_fun (TauCeti.measurableSet_dyadicCube 0 m₁) h1, setIntegral_const,
        Measure.real, TauCeti.volume_dyadicCube]; simp
    have h_int_P : ∫ x in P₀, b x = 1 := by
      rw [← hP_union, setIntegral_union hdisj (TauCeti.measurableSet_dyadicCube 0 m₁)
        (hb_intP.mono_set (hP_union ▸ Set.subset_union_left))
        (hb_intP.mono_set (hP_union ▸ Set.subset_union_right)),
        setIntegral_eq_zero_of_forall_eq_zero hQ₀_zero, h_int_Q₁, zero_add]
    rw [setAverage_eq, h_int_P, Measure.real, TauCeti.volume_dyadicCube]; simp
  have hvol_Q₀ : (volume : Measure (Fin 1 → ℝ)).real Q₀ = 1 := by
    simp [Q₀, Measure.real, TauCeti.volume_dyadicCube]
  have hbox_pos : ENNReal.ofReal (1 / 4 : ℝ) ≤
      bmoOscillationMeasure b (CarlesonBox (dyadicCubeCenter 0 m₀) 1) := by
    have hpar0 : dyadicParent m₀ = m₀ := by ext i; simp [m₀]
    have hle := bmoOscillationMeasure_point_le b 0 m₀
    simp only [zpow_zero, zero_add, hpar0, show TauCeti.dyadicCube (0 : ℤ) m₀ = Q₀ from rfl,
      show TauCeti.dyadicCube (1 : ℤ) m₀ = P₀ from rfl, hQ₀_avg, hP₀_avg, hvol_Q₀] at hle
    exact (by norm_num : ENNReal.ofReal (1 / 4 : ℝ) ≤ _) |>.trans hle
  have hCarl := (bmo_carleson_oscillation_bridge hb_bmo).2.1
  refine ⟨b, hb_bmo, fun h0 ↦ by simp [h0] at hbox_pos, hCarl, ?_⟩
  by_contra hc0
  rw [not_lt, le_zero_iff] at hc0
  have hle := measure_carlesonBox_le_carlesonConstant_mul hCarl (dyadicCubeCenter 0 m₀) one_pos
    measure_ball_lt_top.ne
  rw [hc0, zero_mul, le_zero_iff] at hle
  rw [hle] at hbox_pos; norm_num at hbox_pos

/-- Negative sharpness witness for `bmo_carleson_oscillation_bridge`: the unbounded linear map
`x ↦ x 0` on `Fin 1 → ℝ` fails `MemBMO`, and its induced `bmoOscillationMeasure` is NOT a
Carleson measure. -/
theorem not_isCarlesonMeasure_bmoOscillationMeasure_coord :
    ¬ TauCeti.MemBMO (fun x : Fin 1 → ℝ ↦ x 0) (volume : Measure (Fin 1 → ℝ)) ∧
      ¬ IsCarlesonMeasure (volume : Measure (Fin 1 → ℝ))
        (bmoOscillationMeasure (fun x : Fin 1 → ℝ ↦ x 0)) := by
  let f : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he_mp : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  constructor
  · intro hf_bmo
    refine MeasureTheory.not_memBMO_id ?_
    have hmap : (volume : Measure (Fin 1 → ℝ)).map e = (1 : ℝ≥0∞) • volume := by
      simpa using he_mp.map_eq
    have hpre_ball : ∀ c r : ℝ, (e : (Fin 1 → ℝ) → ℝ) ⁻¹' Metric.ball c r =
        Metric.ball (e.symm c) r := fun c r ↦ by
      ext x; simp only [Set.mem_preimage, Metric.mem_ball]
      change dist (x 0) c < r ↔ dist x (fun _ ↦ c) < r
      by_cases hr : 0 < r
      · rw [dist_pi_lt_iff hr, Fin.forall_fin_one]
      · constructor <;> intro h <;> linarith [dist_nonneg (x := x 0) (y := c),
          dist_nonneg (x := x) (y := fun _ ↦ c)]
    have hbmo_le : TauCeti.bmoSeminorm (id : ℝ → ℝ) volume ≤ TauCeti.bmoSeminorm f volume := by
      refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
      have havg := TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul
        hmap one_ne_zero ENNReal.one_ne_top (id : ℝ → ℝ) (Metric.ball c r)
      rw [hpre_ball c r] at havg
      simpa only [Function.comp_apply, id_eq] using
        havg.symm.le.trans (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f volume _ r)
    exact TauCeti.memBMO_iff.2
      ⟨continuous_id.locallyIntegrable, hbmo_le.trans_lt hf_bmo.bmoSeminorm_lt_top⟩
  · rintro ⟨C, hC⟩
    let m₀ : Fin 1 → ℤ := fun _ ↦ 0
    let m₁ : Fin 1 → ℤ := fun _ ↦ 1
    have hbound : ∀ k : ℕ, (2 : ℝ) ^ (2 * k) ≤ 8 * (C : ℝ) := fun k ↦ by
      let Q₀ := TauCeti.dyadicCube (k : ℤ) m₀
      let Q₁ := TauCeti.dyadicCube (k : ℤ) m₁
      let P := TauCeti.dyadicCube ((k : ℤ) + 1) m₀
      let g : Fin 1 → ℝ := fun _ ↦ (2 : ℝ) ^ (k : ℤ)
      have hpre : (fun x : Fin 1 → ℝ ↦ x + g) ⁻¹' Q₁ = Q₀ := by
        ext x
        simp only [Set.mem_preimage, Q₁, Q₀, TauCeti.dyadicCube_eq_pi, Set.mem_univ_pi,
          Set.mem_Ico, m₀, m₁, Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add,
          Pi.add_apply, g]
        exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hf_int_Q₀ : IntegrableOn f Q₀ volume :=
        ((continuous_apply 0).locallyIntegrable.integrableOn_isCompact
          (isCompact_closedBall _ _)).mono_set (TauCeti.dyadicCube_subset_closedBall _ _)
      have hf_int_Q₁ : IntegrableOn f Q₁ volume :=
        ((continuous_apply 0).locallyIntegrable.integrableOn_isCompact
          (isCompact_closedBall _ _)).mono_set (TauCeti.dyadicCube_subset_closedBall _ _)
      have hint_Q₁ : ∫ x in Q₁, f x = (∫ x in Q₀, f x) + (2 : ℝ) ^ (k : ℤ) *
          (volume : Measure (Fin 1 → ℝ)).real Q₀ := by
        have hcomp : ∫ x in Q₀, (f (x + g)) = ∫ y in Q₁, f y := by
          rw [← hpre]
          exact (MeasureTheory.measurePreserving_add_right volume g).setIntegral_preimage_emb
            (measurableEmbedding_addRight g) f Q₁
        have hadd : (fun x : Fin 1 → ℝ ↦ f (x + g)) = fun x ↦ f x + (2 : ℝ) ^ (k : ℤ) := by
          ext x; simp [f, g]
        rw [← hcomp, hadd, integral_add hf_int_Q₀
            (integrableOn_const (TauCeti.volume_dyadicCube_ne_top _ _)),
          setIntegral_const, smul_eq_mul, mul_comm ((volume : Measure (Fin 1 → ℝ)).real Q₀)]
      have hP_union : Q₀ ∪ Q₁ = P := by
        have hbi := biUnion_dyadicCube_dyadicChildren ((k : ℤ) + 1) m₀
        change (⋃ m' ∈ dyadicChildren (fun _ : Fin 1 ↦ (0 : ℤ)),
          TauCeti.dyadicCube (((k : ℤ) + 1) - 1) m') = P at hbi
        rw [dyadicChildren_zero_fin1, add_sub_cancel_right] at hbi
        simpa [Q₀, Q₁] using hbi
      have hdisj : Disjoint Q₀ Q₁ := TauCeti.disjoint_dyadicCube.2 fun h ↦ by
        have := congrFun h 0; simp [m₀, m₁] at this
      have hint_P : ∫ x in P, f x = 2 * (∫ x in Q₀, f x) + (2 : ℝ) ^ (k : ℤ) *
          (volume : Measure (Fin 1 → ℝ)).real Q₀ := by
        rw [← hP_union, setIntegral_union hdisj (TauCeti.measurableSet_dyadicCube _ m₁)
          hf_int_Q₀ hf_int_Q₁, hint_Q₁]; ring
      have hvol_Q₀ : (volume : Measure (Fin 1 → ℝ)).real Q₀ = (2 : ℝ) ^ (k : ℤ) := by
        rw [Measure.real, TauCeti.volume_dyadicCube]; simp
      have hvol_P : (volume : Measure (Fin 1 → ℝ)).real P = 2 * (2 : ℝ) ^ (k : ℤ) := by
        rw [Measure.real, TauCeti.volume_dyadicCube_add_one k m₀ m₀, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofNat, Fintype.card_fin, pow_one,
          ← Measure.real, hvol_Q₀]
      have hdiff_avg : (⨍ x in P, f x) - ⨍ x in Q₀, f x = (2 : ℝ) ^ (k : ℤ) / 2 := by
        rw [setAverage_eq, setAverage_eq, hint_P, hvol_P, hvol_Q₀, smul_eq_mul, smul_eq_mul]
        have h2k : (2 : ℝ) ^ (k : ℤ) ≠ 0 := zpow_ne_zero _ two_ne_zero
        field_simp [h2k]; ring
      have hpar0 : dyadicParent m₀ = m₀ := by ext i; simp [m₀]
      have hle_dirac := bmoOscillationMeasure_point_le f k m₀
      have hball_vol : (volume : Measure (Fin 1 → ℝ))
          (Metric.ball (dyadicCubeCenter (k : ℤ) m₀) ((2 : ℝ) ^ (k : ℤ))) =
          ENNReal.ofReal (2 * (2 : ℝ) ^ (k : ℤ)) := by
        rw [MeasureTheory.volume_pi,
          MeasureTheory.Measure.pi_ball (fun _ ↦ volume) _ (zpow_pos two_pos k)]
        simp [Real.volume_ball]
      have hineq := hle_dirac.trans (hC.2 (dyadicCubeCenter (k : ℤ) m₀) (zpow_pos two_pos k))
      simp only [hpar0, show TauCeti.dyadicCube (k : ℤ) m₀ = Q₀ from rfl,
        show TauCeti.dyadicCube ((k : ℤ) + 1) m₀ = P from rfl] at hineq
      rw [Real.norm_eq_abs, sq_abs, show (⨍ x in Q₀, f x) - ⨍ x in P, f x =
          -((⨍ x in P, f x) - ⨍ x in Q₀, f x) by ring, neg_sq, hdiff_avg, hvol_Q₀,
        hball_vol, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at hineq
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hineq
      simp only [zpow_natCast] at hreal
      have hmul : (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ k * (8 * (C : ℝ)) := by
        calc (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)
          _ = 4 * (((2 : ℝ) ^ k / 2) ^ 2 * (2 : ℝ) ^ k) := by
            rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm 2 k]]; ring
          _ ≤ 4 * ((C : ℝ) * (2 * (2 : ℝ) ^ k)) := by gcongr
          _ = (2 : ℝ) ^ k * (8 * (C : ℝ)) := by ring
      exact le_of_mul_le_mul_left hmul (pow_pos two_pos k)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (8 * (C : ℝ)) (by norm_num : (1 : ℝ) < 2)
    have hle := (hbound k).trans_lt' (by
      calc (8 * (C : ℝ)) < (2 : ℝ) ^ k := hk
        _ ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ one_le_two (by omega))
    exact (lt_self_iff_false _).1 hle

end Witnesses

end Analysis.CarlesonHardyInterop
