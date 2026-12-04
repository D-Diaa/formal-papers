module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.AnisotropicLittlewoodPaley
public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.GaussianDiffSquare
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Anisotropic Littlewood–Paley Square Function Bounds

Uniform $L^p$ ($1 < p < \infty$) square-function estimates for $d$-dimensional anisotropic
Littlewood–Paley difference projections $P_j = \Phi_j * - \Phi_{j+1} *$ on $\mathbb{R}^d$, proved
under standard Lean axioms by telescoping the tensor-product kernel and combining the
one-dimensional Gaussian-difference square-function bound with the vector-valued Gaussian
convolution bound.

## Main declarations

* `PaperLib.MeasureTheory.exists_eLpNorm_anisotropicLPSquare_le`: uniform $L^p$ ($1 < p < \infty$)
  square-function bound for $(\sum_{j \in F} |P_j f|^2)^{1/2}$ on `EuclideanSpace ℝ (Fin d)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Anisotropic Littlewood–Paley Square Function Bound on $\mathbb{R}^d$ -/

section AnisotropicSquare

private lemma continuous_gaussian1D' (t : ℝ) : Continuous (gaussian1D t) := by
  rw [show gaussian1D t = fun u ↦ if 0 < t then t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2) else 0
    from funext (gaussian1D_def t)]
  by_cases ht : 0 < t <;> simp only [ht, ↓reduceIte]
  · fun_prop
  · exact continuous_const

private lemma gaussian1D_le_inv {t : ℝ} (ht : 0 < t) (u : ℝ) : gaussian1D t u ≤ t⁻¹ := by
  rw [gaussian1D_of_pos ht]
  exact mul_le_of_le_one_right (inv_nonneg.mpr ht.le)
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (u / t)]))

private lemma continuous_gaussianDiff1D (r : ℝ) (j : ℤ) : Continuous (gaussianDiff1D r j) := by
  rw [show gaussianDiff1D r j = fun u ↦ gaussian1D (r ^ j) u - gaussian1D (r ^ (j + 1)) u
    from funext (gaussianDiff1D_def r j)]
  exact (continuous_gaussian1D' _).sub (continuous_gaussian1D' _)

private lemma integrable_and_integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hi, he⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    refine ⟨by simpa [Finset.sum_insert ha, Pi.add_def] using ha'.add hi, ?_⟩
    simp_rw [Finset.sum_insert ha]; rw [integral_add ha' hi, he]

private lemma fin_sum_sub_succ {n : ℕ} (P : Fin (n + 1) → ℝ) :
    ∑ m : Fin n, (P m.succ - P m.castSucc) = P (Fin.last n) - P 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show ∑ i : Fin n, (P i.castSucc.succ - P i.castSucc.castSucc) =
        ∑ i : Fin n, (P i.succ.castSucc - P i.castSucc.castSucc) from
      Finset.sum_congr rfl fun i _ ↦ by rw [show i.castSucc.succ =
        i.succ.castSucc from Fin.ext rfl]]
    rw [ih (fun r : Fin (n + 1) ↦ P r.castSucc), Fin.succ_last, Fin.castSucc_zero]; ring

private lemma prod_sub_prod_eq_sum_succAbove {d : ℕ} (a b : Fin (d + 1) → ℝ) :
    (∏ i : Fin (d + 1), a i) - (∏ i : Fin (d + 1), b i) =
      ∑ m : Fin (d + 1), (a m - b m) *
        ∏ k : Fin d, if m.succAbove k < m then a (m.succAbove k) else b (m.succAbove k) := by
  let P : Fin (d + 2) → ℝ := fun r ↦ ∏ i : Fin (d + 1), if i.1 < r.1 then a i else b i
  rw [← show P (Fin.last (d + 1)) = ∏ i : Fin (d + 1), a i from
      Finset.prod_congr rfl fun i _ ↦ by simp [i.2],
    ← show P 0 = ∏ i : Fin (d + 1), b i by simp [P], ← fin_sum_sub_succ P]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsucc : P m.succ = a m *
      ∏ k : Fin d, if m.succAbove k < m then a (m.succAbove k) else b (m.succAbove k) := by
    dsimp only [P]; rw [Fin.prod_univ_succAbove _ m]
    simp only [Fin.val_succ, Nat.lt_succ_self, ↓reduceIte]; congr 1
    refine Finset.prod_congr rfl fun k _ ↦ by
      simp [show (m.succAbove k).1 < m.1 + 1 ↔ m.succAbove k < m from
        ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (m.succAbove_ne k), Nat.lt_succ_of_lt⟩]
  have hcast : P m.castSucc = b m *
      ∏ k : Fin d, if m.succAbove k < m then a (m.succAbove k) else b (m.succAbove k) := by
    dsimp only [P]; rw [Fin.prod_univ_succAbove _ m]
    simp only [Fin.val_castSucc, lt_irrefl, ↓reduceIte]; rfl
  rw [hsucc, hcast]; ring

private lemma rpow_zpow_two_eq_zpow_rpow (j : ℤ) (a : ℝ) :
    ((2 : ℝ) ^ j) ^ a = ((2 : ℝ) ^ a) ^ j := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le,
    ← Real.rpow_mul two_pos.le, mul_comm]

private lemma integrable_prodGaussian_mul_lp {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 < t i)
    {p : ℝ} (hp : 1 < p) {f : (Fin d → ℝ) → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (x : Fin d → ℝ) :
    Integrable (fun y : Fin d → ℝ ↦
      ((∏ i : Fin d, gaussian1D (t i) (x i - y i) : ℝ) : ℂ) * f y) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let q : ℝ := p / (p - 1)
  have hpq_r : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq1 : 1 ≤ q := by dsimp [q]; rw [le_div_iff₀ (sub_pos.mpr hp)]; linarith
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  let K : (Fin d → ℝ) → ℝ := fun y ↦ ∏ i : Fin d, gaussian1D (t i) (x i - y i)
  have hK_cont : Continuous K := by
    have : ∀ i : Fin d, Continuous (fun y : Fin d → ℝ ↦ gaussian1D (t i) (x i - y i)) :=
      fun i ↦ (continuous_gaussian1D' (t i)).comp (continuous_const.sub (continuous_apply i))
    fun_prop
  have hK_nn : ∀ y, 0 ≤ K y := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ gaussian1D_nonneg _ _
  have hK_le : ∀ y, K y ≤ ∏ i : Fin d, (t i)⁻¹ := fun _ ↦
    Finset.prod_le_prod₀ (fun _ _ ↦ gaussian1D_nonneg _ _) fun i _ ↦ gaussian1D_le_inv (ht i) _
  have hK_int1 : ∫⁻ y : Fin d → ℝ, ‖K y‖ₑ = 1 := by
    rw [show (fun y : Fin d → ℝ ↦ ‖K y‖ₑ) =
        fun y ↦ ∏ i : Fin d, ENNReal.ofReal (gaussian1D (t i) (x i - y i)) from funext fun y ↦ by
      rw [Real.eNorm_eq_ofReal (hK_nn y),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussian1D_nonneg _ _]]
    change ∫⁻ y : Fin d → ℝ, ∏ i : Fin d, ENNReal.ofReal (gaussian1D (t i) (x i - y i))
        ∂Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) = 1
    rw [TauCeti.lintegral_fintype_prod_eq_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
      (f := fun i u ↦ ENNReal.ofReal (gaussian1D (t i) (x i - u)))
      (fun i ↦ ((continuous_gaussian1D' (t i)).comp
        (continuous_const.sub continuous_id)).measurable.ennreal_ofReal)]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [lintegral_sub_left_eq_self (fun u ↦ ENNReal.ofReal (gaussian1D (t i) u)) (x i),
        ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian1D (t i))
          (Eventually.of_forall (gaussian1D_nonneg (t i))),
        integral_gaussian1D (ht i), ENNReal.ofReal_one]
  refine ⟨(Complex.continuous_ofReal.comp hK_cont).aestronglyMeasurable.mul
    hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ y : Fin d → ℝ, ‖(K y : ℂ) * f y‖ₑ =
      ∫⁻ y : Fin d → ℝ, ‖K y‖ₑ * ‖f y‖ₑ from lintegral_congr fun y ↦ by
    rw [eNorm_mul]; congr 1; exact congrArg ENNReal.ofNNReal (Complex.nnNorm_real (K y))]
  have hKq : (∫⁻ y : Fin d → ℝ, ‖K y‖ₑ ^ q) ^ (1 / q) < ∞ := by
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    set M : ℝ := ∏ i : Fin d, (t i)⁻¹
    have hM_nn : 0 ≤ M := Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (ht i).le
    exact ((lintegral_mono (g := fun y ↦ ENNReal.ofReal (M ^ (q - 1)) * ‖K y‖ₑ) fun y ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal (hK_nn y),
        ENNReal.ofReal_rpow_of_nonneg (hK_nn y) hq0.le, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hy : K y = 0
      · simp [hy, Real.zero_rpow hq0.ne']
      · have hpos : 0 < K y := lt_of_le_of_ne (hK_nn y) (Ne.symm hy)
        calc K y ^ q = K y ^ (q - 1) * K y := by rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
          _ ≤ M ^ (q - 1) * K y := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hK_nn y) (hK_le y) (sub_nonneg.mpr hq1)) (hK_nn y)).trans_lt
      (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK_int1, mul_one]
          exact ENNReal.ofReal_lt_top)).ne
  have hfp : (∫⁻ y : Fin d → ℝ, ‖f y‖ₑ ^ p) ^ (1 / p) < ∞ := by
    have h1 := hf.eLpNorm_lt_top
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h1
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (Fin d → ℝ)) hpq_r.symm
    hK_cont.measurable.eNorm.aemeasurable hf.aestronglyMeasurable.eNorm).trans_lt
    (ENNReal.mul_lt_top hKq hfp)

private lemma eNorm_rpow_half_sum_sq_aux {ι : Type*} (F : Finset ι) (v : ι → ℂ) :
    ‖(∑ j ∈ F, ‖v j‖ ^ 2) ^ (1 / 2 : ℝ)‖ₑ = (∑ j ∈ F, ‖v j‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hnn : 0 ≤ ∑ j ∈ F, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn _),
    ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  congr 1; change ENNReal.ofReal (‖v j‖₊ : ℝ) = (‖v j‖₊ : ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal

private lemma rpow_half_sum_sq_sum_le {ι κ : Type*} (F : Finset ι) (s : Finset κ)
    (v : κ → ι → ℂ) :
    (∑ j ∈ F, ‖∑ m ∈ s, v m j‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      ∑ m ∈ s, (∑ j ∈ F, ‖v m j‖ ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  let vec : κ → EuclideanSpace ℂ F :=
    fun m ↦ ∑ j : F, v m j.1 • EuclideanSpace.single j (1 : ℂ)
  have hnorm_eq : ∀ w : ι → ℂ,
      ‖∑ j : F, w j.1 • EuclideanSpace.single j (1 : ℂ)‖ = (∑ j ∈ F, ‖w j‖ ^ 2) ^ (1 / 2 : ℝ) :=
    fun w ↦ by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
      have hc : ∀ k : F, (∑ j : F, w j.1 • EuclideanSpace.single j (1 : ℂ)) k = w k.1 :=
        fun _ ↦ by simp [Pi.single_apply]
      simp_rw [hc]; congr 1; exact Finset.sum_attach F fun j ↦ ‖w j‖ ^ 2
  have hsum_vec : ∑ m ∈ s, vec m =
      ∑ j : F, (∑ m ∈ s, v m j.1) • EuclideanSpace.single j (1 : ℂ) := by
    dsimp only [vec]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.symm
  calc (∑ j ∈ F, ‖∑ m ∈ s, v m j‖ ^ 2) ^ (1 / 2 : ℝ)
      = ‖∑ m ∈ s, vec m‖ := by rw [hsum_vec, hnorm_eq (fun j ↦ ∑ m ∈ s, v m j)]
    _ ≤ ∑ m ∈ s, ‖vec m‖ := norm_sum_le s vec
    _ = ∑ m ∈ s, (∑ j ∈ F, ‖v m j‖ ^ 2) ^ (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun m _ ↦ hnorm_eq (v m)

private lemma lintegral_rpow_le_of_eLpNorm_le {α E G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup G] {p : ℝ} (hp0 : 0 < p) {C : ℝ≥0∞}
    {f : α → E} {g : α → G} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : eLpNorm f (ENNReal.ofReal p) μ ≤ C * eLpNorm g (ENNReal.ofReal p) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ C ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp0.le] at h
  have hpow := ENNReal.rpow_le_rpow h hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpow

private def sliceScale {d : ℕ} (α : Fin (d + 1) → ℝ) (j : ℤ) (m : Fin (d + 1)) (k : Fin d) : ℝ :=
  if m.succAbove k < m then ((2 : ℝ) ^ j) ^ α (m.succAbove k)
  else ((2 : ℝ) ^ (j + 1)) ^ α (m.succAbove k)

private def sliceDiff {d : ℕ} (α : Fin (d + 1) → ℝ) (m : Fin (d + 1)) (j : ℤ)
    (f₀ : (Fin (d + 1) → ℝ) → ℂ) (xm : ℝ) (w : Fin d → ℝ) : ℂ :=
  gaussianDiffConv1D ((2 : ℝ) ^ α m) j
    (fun u ↦ f₀ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) m).symm (u, w))) xm

private def sliceTerm {d : ℕ} (α : Fin (d + 1) → ℝ) (m : Fin (d + 1)) (j : ℤ)
    (f₀ : (Fin (d + 1) → ℝ) → ℂ) (x : Fin (d + 1) → ℝ) : ℂ :=
  prodGaussianConv (sliceScale α j m) (sliceDiff α m j f₀ (x m)) (fun k ↦ x (m.succAbove k))

private lemma stronglyMeasurable_sliceDiff {d : ℕ} (α : Fin (d + 1) → ℝ) (m : Fin (d + 1))
    (j : ℤ) {f₀ : (Fin (d + 1) → ℝ) → ℂ} (hf₀ : StronglyMeasurable f₀) :
    StronglyMeasurable (Function.uncurry (sliceDiff α m j f₀)) := by
  let eM := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) m
  rw [show Function.uncurry (sliceDiff α m j f₀) = fun p : ℝ × (Fin d → ℝ) ↦
      ∫ y : ℝ, (gaussianDiff1D ((2 : ℝ) ^ α m) j (p.1 - y) : ℂ) * f₀ (eM.symm (y, p.2))
    from funext fun ⟨_, _⟩ ↦ gaussianDiffConv1D_apply _ _ _ _]
  exact (((Complex.continuous_ofReal.comp ((continuous_gaussianDiff1D _ j).comp
    ((continuous_fst.comp continuous_fst).sub continuous_snd))).stronglyMeasurable).mul
    (hf₀.comp_measurable (eM.symm.measurable.comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).integral_prod_right'

private lemma stronglyMeasurable_sliceTerm {d : ℕ} (α : Fin (d + 1) → ℝ) (m : Fin (d + 1))
    (j : ℤ) {f₀ : (Fin (d + 1) → ℝ) → ℂ} (hf₀ : StronglyMeasurable f₀) :
    StronglyMeasurable (sliceTerm α m j f₀) := by
  let eM := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) m
  have hcont : Continuous (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦
      ∏ k : Fin d, gaussian1D (sliceScale α j m k) (q.1.2 k - q.2 k)) := by
    have : ∀ k : Fin d, Continuous (fun q : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦
        gaussian1D (sliceScale α j m k) (q.1.2 k - q.2 k)) := fun k ↦
      (continuous_gaussian1D' _).comp
        (((continuous_apply k).comp (continuous_snd.comp continuous_fst)).sub
          ((continuous_apply k).comp continuous_snd))
    fun_prop
  rw [show sliceTerm α m j f₀ = (fun p : ℝ × (Fin d → ℝ) ↦
      ∫ w : Fin d → ℝ, ((∏ k : Fin d, gaussian1D (sliceScale α j m k) (p.2 k - w k) : ℝ) : ℂ) *
        sliceDiff α m j f₀ p.1 w) ∘ eM from funext fun _ ↦ prodGaussianConv_apply _ _ _]
  exact (((Complex.continuous_ofReal.comp hcont).stronglyMeasurable).mul
    ((stronglyMeasurable_sliceDiff α m j hf₀).comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).integral_prod_right'
        |>.comp_measurable eM.measurable

private lemma anisotropicLP_eq_sum_sliceTerm {d : ℕ} (α : Fin (d + 1) → ℝ) {p : ℝ} (hp : 1 < p)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} {f₀ : (Fin (d + 1) → ℝ) → ℂ}
    (hf₀_ae : f ∘ (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)) =ᵐ[volume] f₀)
    (hf₀_mem : MemLp f₀ (ENNReal.ofReal p) volume) (j : ℤ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    anisotropicLP α j f x =
      ∑ m : Fin (d + 1), sliceTerm α m j f₀ ((MeasurableEquiv.toLp 2 (Fin (d + 1) →
        ℝ)).symm x) := by
  let eTo := (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  have hmpTo := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  have hconv_pi : ∀ k : ℤ, anisotropicGaussianConv α k f x =
      ∫ y : Fin (d + 1) → ℝ,
        ((∏ i : Fin (d + 1), gaussian1D (((2 : ℝ) ^ k) ^ α i) (eTo x i - y i) : ℝ) : ℂ) * f₀ y :=
    fun k ↦ by
      rw [anisotropicGaussianConv_apply,
        show ∫ y : EuclideanSpace ℝ (Fin (d + 1)), (anisotropicGaussian α k (x - y) : ℂ) * f y =
            ∫ y : Fin (d + 1) → ℝ,
              ((∏ i : Fin (d + 1), gaussian1D (((2 : ℝ) ^ k) ^ α i) (eTo x i - y i) : ℝ) : ℂ) *
                (f ∘ eTo.symm) y from
          (integral_congr_ae (Eventually.of_forall fun _ ↦ by
            simp only [anisotropicGaussian_def, eTo, Function.comp_apply,
              MeasurableEquiv.symm_apply_apply]; rfl)).trans
            (hmpTo.integral_comp eTo.measurableEmbedding _)]
      exact integral_congr_ae (hf₀_ae.mono fun _ hy ↦ by
        dsimp only [eTo, MeasurableEquiv.symm_symm]; rw [hy])
  have hi_prod : ∀ s : Fin (d + 1) → ℝ, (∀ i, 0 < s i) →
      Integrable (fun y : Fin (d + 1) → ℝ ↦
        ((∏ i : Fin (d + 1), gaussian1D (s i) (eTo x i - y i) : ℝ) : ℂ) * f₀ y) volume :=
    fun s hs ↦ integrable_prodGaussian_mul_lp hs hp hf₀_mem (eTo x)
  have hi_term : ∀ m : Fin (d + 1), Integrable (fun y : Fin (d + 1) → ℝ ↦
      ((gaussianDiff1D ((2 : ℝ) ^ α m) j (eTo x m - y m) * ∏ k : Fin d,
        gaussian1D (sliceScale α j m k) (eTo x (m.succAbove k) - y (m.succAbove k)) : ℝ) : ℂ) *
          f₀ y) volume := fun m ↦ by
    let s₁ : Fin (d + 1) → ℝ := fun i ↦
      if i ≤ m then ((2 : ℝ) ^ j) ^ α i else ((2 : ℝ) ^ (j + 1)) ^ α i
    let s₂ : Fin (d + 1) → ℝ := fun i ↦
      if i < m then ((2 : ℝ) ^ j) ^ α i else ((2 : ℝ) ^ (j + 1)) ^ α i
    have hs₁ : ∀ i, 0 < s₁ i := fun i ↦ by
      dsimp [s₁]; split_ifs <;> exact Real.rpow_pos_of_pos (zpow_pos two_pos _) _
    have hs₂ : ∀ i, 0 < s₂ i := fun i ↦ by
      dsimp [s₂]; split_ifs <;> exact Real.rpow_pos_of_pos (zpow_pos two_pos _) _
    refine ((hi_prod s₁ hs₁).sub (hi_prod s₂ hs₂)).congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.sub_apply]
    have h1 : ∏ i : Fin (d + 1), gaussian1D (s₁ i) (eTo x i - y i) =
        gaussian1D (((2 : ℝ) ^ α m) ^ j) (eTo x m - y m) * ∏ k : Fin d,
          gaussian1D (sliceScale α j m k) (eTo x (m.succAbove k) - y (m.succAbove k)) := by
      rw [Fin.prod_univ_succAbove _ m]; congr 1
      · simp [s₁, rpow_zpow_two_eq_zpow_rpow]
      · exact Finset.prod_congr rfl fun k _ ↦ by simp [s₁, sliceScale, lt_iff_le_and_ne]
    have h2 : ∏ i : Fin (d + 1), gaussian1D (s₂ i) (eTo x i - y i) =
        gaussian1D (((2 : ℝ) ^ α m) ^ (j + 1)) (eTo x m - y m) * ∏ k : Fin d,
          gaussian1D (sliceScale α j m k) (eTo x (m.succAbove k) - y (m.succAbove k)) := by
      rw [Fin.prod_univ_succAbove _ m]; congr 1; simp [s₂, rpow_zpow_two_eq_zpow_rpow]
    rw [h1, h2, gaussianDiff1D_def]; push_cast; ring
  rw [anisotropicLP_apply, hconv_pi j, hconv_pi (j + 1),
    ← integral_sub (hi_prod _ fun _ ↦ Real.rpow_pos_of_pos (zpow_pos two_pos _) _)
      (hi_prod _ fun _ ↦ Real.rpow_pos_of_pos (zpow_pos two_pos _) _),
    show ∫ y : Fin (d + 1) → ℝ,
          (((∏ i : Fin (d + 1), gaussian1D (((2 : ℝ) ^ j) ^ α i) (eTo x i - y i) : ℝ) : ℂ) * f₀ y -
            ((∏ i : Fin (d + 1), gaussian1D (((2 : ℝ) ^ (j + 1)) ^ α i) (eTo x i - y i) : ℝ) : ℂ) *
              f₀ y) =
        ∑ m : Fin (d + 1), ∫ y : Fin (d + 1) → ℝ,
          ((gaussianDiff1D ((2 : ℝ) ^ α m) j (eTo x m - y m) * ∏ k : Fin d,
            gaussian1D (sliceScale α j m k) (eTo x (m.succAbove k) - y (m.succAbove k)) : ℝ) : ℂ) *
              f₀ y by
      rw [← (integrable_and_integral_finset_sum_aux Finset.univ fun m _ ↦ hi_term m).2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have ht := prod_sub_prod_eq_sum_succAbove
        (fun i : Fin (d + 1) ↦ gaussian1D (((2 : ℝ) ^ j) ^ α i) (eTo x i - y i))
        (fun i : Fin (d + 1) ↦ gaussian1D (((2 : ℝ) ^ (j + 1)) ^ α i) (eTo x i - y i))
      rw [← sub_mul, ← Complex.ofReal_sub, ht, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 2; rw [gaussianDiff1D_def, rpow_zpow_two_eq_zpow_rpow, rpow_zpow_two_eq_zpow_rpow]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by dsimp only [sliceScale]; split_ifs <;> rfl]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let eM := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) m
  have hmpM := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) m
  have hint_pair : Integrable (fun z : ℝ × (Fin d → ℝ) ↦
      ((gaussianDiff1D ((2 : ℝ) ^ α m) j (eTo x m - eM.symm z m) * ∏ k : Fin d,
        gaussian1D (sliceScale α j m k)
          (eTo x (m.succAbove k) - eM.symm z (m.succAbove k)) : ℝ) : ℂ) *
        f₀ (eM.symm z)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmpM.symm.integrable_comp_emb eM.symm.measurableEmbedding).mpr (hi_term m)
  rw [← hmpM.symm.integral_comp eM.symm.measurableEmbedding _, Measure.volume_eq_prod,
    integral_prod_symm _ hint_pair]
  dsimp only [sliceTerm]; rw [prodGaussianConv_apply]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [sliceDiff]; rw [gaussianDiffConv1D_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  have hfst : eM.symm (u, w) m = u := congrArg Prod.fst (eM.apply_symm_apply (u, w))
  have hsnd : ∀ k : Fin d, eM.symm (u, w) (m.succAbove k) = w k := fun k ↦
    congrFun (congrArg Prod.snd (eM.apply_symm_apply (u, w))) k
  simp_rw [hfst, hsnd]; push_cast; ring

private lemma eLpNorm_sq_sliceTerm_le {d : ℕ} (α : Fin (d + 1) → ℝ) (m : Fin (d + 1))
    {p : ℝ} (hp : 1 < p) {Cprod C1D : ℝ≥0}
    (hCprod : ∀ (F : Finset ℤ) (t : ℤ → Fin d → ℝ), (∀ k ∈ F, ∀ i, 0 < t k i) →
      ∀ (f : ℤ → (Fin d → ℝ) → ℂ), (∀ k ∈ F, AEStronglyMeasurable (f k) volume) →
        eLpNorm (fun x ↦ (∑ k ∈ F, ‖prodGaussianConv (t k) (f k) x‖ ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume ≤
          (Cprod : ℝ≥0∞) * eLpNorm (fun x ↦ (∑ k ∈ F, ‖f k x‖ ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal p) volume)
    (hC1D : ∀ (F : Finset ℤ) (g : ℝ → ℂ), AEStronglyMeasurable g volume →
      eLpNorm (fun u ↦ (∑ j ∈ F, ‖gaussianDiffConv1D ((2 : ℝ) ^ α m) j g u‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p) volume ≤ (C1D : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume)
    (F : Finset ℤ) {f₀ : (Fin (d + 1) → ℝ) → ℂ} (hf₀_sm : StronglyMeasurable f₀) :
    eLpNorm (fun x : Fin (d + 1) → ℝ ↦ (∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal p) volume ≤
      ((Cprod * C1D : ℝ≥0) : ℝ≥0∞) * eLpNorm f₀ (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let eM := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) m
  have hmpM := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) m
  have hsm_Tsq : AEStronglyMeasurable
      (fun x : Fin (d + 1) → ℝ ↦ (∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    ((Finset.aemeasurable_fun_sum F fun j _ ↦
      (stronglyMeasurable_sliceTerm α m j hf₀_sm).aestronglyMeasurable.norm.aemeasurable.pow_const
        2).pow_const (1 / 2 : ℝ)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hsm_Tsq,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf₀_sm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [eNorm_rpow_half_sum_sq_aux]
  have hmeas_lhs : Measurable (fun x : Fin (d + 1) → ℝ ↦
      ((∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p) :=
    ((Finset.measurable_sum F fun j _ ↦
      (stronglyMeasurable_sliceTerm α m j hf₀_sm).eNorm.pow_const 2).pow_const _).pow_const p
  have hmeas_mid : Measurable (fun z : ℝ × (Fin d → ℝ) ↦
      ((∑ j ∈ F, ‖sliceDiff α m j f₀ z.1 z.2‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p) :=
    ((Finset.measurable_sum F fun j _ ↦
      (stronglyMeasurable_sliceDiff α m j hf₀_sm).eNorm.pow_const 2).pow_const _).pow_const p
  have hstep1 : ∫⁻ x : Fin (d + 1) → ℝ,
        ((∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p =
      ∫⁻ xm : ℝ, ∫⁻ x' : Fin d → ℝ,
        ((∑ j ∈ F, ‖prodGaussianConv (sliceScale α j m) (sliceDiff α m j f₀ xm) x'‖ₑ ^ (2 : ℝ)) ^
          (1 / 2 : ℝ)) ^ p := by
    rw [← hmpM.symm.lintegral_comp_emb eM.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod (f := fun z : ℝ × (Fin d → ℝ) ↦
        ((∑ j ∈ F, ‖sliceTerm α m j f₀ (eM.symm z)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p)
        (hmeas_lhs.comp eM.symm.measurable).aemeasurable]
    refine lintegral_congr fun xm ↦ lintegral_congr fun x' ↦ ?_
    have hfst : eM.symm (xm, x') m = xm := congrArg Prod.fst (eM.apply_symm_apply (xm, x'))
    have hsnd : (fun k ↦ eM.symm (xm, x') (m.succAbove k)) = x' :=
      congrArg Prod.snd (eM.apply_symm_apply (xm, x'))
    dsimp only [sliceTerm]; rw [hfst, hsnd]
  have hstep2 : ∀ xm : ℝ, ∫⁻ x' : Fin d → ℝ,
        ((∑ j ∈ F, ‖prodGaussianConv (sliceScale α j m) (sliceDiff α m j f₀ xm) x'‖ₑ ^ (2 : ℝ)) ^
          (1 / 2 : ℝ)) ^ p ≤ (Cprod : ℝ≥0∞) ^ p *
        ∫⁻ x' : Fin d → ℝ, ((∑ j ∈ F, ‖sliceDiff α m j f₀ xm x'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p :=
    fun xm ↦ by
      have hsm_G : ∀ j ∈ F, AEStronglyMeasurable (sliceDiff α m j f₀ xm) volume := fun j _ ↦
        ((stronglyMeasurable_sliceDiff α m j hf₀_sm).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      simpa only [eNorm_rpow_half_sum_sq_aux] using lintegral_rpow_le_of_eLpNorm_le hp0
        ((Finset.aemeasurable_fun_sum F fun j hj ↦
          (stronglyMeasurable_prodGaussianConv (sliceScale α j m)
            (hsm_G j hj)).norm.aemeasurable.pow_const 2).pow_const (1 / 2 : ℝ)).aestronglyMeasurable
        ((Finset.aemeasurable_fun_sum F fun j hj ↦
          (hsm_G j hj).norm.aemeasurable.pow_const 2).pow_const (1 / 2 : ℝ)).aestronglyMeasurable
        (hCprod F (fun j ↦ sliceScale α j m) (fun _ _ _ ↦ by
            dsimp only [sliceScale]
            split_ifs <;> exact Real.rpow_pos_of_pos (zpow_pos two_pos _) _)
          (fun j ↦ sliceDiff α m j f₀ xm) hsm_G)
  have hstep3 : ∀ x' : Fin d → ℝ,
      ∫⁻ xm : ℝ, ((∑ j ∈ F, ‖sliceDiff α m j f₀ xm x'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p ≤
        (C1D : ℝ≥0∞) ^ p * ∫⁻ xm : ℝ, ‖f₀ (eM.symm (xm, x'))‖ₑ ^ p := fun x' ↦ by
    have hsm_sl : AEStronglyMeasurable (fun u : ℝ ↦ f₀ (eM.symm (u, x'))) volume :=
      (hf₀_sm.comp_measurable (eM.symm.measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    have hsm_G1 : AEStronglyMeasurable (fun xm : ℝ ↦
        (∑ j ∈ F, ‖sliceDiff α m j f₀ xm x'‖ ^ 2) ^ (1 / 2 : ℝ)) volume :=
      ((Finset.aemeasurable_fun_sum F fun j _ ↦
        ((stronglyMeasurable_sliceDiff α m j hf₀_sm).comp_measurable
          (measurable_id.prodMk measurable_const)).norm.aemeasurable.pow_const 2).pow_const
            (1 / 2 : ℝ)).aestronglyMeasurable
    simpa only [eNorm_rpow_half_sum_sq_aux] using lintegral_rpow_le_of_eLpNorm_le hp0 hsm_G1 hsm_sl
      (hC1D F (fun u ↦ f₀ (eM.symm (u, x'))) hsm_sl :
        eLpNorm (fun xm : ℝ ↦ (∑ j ∈ F, ‖sliceDiff α m j f₀ xm x'‖ ^ 2) ^ (1 / 2 : ℝ)) _ _ ≤ _)
  have hint_le : ∫⁻ x : Fin (d + 1) → ℝ,
        ((∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p ≤
      ((Cprod * C1D : ℝ≥0) : ℝ≥0∞) ^ p * ∫⁻ x : Fin (d + 1) → ℝ, ‖f₀ x‖ₑ ^ p :=
    calc ∫⁻ x, ((∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p
        = ∫⁻ xm : ℝ, ∫⁻ x' : Fin d → ℝ,
            ((∑ j ∈ F, ‖prodGaussianConv (sliceScale α j m) (sliceDiff α m j f₀ xm) x'‖ₑ ^
              (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p := hstep1
      _ ≤ ∫⁻ xm : ℝ, (Cprod : ℝ≥0∞) ^ p * ∫⁻ x' : Fin d → ℝ,
            ((∑ j ∈ F, ‖sliceDiff α m j f₀ xm x'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p :=
          lintegral_mono hstep2
      _ = (Cprod : ℝ≥0∞) ^ p * ∫⁻ x' : Fin d → ℝ,
            ∫⁻ xm : ℝ, ((∑ j ∈ F, ‖sliceDiff α m j f₀ xm x'‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top)]
          congr 1; exact lintegral_lintegral_swap hmeas_mid.aemeasurable
      _ ≤ (Cprod : ℝ≥0∞) ^ p * ∫⁻ x' : Fin d → ℝ,
            (C1D : ℝ≥0∞) ^ p * ∫⁻ xm : ℝ, ‖f₀ (eM.symm (xm, x'))‖ₑ ^ p :=
          mul_le_mul_of_nonneg_left (lintegral_mono hstep3) zero_le
      _ = ((Cprod * C1D : ℝ≥0) : ℝ≥0∞) ^ p * ∫⁻ x : Fin (d + 1) → ℝ, ‖f₀ x‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top),
            ← mul_assoc, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          congr 1
          rw [← hmpM.symm.lintegral_comp_emb eM.symm.measurableEmbedding, Measure.volume_eq_prod,
            lintegral_prod_symm (f := fun z : ℝ × (Fin d → ℝ) ↦ ‖f₀ (eM.symm z)‖ₑ ^ p)
              ((hf₀_sm.eNorm.pow_const p).comp eM.symm.measurable).aemeasurable]
  calc (∫⁻ x, ((∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p) ^ (1 / p)
      ≤ (((Cprod * C1D : ℝ≥0) : ℝ≥0∞) ^ p * ∫⁻ x, ‖f₀ x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = ((Cprod * C1D : ℝ≥0) : ℝ≥0∞) * (∫⁻ x, ‖f₀ x‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **Anisotropic Littlewood–Paley square-function bound** on $\mathbb{R}^d$ ($1 < p < \infty$):
for any positive scaling exponents $\alpha : \mathrm{Fin}\,d \to (0, \infty)$ and any $p > 1$,
there exists $C \ge 0$ independent of the finite scale set $F \subset \mathbb{Z}$ and of $f$
such that $\|(\sum_{j \in F} |P_j f|^2)^{1/2}\|_{L^p} \le C \|f\|_{L^p}$. -/
theorem exists_eLpNorm_anisotropicLPSquare_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, 0 < α i) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : EuclideanSpace ℝ (Fin d) → ℂ),
      AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦ (∑ j ∈ F, ‖anisotropicLP α j f x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  cases d with
  | zero =>
    refine ⟨1, fun F f _ ↦ ?_⟩
    have hzero : ∀ (j : ℤ) (x : EuclideanSpace ℝ (Fin 0)), anisotropicLP α j f x = 0 := fun _ _ ↦ by
      simp [anisotropicLP_apply, anisotropicGaussianConv_apply, anisotropicGaussian_def]
    rw [show (fun x : EuclideanSpace ℝ (Fin 0) ↦
        (∑ j ∈ F, ‖anisotropicLP α j f x‖ ^ 2) ^ (1 / 2 : ℝ)) = 0 from funext fun _ ↦ by
      simp_rw [hzero]; simp, eLpNorm_zero]
    exact zero_le
  | succ d' =>
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    obtain ⟨Cprod, hCprod⟩ := exists_eLpNorm_sq_prodGaussianConv_le d' hp
    choose C1D hC1D using fun m : Fin (d' + 1) ↦
      exists_eLpNorm_gaussianDiffSquare1D_le (Real.one_lt_rpow one_lt_two (hα m)) hp
    let Ctot : ℝ≥0 := max (∑ m : Fin (d' + 1), Cprod * C1D m) 1
    refine ⟨Ctot, fun F f hf ↦ ?_⟩
    by_cases htop : eLpNorm f (ENNReal.ofReal p) volume = ∞
    · rw [htop, ENNReal.mul_top
        (by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right _ (1 : ℝ≥0))).ne')]
      exact le_top
    let eTo := (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)).symm
    have hmpTo := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d' + 1))
    let f₀ : (Fin (d' + 1) → ℝ) → ℂ := (hf.comp_measurePreserving hmpTo.symm).mk (f ∘ eTo.symm)
    have hf₀_sm := (hf.comp_measurePreserving hmpTo.symm).stronglyMeasurable_mk
    have hf₀_ae := (hf.comp_measurePreserving hmpTo.symm).ae_eq_mk
    have hf₀_mem : MemLp f₀ (ENNReal.ofReal p) volume := by
      have hf_mem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr htop
      exact (hf_mem.comp_measurePreserving hmpTo.symm).ae_eq hf₀_ae
    have hsm_lhs_pi : AEStronglyMeasurable (fun x : Fin (d' + 1) → ℝ ↦
        (∑ j ∈ F, ‖∑ m : Fin (d' + 1), sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ)) volume :=
      ((Finset.aemeasurable_fun_sum F fun j _ ↦
        ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
          (stronglyMeasurable_sliceTerm α m j hf₀_sm).aestronglyMeasurable).norm.aemeasurable
            |>.pow_const 2)).pow_const (1 / 2 : ℝ)).aestronglyMeasurable
    have hpi_bd : eLpNorm (fun x : Fin (d' + 1) → ℝ ↦
          (∑ j ∈ F, ‖∑ m : Fin (d' + 1), sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume ≤
        (Ctot : ℝ≥0∞) * eLpNorm f₀ (ENNReal.ofReal p) volume :=
      calc eLpNorm (fun x : Fin (d' + 1) → ℝ ↦
              (∑ j ∈ F, ‖∑ m : Fin (d' + 1), sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ))
              (ENNReal.ofReal p) volume
          ≤ eLpNorm (fun x : Fin (d' + 1) → ℝ ↦
              ∑ m : Fin (d' + 1), (∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ))
              (ENNReal.ofReal p) volume :=
            eLpNorm_mono_real hsm_lhs_pi fun x ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
              exact rpow_half_sum_sq_sum_le F Finset.univ fun m j ↦ sliceTerm α m j f₀ x
        _ ≤ ∑ m : Fin (d' + 1), eLpNorm
              (fun x : Fin (d' + 1) → ℝ ↦ (∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ))
              (ENNReal.ofReal p) volume := by
            rw [show (fun x : Fin (d' + 1) → ℝ ↦
                ∑ m : Fin (d' + 1), (∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ)) =
                ∑ m : Fin (d' + 1), fun x ↦ (∑ j ∈ F, ‖sliceTerm α m j f₀ x‖ ^ 2) ^ (1 / 2 : ℝ) by
              ext; simp]
            exact eLpNorm_sum_le hp1
        _ ≤ ∑ m : Fin (d' + 1), ((Cprod * C1D m : ℝ≥0) : ℝ≥0∞) *
              eLpNorm f₀ (ENNReal.ofReal p) volume :=
            Finset.sum_le_sum fun m _ ↦
              eLpNorm_sq_sliceTerm_le α m hp hCprod (hC1D m) F hf₀_sm
        _ = ((∑ m : Fin (d' + 1), Cprod * C1D m : ℝ≥0) : ℝ≥0∞) *
              eLpNorm f₀ (ENNReal.ofReal p) volume := by
            rw [← Finset.sum_mul]; push_cast; rfl
        _ ≤ (Ctot : ℝ≥0∞) * eLpNorm f₀ (ENNReal.ofReal p) volume :=
            mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le
    rw [show (fun x ↦ (∑ j ∈ F, ‖anisotropicLP α j f x‖ ^ 2) ^ (1 / 2 : ℝ)) =
          (fun y : Fin (d' + 1) → ℝ ↦
            (∑ j ∈ F, ‖∑ m : Fin (d' + 1), sliceTerm α m j f₀ y‖ ^ 2) ^ (1 / 2 : ℝ)) ∘ eTo from
        funext fun x ↦ by
          simp_rw [Function.comp_apply, anisotropicLP_eq_sum_sliceTerm α hp hf₀_ae hf₀_mem]; rfl,
      eLpNorm_comp_measurePreserving hsm_lhs_pi hmpTo]
    refine hpi_bd.trans_eq ?_
    congr 1; rw [← eLpNorm_congr_ae hf₀_ae, eLpNorm_comp_measurePreserving hf hmpTo.symm]

end AnisotropicSquare

end PaperLib.MeasureTheory

end
