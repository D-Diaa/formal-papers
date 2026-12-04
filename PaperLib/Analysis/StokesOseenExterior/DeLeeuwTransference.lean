module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Fourier.L2Multiplier

import PaperLib.Analysis.StokesOseenExterior.KyedMarcinkiewicz
import PaperLib.Analysis.StokesOseenExterior.TorusTrigPoly
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gaussian-Windowed Fatou de Leeuw Transference on $\mathbb{T}_T \times \mathbb{R}^d$

This module proves $d$-dimensional, period-$T$ Gaussian-windowed Fatou de Leeuw transference from
Euclidean space $\mathbb{R}^{d + 1}$ to the cylinder $\mathbb{T}_T \times \mathbb{R}^d$ (with
normalized Haar probability measure on $\mathbb{T}_T = \mathbb{R} / T\mathbb{Z}$ and Lebesgue
measure on $\mathbb{R}^d$) on finite trigonometric-Schwartz polynomials, under standard Lean
axioms, and specializes the transference estimate to $(d + 1)$-dimensional Marcinkiewicz
multipliers.

## Main definitions

* `PaperLib.Analysis.Fourier.torusTrigPolyEval`: evaluation of a finite trigonometric-Schwartz
  polynomial $(t, x) \mapsto \sum_{k \in I} e_k(t)\,\varphi_k(x)$ on
  $\mathbb{T}_T \times \mathbb{R}^d$.
* `PaperLib.Analysis.Fourier.torusTrigPolyMultiplier`: action of a symbol
  $M : \mathbb{R}^{d + 1} \to \mathbb{C}$ on a finite trigonometric-Schwartz polynomial via the
  frequency slices $\xi \mapsto M(k / T, \xi)$.
* `PaperLib.Analysis.Fourier.gaussWindowTrigPoly`: Gaussian-windowed lift
  $z \mapsto e^{-\pi \varepsilon z_0^2}\,P_{T, I, \varphi}([z_0], z')$ to $\mathbb{R}^{d + 1}$.

## Main results

* `PaperLib.Analysis.Fourier.lintegral_gaussWindowTrigPoly_le`: $L^q$ Gaussian-window
  periodization bound relating the lifted integral on $\mathbb{R}^{d + 1}$ to the cylinder
  integral on $\mathbb{T}_T \times \mathbb{R}^d$ with factor $1 + 2 T \delta$.
* `PaperLib.Analysis.Fourier.fourier_gaussWindowTrigPoly`: exact Euclidean Fourier transform of
  `gaussWindowTrigPoly`.
* `PaperLib.Analysis.Fourier.lpNorm_torusTrigPolyMultiplier_le`: Gaussian-windowed Fatou de Leeuw
  transference of a continuous, bounded $L^q(\mathbb{R}^{d + 1})$ Fourier multiplier to
  $L^q(\mathbb{T}_T \times \mathbb{R}^d)$ with the exact Euclidean operator norm bound $C$.
* `PaperLib.Analysis.Fourier.exists_deLeeuw_torusSpace_bound`: transference bound for continuous,
  bounded $(d + 1)$-dimensional Marcinkiewicz (zero-order Lizorkin) multipliers on
  $\mathbb{T}_T \times \mathbb{R}^d$.

## References

* K. de Leeuw, *On $L_p$ multipliers*, Ann. of Math. **81** (1965), no. 2, 364--379,
  DOI `10.2307/1970621`.
* A. Kleppner, *Multipliers on Abelian groups*, Math. Ann. **158** (1965), no. 1, 11--34,
  DOI `10.1007/bf01370393`.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics, vol. 250,
  Springer, New York, 2014, DOI `10.1007/978-1-4939-1230-8`.
-/

noncomputable section

namespace PaperLib.Analysis.Fourier

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology ComplexInnerProductSpace

section DeLeeuwTransference

private def spaceTimeLI (d : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp p).2.ofLp)
  invFun z := WithLp.toLp 2 (z 0, WithLp.toLp 2 (Fin.tail z.ofLp))
  map_add' p q := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  map_smul' r p := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  left_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · ext j; rfl
  right_inv z := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  norm_map' p := by
    have hsq :
        ‖(WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp p).2.ofLp) :
          EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      rfl
    change ‖(WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp p).2.ofLp) :
      EuclideanSpace ℝ (Fin (d + 1)))‖ = ‖p‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (WithLp.ofLp p).2.ofLp) :
      EuclideanSpace ℝ (Fin (d + 1))), norm_nonneg p]

private def spaceTimeCLE (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm.trans
    (spaceTimeLI d).toContinuousLinearEquiv

private lemma continuous_spaceTimeCons (d : ℕ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))) :=
  (spaceTimeCLE d).continuous

private lemma continuous_tail (d : ℕ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (WithLp.toLp 2 (Fin.tail z.ofLp) : EuclideanSpace ℝ (Fin d))) :=
  continuous_snd.comp (spaceTimeCLE d).symm.continuous

private lemma measurableEmbedding_spaceTimeCons (d : ℕ) :
    MeasurableEmbedding (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))) :=
  (spaceTimeCLE d).toHomeomorph.measurableEmbedding

private lemma volume_preserving_spaceTimeCons (d : ℕ) :
    MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) : EuclideanSpace ℝ (Fin (d + 1))))
      (volume.prod volume) volume :=
  (spaceTimeLI d).measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin d)))

private lemma inner_spaceTimeCons {d : ℕ} (t η : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (WithLp.toLp 2 (Fin.cons t x.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))
        (WithLp.toLp 2 (Fin.cons η ξ.ofLp) : EuclideanSpace ℝ (Fin (d + 1))) =
      t * η + inner ℝ x ξ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply, conj_trivial]
  ring

private lemma coe_int_mul_add_addCircle (T : ℝ) (m : ℤ) (τ : ℝ) :
    (((m : ℝ) * T + τ : ℝ) : AddCircle T) = (τ : AddCircle T) := by
  rw [AddCircle.coe_add]
  have hm : (((m : ℝ) * T : ℝ) : AddCircle T) = 0 := by
    rw [show (m : ℝ) * T = m • T by simp, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [hm, zero_add]

private lemma iUnion_Ioc_mul_period {T : ℝ} (hT : 0 < T) :
    (⋃ m : ℤ, Set.Ioc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Set.mem_Ioc]
  refine ⟨⌈t / T⌉ - 1, ?_, ?_⟩
  · push_cast
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (t / T)) hT
    rw [add_mul, one_mul, div_mul_cancel₀ _ hT.ne'] at h1
    linarith
  · push_cast
    have h1 := mul_le_mul_of_nonneg_right (Int.le_ceil (t / T)) hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at h1
    linarith

private lemma pairwise_disjoint_Ioc_mul_period {T : ℝ} (hT : 0 ≤ T) :
    Pairwise (Function.onFun Disjoint fun m : ℤ ↦ Set.Ioc ((m : ℝ) * T) (((m : ℝ) + 1) * T)) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro t htm htn
  have hle : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
  have hmul : ((m : ℝ) + 1) * T ≤ (n : ℝ) * T := mul_le_mul_of_nonneg_right hle hT
  linarith [htm.2, htn.1]

private lemma lintegral_floor_shift_eq {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (G : ℝ → ℝ≥0∞) :
    ∫⁻ s : ℝ, (∫⁻ τ in Set.Ioc (0 : ℝ) T, G ((⌊s / (δ * T)⌋ : ℤ) * T + τ)) =
      ENNReal.ofReal (δ * T) * ∫⁻ t : ℝ, G t := by
  have hδT : 0 < δ * T := mul_pos hδ hT
  let S : ℤ → Set ℝ := fun m ↦ Set.Ico (δ * T * (m : ℝ)) (δ * T * ((m : ℝ) + 1))
  have hS_meas : ∀ m : ℤ, MeasurableSet (S m) := fun _ ↦ measurableSet_Ico
  have hS_cover : (⋃ m : ℤ, S m) = Set.univ := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_Ico]
    exact ⟨⌊s / (δ * T)⌋, (le_div_iff₀' hδT).1 (Int.floor_le _),
      (div_lt_iff₀' hδT).1 (Int.lt_floor_add_one _)⟩
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro s hsm hsn
    have hle : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have hmul : δ * T * ((m : ℝ) + 1) ≤ δ * T * (n : ℝ) := mul_le_mul_of_nonneg_left hle hδT.le
    linarith [hsm.2, hsn.1]
  have hfloor : ∀ (m : ℤ) {s : ℝ}, s ∈ S m → ⌊s / (δ * T)⌋ = m := fun m s hs ↦
    Int.floor_eq_iff.2 ⟨(le_div_iff₀' hδT).2 hs.1, (div_lt_iff₀' hδT).2 hs.2⟩
  let R : ℤ → Set ℝ := fun m ↦ Set.Ioc ((m : ℝ) * T) (((m : ℝ) + 1) * T)
  have hR_meas : ∀ m : ℤ, MeasurableSet (R m) := fun _ ↦ measurableSet_Ioc
  have hshift : ∀ m : ℤ,
      (∫⁻ τ in Set.Ioc (0 : ℝ) T, G ((m : ℝ) * T + τ)) = ∫⁻ t in R m, G t := fun m ↦ by
    have hpre : (fun τ : ℝ ↦ (m : ℝ) * T + τ) ⁻¹' R m = Set.Ioc (0 : ℝ) T := by
      ext τ; simp only [Set.mem_preimage, R, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hpre]
    exact (measurePreserving_add_left volume ((m : ℝ) * T)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft ((m : ℝ) * T)) G (R m)
  rw [← setLIntegral_univ, ← hS_cover, lintegral_iUnion hS_meas hS_disj]
  have hterm : ∀ m : ℤ,
      (∫⁻ s in S m, ∫⁻ τ in Set.Ioc (0 : ℝ) T, G ((⌊s / (δ * T)⌋ : ℤ) * T + τ)) =
        ENNReal.ofReal (δ * T) * ∫⁻ t in R m, G t := fun m ↦ by
    have hcongr :
        (∫⁻ s in S m, ∫⁻ τ in Set.Ioc (0 : ℝ) T, G ((⌊s / (δ * T)⌋ : ℤ) * T + τ)) =
          ∫⁻ _s in S m, ∫⁻ τ in Set.Ioc (0 : ℝ) T, G ((m : ℝ) * T + τ) :=
      setLIntegral_congr_fun (hS_meas m) fun s hs ↦ by rw [hfloor m hs]
    rw [hcongr, setLIntegral_const, Real.volume_Ico,
      show δ * T * ((m : ℝ) + 1) - δ * T * (m : ℝ) = δ * T by ring, mul_comm, hshift m]
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [← lintegral_iUnion hR_meas (pairwise_disjoint_Ioc_mul_period hT.le),
    iUnion_Ioc_mul_period hT, setLIntegral_univ]

private lemma tsum_gaussian_shift_le {a τ : ℝ} (ha : 0 < a) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∑' m : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * a * ((m : ℝ) + τ) ^ 2))) ≤
      ENNReal.ofReal ((Real.sqrt a)⁻¹ + 2) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-Real.pi * a * u ^ 2)
  let f : ℤ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (g ((m : ℝ) + τ))
  have hg_le_one : ∀ u : ℝ, ENNReal.ofReal (g u) ≤ 1 := fun u ↦ by
    rw [← ENNReal.ofReal_one]
    have hneg : -Real.pi * a * u ^ 2 ≤ 0 := by
      have h1 : 0 ≤ Real.pi * a * u ^ 2 := by positivity
      linarith
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 hneg)
  have hsplit : ∑' m : ℤ, f m =
      (f 0 + f (-1)) +
        ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ)))) := by
    have h1 : ∑' m : ℤ, f m =
        (∑' n : ℕ, f (n : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
      simpa using tsum_of_nat_of_neg_add_one (f := f) CompleteLattice.summable
        CompleteLattice.summable
    rw [h1,
      tsum_eq_zero_add' (f := fun n : ℕ ↦ f (n : ℤ)) CompleteLattice.summable,
      tsum_eq_zero_add' (f := fun n : ℕ ↦ f (-((n + 1 : ℕ) : ℤ))) CompleteLattice.summable]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_add]
    have hshift2 : ∀ n : ℕ, -(((n : ℤ) + 1 + 1)) = -((n + 2 : ℕ) : ℤ) :=
      fun n ↦ by push_cast; ring
    simp_rw [hshift2]
    ac_rfl
  have hpos_sum : (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t) := by
    let P : ℕ → Set ℝ := fun n ↦ Set.Ioc (n : ℝ) ((n : ℝ) + 1)
    have hP_meas : ∀ n : ℕ, MeasurableSet (P n) := fun _ ↦ measurableSet_Ioc
    have hP_disj : Pairwise (Function.onFun Disjoint P) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro t hti htj
      have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hti.2, htj.1]
    have hP_cover : (⋃ n : ℕ, P n) = Set.Ioi (0 : ℝ) := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_Ioi, P, Set.mem_Ioc]
      refine ⟨fun ⟨n, h1, _⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n], fun ht ↦ ?_⟩
      have hnn : 0 ≤ ⌈t⌉ - 1 := by have := Int.one_le_ceil_iff.2 ht; omega
      have hcast : ((⌈t⌉ - 1).toNat : ℝ) = (⌈t⌉ : ℝ) - 1 := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      refine ⟨(⌈t⌉ - 1).toNat, ?_, ?_⟩ <;> rw [hcast] <;>
        linarith [Int.ceil_lt_add_one t, Int.le_ceil t]
    rw [← hP_cover, lintegral_iUnion hP_meas hP_disj]
    refine tsum_le_tsum fun n ↦ ?_
    have hle : ∀ t ∈ P n, f ((n + 1 : ℕ) : ℤ) ≤ ENNReal.ofReal (g t) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht.1.le
      have hsq : t ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + τ) ^ 2 := by
        have h1 : t ≤ ((n + 1 : ℕ) : ℝ) + τ := by push_cast; linarith [ht.2]
        nlinarith
      have hpa : 0 ≤ Real.pi * a := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hpa
      have hcast : (((n + 1 : ℕ) : ℤ) : ℝ) + τ = ((n + 1 : ℕ) : ℝ) + τ := by push_cast; ring
      rw [hcast]; linarith
    calc f ((n + 1 : ℕ) : ℤ)
        = ∫⁻ _t in P n, f ((n + 1 : ℕ) : ℤ) := by
            rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one,
              mul_one]
      _ ≤ ∫⁻ t in P n, ENNReal.ofReal (g t) :=
          setLIntegral_mono_ae' (hP_meas n) (Eventually.of_forall hle)
  have hneg_sum : (∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ))) ≤
      ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (g t) := by
    let Q : ℕ → Set ℝ := fun n ↦ Set.Ioc (-((n : ℝ) + 1)) (-(n : ℝ))
    have hQ_meas : ∀ n : ℕ, MeasurableSet (Q n) := fun _ ↦ measurableSet_Ioc
    have hQ_disj : Pairwise (Function.onFun Disjoint Q) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro t hti htj
      have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hti.1, htj.2]
    have hQ_cover : (⋃ n : ℕ, Q n) = Set.Iic (0 : ℝ) := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_Iic, Q, Set.mem_Ioc]
      refine ⟨fun ⟨n, _, h2⟩ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n], fun ht ↦ ?_⟩
      have hcast : (⌊-t⌋.toNat : ℝ) = (⌊-t⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 (by linarith))
      refine ⟨⌊-t⌋.toNat, ?_, ?_⟩ <;> rw [hcast] <;>
        linarith [Int.lt_floor_add_one (-t), Int.floor_le (-t)]
    rw [← hQ_cover, lintegral_iUnion hQ_meas hQ_disj]
    refine tsum_le_tsum fun n ↦ ?_
    have hle : ∀ t ∈ Q n, f (-((n + 2 : ℕ) : ℤ)) ≤ ENNReal.ofReal (g t) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have ht0 : t ≤ 0 := le_trans ht.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h1 : (-((n + 2 : ℕ) : ℝ) + τ) ≤ t := by push_cast; linarith [ht.1]
      have hsq : t ^ 2 ≤ (-((n + 2 : ℕ) : ℝ) + τ) ^ 2 := by nlinarith
      have hpa : 0 ≤ Real.pi * a := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hpa
      have hcast : (((-((n + 2 : ℕ) : ℤ) : ℤ) : ℝ) + τ) = -((n + 2 : ℕ) : ℝ) + τ := by
        push_cast; ring
      rw [hcast]; linarith
    calc f (-((n + 2 : ℕ) : ℤ))
        = ∫⁻ _t in Q n, f (-((n + 2 : ℕ) : ℤ)) := by
            rw [setLIntegral_const, Real.volume_Ioc,
              show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ t in Q n, ENNReal.ofReal (g t) :=
          setLIntegral_mono_ae' (hQ_meas n) (Eventually.of_forall hle)
  have hgauss : ∫⁻ t : ℝ, ENNReal.ofReal (g t) = ENNReal.ofReal (Real.sqrt a)⁻¹ := by
    have hint : Integrable g volume := by
      have : g = fun t : ℝ ↦ Real.exp (-(Real.pi * a) * t ^ 2) :=
        funext fun t ↦ by simp only [g]; congr 1; ring
      rw [this]; exact integrable_exp_neg_mul_sq (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t ↦ (Real.exp_pos _).le)]
    congr 1
    have : ∫ t : ℝ, g t = ∫ t : ℝ, Real.exp (-(Real.pi * a) * t ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [g]; congr 1; ring)
    rw [this, integral_gaussian (Real.pi * a),
      div_mul_eq_div_div, div_self Real.pi_ne_zero, one_div, Real.sqrt_inv]
  have hsum_int : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) +
      (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (g t)) =
        ENNReal.ofReal (Real.sqrt a)⁻¹ := by
    rw [← lintegral_union measurableSet_Iic (Set.disjoint_left.2 fun t h1 h2 ↦ not_lt.2 h2 h1),
      Set.Ioi_union_Iic, setLIntegral_univ, hgauss]
  rw [hsplit]
  calc (f 0 + f (-1)) +
        ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 2 : ℕ) : ℤ))))
      ≤ (1 + 1) + ((∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) +
          (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (g t))) :=
        add_le_add (add_le_add (hg_le_one _) (hg_le_one _)) (add_le_add hpos_sum hneg_sum)
    _ = (1 + 1) + ENNReal.ofReal (Real.sqrt a)⁻¹ := by rw [hsum_int]
    _ = ENNReal.ofReal ((Real.sqrt a)⁻¹ + 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), add_comm,
          show (2 : ℝ) = 1 + 1 by norm_num, ENNReal.ofReal_add zero_le_one zero_le_one,
          ENNReal.ofReal_one]

private lemma lintegral_gaussian_mul_periodic_le {T δ : ℝ} [Fact (0 < T)] (hδ : 0 < δ)
    {F : AddCircle T → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal δ *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * t ^ 2)) *
          F (t : AddCircle T) ≤
      ENNReal.ofReal (1 + 2 * T * δ) *
        ∫⁻ τ : AddCircle T, F τ ∂(@AddCircle.haarAddCircle T _) := by
  have hT : 0 < T := Fact.out
  let R : ℤ → Set ℝ := fun m ↦ Set.Ioc ((m : ℝ) * T) (((m : ℝ) + 1) * T)
  have hR_meas : ∀ m : ℤ, MeasurableSet (R m) := fun _ ↦ measurableSet_Ioc
  have hshift : ∀ m : ℤ,
      (∫⁻ t in R m, ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * t ^ 2)) *
          F (t : AddCircle T)) =
        ∫⁻ τ in Set.Ioc (0 : ℝ) T,
          ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * ((m : ℝ) * T + τ) ^ 2)) *
            F (τ : AddCircle T) := fun m ↦ by
    have hpre : (fun τ : ℝ ↦ (m : ℝ) * T + τ) ⁻¹' R m = Set.Ioc (0 : ℝ) T := by
      ext τ; simp only [Set.mem_preimage, R, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp := (measurePreserving_add_left volume ((m : ℝ) * T)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft ((m : ℝ) * T))
      (fun t ↦ ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * t ^ 2)) * F (t : AddCircle T))
      (R m)
    rw [hpre] at hmp
    rw [← hmp]
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    rw [coe_int_mul_add_addCircle]
  have hF_meas_R : Measurable fun τ : ℝ ↦ F (τ : AddCircle T) := hF.comp AddCircle.measurable_mk'
  have hterm_meas : ∀ m : ℤ, Measurable fun τ : ℝ ↦
      ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * ((m : ℝ) * T + τ) ^ 2)) *
        F (τ : AddCircle T) := fun m ↦
    ((Real.continuous_exp.comp
      (continuous_const.mul
        ((continuous_const.add continuous_id).pow 2))).measurable.ennreal_ofReal).mul
      hF_meas_R
  have hsum_eq :
      (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * t ^ 2)) *
          F (t : AddCircle T)) =
        ∫⁻ τ in Set.Ioc (0 : ℝ) T,
          (∑' m : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * ((m : ℝ) * T + τ) ^ 2))) *
            F (τ : AddCircle T) := by
    rw [← setLIntegral_univ, ← iUnion_Ioc_mul_period hT,
      lintegral_iUnion hR_meas (pairwise_disjoint_Ioc_mul_period hT.le)]
    simp_rw [hshift, ← lintegral_tsum fun m ↦ (hterm_meas m).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    rw [ENNReal.tsum_mul_right]
  have hbound_Ioc :
      (∫⁻ τ in Set.Ioc (0 : ℝ) T,
          (∑' m : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * ((m : ℝ) * T + τ) ^ 2))) *
            F (τ : AddCircle T)) ≤
        ENNReal.ofReal ((δ * T)⁻¹ + 2) * ENNReal.ofReal T *
          ∫⁻ τ : AddCircle T, F τ ∂(@AddCircle.haarAddCircle T _) := by
    have hpt : ∀ τ ∈ Set.Ioc (0 : ℝ) T,
        (∑' m : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * ((m : ℝ) * T + τ) ^ 2))) *
            F (τ : AddCircle T) ≤
          ENNReal.ofReal ((δ * T)⁻¹ + 2) * F (τ : AddCircle T) := fun τ hτ ↦ by
      have hts := tsum_gaussian_shift_le (a := (δ * T) ^ 2)
        (sq_pos_of_pos (mul_pos hδ hT)) (div_nonneg hτ.1.le hT.le) ((div_le_one hT).2 hτ.2)
      rw [Real.sqrt_sq (mul_pos hδ hT).le] at hts
      have heq : (fun m : ℤ ↦
            ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * ((m : ℝ) * T + τ) ^ 2))) =
          fun m : ℤ ↦
            ENNReal.ofReal (Real.exp (-Real.pi * (δ * T) ^ 2 * ((m : ℝ) + τ / T) ^ 2)) := by
        ext m; congr 2; field_simp [hT.ne']
      rw [heq]; gcongr
    calc _ ≤ ∫⁻ τ in Set.Ioc (0 : ℝ) T,
              ENNReal.ofReal ((δ * T)⁻¹ + 2) * F (τ : AddCircle T) :=
            setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hpt)
      _ = ENNReal.ofReal ((δ * T)⁻¹ + 2) *
            ∫⁻ τ in Set.Ioc (0 : ℝ) T, F (τ : AddCircle T) :=
            lintegral_const_mul _ hF_meas_R
      _ = ENNReal.ofReal ((δ * T)⁻¹ + 2) * ENNReal.ofReal T *
            ∫⁻ τ : AddCircle T, F τ ∂(@AddCircle.haarAddCircle T _) := by
            have hper := AddCircle.lintegral_preimage (T := T) 0 F
            rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure] at hper
            rw [hper, smul_eq_mul, mul_assoc]
  rw [hsum_eq]
  calc ENNReal.ofReal δ * _
      ≤ ENNReal.ofReal δ * (ENNReal.ofReal ((δ * T)⁻¹ + 2) * ENNReal.ofReal T *
          ∫⁻ τ : AddCircle T, F τ ∂(@AddCircle.haarAddCircle T _)) := by gcongr
    _ = ENNReal.ofReal (1 + 2 * T * δ) *
          ∫⁻ τ : AddCircle T, F τ ∂(@AddCircle.haarAddCircle T _) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hδ.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp [hδ.ne', hT.ne']

/-- Evaluation of a finite trigonometric-Schwartz polynomial on $\mathbb{T}_T \times \mathbb{R}^d$:
$(t, x) \mapsto \sum_{k \in I} e_k(t)\,\varphi_k(x)$. -/
@[expose] public def torusTrigPolyEval {d : ℕ} (T : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ I, (fourier k p.1 : ℂ) * φ k p.2

/-- Action of a $(d + 1)$-dimensional Euclidean Fourier multiplier symbol $M$ on a finite
trigonometric-Schwartz polynomial on $\mathbb{T}_T \times \mathbb{R}^d$ via the frequency slices
$\xi \mapsto M(k / T, \xi)$. -/
@[expose] public def torusTrigPolyMultiplier {d : ℕ} (T : ℝ)
    (M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ I, (fourier k p.1 : ℂ) *
    𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) * 𝓕 (φ k) ξ) p.2

/-- Gaussian-windowed lift of a finite trigonometric-Schwartz polynomial from
$\mathbb{T}_T \times \mathbb{R}^d$ to $\mathbb{R}^{d + 1}$. -/
@[expose] public def gaussWindowTrigPoly {d : ℕ} (T ε : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℂ :=
  (Real.exp (-Real.pi * ε * z 0 ^ 2) : ℂ) *
    torusTrigPolyEval T I φ ((z 0 : AddCircle T), WithLp.toLp 2 (Fin.tail z))

private lemma gaussWindowTrigPoly_cons {d : ℕ} (T ε : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussWindowTrigPoly T ε I φ (WithLp.toLp 2 (Fin.cons t x.ofLp)) =
      (Real.exp (-Real.pi * ε * t ^ 2) : ℂ) *
        torusTrigPolyEval T I φ ((t : AddCircle T), x) := by
  have h0 : (WithLp.toLp 2 (Fin.cons t x.ofLp) : EuclideanSpace ℝ (Fin (d + 1))) 0 = t := rfl
  have htail :
      (WithLp.toLp 2
          (Fin.tail (WithLp.toLp 2 (Fin.cons t x.ofLp) : EuclideanSpace ℝ (Fin (d + 1))).ofLp) :
        EuclideanSpace ℝ (Fin d)) = x := by
    ext j; rfl
  rw [gaussWindowTrigPoly, h0, htail]

private lemma continuous_torusTrigPolyEval {d : ℕ} (T : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Continuous (torusTrigPolyEval T I φ) :=
  continuous_finsetSum I fun k _ ↦
    ((fourier k).continuous.comp continuous_fst).mul ((φ k).continuous.comp continuous_snd)

private lemma memLp_torusTrigPolyEval {d : ℕ} {T : ℝ} [Fact (0 < T)] {q : ℝ} (hq : 1 ≤ q)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (torusTrigPolyEval T I φ) (ENNReal.ofReal q)
      ((@AddCircle.haarAddCircle T _).prod volume) := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hm_eval : Measurable fun p ↦ ‖torusTrigPolyEval T I φ p‖ₑ ^ q :=
    (continuous_torusTrigPolyEval T I φ).measurable.eNorm.pow_const q
  rw [memLp_iff,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (continuous_torusTrigPolyEval T I φ).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le, MeasureTheory.lintegral_prod _ hm_eval.aemeasurable]
  let S : ℝ≥0∞ := ∑ k ∈ I, eLpNorm (φ k : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume
  have hslice_le : ∀ t : AddCircle T,
      (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖torusTrigPolyEval T I φ (t, x)‖ₑ ^ q) ≤ S ^ q := by
    intro t
    have hcont_t : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ torusTrigPolyEval T I φ (t, x) :=
      (continuous_torusTrigPolyEval T I φ).comp (continuous_const.prodMk continuous_id)
    have hsub : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖torusTrigPolyEval T I φ (t, x)‖ₑ ≤ ∑ k ∈ I, ‖φ k x‖ₑ := fun x ↦ by
      simp only [torusTrigPolyEval]
      calc ‖∑ k ∈ I, (fourier k t : ℂ) * φ k x‖ₑ
          ≤ ∑ k ∈ I, ‖(fourier k t : ℂ) * φ k x‖ₑ := eNorm_sum_le _ _
        _ = ∑ k ∈ I, ‖φ k x‖ₑ := Finset.sum_congr rfl fun k _ ↦ by
            rw [eNorm_mul, fourier_apply, ← ofReal_norm, Circle.norm_coe,
              ENNReal.ofReal_one, one_mul]
    have hnorm :
        eLpNorm (fun x ↦ torusTrigPolyEval T I φ (t, x)) (ENNReal.ofReal q) volume ≤ S := by
      calc eLpNorm (fun x ↦ torusTrigPolyEval T I φ (t, x)) (ENNReal.ofReal q) volume
          ≤ eLpNorm (fun x ↦ ∑ k ∈ I, ‖φ k x‖) (ENNReal.ofReal q) volume := by
            refine eLpNorm_mono_eNorm hcont_t.aestronglyMeasurable fun x ↦ ?_
            refine (hsub x).trans (le_of_eq ?_)
            rw [← ofReal_norm, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
            exact Finset.sum_congr rfl fun _ _ ↦ (ofReal_norm _).symm
        _ ≤ ∑ k ∈ I, eLpNorm (fun x ↦ ‖φ k x‖) (ENNReal.ofReal q) volume := by
            have hsum_fn :
                (fun x ↦ ∑ k ∈ I, ‖φ k x‖) =
                  ∑ k ∈ I, fun x : EuclideanSpace ℝ (Fin d) ↦ ‖φ k x‖ := by
              ext x
              exact (Finset.sum_apply x I
                (fun k (y : EuclideanSpace ℝ (Fin d)) ↦ ‖φ k y‖)).symm
            rw [hsum_fn]; exact eLpNorm_sum_le hp1
        _ = S := Finset.sum_congr rfl fun k _ ↦
            eLpNorm_norm (φ k) (φ k).continuous.aestronglyMeasurable
    have hrpow : (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖torusTrigPolyEval T I φ (t, x)‖ₑ ^ q) =
        (eLpNorm (fun x ↦ torusTrigPolyEval T I φ (t, x)) (ENNReal.ofReal q) volume) ^ q := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcont_t.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
    rw [hrpow]; exact ENNReal.rpow_le_rpow hnorm hq0.le
  have hS_lt : S < ⊤ :=
    ENNReal.sum_lt_top.2 fun k _ ↦ ((φ k).memLp (ENNReal.ofReal q) volume).eLpNorm_lt_top
  have hint_le : (∫⁻ t : AddCircle T,
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖torusTrigPolyEval T I φ (t, x)‖ₑ ^ q
      ∂volume ∂(@AddCircle.haarAddCircle T _)) ≤ S ^ q := by
    calc _ ≤ ∫⁻ _t : AddCircle T, S ^ q ∂(@AddCircle.haarAddCircle T _) :=
            lintegral_mono hslice_le
      _ = S ^ q := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.rpow_le_rpow hint_le (by positivity : (0 : ℝ) ≤ 1 / q)).trans_lt
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]; exact hS_lt)

private lemma continuous_gaussWindowTrigPoly {d : ℕ} (T ε : ℝ) (I : Finset ℤ)
    (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Continuous (gaussWindowTrigPoly T ε I φ) := by
  have h0 : Continuous fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z 0 :=
    (EuclideanSpace.proj (0 : Fin (d + 1))).continuous
  refine (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (h0.pow 2)))).mul ?_
  exact (continuous_torusTrigPolyEval T I φ).comp
    ((continuous_quotient_mk'.comp h0).prodMk (continuous_tail d))

private lemma integrable_and_memLp2_gaussWindowTrigPoly {d : ℕ} {T ε : ℝ} (hε : 0 < ε)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (gaussWindowTrigPoly T ε I φ) volume ∧
      MemLp (gaussWindowTrigPoly T ε I φ) 2 volume := by
  have hcomp_eq :
      gaussWindowTrigPoly T ε I φ ∘
          (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ∑ k ∈ I, ((Real.exp (-Real.pi * ε * p.1 ^ 2) : ℂ) *
            (fourier k (p.1 : AddCircle T) : ℂ)) * φ k p.2 := by
    ext ⟨t, x⟩
    simp only [Function.comp_apply, gaussWindowTrigPoly_cons, torusTrigPolyEval,
      Finset.mul_sum, mul_assoc]
  have hmeas_g : ∀ k : ℤ, Continuous fun t : ℝ ↦
      (Real.exp (-Real.pi * ε * t ^ 2) : ℂ) * (fourier k (t : AddCircle T) : ℂ) :=
    fun k ↦ (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).mul
      ((fourier k).continuous.comp continuous_quotient_mk')
  have hnorm_g : ∀ (k : ℤ) (t : ℝ),
      ‖(Real.exp (-Real.pi * ε * t ^ 2) : ℂ) * (fourier k (t : AddCircle T) : ℂ)‖ =
        Real.exp (-(Real.pi * ε) * t ^ 2) := fun k t ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      fourier_apply, Circle.norm_coe, mul_one]
    congr 1; ring
  have hint_g1 : ∀ k : ℤ, Integrable (fun t : ℝ ↦
      (Real.exp (-Real.pi * ε * t ^ 2) : ℂ) * (fourier k (t : AddCircle T) : ℂ)) volume :=
    fun k ↦ (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi * ε)).mono'
      (hmeas_g k).aestronglyMeasurable (Eventually.of_forall fun t ↦ le_of_eq (hnorm_g k t))
  have hmem_g2 : ∀ k : ℤ, MemLp (fun t : ℝ ↦
      (Real.exp (-Real.pi * ε * t ^ 2) : ℂ) * (fourier k (t : AddCircle T) : ℂ))
      2 volume := fun k ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hmeas_g k).aestronglyMeasurable]
    have hsq : (fun t : ℝ ↦
        ‖(Real.exp (-Real.pi * ε * t ^ 2) : ℂ) * (fourier k (t : AddCircle T) : ℂ)‖ ^ 2) =
        fun t : ℝ ↦ Real.exp (-(2 * Real.pi * ε) * t ^ 2) := by
      ext t; rw [hnorm_g, ← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]; exact integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi * ε)
  constructor
  · rw [← (volume_preserving_spaceTimeCons d).integrable_comp_emb
      (measurableEmbedding_spaceTimeCons d), hcomp_eq]
    exact integrable_finsetSum I fun k _ ↦ (hint_g1 k).mul_prod (φ k).integrable
  · rw [memLp_iff, ← eLpNorm_comp_measurePreserving
      (continuous_gaussWindowTrigPoly T ε I φ).aestronglyMeasurable
      (volume_preserving_spaceTimeCons d), ← memLp_iff, hcomp_eq]
    refine memLp_finsetSum I fun k _ ↦ ?_
    have hcont_k : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ((Real.exp (-Real.pi * ε * p.1 ^ 2) : ℂ) *
          (fourier k (p.1 : AddCircle T) : ℂ)) * φ k p.2 :=
      ((hmeas_g k).comp continuous_fst).mul ((φ k).continuous.comp continuous_snd)
    rw [memLp_two_iff_integrable_sq_norm hcont_k.aestronglyMeasurable]
    have hsq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖((Real.exp (-Real.pi * ε * p.1 ^ 2) : ℂ) *
          (fourier k (p.1 : AddCircle T) : ℂ)) * φ k p.2‖ ^ 2) =
        fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖(Real.exp (-Real.pi * ε * p.1 ^ 2) : ℂ) *
            (fourier k (p.1 : AddCircle T) : ℂ)‖ ^ 2 * ‖φ k p.2‖ ^ 2 := by
      ext p; rw [norm_mul, mul_pow]
    rw [hsq]
    have h1 := (memLp_two_iff_integrable_sq_norm (hmeas_g k).aestronglyMeasurable).1 (hmem_g2 k)
    have h2 := (memLp_two_iff_integrable_sq_norm (φ k).continuous.aestronglyMeasurable).1
      ((φ k).memLp 2 volume)
    exact h1.mul_prod h2

/-- Gaussian-windowed $L^q$ periodization bound relating the lifted integral of
`gaussWindowTrigPoly` on $\mathbb{R}^{d + 1}$ to the cylinder integral of `torusTrigPolyEval` on
$\mathbb{T}_T \times \mathbb{R}^d$. -/
public theorem lintegral_gaussWindowTrigPoly_le {d : ℕ} {T : ℝ} [Fact (0 < T)] {δ q : ℝ}
    (hδ : 0 < δ) (hq : 0 < q) (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ENNReal.ofReal δ * ∫⁻ z : EuclideanSpace ℝ (Fin (d + 1)),
        ‖gaussWindowTrigPoly T (δ ^ 2 / q) I φ z‖ₑ ^ q ≤
      ENNReal.ofReal (1 + 2 * T * δ) *
        ∫⁻ p : AddCircle T × EuclideanSpace ℝ (Fin d),
          ‖torusTrigPolyEval T I φ p‖ₑ ^ q ∂((@AddCircle.haarAddCircle T _).prod volume) := by
  have h1 :
      (∫⁻ z : EuclideanSpace ℝ (Fin (d + 1)),
          ‖gaussWindowTrigPoly T (δ ^ 2 / q) I φ z‖ₑ ^ q) =
        ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin d),
          ‖gaussWindowTrigPoly T (δ ^ 2 / q) I φ (WithLp.toLp 2 (Fin.cons p.1 p.2))‖ₑ ^ q
          ∂(volume.prod volume) := by
    rw [← (volume_preserving_spaceTimeCons d).lintegral_comp_emb
      (measurableEmbedding_spaceTimeCons d)]
  rw [h1]
  have hpt : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
      ‖gaussWindowTrigPoly T (δ ^ 2 / q) I φ (WithLp.toLp 2 (Fin.cons p.1 p.2))‖ₑ ^ q =
        ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * p.1 ^ 2)) *
          ‖torusTrigPolyEval T I φ ((p.1 : AddCircle T), p.2)‖ₑ ^ q := fun ⟨t, x⟩ ↦ by
    rw [gaussWindowTrigPoly_cons, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; field_simp
  simp_rw [hpt]
  have hmeas_prod : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * p.1 ^ 2)) *
        ‖torusTrigPolyEval T I φ ((p.1 : AddCircle T), p.2)‖ₑ ^ q :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.pow 2))).measurable.ennreal_ofReal).mul
      (((continuous_torusTrigPolyEval T I φ).comp
        ((continuous_quotient_mk'.comp continuous_fst).prodMk
          continuous_snd)).measurable.eNorm.pow_const q)
  rw [MeasureTheory.lintegral_prod _ hmeas_prod.aemeasurable]
  let F : AddCircle T → ℝ≥0∞ :=
    fun τ ↦ ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖torusTrigPolyEval T I φ (τ, x)‖ₑ ^ q
  have hF_meas : Measurable F :=
    ((continuous_torusTrigPolyEval T I φ).measurable.eNorm.pow_const q).lintegral_prod_right'
  have hinner : ∀ t : ℝ,
      (∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * t ^ 2)) *
            ‖torusTrigPolyEval T I φ ((t : AddCircle T), x)‖ₑ ^ q) =
        ENNReal.ofReal (Real.exp (-Real.pi * δ ^ 2 * t ^ 2)) * F (t : AddCircle T) :=
    fun t ↦ lintegral_const_mul _
      (((continuous_torusTrigPolyEval T I φ).comp
        (continuous_const.prodMk continuous_id)).measurable.eNorm.pow_const q)
  simp_rw [hinner]
  rw [MeasureTheory.lintegral_prod _
    ((continuous_torusTrigPolyEval T I φ).measurable.eNorm.pow_const q).aemeasurable]
  exact lintegral_gaussian_mul_periodic_le hδ hF_meas

/-- Exact Euclidean Fourier transform of `gaussWindowTrigPoly T ε I φ` on $\mathbb{R}^{d + 1}$. -/
public theorem fourier_gaussWindowTrigPoly {d : ℕ} {T : ℝ} [Fact (0 < T)] {ε : ℝ} (hε : 0 < ε)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (gaussWindowTrigPoly T ε I φ) (WithLp.toLp 2 (Fin.cons η ξ)) =
      ∑ k ∈ I,
        (((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (η - (k : ℝ) / T) ^ 2 / ε) : ℝ) : ℂ) *
          𝓕 (φ k) ξ := by
  have hT : 0 < T := Fact.out
  rw [Real.fourier_eq',
    ← (volume_preserving_spaceTimeCons d).integral_comp (measurableEmbedding_spaceTimeCons d)]
  have hexp : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
      Complex.exp (↑(-2 * Real.pi *
          inner ℝ (WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))
            (WithLp.toLp 2 (Fin.cons η ξ.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))) * Complex.I) •
          gaussWindowTrigPoly T ε I φ (WithLp.toLp 2 (Fin.cons p.1 p.2)) =
        ∑ k ∈ I,
          (Complex.exp
              (Complex.I * ((2 * Real.pi * ((k : ℝ) / T - η) : ℝ) : ℂ) * (p.1 : ℂ)) *
            Complex.exp (-((Real.pi * ε : ℝ) : ℂ) * (p.1 : ℂ) ^ 2)) *
          (Complex.exp (↑(-2 * Real.pi * inner ℝ p.2 ξ) * Complex.I) * φ k p.2) := by
    intro ⟨t, x⟩
    simp only [inner_spaceTimeCons, smul_eq_mul, gaussWindowTrigPoly_cons, torusTrigPolyEval,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourier_coe_apply, Complex.ofReal_exp]
    have hmul : Complex.exp (↑(-2 * Real.pi * (t * η + inner ℝ x ξ)) * Complex.I) *
          (Complex.exp ↑(-Real.pi * ε * t ^ 2) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑t / ↑T) * φ k x)) =
        (Complex.exp (↑(-2 * Real.pi * (t * η + inner ℝ x ξ)) * Complex.I) *
          Complex.exp ↑(-Real.pi * ε * t ^ 2) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑k * ↑t / ↑T)) * φ k x := by ring
    have hmul2 :
        (Complex.exp
            (Complex.I * ((2 * Real.pi * ((k : ℝ) / T - η) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((Real.pi * ε : ℝ) : ℂ) * (t : ℂ) ^ 2)) *
        (Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) * φ k x) =
        (Complex.exp
            (Complex.I * ((2 * Real.pi * ((k : ℝ) / T - η) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((Real.pi * ε : ℝ) : ℂ) * (t : ℂ) ^ 2) *
          Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I)) * φ k x := by ring
    rw [hmul, hmul2]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast
    have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
    field_simp [hTc]; ring
  simp_rw [hexp]
  have hint_t : ∀ k : ℤ, Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / T - η) : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-((Real.pi * ε : ℝ) : ℂ) * (t : ℂ) ^ 2)) volume := fun k ↦ by
    refine (integrable_exp_neg_mul_sq (by positivity : 0 < Real.pi * ε)).mono' ?_
      (Eventually.of_forall fun t ↦ ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.pow 2)))).aestronglyMeasurable
    · rw [norm_mul,
        show Complex.I * ((2 * Real.pi * ((k : ℝ) / T - η) : ℝ) : ℂ) * (t : ℂ) =
            ((2 * Real.pi * ((k : ℝ) / T - η) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show -((Real.pi * ε : ℝ) : ℂ) * (t : ℂ) ^ 2 =
            ((-(Real.pi * ε) * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hint_x : ∀ k : ℤ, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) * φ k x) volume := fun k ↦ by
    refine (φ k).integrable.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul
          continuous_const)).mul (φ k).continuous).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_finsetSum I fun k _ ↦ (hint_t k).mul_prod (hint_x k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_prod_mul
    (f := fun t : ℝ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / T - η) : ℝ) : ℂ) * (t : ℂ)) *
        Complex.exp (-((Real.pi * ε : ℝ) : ℂ) * (t : ℂ) ^ 2))
    (g := fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) * φ k x)]
  congr 1
  · have hb : (0 : ℝ) < (((Real.pi * ε : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
    rw [fourierIntegral_gaussian hb]
    have hdiv : ((Real.pi : ℂ) / ((Real.pi * ε : ℝ) : ℂ)) = ((ε⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_ne_zero, hε.ne']
    have hcpow : ((ε⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt ε)⁻¹ : ℝ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (inv_nonneg.2 hε.le), ← Real.sqrt_eq_rpow, Real.sqrt_inv]
    have hexp_eq :
        -(((2 * Real.pi * ((k : ℝ) / T - η) : ℝ) : ℂ)) ^ 2 / (4 * ((Real.pi * ε : ℝ) : ℂ)) =
          ((-Real.pi * (η - (k : ℝ) / T) ^ 2 / ε : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_ne_zero, hε.ne']; ring
    rw [hdiv, hcpow, hexp_eq, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  · rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul])

private lemma integrable_gaussian_shift {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    Integrable (fun η : ℝ ↦ (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (η - c) ^ 2 / ε)) volume := by
  have h1 : Integrable (fun u : ℝ ↦ Real.exp (-(Real.pi / ε) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have heq :
      (fun η : ℝ ↦ (Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (η - c) ^ 2 / ε)) =
        fun η : ℝ ↦ (Real.sqrt ε)⁻¹ * Real.exp (-(Real.pi / ε) * (η - c) ^ 2) := by
    ext η; congr 2; ring
  rw [heq]
  exact (h1.comp_sub_right c).const_mul (Real.sqrt ε)⁻¹

private lemma integrable_mul_fourier_gaussWindowTrigPoly {d : ℕ} {T ε B : ℝ} [Fact (0 < T)]
    (hε : 0 < ε) (hB : 0 ≤ B) {M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hM_cont : Continuous M)
    (hM_bd : ∀ z, ‖M z‖ ≤ B) (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun w ↦ M w * 𝓕 (gaussWindowTrigPoly T ε I φ) w) volume := by
  have hcont_F : Continuous (𝓕 (gaussWindowTrigPoly T ε I φ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (integrable_and_memLp2_gaussWindowTrigPoly hε I φ).1
  rw [← (volume_preserving_spaceTimeCons d).integrable_comp_emb
    (measurableEmbedding_spaceTimeCons d)]
  have hdom_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      B * ∑ k ∈ I, ((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (p.1 - (k : ℝ) / T) ^ 2 / ε)) *
        ‖𝓕 (φ k) p.2‖) (volume.prod volume) :=
    (integrable_finsetSum I fun k _ ↦
      (integrable_gaussian_shift hε ((k : ℝ) / T)).mul_prod
        ((𝓕 (φ k)).integrable (μ := volume)).norm).const_mul B
  refine hdom_int.mono'
    ((hM_cont.mul hcont_F).comp (continuous_spaceTimeCons d)).aestronglyMeasurable
    (Eventually.of_forall fun ⟨η, ξ⟩ ↦ ?_)
  simp only [Function.comp_apply, fourier_gaussWindowTrigPoly hε I φ η ξ, norm_mul]
  refine mul_le_mul (hM_bd _) ?_ (norm_nonneg _) hB
  calc ‖∑ k ∈ I,
          (((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (η - (k : ℝ) / T) ^ 2 / ε) : ℝ) : ℂ) *
            𝓕 (φ k) ξ‖
      ≤ ∑ k ∈ I,
          ‖(((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (η - (k : ℝ) / T) ^ 2 / ε) : ℝ) : ℂ) *
            𝓕 (φ k) ξ‖ := norm_sum_le _ _
    _ = ∑ k ∈ I, ((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (η - (k : ℝ) / T) ^ 2 / ε)) *
          ‖𝓕 (φ k) ξ‖ := Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma continuous_gaussModeIntegrand {d : ℕ} {M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ}
    (hM_cont : Continuous M) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (c r a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (Real.exp (-Real.pi * p.1 ^ 2) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) * (p.1 : ℂ)) *
      (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 x) * Complex.I) *
        M (WithLp.toLp 2 (Fin.cons (c + r * p.1) p.2)) * 𝓕 φ p.2)) :=
  ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2)))).mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_fst)))).mul
    (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.inner continuous_const))).mul continuous_const)).mul
      (hM_cont.comp ((continuous_spaceTimeCons d).comp
        ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)))).mul
      ((𝓕 φ).continuous.comp continuous_snd))

private lemma integrable_gaussModeIntegrand {d : ℕ} {B : ℝ}
    {M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hM_cont : Continuous M) (hM_bd : ∀ z, ‖M z‖ ≤ B)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (c r a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (Real.exp (-Real.pi * p.1 ^ 2) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) * (p.1 : ℂ)) *
      (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 x) * Complex.I) *
        M (WithLp.toLp 2 (Fin.cons (c + r * p.1) p.2)) * 𝓕 φ p.2)) (volume.prod volume) := by
  have hdom : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-Real.pi * p.1 ^ 2) * (B * ‖𝓕 φ p.2‖)) (volume.prod volume) :=
    (integrable_exp_neg_mul_sq Real.pi_pos).mul_prod
      (((𝓕 φ).integrable (μ := volume)).norm.const_mul B)
  refine hdom.mono' (continuous_gaussModeIntegrand hM_cont φ c r a x).aestronglyMeasurable
    (Eventually.of_forall fun ⟨u, ξ⟩ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) * (u : ℂ) =
      ((2 * Real.pi * a * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hM_bd _) (norm_nonneg _)) (Real.exp_pos _).le

private lemma gaussWindowMultiplier_eq_sum {d : ℕ} {T ε B : ℝ} [Fact (0 < T)] (hε : 0 < ε)
    {M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hM_cont : Continuous M)
    (hM_bd : ∀ z, ‖M z‖ ≤ B) (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (m : ℤ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let tn : ℝ := (m : ℝ) * T + τ
    𝓕⁻ (fun w ↦ M w * 𝓕 (gaussWindowTrigPoly T ε I φ) w) (WithLp.toLp 2 (Fin.cons tn x)) =
      ∑ k ∈ I, (fourier k (τ : AddCircle T) : ℂ) *
        ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          (Real.exp (-Real.pi * p.1 ^ 2) : ℂ) *
          Complex.exp (Complex.I *
            ((2 * Real.pi * (Real.sqrt ε * tn) : ℝ) : ℂ) * (p.1 : ℂ)) *
          (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 x) * Complex.I) *
            M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + Real.sqrt ε * p.1) p.2)) *
            𝓕 (φ k) p.2) ∂(volume.prod volume) := by
  intro tn
  have hT : 0 < T := Fact.out
  have hcomp := ((volume_preserving_spaceTimeCons d).integral_comp
    (measurableEmbedding_spaceTimeCons d)
    (fun w ↦
      Complex.exp (↑(2 * Real.pi * inner ℝ w (WithLp.toLp 2 (Fin.cons tn x))) * Complex.I) •
        (M w * 𝓕 (gaussWindowTrigPoly T ε I φ) w))).symm
  rw [Real.fourierInv_eq', hcomp]
  have hpt : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
      Complex.exp (↑(2 * Real.pi *
          inner ℝ (WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))
            (WithLp.toLp 2 (Fin.cons tn x.ofLp) : EuclideanSpace ℝ (Fin (d + 1)))) * Complex.I) •
          (M (WithLp.toLp 2 (Fin.cons p.1 p.2)) *
            𝓕 (gaussWindowTrigPoly T ε I φ) (WithLp.toLp 2 (Fin.cons p.1 p.2))) =
        ∑ k ∈ I,
          Complex.exp (↑(2 * Real.pi * (p.1 * tn)) * Complex.I) *
            (((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (p.1 - (k : ℝ) / T) ^ 2 / ε) : ℝ) : ℂ) *
            (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 x) * Complex.I) *
              M (WithLp.toLp 2 (Fin.cons p.1 p.2)) * 𝓕 (φ k) p.2) := by
    intro ⟨η, ξ⟩
    simp only [inner_spaceTimeCons, smul_eq_mul,
      fourier_gaussWindowTrigPoly hε I φ η ξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_add :
        Complex.exp (↑(2 * Real.pi * (η * tn + inner ℝ ξ x)) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * (η * tn)) * Complex.I) *
            Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_add]; ring
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  have hint_k : ∀ k ∈ I, Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(2 * Real.pi * (p.1 * tn)) * Complex.I) *
        (((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (p.1 - (k : ℝ) / T) ^ 2 / ε) : ℝ) : ℂ) *
        (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 x) * Complex.I) *
          M (WithLp.toLp 2 (Fin.cons p.1 p.2)) * 𝓕 (φ k) p.2)) (volume.prod volume) := by
    intro k _
    have hdom : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (p.1 - (k : ℝ) / T) ^ 2 / ε)) *
          (B * ‖𝓕 (φ k) p.2‖)) (volume.prod volume) :=
      (integrable_gaussian_shift hε ((k : ℝ) / T)).mul_prod ((𝓕 (φ k)).integrable.norm.const_mul B)
    refine hdom.mono' ?_ (Eventually.of_forall fun ⟨η, ξ⟩ ↦ ?_)
    · exact (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.mul continuous_const))).mul
          continuous_const)).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul
          (Real.continuous_exp.comp ((continuous_const.mul
            ((continuous_fst.sub continuous_const).pow 2)).div_const _))))).mul
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_snd.inner continuous_const))).mul
            continuous_const)).mul
          (hM_cont.comp (continuous_spaceTimeCons d))).mul
          ((𝓕 (φ k)).continuous.comp continuous_snd))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hM_bd _) (norm_nonneg _)) (by positivity)
  rw [integral_finsetSum I hint_k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsub_t : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (∫ η : ℝ,
          Complex.exp (↑(2 * Real.pi * (η * tn)) * Complex.I) *
            (((Real.sqrt ε)⁻¹ * Real.exp (-Real.pi * (η - (k : ℝ) / T) ^ 2 / ε) : ℝ) : ℂ) *
            (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
              M (WithLp.toLp 2 (Fin.cons η ξ)) * 𝓕 (φ k) ξ)) =
        (fourier k (τ : AddCircle T) : ℂ) *
          ∫ u : ℝ,
            (Real.exp (-Real.pi * u ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * (Real.sqrt ε * tn) : ℝ) : ℂ) *
              (u : ℂ)) *
            (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
              M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + Real.sqrt ε * u) ξ)) * 𝓕 (φ k) ξ) := by
    intro ξ
    rw [← integral_add_left_eq_self _ ((k : ℝ) / T)]
    have hscale := Measure.integral_comp_mul_left
      (fun y : ℝ ↦
        Complex.exp (↑(2 * Real.pi * (((k : ℝ) / T + y) * tn)) * Complex.I) *
          (((Real.sqrt ε)⁻¹ *
            Real.exp (-Real.pi * ((k : ℝ) / T + y - (k : ℝ) / T) ^ 2 / ε) : ℝ) : ℂ) *
          (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
            M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + y) ξ)) * 𝓕 (φ k) ξ))
      (Real.sqrt ε)
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    rw [abs_of_pos (inv_pos.2 hsqrt_pos)] at hscale
    have hmul_scale :
        (∫ y : ℝ,
          Complex.exp (↑(2 * Real.pi * (((k : ℝ) / T + y) * tn)) * Complex.I) *
            (((Real.sqrt ε)⁻¹ *
              Real.exp (-Real.pi * ((k : ℝ) / T + y - (k : ℝ) / T) ^ 2 / ε) : ℝ) : ℂ) *
            (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
              M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + y) ξ)) * 𝓕 (φ k) ξ)) =
          (Real.sqrt ε : ℂ) *
            ∫ u : ℝ,
              Complex.exp
                  (↑(2 * Real.pi * (((k : ℝ) / T + Real.sqrt ε * u) * tn)) * Complex.I) *
                (((Real.sqrt ε)⁻¹ *
                  Real.exp
                    (-Real.pi * ((k : ℝ) / T + Real.sqrt ε * u - (k : ℝ) / T) ^ 2 / ε) :
                    ℝ) : ℂ) *
                (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
                  M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + Real.sqrt ε * u) ξ)) *
                  𝓕 (φ k) ξ) := by
      have hsm := congrArg (fun z : ℂ ↦ (Real.sqrt ε : ℂ) * z) hscale
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hsqrt_pos.ne', Complex.ofReal_one, one_mul] at hsm
      exact hsm.symm
    rw [hmul_scale, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hexp_sq :
        -Real.pi * ((k : ℝ) / T + Real.sqrt ε * u - (k : ℝ) / T) ^ 2 / ε = -Real.pi * u ^ 2 := by
      rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']
    have hphase :
        Complex.exp (↑(2 * Real.pi * (((k : ℝ) / T + Real.sqrt ε * u) * tn)) * Complex.I) =
          (fourier k (τ : AddCircle T) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * (Real.sqrt ε * tn) : ℝ) : ℂ) *
              (u : ℂ)) := by
      have hper : fourier k (tn : AddCircle T) = fourier k (τ : AddCircle T) := by
        dsimp only [tn]; rw [coe_int_mul_add_addCircle]
      rw [← hper, fourier_coe_apply, ← Complex.exp_add]
      congr 1; push_cast
      have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
      field_simp [hTc]
    rw [hexp_sq, hphase, Complex.ofReal_mul (Real.sqrt ε)⁻¹, Complex.ofReal_inv]
    have hcancel : (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hsqrt_pos.ne')
    calc _ = ((Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ)⁻¹) *
          ((fourier k (τ : AddCircle T) : ℂ) *
            ((Real.exp (-Real.pi * u ^ 2) : ℂ) *
              Complex.exp (Complex.I *
                ((2 * Real.pi * (Real.sqrt ε * tn) : ℝ) : ℂ) * (u : ℂ)) *
              (Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
                M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + Real.sqrt ε * u) ξ)) *
                𝓕 (φ k) ξ))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hprod_swap := MeasureTheory.integral_prod_symm _
    (integrable_gaussModeIntegrand hM_cont hM_bd (φ k) ((k : ℝ) / T) (Real.sqrt ε)
      (Real.sqrt ε * tn) x)
  rw [MeasureTheory.integral_prod_symm _ (hint_k k hk)]
  simp_rw [hsub_t]
  rw [integral_const_mul, ← hprod_swap]

private lemma integral_gauss_mul_osc_eq {d : ℕ} {T q : ℝ} (hq : 0 < q)
    (M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : ℤ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
      (Real.exp (-Real.pi * p.1 ^ 2) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * (s / Real.sqrt q) : ℝ) : ℂ) * (p.1 : ℂ)) *
      (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 x) * Complex.I) *
        M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) p.2)) * 𝓕 φ p.2) ∂(volume.prod volume) =
    (Real.exp (-Real.pi * s ^ 2 / q) : ℂ) *
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) * 𝓕 φ ξ) x := by
  rw [MeasureTheory.integral_prod_mul
    (f := fun u : ℝ ↦
      (Real.exp (-Real.pi * u ^ 2) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * (s / Real.sqrt q) : ℝ) : ℂ) * (u : ℂ)))
    (g := fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ x) * Complex.I) *
        M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) * 𝓕 φ ξ)]
  congr 1
  · have hcomm : (fun u : ℝ ↦ (Real.exp (-Real.pi * u ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * (s / Real.sqrt q) : ℝ) : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦
          Complex.exp (Complex.I * ((2 * Real.pi * (s / Real.sqrt q) : ℝ) : ℂ) * (u : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2) := by
      ext u; rw [Complex.ofReal_exp, mul_comm]; congr 2; push_cast; ring
    rw [hcomm, fourierIntegral_gaussian (by rw [Complex.ofReal_re]; exact Real.pi_pos),
      div_self (Complex.ofReal_ne_zero.2 Real.pi_ne_zero), Complex.one_cpow, one_mul]
    have hexp :
        -(((2 * Real.pi * (s / Real.sqrt q) : ℝ) : ℂ)) ^ 2 / (4 * (Real.pi : ℂ)) =
          ((-Real.pi * s ^ 2 / q : ℝ) : ℂ) := by
      push_cast
      have hsq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq.le
      have hsq_ne : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
      field_simp [Real.pi_ne_zero, hq.ne', hsq_ne]
      rw [hsq]; ring
    rw [hexp, Complex.ofReal_exp]
  · rw [Real.fourierInv_eq']
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [smul_eq_mul]; ring)

private lemma tendsto_gaussWindowMode {d : ℕ} {T q B : ℝ} (hq : 0 < q)
    {M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hM_cont : Continuous M)
    (hM_bd : ∀ z, ‖M z‖ ≤ B) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : ℤ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) {r a : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 (0 : ℝ)))
    (ha : Tendsto a atTop (𝓝 (s / Real.sqrt q))) :
    Tendsto (fun n ↦
        ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
          (Real.exp (-Real.pi * p.1 ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi * a n : ℝ) : ℂ) * (p.1 : ℂ)) *
          (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 x) * Complex.I) *
            M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + r n * p.1) p.2)) *
            𝓕 φ p.2) ∂(volume.prod volume))
      atTop
      (𝓝 ((Real.exp (-Real.pi * s ^ 2 / q) : ℂ) *
        𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) * 𝓕 φ ξ) x)) := by
  have hdom_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-Real.pi * p.1 ^ 2) * (B * ‖𝓕 φ p.2‖)) (volume.prod volume) :=
    (integrable_exp_neg_mul_sq Real.pi_pos).mul_prod
      (((𝓕 φ).integrable (μ := volume)).norm.const_mul B)
  rw [← integral_gauss_mul_osc_eq (T := T) hq M φ k s x]
  refine tendsto_integral_of_dominated_convergence
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-Real.pi * p.1 ^ 2) * (B * ‖𝓕 φ p.2‖))
    (fun n ↦
      (continuous_gaussModeIntegrand hM_cont φ ((k : ℝ) / T) (r n) (a n) x).aestronglyMeasurable)
    hdom_int (fun n ↦ Eventually.of_forall fun ⟨u, ξ⟩ ↦ ?_)
    (Eventually.of_forall fun ⟨u, ξ⟩ ↦ ?_)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      show Complex.I * ((2 * Real.pi * a n : ℝ) : ℂ) * (u : ℂ) =
        ((2 * Real.pi * a n * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hM_bd _) (norm_nonneg _)) (Real.exp_pos _).le
  · have h1 : Tendsto (fun n ↦
        Complex.exp (Complex.I * ((2 * Real.pi * a n : ℝ) : ℂ) * (u : ℂ))) atTop
        (𝓝 (Complex.exp
          (Complex.I * ((2 * Real.pi * (s / Real.sqrt q) : ℝ) : ℂ) * (u : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp
        (((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.mul ha)))).mul tendsto_const_nhds)
    have h2 : Tendsto (fun n ↦ M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + r n * u) ξ)))
        atTop (𝓝 (M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)))) := by
      have hcont_t :
          Continuous fun t : ℝ ↦
            (WithLp.toLp 2 (Fin.cons t ξ.ofLp) : EuclideanSpace ℝ (Fin (d + 1))) :=
        (continuous_spaceTimeCons d).comp (continuous_id.prodMk continuous_const)
      have ht0 : Tendsto (fun n ↦ (k : ℝ) / T + r n * u) atTop (𝓝 ((k : ℝ) / T)) := by
        simpa using tendsto_const_nhds.add (hr.mul_const u)
      exact (hM_cont.tendsto _).comp ((hcont_t.tendsto ((k : ℝ) / T)).comp ht0)
    exact (tendsto_const_nhds.mul h1).mul ((tendsto_const_nhds.mul h2).mul tendsto_const_nhds)

private lemma tendsto_gaussWindowMultiplier {d : ℕ} {T q B : ℝ} [Fact (0 < T)] (hq : 0 < q)
    {M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hM_cont : Continuous M)
    (hM_bd : ∀ z, ‖M z‖ ≤ B) (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (s τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let ε : ℕ → ℝ := fun n ↦ (δ n) ^ 2 / q
    Tendsto (fun n ↦
        𝓕⁻ (fun w ↦ M w * 𝓕 (gaussWindowTrigPoly T (ε n) I φ) w)
          (WithLp.toLp 2 (Fin.cons ((⌊s / (δ n * T)⌋ : ℤ) * T + τ) x)))
      atTop
      (𝓝 ((Real.exp (-Real.pi * s ^ 2 / q) : ℂ) *
        torusTrigPolyMultiplier T M I φ ((τ : AddCircle T), x))) := by
  intro δ ε
  have hT : 0 < T := Fact.out
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hδ_tend : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsqrtε : ∀ n : ℕ, Real.sqrt (ε n) = δ n / Real.sqrt q := fun n ↦ by
    simp only [ε]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hδ_pos n).le]
  have hsqrtε_tend : Tendsto (fun n ↦ Real.sqrt (ε n)) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hsqrtε]; simpa using hδ_tend.div_const (Real.sqrt q)
  have ht_tend :
      Tendsto (fun n ↦ Real.sqrt (ε n) * (((⌊s / (δ n * T)⌋ : ℤ) : ℝ) * T + τ))
        atTop (𝓝 (s / Real.sqrt q)) := by
    have hδT_tend : Tendsto (fun n ↦ δ n * T) atTop (𝓝 (0 : ℝ)) := by
      simpa using hδ_tend.mul_const T
    have hfl : Tendsto (fun n ↦ (δ n * T) * (⌊s / (δ n * T)⌋ : ℤ)) atTop (𝓝 s) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hδT_tend) tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ ?_)
      · have hδT : 0 < δ n * T := mul_pos (hδ_pos n) hT
        have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (s / (δ n * T))) hδT
        rw [mul_div_cancel₀ _ hδT.ne'] at h2; linarith
      · have hδT : 0 < δ n * T := mul_pos (hδ_pos n) hT
        have h2 := mul_le_mul_of_nonneg_left (Int.floor_le (s / (δ n * T))) hδT.le
        rwa [mul_div_cancel₀ _ hδT.ne'] at h2
    have hτ_tend : Tendsto (fun n ↦ δ n * τ) atTop (𝓝 (0 : ℝ)) := by
      simpa using hδ_tend.mul_const τ
    have heq : (fun n ↦ Real.sqrt (ε n) * (((⌊s / (δ n * T)⌋ : ℤ) : ℝ) * T + τ)) =
        fun n ↦ ((δ n * T) * (⌊s / (δ n * T)⌋ : ℤ) + δ n * τ) / Real.sqrt q := by
      ext n; rw [hsqrtε]; ring
    rw [heq]; simpa using (hfl.add hτ_tend).div_const (Real.sqrt q)
  have hrewrite : ∀ n : ℕ,
      𝓕⁻ (fun w ↦ M w * 𝓕 (gaussWindowTrigPoly T (ε n) I φ) w)
          (WithLp.toLp 2 (Fin.cons ((⌊s / (δ n * T)⌋ : ℤ) * T + τ) x)) =
        ∑ k ∈ I, (fourier k (τ : AddCircle T) : ℂ) *
          ∫ p : ℝ × EuclideanSpace ℝ (Fin d),
            (Real.exp (-Real.pi * p.1 ^ 2) : ℂ) *
            Complex.exp (Complex.I *
              ((2 * Real.pi *
                (Real.sqrt (ε n) * (((⌊s / (δ n * T)⌋ : ℤ) : ℝ) * T + τ)) : ℝ) : ℂ) *
              (p.1 : ℂ)) *
            (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 x) * Complex.I) *
              M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T + Real.sqrt (ε n) * p.1) p.2)) *
              𝓕 (φ k) p.2) ∂(volume.prod volume) :=
    fun n ↦ gaussWindowMultiplier_eq_sum (hε_pos n) hM_cont hM_bd I φ ⌊s / (δ n * T)⌋ τ x
  simp_rw [hrewrite]
  simp only [torusTrigPolyMultiplier, Finset.mul_sum]
  refine tendsto_finsetSum I fun k _ ↦ ?_
  have hlim_k := tendsto_gaussWindowMode (T := T) hq hM_cont hM_bd (φ k) k s x hsqrtε_tend ht_tend
  have hmul := hlim_k.const_mul (fourier k (τ : AddCircle T) : ℂ)
  rwa [mul_left_comm] at hmul

/-- **Gaussian-windowed Fatou de Leeuw transference** on $\mathbb{T}_T \times \mathbb{R}^d$:
every continuous, bounded symbol $M : \mathbb{R}^{d + 1} \to \mathbb{C}$ whose Euclidean $L^2$
Fourier multiplier satisfies an $L^q(\mathbb{R}^{d + 1})$ bound with constant $C \ge 0$ transfers
with the same constant $C$ to finite trigonometric-Schwartz polynomials on
$\mathbb{T}_T \times \mathbb{R}^d$. -/
public theorem lpNorm_torusTrigPolyMultiplier_le {d : ℕ} {T : ℝ} [Fact (0 < T)] {q B C : ℝ}
    (hq : 1 < q) (hC : 0 ≤ C) {M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ} (hM_cont : Continuous M)
    (hM_bd : ∀ z, ‖M z‖ ≤ B) (hM_mem : MemLp M ∞ volume)
    (hM_clm : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ (hM_mem.toLp M) f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume)
    (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (torusTrigPolyMultiplier T M I φ) (ENNReal.ofReal q)
        ((@AddCircle.haarAddCircle T _).prod volume) ∧
      lpNorm (torusTrigPolyMultiplier T M I φ) (ENNReal.ofReal q)
          ((@AddCircle.haarAddCircle T _).prod volume) ≤
        C * lpNorm (torusTrigPolyEval T I φ) (ENNReal.ofReal q)
          ((@AddCircle.haarAddCircle T _).prod volume) := by
  have hT : 0 < T := Fact.out
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hB : 0 ≤ B := (norm_nonneg (M 0)).trans (hM_bd 0)
  have hcont_k : ∀ k : ℤ, Continuous
      (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) * 𝓕 (φ k) ξ)) := fun k ↦ by
    have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) * 𝓕 (φ k) ξ) volume := by
      refine (((𝓕 (φ k)).integrable (μ := volume)).norm.const_mul B).mono' ?_
        (Eventually.of_forall fun ξ ↦ ?_)
      · have hcont_t : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
            M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) :=
          hM_cont.comp ((continuous_spaceTimeCons d).comp
            (continuous_const.prodMk continuous_id))
        exact (hcont_t.mul (𝓕 (φ k)).continuous).aestronglyMeasurable
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM_bd _) (norm_nonneg _)
    have hfeq :
        𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) * 𝓕 (φ k) ξ) =
          fun x ↦ 𝓕 (fun ξ : EuclideanSpace ℝ (Fin d) ↦
            M (WithLp.toLp 2 (Fin.cons ((k : ℝ) / T) ξ)) * 𝓕 (φ k) ξ) (-x) :=
      funext fun x ↦ Real.fourierInv_eq_fourier_neg _ x
    rw [hfeq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hint).comp continuous_neg
  have hcont_out : Continuous (torusTrigPolyMultiplier T M I φ) :=
    continuous_finsetSum I fun k _ ↦
      ((fourier k).continuous.comp continuous_fst).mul ((hcont_k k).comp continuous_snd)
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let ε : ℕ → ℝ := fun n ↦ (δ n) ^ 2 / q
  let W : ℕ → EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun n ↦
    𝓕⁻ (fun w ↦ M w * 𝓕 (gaussWindowTrigPoly T (ε n) I φ) w)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hW_cont : ∀ n : ℕ, Continuous (W n) := fun n ↦ by
    have hfeq : W n =
        fun z ↦ 𝓕 (fun w ↦ M w * 𝓕 (gaussWindowTrigPoly T (ε n) I φ) w) (-z) :=
      funext fun z ↦ Real.fourierInv_eq_fourier_neg _ z
    rw [hfeq]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂
      (integrable_mul_fourier_gaussWindowTrigPoly (hε_pos n) hB hM_cont hM_bd I φ)).comp
      continuous_neg
  let μ_prod : Measure (ℝ × (ℝ × EuclideanSpace ℝ (Fin d))) :=
    volume.prod ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume)
  let fn : ℕ → ℝ × (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun n p ↦
    ‖W n (WithLp.toLp 2 (Fin.cons ((⌊p.1 / (δ n * T)⌋ : ℤ) * T + p.2.1) p.2.2))‖ₑ ^ q
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦ by
    have hfloor : Measurable fun s : ℝ ↦ ((⌊s / (δ n * T)⌋ : ℤ) : ℝ) * T :=
      (measurable_from_top.comp
        (Int.measurable_floor.comp (measurable_id.div_const (δ n * T)))).mul_const T
    have harg : Measurable fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        (WithLp.toLp 2 (Fin.cons (((⌊p.1 / (δ n * T)⌋ : ℤ) : ℝ) * T + p.2.1) p.2.2.ofLp) :
          EuclideanSpace ℝ (Fin (d + 1))) :=
      (continuous_spaceTimeCons d).measurable.comp
        (((hfloor.comp measurable_fst).add (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    exact ((hW_cont n).measurable.comp harg).eNorm.pow_const q
  have hliminf_eq : ∀ p : ℝ × (ℝ × EuclideanSpace ℝ (Fin d)),
      liminf (fun n ↦ fn n p) atTop =
        ENNReal.ofReal (Real.exp (-Real.pi * p.1 ^ 2)) *
          ‖torusTrigPolyMultiplier T M I φ ((p.2.1 : AddCircle T), p.2.2)‖ₑ ^ q := by
    intro ⟨s, τ, x⟩
    have htend := tendsto_gaussWindowMultiplier (T := T) hq0 hM_cont hM_bd I φ s τ x
    have htend_e : Tendsto (fun n ↦ fn n (s, τ, x)) atTop
        (𝓝 (‖(Real.exp (-Real.pi * s ^ 2 / q) : ℂ) *
          torusTrigPolyMultiplier T M I φ ((τ : AddCircle T), x)‖ₑ ^ q)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_eNorm.tendsto _).comp htend)
    rw [htend_e.liminf_eq, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; field_simp
  have hlhs_eval :
      (∫⁻ p, ENNReal.ofReal (Real.exp (-Real.pi * p.1 ^ 2)) *
          ‖torusTrigPolyMultiplier T M I φ ((p.2.1 : AddCircle T), p.2.2)‖ₑ ^ q
          ∂μ_prod) =
        ENNReal.ofReal T *
          ∫⁻ p, ‖torusTrigPolyMultiplier T M I φ p‖ₑ ^ q
            ∂((@AddCircle.haarAddCircle T _).prod volume) := by
    have hmeas_g : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-Real.pi * s ^ 2)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2))).measurable.ennreal_ofReal
    have hmeas_h : Measurable fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖torusTrigPolyMultiplier T M I φ ((r.1 : AddCircle T), r.2)‖ₑ ^ q :=
      (hcont_out.comp ((continuous_quotient_mk'.comp continuous_fst).prodMk
        continuous_snd)).measurable.eNorm.pow_const q
    rw [MeasureTheory.lintegral_prod_mul hmeas_g.aemeasurable hmeas_h.aemeasurable]
    have hgauss1 : ∫⁻ s : ℝ, ENNReal.ofReal (Real.exp (-Real.pi * s ^ 2)) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq Real.pi_pos)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
        integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one, ENNReal.ofReal_one]
    rw [hgauss1, one_mul, MeasureTheory.lintegral_prod _ hmeas_h.aemeasurable,
      MeasureTheory.lintegral_prod _ (hcont_out.measurable.eNorm.pow_const q).aemeasurable]
    have hper := AddCircle.lintegral_preimage (T := T) 0
      (fun τ : AddCircle T ↦
        ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖torusTrigPolyMultiplier T M I φ (τ, x)‖ₑ ^ q)
    rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure,
      smul_eq_mul] at hper
    exact hper
  have hstep_n : ∀ n : ℕ,
      (∫⁻ p, fn n p ∂μ_prod) ≤
        ENNReal.ofReal T *
          (((ENNReal.ofReal C) ^ q * ENNReal.ofReal (1 + 2 * T * δ n)) *
            ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
              ∂((@AddCircle.haarAddCircle T _).prod volume)) := fun n ↦ by
    have hfn_eval : (∫⁻ p, fn n p ∂μ_prod) =
        ENNReal.ofReal T *
          (ENNReal.ofReal (δ n) * ∫⁻ z : EuclideanSpace ℝ (Fin (d + 1)), ‖W n z‖ₑ ^ q) := by
      rw [MeasureTheory.lintegral_prod _ (hfn_meas n).aemeasurable]
      have hinner : ∀ s : ℝ,
          (∫⁻ r : ℝ × EuclideanSpace ℝ (Fin d), fn n (s, r)
              ∂((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume)) =
            ∫⁻ τ in Set.Ioc (0 : ℝ) T,
              ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ‖W n (WithLp.toLp 2
                  (Fin.cons ((⌊s / (δ n * T)⌋ : ℤ) * T + τ) x))‖ₑ ^ q :=
        fun s ↦ MeasureTheory.lintegral_prod _
          ((hfn_meas n).comp (measurable_const.prodMk measurable_id)).aemeasurable
      simp_rw [hinner]
      let G : ℝ → ℝ≥0∞ :=
        fun t ↦ ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖W n (WithLp.toLp 2 (Fin.cons t x))‖ₑ ^ q
      rw [lintegral_floor_shift_eq hT (hδ_pos n) G, ENNReal.ofReal_mul (hδ_pos n).le, mul_comm
        (ENNReal.ofReal (δ n)), mul_assoc]
      congr 2
      rw [← (volume_preserving_spaceTimeCons d).lintegral_comp_emb
        (measurableEmbedding_spaceTimeCons d)]
      have hW_meas : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖W n (WithLp.toLp 2 (Fin.cons p.1 p.2))‖ₑ ^ q :=
        ((hW_cont n).comp (continuous_spaceTimeCons d)).measurable.eNorm.pow_const q
      exact (MeasureTheory.lintegral_prod _ hW_meas.aemeasurable).symm
    rw [hfn_eval]
    have ⟨hΨ1, hΨ2⟩ := integrable_and_memLp2_gaussWindowTrigPoly (T := T) (hε_pos n) I φ
    have hae :=
      PaperLib.Analysis.StokesOseenExterior.coeFn_fourierMultiplierCLM_toLp_eq_of_integrable
        hM_mem hΨ1 hΨ2
        (integrable_mul_fourier_gaussWindowTrigPoly (hε_pos n) hB hM_cont hM_bd I φ)
    have hbd := hM_clm (hΨ2.toLp (gaussWindowTrigPoly T (ε n) I φ))
    have hW_eLp : eLpNorm (W n) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal C *
          eLpNorm (gaussWindowTrigPoly T (ε n) I φ) (ENNReal.ofReal q) volume := by
      rw [← eLpNorm_congr_ae hae, ← eLpNorm_congr_ae hΨ2.coeFn_toLp]; exact hbd
    have hW_pow := ENNReal.rpow_le_rpow hW_eLp hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hW_cont n).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (continuous_gaussWindowTrigPoly T (ε n) I φ).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hW_pow
    have hinner_le :
        ENNReal.ofReal (δ n) * ∫⁻ z, ‖W n z‖ₑ ^ q ≤
          ((ENNReal.ofReal C) ^ q * ENNReal.ofReal (1 + 2 * T * δ n)) *
            ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
              ∂((@AddCircle.haarAddCircle T _).prod volume) := by
      calc ENNReal.ofReal (δ n) * ∫⁻ z, ‖W n z‖ₑ ^ q
          ≤ ENNReal.ofReal (δ n) *
              ((ENNReal.ofReal C) ^ q *
                ∫⁻ z, ‖gaussWindowTrigPoly T (ε n) I φ z‖ₑ ^ q) := by gcongr
        _ = (ENNReal.ofReal C) ^ q *
              (ENNReal.ofReal (δ n) *
                ∫⁻ z, ‖gaussWindowTrigPoly T (ε n) I φ z‖ₑ ^ q) := by ring
        _ ≤ (ENNReal.ofReal C) ^ q *
              (ENNReal.ofReal (1 + 2 * T * δ n) *
                ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
                  ∂((@AddCircle.haarAddCircle T _).prod volume)) := by
            have hgw := lintegral_gaussWindowTrigPoly_le (T := T) (hδ_pos n) hq0 I φ
            gcongr
        _ = ((ENNReal.ofReal C) ^ q * ENNReal.ofReal (1 + 2 * T * δ n)) *
              ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
                ∂((@AddCircle.haarAddCircle T _).prod volume) := by ring
    exact mul_le_mul_right hinner_le _
  have hfatou_T :
      ENNReal.ofReal T *
          (∫⁻ p, ‖torusTrigPolyMultiplier T M I φ p‖ₑ ^ q
            ∂((@AddCircle.haarAddCircle T _).prod volume)) ≤
        ENNReal.ofReal T *
          ((ENNReal.ofReal C) ^ q *
            ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
              ∂((@AddCircle.haarAddCircle T _).prod volume)) := by
    rw [← hlhs_eval]
    calc _ = ∫⁻ p, liminf (fun n ↦ fn n p) atTop ∂μ_prod :=
            lintegral_congr fun p ↦ (hliminf_eq p).symm
      _ ≤ liminf (fun n ↦ ∫⁻ p, fn n p ∂μ_prod) atTop :=
          MeasureTheory.lintegral_liminf_le hfn_meas
      _ ≤ liminf (fun n ↦
            ENNReal.ofReal T *
              (((ENNReal.ofReal C) ^ q * ENNReal.ofReal (1 + 2 * T * δ n)) *
                ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
                  ∂((@AddCircle.haarAddCircle T _).prod volume))) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hstep_n)
      _ = ENNReal.ofReal T *
            ((ENNReal.ofReal C) ^ q *
              ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
                ∂((@AddCircle.haarAddCircle T _).prod volume)) := by
          have hδ0 : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h12 :
              Tendsto (fun n ↦ ENNReal.ofReal (1 + 2 * T * δ n)) atTop (𝓝 (1 : ℝ≥0∞)) := by
            have hr : Tendsto (fun n ↦ 1 + 2 * T * δ n) atTop (𝓝 (1 : ℝ)) := by
              simpa using tendsto_const_nhds.add (hδ0.const_mul (2 * T))
            simpa [Function.comp_def, ENNReal.ofReal_one] using
              (ENNReal.continuous_ofReal.tendsto 1).comp hr
          have hfin_in :
              (∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
                ∂((@AddCircle.haarAddCircle T _).prod volume)) ≠ ⊤ := by
            have hlt := (memLp_torusTrigPolyEval (T := T) hq.le I φ).eLpNorm_lt_top
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
              (continuous_torusTrigPolyEval T I φ).aestronglyMeasurable,
              ENNReal.toReal_ofReal hq0.le] at hlt
            exact fun htop ↦ by
              rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
              exact lt_irrefl ⊤ hlt
          have hfin_c : (ENNReal.ofReal C) ^ q ≠ ⊤ :=
            ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
          have ht_inner : Tendsto (fun n ↦
              ((ENNReal.ofReal C) ^ q * ENNReal.ofReal (1 + 2 * T * δ n)) *
                ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
                  ∂((@AddCircle.haarAddCircle T _).prod volume))
              atTop
              (𝓝 (((ENNReal.ofReal C) ^ q * 1) *
                ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
                  ∂((@AddCircle.haarAddCircle T _).prod volume))) :=
            ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h12 (Or.inr hfin_c))
              (Or.inr hfin_in)
          have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal T) ht_inner
            (Or.inr ENNReal.ofReal_ne_top)
          rw [mul_one] at ht
          exact ht.liminf_eq
  have hfatou :
      (∫⁻ p, ‖torusTrigPolyMultiplier T M I φ p‖ₑ ^ q
          ∂((@AddCircle.haarAddCircle T _).prod volume)) ≤
        (ENNReal.ofReal C) ^ q *
          ∫⁻ p, ‖torusTrigPolyEval T I φ p‖ₑ ^ q
            ∂((@AddCircle.haarAddCircle T _).prod volume) :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hT).ne' ENNReal.ofReal_ne_top).1 hfatou_T
  have heLp_le :
      eLpNorm (torusTrigPolyMultiplier T M I φ) (ENNReal.ofReal q)
          ((@AddCircle.haarAddCircle T _).prod volume) ≤
        ENNReal.ofReal C *
          eLpNorm (torusTrigPolyEval T I φ) (ENNReal.ofReal q)
            ((@AddCircle.haarAddCircle T _).prod volume) := by
    have hpow := ENNReal.rpow_le_rpow hfatou (by positivity : (0 : ℝ) ≤ 1 / q)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hpow
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcont_out.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (continuous_torusTrigPolyEval T I φ).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    exact hpow
  have hmem_in : MemLp (torusTrigPolyEval T I φ) (ENNReal.ofReal q)
      ((@AddCircle.haarAddCircle T _).prod volume) :=
    memLp_torusTrigPolyEval (T := T) hq.le I φ
  have hfin_rhs : ENNReal.ofReal C *
      eLpNorm (torusTrigPolyEval T I φ) (ENNReal.ofReal q)
        ((@AddCircle.haarAddCircle T _).prod volume) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem_in.eLpNorm_lt_top
  refine ⟨heLp_le.trans_lt hfin_rhs, ?_⟩
  have htr := ENNReal.toReal_mono hfin_rhs.ne heLp_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htr
  exact htr

/-- **De Leeuw transference for $(d + 1)$-dimensional Marcinkiewicz multipliers** on
$\mathbb{T}_T \times \mathbb{R}^d$: every continuous, bounded symbol
$M : \mathbb{R}^{d + 1} \to \mathbb{C}$ satisfying the $(d + 1)$-dimensional Marcinkiewicz
(zero-order Lizorkin) symbol bound with constant $B$ transfers to finite trigonometric-Schwartz
polynomials on $\mathbb{T}_T \times \mathbb{R}^d$ with bound $C_0 B$. -/
public theorem exists_deLeeuw_torusSpace_bound (d : ℕ) (T : ℝ) [Fact (0 < T)] {q : ℝ}
    (hq : 1 < q) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (B : ℝ) (M : EuclideanSpace ℝ (Fin (d + 1)) → ℂ),
        Continuous M → (∀ z, ‖M z‖ ≤ B) →
        TauCeti.PDE.SatisfiesLizorkinSymbolBound (d + 1) 0 B M →
        ∀ (I : Finset ℤ) (φ : ℤ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          MemLp (torusTrigPolyMultiplier T M I φ) (ENNReal.ofReal q)
              ((@AddCircle.haarAddCircle T _).prod volume) ∧
            lpNorm (torusTrigPolyMultiplier T M I φ) (ENNReal.ofReal q)
                ((@AddCircle.haarAddCircle T _).prod volume) ≤
              C₀ * B * lpNorm (torusTrigPolyEval T I φ) (ENNReal.ofReal q)
                ((@AddCircle.haarAddCircle T _).prod volume) := by
  have hq0 : 0 < q := by linarith
  have hp : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hq0).2 hq
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.PDE.exists_eLpNorm_fourierMultiplierCLM_le_of_satisfiesLizorkinSymbolBound
      (d + 1) hp hp_top
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun B M hM_cont hM_bd hM_liz I φ ↦ ?_⟩
  have hB : 0 ≤ B := (norm_nonneg (M 0)).trans (hM_bd 0)
  have hM_mem : MemLp M ∞ volume :=
    TauCeti.PDE.memLp_top_of_satisfiesLizorkinSymbolBound hM_liz
  have hM_clm : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ (hM_mem.toLp M) f) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal ((C₀ : ℝ) * B) * eLpNorm f (ENNReal.ofReal q) volume := fun f ↦ by
    rw [ENNReal.ofReal_mul C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact hC₀ hM_liz f
  obtain ⟨hmem, hle⟩ := lpNorm_torusTrigPolyMultiplier_le (T := T) hq
    (mul_nonneg C₀.coe_nonneg hB) hM_cont hM_bd hM_mem hM_clm I φ
  refine ⟨hmem, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hB) ENNReal.toReal_nonneg

end DeLeeuwTransference

end PaperLib.Analysis.Fourier
