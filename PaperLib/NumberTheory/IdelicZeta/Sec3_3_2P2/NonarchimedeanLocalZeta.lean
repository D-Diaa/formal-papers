module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P2.NonarchimedeanRhoZeta
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Support

/-!
# Non-Archimedean Local Fourier Inversion, Functional Equation, and Concrete Witnesses

Building on `PaperLib.NumberTheory.IdelicZeta.Sec3_3_2P2.NonarchimedeanRhoZeta`, this module
proves:

* **Schwartz--Bruhat preservation and 1D Fourier inversion at $0$**:
  `nonarchFourier_mem_localSchwartz`, `integral_nonarchFourier_selfDualAddHaar`, and
  `nonarchLocalZeta_fourier_one` ($Z_K(\mathcal{F}_\psi f, 1, 1) = f(0)$).
* **Unramified local functional equation and residue factorization**:
  `nonarchLocalZeta_funcEq_unramified`
  ($Z_K(f, 1, s) = \rho_K(s)\,Z_K(\mathcal{F}_\psi f, 1, 1 - s)$ for $0 < \mathrm{Re}(s) < 1$) and
  `residue_nonarchLocalZetaMeromorphic_eq_mul`
  ($\mathrm{Res}_{s=0}\,Z_K(f, 1, s) =
    \mathrm{Res}_{s=0}\,\rho_K(s)\,Z_K(\mathcal{F}_\psi f, 1, 1)$).
* **Concrete instantiations on number-field completions $F_v$ and $\mathbb{Q}_p$**:
  `residue_nonarchLocalZetaMeromorphic_adicCompletion_zero`,
  `residue_nonarchLocalZetaMeromorphic_adicCompletion_eq_mul`,
  `padic_shifted_ball_witness`, and `padic_integer_ball_residue`.

## Main declarations

* `TauCeti.IdelicZeta.nonarchFourier_mem_localSchwartz`
* `TauCeti.IdelicZeta.integral_nonarchFourier_selfDualAddHaar`
* `TauCeti.IdelicZeta.nonarchLocalZeta_fourier_one`
* `TauCeti.IdelicZeta.nonarchLocalZeta_funcEq_unramified`
* `TauCeti.IdelicZeta.residue_nonarchLocalZetaMeromorphic_eq_mul`
* `TauCeti.IdelicZeta.residue_nonarchLocalZetaMeromorphic_adicCompletion_zero`
* `TauCeti.IdelicZeta.residue_nonarchLocalZetaMeromorphic_adicCompletion_eq_mul`
* `TauCeti.IdelicZeta.padic_shifted_ball_witness`
* `TauCeti.IdelicZeta.padic_integer_ball_residue`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise Real WithZero

namespace TauCeti.IdelicZeta

/-! ### 1D Local Fourier Inversion at $0$, Functional Equation, and Residue Factorization -/

section FourierAndFunctionalEquation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma q_gt_one : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma q_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := zero_lt_one.trans (q_gt_one (K := K))

private lemma q_ne0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma one_sub_q_inv_ne0 : (1 : ℂ) - (Nat.card 𝓀[K] : ℂ)⁻¹ ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (q_gt_one (K := K)))).ne'

private lemma log_q_ne0 : Complex.log (Nat.card 𝓀[K]) ≠ 0 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  exact Complex.ofReal_ne_zero.mpr (Real.log_pos (q_gt_one (K := K))).ne'

private lemma ofReal_rpow_q (r : ℝ) :
    (((Nat.card 𝓀[K] : ℝ) ^ r : ℝ) : ℂ) = (Nat.card 𝓀[K] : ℂ) ^ (r : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]

private lemma mem_ball_sub_iff_addChar_eq_one {ψ : AddChar K ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1) (n : ℤ) (y : K) :
    (∀ x ∈ valuationBall K n, ψ (x * y) = 1) ↔ y ∈ valuationBall K (c - n) := by
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ hc_triv _ (by
    have hxy := mul_mem_valuationBall hx hy; rwa [show n + (c - n) = c by ring] at hxy)⟩
  by_contra hy_not
  have hy0 : y ≠ 0 := fun h0 ↦ hy_not (h0 ▸ zero_mem_valuationBall _)
  set k : ℤ := (normalizedValuation K (Units.mk0 y hy0)).toAdd
  have hk_lt : k < c - n := by_contra fun hge ↦
    hy_not (Units.val_mk0 hy0 ▸ coe_units_mem_valuationBall_iff.mpr (not_lt.mp hge))
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hc_nontriv
  have heval := hy (x₀ * ((Units.mk0 y hy0)⁻¹ : Kˣ))
    (valuationBall_antitone (by omega : n ≤ (c - 1) + (-k))
      (mul_mem_valuationBall hx₀
        (coe_units_mem_valuationBall_iff.mpr (by rw [map_inv, toAdd_inv]))))
  rw [show x₀ * ((Units.mk0 y hy0)⁻¹ : Kˣ) * y = x₀ by
    rw [mul_assoc]; change x₀ * (((Units.mk0 y hy0)⁻¹ : Kˣ) * (Units.mk0 y hy0 : Kˣ) : K) = x₀
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]] at heval
  exact hx₀_ne heval

private lemma mem_localSchwartz_char_mul_ball {ψ : AddChar K ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1) (m : ℤ) (a : K) :
    (fun y : K ↦ ψ (a * y) * (valuationBall K m).indicator (fun _ ↦ (1 : ℂ)) y) ∈
      localSchwartz K := by
  obtain ⟨r, ha_r⟩ := exists_mem_valuationBall a
  have hlc : IsLocallyConstant (fun y : K ↦ ψ (a * y)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun y₀ ↦ by
      filter_upwards [((isOpen_valuationBall (c - r)).vadd y₀).mem_nhds
        ⟨0, zero_mem_valuationBall _, add_zero y₀⟩] with y ⟨u, hu, huy⟩
      have huy' : y₀ + u = y := huy
      rw [← huy', mul_add, AddChar.map_add_eq_mul,
        (mem_ball_sub_iff_addChar_eq_one (K := K) hc_triv hc_nontriv r u).mpr hu a ha_r, mul_one]
  rcases mem_localSchwartz_iff.mp (localSchwartz_indicator_isCompact_isOpen
    (isCompact_valuationBall (K := K) m) (isOpen_valuationBall (K := K) m) (1 : ℂ)) with ⟨hi, hs⟩
  exact mem_localSchwartz_iff.mpr ⟨hlc.mul hi, hs.mul_left⟩

section WithAddHaar
variable [MeasurableSpace K] [BorelSpace K]

private lemma setIntegral_ball_addChar {ψ : AddChar K ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1) (n : ℤ) (y : K) :
    ∫ x in valuationBall K n, ψ (x * y) ∂(selfDualAddHaar K c) =
      (valuationBall K (c - n)).indicator
        (fun _ ↦ (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2 - n) : ℝ) : ℂ)) y := by
  by_cases hy : y ∈ valuationBall K (c - n)
  · rw [Set.indicator_of_mem hy, setIntegral_congr_fun (isOpen_valuationBall n).measurableSet
        ((mem_ball_sub_iff_addChar_eq_one hc_triv hc_nontriv n y).mpr hy),
      setIntegral_const, selfDualAddHaar_real_valuationBall, Complex.real_smul, mul_one]
  · rw [Set.indicator_of_notMem hy]
    have hnot := mt (mem_ball_sub_iff_addChar_eq_one hc_triv hc_nontriv n y).mp hy
    push Not at hnot; rcases hnot with ⟨u, hu, huy⟩
    have hshift : ψ (u * y) * ∫ x in valuationBall K n, ψ (x * y) ∂(selfDualAddHaar K c) =
        ∫ x in valuationBall K n, ψ (x * y) ∂(selfDualAddHaar K c) := by
      rw [← integral_const_mul, ← integral_indicator (isOpen_valuationBall n).measurableSet,
        ← integral_indicator (isOpen_valuationBall n).measurableSet]
      have hind (x : K) : (valuationBall K n).indicator (fun z ↦ ψ (u * y) * ψ (z * y)) x =
          (valuationBall K n).indicator (fun z ↦ ψ (z * y)) (x + u) := by
        have hm : x ∈ valuationBall K n ↔ x + u ∈ valuationBall K n :=
          ⟨fun hx ↦ add_mem_valuationBall hx hu,
            fun hxu ↦ by simpa using add_mem_valuationBall hxu (neg_mem_valuationBall hu)⟩
        by_cases hx : x ∈ valuationBall K n
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hm.mp hx),
            ← AddChar.map_add_eq_mul, add_comm (u * y), ← add_mul]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hm.mpr hx)]
      simp_rw [hind]; exact integral_add_right_eq_self _ u
    exact (mul_eq_zero.mp (show (ψ (u * y) - 1) * _ = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr huy)

private lemma nonarchFourier_coset {ψ : AddChar K ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1) (n : ℤ) (a y : K) :
    nonarchFourier K ψ c ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) y =
      (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2 - n) : ℝ) : ℂ) * ψ (a * y) *
        (valuationBall K (c - n)).indicator (fun _ ↦ (1 : ℂ)) y := by
  rw [nonarchFourier_def]
  have hind (x : K) : (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) x * ψ (x * y) =
      (valuationBall K n).indicator (fun u ↦ ψ ((a + u) * y)) (x + -a) := by
    have hm : x ∈ a +ᵥ valuationBall K n ↔ x + -a ∈ valuationBall K n := by
      simp only [mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨u, hu, hxu⟩ ↦ hxu ▸ by simpa using hu, fun hu ↦ ⟨x + -a, hu, by abel⟩⟩
    by_cases hx : x ∈ a +ᵥ valuationBall K n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hm.mp hx), one_mul]; congr 2; abel
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hm.mpr hx), zero_mul]
  simp_rw [hind]
  rw [integral_add_right_eq_self _ (-a), integral_indicator (isOpen_valuationBall n).measurableSet]
  simp_rw [show ∀ u : K, ψ ((a + u) * y) = ψ (a * y) * ψ (u * y) from fun u ↦ by
    rw [add_mul, AddChar.map_add_eq_mul]]
  rw [integral_const_mul, setIntegral_ball_addChar hc_triv hc_nontriv n y]
  by_cases hy : y ∈ valuationBall K (c - n)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]

private lemma nonarchFourier_smul (ψ : AddChar K ℂ) (c : ℤ) (α : ℂ) (f : K → ℂ) :
    nonarchFourier K ψ c (α • f) = α • nonarchFourier K ψ c f := by
  ext y
  simp only [nonarchFourier_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul α _

private lemma nonarchFourier_sum {ψ : AddChar K ℂ} (hψ : Continuous ψ) (c : ℤ)
    {ι : Type*} (s : Finset ι) {g : ι → K → ℂ} (hg : ∀ i ∈ s, g i ∈ localSchwartz K) :
    nonarchFourier K ψ c (∑ i ∈ s, g i) = ∑ i ∈ s, nonarchFourier K ψ c (g i) := by
  ext y; simp only [nonarchFourier_def, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ ((hg i hi).1.continuous.mul
    (hψ.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
    (hg i hi).2.mul_right

/-- **Schwartz--Bruhat preservation:** the 1D self-dual local Fourier transform maps $C_c^\infty(K)$
into itself. -/
theorem nonarchFourier_mem_localSchwartz
    {ψ : AddChar K ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) : nonarchFourier K ψ c f ∈ localSchwartz K := by
  obtain ⟨n, s, hf_eq⟩ := exists_coset_sum_of_mem_localSchwartz hf
  rw [hf_eq, nonarchFourier_sum hψ c s fun a _ ↦ smul_coset_indicator_mem_localSchwartz a n (f a)]
  refine sum_mem fun a _ ↦ ?_; rw [nonarchFourier_smul]; refine (localSchwartz K).smul_mem _ ?_
  have heq : nonarchFourier K ψ c ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) =
      (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2 - n) : ℝ) : ℂ) •
        (fun y : K ↦ ψ (a * y) * (valuationBall K (c - n)).indicator (fun _ ↦ (1 : ℂ)) y) := by
    ext y; rw [nonarchFourier_coset hc_triv hc_nontriv n a y, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact heq ▸ (localSchwartz K).smul_mem _ (mem_localSchwartz_char_mul_ball hc_triv hc_nontriv _ a)

/-- **1D local Fourier inversion at $0$:** $\int_K (\mathcal{F}_\psi f)(y)\,d\nu_K(y) = f(0)$. -/
theorem integral_nonarchFourier_selfDualAddHaar
    {ψ : AddChar K ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    ∫ y : K, nonarchFourier K ψ c f y ∂(selfDualAddHaar K c) = f 0 := by
  obtain ⟨n, s, hf_eq⟩ := exists_coset_sum_of_mem_localSchwartz hf
  conv_lhs =>
    rw [hf_eq, nonarchFourier_sum hψ c s fun a _ ↦ smul_coset_indicator_mem_localSchwartz a n (f a)]
  simp_rw [Finset.sum_apply]
  rw [integral_finsetSum s fun a _ ↦ localSchwartz_integrable (selfDualAddHaar K c)
    (nonarchFourier_mem_localSchwartz hψ hc_triv hc_nontriv
      (smul_coset_indicator_mem_localSchwartz a n (f a)))]
  conv_rhs => rw [hf_eq, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [nonarchFourier_smul]; simp_rw [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul]; congr 1
  simp_rw [nonarchFourier_coset hc_triv hc_nontriv n a, mul_assoc]; rw [integral_const_mul]
  have hind (y : K) : ψ (a * y) * (valuationBall K (c - n)).indicator (fun _ ↦ (1 : ℂ)) y =
      (valuationBall K (c - n)).indicator (fun y ↦ ψ (y * a)) y := by
    by_cases hy : y ∈ valuationBall K (c - n)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one, mul_comm]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  simp_rw [hind]
  rw [integral_indicator (isOpen_valuationBall (c - n)).measurableSet,
    setIntegral_ball_addChar hc_triv hc_nontriv (c - n) a, show c - (c - n) = n by ring]
  have hm0 : a ∈ valuationBall K n ↔ (0 : K) ∈ a +ᵥ valuationBall K n := by
    simp only [mem_vadd_set, vadd_eq_add]
    exact ⟨fun ha ↦ ⟨-a, neg_mem_valuationBall ha, add_neg_cancel a⟩,
      fun ⟨_, hu, hau⟩ ↦ (eq_neg_of_add_eq_zero_left hau) ▸ neg_mem_valuationBall hu⟩
  by_cases ha : a ∈ valuationBall K n
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hm0.mp ha), ← Complex.ofReal_mul,
      ← Real.rpow_add (q_pos (K := K)),
      show ((c : ℝ) / 2 - (n : ℝ)) + ((c : ℝ) / 2 - ((c - n : ℤ) : ℝ)) = 0 by push_cast; ring,
      Real.rpow_zero, Complex.ofReal_one]
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (mt hm0.mpr ha), mul_zero]

section WithMulHaar
variable [MeasurableSpace Kˣ] [BorelSpace Kˣ]

/-- Evaluating the unramified local zeta integral of $\mathcal{F}_\psi f$ at $s = 1$ gives $f(0)$.
-/
theorem nonarchLocalZeta_fourier_one
    {ψ : AddChar K ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    nonarchLocalZeta K c (nonarchFourier K ψ c f) 1 1 = f 0 := by
  rw [nonarchLocalZeta_def]
  simp only [MonoidHom.one_apply, Units.val_one, mul_one, Complex.cpow_one]
  rw [integral_mul_normalizedAbsoluteValue_tateMulHaar_eq_integral_selfDualAddHaar c
      (nonarchFourier_mem_localSchwartz hψ hc_triv hc_nontriv hf),
    integral_nonarchFourier_selfDualAddHaar hψ hc_triv hc_nontriv hf]

private lemma setIntegral_shell_addChar {ψ : AddChar K ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1) (a : K) (m : ℤ) :
    ∫ u in valuationShell K m, ψ (a * (u : K)) ∂(tateMulHaar K c) =
      (((Nat.card 𝓀[K] : ℝ) ^ m : ℝ) : ℂ) *
        (((valuationBall K (c - m)).indicator
            (fun _ ↦ (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2 - m) : ℝ) : ℂ)) a) -
         ((valuationBall K (c - (m + 1))).indicator
            (fun _ ↦ (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2 - (m + 1 : ℤ)) : ℝ) : ℂ)) a)) := by
  have hsph : IsOpen (valuationSphere K m) :=
    valuationSphere_eq_sdiff (K := K) m ▸
      (isOpen_valuationBall m).sdiff (isCompact_valuationBall (m + 1)).isClosed
  have hcont : Continuous (fun x : K ↦ ψ (a * x)) := hψ.comp (continuous_const.mul continuous_id)
  have hcomp :=
    integral_mul_abs_tateMulHaar_eq_selfDualAddHaar
      (K := K) (g := (valuationSphere K m).indicator fun x ↦ ψ (a * x)) c
      (hcont.aestronglyMeasurable.indicator hsph.measurableSet)
  rw [integral_indicator hsph.measurableSet] at hcomp
  have heq : ∫ u in valuationShell K m, ψ (a * (u : K)) ∂(tateMulHaar K c) =
      (((Nat.card 𝓀[K] : ℝ) ^ m : ℝ) : ℂ) *
        ∫ x in valuationSphere K m, ψ (a * x) ∂(selfDualAddHaar K c) := by
    rw [← hcomp, ← integral_const_mul, ← integral_indicator (isOpen_valuationShell m).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    by_cases hu : u ∈ valuationShell K m
    · rw [Set.indicator_of_mem hu,
        Set.indicator_of_mem (coe_mem_valuationSphere_iff_mem_valuationShell.mpr hu),
        normalizedAbsoluteValue_of_mem_valuationShell hu, mul_left_comm, ← Complex.ofReal_mul,
        ← zpow_add₀ (q_pos (K := K)).ne', add_neg_cancel, zpow_zero, Complex.ofReal_one,
        mul_one]
    · rw [Set.indicator_of_notMem hu,
        Set.indicator_of_notMem (mt coe_mem_valuationSphere_iff_mem_valuationShell.mp hu),
        zero_mul, mul_zero]
  rw [heq]; congr 1
  rw [valuationSphere_eq_sdiff, setIntegral_sdiff (isOpen_valuationBall (m + 1)).measurableSet
    (hcont.continuousOn.integrableOn_compact (isCompact_valuationBall m))
    (valuationBall_antitone (by omega))]
  simp_rw [mul_comm a]
  rw [setIntegral_ball_addChar hc_triv hc_nontriv m a,
    setIntegral_ball_addChar hc_triv hc_nontriv (m + 1) a]

private lemma funcEq_ball {ψ : AddChar K ℂ} {c : ℤ}
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1) (n : ℤ)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    nonarchLocalZeta K c ((valuationBall K n).indicator fun _ ↦ (1 : ℂ)) 1 s =
      rhoNonarchUnramified K c s * nonarchLocalZeta K c
        (nonarchFourier K ψ c ((valuationBall K n).indicator fun _ ↦ (1 : ℂ))) 1 (1 - s) := by
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := q_ne0 (K := K)
  have h1s : 1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1) ≠ 0 :=
    one_sub_residueCard_cpow_ne_zero (by simp [hs1])
  have hF : nonarchFourier K ψ c ((valuationBall K n).indicator fun _ ↦ (1 : ℂ)) =
      (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2 - n) : ℝ) : ℂ) •
        ((valuationBall K (c - n)).indicator fun _ ↦ (1 : ℂ)) := by
    ext y; have h1 := nonarchFourier_coset hc_triv hc_nontriv n 0 y
    rw [show (0 : K) +ᵥ valuationBall K n = valuationBall K n by simp, zero_mul,
      AddChar.map_zero_eq_one, mul_one] at h1
    rw [h1, Pi.smul_apply, smul_eq_mul]
  rw [hF, nonarchLocalZeta_smul, nonarchLocalZeta_valuationBall_indicator c n hs0,
    nonarchLocalZeta_valuationBall_indicator c (c - n) (by simp [hs1]), rhoNonarchUnramified_def,
    localEulerFactor_def, localEulerFactor_def, show -(1 - s) = s - 1 by ring,
    ofReal_rpow_q, ofReal_rpow_q]
  have hexp : (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * (s - 1 / 2)) *
      (Nat.card 𝓀[K] : ℂ) ^ (((c : ℝ) / 2 - (n : ℝ) : ℝ) : ℂ) *
      (Nat.card 𝓀[K] : ℂ) ^ (((c : ℝ) / 2 : ℝ) : ℂ) *
      (Nat.card 𝓀[K] : ℂ) ^ (-((c - n : ℤ) : ℂ) * (1 - s)) =
      (Nat.card 𝓀[K] : ℂ) ^ (((c : ℝ) / 2 : ℝ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (-(n : ℂ) * s) := by
    rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq,
      ← Complex.cpow_add _ _ hq]; congr 1; push_cast; ring
  have hcancel : (1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1)) / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) *
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1))⁻¹ = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := by
    field_simp [h1s]
  calc (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (((c : ℝ) / 2 : ℝ) : ℂ) *
        (Nat.card 𝓀[K] : ℂ) ^ (-(n : ℂ) * s) * (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹
    _ = (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) *
          ((Nat.card 𝓀[K] : ℂ) ^ (((c : ℝ) / 2 : ℝ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (-(n : ℂ) * s)) *
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := by ring
    _ = _ := by rw [← hexp, ← hcancel]; ring

private lemma funcEq_coset_notMem {ψ : AddChar K ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {n : ℤ} {a : K} (ha : a ∉ valuationBall K n) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    nonarchLocalZeta K c ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) 1 s =
      rhoNonarchUnramified K c s * nonarchLocalZeta K c
        (nonarchFourier K ψ c ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ))) 1 (1 - s) := by
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := q_ne0 (K := K)
  have h1s_re : 0 < (1 - s).re := by simp [hs1]
  have h1s : 1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1) ≠ 0 :=
    one_sub_residueCard_cpow_ne_zero (by simp [hs1])
  have hs_ne : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) ≠ 0 :=
    one_sub_residueCard_cpow_ne_zero (by simp [hs0])
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ zero_mem_valuationBall n)
  set k : ℤ := (normalizedValuation K (Units.mk0 a ha0)).toAdd
  have hk_lt : k < n := by_contra fun hge ↦
    ha (Units.val_mk0 ha0 ▸ coe_units_mem_valuationBall_iff.mpr (not_lt.mp hge))
  set m₀ : ℤ := c - k
  have hlhs : nonarchLocalZeta K c ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) 1 s =
      (Nat.card 𝓀[K] : ℂ) ^ ((c : ℂ) / 2 - (n : ℂ) + (k : ℂ) - (k : ℂ) * s) := by
    have habs (u : Kˣ) (hu : (u : K) ∈ a +ᵥ valuationBall K n) :
        (normalizedAbsoluteValue K (u : K) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-k : ℤ) := by
      rcases hu with ⟨v, hv, huv⟩; change a + v = (u : K) at huv
      have ha_eq : normalizedAbsoluteValue K a = (Nat.card 𝓀[K] : ℚ≥0) ^ (-k) := by
        simpa [k] using normalizedAbsoluteValue_coe (K := K) (Units.mk0 a ha0)
      have hlt : normalizedAbsoluteValue K v < normalizedAbsoluteValue K a := ha_eq ▸
        (mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hv).trans_lt (zpow_lt_zpow_right₀
          (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])) (by omega))
      have h2 := isNonarchimedean_normalizedAbsoluteValue (a + v) (-v)
      rw [add_neg_cancel_right, normalizedAbsoluteValue_neg] at h2
      have heq : normalizedAbsoluteValue K (u : K) = (Nat.card 𝓀[K] : ℚ≥0) ^ (-k) :=
        ha_eq ▸ huv ▸ le_antisymm
          ((isNonarchimedean_normalizedAbsoluteValue a v).trans (max_le le_rfl hlt.le))
          ((le_max_iff.mp h2).resolve_right hlt.not_ge)
      rw [heq, NNRat.cast_zpow, NNRat.cast_natCast]
    have hc (u : Kˣ) : (a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) (u : K) *
          ((1 : Kˣ →* ℂˣ) u : ℂ) * ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s =
        (Nat.card 𝓀[K] : ℂ) ^ (-(k : ℂ) * (s - 1)) *
          ((a +ᵥ valuationBall K n).indicator (fun _ ↦ (1 : ℂ)) (u : K) *
            ((normalizedAbsoluteValue K u : ℝ) : ℂ)) := by
      simp only [MonoidHom.one_apply, Units.val_one, mul_one]
      by_cases hu : (u : K) ∈ a +ᵥ valuationBall K n
      · rw [Set.indicator_of_mem hu, one_mul, one_mul, habs u hu, ofReal_zpow_residueCard_cpow,
          Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_intCast,
          ← Complex.cpow_add _ _ hq]; congr 1; push_cast; ring
      · rw [Set.indicator_of_notMem hu, zero_mul, zero_mul, mul_zero]
    rw [nonarchLocalZeta_def, integral_congr_ae (Eventually.of_forall hc), integral_const_mul,
      integral_mul_normalizedAbsoluteValue_tateMulHaar_eq_integral_selfDualAddHaar c
        (localSchwartz_indicator_isCompact_isOpen ((isCompact_valuationBall n).vadd a)
          ((isOpen_valuationBall n).vadd a) 1),
      integral_indicator_const _ ((isOpen_valuationBall n).vadd a).measurableSet, Measure.real,
      measure_vadd, ← Measure.real, selfDualAddHaar_real_valuationBall, Complex.real_smul, mul_one,
      ofReal_rpow_q, ← Complex.cpow_add _ _ hq]; congr 1; push_cast; ring
  set g : K → ℂ := fun y ↦ ψ (a * y) * ((valuationBall K (c - n)).indicator (fun _ ↦ (1 : ℂ)) y -
      (valuationBall K m₀).indicator (fun _ ↦ (1 : ℂ)) y)
  have hg : g ∈ localSchwartz K :=
    (show g = (fun y ↦ ψ (a * y) * (valuationBall K (c - n)).indicator (fun _ ↦ 1) y) -
        fun y ↦ ψ (a * y) * (valuationBall K m₀).indicator (fun _ ↦ 1) y by
          ext y; simp [g, mul_sub]) ▸
      sub_mem (mem_localSchwartz_char_mul_ball hc_triv hc_nontriv (c - n) a)
        (mem_localSchwartz_char_mul_ball hc_triv hc_nontriv m₀ a)
  have hF : nonarchFourier K ψ c ((a +ᵥ valuationBall K n).indicator fun _ ↦ (1 : ℂ)) =
      (((Nat.card 𝓀[K] : ℝ) ^ ((c : ℝ) / 2 - n) : ℝ) : ℂ) •
        (g + (valuationBall K m₀).indicator fun _ ↦ (1 : ℂ)) := by
    ext y; rw [nonarchFourier_coset hc_triv hc_nontriv n a y, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, mul_assoc]; congr 1; dsimp only [g]
    by_cases hy : y ∈ valuationBall K m₀
    · rw [Set.indicator_of_mem hy,
        (mem_ball_sub_iff_addChar_eq_one (K := K) hc_triv hc_nontriv k y).mpr hy a
          (Units.val_mk0 ha0 ▸ coe_units_mem_valuationBall_iff.mpr le_rfl),
        one_mul, mul_sub, one_mul]
      ring
    · rw [Set.indicator_of_notMem hy, sub_zero, add_zero]
  have hpunc : nonarchLocalZeta K c g 1 (1 - s) =
      -((Nat.card 𝓀[K] : ℂ) ^ ((c : ℂ) / 2 + (m₀ : ℂ) * (s - 1) - s)) := by
    have ha_iff (m : ℤ) : a ∈ valuationBall K (c - m) ↔ m₀ ≤ m := by
      have := coe_units_mem_valuationBall_iff (n := c - m) (u := Units.mk0 a ha0)
      rw [Units.val_mk0] at this; rw [this]; change c - m ≤ k ↔ c - k ≤ m; omega
    have hcongr (m : ℤ) (h1 : c - n ≤ m) (h2 : m < m₀) :
        EqOn (fun u : Kˣ ↦ g (u : K) * ((1 : Kˣ →* ℂˣ) u : ℂ) *
            ((normalizedAbsoluteValue K u : ℝ) : ℂ) ^ (1 - s))
          (fun u : Kˣ ↦ (Nat.card 𝓀[K] : ℂ) ^ (-(m : ℂ) * (1 - s)) * ψ (a * (u : K)))
          (valuationShell K m) := fun u hu ↦ by
      dsimp only [g]; have hu' : (normalizedValuation K u).toAdd = m := hu
      have hu1 : (u : K) ∈ valuationBall K (c - n) :=
        coe_units_mem_valuationBall_iff.mpr (by omega)
      have hu2 : (u : K) ∉ valuationBall K m₀ := fun h ↦ by
        have := coe_units_mem_valuationBall_iff.mp h; omega
      simp only [Set.indicator_of_mem hu1, Set.indicator_of_notMem hu2, sub_zero, mul_one,
        MonoidHom.one_apply, Units.val_one]
      rw [cpow_normalizedAbsoluteValue_of_mem_valuationShell hu (1 - s)]; ring
    rw [← nonarchLocalZetaRamified_eq_of_re_pos c hg continuous_const (fun _ ↦ by simp) h1s_re,
      nonarchLocalZetaRamified_def, tsum_eq_single (m₀ - 1)]
    · rw [setIntegral_congr_fun (isOpen_valuationShell (m₀ - 1)).measurableSet
          (hcongr _ (by omega) (by omega)), integral_const_mul,
        setIntegral_shell_addChar hψ hc_triv hc_nontriv a (m₀ - 1),
        Set.indicator_of_notMem (mt (ha_iff (m₀ - 1)).mp (by omega)),
        Set.indicator_of_mem ((ha_iff (m₀ - 1 + 1)).mpr (by omega)), zero_sub, mul_neg, mul_neg]
      congr 1; rw [ofReal_rpow_q, Complex.ofReal_zpow, Complex.ofReal_natCast,
        ← Complex.cpow_intCast, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
      congr 1; push_cast; ring
    · intro m hm
      by_cases hr : c - n ≤ m ∧ m < m₀
      · rw [setIntegral_congr_fun (isOpen_valuationShell m).measurableSet (hcongr m hr.1 hr.2),
          integral_const_mul, setIntegral_shell_addChar hψ hc_triv hc_nontriv a m,
          Set.indicator_of_notMem (mt (ha_iff m).mp (by omega)),
          Set.indicator_of_notMem (mt (ha_iff (m + 1)).mp (by omega)), sub_self, mul_zero, mul_zero]
      · refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
        have hu' : (normalizedValuation K u).toAdd = m := hu
        rw [not_and_or, not_le, not_lt] at hr
        rcases hr with hlt | hge
        · simp [g, show (u : K) ∉ valuationBall K (c - n) from fun h ↦ by
              have := coe_units_mem_valuationBall_iff.mp h; omega,
            show (u : K) ∉ valuationBall K m₀ from fun h ↦ by
              have := coe_units_mem_valuationBall_iff.mp h; omega]
        · simp [g, coe_units_mem_valuationBall_iff.mpr
              (by omega : c - n ≤ (normalizedValuation K u).toAdd),
            coe_units_mem_valuationBall_iff.mpr (by omega : m₀ ≤ (normalizedValuation K u).toAdd)]
  rw [hlhs, hF, nonarchLocalZeta_smul, nonarchLocalZeta_add_re_pos c hg
      (localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall m₀)
        (isOpen_valuationBall m₀) 1) h1s_re,
    hpunc, nonarchLocalZeta_valuationBall_indicator c m₀ h1s_re, rhoNonarchUnramified_def,
    localEulerFactor_def, show -(1 - s) = s - 1 by ring, ofReal_rpow_q, ofReal_rpow_q]
  set B : ℂ := (Nat.card 𝓀[K] : ℂ) ^ ((c : ℂ) / 2 + (m₀ : ℂ) * (s - 1))
  have hB1 : (Nat.card 𝓀[K] : ℂ) ^ ((c : ℂ) / 2 + (m₀ : ℂ) * (s - 1) - s) =
      B * (Nat.card 𝓀[K] : ℂ) ^ (-s) := by rw [sub_eq_add_neg, Complex.cpow_add _ _ hq]
  have hB2 : (Nat.card 𝓀[K] : ℂ) ^ (((c : ℝ) / 2 : ℝ) : ℂ) *
      (Nat.card 𝓀[K] : ℂ) ^ (-(m₀ : ℂ) * (1 - s)) = B := by
    rw [← Complex.cpow_add _ _ hq]; congr 1; push_cast; ring
  have hcomb : -(B * (Nat.card 𝓀[K] : ℂ) ^ (-s)) +
      (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * B * (1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1))⁻¹ =
      B * ((1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) / (1 - (Nat.card 𝓀[K] : ℂ) ^ (s - 1))) := by
    have hprod : (Nat.card 𝓀[K] : ℂ) ^ (-s) * (Nat.card 𝓀[K] : ℂ) ^ (s - 1) =
        (Nat.card 𝓀[K] : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hq, show -s + (s - 1) = -1 by ring, Complex.cpow_neg_one]
    refine mul_right_cancel₀ h1s ?_
    rw [add_mul, mul_assoc ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * B), inv_mul_cancel₀ h1s, mul_one,
      mul_assoc B, div_mul_cancel₀ _ h1s]; linear_combination B * hprod
  have hexp : (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * (s - 1 / 2)) *
      (Nat.card 𝓀[K] : ℂ) ^ (((c : ℝ) / 2 - (n : ℝ) : ℝ) : ℂ) * B =
      (Nat.card 𝓀[K] : ℂ) ^ ((c : ℂ) / 2 - (n : ℂ) + (k : ℂ) - (k : ℂ) * s) := by
    dsimp only [B, m₀]; rw [← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
    congr 1; push_cast; ring
  rw [hB1, mul_assoc (1 - (Nat.card 𝓀[K] : ℂ)⁻¹), hB2, hcomb, ← hexp]
  field_simp [h1s, hs_ne]

/-- **Unramified non-archimedean local functional equation:** for $f \in C_c^\infty(K)$ and
$0 < \mathrm{Re}(s) < 1$,
$Z_K(f, 1, s) = \rho_K(s)\,Z_K(\mathcal{F}_\psi f, 1, 1 - s)$. -/
theorem nonarchLocalZeta_funcEq_unramified
    {ψ : AddChar K ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    nonarchLocalZeta K c f 1 s =
      rhoNonarchUnramified K c s * nonarchLocalZeta K c (nonarchFourier K ψ c f) 1 (1 - s) := by
  obtain ⟨n, s₀, hf_eq⟩ := exists_coset_sum_of_mem_localSchwartz hf
  have hsum (t : Finset K) (g : K → K → ℂ) (hg : ∀ i ∈ t, g i ∈ localSchwartz K)
      {w : ℂ} (hw : 0 < w.re) :
      nonarchLocalZeta K c (∑ i ∈ t, g i) 1 w = ∑ i ∈ t, nonarchLocalZeta K c (g i) 1 w := by
    rw [nonarchLocalZeta_def]; simp_rw [Finset.sum_apply, Finset.sum_mul, nonarchLocalZeta_def]
    exact integral_finsetSum t fun i hi ↦
      integrable_nonarchLocalZeta_of_re_pos c (hg i hi) continuous_const (fun _ ↦ by simp) hw
  rw [hf_eq, hsum s₀ _ (fun a _ ↦ smul_coset_indicator_mem_localSchwartz a n (f a)) hs0,
    nonarchFourier_sum hψ c s₀ fun a _ ↦ smul_coset_indicator_mem_localSchwartz a n (f a),
    hsum s₀ _ (fun a _ ↦ nonarchFourier_mem_localSchwartz hψ hc_triv hc_nontriv
      (smul_coset_indicator_mem_localSchwartz a n (f a))) (by simp [hs1]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [nonarchLocalZeta_smul, nonarchFourier_smul, nonarchLocalZeta_smul, mul_left_comm]; congr 1
  by_cases ha : a ∈ valuationBall K n
  · have heq : a +ᵥ valuationBall K n = valuationBall K n := by
      ext x; simp only [mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ add_mem_valuationBall ha hu,
        fun hx ↦ ⟨x + -a, add_mem_valuationBall hx (neg_mem_valuationBall ha), by abel⟩⟩
    rw [heq]; exact funcEq_ball hc_triv hc_nontriv n hs0 hs1
  · exact funcEq_coset_notMem hψ hc_triv hc_nontriv ha hs0 hs1

/-- **Residue factorization:**
$\mathrm{Res}_{s=0}\,Z_K(f, 1, s) = \mathrm{Res}_{s=0}\,\rho_K(s)\,Z_K(\mathcal{F}_\psi f, 1, 1)$.
-/
theorem residue_nonarchLocalZetaMeromorphic_eq_mul
    {ψ : AddChar K ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1)
    {f : K → ℂ} (hf : f ∈ localSchwartz K) :
    TauCeti.Contour.residue (nonarchLocalZetaMeromorphic K c f) 0 =
      TauCeti.Contour.residue (rhoNonarchUnramified K c) 0 *
        nonarchLocalZeta K c (nonarchFourier K ψ c f) 1 1 := by
  rw [residue_nonarchLocalZetaMeromorphic_zero c hf, residue_rhoNonarchUnramified_zero K c,
    nonarchLocalZeta_fourier_one hψ hc_triv hc_nontriv hf]
end WithMulHaar
end WithAddHaar
end FourierAndFunctionalEquation

/-! ### Concrete Instantiations on Number-Field Completions and $\mathbb{Q}_p$ -/

section ConcreteInstantiations

/-- **Number-field finite-place residue formula:** on $F_v$,
$\mathrm{Res}_{s=0}\,Z_{F_v}(f, 1, s) = N(v)^{c/2}\,\frac{1 - N(v)^{-1}}{\log N(v)}\,f(0)$. -/
theorem residue_nonarchLocalZetaMeromorphic_adicCompletion_zero
    {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ]
    (c : ℤ) {f : v.adicCompletion F → ℂ} (hf : f ∈ localSchwartz (v.adicCompletion F)) :
    TauCeti.Contour.residue (nonarchLocalZetaMeromorphic (v.adicCompletion F) c f) 0 =
      (((Ideal.absNorm v.asIdeal : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ) *
        ((1 - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) / Complex.log (Ideal.absNorm v.asIdeal)) * f 0 := by
  rw [residue_nonarchLocalZetaMeromorphic_zero c hf,
    IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm v]

/-- **Number-field finite-place residue factorization:** on $F_v$,
$\mathrm{Res}_{s=0}\,Z_{F_v}(f, 1, s) = \mathrm{Res}_{s=0}\,\rho_{F_v}(s)\,Z_{F_v}(\hat f, 1, 1)$.
-/
theorem residue_nonarchLocalZetaMeromorphic_adicCompletion_eq_mul
    {F : Type*} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ]
    {ψ : AddChar (v.adicCompletion F) ℂ} {c : ℤ} (hψ : Continuous ψ)
    (hc_triv : ∀ z ∈ valuationBall (v.adicCompletion F) c, ψ z = 1)
    (hc_nontriv : ∃ x₀ ∈ valuationBall (v.adicCompletion F) (c - 1), ψ x₀ ≠ 1)
    {f : v.adicCompletion F → ℂ} (hf : f ∈ localSchwartz (v.adicCompletion F)) :
    TauCeti.Contour.residue (nonarchLocalZetaMeromorphic (v.adicCompletion F) c f) 0 =
      TauCeti.Contour.residue (rhoNonarchUnramified (v.adicCompletion F) c) 0 *
        nonarchLocalZeta (v.adicCompletion F) c
          (nonarchFourier (v.adicCompletion F) ψ c f) 1 1 :=
  residue_nonarchLocalZetaMeromorphic_eq_mul hψ hc_triv hc_nontriv hf

/-- **Concrete $p$-adic witness distinguishing $f(0)$ from $\hat f(0) = \int f$:**
$f = \mathbf{1}_{1 + p\mathbb{Z}_p} \in C_c^\infty(\mathbb{Q}_p)$ satisfies $f(0) = 0$ and
zero residue at $s = 0$, whereas $\int_{\mathbb{Q}_p} f\,d\mu_{\mathbb{Q}_p} = p^{-1} \ne 0$. -/
theorem padic_shifted_ball_witness (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ]
    (c : ℤ) :
    let f : ℚ_[p] → ℂ := ((1 : ℚ_[p]) +ᵥ valuationBall ℚ_[p] 1).indicator fun _ ↦ (1 : ℂ)
    f ∈ localSchwartz ℚ_[p] ∧ f 0 = 0 ∧
      TauCeti.Contour.residue (nonarchLocalZetaMeromorphic ℚ_[p] c f) 0 = 0 ∧
      ∫ x : ℚ_[p], f x ∂(localAddHaar ℚ_[p]) = (p : ℂ)⁻¹ ∧
      ∫ x : ℚ_[p], f x ∂(localAddHaar ℚ_[p]) ≠ 0 := by
  intro f
  have hf_mem : f ∈ localSchwartz ℚ_[p] :=
    localSchwartz_indicator_isCompact_isOpen ((isCompact_valuationBall 1).vadd 1)
      ((isOpen_valuationBall 1).vadd 1) 1
  have h0_not : (0 : ℚ_[p]) ∉ (1 : ℚ_[p]) +ᵥ valuationBall ℚ_[p] 1 := by
    rintro ⟨u, hu, hu1⟩; change (1 : ℚ_[p]) + u = 0 at hu1
    rw [eq_neg_of_add_eq_zero_right hu1, mem_valuationBall_iff_normalizedAbsoluteValue_le,
      normalizedAbsoluteValue_neg, map_one, _root_.Padic.natCard_residueField p, zpow_neg_one] at hu
    exact (inv_lt_one_of_one_lt₀
      (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℚ≥0) < p)).not_ge hu
  have hf0 : f 0 = 0 := Set.indicator_of_notMem h0_not _
  have hint : ∫ x : ℚ_[p], f x ∂(localAddHaar ℚ_[p]) = (p : ℂ)⁻¹ := by
    rw [integral_indicator_const _ ((isOpen_valuationBall 1).vadd 1).measurableSet, Measure.real,
      measure_vadd, localAddHaar_valuationBall, _root_.Padic.natCard_residueField p,
      ENNReal.zpow_neg, zpow_one, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
      mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact ⟨hf_mem, hf0, by rw [residue_nonarchLocalZetaMeromorphic_zero c hf_mem, hf0, mul_zero],
    hint, by rw [hint]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)⟩

/-- **Concrete $p$-adic simple-pole witness:**
$f = \mathbf{1}_{\mathbb{Z}_p} \in C_c^\infty(\mathbb{Q}_p)$ produces a simple pole at $s = 0$
with nonzero residue $p^{c/2}\,(1 - p^{-1}) / \log p$. -/
theorem padic_integer_ball_residue (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℚ_[p]ˣ] [BorelSpace ℚ_[p]ˣ] (c : ℤ) :
    let f : ℚ_[p] → ℂ := (valuationBall ℚ_[p] 0).indicator fun _ ↦ (1 : ℂ)
    f ∈ localSchwartz ℚ_[p] ∧
      meromorphicOrderAt (nonarchLocalZetaMeromorphic ℚ_[p] c f) 0 = -1 ∧
      TauCeti.Contour.residue (nonarchLocalZetaMeromorphic ℚ_[p] c f) 0 =
        (((p : ℝ) ^ ((c : ℝ) / 2) : ℝ) : ℂ) * ((1 - (p : ℂ)⁻¹) / Complex.log p) ∧
      TauCeti.Contour.residue (nonarchLocalZetaMeromorphic ℚ_[p] c f) 0 ≠ 0 := by
  intro f
  have hf_mem : f ∈ localSchwartz ℚ_[p] :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_valuationBall 0) (isOpen_valuationBall 0) 1
  have hf0 : f 0 = 1 := Set.indicator_of_mem (zero_mem_valuationBall 0) _
  have hres0 := residue_nonarchLocalZetaMeromorphic_zero (K := ℚ_[p]) c hf_mem
  rw [hf0, mul_one] at hres0
  exact ⟨hf_mem, (meromorphicOrderAt_nonarchLocalZetaMeromorphic_zero_eq_neg_one_iff c hf_mem).mpr
    (hf0 ▸ one_ne_zero), by rwa [_root_.Padic.natCard_residueField p] at hres0, by
      rw [hres0]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
        (q_pos (K := ℚ_[p])) _).ne')
        (div_ne_zero (one_sub_q_inv_ne0 (K := ℚ_[p]))
          (log_q_ne0 (K := ℚ_[p])))⟩

end ConcreteInstantiations

end TauCeti.IdelicZeta

end
