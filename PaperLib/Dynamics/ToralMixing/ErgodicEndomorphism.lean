module

public import PaperLib.Dynamics.ToralMixing.KatznelsonDiophantine
public import PaperLib.Dynamics.ToralMixing.MixingHierarchy
public import TauCeti.Dynamics.CatMap

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Double-Exponential Mixing for Ergodic Toral Endomorphisms and Higher-Rank Actions

This module combines the Fourier escape framework
(`PaperLib.Dynamics.ToralMixing.FourierEscape`), the mixing hierarchy
(`PaperLib.Dynamics.ToralMixing.MixingHierarchy`), and the spectral splitting / Katznelson
Diophantine estimate (`PaperLib.Dynamics.ToralMixing.KatznelsonDiophantine`) to prove
double-exponential mixing on analytic spaces $\mathcal{H}_\theta(\mathbb{T}^d)$ and quantitative
superexponential mixing on $C^\infty(\mathbb{T}^d)$ for every ergodic nonsingular integer toral
endomorphism $T \in \mathrm{M}(d, \mathbb{Z})$ with $\det T \ne 0$:

1. **Lind's Fourier escape argument**: combining norm equivalence on $E^u$, the unstable Jordan
   lower bound, and Katznelson's Diophantine lemma gives
   $|B^n k|_1 \ge c \, n^{-q} \Lambda^n |k|_1^{-r}$
   (`UnitAddTorus.exists_pow_mulVec_intL1Norm_lower_bound`) and the frequency gap
   `UnitAddTorus.exists_fourierGap_ergodic_matrixEndomorphism` at radius
   $R_n = a \, n^{-q/(r+1)} \Lambda^{n/(r+1)}$.
2. **Main theorem (double-exponential mixing)**: refined correlation decay
   `UnitAddTorus.torusCorrelation_le_ergodic_matrixEndomorphism`, double-exponential mixing for
   every $0 < \gamma < (\log \Lambda) / (r + 1)$
   (`UnitAddTorus.isDoubleExpMixingWith_ergodic_matrixEndomorphism`), and attainment of the
   boundary exponent $\gamma = (\log \Lambda) / (r + 1)$ when $q = 0$
   (`UnitAddTorus.isDoubleExpMixingWith_ergodic_matrixEndomorphism_of_jordanSlack_zero`).
3. **Quantitative $C^\infty$ superexponential mixing**:
   `UnitAddTorus.smooth_superexpMixing_ergodic_matrixEndomorphism` for every $\alpha > 0$ and
   integer $m > \alpha (r + 1) / \log \Lambda$.
4. **Higher-rank toral actions**: abstract orbit-growth-implies-mixing principle
   (`UnitAddTorus.torusSingleCorrelation_le_of_matrixOrbitGrowth`) and its specializations to
   higher-rank automorphism actions
   (`UnitAddTorus.torusSingleCorrelation_multiAutomorphism_le_of_orbitGrowth`) and nonsingular
   endomorphism actions (`UnitAddTorus.torusSingleCorrelation_multiEndomorphism_le_of_orbitGrowth`).
5. **Arnold's cat map witness**: exact spectral invariants of `TauCeti.catMap` ($r = 1$,
   $\Lambda = (3 + \sqrt{5}) / 2$, $q = 0$) and double-exponential mixing at
   $\gamma = \frac{1}{2} \log \frac{3 + \sqrt{5}}{2}$ (`UnitAddTorus.isDoubleExpMixingWith_catMap`).

## Main declarations

- `UnitAddTorus.mFourierCoeff_mFourier_matrixEndomorphism`,
  `UnitAddTorus.mFourierCoeff_mFourier_matrixEndomorphism_iterate`,
  `UnitAddTorus.exists_pow_mulVec_intL1Norm_lower_bound`,
  `UnitAddTorus.exists_fourierGap_ergodic_matrixEndomorphism`.
- `UnitAddTorus.torusCorrelation_le_ergodic_matrixEndomorphism`,
  `UnitAddTorus.isDoubleExpMixingWith_ergodic_matrixEndomorphism`,
  `UnitAddTorus.isDoubleExpMixingWith_ergodic_matrixEndomorphism_of_jordanSlack_zero`,
  `UnitAddTorus.smooth_superexpMixing_ergodic_matrixEndomorphism`.
- `UnitAddTorus.natL1Norm`, `UnitAddTorus.multiEndomorphismMatrix`,
  `UnitAddTorus.multiAutomorphismGL`,
  `UnitAddTorus.torusSingleCorrelation_le_of_matrixOrbitGrowth`,
  `UnitAddTorus.torusSingleCorrelation_multiAutomorphism_le_of_orbitGrowth`,
  `UnitAddTorus.torusSingleCorrelation_multiEndomorphism_le_of_orbitGrowth`.
- `UnitAddTorus.charpoly_toComplexMatrix_catMap`, `UnitAddTorus.minpoly_toComplexMatrix_catMap`,
  `UnitAddTorus.csMinpoly_catMap`, `UnitAddTorus.uMinpoly_catMap`, `UnitAddTorus.csDegree_catMap`,
  `UnitAddTorus.minUnstableModulus_catMap`, `UnitAddTorus.unstableJordanSlack_catMap`,
  `UnitAddTorus.isDoubleExpMixingWith_catMap`, `UnitAddTorus.isDoubleExpMixingWith_catMapGL`.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory Polynomial Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace UnitAddTorus

/-! ### 1. Lind's Fourier Escape Argument -/

section LindArgument

private lemma norm_coe_int_le_intL1Norm {d : ℕ} (k : Fin d → ℤ) :
    ‖(fun i : Fin d ↦ (k i : ℂ))‖ ≤ (intL1Norm k : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg (intL1Norm k))).mpr fun i ↦ ?_
  rw [Complex.norm_intCast]
  have h1 : (|(k i : ℝ)| : ℝ) = ((k i).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [h1]
  exact_mod_cast natAbs_le_intL1Norm k i

private lemma complexMatrix_pow_mulVec_coe {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (n : ℕ)
    (k : Fin d → ℤ) :
    (toComplexMatrix B ^ n) *ᵥ (fun i ↦ (k i : ℂ)) = fun i ↦ (((B ^ n) *ᵥ k) i : ℂ) := by
  ext i
  rw [← toComplexMatrix_pow]
  simp [Matrix.mulVec, dotProduct]

/-- Fourier matrix coefficient of a toral matrix endomorphism is the Kronecker delta
$\delta_{M^{\mathsf{t}} k, j}$. -/
theorem mFourierCoeff_mFourier_matrixEndomorphism {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (k j : Fin d → ℤ) :
    mFourierCoeff (fun z ↦ mFourier k (matrixEndomorphism M z)) j =
      if Mᵀ *ᵥ k = j then 1 else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hfn :
      (fun z : UnitAddTorus (Fin d) ↦ mFourier (-j) z • mFourier k (matrixEndomorphism M z)) =
        fun z ↦ mFourier (Mᵀ *ᵥ k - j) z := by
    ext z
    rw [mFourier_matrixEndomorphism, smul_eq_mul, sub_eq_add_neg, mFourier_add, mul_comm]
  rw [hfn, TauCeti.UnitAddTorus.integral_mFourier]
  by_cases h : Mᵀ *ᵥ k = j
  · simp [h]
  · have hne : Mᵀ *ᵥ k - j ≠ 0 := sub_ne_zero.mpr h
    simp [h, hne]

/-- Iterated Fourier matrix coefficient of a toral matrix endomorphism is
$\delta_{(T^{\mathsf{t}})^n k, j}$. -/
theorem mFourierCoeff_mFourier_matrixEndomorphism_iterate {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (n : ℕ) (k j : Fin d → ℤ) :
    mFourierCoeff (fun z ↦ mFourier k ((matrixEndomorphism T)^[n] z)) j =
      if (Tᵀ ^ n) *ᵥ k = j then 1 else 0 := by
  have heq : (fun z : UnitAddTorus (Fin d) ↦ mFourier k ((matrixEndomorphism T)^[n] z)) =
      fun z ↦ mFourier k (matrixEndomorphism (T ^ n) z) := by
    ext z; rw [matrixEndomorphism_iterate]
  rw [heq, mFourierCoeff_mFourier_matrixEndomorphism, Matrix.transpose_pow]

/-- **Combined lower bound along dual orbits.** For an ergodic nonsingular integer toral
endomorphism $T$ on $\mathbb{T}^d$ ($d \ge 1$) with $B = T^{\mathsf{t}}$, there exists $c > 0$
such that
$$|B^n k|_1 \ge c \, n^{-q} \Lambda^n |k|_1^{-r}$$
for all nonzero $k \in \mathbb{Z}^d$ and all $n \ge 1$. -/
theorem exists_pow_mulVec_intL1Norm_lower_bound {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin d) (Fin d) ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus (Fin d)))) :
    ∃ c > 0, ∀ k : Fin d → ℤ, k ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      c * (n : ℝ) ^ (-(unstableJordanSlack Tᵀ : ℝ)) * (minUnstableModulus Tᵀ) ^ n *
        (intL1Norm k : ℝ) ^ (-(csDegree Tᵀ : ℝ)) ≤ (intL1Norm ((Tᵀ ^ n) *ᵥ k) : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set B := Tᵀ
  set r := csDegree B
  set q := unstableJordanSlack B
  set Λ := minUnstableModulus B
  have hu : uSubspace B ≠ ⊥ := uSubspace_ne_bot_of_ergodic hT herg
  have hΛ : 0 < Λ := zero_lt_one.trans (one_lt_minUnstableModulus_of_uSubspace_ne_bot hu)
  obtain ⟨C₁, hC₁, hproj⟩ := exists_pos_mul_norm_uProj_le B
  obtain ⟨Cu, hCu, hunst⟩ := exists_unstable_pow_mulVec_lower_bound hu
  obtain ⟨cK, hcK, hkatz⟩ := exists_katznelson_lower_bound
    (show B.det ≠ 0 by rwa [Matrix.det_transpose])
    ((ergodic_matrixEndomorphism_iff_no_rootOfUnity_eigenvalue hT).mp herg)
  refine ⟨C₁ * Cu * cK, by positivity, fun k hk n hn ↦ ?_⟩
  let kℂ : Fin d → ℂ := fun i ↦ (k i : ℂ)
  have hk_norm_pos : 0 < ‖kℂ‖ := by
    obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
    have hi_pos : (0 : ℝ) < ‖kℂ i‖ := by
      dsimp [kℂ]; rw [Complex.norm_intCast]; exact abs_pos.mpr (Int.cast_ne_zero.mpr hi)
    exact lt_of_lt_of_le hi_pos (norm_le_pi_norm kℂ i)
  have hrpow_le : (intL1Norm k : ℝ) ^ (-(r : ℝ)) ≤ ‖kℂ‖ ^ (-(r : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hk_norm_pos (norm_coe_int_le_intL1Norm k)
      (neg_nonpos.mpr (Nat.cast_nonneg r))
  have h1 : C₁ * ‖uProj B ((toComplexMatrix B ^ n) *ᵥ kℂ)‖ ≤
      (intL1Norm ((B ^ n) *ᵥ k) : ℝ) := by
    refine (hproj ((toComplexMatrix B ^ n) *ᵥ kℂ)).trans ?_
    rw [complexMatrix_pow_mulVec_coe]
    exact norm_coe_int_le_intL1Norm ((B ^ n) *ᵥ k)
  have h2 := hunst (uProj B kℂ) (uProj_mem B kℂ) n hn
  rw [← uProj_pow_mulVec B n kℂ] at h2
  have h3 := hkatz k hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_nn : 0 ≤ (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n := by positivity
  calc (C₁ * Cu * cK) * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n * (intL1Norm k : ℝ) ^ (-(r : ℝ))
      ≤ (C₁ * Cu * cK) * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n * ‖kℂ‖ ^ (-(r : ℝ)) := by gcongr
    _ = C₁ * (Cu * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n * (cK * ‖kℂ‖ ^ (-(r : ℝ)))) := by ring
    _ ≤ C₁ * (Cu * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n * ‖uProj B kℂ‖) := by gcongr
    _ ≤ C₁ * ‖uProj B ((toComplexMatrix B ^ n) *ᵥ kℂ)‖ := mul_le_mul_of_nonneg_left h2 hC₁.le
    _ ≤ (intL1Norm ((B ^ n) *ᵥ k) : ℝ) := h1

/-- **Lind's Fourier escape lemma (`\label{d-dim:Lind's argument}`).**
For an ergodic nonsingular integer toral endomorphism $T$ on $\mathbb{T}^d$ ($d \ge 1$) with
$r = \mathrm{csDegree}(T^{\mathsf{t}})$, $\Lambda = \mathrm{minUnstableModulus}(T^{\mathsf{t}})$,
and $q = \mathrm{unstableJordanSlack}(T^{\mathsf{t}})$, there exists $a > 0$ such that with
$$R_n = a \, n^{-q/(r+1)} \Lambda^{n/(r+1)},$$
the Fourier matrix entry $((T^n z)^k)_j$ vanishes whenever $0 < |k|_1 < R_n$ and
$0 < |j|_1 < R_n$ ($n \ge 1$). -/
theorem exists_fourierGap_ergodic_matrixEndomorphism {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin d) (Fin d) ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus (Fin d)))) :
    ∃ a > 0, ∀ n : ℕ, 1 ≤ n → ∀ k j : Fin d → ℤ,
      0 < intL1Norm k →
      (intL1Norm k : ℝ) < a * (n : ℝ) ^ (-(unstableJordanSlack Tᵀ : ℝ) / ((csDegree Tᵀ : ℝ) + 1)) *
        (minUnstableModulus Tᵀ) ^ ((n : ℝ) / ((csDegree Tᵀ : ℝ) + 1)) →
      0 < intL1Norm j →
      (intL1Norm j : ℝ) < a * (n : ℝ) ^ (-(unstableJordanSlack Tᵀ : ℝ) / ((csDegree Tᵀ : ℝ) + 1)) *
        (minUnstableModulus Tᵀ) ^ ((n : ℝ) / ((csDegree Tᵀ : ℝ) + 1)) →
      mFourierCoeff (fun z ↦ mFourier k ((matrixEndomorphism T)^[n] z)) j = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set B := Tᵀ
  set r := csDegree B
  set q := unstableJordanSlack B
  set Λ := minUnstableModulus B
  have hΛ : 0 < Λ := zero_lt_one.trans
    (one_lt_minUnstableModulus_of_uSubspace_ne_bot (uSubspace_ne_bot_of_ergodic hT herg))
  obtain ⟨c, hc, hbd⟩ := exists_pow_mulVec_intL1Norm_lower_bound hd hT herg
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  let a : ℝ := c ^ ((1 : ℝ) / ((r : ℝ) + 1))
  refine ⟨a, Real.rpow_pos_of_pos hc _, fun n hn k j hk_pos hk_lt _ hj_lt ↦ ?_⟩
  set R : ℝ := a * (n : ℝ) ^ (-(q : ℝ) / ((r : ℝ) + 1)) * Λ ^ ((n : ℝ) / ((r : ℝ) + 1))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR_pos : 0 < R := by dsimp [R, a]; positivity
  have hR_pow : R ^ (r + 1) = c * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n := by
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [← Real.rpow_natCast R (r + 1), hcast]
    dsimp [R, a]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hc.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hΛ.le,
      div_mul_cancel₀ _ hr1_pos.ne', div_mul_cancel₀ _ hr1_pos.ne', div_mul_cancel₀ _ hr1_pos.ne',
      Real.rpow_one, Real.rpow_natCast]
  have hk_ne : k ≠ 0 := intL1Norm_pos_iff.mp hk_pos
  have hk_rpos : (0 : ℝ) < (intL1Norm k : ℝ) := by exact_mod_cast hk_pos
  have hlow := hbd k hk_ne n hn
  have hR_le : R ≤ (intL1Norm ((B ^ n) *ᵥ k) : ℝ) := by
    have hmul :
        R * (intL1Norm k : ℝ) ^ r ≤ (intL1Norm ((B ^ n) *ᵥ k) : ℝ) * (intL1Norm k : ℝ) ^ r := by
      calc R * (intL1Norm k : ℝ) ^ r ≤ R * R ^ r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk_rpos.le hk_lt.le r) hR_pos.le
        _ = R ^ (r + 1) := by rw [pow_succ']
        _ = c * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n := hR_pow
        _ = (c * (n : ℝ) ^ (-(q : ℝ)) * Λ ^ n * (intL1Norm k : ℝ) ^ (-(r : ℝ))) *
              (intL1Norm k : ℝ) ^ r := by
            rw [Real.rpow_neg hk_rpos.le, Real.rpow_natCast]
            field_simp [(pow_pos hk_rpos r).ne']
        _ ≤ (intL1Norm ((B ^ n) *ᵥ k) : ℝ) * (intL1Norm k : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right hlow (pow_nonneg hk_rpos.le r)
    exact le_of_mul_le_mul_right hmul (pow_pos hk_rpos r)
  have hne : (B ^ n) *ᵥ k ≠ j := fun heq ↦ by
    rw [heq] at hR_le; exact not_lt.mpr hR_le hj_lt
  rw [mFourierCoeff_mFourier_matrixEndomorphism_iterate, ite_eq_right (fun h ↦ absurd h hne)]

end LindArgument

/-! ### 2. Double-Exponential Mixing and Smooth Superexponential Mixing -/

section ErgodicMixingMain

private lemma exists_const_mul_exp_le_rpow_mul_rpow {q : ℕ} {r Λ γ : ℝ} (hr : 0 ≤ r) (hΛ : 1 < Λ)
    (hγ_lt : γ < Real.log Λ / (r + 1)) :
    ∃ c₀ > 0, ∀ n : ℕ, 1 ≤ n →
      c₀ * Real.exp (γ * (n : ℝ)) ≤
        (n : ℝ) ^ (-(q : ℝ) / (r + 1)) * Λ ^ ((n : ℝ) / (r + 1)) := by
  have hr1 : 0 < r + 1 := by linarith
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  set δ : ℝ := Real.log Λ / (r + 1) - γ
  have hδ : 0 < δ := sub_pos.mpr hγ_lt
  set s : ℝ := Real.exp (-δ)
  have hs0 : 0 < s := Real.exp_pos _
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_pow_const_mul_const_pow_of_lt_one q hs0.le hs1)) 1 zero_lt_one
  let M : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    fun n ↦ (n : ℝ) ^ q * s ^ n
  let D : ℝ := max M 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD_bd (n : ℕ) : (n : ℝ) ^ q * s ^ n ≤ D := by
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (f := fun m : ℕ ↦ (m : ℝ) ^ q * s ^ m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
    · have hlt := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact hlt.le.trans (le_max_right _ _)
  refine ⟨D⁻¹, inv_pos.mpr hD_pos, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hq_le : (q : ℝ) / (r + 1) ≤ (q : ℝ) := div_le_self (Nat.cast_nonneg q) (by linarith)
  have hnrpow : (n : ℝ) ^ ((q : ℝ) / (r + 1)) ≤ (n : ℝ) ^ q := by
    rw [← Real.rpow_natCast (n : ℝ) q]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hq_le
  have hexp_eq : Real.exp (γ * (n : ℝ)) * (n : ℝ) ^ ((q : ℝ) / (r + 1)) /
      Λ ^ ((n : ℝ) / (r + 1)) = (n : ℝ) ^ ((q : ℝ) / (r + 1)) * s ^ n := by
    rw [Real.rpow_def_of_pos hΛ0, show s = Real.exp (-δ) from rfl, ← Real.exp_nat_mul,
      mul_comm (Real.exp (γ * (n : ℝ))), mul_div_assoc, ← Real.exp_sub]
    congr 1; congr 1; dsimp [δ]; ring
  have hratio : Real.exp (γ * (n : ℝ)) ≤
      D * ((n : ℝ) ^ (-(q : ℝ) / (r + 1)) * Λ ^ ((n : ℝ) / (r + 1))) := by
    have hle1 : (n : ℝ) ^ ((q : ℝ) / (r + 1)) * s ^ n ≤ D :=
      (mul_le_mul_of_nonneg_right hnrpow (pow_nonneg hs0.le n)).trans (hD_bd n)
    have hΛ_pow_pos : 0 < Λ ^ ((n : ℝ) / (r + 1)) := Real.rpow_pos_of_pos hΛ0 _
    have hnr_pos : 0 < (n : ℝ) ^ ((q : ℝ) / (r + 1)) := Real.rpow_pos_of_pos hn0 _
    have h2 : Real.exp (γ * (n : ℝ)) * (n : ℝ) ^ ((q : ℝ) / (r + 1)) ≤
        D * Λ ^ ((n : ℝ) / (r + 1)) := by
      rwa [← hexp_eq, div_le_iff₀ hΛ_pow_pos] at hle1
    have hneg_rpow : (n : ℝ) ^ (-(q : ℝ) / (r + 1)) = ((n : ℝ) ^ ((q : ℝ) / (r + 1)))⁻¹ := by
      rw [neg_div, Real.rpow_neg hn0.le]
    rw [hneg_rpow, mul_comm ((n : ℝ) ^ ((q : ℝ) / (r + 1)))⁻¹, ← mul_assoc, ← div_eq_mul_inv,
      le_div_iff₀ hnr_pos]
    exact h2
  calc D⁻¹ * Real.exp (γ * (n : ℝ))
      ≤ D⁻¹ * (D * ((n : ℝ) ^ (-(q : ℝ) / (r + 1)) * Λ ^ ((n : ℝ) / (r + 1)))) :=
        mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hD_pos.le)
    _ = (n : ℝ) ^ (-(q : ℝ) / (r + 1)) * Λ ^ ((n : ℝ) / (r + 1)) := by field_simp [hD_pos.ne']

/-- **Refined correlation decay for ergodic toral endomorphisms
(`\label{d-dim:ergodic auto is dem}`).**
For every ergodic integer matrix $T \in \mathrm{M}(d, \mathbb{Z})$ with $\det T \ne 0$ ($d \ge 1$)
and every $\theta \in (0, 1)$, there exist $C, \beta > 0$ such that
$$\mathcal{C}_{f, g}(n) \le C \exp\!\left(-\beta n^{-q/(r+1)} \Lambda^{n/(r+1)}\right)
\|f\|_\theta \|g\|_\theta$$
for all $f, g \in \mathcal{H}_\theta(\mathbb{T}^d)$ and all $n \ge 1$. -/
theorem torusCorrelation_le_ergodic_matrixEndomorphism {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin d) (Fin d) ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus (Fin d))))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∃ β > 0, ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : ℕ, 1 ≤ n →
        torusCorrelation (matrixEndomorphism T) f g n ≤
          C * Real.exp (-β * (n : ℝ) ^ (-(unstableJordanSlack Tᵀ : ℝ) / ((csDegree Tᵀ : ℝ) + 1)) *
            (minUnstableModulus Tᵀ) ^ ((n : ℝ) / ((csDegree Tᵀ : ℝ) + 1))) *
            analyticNorm θ f * analyticNorm θ g := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set B := Tᵀ
  set r := csDegree B
  set q := unstableJordanSlack B
  set Λ := minUnstableModulus B
  have hΛ : 0 < Λ := zero_lt_one.trans
    (one_lt_minUnstableModulus_of_uSubspace_ne_bot (uSubspace_ne_bot_of_ergodic hT herg))
  obtain ⟨a, ha, hgap⟩ := exists_fourierGap_ergodic_matrixEndomorphism hd hT herg
  have hη0 : 0 < θ ^ 2 := sq_pos_of_pos hθ0
  have hη1 : θ ^ 2 < 1 := by nlinarith
  let C : ℝ := Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d)
  have hC : 0 < C := Real.sqrt_pos.mpr (by
    have := torusGeomSum_pos hd hη0 hη1
    have := torusGeomTailConst_pos hd hη0 hη1
    positivity)
  have hlog : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let β : ℝ := (-Real.log θ) * a / (d : ℝ)
  refine ⟨C, hC, β, by positivity, fun f g hf hg n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set R : ℝ := a * (n : ℝ) ^ (-(q : ℝ) / ((r : ℝ) + 1)) * Λ ^ ((n : ℝ) / ((r : ℝ) + 1))
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hstep := torusSingleCorrelation_le_of_fourierGap hd
    ((measurePreserving_matrixEndomorphism hT).iterate n) hR_pos (hgap n hn) hθ0 hθ1 hf hg
  rw [← torusCorrelation_def] at hstep
  have hpow_eq : θ ^ (R / (d : ℝ)) =
      Real.exp (-β * (n : ℝ) ^ (-(q : ℝ) / ((r : ℝ) + 1)) * Λ ^ ((n : ℝ) / ((r : ℝ) + 1))) := by
    rw [Real.rpow_def_of_pos hθ0]
    congr 1; dsimp [β, R]; ring
  rwa [hpow_eq] at hstep

private lemma torusCorrelation_zero_le_analyticNorm {d : ℕ} (hd : 1 ≤ d)
    (T : UnitAddTorus (Fin d) → UnitAddTorus (Fin d))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) (hg : IsInAnalyticSpace θ g) :
    torusCorrelation T f g 0 ≤
      Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d) *
        θ ^ ((1 : ℝ) / (d : ℝ)) * analyticNorm θ f * analyticNorm θ g := by
  rw [torusCorrelation_def, Function.iterate_zero]
  exact torusSingleCorrelation_le_of_fourierGap hd (MeasurePreserving.id volume) zero_lt_one
    (fun k _ hk hk1 _ _ ↦ absurd (by exact_mod_cast hk : (1 : ℝ) ≤ (intL1Norm k : ℝ))
      (not_le.mpr hk1)) hθ0 hθ1 hf hg

/-- **Double-exponential mixing for ergodic toral endomorphisms
(`\label{d-dim:ergodic auto is dem}`).**
Every ergodic nonsingular integer toral endomorphism $T \in \mathrm{M}(d, \mathbb{Z})$ ($d \ge 1$)
is double exponentially mixing on $\mathcal{H}_\theta(\mathbb{T}^d)$ for every exponent
$0 < \gamma < (\log \Lambda) / (r + 1)$. -/
theorem isDoubleExpMixingWith_ergodic_matrixEndomorphism {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin d) (Fin d) ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus (Fin d))))
    {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_lt : γ < Real.log (minUnstableModulus Tᵀ) / ((csDegree Tᵀ : ℝ) + 1)) :
    IsDoubleExpMixingWith (matrixEndomorphism T) γ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set B := Tᵀ
  set r := csDegree B
  set q := unstableJordanSlack B
  set Λ := minUnstableModulus B
  have hΛ : 1 < Λ :=
    one_lt_minUnstableModulus_of_uSubspace_ne_bot (uSubspace_ne_bot_of_ergodic hT herg)
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, hC, β, hβ, hbound⟩ :=
    torusCorrelation_le_ergodic_matrixEndomorphism hd hT herg hθ0 hθ1
  obtain ⟨c₀, hc₀, hc₀_bd⟩ :=
    exists_const_mul_exp_le_rpow_mul_rpow (q := q) (Nat.cast_nonneg r) hΛ hγ_lt
  let β' : ℝ := β * c₀
  have hβ' : 0 < β' := mul_pos hβ hc₀
  let C₀ : ℝ := Real.sqrt (2 * torusGeomSum ((1 / 2 : ℝ) ^ 2) d *
    torusGeomTailConst ((1 / 2 : ℝ) ^ 2) d) * (1 / 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let C' : ℝ := max C (C₀ * Real.exp β')
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨hγ0, 1 / 2, ⟨hθ0, hθ1⟩, C', hC', β', hβ', fun f g hf hg n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (torusCorrelation_zero_le_analyticNorm hd (matrixEndomorphism T) hθ0 hθ1 hf hg).trans ?_
    have hcoeff : C₀ ≤ C' * Real.exp (-β' * Real.exp (γ * (0 : ℕ))) := by
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      have h1 : C₀ = (C₀ * Real.exp β') * Real.exp (-β') := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (le_max_right C (C₀ * Real.exp β')) (Real.exp_pos _).le
    have hnn : 0 ≤ analyticNorm (1 / 2) f * analyticNorm (1 / 2) g :=
      mul_nonneg (analyticNorm_nonneg _ _) (analyticNorm_nonneg _ _)
    calc C₀ * analyticNorm (1 / 2) f * analyticNorm (1 / 2) g
        = C₀ * (analyticNorm (1 / 2) f * analyticNorm (1 / 2) g) := by ring
      _ ≤ (C' * Real.exp (-β' * Real.exp (γ * (0 : ℕ)))) *
            (analyticNorm (1 / 2) f * analyticNorm (1 / 2) g) :=
          mul_le_mul_of_nonneg_right hcoeff hnn
      _ = C' * Real.exp (-β' * Real.exp (γ * (0 : ℕ))) *
            analyticNorm (1 / 2) f * analyticNorm (1 / 2) g := by ring
  · refine (hbound f g hf hg n hn).trans ?_
    have hexp_le : -β * (n : ℝ) ^ (-(q : ℝ) / ((r : ℝ) + 1)) * Λ ^ ((n : ℝ) / ((r : ℝ) + 1)) ≤
        -β' * Real.exp (γ * (n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (hc₀_bd n hn) hβ.le
      dsimp [β']; linarith
    have hce : C * Real.exp (-β * (n : ℝ) ^ (-(q : ℝ) / ((r : ℝ) + 1)) *
          Λ ^ ((n : ℝ) / ((r : ℝ) + 1))) ≤ C' * Real.exp (-β' * Real.exp (γ * (n : ℝ))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le hC'.le
    have hnn : 0 ≤ analyticNorm (1 / 2) f * analyticNorm (1 / 2) g :=
      mul_nonneg (analyticNorm_nonneg _ _) (analyticNorm_nonneg _ _)
    calc C * Real.exp (-β * (n : ℝ) ^ (-(q : ℝ) / ((r : ℝ) + 1)) * Λ ^ ((n : ℝ) / ((r : ℝ) + 1))) *
            analyticNorm (1 / 2) f * analyticNorm (1 / 2) g
        = (C * Real.exp (-β * (n : ℝ) ^ (-(q : ℝ) / ((r : ℝ) + 1)) *
            Λ ^ ((n : ℝ) / ((r : ℝ) + 1)))) *
            (analyticNorm (1 / 2) f * analyticNorm (1 / 2) g) := by ring
      _ ≤ (C' * Real.exp (-β' * Real.exp (γ * (n : ℝ)))) *
            (analyticNorm (1 / 2) f * analyticNorm (1 / 2) g) :=
          mul_le_mul_of_nonneg_right hce hnn
      _ = C' * Real.exp (-β' * Real.exp (γ * (n : ℝ))) *
            analyticNorm (1 / 2) f * analyticNorm (1 / 2) g := by ring

/-- **Boundary double-exponential mixing rate when $q = 0$ (`\label{the rate}`).**
If $T$ is ergodic with $\det T \ne 0$ ($d \ge 1$) and `unstableJordanSlack Tᵀ = 0` (no Jordan
blocks of size $> 1$ on the minimal unstable circle $|\lambda| = \Lambda$), then $T$ attains the
double-exponential mixing exponent $\gamma = (\log \Lambda) / (r + 1)$. -/
theorem isDoubleExpMixingWith_ergodic_matrixEndomorphism_of_jordanSlack_zero {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin d) (Fin d) ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus (Fin d))))
    (hq : unstableJordanSlack Tᵀ = 0) :
    IsDoubleExpMixingWith (matrixEndomorphism T)
      (Real.log (minUnstableModulus Tᵀ) / ((csDegree Tᵀ : ℝ) + 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set B := Tᵀ
  set r := csDegree B
  set Λ := minUnstableModulus B
  have hΛ : 1 < Λ :=
    one_lt_minUnstableModulus_of_uSubspace_ne_bot (uSubspace_ne_bot_of_ergodic hT herg)
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hγ0 : 0 < Real.log Λ / ((r : ℝ) + 1) := div_pos (Real.log_pos hΛ) (by positivity)
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C, hC, β, hβ, hbound⟩ :=
    torusCorrelation_le_ergodic_matrixEndomorphism hd hT herg hθ0 hθ1
  let C₀ : ℝ := Real.sqrt (2 * torusGeomSum ((1 / 2 : ℝ) ^ 2) d *
    torusGeomTailConst ((1 / 2 : ℝ) ^ 2) d) * (1 / 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let C' : ℝ := max C (C₀ * Real.exp β)
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨hγ0, 1 / 2, ⟨hθ0, hθ1⟩, C', hC', β, hβ, fun f g hf hg n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (torusCorrelation_zero_le_analyticNorm hd (matrixEndomorphism T) hθ0 hθ1 hf hg).trans ?_
    have hcoeff : C₀ ≤ C' * Real.exp (-β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (0 : ℕ))) := by
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      have h1 : C₀ = (C₀ * Real.exp β) * Real.exp (-β) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (le_max_right C (C₀ * Real.exp β)) (Real.exp_pos _).le
    have hnn : 0 ≤ analyticNorm (1 / 2) f * analyticNorm (1 / 2) g :=
      mul_nonneg (analyticNorm_nonneg _ _) (analyticNorm_nonneg _ _)
    calc C₀ * analyticNorm (1 / 2) f * analyticNorm (1 / 2) g
        = C₀ * (analyticNorm (1 / 2) f * analyticNorm (1 / 2) g) := by ring
      _ ≤ (C' * Real.exp (-β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (0 : ℕ)))) *
            (analyticNorm (1 / 2) f * analyticNorm (1 / 2) g) :=
          mul_le_mul_of_nonneg_right hcoeff hnn
      _ = C' * Real.exp (-β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (0 : ℕ))) *
            analyticNorm (1 / 2) f * analyticNorm (1 / 2) g := by ring
  · refine (hbound f g hf hg n hn).trans ?_
    have heq : -β * (n : ℝ) ^ (-(unstableJordanSlack B : ℝ) / ((r : ℝ) + 1)) *
          Λ ^ ((n : ℝ) / ((r : ℝ) + 1)) =
        -β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (n : ℝ)) := by
      rw [hq, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, Real.rpow_def_of_pos hΛ0]
      congr 2; ring
    rw [heq]
    have hnn : 0 ≤ Real.exp (-β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (n : ℝ))) *
        analyticNorm (1 / 2) f * analyticNorm (1 / 2) g := by
      have := analyticNorm_nonneg (1 / 2) f; have := analyticNorm_nonneg (1 / 2) g; positivity
    calc C * Real.exp (-β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (n : ℝ))) *
            analyticNorm (1 / 2) f * analyticNorm (1 / 2) g
        = C * (Real.exp (-β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (n : ℝ))) *
            analyticNorm (1 / 2) f * analyticNorm (1 / 2) g) := by ring
      _ ≤ C' * (Real.exp (-β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (n : ℝ))) *
            analyticNorm (1 / 2) f * analyticNorm (1 / 2) g) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
      _ = C' * Real.exp (-β * Real.exp ((Real.log Λ / ((r : ℝ) + 1)) * (n : ℝ))) *
            analyticNorm (1 / 2) f * analyticNorm (1 / 2) g := by ring

/-- **Quantitative $C^\infty$ superexponential mixing for ergodic toral endomorphisms
(`\label{d-dim:toral-smooth-superexponential}`).**
For every ergodic nonsingular integer toral endomorphism $T$ ($d \ge 1$), every $\alpha > 0$, and
every integer $m > \alpha (r + 1) / \log \Lambda$, there exists $C_\alpha > 0$ such that
$$\mathcal{C}_{f, g}(n) \le C_\alpha e^{-\alpha n} \|f\|_{C^m} \|g\|_{C^m}$$
for all smooth $f, g \in C^\infty(\mathbb{T}^d)$ and all $n \ge 0$. -/
theorem smooth_superexpMixing_ergodic_matrixEndomorphism {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin d) (Fin d) ℤ} (hT : T.det ≠ 0)
    (herg : Ergodic (matrixEndomorphism T) (volume : Measure (UnitAddTorus (Fin d))))
    {α : ℝ} (hα : 0 < α) {m : ℕ}
    (hm : α * ((csDegree Tᵀ : ℝ) + 1) / Real.log (minUnstableModulus Tᵀ) < (m : ℝ)) :
    ∃ Cα > 0, ∀ {f g : UnitAddTorus (Fin d) → ℂ}
      (hf : IsPeriodicSmooth f) (hg : IsPeriodicSmooth g) (n : ℕ),
        torusCorrelation (matrixEndomorphism T) (smoothToLp hf) (smoothToLp hg) n ≤
          Cα * Real.exp (-α * (n : ℝ)) * periodicCmNorm m f * periodicCmNorm m g := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set r := csDegree Tᵀ
  set Λ := minUnstableModulus Tᵀ
  have hΛ : 1 < Λ :=
    one_lt_minUnstableModulus_of_uSubspace_ne_bot (uSubspace_ne_bot_of_ergodic hT herg)
  have hlog : 0 < Real.log Λ := Real.log_pos hΛ
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos (mul_pos hα hr1) hlog) hm
  have hlt : α / (m : ℝ) < Real.log Λ / ((r : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hm_pos hr1]
    have hmul := (div_lt_iff₀ hlog).mp hm
    linarith
  let γ : ℝ := (α / (m : ℝ) + Real.log Λ / ((r : ℝ) + 1)) / 2
  have hγ_gt : α / (m : ℝ) < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < Real.log Λ / ((r : ℝ) + 1) := by dsimp [γ]; linarith
  have hγ0 : 0 < γ := lt_trans (div_pos hα hm_pos) hγ_gt
  have hα_div : α / γ < (m : ℝ) := (div_lt_iff₀ hγ0).mpr (by
    have := (div_lt_iff₀ hm_pos).mp hγ_gt; linarith)
  obtain ⟨_, θ, ⟨hθ0, hθ1⟩, C, hC, β, hβ, hdem⟩ :=
    isDoubleExpMixingWith_ergodic_matrixEndomorphism hd hT herg hγ0 hγ_lt
  exact smooth_superexpMixing_of_doubleExpMixing (measurePreserving_matrixEndomorphism hT)
    hθ0 hθ1 hC hβ hγ0 hdem hα hα_div

end ErgodicMixingMain

/-! ### 3. Higher-Rank Toral Actions: Orbit Growth Implies Mixing -/

section HigherRankActions

/-- $\ell^1$ norm $|\mathbf{n}|_1 = \sum_{i=1}^k n_i$ on $\mathbb{Z}_+^k$. -/
def natL1Norm {k : ℕ} (n : Fin k → ℕ) : ℕ := ∑ i : Fin k, n i

/-- Definitional formula for `UnitAddTorus.natL1Norm`. -/
lemma natL1Norm_def {k : ℕ} (n : Fin k → ℕ) : natL1Norm n = ∑ i : Fin k, n i := rfl

/-- `natL1Norm 0 = 0`. -/
@[simp, grind =]
lemma natL1Norm_zero {k : ℕ} : natL1Norm (0 : Fin k → ℕ) = 0 := by simp [natL1Norm_def]

/-- Multi-time integer matrix $T^{\mathbf{n}} = T_1^{n_1} \cdots T_k^{n_k}$ for
$\mathbf{n} \in \mathbb{Z}_+^k$. -/
def multiEndomorphismMatrix {d k : ℕ} (T : Fin k → Matrix (Fin d) (Fin d) ℤ) (n : Fin k → ℕ) :
    Matrix (Fin d) (Fin d) ℤ :=
  (List.ofFn fun i : Fin k ↦ T i ^ n i).prod

/-- Definitional formula for `UnitAddTorus.multiEndomorphismMatrix`. -/
lemma multiEndomorphismMatrix_def {d k : ℕ} (T : Fin k → Matrix (Fin d) (Fin d) ℤ)
    (n : Fin k → ℕ) :
    multiEndomorphismMatrix T n = (List.ofFn fun i : Fin k ↦ T i ^ n i).prod := rfl

/-- At time `0`, `multiEndomorphismMatrix T 0 = 1`. -/
@[simp, grind =]
lemma multiEndomorphismMatrix_zero {d k : ℕ} (T : Fin k → Matrix (Fin d) (Fin d) ℤ) :
    multiEndomorphismMatrix T 0 = 1 := by
  rw [multiEndomorphismMatrix_def]
  have h1 : (List.ofFn fun i : Fin k ↦ T i ^ (0 : Fin k → ℕ) i) = List.replicate k 1 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [h1, List.prod_replicate, one_pow]

/-- Multi-time unimodular matrix $T^{\mathbf{n}} = T_1^{n_1} \cdots T_k^{n_k} \in
\mathrm{GL}_d(\mathbb{Z})$ for $\mathbf{n} \in \mathbb{Z}^k$. -/
def multiAutomorphismGL {d k : ℕ} (T : Fin k → GL (Fin d) ℤ) (n : Fin k → ℤ) : GL (Fin d) ℤ :=
  (List.ofFn fun i : Fin k ↦ T i ^ n i).prod

/-- Definitional formula for `UnitAddTorus.multiAutomorphismGL`. -/
lemma multiAutomorphismGL_def {d k : ℕ} (T : Fin k → GL (Fin d) ℤ) (n : Fin k → ℤ) :
    multiAutomorphismGL T n = (List.ofFn fun i : Fin k ↦ T i ^ n i).prod := rfl

/-- At time `0`, `multiAutomorphismGL T 0 = 1`. -/
@[simp, grind =]
lemma multiAutomorphismGL_zero {d k : ℕ} (T : Fin k → GL (Fin d) ℤ) :
    multiAutomorphismGL T 0 = 1 := by
  rw [multiAutomorphismGL_def]
  have h1 : (List.ofFn fun i : Fin k ↦ T i ^ (0 : Fin k → ℤ) i) = List.replicate k 1 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [h1, List.prod_replicate, one_pow]

private lemma det_list_prod {d : ℕ} (l : List (Matrix (Fin d) (Fin d) ℤ)) :
    l.prod.det = (l.map Matrix.det).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Matrix.det_mul, ih]

/-- If every generator $T_i$ has $\det T_i \ne 0$, then $\det(T^{\mathbf{n}}) \ne 0$. -/
theorem det_multiEndomorphismMatrix_ne_zero {d k : ℕ} {T : Fin k → Matrix (Fin d) (Fin d) ℤ}
    (hT : ∀ i : Fin k, (T i).det ≠ 0) (n : Fin k → ℕ) :
    (multiEndomorphismMatrix T n).det ≠ 0 := by
  rw [multiEndomorphismMatrix_def, det_list_prod]
  refine List.prod_ne_zero fun hmem ↦ ?_
  rw [List.mem_map] at hmem
  obtain ⟨A, hA, hdet0⟩ := hmem
  rw [List.mem_ofFn] at hA
  obtain ⟨i, rfl⟩ := hA
  rw [Matrix.det_pow] at hdet0
  exact pow_ne_zero (n i) (hT i) hdet0

/-- **Orbit growth implies analytic correlation decay (single-matrix form).**
For any nonsingular integer matrix $M \in \mathrm{M}(d, \mathbb{Z})$ ($d \ge 1$) satisfying
$|M^{\mathsf{t}} m|_1 \ge L |m|_1^{-s}$ for all $0 \ne m \in \mathbb{Z}^d$ ($L > 0$, $s \ge 0$),
every $\theta \in (0, 1)$, and all $f, g \in \mathcal{H}_\theta(\mathbb{T}^d)$,
$$\mathcal{C}_{f, g}(M) \le \sqrt{2 S_{\theta^2, d} D_{\theta^2, d}}\,
\exp\!\left(-\frac{-\log \theta}{d} L^{1 / (s + 1)}\right) \|f\|_\theta \|g\|_\theta.$$ -/
theorem torusSingleCorrelation_le_of_matrixOrbitGrowth {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (Fin d) (Fin d) ℤ} (hM : M.det ≠ 0)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (hgrowth : ∀ m : Fin d → ℤ, m ≠ 0 →
      L * (intL1Norm m : ℝ) ^ (-s) ≤ (intL1Norm (Mᵀ *ᵥ m) : ℝ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))}
    (hf : IsInAnalyticSpace θ f) (hg : IsInAnalyticSpace θ g) :
    torusSingleCorrelation (matrixEndomorphism M) f g ≤
      Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d) *
        Real.exp (-((-Real.log θ) / (d : ℝ)) * L ^ (1 / (s + 1))) *
        analyticNorm θ f * analyticNorm θ g := by
  have hs1 : 0 < s + 1 := by linarith
  set R : ℝ := L ^ (1 / (s + 1))
  have hR : 0 < R := Real.rpow_pos_of_pos hL _
  have hgap : ∀ m j : Fin d → ℤ,
      0 < intL1Norm m → (intL1Norm m : ℝ) < R →
      0 < intL1Norm j → (intL1Norm j : ℝ) < R →
      mFourierCoeff (fun z ↦ mFourier m (matrixEndomorphism M z)) j = 0 := by
    intro m j hm_pos hm_lt _ hj_lt
    have hm_ne : m ≠ 0 := intL1Norm_pos_iff.mp hm_pos
    have hm_rpos : (0 : ℝ) < (intL1Norm m : ℝ) := by exact_mod_cast hm_pos
    have hRs_pos : 0 < R ^ s := Real.rpow_pos_of_pos hR s
    have hms_pos : 0 < (intL1Norm m : ℝ) ^ s := Real.rpow_pos_of_pos hm_rpos s
    have hR_pow : R * R ^ s = L := by
      calc R * R ^ s = R ^ (1 : ℝ) * R ^ s := by rw [Real.rpow_one]
        _ = R ^ (1 + s) := (Real.rpow_add hR 1 s).symm
        _ = (L ^ (1 / (s + 1))) ^ (s + 1) := by rw [add_comm]
        _ = L := by rw [← Real.rpow_mul hL.le, div_mul_cancel₀ _ hs1.ne', Real.rpow_one]
    have hR_le : R ≤ (intL1Norm (Mᵀ *ᵥ m) : ℝ) := by
      have hmul : R * (intL1Norm m : ℝ) ^ s ≤
          (intL1Norm (Mᵀ *ᵥ m) : ℝ) * (intL1Norm m : ℝ) ^ s := by
        calc R * (intL1Norm m : ℝ) ^ s ≤ R * R ^ s :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_rpos.le hm_lt.le hs) hR.le
          _ = L := hR_pow
          _ = (L * (intL1Norm m : ℝ) ^ (-s)) * (intL1Norm m : ℝ) ^ s := by
              rw [mul_assoc, ← Real.rpow_add hm_rpos, neg_add_cancel, Real.rpow_zero, mul_one]
          _ ≤ (intL1Norm (Mᵀ *ᵥ m) : ℝ) * (intL1Norm m : ℝ) ^ s :=
              mul_le_mul_of_nonneg_right (hgrowth m hm_ne) hms_pos.le
      exact le_of_mul_le_mul_right hmul hms_pos
    have hne : Mᵀ *ᵥ m ≠ j := fun heq ↦ by rw [heq] at hR_le; exact not_lt.mpr hR_le hj_lt
    rw [mFourierCoeff_mFourier_matrixEndomorphism, ite_eq_right (fun h ↦ absurd h hne)]
  have hstep := torusSingleCorrelation_le_of_fourierGap hd
    (measurePreserving_matrixEndomorphism hM) hR hgap hθ0 hθ1 hf hg
  have hpow_eq : θ ^ (R / (d : ℝ)) = Real.exp (-((-Real.log θ) / (d : ℝ)) * R) := by
    rw [Real.rpow_def_of_pos hθ0]; congr 1; ring
  rwa [hpow_eq] at hstep

/-- **Higher-rank automorphism actions: orbit growth implies double-exponential mixing
(`\label{higher-rank:orbit-growth-implies-mixing}`).** -/
theorem torusSingleCorrelation_multiAutomorphism_le_of_orbitGrowth {d k : ℕ} (hd : 1 ≤ d)
    (T : Fin k → GL (Fin d) ℤ) {c₀ τ s : ℝ} (hc₀ : 0 < c₀) (hs : 0 ≤ s)
    (hgrowth : ∀ n : Fin k → ℤ, ∀ m : Fin d → ℤ, m ≠ 0 →
      c₀ * Real.exp (τ * (intL1Norm n : ℝ)) * (intL1Norm m : ℝ) ^ (-s) ≤
        (intL1Norm ((multiAutomorphismGL T n).valᵀ *ᵥ m) : ℝ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∃ β > 0, ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : Fin k → ℤ,
        torusSingleCorrelation (matrixAutomorphism (multiAutomorphismGL T n)) f g ≤
          C * Real.exp (-β * Real.exp (τ / (s + 1) * (intL1Norm n : ℝ))) *
            analyticNorm θ f * analyticNorm θ g := by
  have hη0 : 0 < θ ^ 2 := sq_pos_of_pos hθ0
  have hη1 : θ ^ 2 < 1 := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hs1 : 0 < s + 1 := by linarith
  let C : ℝ := Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d)
  have hC : 0 < C := Real.sqrt_pos.mpr (by
    have := torusGeomSum_pos hd hη0 hη1
    have := torusGeomTailConst_pos hd hη0 hη1
    positivity)
  let β : ℝ := ((-Real.log θ) / (d : ℝ)) * c₀ ^ (1 / (s + 1))
  refine ⟨C, hC, β, by positivity, fun f g hf hg n ↦ ?_⟩
  let gM := multiAutomorphismGL T n
  have hdet : gM.val.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det gM.mul_inv
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hstep := torusSingleCorrelation_le_of_matrixOrbitGrowth hd hdet
    (L := c₀ * Real.exp (τ * (intL1Norm n : ℝ))) (by positivity) hs (hgrowth n) hθ0 hθ1 hf hg
  have hfn_eq : (matrixAutomorphism gM : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) =
      matrixEndomorphism gM.val := funext fun x ↦ matrixAutomorphism_apply gM x
  have hexp_eq : -((-Real.log θ) / (d : ℝ)) *
        (c₀ * Real.exp (τ * (intL1Norm n : ℝ))) ^ (1 / (s + 1)) =
      -β * Real.exp (τ / (s + 1) * (intL1Norm n : ℝ)) := by
    rw [Real.mul_rpow hc₀.le (Real.exp_pos _).le, ← Real.exp_mul,
      show τ * (intL1Norm n : ℝ) * (1 / (s + 1)) = τ / (s + 1) * (intL1Norm n : ℝ) by ring]
    dsimp [β]; ring
  rw [hfn_eq]; rwa [hexp_eq] at hstep

/-- **Higher-rank endomorphism actions: orbit growth implies double-exponential mixing
(`\label{higher-rank:orbit-growth-implies-mixing}`).** -/
theorem torusSingleCorrelation_multiEndomorphism_le_of_orbitGrowth {d k : ℕ} (hd : 1 ≤ d)
    {T : Fin k → Matrix (Fin d) (Fin d) ℤ} (hT : ∀ i : Fin k, (T i).det ≠ 0)
    {c₀ τ s : ℝ} (hc₀ : 0 < c₀) (hs : 0 ≤ s)
    (hgrowth : ∀ n : Fin k → ℕ, ∀ m : Fin d → ℤ, m ≠ 0 →
      c₀ * Real.exp (τ * (natL1Norm n : ℝ)) * (intL1Norm m : ℝ) ^ (-s) ≤
        (intL1Norm ((multiEndomorphismMatrix T n)ᵀ *ᵥ m) : ℝ))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C > 0, ∃ β > 0, ∀ (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))),
      IsInAnalyticSpace θ f → IsInAnalyticSpace θ g → ∀ n : Fin k → ℕ,
        torusSingleCorrelation (matrixEndomorphism (multiEndomorphismMatrix T n)) f g ≤
          C * Real.exp (-β * Real.exp (τ / (s + 1) * (natL1Norm n : ℝ))) *
            analyticNorm θ f * analyticNorm θ g := by
  have hη0 : 0 < θ ^ 2 := sq_pos_of_pos hθ0
  have hη1 : θ ^ 2 < 1 := by nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hs1 : 0 < s + 1 := by linarith
  let C : ℝ := Real.sqrt (2 * torusGeomSum (θ ^ 2) d * torusGeomTailConst (θ ^ 2) d)
  have hC : 0 < C := Real.sqrt_pos.mpr (by
    have := torusGeomSum_pos hd hη0 hη1
    have := torusGeomTailConst_pos hd hη0 hη1
    positivity)
  let β : ℝ := ((-Real.log θ) / (d : ℝ)) * c₀ ^ (1 / (s + 1))
  refine ⟨C, hC, β, by positivity, fun f g hf hg n ↦ ?_⟩
  have hstep := torusSingleCorrelation_le_of_matrixOrbitGrowth hd
    (det_multiEndomorphismMatrix_ne_zero hT n)
    (L := c₀ * Real.exp (τ * (natL1Norm n : ℝ))) (by positivity) hs (hgrowth n) hθ0 hθ1 hf hg
  have hexp_eq : -((-Real.log θ) / (d : ℝ)) *
        (c₀ * Real.exp (τ * (natL1Norm n : ℝ))) ^ (1 / (s + 1)) =
      -β * Real.exp (τ / (s + 1) * (natL1Norm n : ℝ)) := by
    rw [Real.mul_rpow hc₀.le (Real.exp_pos _).le, ← Real.exp_mul,
      show τ * (natL1Norm n : ℝ) * (1 / (s + 1)) = τ / (s + 1) * (natL1Norm n : ℝ) by ring]
    dsimp [β]; ring
  rwa [hexp_eq] at hstep

end HigherRankActions

/-! ### 4. Concrete Witness: Arnold's Cat Map -/

section CatMapWitness

private lemma sqrt_five_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · have h : (2 : ℝ) ^ 2 < 5 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  · have h : (5 : ℝ) < 3 ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

private lemma catMap_poly_factor :
    (X ^ 2 - C (3 : ℂ) * X + 1 : ℂ[X]) =
      (X - C (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)) *
        (X - C (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) := by
  have hsum : (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) + (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) = 3 := by
    exact_mod_cast (by ring : (3 - Real.sqrt 5) / 2 + (3 + Real.sqrt 5) / 2 = 3)
  have hprod : (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) = 1 := by
    have hreal : (3 - Real.sqrt 5) / 2 * ((3 + Real.sqrt 5) / 2) = 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    exact_mod_cast hreal
  calc (X ^ 2 - C (3 : ℂ) * X + 1 : ℂ[X])
      = X ^ 2 - C ((((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) + (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * X +
          C ((((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) := by
        rw [hsum, hprod, map_one]
    _ = (X - C (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)) *
          (X - C (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) := by
        rw [map_add, map_mul]; ring

/-- Characteristic polynomial of the complexified Arnold cat map is $X^2 - 3 X + 1$. -/
theorem charpoly_toComplexMatrix_catMap :
    (toComplexMatrix TauCeti.catMap).charpoly = X ^ 2 - C (3 : ℂ) * X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.charmatrix_apply_eq, toComplexMatrix_apply, map_intCast, ne_eq,
    zero_ne_one, not_false_eq_true, Matrix.charmatrix_apply_ne, one_ne_zero, mul_neg, neg_mul,
    neg_neg]
  have h00 : TauCeti.catMap 0 0 = 2 := by rw [TauCeti.catMap_def]; decide
  have h01 : TauCeti.catMap 0 1 = 1 := by rw [TauCeti.catMap_def]; decide
  have h10 : TauCeti.catMap 1 0 = 1 := by rw [TauCeti.catMap_def]; decide
  have h11 : TauCeti.catMap 1 1 = 1 := by rw [TauCeti.catMap_def]; decide
  rw [h00, h01, h10, h11, show C (3 : ℂ) = (3 : ℂ[X]) from map_ofNat C 3]
  push_cast
  ring

/-- Minimal polynomial of the complexified Arnold cat map over $\mathbb{C}$ is $X^2 - 3 X + 1$. -/
theorem minpoly_toComplexMatrix_catMap :
    minpoly ℂ (toComplexMatrix TauCeti.catMap) = X ^ 2 - C (3 : ℂ) * X + 1 := by
  set Bℂ := toComplexMatrix TauCeti.catMap
  have hdvd : minpoly ℂ Bℂ ∣ X ^ 2 - C (3 : ℂ) * X + 1 := by
    rw [← charpoly_toComplexMatrix_catMap]
    exact minpoly.dvd ℂ Bℂ (Matrix.aeval_self_charpoly Bℂ)
  have hchar_mon : (X ^ 2 - C (3 : ℂ) * X + 1 : ℂ[X]).Monic := by
    rw [catMap_poly_factor]
    exact (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
  have hchar_deg : (X ^ 2 - C (3 : ℂ) * X + 1 : ℂ[X]).natDegree = 2 := by
    rw [← charpoly_toComplexMatrix_catMap, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmp_mon : (minpoly ℂ Bℂ).Monic := minpoly.monic (Matrix.isIntegral Bℂ)
  have hdeg_ge : 2 ≤ (minpoly ℂ Bℂ).natDegree := by
    by_contra hlt; push Not at hlt
    have hdeg_le : (minpoly ℂ Bℂ).natDegree ≤ 1 := by omega
    have h01 : (aeval Bℂ (minpoly ℂ Bℂ)) 0 1 = 0 := by rw [minpoly.aeval ℂ Bℂ]; rfl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg_le with hd0 | hd1
    · have h1 : minpoly ℂ Bℂ = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0,
          show (minpoly ℂ Bℂ).coeff 0 = (minpoly ℂ Bℂ).leadingCoeff by
            rw [Polynomial.leadingCoeff, hd0], hmp_mon.leadingCoeff, map_one]
      have h00 : (aeval Bℂ (minpoly ℂ Bℂ)) 0 0 = 0 := by rw [minpoly.aeval ℂ Bℂ]; rfl
      rw [h1, map_one] at h00
      simp at h00
    · have hlin : minpoly ℂ Bℂ = X + C ((minpoly ℂ Bℂ).coeff 0) := by
        have hsum := (minpoly ℂ Bℂ).as_sum_range_C_mul_X_pow
        rw [hd1, Finset.sum_range_succ, Finset.sum_range_one] at hsum
        have hlc : (minpoly ℂ Bℂ).coeff 1 = 1 := by
          have := hmp_mon.leadingCoeff; rwa [Polynomial.leadingCoeff, hd1] at this
        simpa [hlc, add_comm] using hsum
      rw [hlin, map_add, aeval_X, aeval_C, Matrix.add_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), smul_zero, add_zero]
        at h01
      simp [Bℂ, toComplexMatrix_def, TauCeti.catMap_def] at h01
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := fun h0 ↦ hchar_mon.ne_zero (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have h := hmp_mon.natDegree_mul' hq_ne; rw [← hq, hchar_deg] at h; omega
  have hq_mon : q.Monic := by
    have h := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hchar_mon.leadingCoeff, hmp_mon.leadingCoeff, one_mul] at h
    exact h.symm
  have hq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg,
      show q.coeff 0 = q.leadingCoeff by rw [Polynomial.leadingCoeff, hq_deg],
      hq_mon.leadingCoeff, map_one]
  rw [hq, hq1, mul_one]

private lemma roots_minpoly_catMap :
    (minpoly ℂ (toComplexMatrix TauCeti.catMap)).roots =
      {(((3 - Real.sqrt 5) / 2 : ℝ) : ℂ), (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)} := by
  rw [minpoly_toComplexMatrix_catMap, catMap_poly_factor,
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- Center-stable minimal polynomial of Arnold's cat map is $X - (3 - \sqrt{5}) / 2$. -/
theorem csMinpoly_catMap :
    csMinpoly TauCeti.catMap = X - C (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have ⟨hgt2, hlt3⟩ := sqrt_five_bounds
  set μm : ℂ := (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)
  set μp : ℂ := (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)
  have hnorm_m : ‖μm‖ ≤ 1 := by
    dsimp [μm]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hnorm_p : ¬ ‖μp‖ ≤ 1 := by
    dsimp [μp]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  rw [csMinpoly_def, csFactor_def, roots_minpoly_catMap]
  change (Multiset.map (fun a ↦ X - C a) (Multiset.filter (fun z ↦ ‖z‖ ≤ 1) (μm ::ₘ {μp}))).prod =
    X - C μm
  simp only [Multiset.filter_cons, Multiset.filter_singleton, hnorm_m, hnorm_p, ↓reduceIte,
    Multiset.empty_eq_zero, add_zero, Multiset.map_singleton, Multiset.prod_singleton]

/-- Unstable minimal polynomial of Arnold's cat map is $X - (3 + \sqrt{5}) / 2$. -/
theorem uMinpoly_catMap :
    uMinpoly TauCeti.catMap = X - C (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have ⟨hgt2, hlt3⟩ := sqrt_five_bounds
  set μm : ℂ := (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)
  set μp : ℂ := (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)
  have hnorm_m : ¬ (1 : ℝ) < ‖μm‖ := by
    dsimp [μm]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hnorm_p : (1 : ℝ) < ‖μp‖ := by
    dsimp [μp]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  rw [uMinpoly_def, uFactor_def, roots_minpoly_catMap]
  change (Multiset.map (fun a ↦ X - C a) (Multiset.filter (fun z ↦ 1 < ‖z‖) (μm ::ₘ {μp}))).prod =
    X - C μp
  simp only [Multiset.filter_cons, Multiset.filter_singleton, hnorm_m, hnorm_p, ↓reduceIte,
    zero_add, Multiset.map_singleton, Multiset.prod_singleton]

/-- Center-stable minimal polynomial degree of Arnold's cat map is $r = 1$. -/
theorem csDegree_catMap : csDegree TauCeti.catMap = 1 := by
  rw [csDegree_def, csMinpoly_catMap, Polynomial.natDegree_X_sub_C]

/-- Minimal unstable eigenvalue modulus of Arnold's cat map is $\Lambda = (3 + \sqrt{5}) / 2$. -/
theorem minUnstableModulus_catMap :
    minUnstableModulus TauCeti.catMap = (3 + Real.sqrt 5) / 2 := by
  have ⟨hgt2, _⟩ := sqrt_five_bounds
  rw [minUnstableModulus_def, uMinpoly_catMap, Polynomial.roots_X_sub_C]
  simp only [Multiset.toFinset_singleton, Finset.image_singleton, Finset.singleton_nonempty,
    ↓reduceDIte, Finset.min'_singleton, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_pos (by linarith)

/-- Unstable Jordan block slack of Arnold's cat map is $q = 0$. -/
theorem unstableJordanSlack_catMap : unstableJordanSlack TauCeti.catMap = 0 := by
  have ⟨hgt2, _⟩ := sqrt_five_bounds
  set μm : ℂ := (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)
  set μp : ℂ := (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)
  have hne : μp ≠ μm := by
    intro h
    dsimp [μp, μm] at h
    have hreal : (3 + Real.sqrt 5) / 2 = (3 - Real.sqrt 5) / 2 := by exact_mod_cast h
    linarith
  have hmult : (minpoly ℂ (toComplexMatrix TauCeti.catMap)).rootMultiplicity μp = 1 := by
    rw [← Polynomial.count_roots, roots_minpoly_catMap]
    change Multiset.count μp (μm ::ₘ {μp}) = 1
    simp only [Multiset.count_cons, Multiset.count_singleton, hne, ↓reduceIte]
  rw [unstableJordanSlack_def, uMinpoly_catMap, Polynomial.roots_X_sub_C,
    Multiset.toFinset_singleton]
  have hle : (({μp} : Finset ℂ).filter
      fun μ ↦ ‖μ‖ = minUnstableModulus TauCeti.catMap).sup
        (fun μ ↦ (minpoly ℂ (toComplexMatrix TauCeti.catMap)).rootMultiplicity μ - 1) ≤ 0 := by
    refine Finset.sup_le fun μ hμ ↦ ?_
    have hμ_eq : μ = μp := Finset.mem_singleton.mp (Finset.mem_filter.mp hμ).1
    rw [hμ_eq, hmult]
  exact Nat.eq_zero_of_le_zero hle

/-- **Arnold's cat map witness.** `matrixEndomorphism TauCeti.catMap` is double exponentially mixing
on `UnitAddTorus (Fin 2)` with exponent $\gamma = \frac{1}{2} \log \frac{3 + \sqrt{5}}{2}$. -/
theorem isDoubleExpMixingWith_catMap :
    IsDoubleExpMixingWith (matrixEndomorphism TauCeti.catMap)
      (Real.log ((3 + Real.sqrt 5) / 2) / 2) := by
  have hsym : TauCeti.catMapᵀ = TauCeti.catMap := by rw [TauCeti.catMap_def]; decide
  have hdet : TauCeti.catMap.det ≠ 0 := by rw [TauCeti.det_catMap]; norm_num
  have herg : Ergodic (matrixEndomorphism TauCeti.catMap)
      (volume : Measure (UnitAddTorus (Fin 2))) :=
    (ergodic_matrixEndomorphism_iff_det_one_sub_pow_ne_zero hdet).mpr fun _ hm ↦
      (TauCeti.det_one_sub_catMap_pow_neg hm.ne').ne
  have hmain := isDoubleExpMixingWith_ergodic_matrixEndomorphism_of_jordanSlack_zero
    (by decide : 1 ≤ 2) hdet herg (by rw [hsym, unstableJordanSlack_catMap])
  rw [hsym, minUnstableModulus_catMap, csDegree_catMap,
    show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at hmain
  exact hmain

/-- **Arnold's cat map witness (`GL` form).** `matrixAutomorphism catMapGL` is double exponentially
mixing on `UnitAddTorus (Fin 2)` with exponent
$\gamma = \frac{1}{2} \log \frac{3 + \sqrt{5}}{2}$. -/
theorem isDoubleExpMixingWith_catMapGL :
    IsDoubleExpMixingWith (matrixAutomorphism catMapGL)
      (Real.log ((3 + Real.sqrt 5) / 2) / 2) := by
  have heq : (matrixAutomorphism catMapGL : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      matrixEndomorphism TauCeti.catMap :=
    funext fun x ↦ by rw [matrixAutomorphism_apply, catMapGL_val]
  rw [heq]
  exact isDoubleExpMixingWith_catMap

end CatMapWitness

end UnitAddTorus
