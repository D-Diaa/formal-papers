module

public import
  PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence.CartanRootVolume
public import
  PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence.HarishChandraXi
public import
  PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence.TemperedMatrixDecay
public import
  PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence.BesselSubgroupModulus
public import
  PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence.StabilizedBesselIntegral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tempered Local Gan–Gross–Prasad Bessel Matrix-Coefficient Integrals

This capstone module synthesizes the five local analytic pillars of the Gan–Gross–Prasad (GGP)
Bessel matrix-coefficient integral $\alpha_v(v_1, w_1; v_2, w_2)$ on unitary groups
$U_m \times U_{m + 2k + 1}$ ($k \ge 0$), following Y. Liu (*J. Reine Angew. Math.* **717** (2016),
133–194, §2.1, Proposition 2.1 and Lemmas 2.2–2.3) and R. N. Harris (*Int. Math. Res. Not.*
**2014** (2014), 303–389, §§2.2–2.3).

## Main declarations

* **Cross-pillar Cartan cone, root-modulus, and $\Xi_q$ bridges**:
  `dominantCoweightOfNat_eq_cast_dominantWeight`, `isDominantCoweight_crv_iff_bsm`,
  `cartanLogNorm_dominantCoweightOfNat_eq_dominantWeightLen`,
  `sum_abs_dominantCoweightOfNat_eq_dominantWeightLen`,
  `sum_weighted_abs_dominantCoweightOfNat`, `cartanRhoWeight_eq_unitaryRho`,
  `borelModulus_dominantCoweightOfNat_eq_rpow`,
  `borelModulus_unitary_eq_rpow_cartanHaarExponent`, `isCartanShellVolume_of_volumeEnvelope`,
  `lower_bound_of_volumeEnvelope`, `multirankPadicXi_dominant_shell_le`,
  `hasTemperedShellDecay_of_multirankPadicXi_bound`.
* **Non-Archimedean local GGP Bessel convergence (Liu Proposition 2.1)**:
  `weylSymShellCoeff`, `weylSymShellCoeff_apply`, `weylSymShellCoeff_zero_shell`,
  `conj_weylSymShellCoeff`, `HasPadicXiTorusBound`, `hasTemperedShellDecay_weylSymShellCoeff`,
  `unipModulusFactor`, `unipModulusFactor_zero_corank`, `unipModulusFactor_nonneg`,
  `unipModulusWeightedShellMap`, `unipModulusWeightedShellMap_apply`,
  `unipModulusWeightedShellMap_zero_corank`, `conj_unipModulusWeightedShellMap`,
  `hasTemperedShellDecay_unipModulusWeightedShellMap`, `ggpEffectiveRho₂`,
  `ggpEffectiveRho₂_apply`, `ggp_root_modulus_margin_eq_half`, `ggpBesselBoundConst`,
  `besselSubgroup_and_tempered_corankOdd`, `ggpLocalBesselPeriod`,
  `summable_and_norm_ggpLocalBesselPeriod`, `ggpLocalBesselPeriod_sesquilinear`,
  `conj_and_im_diag_ggpLocalBesselPeriod`.
* **Archimedean orbital-$\Xi_{\mathbb{R}}$ GGP Bessel convergence**:
  `HasArchOrbitalXiBound`, `archOrbitalXiEnvelope`, `archOrbitalXiEnvelope_apply`,
  `continuous_archOrbitalXiEnvelope`, `hasArchOrbitalXiBound_archOrbitalXiEnvelope`,
  `hasArchOrbitalXiBound_exp_neg`, `HasArchOrbitalXiBound.toHasArchTemperedDecay`,
  `isArchJacobianBound_sinh_pow`, `corankOne_arch_unitary_weights`,
  `integrableOn_archOrbitalXiBessel`, `norm_archOrbitalXiBessel_le`,
  `archOrbitalXiBessel_bilinear`, `conj_archOrbitalXiBessel`,
  `tendsto_archOrbitalXiBessel_of_dominated`, `integrableOn_canonical_archRankOneXi_ggp`.
* **Higher-co-rank unipotent stabilization, $(\theta_1, \theta_2)$ threshold dichotomy, and
  explicit infinite-dimensional witnesses**:
  `unipotentMatrixIntegrand`, `unipotentMatrixIntegrand_apply`,
  `unipotentMatrixIntegrand_eq_besselSubgroup`, `unipotentBesselShell_eq_zero_of_stabilizer`,
  `heisenbergPullbackShell_eq_zero`, `stabilizedGGPBessel_congr_and_summable`,
  `ggpThetaShellTerm`, `summable_and_norm_ggp_theta_tempered`, `summable_ggp_kim_sarnak`,
  `not_summable_ggp_of_half_le_theta_sum`, `ggp_theta_convergence_dichotomy_iff`,
  `not_summable_equalRank_volumeEnvelope`, `not_summable_trivialUnitaryRep_bessel`,
  `unitaryMatrixStdRep`, `unitaryMatrixStdRep_apply`, `unitaryCorankOneIntertwiner`,
  `unitaryCorankOneIntertwiner_apply`, `l2WeightedSeminorm`, `l2WeightedSeminorm_apply`,
  `l2SmoothBasis`, `l2SmoothBasis_coe`, `l2BasisVec_injective`, `zDoubleHom`,
  `embedUnitaryCorankOneL2Hom`, `embedUnitaryCorankOneL2Hom_injective`, `finOneTorusHom`,
  `unitaryL2BilateralRep`, `hasPadicXiTorusBound_unitaryL2BilateralRep`,
  `corankOneUnitaryL2Period`, `corankOneUnitaryL2Period_im_and_norm`,
  `corankOneUnitaryL2Period_e0_diag_and_pos`, `corankOneUnitaryL2Period_shifted`,
  `corankOneUnitaryL2Period_q2_evaluations`, `corankOneUnitaryL2Period_q3_evaluations`.

## Source correspondence

* Companion TeX exposition `TemperedBesselSynthesis.tex` (`\label{sec:tbc-main}`):
  `\label{prop:tbc-cone-modulus-bridges}`, `\label{thm:tbc-xi-shell-bridges}`,
  `\label{def:tbc-weyl-sym-shell}`, `\label{lem:tbc-weyl-sym-props}`,
  `\label{def:tbc-ggp-local-period}`, `\label{thm:tbc-liu-prop-2-1}`,
  `\label{def:tbc-arch-orbital-xi}`, `\label{thm:tbc-arch-ggp-convergence}`,
  `\label{thm:tbc-unipotent-stabilization}`, `\label{thm:tbc-theta-dichotomy}`,
  `\label{def:tbc-unitary-l2-witness}`, `\label{thm:tbc-unitary-l2-evaluations}`.

## References

* Y. Liu, *Refined global Gan–Gross–Prasad conjecture for Bessel periods*, J. Reine Angew. Math.
  **717** (2016), 133–194, §2.1, Proposition 2.1 and Lemmas 2.2–2.3, DOI
  `10.1515/crelle-2014-0016`.
* R. N. Harris, *The refined Gross–Prasad conjecture for unitary groups*, Int. Math. Res. Not.
  **2014** (2014), no. 2, 303–389, §§2.2–2.3, DOI `10.1093/imrn/rns219`.
* W. T. Gan, B. H. Gross, and D. Prasad, *Symplectic local root numbers, central critical
  $L$-values, and restriction problems in the representation theory of classical groups*,
  Astérisque **346** (2012), 1–109, DOI `10.48550/arxiv.0909.2999`.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal InnerProductSpace Topology

open ClassicalGroups.TemperedBesselConvergence

namespace PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence

/-! ### Section 1: Cross-Pillar Cartan Cone, Root-Modulus, and $\Xi_q$ Shell Bridges -/

/-- Agreement between `dominantCoweightOfNat` and `dominantWeight`
(`\label{prop:tbc-cone-modulus-bridges}`). -/
theorem dominantCoweightOfNat_eq_cast_dominantWeight {r : ℕ} (c : Fin r → ℕ) (i : Fin r) :
    CartanRootVolume.dominantCoweightOfNat c i =
      (StabilizedBesselIntegral.dominantWeight c i : ℤ) := by
  rw [CartanRootVolume.dominantCoweightOfNat_apply, StabilizedBesselIntegral.dominantWeight_apply,
    Nat.cast_sum, show univ.filter (fun j : Fin r => i ≤ j) = Finset.Ici i from
      Finset.ext fun _ => by simp]

/-- Dominant cone identification (`\label{prop:tbc-cone-modulus-bridges}`). -/
theorem isDominantCoweight_crv_iff_bsm {r : ℕ} (lam : Fin r → ℤ) :
    CartanRootVolume.IsDominantCoweight lam ↔ BesselSubgroupModulus.IsDominantCoweight lam :=
  Iff.rfl

/-- `cartanLogNorm` equals `dominantWeightLen` (`\label{prop:tbc-cone-modulus-bridges}`). -/
theorem cartanLogNorm_dominantCoweightOfNat_eq_dominantWeightLen {r : ℕ} (c : Fin r → ℕ) :
    CartanRootVolume.cartanLogNorm (CartanRootVolume.dominantCoweightOfNat c) =
      StabilizedBesselIntegral.dominantWeightLen c := by
  rw [CartanRootVolume.cartanLogNorm_dominantCoweightOfNat,
    StabilizedBesselIntegral.dominantWeightLen_eq_weighted_sum]

/-- $\sum_i |\lambda_i(c)| = |\lambda(c)|$ (`\label{prop:tbc-cone-modulus-bridges}`). -/
theorem sum_abs_dominantCoweightOfNat_eq_dominantWeightLen {r : ℕ} (c : Fin r → ℕ) :
    (∑ i : Fin r, |(CartanRootVolume.dominantCoweightOfNat c i : ℝ)|) =
      (StabilizedBesselIntegral.dominantWeightLen c : ℝ) := by
  have hdom := CartanRootVolume.isDominantCoweight_dominantCoweightOfNat c
  rw [← cartanLogNorm_dominantCoweightOfNat_eq_dominantWeightLen,
    CartanRootVolume.cartanLogNorm_cast_of_dominant hdom]
  refine Finset.sum_congr rfl fun i _ => abs_of_nonneg ?_
  exact_mod_cast hdom.nonneg i

/-- Weighted pairing along `dominantCoweightOfNat c` (`\label{prop:tbc-cone-modulus-bridges}`). -/
theorem sum_weighted_abs_dominantCoweightOfNat {r : ℕ} (ρ : Fin r → ℝ) (c : Fin r → ℕ) :
    (∑ i : Fin r, ρ i * |(CartanRootVolume.dominantCoweightOfNat c i : ℝ)|) =
      ∑ i : Fin r, ρ i * (StabilizedBesselIntegral.dominantWeight c i : ℝ) :=
  Finset.sum_congr rfl fun i _ => by
    rw [dominantCoweightOfNat_eq_cast_dominantWeight, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]

/-- `cartanRhoWeight` agrees with `unitaryRho` (`\label{prop:tbc-cone-modulus-bridges}`). -/
theorem cartanRhoWeight_eq_unitaryRho (m r : ℕ) (_hr : 2 * r ≤ m) (i : Fin r) :
    CartanRootVolume.cartanRhoWeight m r i = BesselSubgroupModulus.unitaryRho m i.val := by
  rw [CartanRootVolume.cartanRhoWeight_apply, BesselSubgroupModulus.unitaryRho_def]

/-- `borelModulus` on `dominantCoweightOfNat c` (`\label{prop:tbc-cone-modulus-bridges}`). -/
theorem borelModulus_dominantCoweightOfNat_eq_rpow {r : ℕ} (q : ℝ) (ρ_H : Fin r → ℝ)
    (c : Fin r → ℕ) :
    CartanRootVolume.borelModulus q ρ_H (CartanRootVolume.dominantCoweightOfNat c) =
      q ^ (∑ i : Fin r, 2 * ρ_H i * (StabilizedBesselIntegral.dominantWeight c i : ℝ)) := by
  rw [CartanRootVolume.borelModulus_eq_rpow_twoRhoPairing, CartanRootVolume.twoRhoPairing_apply]
  exact congrArg (q ^ ·) (Finset.sum_congr rfl fun i _ => by
    rw [dominantCoweightOfNat_eq_cast_dominantWeight, Int.cast_natCast])

/-- Unitary `borelModulus` equals $q^{\mathrm{cartanHaarExponent}}$
(`\label{prop:tbc-cone-modulus-bridges}`). -/
theorem borelModulus_unitary_eq_rpow_cartanHaarExponent (m r : ℕ) (hr : 2 * r ≤ m) (q : ℝ)
    (lam : Fin r → ℤ) :
    CartanRootVolume.borelModulus q (CartanRootVolume.cartanRhoWeight m r) lam =
      q ^ BesselSubgroupModulus.cartanHaarExponent m lam := by
  rw [CartanRootVolume.borelModulus_eq_rpow_twoRhoPairing, CartanRootVolume.twoRhoPairing_apply]
  exact congrArg (q ^ ·) (Finset.sum_congr rfl fun i _ => by
    rw [cartanRhoWeight_eq_unitaryRho m r hr, BesselSubgroupModulus.two_mul_unitaryRho])

/-- Restriction of `IsCartanVolumeEnvelope` to `IsCartanShellVolume`
(`\label{thm:tbc-xi-shell-bridges}`). -/
theorem isCartanShellVolume_of_volumeEnvelope {r : ℕ} {q c₁ C_V : ℝ} {ρ_H : Fin r → ℝ}
    {V : (Fin r → ℤ) → ℝ} (hq : 0 ≤ q)
    (henv : CartanRootVolume.IsCartanVolumeEnvelope q ρ_H V c₁ C_V) :
    StabilizedBesselIntegral.IsCartanShellVolume q C_V ρ_H
      (fun c => V (CartanRootVolume.dominantCoweightOfNat c)) := fun c => by
  have hdom := CartanRootVolume.isDominantCoweight_dominantCoweightOfNat c
  rw [← borelModulus_dominantCoweightOfNat_eq_rpow]
  exact ⟨henv.nonneg_of_dominant hq hdom, henv.upper_bound hdom⟩

/-- Lower shell volume bound from `IsCartanVolumeEnvelope` (`\label{thm:tbc-xi-shell-bridges}`). -/
theorem lower_bound_of_volumeEnvelope {r : ℕ} {q c₁ C_V : ℝ} {ρ_H : Fin r → ℝ}
    {V : (Fin r → ℤ) → ℝ} (henv : CartanRootVolume.IsCartanVolumeEnvelope q ρ_H V c₁ C_V)
    (c : Fin r → ℕ) :
    c₁ * q ^ (∑ i : Fin r, 2 * ρ_H i * (StabilizedBesselIntegral.dominantWeight c i : ℝ)) ≤
      V (CartanRootVolume.dominantCoweightOfNat c) := by
  rw [← borelModulus_dominantCoweightOfNat_eq_rpow]
  exact henv.lower_bound (CartanRootVolume.isDominantCoweight_dominantCoweightOfNat c)

/-- Dominant-cone Harish-Chandra upper bound on `multirankPadicXi`
(`\label{thm:tbc-xi-shell-bridges}`). -/
theorem multirankPadicXi_dominant_shell_le {r : ℕ} {q : ℝ} (hq : 1 < q) (ρ : Fin r → ℝ)
    (c : Fin r → ℕ) :
    HarishChandraXi.multirankPadicXi q ρ (CartanRootVolume.dominantCoweightOfNat c) ≤
      (1 + (StabilizedBesselIntegral.dominantWeightLen c : ℝ)) ^ r *
        q ^ (-(∑ i : Fin r, ρ i * (StabilizedBesselIntegral.dominantWeight c i : ℝ))) := by
  have hb := HarishChandraXi.multirankPadicXi_le_pow_one_add_sum_mul_rpow q hq ρ
    (CartanRootVolume.dominantCoweightOfNat c)
  rwa [sum_abs_dominantCoweightOfNat_eq_dominantWeightLen,
    sum_weighted_abs_dominantCoweightOfNat] at hb

/-- Bridge from `HasTemperedMatrixBound` with `multirankPadicXi` to `HasTemperedShellDecay`
(`\label{thm:tbc-xi-shell-bridges}`). -/
theorem hasTemperedShellDecay_of_multirankPadicXi_bound {r d : ℕ} {q C : ℝ} {ρ : Fin r → ℝ}
    {G : Type*} {μ : G → Fin r → ℤ} {a : (Fin r → ℤ) → G} {f : G → ℂ}
    (hq : 1 < q) (hsec : ∀ lam, μ (a lam) = lam)
    (hf : TemperedMatrixDecay.HasTemperedMatrixBound
      (fun g => HarishChandraXi.multirankPadicXi q ρ (μ g))
      (fun g => (CartanRootVolume.cartanLogNorm (μ g) : ℝ)) d C f) :
    StabilizedBesselIntegral.HasTemperedShellDecay q C (d + r) ρ
      (fun c => f (a (CartanRootVolume.dominantCoweightOfNat c))) := fun c => by
  let lam := CartanRootVolume.dominantCoweightOfNat c
  have hC : 0 ≤ C := ((TemperedMatrixDecay.hasTemperedMatrixBound_iff _ _ _ _ _).mp hf).1
  have hfg := ((TemperedMatrixDecay.hasTemperedMatrixBound_iff _ _ _ _ _).mp hf).2 (a lam)
  have hlen : (CartanRootVolume.cartanLogNorm lam : ℝ) =
      (StabilizedBesselIntegral.dominantWeightLen c : ℝ) := by
    exact_mod_cast cartanLogNorm_dominantCoweightOfNat_eq_dominantWeightLen c
  rw [hsec lam, hlen] at hfg
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (multirankPadicXi_dominant_shell_le hq ρ c) hC)
    (show 0 ≤ (1 + (StabilizedBesselIntegral.dominantWeightLen c : ℝ)) ^ d by positivity)
  refine le_trans hfg (le_of_le_of_eq hmul ?_)
  rw [pow_add]
  ring

/-! ### Section 2: Non-Archimedean Local GGP Bessel Convergence (Liu Proposition 2.1) -/

section WeylSymShell

variable {r : ℕ} {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Weyl-symmetrized sesquilinear Cartan shell map (`\label{def:tbc-weyl-sym-shell}`). -/
noncomputable def weylSymShellCoeff (π : TemperedMatrixDecay.UnitaryGroupRep G E)
    (S : Submodule ℂ E) (a : Multiplicative (Fin r → ℤ) →* G) :
    S →ₗ[ℂ] S →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ) where
  toFun v :=
    { toFun := fun w c =>
        let g := a (Multiplicative.ofAdd (CartanRootVolume.dominantCoweightOfNat c))
        (1 / 2 : ℂ) * (@inner ℂ E _ w.val (π.apply g v.val) +
          @inner ℂ E _ w.val (π.apply g⁻¹ v.val))
      map_add' := fun _ _ => funext fun _ => by
        simp only [Pi.add_apply, Submodule.coe_add, inner_add_left]
        ring
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, inner_smul_left]
        ring }
  map_add' _ _ := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      Submodule.coe_add, π.apply_add, inner_add_right]
    ring
  map_smul' _ _ := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_smul_of_tower, π.apply_smul, inner_smul_right]
    ring

/-- Pointwise formula for `weylSymShellCoeff` (`\label{def:tbc-weyl-sym-shell}`). -/
theorem weylSymShellCoeff_apply (π : TemperedMatrixDecay.UnitaryGroupRep G E) (S : Submodule ℂ E)
    (a : Multiplicative (Fin r → ℤ) →* G) (v w : S) (c : Fin r → ℕ) :
    weylSymShellCoeff π S a v w c =
      (1 / 2 : ℂ) *
        (@inner ℂ E _ w.val
          (π.apply (a (Multiplicative.ofAdd (CartanRootVolume.dominantCoweightOfNat c)))
            v.val) +
        @inner ℂ E _ w.val
          (π.apply (a (Multiplicative.ofAdd (CartanRootVolume.dominantCoweightOfNat c)))⁻¹
            v.val)) :=
  by rfl

/-- Origin shell evaluation `weylSymShellCoeff π S a v w 0 = ⟪w.val, v.val⟫_ℂ`
(`\label{lem:tbc-weyl-sym-props}`). -/
theorem weylSymShellCoeff_zero_shell (π : TemperedMatrixDecay.UnitaryGroupRep G E)
    (S : Submodule ℂ E) (a : Multiplicative (Fin r → ℤ) →* G) (v w : S) :
    weylSymShellCoeff π S a v w 0 = @inner ℂ E _ w.val v.val := by
  rw [weylSymShellCoeff_apply, show CartanRootVolume.dominantCoweightOfNat (0 : Fin r → ℕ) = 0 from
    funext fun _ => by simp [CartanRootVolume.dominantCoweightOfNat_apply], ofAdd_zero, map_one,
    inv_one, π.apply_one]
  ring

/-- Unconditional Hermitian symmetry of `weylSymShellCoeff` (`\label{lem:tbc-weyl-sym-props}`). -/
theorem conj_weylSymShellCoeff (π : TemperedMatrixDecay.UnitaryGroupRep G E) (S : Submodule ℂ E)
    (a : Multiplicative (Fin r → ℤ) →* G) (v w : S) (c : Fin r → ℕ) :
    starRingEnd ℂ (weylSymShellCoeff π S a v w c) = weylSymShellCoeff π S a w v c := by
  rw [weylSymShellCoeff_apply, weylSymShellCoeff_apply, map_mul, map_add, map_div₀, map_one,
    map_ofNat, inner_conj_symm, inner_conj_symm, π.inner_apply_left, π.inner_apply_left,
    inv_inv, add_comm]

/-- `multirankPadicXi` seminorm bound along `a` (`\label{def:tbc-weyl-sym-shell}`). -/
@[expose] def HasPadicXiTorusBound (q : ℝ) (ρ : Fin r → ℝ)
    (π : TemperedMatrixDecay.UnitaryGroupRep G E)
    (S : Submodule ℂ E) (a : Multiplicative (Fin r → ℤ) →* G) (p : Seminorm ℂ S)
    (p_ext : E → ℝ) (d : ℕ) : Prop :=
  (∀ u : S, p_ext u.val = p u) ∧
    TemperedMatrixDecay.TemperedSeminormBound
      (fun x => HarishChandraXi.multirankPadicXi q ρ (Multiplicative.toAdd x))
      (fun x => (CartanRootVolume.cartanLogNorm (Multiplicative.toAdd x) : ℝ))
      (π.compHom a) (S : Set E) p_ext d

/-- `HasPadicXiTorusBound` upgrades `weylSymShellCoeff` to `HasTemperedShellDecay`
(`\label{lem:tbc-weyl-sym-props}`). -/
theorem hasTemperedShellDecay_weylSymShellCoeff {d : ℕ} {q : ℝ} {ρ : Fin r → ℝ}
    {π : TemperedMatrixDecay.UnitaryGroupRep G E} {S : Submodule ℂ E}
    {a : Multiplicative (Fin r → ℤ) →* G} {p : Seminorm ℂ S} {p_ext : E → ℝ}
    (hq : 1 < q) (hπ : HasPadicXiTorusBound q ρ π S a p p_ext d) (v w : S) :
    StabilizedBesselIntegral.HasTemperedShellDecay q (p v * p w) (d + r) ρ
      (weylSymShellCoeff π S a v w) := fun c => by
  let lam := CartanRootVolume.dominantCoweightOfNat c
  let x := Multiplicative.ofAdd lam
  have hnorm : ∀ y : Multiplicative (Fin r → ℤ),
      ‖@inner ℂ E _ w.val (π.apply (a y) v.val)‖ =
      ‖TemperedMatrixDecay.hilbertMatrixCoeff (π.compHom a) v.val w.val y‖ := fun y => by
    rw [TemperedMatrixDecay.hilbertMatrixCoeff_compHom,
      TemperedMatrixDecay.hilbertMatrixCoeff_apply, ← inner_conj_symm, RCLike.norm_conj]
  have hb_pos := hπ.2.2 v.val v.property w.val w.property x
  have hb_neg := hπ.2.2 v.val v.property w.val w.property x⁻¹
  dsimp only at hb_pos hb_neg
  have hlen : (CartanRootVolume.cartanLogNorm lam : ℝ) =
      (StabilizedBesselIntegral.dominantWeightLen c : ℝ) := by
    exact_mod_cast cartanLogNorm_dominantCoweightOfNat_eq_dominantWeightLen c
  rw [show Multiplicative.toAdd x = lam from rfl, hπ.1 v, hπ.1 w, hlen] at hb_pos
  rw [show Multiplicative.toAdd x⁻¹ = -lam from rfl, HarishChandraXi.multirankPadicXi_neg,
    CartanRootVolume.cartanLogNorm_neg, hπ.1 v, hπ.1 w, hlen] at hb_neg
  have hhalf_norm : ‖weylSymShellCoeff π S a v w c‖ ≤
      p v * p w * HarishChandraXi.multirankPadicXi q ρ lam *
        (1 + (StabilizedBesselIntegral.dominantWeightLen c : ℝ)) ^ d := by
    rw [weylSymShellCoeff_apply, ← map_inv a x, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have htri := norm_add_le (@inner ℂ E _ w.val (π.apply (a x) v.val))
      (@inner ℂ E _ w.val (π.apply (a x⁻¹) v.val))
    rw [hnorm x, hnorm x⁻¹] at htri
    linarith
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (multirankPadicXi_dominant_shell_le hq ρ c)
      (mul_nonneg (apply_nonneg p v) (apply_nonneg p w)))
    (show 0 ≤ (1 + (StabilizedBesselIntegral.dominantWeightLen c : ℝ)) ^ d by positivity)
  refine le_trans hhalf_norm (le_of_le_of_eq hmul ?_)
  rw [pow_add]
  ring

end WeylSymShell

/-- Parabolic unipotent Bessel half-modulus shell factor $q^{k |\lambda(c)|}$
(`\label{def:tbc-weyl-sym-shell}`). -/
noncomputable def unipModulusFactor {r : ℕ} (k : ℕ) (q : ℝ) (c : Fin r → ℕ) : ℝ :=
  q ^ (∑ i : Fin r, (k : ℝ) * (StabilizedBesselIntegral.dominantWeight c i : ℝ))

/-- In co-rank $1$ (`k = 0`), `unipModulusFactor` equals `1` (`\label{lem:tbc-weyl-sym-props}`). -/
@[scoped simp]
theorem unipModulusFactor_zero_corank {r : ℕ} (q : ℝ) (c : Fin r → ℕ) :
    unipModulusFactor 0 q c = 1 := by simp [unipModulusFactor]

/-- Nonnegativity of `unipModulusFactor` for `q ≥ 0` (`\label{lem:tbc-weyl-sym-props}`). -/
theorem unipModulusFactor_nonneg {r : ℕ} (k : ℕ) {q : ℝ} (hq : 0 ≤ q) (c : Fin r → ℕ) :
    0 ≤ unipModulusFactor k q c := Real.rpow_nonneg hq _

/-- Sesquilinear shell map weighted by `unipModulusFactor` (`\label{def:tbc-weyl-sym-shell}`). -/
noncomputable def unipModulusWeightedShellMap {r : ℕ} {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    (k : ℕ) (q : ℝ) (Φ : E₂ →ₗ[ℂ] E₂ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ)) :
    E₂ →ₗ[ℂ] E₂ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ) where
  toFun v :=
    { toFun := fun w c => (unipModulusFactor k q c : ℂ) * Φ v w c
      map_add' := fun _ _ => funext fun _ => by simp only [map_add, Pi.add_apply, mul_add]
      map_smul' := fun _ _ => funext fun _ => by
        simp only [map_smulₛₗ, Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' _ _ := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, map_add,
      mul_add]
  map_smul' _ _ := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, map_smul]
    ring

/-- Pointwise evaluation of `unipModulusWeightedShellMap` (`\label{def:tbc-weyl-sym-shell}`). -/
theorem unipModulusWeightedShellMap_apply {r : ℕ} {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    (k : ℕ) (q : ℝ) (Φ : E₂ →ₗ[ℂ] E₂ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ))
    (v w : E₂) (c : Fin r → ℕ) :
    unipModulusWeightedShellMap k q Φ v w c = (unipModulusFactor k q c : ℂ) * Φ v w c := by rfl

/-- In co-rank $1$ (`k = 0`), `unipModulusWeightedShellMap` fixes `Φ`
(`\label{lem:tbc-weyl-sym-props}`). -/
theorem unipModulusWeightedShellMap_zero_corank {r : ℕ} {E₂ : Type*}
    [AddCommGroup E₂] [Module ℂ E₂] (q : ℝ)
    (Φ : E₂ →ₗ[ℂ] E₂ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ)) (v w : E₂) (c : Fin r → ℕ) :
    unipModulusWeightedShellMap 0 q Φ v w c = Φ v w c := by
  rw [unipModulusWeightedShellMap_apply, unipModulusFactor_zero_corank, Complex.ofReal_one,
    one_mul]

/-- Hermitian symmetry preservation (`\label{lem:tbc-weyl-sym-props}`). -/
theorem conj_unipModulusWeightedShellMap {r : ℕ} {E₂ : Type*} [AddCommGroup E₂] [Module ℂ E₂]
    (k : ℕ) (q : ℝ) (Φ : E₂ →ₗ[ℂ] E₂ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ)) (v w : E₂)
    (c : Fin r → ℕ) (hH : starRingEnd ℂ (Φ v w c) = Φ w v c) :
    starRingEnd ℂ (unipModulusWeightedShellMap k q Φ v w c) =
      unipModulusWeightedShellMap k q Φ w v c := by
  rw [unipModulusWeightedShellMap_apply, unipModulusWeightedShellMap_apply, map_mul,
    Complex.conj_ofReal, hH]

/-- Effective Harish-Chandra exponent $\rho_{U_{m + 2k + 1}, i} - k$
(`\label{def:tbc-ggp-local-period}`). -/
noncomputable def ggpEffectiveRho₂ (m k r : ℕ) (_hr : 2 * r ≤ m + 2 * k + 1) (i : Fin r) : ℝ :=
  CartanRootVolume.cartanRhoWeight (m + 2 * k + 1) r i - (k : ℝ)

/-- Pointwise formula for `ggpEffectiveRho₂` (`\label{def:tbc-ggp-local-period}`). -/
theorem ggpEffectiveRho₂_apply (m k r : ℕ) (_hr : 2 * r ≤ m + 2 * k + 1) (i : Fin r) :
    ggpEffectiveRho₂ m k r _hr i =
      CartanRootVolume.cartanRhoWeight (m + 2 * k + 1) r i - (k : ℝ) := by rfl

/-- Weighting by `unipModulusFactor k q` shifts `HasTemperedShellDecay` by `-(k : ℝ)`
(`\label{lem:tbc-weyl-sym-props}`). -/
theorem hasTemperedShellDecay_unipModulusWeightedShellMap {r d : ℕ} {q C : ℝ} {ρ : Fin r → ℝ}
    {Φ : (Fin r → ℕ) → ℂ} (k : ℕ) (hq : 0 < q)
    (hΦ : StabilizedBesselIntegral.HasTemperedShellDecay q C d ρ Φ) :
    StabilizedBesselIntegral.HasTemperedShellDecay q C d (fun i => ρ i - (k : ℝ))
      (fun c => (unipModulusFactor k q c : ℂ) * Φ c) := fun c => by
  rw [norm_mul, Complex.norm_of_nonneg (unipModulusFactor_nonneg k hq.le c)]
  refine le_trans (mul_le_mul_of_nonneg_left (hΦ c) (unipModulusFactor_nonneg k hq.le c))
    (le_of_eq ?_)
  dsimp only [unipModulusFactor]
  have hprod : q ^ (∑ i : Fin r, (k : ℝ) * (StabilizedBesselIntegral.dominantWeight c i : ℝ)) *
      (C * (1 + (StabilizedBesselIntegral.dominantWeightLen c : ℝ)) ^ d *
        q ^ (-(∑ i : Fin r, ρ i * (StabilizedBesselIntegral.dominantWeight c i : ℝ)))) =
      C * (1 + (StabilizedBesselIntegral.dominantWeightLen c : ℝ)) ^ d *
        (q ^ (∑ i : Fin r, (k : ℝ) * (StabilizedBesselIntegral.dominantWeight c i : ℝ)) *
          q ^ (-(∑ i : Fin r, ρ i * (StabilizedBesselIntegral.dominantWeight c i : ℝ)))) := by
    ring
  rw [hprod, ← Real.rpow_add hq]
  congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Universal GGP coordinate margin $\rho_{U_m, i} + (\rho_{U_{m+2k+1}, i} - k) - 2\rho_{U_m, i}
= 1 / 2$ (`\label{thm:tbc-liu-prop-2-1}`). -/
theorem ggp_root_modulus_margin_eq_half (m k r : ℕ) (hr : 2 * r ≤ m) (i : Fin r) :
    CartanRootVolume.cartanRhoWeight m r i +
      ggpEffectiveRho₂ m k r (by omega) i -
      2 * CartanRootVolume.cartanRhoWeight m r i = 1 / 2 := by
  rw [ggpEffectiveRho₂_apply, cartanRhoWeight_eq_unitaryRho _ _ hr,
    cartanRhoWeight_eq_unitaryRho _ _ (by omega)]
  linarith [BesselSubgroupModulus.corankOdd_unitaryRho_add_sub m k i.val,
    BesselSubgroupModulus.two_mul_unitaryRho m i.val]

/-- Quantitative four-seminorm constant $C_{\mathrm{GGP}}(C_V, r, d_1, d_2, q)$
(`\label{def:tbc-ggp-local-period}`). -/
noncomputable def ggpBesselBoundConst (C_vol : ℝ) (r d₁ d₂ : ℕ) (q : ℝ) : ℝ :=
  C_vol * StabilizedBesselIntegral.nonArchBesselConst r (d₁ + r + (d₂ + r)) q (1 / 2)

section LiuProposition21

variable {m k r d₁ d₂ : ℕ} {q c_vol C_vol : ℝ} {V_raw : (Fin r → ℤ) → ℝ}
  {H N G₂ E₁ E₂ : Type*} [Group H] [Group N] [Group G₂] {act : H →* MulAut N}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
  {π₁ : TemperedMatrixDecay.UnitaryGroupRep H E₁} {S₁ : Submodule ℂ E₁}
  {a_H : Multiplicative (Fin r → ℤ) →* H} {p₁ : Seminorm ℂ S₁} {p₁_ext : E₁ → ℝ}
  {π₂ : TemperedMatrixDecay.UnitaryGroupRep G₂ E₂} {S₂ : Submodule ℂ E₂}
  {ιH : H →* G₂} {p₂ : Seminorm ℂ S₂} {p₂_ext : E₂ → ℝ}

/-- Bessel subgroup embedding, generic character torus triviality, and Harish-Chandra
`IsTemperedUnitaryRep` properties along the split Cartan torus on $U_m \times U_{m + 2k + 1}$
(`\label{thm:tbc-liu-prop-2-1}`). -/
theorem besselSubgroup_and_tempered_corankOdd (_hr : 2 * r ≤ m) (ιH : H →* G₂) (ιN : N →* G₂)
    (hconj : ∀ (h : H) (u : N), ιH h * ιN u * (ιH h)⁻¹ = ιN (act h u))
    (hN : Function.Injective ιN) (ψ : BesselSubgroupModulus.GenericUnipotentChar act)
    (a_H : Multiplicative (Fin r → ℤ) →* H)
    (hdense₁ : Dense (S₁ : Set E₁)) (hinv₁ : TemperedMatrixDecay.IsGInvariantSet π₁ (S₁ : Set E₁))
    (hπ₁ : HasPadicXiTorusBound q (CartanRootVolume.cartanRhoWeight m r) π₁ S₁ a_H p₁ p₁_ext d₁)
    (hdense₂ : Dense (S₂ : Set E₂)) (hinv₂ : TemperedMatrixDecay.IsGInvariantSet π₂ (S₂ : Set E₂))
    (hπ₂ : HasPadicXiTorusBound q
      (CartanRootVolume.cartanRhoWeight (m + 2 * k + 1) r)
      π₂ S₂ (ιH.comp a_H) p₂ p₂_ext d₂) :
    Function.Injective (BesselSubgroupModulus.BesselSemidirect.toProductSubgroup ιH ιN hconj) ∧
      (∀ x, BesselSubgroupModulus.besselChar ψ
        (BesselSubgroupModulus.BesselSemidirect.inl act (a_H x)) = 1) ∧
      TemperedMatrixDecay.IsTemperedUnitaryRep
        (fun x => HarishChandraXi.multirankPadicXi q
          (CartanRootVolume.cartanRhoWeight m r) (Multiplicative.toAdd x))
        (fun x => (CartanRootVolume.cartanLogNorm (Multiplicative.toAdd x) : ℝ))
        (π₁.compHom a_H) (S₁ : Set E₁) ∧
      TemperedMatrixDecay.IsTemperedUnitaryRep
        (fun x => HarishChandraXi.multirankPadicXi q
          (CartanRootVolume.cartanRhoWeight (m + 2 * k + 1) r) (Multiplicative.toAdd x))
        (fun x => (CartanRootVolume.cartanLogNorm (Multiplicative.toAdd x) : ℝ))
        (π₂.compHom (ιH.comp a_H)) (S₂ : Set E₂) :=
  ⟨BesselSubgroupModulus.BesselSemidirect.toProductSubgroup_injective ιH hconj hN,
   fun x => BesselSubgroupModulus.besselChar_inl ψ (a_H x),
   hπ₁.2.isTemperedUnitaryRep hdense₁ fun x v hv => hinv₁ (a_H x) v hv,
   hπ₂.2.isTemperedUnitaryRep hdense₂ fun x v hv => hinv₂ (ιH (a_H x)) v hv⟩

/-- Local Gan–Gross–Prasad matrix-coefficient Bessel pairing $\alpha_v(v_1, w_1; v_2, w_2)$ on
$U_m \times U_{m + 2k + 1}$ (`\label{def:tbc-ggp-local-period}`). -/
noncomputable def ggpLocalBesselPeriod (k : ℕ) (q : ℝ) (V_raw : (Fin r → ℤ) → ℝ)
    (π₁ : TemperedMatrixDecay.UnitaryGroupRep H E₁) (S₁ : Submodule ℂ E₁)
    (a_H : Multiplicative (Fin r → ℤ) →* H)
    (π₂ : TemperedMatrixDecay.UnitaryGroupRep G₂ E₂) (S₂ : Submodule ℂ E₂)
    (ιH : H →* G₂) (v₁ w₁ : S₁) (v₂ w₂ : S₂) : ℂ :=
  StabilizedBesselIntegral.localBesselPairing
    (fun c => V_raw (CartanRootVolume.dominantCoweightOfNat c))
    (weylSymShellCoeff π₁ S₁ a_H)
    (unipModulusWeightedShellMap k q (weylSymShellCoeff π₂ S₂ (ιH.comp a_H))) v₁ w₁ v₂ w₂

/-- **Liu Proposition 2.1 (Absolute Summability, Complex Summability, and Quantitative
Four-Seminorm Bound)** (`\label{thm:tbc-liu-prop-2-1}`). -/
theorem summable_and_norm_ggpLocalBesselPeriod (hr : 2 * r ≤ m) (hq : 1 < q)
    (henv : CartanRootVolume.IsCartanVolumeEnvelope q
      (CartanRootVolume.cartanRhoWeight m r) V_raw c_vol C_vol)
    (hπ₁ : HasPadicXiTorusBound q (CartanRootVolume.cartanRhoWeight m r) π₁ S₁ a_H p₁ p₁_ext d₁)
    (hπ₂ : HasPadicXiTorusBound q
      (CartanRootVolume.cartanRhoWeight (m + 2 * k + 1) r)
      π₂ S₂ (ιH.comp a_H) p₂ p₂_ext d₂)
    (v₁ w₁ : S₁) (v₂ w₂ : S₂) :
    Summable (fun c : Fin r → ℕ =>
        ‖(V_raw (CartanRootVolume.dominantCoweightOfNat c) : ℂ) *
          weylSymShellCoeff π₁ S₁ a_H v₁ w₁ c *
          unipModulusWeightedShellMap k q (weylSymShellCoeff π₂ S₂ (ιH.comp a_H)) v₂ w₂ c‖) ∧
      Summable (fun c : Fin r → ℕ =>
        (V_raw (CartanRootVolume.dominantCoweightOfNat c) : ℂ) *
          weylSymShellCoeff π₁ S₁ a_H v₁ w₁ c *
          unipModulusWeightedShellMap k q (weylSymShellCoeff π₂ S₂ (ιH.comp a_H)) v₂ w₂ c) ∧
      ‖ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂ w₂‖ ≤
        ggpBesselBoundConst C_vol r d₁ d₂ q * p₁ v₁ * p₁ w₁ * p₂ v₂ * p₂ w₂ := by
  have hCV := le_trans henv.lower_pos.le henv.lower_le_upper
  have hvol := isCartanShellVolume_of_volumeEnvelope (zero_lt_one.trans hq).le henv
  have hd₁ := hasTemperedShellDecay_weylSymShellCoeff hq hπ₁
  have hd₂ := fun u₂ z₂ => hasTemperedShellDecay_unipModulusWeightedShellMap k
    (zero_lt_one.trans hq) (hasTemperedShellDecay_weylSymShellCoeff hq hπ₂ u₂ z₂)
  have hm := fun i => (ggp_root_modulus_margin_eq_half m k r hr i).ge
  have hnorm := StabilizedBesselIntegral.summable_norm_localBesselSeries hq
    (by norm_num : (0 : ℝ) < 1 / 2) hCV (mul_nonneg (apply_nonneg p₁ v₁) (apply_nonneg p₁ w₁))
    (mul_nonneg (apply_nonneg p₂ v₂) (apply_nonneg p₂ w₂)) hm hvol (hd₁ v₁ w₁) (hd₂ v₂ w₂)
  exact ⟨hnorm, hnorm.of_norm, StabilizedBesselIntegral.norm_localBesselPairing_le p₁ p₂ hq
    (by norm_num : (0 : ℝ) < 1 / 2) hCV hm hvol hd₁ hd₂ v₁ w₁ v₂ w₂⟩

/-- **Liu Proposition 2.1 (Joint Four-Variable Sesquilinearity)**
(`\label{thm:tbc-liu-prop-2-1}`). -/
theorem ggpLocalBesselPeriod_sesquilinear (hr : 2 * r ≤ m) (hq : 1 < q)
    (henv : CartanRootVolume.IsCartanVolumeEnvelope q
      (CartanRootVolume.cartanRhoWeight m r) V_raw c_vol C_vol)
    (hπ₁ : HasPadicXiTorusBound q (CartanRootVolume.cartanRhoWeight m r) π₁ S₁ a_H p₁ p₁_ext d₁)
    (hπ₂ : HasPadicXiTorusBound q
      (CartanRootVolume.cartanRhoWeight (m + 2 * k + 1) r)
      π₂ S₂ (ιH.comp a_H) p₂ p₂_ext d₂)
    (z₁ z₂ : ℂ) (v₁ v₁' w₁ w₁' : S₁) (v₂ v₂' w₂ w₂' : S₂) :
    ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH (z₁ • v₁ + z₂ • v₁') w₁ v₂ w₂ =
        z₁ * ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂ w₂ +
          z₂ * ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁' w₁ v₂ w₂ ∧
      ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ (z₁ • v₂ + z₂ • v₂') w₂ =
        z₁ * ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂ w₂ +
          z₂ * ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂' w₂ ∧
      ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ (z₁ • w₁ + z₂ • w₁') v₂ w₂ =
        starRingEnd ℂ z₁ * ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂ w₂ +
          starRingEnd ℂ z₂ * ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁' v₂ w₂ ∧
      ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂ (z₁ • w₂ + z₂ • w₂') =
        starRingEnd ℂ z₁ * ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂ w₂ +
          starRingEnd ℂ z₂ * ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂ w₂' :=
  ⟨StabilizedBesselIntegral.localBesselPairing_linear_v₁ _ _ _ z₁ z₂
    (summable_and_norm_ggpLocalBesselPeriod hr hq henv hπ₁ hπ₂ v₁ w₁ v₂ w₂).2.1
    (summable_and_norm_ggpLocalBesselPeriod hr hq henv hπ₁ hπ₂ v₁' w₁ v₂ w₂).2.1,
   StabilizedBesselIntegral.localBesselPairing_linear_v₂ _ _ _ z₁ z₂
    (summable_and_norm_ggpLocalBesselPeriod hr hq henv hπ₁ hπ₂ v₁ w₁ v₂ w₂).2.1
    (summable_and_norm_ggpLocalBesselPeriod hr hq henv hπ₁ hπ₂ v₁ w₁ v₂' w₂).2.1,
   StabilizedBesselIntegral.localBesselPairing_conjLinear_w₁ _ _ _ z₁ z₂
    (summable_and_norm_ggpLocalBesselPeriod hr hq henv hπ₁ hπ₂ v₁ w₁ v₂ w₂).2.1
    (summable_and_norm_ggpLocalBesselPeriod hr hq henv hπ₁ hπ₂ v₁ w₁' v₂ w₂).2.1,
   StabilizedBesselIntegral.localBesselPairing_conjLinear_w₂ _ _ _ z₁ z₂
    (summable_and_norm_ggpLocalBesselPeriod hr hq henv hπ₁ hπ₂ v₁ w₁ v₂ w₂).2.1
    (summable_and_norm_ggpLocalBesselPeriod hr hq henv hπ₁ hπ₂ v₁ w₁ v₂ w₂').2.1⟩

/-- **Liu Proposition 2.1 (Hermitian Symmetry and Diagonal Reality)**
(`\label{thm:tbc-liu-prop-2-1}`). -/
theorem conj_and_im_diag_ggpLocalBesselPeriod (k : ℕ) (q : ℝ) (V_raw : (Fin r → ℤ) → ℝ)
    (π₁ : TemperedMatrixDecay.UnitaryGroupRep H E₁) (S₁ : Submodule ℂ E₁)
    (a_H : Multiplicative (Fin r → ℤ) →* H)
    (π₂ : TemperedMatrixDecay.UnitaryGroupRep G₂ E₂) (S₂ : Submodule ℂ E₂)
    (ιH : H →* G₂) (v₁ w₁ : S₁) (v₂ w₂ : S₂) :
    starRingEnd ℂ (ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ w₁ v₂ w₂) =
        ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH w₁ v₁ w₂ v₂ ∧
      (ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH v₁ v₁ v₂ v₂).im = 0 := by
  have hconj : ∀ (u₁ z₁ : S₁) (u₂ z₂ : S₂),
      starRingEnd ℂ (ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH u₁ z₁ u₂ z₂) =
        ggpLocalBesselPeriod k q V_raw π₁ S₁ a_H π₂ S₂ ιH z₁ u₁ z₂ u₂ := fun u₁ z₁ u₂ z₂ =>
    StabilizedBesselIntegral.conj_localBesselPairing _ _ _ u₁ z₁ u₂ z₂
      (fun c => conj_weylSymShellCoeff π₁ S₁ a_H u₁ z₁ c)
      (fun c => conj_unipModulusWeightedShellMap k q _ u₂ z₂ c
        (conj_weylSymShellCoeff π₂ S₂ (ιH.comp a_H) u₂ z₂ c))
  exact ⟨hconj v₁ w₁ v₂ w₂, Complex.conj_eq_iff_im.mp (hconj v₁ v₁ v₂ v₂)⟩

end LiuProposition21

/-! ### Section 3: Archimedean Orbital-$\Xi_{\mathbb{R}}$ GGP Bessel Convergence -/

/-- Archimedean matrix-coefficient decay governed by `HarishChandraXi.archRankOneXi (2 * ρ * t)`
(`\label{def:tbc-arch-orbital-xi}`). -/
@[expose] def HasArchOrbitalXiBound (C : ℝ) (d : ℕ) (ρ : ℝ) (φ : ℝ → ℂ) : Prop :=
  0 ≤ C ∧ ∀ t ∈ Set.Ici (0 : ℝ),
    ‖φ t‖ ≤ C * HarishChandraXi.archRankOneXi (2 * ρ * t) * (1 + t) ^ d

/-- Canonical Archimedean spherical envelope $t \mapsto \Xi_{\mathbb{R}}(2\rho t)\,(1 + t)^d$
(`\label{def:tbc-arch-orbital-xi}`). -/
noncomputable def archOrbitalXiEnvelope (d : ℕ) (ρ : ℝ) (t : ℝ) : ℂ :=
  ((HarishChandraXi.archRankOneXi (2 * ρ * t) * (1 + t) ^ d : ℝ) : ℂ)

/-- Pointwise evaluation of `archOrbitalXiEnvelope` (`\label{def:tbc-arch-orbital-xi}`). -/
theorem archOrbitalXiEnvelope_apply (d : ℕ) (ρ : ℝ) (t : ℝ) :
    archOrbitalXiEnvelope d ρ t =
      ((HarishChandraXi.archRankOneXi (2 * ρ * t) * (1 + t) ^ d : ℝ) : ℂ) := by rfl

/-- Continuity of `archOrbitalXiEnvelope` on `ℝ` (`\label{def:tbc-arch-orbital-xi}`). -/
theorem continuous_archOrbitalXiEnvelope (d : ℕ) (ρ : ℝ) :
    Continuous (archOrbitalXiEnvelope d ρ) :=
  Complex.continuous_ofReal.comp
    ((HarishChandraXi.continuous_archRankOneXi.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.add continuous_id).pow d))

/-- `archOrbitalXiEnvelope d ρ` satisfies `HasArchOrbitalXiBound 1 d ρ`
(`\label{def:tbc-arch-orbital-xi}`). -/
theorem hasArchOrbitalXiBound_archOrbitalXiEnvelope (d : ℕ) (ρ : ℝ) :
    HasArchOrbitalXiBound 1 d ρ (archOrbitalXiEnvelope d ρ) := ⟨zero_le_one, fun t ht => by
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  have hxi := (HarishChandraXi.archRankOneXi_pos (2 * ρ * t)).le
  rw [archOrbitalXiEnvelope_apply, Complex.norm_of_nonneg (mul_nonneg hxi (by positivity)),
    one_mul]⟩

/-- Pure exponential decay `t ↦ exp(-ρ t)` satisfies `HasArchOrbitalXiBound 1 0 ρ` for `0 ≤ ρ`
via `exp(-|s| / 2) ≤ Ξ_ℝ(s)` (`\label{def:tbc-arch-orbital-xi}`). -/
theorem hasArchOrbitalXiBound_exp_neg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasArchOrbitalXiBound 1 0 ρ (fun t : ℝ => ((Real.exp (-ρ * t) : ℝ) : ℂ)) :=
  ⟨zero_le_one, fun t ht => by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have hlow := HarishChandraXi.exp_neg_abs_div_two_le_archRankOneXi (2 * ρ * t)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ρ * t), show -(2 * ρ * t) / 2 = -ρ * t by ring]
      at hlow
    rw [Complex.norm_of_nonneg (Real.exp_nonneg _), one_mul, pow_zero, mul_one]
    exact hlow⟩

/-- Bridge from `HasArchOrbitalXiBound` to `StabilizedBesselIntegral.HasArchTemperedDecay`
(`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem HasArchOrbitalXiBound.toHasArchTemperedDecay {C : ℝ} {d : ℕ} {ρ : ℝ} {φ : ℝ → ℂ}
    (hρ : 0 ≤ ρ) (hφ : HasArchOrbitalXiBound C d ρ φ) :
    StabilizedBesselIntegral.HasArchTemperedDecay (C * max 1 (2 * ρ)) (d + 1) ρ φ := fun t ht => by
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  have hxi := HarishChandraXi.archRankOneXi_le_one_add_abs_mul_exp (2 * ρ * t)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ρ * t), show -(2 * ρ * t) / 2 = -ρ * t by ring] at hxi
  have hlin : 1 + 2 * ρ * t ≤ max 1 (2 * ρ) * (1 + t) := by
    nlinarith [le_max_left 1 (2 * ρ), le_max_right 1 (2 * ρ)]
  have hxi' := le_trans hxi (mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _))
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi' hφ.1)
    (pow_nonneg (by linarith : 0 ≤ 1 + t) d)
  refine le_trans (hφ.2 t ht) (le_of_le_of_eq hmul ?_)
  rw [pow_succ]
  ring

/-- Hyperbolic Weyl Jacobian `(Real.sinh t) ^ k` satisfies `IsArchJacobianBound 1 (k / 2)`
(`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem isArchJacobianBound_sinh_pow (k : ℕ) :
    StabilizedBesselIntegral.IsArchJacobianBound 1 ((k : ℝ) / 2) (fun t => (Real.sinh t) ^ k) :=
  fun t ht => by
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  have hsinh_nn : 0 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
  have hsinh_le : Real.sinh t ≤ Real.exp t := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-t), Real.exp_pos t]
  rw [Real.norm_of_nonneg (pow_nonneg hsinh_nn k), one_mul]
  have hpow := pow_le_pow_left₀ hsinh_nn hsinh_le k
  rwa [← Real.exp_nat_mul, show (k : ℝ) * t = 2 * ((k : ℝ) / 2) * t by ring] at hpow

/-- Co-rank-$1$ unitary root-weight identities and margin $1 / 2$
(`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem corankOne_arch_unitary_weights (m : ℕ) :
    BesselSubgroupModulus.unitaryTwoRho m 0 = (m : ℝ) - 1 ∧
      BesselSubgroupModulus.unitaryRho m 0 + BesselSubgroupModulus.unitaryRho (m + 1) 0 =
        (m : ℝ) - 1 / 2 ∧
      BesselSubgroupModulus.unitaryRho m 0 + BesselSubgroupModulus.unitaryRho (m + 1) 0 -
        2 * BesselSubgroupModulus.unitaryRho m 0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BesselSubgroupModulus.unitaryTwoRho_def]
    norm_num
  · rw [BesselSubgroupModulus.corankOne_unitaryRho_add, BesselSubgroupModulus.unitaryTwoRho_def]
    norm_num
    ring
  · rw [BesselSubgroupModulus.corankOne_unitaryRho_add, BesselSubgroupModulus.two_mul_unitaryRho]
    ring

private lemma unitaryRho_zero_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ BesselSubgroupModulus.unitaryRho n 0 := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [BesselSubgroupModulus.unitaryRho_def]
  norm_num
  linarith

private lemma corankOne_arch_margin_pos (m : ℕ) :
    0 < BesselSubgroupModulus.unitaryRho m 0 +
      BesselSubgroupModulus.unitaryRho (m + 1) 0 - 2 * BesselSubgroupModulus.unitaryRho m 0 := by
  rw [(corankOne_arch_unitary_weights m).2.2]
  norm_num

section ArchOrbitalXiBessel

variable {m d₁ d₂ : ℕ} {C_J C₁ C₂ : ℝ} {J_H : ℝ → ℝ} {φ₁ φ₂ : ℝ → ℂ}

/-- **Archimedean Orbital-$\Xi_{\mathbb{R}}$ GGP Bessel Integrability Theorem** on `[0, ∞)`
(`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem integrableOn_archOrbitalXiBessel (hm : 1 ≤ m) (hCJ : 0 ≤ C_J)
    (hcJ : ContinuousOn J_H (Set.Ici 0)) (hc₁ : ContinuousOn φ₁ (Set.Ici 0))
    (hc₂ : ContinuousOn φ₂ (Set.Ici 0))
    (hJ : StabilizedBesselIntegral.IsArchJacobianBound C_J
      (BesselSubgroupModulus.unitaryRho m 0) J_H)
    (hφ₁ : HasArchOrbitalXiBound C₁ d₁ (BesselSubgroupModulus.unitaryRho m 0) φ₁)
    (hφ₂ : HasArchOrbitalXiBound C₂ d₂ (BesselSubgroupModulus.unitaryRho (m + 1) 0) φ₂) :
    IntegrableOn (fun t : ℝ => (J_H t : ℂ) * φ₁ t * φ₂ t) (Set.Ici 0) :=
  StabilizedBesselIntegral.integrableOn_archBesselIntegral_of_continuousOn
    (corankOne_arch_margin_pos m) hCJ (mul_nonneg hφ₁.1 (by positivity))
    (mul_nonneg hφ₂.1 (by positivity)) hcJ hc₁ hc₂ hJ
    (hφ₁.toHasArchTemperedDecay (unitaryRho_zero_nonneg hm))
    (hφ₂.toHasArchTemperedDecay (unitaryRho_zero_nonneg (Nat.le_succ_of_le hm)))

/-- Explicit norm bound on `archBesselIntegral` under `HasArchOrbitalXiBound`
(`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem norm_archOrbitalXiBessel_le (hm : 1 ≤ m) (hCJ : 0 ≤ C_J)
    (hJ : StabilizedBesselIntegral.IsArchJacobianBound C_J
      (BesselSubgroupModulus.unitaryRho m 0) J_H)
    (hφ₁ : HasArchOrbitalXiBound C₁ d₁ (BesselSubgroupModulus.unitaryRho m 0) φ₁)
    (hφ₂ : HasArchOrbitalXiBound C₂ d₂ (BesselSubgroupModulus.unitaryRho (m + 1) 0) φ₂) :
    ‖StabilizedBesselIntegral.archBesselIntegral J_H φ₁ φ₂‖ ≤
      C_J * (C₁ * max 1 (2 * BesselSubgroupModulus.unitaryRho m 0)) *
        (C₂ * max 1 (2 * BesselSubgroupModulus.unitaryRho (m + 1) 0)) *
        StabilizedBesselIntegral.archPolyExpConst (d₁ + 1 + (d₂ + 1)) (1 / 2) := by
  have hb := StabilizedBesselIntegral.norm_archBesselIntegral_le (corankOne_arch_margin_pos m) hCJ
    (mul_nonneg hφ₁.1 (by positivity)) (mul_nonneg hφ₂.1 (by positivity)) hJ
    (hφ₁.toHasArchTemperedDecay (unitaryRho_zero_nonneg hm))
    (hφ₂.toHasArchTemperedDecay (unitaryRho_zero_nonneg (Nat.le_succ_of_le hm)))
  rwa [(corankOne_arch_unitary_weights m).2.2] at hb

/-- Unconditional bilinearity of `archBesselIntegral` under `HasArchOrbitalXiBound`
(`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem archOrbitalXiBessel_bilinear {d₁' d₂' : ℕ} {C₁' C₂' : ℝ} {ψ₁ ψ₂ : ℝ → ℂ} (a b : ℂ)
    (hm : 1 ≤ m) (hCJ : 0 ≤ C_J) (hcJ : ContinuousOn J_H (Set.Ici 0))
    (hc₁ : ContinuousOn φ₁ (Set.Ici 0)) (hc₁' : ContinuousOn ψ₁ (Set.Ici 0))
    (hc₂ : ContinuousOn φ₂ (Set.Ici 0)) (hc₂' : ContinuousOn ψ₂ (Set.Ici 0))
    (hJ : StabilizedBesselIntegral.IsArchJacobianBound C_J
      (BesselSubgroupModulus.unitaryRho m 0) J_H)
    (hφ₁ : HasArchOrbitalXiBound C₁ d₁ (BesselSubgroupModulus.unitaryRho m 0) φ₁)
    (hψ₁ : HasArchOrbitalXiBound C₁' d₁' (BesselSubgroupModulus.unitaryRho m 0) ψ₁)
    (hφ₂ : HasArchOrbitalXiBound C₂ d₂ (BesselSubgroupModulus.unitaryRho (m + 1) 0) φ₂)
    (hψ₂ : HasArchOrbitalXiBound C₂' d₂' (BesselSubgroupModulus.unitaryRho (m + 1) 0) ψ₂) :
    StabilizedBesselIntegral.archBesselIntegral J_H (a • φ₁ + b • ψ₁) φ₂ =
        a * StabilizedBesselIntegral.archBesselIntegral J_H φ₁ φ₂ +
          b * StabilizedBesselIntegral.archBesselIntegral J_H ψ₁ φ₂ ∧
      StabilizedBesselIntegral.archBesselIntegral J_H φ₁ (a • φ₂ + b • ψ₂) =
        a * StabilizedBesselIntegral.archBesselIntegral J_H φ₁ φ₂ +
          b * StabilizedBesselIntegral.archBesselIntegral J_H φ₁ ψ₂ :=
  ⟨StabilizedBesselIntegral.archBesselIntegral_linear_left a b
    (integrableOn_archOrbitalXiBessel hm hCJ hcJ hc₁ hc₂ hJ hφ₁ hφ₂)
    (integrableOn_archOrbitalXiBessel hm hCJ hcJ hc₁' hc₂ hJ hψ₁ hφ₂),
   StabilizedBesselIntegral.archBesselIntegral_linear_right a b
    (integrableOn_archOrbitalXiBessel hm hCJ hcJ hc₁ hc₂ hJ hφ₁ hφ₂)
    (integrableOn_archOrbitalXiBessel hm hCJ hcJ hc₁ hc₂' hJ hφ₁ hψ₂)⟩

/-- Conjugation covariance of `archBesselIntegral` (`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem conj_archOrbitalXiBessel (J_H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℂ) :
    starRingEnd ℂ (StabilizedBesselIntegral.archBesselIntegral J_H φ₁ φ₂) =
      StabilizedBesselIntegral.archBesselIntegral J_H
        (fun t => starRingEnd ℂ (φ₁ t)) (fun t => starRingEnd ℂ (φ₂ t)) :=
  StabilizedBesselIntegral.conj_archBesselIntegral J_H φ₁ φ₂

/-- Dominated convergence for `archBesselIntegral` along `HasArchOrbitalXiBound` sequences
(`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem tendsto_archOrbitalXiBessel_of_dominated {φ₁_seq : ℕ → ℝ → ℂ} {φ₁_lim : ℝ → ℂ}
    (hm : 1 ≤ m) (hCJ : 0 ≤ C_J)
    (hmJ : AEStronglyMeasurable J_H (volume.restrict (Set.Ici 0)))
    (hm₁ : ∀ n, AEStronglyMeasurable (φ₁_seq n) (volume.restrict (Set.Ici 0)))
    (hm₂ : AEStronglyMeasurable φ₂ (volume.restrict (Set.Ici 0)))
    (hJ : StabilizedBesselIntegral.IsArchJacobianBound C_J
      (BesselSubgroupModulus.unitaryRho m 0) J_H)
    (hφ₁ : ∀ n, HasArchOrbitalXiBound C₁ d₁ (BesselSubgroupModulus.unitaryRho m 0) (φ₁_seq n))
    (hφ₂ : HasArchOrbitalXiBound C₂ d₂ (BesselSubgroupModulus.unitaryRho (m + 1) 0) φ₂)
    (htend : ∀ t ∈ Set.Ici (0 : ℝ), Tendsto (fun n => φ₁_seq n t) atTop (𝓝 (φ₁_lim t))) :
    Tendsto (fun n => StabilizedBesselIntegral.archBesselIntegral J_H (φ₁_seq n) φ₂) atTop
      (𝓝 (StabilizedBesselIntegral.archBesselIntegral J_H φ₁_lim φ₂)) :=
  StabilizedBesselIntegral.tendsto_archBesselIntegral_of_dominated (corankOne_arch_margin_pos m)
    hCJ (mul_nonneg (hφ₁ 0).1 (by positivity)) (mul_nonneg hφ₂.1 (by positivity)) hmJ hm₁ hm₂ hJ
    (fun n => (hφ₁ n).toHasArchTemperedDecay (unitaryRho_zero_nonneg hm))
    (hφ₂.toHasArchTemperedDecay (unitaryRho_zero_nonneg (Nat.le_succ_of_le hm))) htend

end ArchOrbitalXiBessel

/-- Concrete instance: $(\sinh t)^{m - 1}$ paired against `archOrbitalXiEnvelope` on
$U_m \times U_{m + 1}$ is integrable on `[0, ∞)` (`\label{thm:tbc-arch-ggp-convergence}`). -/
theorem integrableOn_canonical_archRankOneXi_ggp (m d₁ d₂ : ℕ) (hm : 1 ≤ m) :
    IntegrableOn
      (fun t : ℝ => (((Real.sinh t) ^ (m - 1) : ℝ) : ℂ) *
        archOrbitalXiEnvelope d₁ (BesselSubgroupModulus.unitaryRho m 0) t *
        archOrbitalXiEnvelope d₂ (BesselSubgroupModulus.unitaryRho (m + 1) 0) t)
      (Set.Ici 0) := by
  have hρ_eq : ((m - 1 : ℕ) : ℝ) / 2 = BesselSubgroupModulus.unitaryRho m 0 := by
    rw [BesselSubgroupModulus.unitaryRho_def, Nat.cast_sub hm]
    norm_num
  have hJ : StabilizedBesselIntegral.IsArchJacobianBound 1
      (BesselSubgroupModulus.unitaryRho m 0) (fun t => (Real.sinh t) ^ (m - 1)) := by
    rw [← hρ_eq]
    exact isArchJacobianBound_sinh_pow (m - 1)
  exact integrableOn_archOrbitalXiBessel hm zero_le_one
    (Real.continuous_sinh.pow (m - 1)).continuousOn
    (continuous_archOrbitalXiEnvelope d₁ _).continuousOn
    (continuous_archOrbitalXiEnvelope d₂ _).continuousOn hJ
    (hasArchOrbitalXiBound_archOrbitalXiEnvelope d₁ _)
    (hasArchOrbitalXiBound_archOrbitalXiEnvelope d₂ _)

/-! ### Section 4: Higher-Co-Rank Unipotent Stabilization, $(\theta_1 + \theta_2 < 1/2)$
Dichotomy, and Infinite-Dimensional Witnesses -/

/-- Unipotent Bessel matrix-coefficient integrand (`\label{thm:tbc-unipotent-stabilization}`). -/
def unipotentMatrixIntegrand {H N G₂ E₂ : Type*} [Group H] [Group N] [Group G₂]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (π₂ : TemperedMatrixDecay.UnitaryGroupRep G₂ E₂) (ιH : H →* G₂) (ιN : N →* G₂)
    (v₂ w₂ : E₂) (h : H) (u : N) : ℂ :=
  TemperedMatrixDecay.hilbertMatrixCoeff π₂ v₂ w₂ (ιH h * ιN u)

/-- Evaluation of `unipotentMatrixIntegrand` (`\label{thm:tbc-unipotent-stabilization}`). -/
theorem unipotentMatrixIntegrand_apply {H N G₂ E₂ : Type*} [Group H] [Group N] [Group G₂]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (π₂ : TemperedMatrixDecay.UnitaryGroupRep G₂ E₂) (ιH : H →* G₂) (ιN : N →* G₂)
    (v₂ w₂ : E₂) (h : H) (u : N) :
    unipotentMatrixIntegrand π₂ ιH ιN v₂ w₂ h u =
      TemperedMatrixDecay.hilbertMatrixCoeff π₂ v₂ w₂ (ιH h * ιN u) := by rfl

/-- Factorization through `BesselSemidirect.toProductSubgroup`
(`\label{thm:tbc-unipotent-stabilization}`). -/
theorem unipotentMatrixIntegrand_eq_besselSubgroup {H N G₂ E₂ : Type*}
    [Group H] [Group N] [Group G₂] {act : H →* MulAut N}
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (π₂ : TemperedMatrixDecay.UnitaryGroupRep G₂ E₂) (ιH : H →* G₂) (ιN : N →* G₂)
    (hconj : ∀ (h : H) (u : N), ιH h * ιN u * (ιH h)⁻¹ = ιN (act h u))
    (v₂ w₂ : E₂) (h : H) (u : N) :
    unipotentMatrixIntegrand π₂ ιH ιN v₂ w₂ h u =
      TemperedMatrixDecay.hilbertMatrixCoeff π₂ v₂ w₂
        (BesselSubgroupModulus.BesselSemidirect.toProductSubgroup ιH ιN hconj
          ⟨h, act h u⟩).snd := by
  rw [unipotentMatrixIntegrand_apply,
    BesselSubgroupModulus.BesselSemidirect.toProductSubgroup_apply]
  dsimp only
  rw [← hconj h u]
  group

/-- **Smooth Character-Orthogonality Vanishing for Generic Unipotent Characters**
(`\label{thm:tbc-unipotent-stabilization}`). -/
theorem unipotentBesselShell_eq_zero_of_stabilizer {H N G₂ E₂ : Type*}
    [Group H] [Group N] [Group G₂] [MeasurableSpace N] [MeasurableMul N]
    {act : H →* MulAut N} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (μ_N : Measure N) [μ_N.IsMulRightInvariant]
    (ψ : BesselSubgroupModulus.GenericUnipotentChar act)
    (π₂ : TemperedMatrixDecay.UnitaryGroupRep G₂ E₂) (ιH : H →* G₂) (ιN : N →* G₂)
    (v₂ w₂ : E₂) (h : H) {S : Set N} (hS : MeasurableSet S)
    {z : N} (hSz : ∀ u : N, u * z ∈ S ↔ u ∈ S)
    (hstab : π₂.apply (ιN z) v₂ = v₂) (hψz : ψ z ≠ 1) :
    (∫ u in S, ((ψ u : ℂ))⁻¹ * unipotentMatrixIntegrand π₂ ιH ιN v₂ w₂ h u ∂μ_N) = 0 := by
  have hz0 : (ψ z : ℂ) ≠ 0 := fun h0 => by
    have hn := ψ.norm_coe z
    rw [h0, norm_zero] at hn
    norm_num at hn
  refine StabilizedBesselIntegral.setIntegral_eq_zero_of_right_mul_char μ_N
    (fun u => (ψ u : ℂ)) (unipotentMatrixIntegrand π₂ ιH ιN v₂ w₂) h hS hSz
    (fun u _ => by rw [map_mul, Circle.coe_mul]) hz0 (fun h1 => hψz (Subtype.ext h1)) fun u _ => ?_
  rw [unipotentMatrixIntegrand_apply, unipotentMatrixIntegrand_apply, map_mul, ← mul_assoc,
    ← TemperedMatrixDecay.hilbertMatrixCoeff_apply_left, hstab]

/-- Co-rank-$3$ Heisenberg shell vanishing (`\label{thm:tbc-unipotent-stabilization}`). -/
theorem heisenbergPullbackShell_eq_zero {H N G₂ E₂ : Type*}
    [Group H] [Group N] [Group G₂] [MeasurableSpace N] [MeasurableMul N]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (μ_N : Measure N) [μ_N.IsMulRightInvariant]
    (q_heis : N →* BesselSubgroupModulus.BesselHeisenbergRad)
    (π₂ : TemperedMatrixDecay.UnitaryGroupRep G₂ E₂) (ιH : H →* G₂) (ιN : N →* G₂)
    (v₂ w₂ : E₂) (h : H) {S : Set N} (hS : MeasurableSet S)
    {z : N} (hz_half : q_heis z = ⟨0, 1 / 2, 0⟩) (hSz : ∀ u : N, u * z ∈ S ↔ u ∈ S)
    (hstab : π₂.apply (ιN z) v₂ = v₂) :
    (∫ u in S, ((BesselSubgroupModulus.heisenbergGenericChar (q_heis u) : ℂ))⁻¹ *
      unipotentMatrixIntegrand π₂ ιH ιN v₂ w₂ h u ∂μ_N) = 0 := by
  let ψ_pull : BesselSubgroupModulus.GenericUnipotentChar (1 : H →* MulAut N) :=
    { toHom := BesselSubgroupModulus.heisenbergGenericChar.toHom.comp q_heis
      map_act' := fun _ _ => rfl }
  refine unipotentBesselShell_eq_zero_of_stabilizer μ_N ψ_pull π₂ ιH ιN v₂ w₂ h hS hSz hstab
    fun h1 => ?_
  have hcoe := congrArg Subtype.val h1
  change (BesselSubgroupModulus.heisenbergGenericChar (q_heis z) : ℂ) = 1 at hcoe
  rw [hz_half, BesselSubgroupModulus.coe_heisenbergGenericChar_half] at hcoe
  norm_num at hcoe

/-- **Stabilized Higher-Co-Rank Unipotent Bessel Convergence and Filtration Independence**
in general odd co-rank $2k + 1 \ge 1$ (`\label{thm:tbc-unipotent-stabilization}`). -/
theorem stabilizedGGPBessel_congr_and_summable {m k r d₁ d₂ : ℕ} {q c₁ C_V C₁ C₂ : ℝ}
    {H N : Type*} [Group H] [Group N] [MeasurableSpace N] {act : H →* MulAut N}
    (hr : 2 * r ≤ m) (hq : 1 < q) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {V_raw : (Fin r → ℤ) → ℝ}
    (henv : CartanRootVolume.IsCartanVolumeEnvelope q
      (CartanRootVolume.cartanRhoWeight m r) V_raw c₁ C_V)
    {Φ₁ : (Fin r → ℕ) → ℂ}
    (hΦ₁ : StabilizedBesselIntegral.HasTemperedShellDecay q C₁ d₁
      (CartanRootVolume.cartanRhoWeight m r) Φ₁)
    (a_sec : (Fin r → ℕ) → H) (μ_N : Measure N) (N_seq M_seq : ℕ → Set N)
    (ψ : BesselSubgroupModulus.GenericUnipotentChar act) (F : H → N → ℂ)
    (hcof : StabilizedBesselIntegral.CofinalExhaustions N_seq M_seq)
    (hmonoN : Monotone N_seq) (hmeasN : ∀ n, MeasurableSet (N_seq n))
    (hintN : ∀ c n, IntegrableOn (fun u => ((ψ u : ℂ))⁻¹ * F (a_sec c) u) (N_seq n) μ_N)
    (hmonoM : Monotone M_seq) (hmeasM : ∀ n, MeasurableSet (M_seq n)) (K : (Fin r → ℕ) → ℕ)
    (hshell : ∀ c (S : Set N), MeasurableSet S → (∃ n, S ⊆ N_seq n) → Disjoint S (N_seq (K c)) →
      (∫ u in S, ((ψ u : ℂ))⁻¹ * F (a_sec c) u ∂μ_N) = 0)
    (hstab : StabilizedBesselIntegral.HasTemperedShellDecay q C₂ d₂
      (ggpEffectiveRho₂ m k r (by omega))
      (fun c => StabilizedBesselIntegral.stabilizedUnipotentSection μ_N N_seq
        (fun u => (ψ u : ℂ)) F (a_sec c))) :
    Summable (fun c : Fin r → ℕ =>
      ‖(V_raw (CartanRootVolume.dominantCoweightOfNat c) : ℂ) * Φ₁ c *
        StabilizedBesselIntegral.stabilizedUnipotentSection μ_N N_seq
          (fun u => (ψ u : ℂ)) F (a_sec c)‖) ∧
    StabilizedBesselIntegral.stabilizedBesselOuterSeries
        (fun c => V_raw (CartanRootVolume.dominantCoweightOfNat c)) Φ₁ a_sec μ_N M_seq
        (fun u => (ψ u : ℂ)) F =
      StabilizedBesselIntegral.stabilizedBesselOuterSeries
        (fun c => V_raw (CartanRootVolume.dominantCoweightOfNat c)) Φ₁ a_sec μ_N N_seq
        (fun u => (ψ u : ℂ)) F :=
  ⟨StabilizedBesselIntegral.summable_stabilizedBesselOuterSeries μ_N N_seq
    (fun u => (ψ u : ℂ)) F hq (by norm_num : (0 : ℝ) < 1 / 2)
    (le_trans henv.lower_pos.le henv.lower_le_upper) hC₁ hC₂
    (fun i => (ggp_root_modulus_margin_eq_half m k r hr i).ge)
    (isCartanShellVolume_of_volumeEnvelope (zero_lt_one.trans hq).le henv) hΦ₁ hstab,
   StabilizedBesselIntegral.stabilizedBesselOuterSeries_congr_filtration μ_N N_seq
    (fun u => (ψ u : ℂ)) F _ Φ₁ a_sec M_seq hcof hmonoN hmeasN hintN hmonoM hmeasM K hshell⟩

/-- Canonical $(\theta_1, \theta_2)$-tempered GGP shell term (`\label{thm:tbc-theta-dichotomy}`). -/
noncomputable def ggpThetaShellTerm (m k r : ℕ) (q θ₁ θ₂ : ℝ) (c : Fin r → ℕ) : ℝ :=
  q ^ BesselSubgroupModulus.satakeShellGrowthExponent m k θ₁ θ₂
    (CartanRootVolume.dominantCoweightOfNat c)

private lemma theta_margin_corankOdd (m k r : ℕ) (hr : 2 * r ≤ m) (θ₁ θ₂ : ℝ) (i : Fin r) :
    1 / 2 - (θ₁ + θ₂) ≤
      StabilizedBesselIntegral.ggpTemperedExponent₁
        (CartanRootVolume.cartanRhoWeight m r) θ₁ i +
      (ggpEffectiveRho₂ m k r (by omega) i - θ₂) -
      2 * CartanRootVolume.cartanRhoWeight m r i := by
  have hm := ggp_root_modulus_margin_eq_half m k r hr i
  change 1 / 2 - (θ₁ + θ₂) ≤ (CartanRootVolume.cartanRhoWeight m r i - θ₁) +
    (ggpEffectiveRho₂ m k r _ i - θ₂) - 2 * CartanRootVolume.cartanRhoWeight m r i
  linarith

/-- **Unified $(\theta_1, \theta_2)$-Tempered GGP Bessel Convergence and Norm Bound**
($\theta_1 + \theta_2 < 1 / 2$) in odd co-rank $2k + 1$ (`\label{thm:tbc-theta-dichotomy}`). -/
theorem summable_and_norm_ggp_theta_tempered {m k r d₁ d₂ : ℕ} {q θ₁ θ₂ c₁ C_V C₁ C₂ : ℝ}
    {V_raw : (Fin r → ℤ) → ℝ} {Φ₁ Φ₂ : (Fin r → ℕ) → ℂ}
    (hr : 2 * r ≤ m) (hq : 1 < q) (hθ : θ₁ + θ₂ < 1 / 2) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (henv : CartanRootVolume.IsCartanVolumeEnvelope q
      (CartanRootVolume.cartanRhoWeight m r) V_raw c₁ C_V)
    (hΦ₁ : StabilizedBesselIntegral.HasTemperedShellDecay q C₁ d₁
      (StabilizedBesselIntegral.ggpTemperedExponent₁
        (CartanRootVolume.cartanRhoWeight m r) θ₁) Φ₁)
    (hΦ₂ : StabilizedBesselIntegral.HasTemperedShellDecay q C₂ d₂
      (fun i => ggpEffectiveRho₂ m k r (by omega) i - θ₂) Φ₂) :
    Summable (fun c : Fin r → ℕ =>
        (V_raw (CartanRootVolume.dominantCoweightOfNat c) : ℂ) * Φ₁ c * Φ₂ c) ∧
      ‖StabilizedBesselIntegral.localBesselSeries
        (fun c => V_raw (CartanRootVolume.dominantCoweightOfNat c)) Φ₁ Φ₂‖ ≤
        C_V * C₁ * C₂ *
          StabilizedBesselIntegral.nonArchBesselConst r (d₁ + d₂) q (1 / 2 - (θ₁ + θ₂)) :=
  ⟨StabilizedBesselIntegral.summable_localBesselSeries hq (by linarith : 0 < 1 / 2 - (θ₁ + θ₂))
    (le_trans henv.lower_pos.le henv.lower_le_upper) hC₁ hC₂
    (theta_margin_corankOdd m k r hr θ₁ θ₂)
    (isCartanShellVolume_of_volumeEnvelope (zero_lt_one.trans hq).le henv) hΦ₁ hΦ₂,
   StabilizedBesselIntegral.norm_localBesselSeries_le hq (by linarith : 0 < 1 / 2 - (θ₁ + θ₂))
    (le_trans henv.lower_pos.le henv.lower_le_upper) hC₁ hC₂
    (theta_margin_corankOdd m k r hr θ₁ θ₂)
    (isCartanShellVolume_of_volumeEnvelope (zero_lt_one.trans hq).le henv) hΦ₁ hΦ₂⟩

/-- **Kim–Sarnak Specialization ($\theta_1 = \theta_2 = 7/64$)**: absolute convergence with margin
$9 / 32 > 0$ (`\label{thm:tbc-theta-dichotomy}`). -/
theorem summable_ggp_kim_sarnak {m k r d₁ d₂ : ℕ} {q c₁ C_V C₁ C₂ : ℝ}
    {V_raw : (Fin r → ℤ) → ℝ} {Φ₁ Φ₂ : (Fin r → ℕ) → ℂ}
    (hr : 2 * r ≤ m) (hq : 1 < q) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (henv : CartanRootVolume.IsCartanVolumeEnvelope q
      (CartanRootVolume.cartanRhoWeight m r) V_raw c₁ C_V)
    (hΦ₁ : StabilizedBesselIntegral.HasTemperedShellDecay q C₁ d₁
      (StabilizedBesselIntegral.ggpTemperedExponent₁
        (CartanRootVolume.cartanRhoWeight m r) (7 / 64)) Φ₁)
    (hΦ₂ : StabilizedBesselIntegral.HasTemperedShellDecay q C₂ d₂
      (fun i => ggpEffectiveRho₂ m k r (by omega) i - 7 / 64) Φ₂) :
    Summable (fun c : Fin r → ℕ =>
      (V_raw (CartanRootVolume.dominantCoweightOfNat c) : ℂ) * Φ₁ c * Φ₂ c) :=
  (summable_and_norm_ggp_theta_tempered hr hq (by norm_num : (7 / 64 : ℝ) + 7 / 64 < 1 / 2)
    hC₁ hC₂ henv hΦ₁ hΦ₂).1

/-- **Untempered Divergence ($\theta_1 + \theta_2 \ge 1 / 2$)**
(`\label{thm:tbc-theta-dichotomy}`). -/
theorem not_summable_ggp_of_half_le_theta_sum (m k : ℕ) {r : ℕ} (hr : 0 < r) {q θ₁ θ₂ : ℝ}
    (hq : 1 < q) (hθ : 1 / 2 ≤ θ₁ + θ₂) :
    ¬ Summable (ggpThetaShellTerm m k r q θ₁ θ₂) := by
  intro hs
  let ray : ℕ → (Fin r → ℕ) := fun n i => if i.val + 1 = r then n else 0
  have hinj : Function.Injective ray := fun _ _ heq => by
    simpa [ray, Nat.sub_add_cancel hr] using congrFun heq ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  have hs_ray := hs.comp_injective hinj
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ggpThetaShellTerm m k r q θ₁ θ₂ (ray n) := fun n =>
    Real.one_le_rpow hq.le (BesselSubgroupModulus.satakeShellGrowthExponent_nonneg_of_half_le
      m k hθ (CartanRootVolume.isDominantCoweight_dominantCoweightOfNat (ray n)).nonneg)
  linarith [ge_of_tendsto' hs_ray.tendsto_atTop_zero hge1]

/-- **Exact $(\theta_1, \theta_2)$-Tempered Ramanujan–Selberg Threshold Dichotomy**
(`\label{thm:tbc-theta-dichotomy}`). -/
theorem ggp_theta_convergence_dichotomy_iff (m k : ℕ) {r : ℕ} (hr : 0 < r) {q θ₁ θ₂ : ℝ}
    (hq : 1 < q) :
    Summable (ggpThetaShellTerm m k r q θ₁ θ₂) ↔ θ₁ + θ₂ < 1 / 2 := by
  refine ⟨fun hs => ?_, fun hθ => ?_⟩
  · by_contra hge
    exact not_summable_ggp_of_half_le_theta_sum m k hr hq (not_lt.mp hge) hs
  · refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (zero_lt_one.trans hq).le _)
      (fun c => ?_) (CartanRootVolume.summable_poly_rpow_neg_natCone r 0 hq
        (show (0 : ℝ) < 1 / 2 - (θ₁ + θ₂) by linarith))
    dsimp only [ggpThetaShellTerm]
    rw [BesselSubgroupModulus.satakeShellGrowthExponent_eq, pow_zero, one_mul,
      ← CartanRootVolume.cartanLogNorm_cast_of_dominant
        (CartanRootVolume.isDominantCoweight_dominantCoweightOfNat c)]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)

/-- **Equal-Rank ($U_m \times U_m$) Divergence** over $\mathbb{N}^r$ for $r \ge 1$ and $q > 1$
(`\label{thm:tbc-theta-dichotomy}`). -/
theorem not_summable_equalRank_volumeEnvelope {r : ℕ} (hr : 0 < r) {q c₁ C₁ : ℝ}
    {ρ_H : Fin r → ℝ} {V : (Fin r → ℤ) → ℝ} (hq : 1 < q)
    (henv : CartanRootVolume.IsCartanVolumeEnvelope q ρ_H V c₁ C₁) :
    ¬ Summable (fun c : Fin r → ℕ =>
      V (CartanRootVolume.dominantCoweightOfNat c) *
        HarishChandraXi.multirankPadicXi q ρ_H (CartanRootVolume.dominantCoweightOfNat c) ^ 2) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hc₁_pos : 0 < c₁ := henv.lower_pos
  intro hs
  let ray : ℕ → (Fin r → ℕ) := fun n _ => n
  have hs_ray := hs.comp_injective (show Function.Injective ray from fun _ _ h =>
    congrFun h ⟨0, hr⟩)
  have hge : ∀ n : ℕ, c₁ ≤ V (CartanRootVolume.dominantCoweightOfNat (ray n)) *
      HarishChandraXi.multirankPadicXi q ρ_H
        (CartanRootVolume.dominantCoweightOfNat (ray n)) ^ 2 := fun n => by
    let c := ray n
    have hV_low := lower_bound_of_volumeEnvelope henv c
    have hxi_low := HarishChandraXi.rpow_neg_sum_le_multirankPadicXi q hq ρ_H
      (CartanRootVolume.dominantCoweightOfNat c)
    rw [sum_weighted_abs_dominantCoweightOfNat] at hxi_low
    have hmul := mul_le_mul hV_low (pow_le_pow_left₀ (Real.rpow_nonneg hq0.le _) hxi_low 2)
      (by positivity) (le_trans (by positivity) hV_low)
    let S := ∑ i : Fin r, ρ_H i * (StabilizedBesselIntegral.dominantWeight c i : ℝ)
    have h2S : (∑ i : Fin r, 2 * ρ_H i * (StabilizedBesselIntegral.dominantWeight c i : ℝ)) =
        2 * S := by
      dsimp [S]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hcancel : c₁ * q ^ (2 * S) * (q ^ (-S)) ^ 2 = c₁ := by
      rw [sq, mul_assoc, ← Real.rpow_add hq0, ← mul_assoc, mul_assoc c₁, ← Real.rpow_add hq0,
        show 2 * S + (-S + -S) = 0 by ring, Real.rpow_zero, mul_one]
    rw [h2S] at hmul
    rwa [hcancel] at hmul
  linarith [ge_of_tendsto' hs_ray.tendsto_atTop_zero hge]

/-- **Trivial Unitary Representation Divergence** (`\label{thm:tbc-theta-dichotomy}`). -/
theorem not_summable_trivialUnitaryRep_bessel {r : ℕ} (hr : 0 < r) {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] {q c₁ C₁ : ℝ} {ρ_H : Fin r → ℝ} {V : (Fin r → ℤ) → ℝ}
    (a₁ : (Fin r → ℕ) → G₁) (a₂ : (Fin r → ℕ) → G₂) (hq : 1 < q) (hρ : ∀ i, 0 ≤ ρ_H i)
    (henv : CartanRootVolume.IsCartanVolumeEnvelope q ρ_H V c₁ C₁) :
    ¬ Summable (fun c : Fin r → ℕ =>
      (V (CartanRootVolume.dominantCoweightOfNat c) : ℂ) *
        TemperedMatrixDecay.hilbertMatrixCoeff (TemperedMatrixDecay.trivialUnitaryRep G₁) 1 1
          (a₁ c) *
        TemperedMatrixDecay.hilbertMatrixCoeff (TemperedMatrixDecay.trivialUnitaryRep G₂) 1 1
          (a₂ c)) := fun hs =>
  StabilizedBesselIntegral.not_summable_trivial_higherRank hr hq henv.lower_pos hρ
    (lower_bound_of_volumeEnvelope henv) (hs.congr fun c => by
      rw [TemperedMatrixDecay.hilbertMatrixCoeff_trivialUnitaryRep_one_one,
        TemperedMatrixDecay.hilbertMatrixCoeff_trivialUnitaryRep_one_one])

section UnitaryAndL2Witnesses

local instance fact_one_le_two_ennreal : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Standard unitary representation of $U(n)$ (`\label{def:tbc-unitary-l2-witness}`). -/
noncomputable def unitaryMatrixStdRep (n : ℕ) :
    TemperedMatrixDecay.UnitaryGroupRep (Matrix.unitaryGroup (Fin n) ℂ)
      (EuclideanSpace ℂ (Fin n)) where
  toLinearIsometry U := (Matrix.UnitaryGroup.toLinearIsometryEquiv U).toLinearIsometry
  map_one' := LinearIsometry.ext fun v => by
    change Matrix.UnitaryGroup.toLinearIsometryEquiv 1 v = v
    simp
  map_mul' U₁ U₂ := LinearIsometry.ext fun v => by
    change Matrix.UnitaryGroup.toLinearIsometryEquiv (U₁ * U₂) v =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U₁
        (Matrix.UnitaryGroup.toLinearIsometryEquiv U₂ v)
    ext i
    simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]

/-- Evaluation of `unitaryMatrixStdRep` (`\label{def:tbc-unitary-l2-witness}`). -/
theorem unitaryMatrixStdRep_apply (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    (unitaryMatrixStdRep n).apply U v = Matrix.UnitaryGroup.toLinearIsometryEquiv U v := by rfl

/-- Isometric `U(m)`-equivariant intertwiner $\mathbb{C}^m \hookrightarrow \mathbb{C}^{m + 1}$
under `embedUnitaryCorankOne m` (`\label{def:tbc-unitary-l2-witness}`). -/
noncomputable def unitaryCorankOneIntertwiner (m : ℕ) :
    TemperedMatrixDecay.UnitaryIntertwiner (unitaryMatrixStdRep m)
      ((unitaryMatrixStdRep (m + 1)).compHom (BesselSubgroupModulus.embedUnitaryCorankOne m)) where
  toLinearIsometry := BesselSubgroupModulus.embedEuclideanCorankOne m
  map_apply' U v :=
    (BesselSubgroupModulus.toLinearIsometryEquiv_embedUnitaryCorankOne_embedEuclidean m U v).symm

/-- Evaluation of `unitaryCorankOneIntertwiner` (`\label{def:tbc-unitary-l2-witness}`). -/
theorem unitaryCorankOneIntertwiner_apply (m : ℕ) (v : EuclideanSpace ℂ (Fin m)) :
    (unitaryCorankOneIntertwiner m).apply v =
      BesselSubgroupModulus.embedEuclideanCorankOne m v := by
  rfl

/-- Bundled `Seminorm ℂ` on `l2FiniteSupportSubmodule` (`\label{def:tbc-unitary-l2-witness}`). -/
noncomputable def l2WeightedSeminorm (q : ℝ) (hq : 0 < q) :
    Seminorm ℂ TemperedMatrixDecay.l2FiniteSupportSubmodule :=
  Seminorm.ofSMulLE (fun v => TemperedMatrixDecay.weightedL1Seminorm q v.val)
    (by
      rw [Submodule.coe_zero, TemperedMatrixDecay.weightedL1Seminorm_eq_sum_of_supp_subset q 0 ∅
        (fun _ _ => rfl), Finset.sum_empty])
    (fun u v => by
      classical
      have huf := TemperedMatrixDecay.mem_l2FiniteSupportSubmodule_iff.mp u.property
      have hvf := TemperedMatrixDecay.mem_l2FiniteSupportSubmodule_iff.mp v.property
      let F := huf.toFinset ∪ hvf.toFinset
      have huF : ∀ m ∉ F, (u.val : ℤ → ℂ) m = 0 := fun m hm =>
        not_ne_iff.mp (mt (fun h => Finset.mem_union_left _ (huf.mem_toFinset.mpr h)) hm)
      have hvF : ∀ m ∉ F, (v.val : ℤ → ℂ) m = 0 := fun m hm =>
        not_ne_iff.mp (mt (fun h => Finset.mem_union_right _ (hvf.mem_toFinset.mpr h)) hm)
      rw [TemperedMatrixDecay.weightedL1Seminorm_eq_sum_of_supp_subset q (u + v).val F
          (fun m hm => by
            change (u.val : ℤ → ℂ) m + (v.val : ℤ → ℂ) m = 0
            rw [huF m hm, hvF m hm, add_zero]),
        TemperedMatrixDecay.weightedL1Seminorm_eq_sum_of_supp_subset q u.val F huF,
        TemperedMatrixDecay.weightedL1Seminorm_eq_sum_of_supp_subset q v.val F hvF,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.rpow_nonneg hq.le _))
    (fun z v => by
      classical
      have hvf := TemperedMatrixDecay.mem_l2FiniteSupportSubmodule_iff.mp v.property
      have hvF : ∀ m ∉ hvf.toFinset, (v.val : ℤ → ℂ) m = 0 := fun m hm =>
        not_ne_iff.mp (mt hvf.mem_toFinset.mpr hm)
      rw [TemperedMatrixDecay.weightedL1Seminorm_eq_sum_of_supp_subset q (z • v).val _
          (fun m hm => by
            change z * (v.val : ℤ → ℂ) m = 0
            rw [hvF m hm, mul_zero]),
        TemperedMatrixDecay.weightedL1Seminorm_eq_sum_of_supp_subset q v.val _ hvF,
        Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
      change ‖z * (v.val : ℤ → ℂ) m‖ * _ = ‖z‖ * (‖(v.val : ℤ → ℂ) m‖ * _)
      rw [norm_mul, mul_assoc])

/-- Evaluation of `l2WeightedSeminorm` (`\label{def:tbc-unitary-l2-witness}`). -/
theorem l2WeightedSeminorm_apply (q : ℝ) (hq : 0 < q)
    (v : TemperedMatrixDecay.l2FiniteSupportSubmodule) :
    l2WeightedSeminorm q hq v = TemperedMatrixDecay.weightedL1Seminorm q v.val := by rfl

/-- Orthonormal basis vector $e_n$ inside `l2FiniteSupportSubmodule`
(`\label{def:tbc-unitary-l2-witness}`). -/
noncomputable def l2SmoothBasis (n : ℤ) : TemperedMatrixDecay.l2FiniteSupportSubmodule :=
  ⟨TemperedMatrixDecay.l2BasisVec n, TemperedMatrixDecay.l2BasisVec_mem_l2FiniteSupportSubmodule n⟩

/-- Underlying vector of `l2SmoothBasis n` (`\label{def:tbc-unitary-l2-witness}`). -/
theorem l2SmoothBasis_coe (n : ℤ) :
    (l2SmoothBasis n).val = TemperedMatrixDecay.l2BasisVec n := by rfl

/-- Injectivity of `l2BasisVec` (`\label{def:tbc-unitary-l2-witness}`). -/
theorem l2BasisVec_injective : Function.Injective TemperedMatrixDecay.l2BasisVec := by
  intro m n hmn
  have hv := congrFun (congrArg Subtype.val hmn) m
  change (TemperedMatrixDecay.l2BasisVec m : ℤ → ℂ) m =
    (TemperedMatrixDecay.l2BasisVec n : ℤ → ℂ) m at hv
  rw [TemperedMatrixDecay.l2BasisVec_apply, TemperedMatrixDecay.l2BasisVec_apply] at hv
  by_contra hne
  simp only [↓reduceIte, hne] at hv
  exact one_ne_zero hv

/-- Doubling cocharacter homomorphism $z \mapsto z^2$ on `Multiplicative ℤ`
(`\label{def:tbc-unitary-l2-witness}`). -/
def zDoubleHom : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (2 * Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (2 * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (2 * Multiplicative.toAdd x + 2 * Multiplicative.toAdd y)
    rw [mul_add]

/-- Co-rank-$1$ unitary-torus embedding (`\label{def:tbc-unitary-l2-witness}`). -/
def embedUnitaryCorankOneL2Hom (m : ℕ) :
    (Matrix.unitaryGroup (Fin m) ℂ × Multiplicative ℤ) →*
      (Matrix.unitaryGroup (Fin (m + 1)) ℂ × Multiplicative ℤ) :=
  MonoidHom.prodMap (BesselSubgroupModulus.embedUnitaryCorankOne m) zDoubleHom

/-- Injectivity of `embedUnitaryCorankOneL2Hom m` (`\label{def:tbc-unitary-l2-witness}`). -/
theorem embedUnitaryCorankOneL2Hom_injective (m : ℕ) :
    Function.Injective (embedUnitaryCorankOneL2Hom m) := by
  rintro ⟨U₁, z₁⟩ ⟨U₂, z₂⟩ h
  have hU := BesselSubgroupModulus.embedUnitaryCorankOne_injective m (congrArg Prod.fst h)
  have hz_snd : Multiplicative.ofAdd (2 * Multiplicative.toAdd z₁) =
      Multiplicative.ofAdd (2 * Multiplicative.toAdd z₂) := congrArg Prod.snd h
  have hz_raw := Multiplicative.ofAdd.injective hz_snd
  exact Prod.ext hU (Multiplicative.toAdd.injective (by linarith))

/-- Rank-$1$ Cartan torus section (`\label{def:tbc-unitary-l2-witness}`). -/
def finOneTorusHom (n : ℕ) :
    Multiplicative (Fin 1 → ℤ) →* (Matrix.unitaryGroup (Fin n) ℂ × Multiplicative ℤ) where
  toFun x := (1, Multiplicative.ofAdd (Multiplicative.toAdd x 0))
  map_one' := by simp
  map_mul' _ _ := Prod.ext (mul_one 1).symm rfl

/-- Infinite-dimensional unitary representation of $U(n) \times \mathrm{Multiplicative}\,\mathbb{Z}$
on $\ell^2(\mathbb{Z})$ (`\label{def:tbc-unitary-l2-witness}`). -/
noncomputable def unitaryL2BilateralRep (n : ℕ) :
    TemperedMatrixDecay.UnitaryGroupRep
      (Matrix.unitaryGroup (Fin n) ℂ × Multiplicative ℤ) (lp (fun _ : ℤ => ℂ) 2) :=
  TemperedMatrixDecay.bilateralRegularRep.compHom (MonoidHom.snd _ _)

private lemma hasPadicXiTorusBound_unitaryL2_of_torus (n s : ℕ)
    (hs : (s : ℝ) = (n : ℝ) - 1) {q : ℝ} (hq : 1 < q)
    (α : Multiplicative (Fin 1 → ℤ) →* (Matrix.unitaryGroup (Fin n) ℂ × Multiplicative ℤ))
    (hsnd : ∀ x, (α x).snd = Multiplicative.ofAdd ((s : ℤ) * Multiplicative.toAdd x 0)) :
    HasPadicXiTorusBound q (CartanRootVolume.cartanRhoWeight n 1)
      (unitaryL2BilateralRep n) TemperedMatrixDecay.l2FiniteSupportSubmodule α
      (l2WeightedSeminorm q (zero_lt_one.trans hq))
      (TemperedMatrixDecay.weightedL1Seminorm q) 0 := by
  have hbase := TemperedMatrixDecay.temperedSeminormBound_bilateralRegularRep hq
  refine ⟨fun _ => rfl, hbase.1, fun v hv w hw x => ?_⟩
  rw [pow_zero, mul_one]
  have hb := hbase.2 v hv w hw ((α x).snd)
  rw [pow_zero, mul_one, hsnd x] at hb
  have hcoeff : TemperedMatrixDecay.hilbertMatrixCoeff ((unitaryL2BilateralRep n).compHom α)
      v w x = TemperedMatrixDecay.hilbertMatrixCoeff TemperedMatrixDecay.bilateralRegularRep v w
        (Multiplicative.ofAdd ((s : ℤ) * Multiplicative.toAdd x 0)) := by
    rw [TemperedMatrixDecay.hilbertMatrixCoeff_compHom,
      TemperedMatrixDecay.hilbertMatrixCoeff_apply, ← hsnd x]
    rfl
  rw [hcoeff]
  refine le_trans hb (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hbase.1 v hv) (hbase.1 w hw)))
  refine le_trans (le_of_eq ?_) (HarishChandraXi.rpow_neg_sum_le_multirankPadicXi q hq
    (CartanRootVolume.cartanRhoWeight n 1) (Multiplicative.toAdd x))
  change q ^ (-(|(((s : ℤ) * Multiplicative.toAdd x 0 : ℤ) : ℝ)| / 2)) = _
  rw [Fin.sum_univ_one, CartanRootVolume.cartanRhoWeight_apply, Int.cast_mul, Int.cast_natCast,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg s), hs]
  congr 1
  simp only [Fin.val_zero, Nat.cast_zero]
  ring

/-- Harish-Chandra `HasPadicXiTorusBound` for `unitaryL2BilateralRep` on $U(2) \hookrightarrow U(3)$
(`\label{thm:tbc-unitary-l2-evaluations}`). -/
theorem hasPadicXiTorusBound_unitaryL2BilateralRep {q : ℝ} (hq : 1 < q) :
    HasPadicXiTorusBound q (CartanRootVolume.cartanRhoWeight 2 1)
        (unitaryL2BilateralRep 2) TemperedMatrixDecay.l2FiniteSupportSubmodule (finOneTorusHom 2)
        (l2WeightedSeminorm q (zero_lt_one.trans hq))
        (TemperedMatrixDecay.weightedL1Seminorm q) 0 ∧
      HasPadicXiTorusBound q (CartanRootVolume.cartanRhoWeight 3 1)
        (unitaryL2BilateralRep 3) TemperedMatrixDecay.l2FiniteSupportSubmodule
        ((embedUnitaryCorankOneL2Hom 2).comp (finOneTorusHom 2))
        (l2WeightedSeminorm q (zero_lt_one.trans hq))
        (TemperedMatrixDecay.weightedL1Seminorm q) 0 :=
  ⟨hasPadicXiTorusBound_unitaryL2_of_torus 2 1 (by norm_num) hq (finOneTorusHom 2)
    (fun _ => by simp [finOneTorusHom]),
   hasPadicXiTorusBound_unitaryL2_of_torus 3 2 (by norm_num) hq _ (fun _ => rfl)⟩

/-- End-to-end infinite-dimensional GGP Bessel period on $\ell^2(\mathbb{Z})$
(`\label{def:tbc-unitary-l2-witness}`). -/
noncomputable def corankOneUnitaryL2Period (q : ℝ)
    (v₁ w₁ v₂ w₂ : TemperedMatrixDecay.l2FiniteSupportSubmodule) : ℂ :=
  ggpLocalBesselPeriod 0 q
    (CartanRootVolume.cartanShellVolume q (CartanRootVolume.cartanRhoWeight 2 1) (1 + q⁻¹))
    (unitaryL2BilateralRep 2) TemperedMatrixDecay.l2FiniteSupportSubmodule (finOneTorusHom 2)
    (unitaryL2BilateralRep 3) TemperedMatrixDecay.l2FiniteSupportSubmodule
    (embedUnitaryCorankOneL2Hom 2) v₁ w₁ v₂ w₂

/-- Diagonal reality and four-seminorm bound on `corankOneUnitaryL2Period`
(`\label{thm:tbc-unitary-l2-evaluations}`). -/
theorem corankOneUnitaryL2Period_im_and_norm {q : ℝ} (hq : 1 < q)
    (v₁ w₁ v₂ w₂ : TemperedMatrixDecay.l2FiniteSupportSubmodule) :
    (corankOneUnitaryL2Period q v₁ v₁ v₂ v₂).im = 0 ∧
      ‖corankOneUnitaryL2Period q v₁ w₁ v₂ w₂‖ ≤ ggpBesselBoundConst (1 + q⁻¹) 1 0 0 q *
        l2WeightedSeminorm q (zero_lt_one.trans hq) v₁ *
        l2WeightedSeminorm q (zero_lt_one.trans hq) w₁ *
        l2WeightedSeminorm q (zero_lt_one.trans hq) v₂ *
        l2WeightedSeminorm q (zero_lt_one.trans hq) w₂ :=
  ⟨(conj_and_im_diag_ggpLocalBesselPeriod 0 q _ _ _ _ _ _ _ v₁ v₁ v₂ v₂).2,
   (summable_and_norm_ggpLocalBesselPeriod (m := 2) (k := 0) le_rfl hq
    (CartanRootVolume.isCartanVolumeEnvelope_cartanShellVolume_of_one_le
      (zero_lt_one.trans hq) (by linarith [inv_pos.mpr (zero_lt_one.trans hq)]) _)
    (hasPadicXiTorusBound_unitaryL2BilateralRep hq).1
    (hasPadicXiTorusBound_unitaryL2BilateralRep hq).2 v₁ w₁ v₂ w₂).2.2⟩

private lemma weylSymShellCoeff_unitaryL2_basis (n : ℕ) (s : ℤ)
    (α : Multiplicative (Fin 1 → ℤ) →* (Matrix.unitaryGroup (Fin n) ℂ × Multiplicative ℤ))
    (hsnd : ∀ x, (α x).snd = Multiplicative.ofAdd (s * Multiplicative.toAdd x 0))
    (a b : ℤ) (c : Fin 1 → ℕ) :
    weylSymShellCoeff (unitaryL2BilateralRep n) TemperedMatrixDecay.l2FiniteSupportSubmodule α
      (l2SmoothBasis a) (l2SmoothBasis b) c =
      (1 / 2 : ℂ) * ((if s * (c 0 : ℤ) = b - a then 1 else 0) +
        (if -(s * (c 0 : ℤ)) = b - a then 1 else 0)) := by
  have hc0 : CartanRootVolume.dominantCoweightOfNat c 0 = (c 0 : ℤ) := by
    rw [dominantCoweightOfNat_eq_cast_dominantWeight, StabilizedBesselIntegral.dominantWeight_apply,
      show Finset.Ici (0 : Fin 1) = {0} from Finset.ext fun j => by simp [Subsingleton.elim j 0],
      Finset.sum_singleton]
  have hinner : ∀ t : ℤ, @inner ℂ _ _ (TemperedMatrixDecay.l2BasisVec b)
      (TemperedMatrixDecay.bilateralRegularRep.apply (Multiplicative.ofAdd t)
        (TemperedMatrixDecay.l2BasisVec a)) = if t = b - a then 1 else 0 := fun t => by
    rw [← inner_conj_symm, ← TemperedMatrixDecay.hilbertMatrixCoeff_apply,
      TemperedMatrixDecay.hilbertMatrixCoeff_bilateralRegularRep_l2BasisVec, toAdd_ofAdd]
    split_ifs
    · simp
    · simp
  rw [weylSymShellCoeff_apply, ← map_inv, l2SmoothBasis_coe, l2SmoothBasis_coe]
  change (1 / 2 : ℂ) *
      (@inner ℂ _ _ _ (TemperedMatrixDecay.bilateralRegularRep.apply ((α _).snd) _) +
      @inner ℂ _ _ _ (TemperedMatrixDecay.bilateralRegularRep.apply ((α _).snd) _)) = _
  rw [hsnd, hsnd]
  change (1 / 2 : ℂ) * (@inner ℂ _ _ _ (TemperedMatrixDecay.bilateralRegularRep.apply
      (Multiplicative.ofAdd (s * CartanRootVolume.dominantCoweightOfNat c 0)) _) +
    @inner ℂ _ _ _ (TemperedMatrixDecay.bilateralRegularRep.apply
      (Multiplicative.ofAdd (s * -CartanRootVolume.dominantCoweightOfNat c 0)) _)) = _
  rw [hc0, mul_neg, hinner, hinner]

private lemma corankOneUnitaryL2Period_basis_tsum (q : ℝ) (a₁ b₁ a₂ b₂ : ℤ) :
    corankOneUnitaryL2Period q (l2SmoothBasis a₁) (l2SmoothBasis b₁)
      (l2SmoothBasis a₂) (l2SmoothBasis b₂) =
      ∑' c : Fin 1 → ℕ,
        (CartanRootVolume.cartanShellVolume q
          (CartanRootVolume.cartanRhoWeight 2 1) (1 + q⁻¹)
          (CartanRootVolume.dominantCoweightOfNat c) : ℂ) *
        ((1 / 2 : ℂ) * ((if (1 : ℤ) * (c 0 : ℤ) = b₁ - a₁ then 1 else 0) +
          (if -((1 : ℤ) * (c 0 : ℤ)) = b₁ - a₁ then 1 else 0))) *
        ((1 / 2 : ℂ) * ((if (2 : ℤ) * (c 0 : ℤ) = b₂ - a₂ then 1 else 0) +
          (if -((2 : ℤ) * (c 0 : ℤ)) = b₂ - a₂ then 1 else 0))) := by
  have hs₁ := weylSymShellCoeff_unitaryL2_basis 2 1 (finOneTorusHom 2)
    (fun _ => by simp [finOneTorusHom]) a₁ b₁
  have hs₂ := weylSymShellCoeff_unitaryL2_basis 3 2
    ((embedUnitaryCorankOneL2Hom 2).comp (finOneTorusHom 2)) (fun _ => rfl) a₂ b₂
  refine tsum_congr fun c => ?_
  change _ * weylSymShellCoeff _ _ _ _ _ c * unipModulusWeightedShellMap 0 q _ _ _ c = _
  rw [unipModulusWeightedShellMap_zero_corank, hs₁ c, hs₂ c]

private lemma half_sym_indicator_eq_zero {x d : ℤ} (h1 : x ≠ d) (h2 : -x ≠ d) :
    (1 / 2 : ℂ) * ((if x = d then 1 else 0) + (if -x = d then 1 else 0)) = 0 := by
  simp [h1, h2]

/-- Exact diagonal evaluation $\alpha_v(e_0, e_0; e_0, e_0) = 1$ and strict positivity
(`\label{thm:tbc-unitary-l2-evaluations}`). -/
theorem corankOneUnitaryL2Period_e0_diag_and_pos (q : ℝ) :
    corankOneUnitaryL2Period q (l2SmoothBasis 0) (l2SmoothBasis 0)
        (l2SmoothBasis 0) (l2SmoothBasis 0) = 1 ∧
      0 < (corankOneUnitaryL2Period q (l2SmoothBasis 0) (l2SmoothBasis 0)
        (l2SmoothBasis 0) (l2SmoothBasis 0)).re := by
  have hdiag : corankOneUnitaryL2Period q (l2SmoothBasis 0) (l2SmoothBasis 0)
      (l2SmoothBasis 0) (l2SmoothBasis 0) = 1 := by
    rw [corankOneUnitaryL2Period_basis_tsum, tsum_eq_single (0 : Fin 1 → ℕ)]
    · rw [show CartanRootVolume.dominantCoweightOfNat (0 : Fin 1 → ℕ) = 0 from
        funext fun _ => by simp [CartanRootVolume.dominantCoweightOfNat_apply],
        CartanRootVolume.cartanShellVolume_zero]
      norm_num
    · intro c hc
      have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun i => Subsingleton.elim i 0 ▸ h0)
      rw [half_sym_indicator_eq_zero (by omega) (by omega), mul_zero, zero_mul]
  refine ⟨hdiag, ?_⟩
  rw [hdiag, Complex.one_re]
  exact zero_lt_one

/-- Shifted Cartan-shell evaluation $\alpha_v(e_0, e_1; e_0, e_2) = (q + 1) / 4$
(`\label{thm:tbc-unitary-l2-evaluations}`). -/
theorem corankOneUnitaryL2Period_shifted {q : ℝ} (hq : 1 < q) :
    corankOneUnitaryL2Period q (l2SmoothBasis 0) (l2SmoothBasis 1)
      (l2SmoothBasis 0) (l2SmoothBasis 2) = (((q + 1) / 4 : ℝ) : ℂ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let c₁ : Fin 1 → ℕ := fun _ => 1
  rw [corankOneUnitaryL2Period_basis_tsum, tsum_eq_single c₁]
  · have hdom1 : CartanRootVolume.dominantCoweightOfNat c₁ = fun _ => (1 : ℤ) := funext fun i => by
      simp [c₁, Subsingleton.elim i 0, CartanRootVolume.dominantCoweightOfNat_apply]
    have hV1 : CartanRootVolume.cartanShellVolume q
        (CartanRootVolume.cartanRhoWeight 2 1) (1 + q⁻¹)
        (CartanRootVolume.dominantCoweightOfNat c₁) = q + 1 := by
      rw [hdom1, CartanRootVolume.cartanShellVolume_of_dominant_ne_zero q _ (1 + q⁻¹)
        ⟨antitone_const, fun _ => zero_le_one⟩ (fun h => one_ne_zero (congrFun h 0)),
        CartanRootVolume.borelModulus_eq_rpow_twoRhoPairing, CartanRootVolume.twoRhoPairing_apply,
        Fin.sum_univ_one, CartanRootVolume.cartanRhoWeight_apply,
        show 2 * ((((2 : ℕ) : ℝ) - 1 - 2 * (((0 : Fin 1).val : ℕ) : ℝ)) / 2) *
          ((1 : ℤ) : ℝ) = 1 by norm_num, Real.rpow_one]
      calc (1 + q⁻¹) * q = q + q⁻¹ * q := by ring
        _ = q + 1 := by rw [inv_mul_cancel₀ hq0.ne']
    rw [hV1]
    dsimp [c₁]
    norm_num
    ring
  · intro c hc
    have hc1 : c 0 ≠ 1 := fun h1 => hc (funext fun i => Subsingleton.elim i 0 ▸ h1)
    rw [half_sym_indicator_eq_zero (by omega) (by omega), mul_zero, zero_mul]

/-- Evaluations at $q = 2$: $\alpha_2(e_0, e_0; e_0, e_0) = 1 > 0$ and
$\alpha_2(e_0, e_1; e_0, e_2) = 3 / 4$ (`\label{thm:tbc-unitary-l2-evaluations}`). -/
theorem corankOneUnitaryL2Period_q2_evaluations :
    corankOneUnitaryL2Period 2 (l2SmoothBasis 0) (l2SmoothBasis 0)
        (l2SmoothBasis 0) (l2SmoothBasis 0) = 1 ∧
      0 < (corankOneUnitaryL2Period 2 (l2SmoothBasis 0) (l2SmoothBasis 0)
        (l2SmoothBasis 0) (l2SmoothBasis 0)).re ∧
      corankOneUnitaryL2Period 2 (l2SmoothBasis 0) (l2SmoothBasis 1)
        (l2SmoothBasis 0) (l2SmoothBasis 2) = 3 / 4 := by
  refine ⟨(corankOneUnitaryL2Period_e0_diag_and_pos 2).1,
    (corankOneUnitaryL2Period_e0_diag_and_pos 2).2, ?_⟩
  rw [corankOneUnitaryL2Period_shifted one_lt_two]
  norm_num

/-- Evaluations at $q = 3$: $\alpha_3(e_0, e_0; e_0, e_0) = 1 > 0$ and
$\alpha_3(e_0, e_1; e_0, e_2) = 1$ (`\label{thm:tbc-unitary-l2-evaluations}`). -/
theorem corankOneUnitaryL2Period_q3_evaluations :
    corankOneUnitaryL2Period 3 (l2SmoothBasis 0) (l2SmoothBasis 0)
        (l2SmoothBasis 0) (l2SmoothBasis 0) = 1 ∧
      0 < (corankOneUnitaryL2Period 3 (l2SmoothBasis 0) (l2SmoothBasis 0)
        (l2SmoothBasis 0) (l2SmoothBasis 0)).re ∧
      corankOneUnitaryL2Period 3 (l2SmoothBasis 0) (l2SmoothBasis 1)
        (l2SmoothBasis 0) (l2SmoothBasis 2) = 1 := by
  refine ⟨(corankOneUnitaryL2Period_e0_diag_and_pos 3).1,
    (corankOneUnitaryL2Period_e0_diag_and_pos 3).2, ?_⟩
  rw [corankOneUnitaryL2Period_shifted (by norm_num : (1 : ℝ) < 3)]
  norm_num

end UnitaryAndL2Witnesses

end PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence
