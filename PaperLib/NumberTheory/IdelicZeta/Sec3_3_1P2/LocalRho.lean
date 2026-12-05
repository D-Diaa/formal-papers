module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.NumberField.Global.Places.Rat
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.LocalField.Norm.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.RingTheory.DiscreteValuationRing.Sphere

/-!
# Nonarchimedean Local Quasi-Characters, Gauss Sums, Tate $\rho$-Factors, and Additive Characters

Develops nonarchimedean local quasi-characters and conductors, local Gauss sums and Tate
$\rho$-factors (uniformizer independence, functional equation, conjugation, critical-line
unitarity, holomorphy, vertical-line derivative upper bounds, and lower bounds), and canonical
Tate additive characters on finite-place completions $F_v$.

## Main declarations

* `NumberField.IdelicZeta.nonarchNormCpow`, `NumberField.IdelicZeta.dualNonarchChar`,
  `NumberField.IdelicZeta.conjNonarchChar`, `NumberField.IdelicZeta.twistNonarchChar`,
  `NumberField.IdelicZeta.localCharConductor`: nonarchimedean quasi-character operations and
  conductor depth.
* `NumberField.IdelicZeta.addCharConductor`, `NumberField.IdelicZeta.localGaussSum`,
  `NumberField.IdelicZeta.localRhoNonarch`: additive character conductor, local Gauss sum, and
  nonarchimedean Tate $\rho$-factor.
* `NumberField.IdelicZeta.localRhoNonarch_mul_dual`,
  `NumberField.IdelicZeta.star_localRhoNonarch`,
  `NumberField.IdelicZeta.norm_localRhoNonarch_half_add_mul_I`,
  `NumberField.IdelicZeta.exists_iteratedDeriv_localRhoNonarch_twist_bound`,
  `NumberField.IdelicZeta.exists_lower_bound_localRhoNonarch_twist`: functional equation,
  conjugation, critical-line unitarity, vertical derivative bounds, and lower bounds.
* `NumberField.IdelicZeta.ratLocalAddChar`, `NumberField.IdelicZeta.canonicalLocalAddChar`,
  `NumberField.IdelicZeta.isSmoothUnitaryAddChar_canonicalLocalAddChar`: canonical Tate additive
  characters on $\mathbb{Q}_{v_0}$ and $F_v$.
-/

public section

open Complex Filter IsLocalRing Set TauCeti Topology ValuativeRel
open scoped AdicCompletionExtension NumberField Pointwise WithZero

namespace NumberField.IdelicZeta

/-! ### Part 1: Quasi-Characters & Conductors on Nonarchimedean Local Fields -/
section QuasiCharacters
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma residueCard_pos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos

private lemma residueCard_one_lt : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma residueCard_ne_zero_complex : (Nat.card 𝓀[K] : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma neg_one_mem_U0 : (-1 : Kˣ) ∈ unitFiltration K 0 := by
  rw [mem_unitFiltration_zero, Units.val_neg, Units.val_one, Valuation.map_neg, map_one]

private lemma normAbs_pos (x : Kˣ) : (0 : ℝ) < (normalizedAbsoluteValue K (x : K) : ℝ) := by
  exact_mod_cast pos_iff_ne_zero.mpr ((normalizedAbsoluteValue K).ne_zero_iff.mpr x.ne_zero)

variable (K) in
/-- The continuous quasi-character $x \mapsto \lvert x \rvert_K^s$ on $K^\times$. -/
noncomputable def nonarchNormCpow (s : ℂ) : Kˣ →ₜ* ℂˣ where
  toFun x := Units.mk0 (((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) ^ s) (by
    rw [Ne, cpow_eq_zero_iff]; rintro ⟨h0, -⟩; exact (normAbs_pos x).ne' (ofReal_eq_zero.mp h0))
  map_one' := Units.ext (by simp [map_one])
  map_mul' x y := Units.ext <| by
    simp only [Units.val_mk0, Units.val_mul, map_mul, NNRat.cast_mul, ofReal_mul]
    exact mul_cpow_ofReal_nonneg (normAbs_pos x).le (normAbs_pos y).le s
  continuous_toFun := by
    rw [Units.isEmbedding_val₀.continuous_iff]
    refine Continuous.cpow (continuous_iff_continuousAt.mpr fun x ↦ ?_) continuous_const fun x ↦
      Or.inl (by rw [ofReal_re]; exact normAbs_pos x)
    refine (continuousAt_const (y := ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ))).congr
      (Filter.eventually_of_mem (((isOpen_unitFiltration 0).smul x).mem_nhds
        ⟨1, one_mem _, mul_one x⟩) fun y ⟨u, hu, hy⟩ ↦ ?_)
    subst hy; simp [smul_eq_mul, map_mul,
      (normalizedAbsoluteValue_eq_one_iff (u : K)).mpr ((mem_unitFiltration_zero u).mp hu)]

@[simp] theorem coe_nonarchNormCpow_apply (s : ℂ) (x : Kˣ) :
    ((nonarchNormCpow K s x : ℂˣ) : ℂ) = ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) ^ s := by
  rfl

@[simp] theorem nonarchNormCpow_zero : nonarchNormCpow K 0 = 1 := by ext x; simp

@[simp] theorem nonarchNormCpow_add (s t : ℂ) :
    nonarchNormCpow K (s + t) = nonarchNormCpow K s * nonarchNormCpow K t := by
  ext x; exact cpow_add s t (ofReal_ne_zero.mpr (normAbs_pos x).ne')

/-- On any uniformizer $\varpi \in K^\times$, $\lvert \varpi \rvert_K^s = q^{-s}$. -/
theorem coe_nonarchNormCpow_of_isUniformizer (s : ℂ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    ((nonarchNormCpow K s ϖ : ℂˣ) : ℂ) = (Nat.card 𝓀[K] : ℂ) ^ (-s) := by
  rw [coe_nonarchNormCpow_apply, normalizedAbsoluteValue_coe, (isUniformizer_def ϖ).mp hϖ,
    toAdd_ofAdd, zpow_neg_one]
  push_cast
  rw [inv_cpow _ _ (by
      rw [← ofReal_natCast, arg_ofReal_of_nonneg (residueCard_pos (K := K)).le]
      exact Real.pi_ne_zero.symm), ← cpow_neg]

/-- `nonarchNormCpow K s` is trivial on the integral unit group `unitFiltration K 0`. -/
theorem nonarchNormCpow_apply_of_mem_unitFiltration_zero (s : ℂ) {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) : nonarchNormCpow K s u = 1 := Units.ext <| by
  simp [(normalizedAbsoluteValue_eq_one_iff (u : K)).mpr ((mem_unitFiltration_zero u).mp hu)]

/-- The Tate dual quasi-character $\hat{\chi} = \lvert \cdot \rvert_K \cdot \chi^{-1}$. -/
noncomputable def dualNonarchChar (χ : Kˣ →ₜ* ℂˣ) : Kˣ →ₜ* ℂˣ := nonarchNormCpow K 1 * χ⁻¹

theorem dualNonarchChar_def (χ : Kˣ →ₜ* ℂˣ) : dualNonarchChar χ = nonarchNormCpow K 1 * χ⁻¹ := by
  rfl

@[simp] theorem dualNonarchChar_apply (χ : Kˣ →ₜ* ℂˣ) (x : Kˣ) :
    dualNonarchChar χ x = nonarchNormCpow K 1 x * (χ x)⁻¹ := by rfl

/-- The complex-conjugate quasi-character $\bar{\chi}(x) = \overline{\chi(x)}$. -/
noncomputable def conjNonarchChar (χ : Kˣ →ₜ* ℂˣ) : Kˣ →ₜ* ℂˣ where
  toMonoidHom := (Units.map (starRingEnd ℂ).toMonoidHom).comp χ.toMonoidHom
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (Complex.continuous_conj.comp (Units.continuous_val.comp χ.continuous_toFun))

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
@[simp] theorem coe_conjNonarchChar_apply (χ : Kˣ →ₜ* ℂˣ) (x : Kˣ) :
    ((conjNonarchChar χ x : ℂˣ) : ℂ) = star ((χ x : ℂˣ) : ℂ) := by rfl

/-- The twisted quasi-character $\chi_s(x) = \chi(x) \lvert x \rvert_K^s$. -/
noncomputable def twistNonarchChar (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) : Kˣ →ₜ* ℂˣ := χ * nonarchNormCpow K s

theorem twistNonarchChar_def (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    twistNonarchChar χ s = χ * nonarchNormCpow K s := by rfl

@[simp] theorem twistNonarchChar_apply (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) (x : Kˣ) :
    twistNonarchChar χ s x = χ x * nonarchNormCpow K s x := by rfl

/-- Duality commutes with twisting:
`dualNonarchChar (twistNonarchChar χ s) = twistNonarchChar χ⁻¹ (1 - s)`. -/
@[simp] theorem dualNonarchChar_twistNonarchChar (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    dualNonarchChar (twistNonarchChar χ s) = twistNonarchChar χ⁻¹ (1 - s) := by
  ext x
  have hx := normAbs_pos x
  have h1 : ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hinv : (χ⁻¹ x : ℂˣ) = (χ x)⁻¹ := rfl
  simp only [dualNonarchChar_apply, twistNonarchChar_apply, hinv, Units.val_mul,
    Units.val_inv_eq_inv_val, coe_nonarchNormCpow_apply, mul_inv]
  rw [show (1 : ℂ) - s = 1 + -s by ring, cpow_add _ _ h1, cpow_neg]
  ring

/-- Conjugation commutes with twisting on unitary quasi-characters:
`conjNonarchChar (twistNonarchChar χ s) = twistNonarchChar χ⁻¹ (star s)`. -/
@[simp] theorem conjNonarchChar_twistNonarchChar {χ : Kˣ →ₜ* ℂˣ}
    (hχ : ∀ x : Kˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1) (s : ℂ) :
    conjNonarchChar (twistNonarchChar χ s) = twistNonarchChar χ⁻¹ (star s) := by
  ext x
  have hx := normAbs_pos x
  have hinv : (χ⁻¹ x : ℂˣ) = (χ x)⁻¹ := rfl
  have hχx : star (χ x : ℂ) = (χ x : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [RCLike.star_def, conj_mul', hχ x]; simp)
  have hcs : star (((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) ^ s) =
      ((normalizedAbsoluteValue K (x : K) : ℝ) : ℂ) ^ star s := by
    rw [RCLike.star_def, cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne),
      conj_ofReal]
  simp only [coe_conjNonarchChar_apply, twistNonarchChar_apply, hinv, Units.val_mul,
    Units.val_inv_eq_inv_val, coe_nonarchNormCpow_apply, star_mul', hχx, hcs]

/-- **No small subgroups in $\mathbb{C}^\times$:** $\lVert w^k - 1 \rVert < 1$ for all $k$ gives
$w = 1$. -/
theorem eq_one_of_forall_zpow_norm_sub_one_lt_one {w : ℂˣ}
    (h : ∀ k : ℤ, ‖((w ^ k : ℂˣ) : ℂ) - 1‖ < 1) : w = 1 := by
  set z : ℂ := (w : ℂ)
  have hz (k : ℤ) : ‖z ^ k - 1‖ < 1 := by simpa [z, Units.val_zpow_eq_zpow_val] using h k
  have hle (k : ℤ) : ‖z ^ k‖ < 2 := by
    have := norm_add_le (z ^ k - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith [hz k]
  have hbd1 (u : ℂ) (hu : ∀ k : ℤ, ‖u ^ k‖ < 2) : ‖u‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop 2).exists
    have h2 := hu n; rw [zpow_natCast, norm_pow] at h2; linarith
  have hn1 : ‖z‖ = 1 := le_antisymm (hbd1 z hle) (by
    have := mul_le_mul_of_nonneg_right
      (hbd1 z⁻¹ fun k ↦ by simpa [inv_zpow, ← zpow_neg] using hle (-k)) (norm_nonneg z)
    rwa [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr w.ne_zero), one_mul] at this)
  have hq (j : ℤ) : ‖z ^ j - 1‖ ^ 2 = 2 - 2 * (z ^ j).re := by
    have h1 : (z ^ j).re ^ 2 + (z ^ j).im ^ 2 = 1 := by
      rw [sq, sq, ← normSq_apply, ← Complex.sq_norm, norm_zpow, hn1, one_zpow, one_pow]
    rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero]; nlinarith
  have hstep (k : ℤ) : (3 / 2 : ℝ) * ‖z ^ k - 1‖ ^ 2 ≤ ‖z ^ (2 * k) - 1‖ ^ 2 := by
    have h1 : (z ^ k).re ^ 2 + (z ^ k).im ^ 2 = 1 := by
      rw [sq, sq, ← normSq_apply, ← Complex.sq_norm, norm_zpow, hn1, one_zpow, one_pow]
    have h2 : (z ^ (2 * k)).re = 2 * (z ^ k).re ^ 2 - 1 := by
      rw [show z ^ (2 * k) = z ^ k * z ^ k by rw [two_mul, zpow_add₀ w.ne_zero], mul_re]; nlinarith
    have hre : 1 / 2 < (z ^ k).re := by nlinarith [hz k, hq k, norm_nonneg (z ^ k - 1)]
    rw [hq (2 * k), h2, hq k]; nlinarith
  have hind (n : ℕ) : (3 / 2 : ℝ) ^ n * ‖z - 1‖ ^ 2 ≤ ‖z ^ (2 ^ n : ℤ) - 1‖ ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (3 / 2 : ℝ) ^ (n + 1) * ‖z - 1‖ ^ 2 = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ n * ‖z - 1‖ ^ 2)
        by ring]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (by
        simpa [pow_succ', mul_comm] using hstep (2 ^ n : ℤ))
  by_contra hw1
  have hpos : 0 < ‖z - 1‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Units.ext_iff.not.mp hw1)))
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const
    hpos
  obtain ⟨n, hn⟩ := (ht.eventually_gt_atTop 1).exists
  nlinarith [hind n, hz (2 ^ n : ℤ), norm_nonneg (z ^ (2 ^ n : ℤ) - 1)]

/-- Every continuous quasi-character $\chi : K^\times \to \mathbb{C}^\times$ is trivial on some
`unitFiltration K n`. -/
theorem exists_unitFiltration_ker (χ : Kˣ →ₜ* ℂˣ) :
    ∃ n : ℕ, ∀ u ∈ unitFiltration K n, χ u = 1 := by
  have hmem : (fun x : Kˣ ↦ (χ x : ℂ)) ⁻¹' Metric.ball (1 : ℂ) 1 ∈ 𝓝 (1 : Kˣ) :=
    (Units.continuous_val.comp χ.continuous_toFun).continuousAt.preimage_mem_nhds (by
      change Metric.ball (1 : ℂ) 1 ∈ 𝓝 (χ 1 : ℂ); rw [map_one, Units.val_one]
      exact Metric.ball_mem_nhds 1 zero_lt_one)
  obtain ⟨n, -, hn⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hmem
  refine ⟨n, fun u hu ↦ eq_one_of_forall_zpow_norm_sub_one_lt_one fun k ↦ ?_⟩
  have hb := hn (zpow_mem hu k); rwa [mem_preimage, Metric.mem_ball, dist_eq_norm, map_zpow] at hb

/-- The conductor depth $m(\chi) \in \mathbb{N}$ of a continuous quasi-character $\chi$. -/
noncomputable def localCharConductor (χ : Kˣ →ₜ* ℂˣ) : ℕ :=
  let := Classical.decPred fun n : ℕ ↦ ∀ u ∈ unitFiltration K n, χ u = 1
  Nat.find (exists_unitFiltration_ker χ)

/-- Every element of `unitFiltration K (localCharConductor χ)` lies in the kernel of `χ`. -/
theorem apply_eq_one_of_mem_unitFiltration_conductor (χ : Kˣ →ₜ* ℂˣ) {u : Kˣ}
    (hu : u ∈ unitFiltration K (localCharConductor χ)) : χ u = 1 := by
  classical exact Nat.find_spec (exists_unitFiltration_ker χ) u hu

/-- When `localCharConductor χ > 0`, `χ` is nontrivial on `unitFiltration K (m - 1)`. -/
theorem exists_mem_unitFiltration_pred_ne_one {χ : Kˣ →ₜ* ℂˣ} (hpos : 0 < localCharConductor χ) :
    ∃ u ∈ unitFiltration K (localCharConductor χ - 1), χ u ≠ 1 := by
  classical have h := Nat.find_min (exists_unitFiltration_ker χ) (Nat.sub_lt hpos zero_lt_one)
  push Not at h; exact h

/-- `localCharConductor χ ≤ n` iff `χ` is trivial on `unitFiltration K n`. -/
theorem localCharConductor_le_iff (χ : Kˣ →ₜ* ℂˣ) (n : ℕ) :
    localCharConductor χ ≤ n ↔ ∀ u ∈ unitFiltration K n, χ u = 1 := by
  classical exact ⟨fun h u hu ↦ apply_eq_one_of_mem_unitFiltration_conductor χ
    (unitFiltration_antitone h hu), fun h ↦ Nat.find_le h⟩

private lemma localCharConductor_eq_of_iff {χ₁ χ₂ : Kˣ →ₜ* ℂˣ}
    (h : ∀ u ∈ unitFiltration K 0, χ₁ u = 1 ↔ χ₂ u = 1) :
    localCharConductor χ₁ = localCharConductor χ₂ :=
  le_antisymm
    ((localCharConductor_le_iff _ _).mpr fun u hu ↦ (h u (unitFiltration_antitone (Nat.zero_le _)
      hu)).mpr (apply_eq_one_of_mem_unitFiltration_conductor χ₂ hu))
    ((localCharConductor_le_iff _ _).mpr fun u hu ↦ (h u (unitFiltration_antitone (Nat.zero_le _)
      hu)).mp (apply_eq_one_of_mem_unitFiltration_conductor χ₁ hu))

@[simp] theorem localCharConductor_inv (χ : Kˣ →ₜ* ℂˣ) :
    localCharConductor χ⁻¹ = localCharConductor χ :=
  localCharConductor_eq_of_iff fun _ _ ↦ inv_eq_one

@[simp] theorem localCharConductor_conj (χ : Kˣ →ₜ* ℂˣ) :
    localCharConductor (conjNonarchChar χ) = localCharConductor χ :=
  localCharConductor_eq_of_iff fun u _ ↦
    ⟨fun h ↦ Units.ext <| by
      simpa [coe_conjNonarchChar_apply] using congrArg (fun z : ℂˣ ↦ star (z : ℂ)) h,
     fun h ↦ Units.ext <| by rw [coe_conjNonarchChar_apply, h, Units.val_one, star_one]⟩

@[simp] theorem localCharConductor_twist (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    localCharConductor (twistNonarchChar χ s) = localCharConductor χ :=
  localCharConductor_eq_of_iff fun u hu ↦ by
    rw [twistNonarchChar_apply, nonarchNormCpow_apply_of_mem_unitFiltration_zero s hu, mul_one]

@[simp] theorem localCharConductor_dual (χ : Kˣ →ₜ* ℂˣ) :
    localCharConductor (dualNonarchChar χ) = localCharConductor χ := by
  change localCharConductor (nonarchNormCpow K 1 * χ⁻¹) = _
  rw [mul_comm]; exact (localCharConductor_twist χ⁻¹ 1).trans (localCharConductor_inv χ)

end QuasiCharacters

private abbrev unitQuot (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ) :=
  unitFiltration K 0 ⧸ (unitFiltration K m).subgroupOf (unitFiltration K 0)

section QuasiCharactersCont
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private lemma finite_unitQuot (m : ℕ) : Finite (unitQuot K m) := by
  have := unitFiltration_isFiniteRelIndex_zero (K := K) m
  exact Subgroup.finite_quotient_of_finiteIndex

/-- Every continuous quasi-character $\chi$ is unitary on $U_K^{(0)}$. -/
theorem norm_apply_eq_one_of_mem_unitFiltration_zero (χ : Kˣ →ₜ* ℂˣ) {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) : ‖((χ u : ℂˣ) : ℂ)‖ = 1 := by
  have := finite_unitQuot (K := K) (localCharConductor χ)
  obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (QuotientGroup.mk ⟨u, hu⟩ : unitQuot K (localCharConductor χ)))
  have huk : u ^ k ∈ unitFiltration K (localCharConductor χ) := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hk
    simpa [Subgroup.coe_pow] using hk
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hkpos.ne').mp (by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow,
      apply_eq_one_of_mem_unitFiltration_conductor χ huk, Units.val_one, norm_one])

private lemma star_U0 (χ : Kˣ →ₜ* ℂˣ) {u : Kˣ} (hu : u ∈ unitFiltration K 0) :
    star (χ u : ℂ) = (χ u : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left (by
  rw [RCLike.star_def, conj_mul', norm_apply_eq_one_of_mem_unitFiltration_zero χ hu]; simp)
end QuasiCharactersCont

private noncomputable def chosenUniformizer (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Kˣ :=
  Classical.choose (exists_isUniformizer K)

/-! ### Part 2: Local Gauss Sums & Nonarchimedean Tate $\rho$-Factors -/
section GaussSumAndLocalRho
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The canonical integer conductor $c(\psi) \in \mathbb{Z}$ of $\psi$. -/
noncomputable def addCharConductor {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) : ℤ :=
  Classical.choose hψ.exists_conductor

/-- `ψ` is trivial on `valuationBall K (addCharConductor hψ)`. -/
theorem apply_eq_one_of_mem_valuationBall_conductor {ψ : AddChar K ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) {z : K} (hz : z ∈ valuationBall K (addCharConductor hψ)) :
    ψ z = 1 := (Classical.choose_spec hψ.exists_conductor).1 z hz

/-- `ψ` is nontrivial on `valuationBall K (addCharConductor hψ - 1)`. -/
theorem exists_mem_valuationBall_pred_ne_one {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) :
    ∃ x₀ ∈ valuationBall K (addCharConductor hψ - 1), ψ x₀ ≠ 1 :=
  (Classical.choose_spec hψ.exists_conductor).2

/-- Uniqueness of `addCharConductor`. -/
theorem eq_addCharConductor {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ) {c : ℤ}
    (htriv : ∀ z ∈ valuationBall K c, ψ z = 1)
    (hnt : ∃ x₀ ∈ valuationBall K (c - 1), ψ x₀ ≠ 1) : c = addCharConductor hψ := by
  have ha : ∀ {a b : ℤ} {x : K}, a ≤ b → x ∈ valuationBall K b → x ∈ valuationBall K a :=
    fun hab hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hab).trans h)
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x₀, hx₀, h⟩ := exists_mem_valuationBall_pred_ne_one hψ
    exact h (htriv x₀ (ha (by omega) hx₀))
  · obtain ⟨x₀, hx₀, h⟩ := hnt
    exact h (apply_eq_one_of_mem_valuationBall_conductor hψ (ha (by omega) hx₀))

private lemma psi_eq_of_sub_mem {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {x y : K} (h : x - y ∈ valuationBall K (addCharConductor hψ)) : ψ x = ψ y := by
  have h1 := apply_eq_one_of_mem_valuationBall_conductor hψ h
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul] at h1
  have h2 := congrArg (· * ψ y) h1; rwa [mul_assoc, hψ.apply_neg_mul, mul_one, one_mul] at h2

private lemma zpow_unif_mem {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (n : ℤ) :
    (ϖ : K) ^ n ∈ valuationBall K n := by
  rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, ← Units.val_zpow_eq_zpow_val,
    normalizedAbsoluteValue_coe,
    normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def ϖ).mp hϖ), toAdd_ofAdd]

private lemma mem_O_of_U0 {u : Kˣ} (hu : u ∈ unitFiltration K 0) : (u : K) ∈ 𝒪[K] := by
  rw [mem_integer_iff_normalizedAbsoluteValue_le_one,
    (normalizedAbsoluteValue_eq_one_iff _).mpr ((mem_unitFiltration_zero _).mp hu)]

private lemma sub_one_mem_ball {m : ℕ} {u : Kˣ} (hu : u ∈ unitFiltration K m) :
    (u : K) - 1 ∈ valuationBall K (m : ℤ) := by
  obtain ⟨v, hv, hvu⟩ := mem_unitFiltration_iff_exists.mp hu
  rw [← image_maximalIdeal_pow_eq_valuationBall m]; exact ⟨(v : 𝒪[K]) - 1, hv, by simp [hvu]⟩

private lemma psi_mul_unit_wd {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {m : ℕ} {a : K} (ha : a ∈ 𝒪[K]) {u₁ u₂ : unitFiltration K 0}
    (hrel : QuotientGroup.leftRel ((unitFiltration K m).subgroupOf (unitFiltration K 0)) u₁ u₂) :
    ψ ((ϖ : K) ^ (addCharConductor hψ - (m : ℤ)) * (((u₁ : Kˣ) : K) * a)) =
      ψ ((ϖ : K) ^ (addCharConductor hψ - (m : ℤ)) * (((u₂ : Kˣ) : K) * a)) := by
  rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel
  set t : Kˣ := (u₁ : Kˣ)⁻¹ * (u₂ : Kˣ); refine (psi_eq_of_sub_mem hψ ?_).symm
  rw [show (ϖ : K) ^ (addCharConductor hψ - (m : ℤ)) * (((u₂ : Kˣ) : K) * a) -
      (ϖ : K) ^ (addCharConductor hψ - (m : ℤ)) * (((u₁ : Kˣ) : K) * a) =
      (((u₁ : Kˣ) : K) * a) * ((ϖ : K) ^ (addCharConductor hψ - (m : ℤ)) * ((t : K) - 1)) by
    rw [show (u₂ : Kˣ) = (u₁ : Kˣ) * t by simp [t], Units.val_mul]; ring]
  have h1 := mul_mem_valuationBall (zpow_unif_mem hϖ (addCharConductor hψ - (m : ℤ)))
    (sub_one_mem_ball (show t ∈ unitFiltration K m by simpa [t] using hrel))
  rw [sub_add_cancel] at h1
  have h2 := mul_mem_valuationBall
    (by rw [valuationBall_zero]; exact mul_mem (mem_O_of_U0 u₁.2) ha) h1; rwa [zero_add] at h2

private lemma gaussTerm_wd (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (u₁ u₂ : unitFiltration K 0)
    (hrel : QuotientGroup.leftRel ((unitFiltration K (localCharConductor χ)).subgroupOf
      (unitFiltration K 0)) u₁ u₂) :
    (χ (u₁ : Kˣ) : ℂ) *
        ψ ((ϖ : K) ^ (addCharConductor hψ - (localCharConductor χ : ℤ)) * ((u₁ : Kˣ) : K)) =
      (χ (u₂ : Kˣ) : ℂ) *
        ψ ((ϖ : K) ^ (addCharConductor hψ - (localCharConductor χ : ℤ)) * ((u₂ : Kˣ) : K)) := by
  have hψeq := psi_mul_unit_wd hψ hϖ (one_mem 𝒪[K]) hrel; simp only [mul_one] at hψeq
  rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel
  have ht : (u₁ : Kˣ)⁻¹ * (u₂ : Kˣ) ∈ unitFiltration K (localCharConductor χ) := by simpa using hrel
  rw [show χ (u₂ : Kˣ) = χ (u₁ : Kˣ) by
    rw [show (u₂ : Kˣ) = (u₁ : Kˣ) * ((u₁ : Kˣ)⁻¹ * (u₂ : Kˣ)) by group, map_mul,
      apply_eq_one_of_mem_unitFiltration_conductor χ ht, mul_one], hψeq]

/-- The local Gauss sum $G(\chi, \psi, \varpi)$ (set to $0$ if $\varpi$ is not a uniformizer). -/
noncomputable def localGaussSum (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (ϖ : Kˣ) : ℂ :=
  let := Classical.dec (IsUniformizer K ϖ)
  let : Finite (unitQuot K (localCharConductor χ)) := finite_unitQuot _
  let : Fintype (unitQuot K (localCharConductor χ)) := Fintype.ofFinite _
  if hϖ : IsUniformizer K ϖ then
    ∑ q : unitQuot K (localCharConductor χ), Quotient.liftOn' q
      (fun u : unitFiltration K 0 ↦ (χ (u : Kˣ) : ℂ) *
        ψ ((ϖ : K) ^ (addCharConductor hψ - (localCharConductor χ : ℤ)) * ((u : Kˣ) : K)))
      (gaussTerm_wd ψ hψ χ hϖ)
  else 0

private lemma localGaussSum_eq_sum (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ)
    [Fintype (unitQuot K (localCharConductor χ))] :
    localGaussSum ψ hψ χ ϖ =
      ∑ q : unitQuot K (localCharConductor χ), Quotient.liftOn' q
        (fun u : unitFiltration K 0 ↦ (χ (u : Kˣ) : ℂ) *
          ψ ((ϖ : K) ^ (addCharConductor hψ - (localCharConductor χ : ℤ)) * ((u : Kˣ) : K)))
        (gaussTerm_wd ψ hψ χ hϖ) := by
  classical simp only [localGaussSum, dite_eq_left hϖ]
  exact Finset.sum_congr (by ext x; simp) (fun _ _ ↦ rfl)

private lemma localGaussSum_congr_char {ψ : AddChar K ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {χ₁ χ₂ : Kˣ →ₜ* ℂˣ} (hcond : localCharConductor χ₁ = localCharConductor χ₂)
    (hagree : ∀ u : unitFiltration K 0, χ₁ u = χ₂ u) (ϖ : Kˣ) :
    localGaussSum ψ hψ χ₁ ϖ = localGaussSum ψ hψ χ₂ ϖ := by
  by_cases hϖ : IsUniformizer K ϖ
  · have := finite_unitQuot (K := K) (localCharConductor χ₁)
    have := finite_unitQuot (K := K) (localCharConductor χ₂)
    let : Fintype (unitQuot K (localCharConductor χ₁)) := Fintype.ofFinite _
    let : Fintype (unitQuot K (localCharConductor χ₂)) := Fintype.ofFinite _
    rw [localGaussSum_eq_sum ψ hψ χ₁ hϖ, localGaussSum_eq_sum ψ hψ χ₂ hϖ]
    refine Fintype.sum_equiv (QuotientGroup.quotientMulEquivOfEq
      (congrArg (fun n ↦ (unitFiltration K n).subgroupOf (unitFiltration K 0)) hcond)).toEquiv
      _ _ fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | _ u =>
      change (χ₁ (u : Kˣ) : ℂ) * ψ (_ ^ (_ - (localCharConductor χ₁ : ℤ)) * _) =
        (χ₂ (u : Kˣ) : ℂ) * ψ (_ ^ (_ - (localCharConductor χ₂ : ℤ)) * _)
      rw [hagree u, hcond]; rfl
  · simp only [localGaussSum, dite_eq_right hϖ]

/-- Uniformizer law: $G(\chi, \psi, v\varpi) = \chi(v)^{-(c-m)} G(\chi, \psi, \varpi)$. -/
theorem localGaussSum_mul_left (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) {v : Kˣ} (hv : v ∈ unitFiltration K 0) :
    localGaussSum ψ hψ χ (v * ϖ) =
      ((χ v : ℂˣ) : ℂ) ^ (-(addCharConductor hψ - (localCharConductor χ : ℤ))) *
        localGaussSum ψ hψ χ ϖ := by
  have := finite_unitQuot (K := K) (localCharConductor χ)
  let : Fintype (unitQuot K (localCharConductor χ)) := Fintype.ofFinite _
  have hvϖ : IsUniformizer K (v * ϖ) := by
    rw [isUniformizer_def, map_mul, (normalizedValuation_eq_one_iff v).mpr
      ((mem_unitFiltration_zero v).mp hv), one_mul, (isUniformizer_def ϖ).mp hϖ]
  set e : ℤ := addCharConductor hψ - (localCharConductor χ : ℤ)
  rw [localGaussSum_eq_sum ψ hψ χ hvϖ, localGaussSum_eq_sum ψ hψ χ hϖ, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk (⟨v, hv⟩ ^ e) : unitQuot K _)) _ _
    fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | _ u =>
    change (χ (u : Kˣ) : ℂ) * ψ (((v * ϖ : Kˣ) : K) ^ e * ((u : Kˣ) : K)) =
      (χ v : ℂ) ^ (-e) * ((χ ((⟨v, hv⟩ ^ e * u : unitFiltration K 0) : Kˣ) : ℂ) *
        ψ ((ϖ : K) ^ e * (((⟨v, hv⟩ ^ e * u : unitFiltration K 0) : Kˣ) : K)))
    simp only [Subgroup.coe_mul, Subgroup.coe_zpow, map_mul, map_zpow, Units.val_mul,
      Units.val_zpow_eq_zpow_val, mul_zpow]
    rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ (χ v).ne_zero, neg_add_cancel, zpow_zero, one_mul]
    congr 2; ring

/-- Twisting `χ` by `|·|^s` leaves `localGaussSum` unchanged since `|u| = 1` on `U_K^(0)`. -/
theorem localGaussSum_twist (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) (ϖ : Kˣ) :
    localGaussSum ψ hψ (twistNonarchChar χ s) ϖ = localGaussSum ψ hψ χ ϖ :=
  localGaussSum_congr_char hψ (localCharConductor_twist χ s) (fun u ↦ by
    rw [twistNonarchChar_apply, nonarchNormCpow_apply_of_mem_unitFiltration_zero s u.2, mul_one]) ϖ

/-- On `U_K^(0)`, `conjNonarchChar χ` agrees with `χ⁻¹`, so their Gauss sums coincide. -/
theorem localGaussSum_conj_eq_inv (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (ϖ : Kˣ) :
    localGaussSum ψ hψ (conjNonarchChar χ) ϖ = localGaussSum ψ hψ χ⁻¹ ϖ :=
  localGaussSum_congr_char hψ (by rw [localCharConductor_conj, localCharConductor_inv])
    (fun u ↦ Units.ext (by
      rw [coe_conjNonarchChar_apply, star_U0 χ u.2]; exact (Units.val_inv_eq_inv_val (χ u)).symm)) ϖ

/-- Conjugation law: $\overline{G(\chi, \psi, \varpi)} = \chi(-1)\,G(\bar{\chi}, \psi, \varpi)$. -/
theorem star_localGaussSum (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (ϖ : Kˣ) :
    star (localGaussSum ψ hψ χ ϖ) =
      ((χ (-1) : ℂˣ) : ℂ) * localGaussSum ψ hψ (conjNonarchChar χ) ϖ := by
  by_cases hϖ : IsUniformizer K ϖ
  · have hcond := localCharConductor_conj χ
    have := finite_unitQuot (K := K) (localCharConductor χ)
    have := finite_unitQuot (K := K) (localCharConductor (conjNonarchChar χ))
    let : Fintype (unitQuot K (localCharConductor χ)) := Fintype.ofFinite _
    let : Fintype (unitQuot K (localCharConductor (conjNonarchChar χ))) := Fintype.ofFinite _
    rw [localGaussSum_eq_sum ψ hψ χ hϖ, localGaussSum_eq_sum ψ hψ (conjNonarchChar χ) hϖ,
      star_sum, Finset.mul_sum]
    refine Fintype.sum_equiv ((QuotientGroup.quotientMulEquivOfEq
      (congrArg (fun n ↦ (unitFiltration K n).subgroupOf (unitFiltration K 0)) hcond.symm)).toEquiv
      |>.trans (Equiv.mulLeft (QuotientGroup.mk ⟨-1, neg_one_mem_U0⟩ : unitQuot K _))) _ _
      fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | _ u =>
      change star ((χ (u : Kˣ) : ℂ) * ψ _) = (χ (-1) : ℂ) *
        ((conjNonarchChar χ ((⟨-1, neg_one_mem_U0⟩ * u : unitFiltration K 0) : Kˣ) : ℂ) *
          ψ (_ ^ (addCharConductor hψ - (localCharConductor (conjNonarchChar χ) : ℤ)) *
            (((⟨-1, neg_one_mem_U0⟩ * u : unitFiltration K 0) : Kˣ) : K)))
      have hsq : (χ (-1) : ℂ) * star (χ (-1) : ℂ) = 1 := by
        rw [RCLike.star_def, mul_conj',
          norm_apply_eq_one_of_mem_unitFiltration_zero χ neg_one_mem_U0]; simp
      have hχmul : (conjNonarchChar χ
          ((⟨-1, neg_one_mem_U0⟩ * u : unitFiltration K 0) : Kˣ) : ℂ) =
          star (χ (-1) : ℂ) * star (χ (u : Kˣ) : ℂ) := by
        rw [coe_conjNonarchChar_apply,
          show ((⟨-1, neg_one_mem_U0⟩ * u : unitFiltration K 0) : Kˣ) = (-1 : Kˣ) * (u : Kˣ)
            from rfl,
          map_mul, Units.val_mul, star_mul', mul_comm]
      have hψneg : ψ ((ϖ : K) ^
            (addCharConductor hψ - (localCharConductor (conjNonarchChar χ) : ℤ)) *
          (((⟨-1, neg_one_mem_U0⟩ * u : unitFiltration K 0) : Kˣ) : K)) =
          star (ψ ((ϖ : K) ^ (addCharConductor hψ - (localCharConductor χ : ℤ)) *
            ((u : Kˣ) : K))) := by
        rw [show (((⟨-1, neg_one_mem_U0⟩ * u : unitFiltration K 0) : Kˣ) : K) = -((u : Kˣ) : K)
          by simp [Subgroup.coe_mul], mul_neg, hψ.apply_neg, hcond]
      rw [star_mul', hχmul, hψneg]
      linear_combination -(star (χ (u : Kˣ) : ℂ) *
        star (ψ ((ϖ : K) ^ (addCharConductor hψ - (localCharConductor χ : ℤ)) *
          ((u : Kˣ) : K)))) * hsq
  · simp only [localGaussSum, dite_eq_right hϖ, star_zero, mul_zero]

/-- Magnitude-squared identity: $\lVert G(\chi, \psi, \varpi) \rVert^2 = q^{m(\chi)}$. -/
theorem norm_localGaussSum_sq (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (hm : 1 ≤ localCharConductor χ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    ‖localGaussSum ψ hψ χ ϖ‖ ^ 2 = (Nat.card 𝓀[K] : ℝ) ^ (localCharConductor χ) := by
  classical
  set m := localCharConductor χ; set e : ℤ := addCharConductor hψ - (m : ℤ)
  set R := 𝒪[K] ⧸ (𝓂[K] ^ m); let mk := Ideal.Quotient.mk (𝓂[K] ^ m)
  set I : Ideal R := (𝓂[K]).map mk; let toU := unitFiltrationToIntegerUnits (K := K) 0
  have := finite_unitQuot (K := K) m; let : Fintype (unitQuot K m) := Fintype.ofFinite _
  have : Finite R := Ring.HasFiniteQuotients.finiteQuotient
    (pow_ne_zero m (IsDiscreteValuationRing.not_a_field 𝒪[K]))
  let : Fintype R := Fintype.ofFinite R
  have hmemI (x : 𝒪[K]) : mk x ∈ I ↔ x ∈ 𝓂[K] := by
    rw [show I = Ideal.map mk 𝓂[K] from rfl,
      Ideal.mem_quotient_iff_mem (Ideal.pow_le_self (by omega))]
  let red : unitQuot K m → {r : R // r ∉ I} := fun q ↦ Quotient.liftOn' q
    (fun u ↦ ⟨mk (toU u), by rw [hmemI]; exact notMem_maximalIdeal.mpr (toU u).isUnit⟩)
    (fun u₁ u₂ hrel ↦ Subtype.ext <| Ideal.Quotient.eq.mpr <| by
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel
      obtain ⟨v, hv, hvu⟩ := mem_unitFiltration_iff_exists.mp
        (show (u₁ : Kˣ)⁻¹ * (u₂ : Kˣ) ∈ unitFiltration K m by simpa using hrel)
      rw [show (toU u₁ : 𝒪[K]) - (toU u₂ : 𝒪[K]) = -(toU u₁ : 𝒪[K]) * ((v : 𝒪[K]) - 1) by
        apply Subtype.ext; push_cast; simp only [toU, coe_unitFiltrationToIntegerUnits, hvu,
          Units.val_mul, Units.val_inv_eq_inv_val]; field_simp [(u₁ : Kˣ).ne_zero]; ring]
      exact Ideal.mul_mem_left _ _ hv)
  have hred_bij : Function.Bijective red := ⟨fun q₁ q₂ hq ↦ by
    induction q₁ using QuotientGroup.induction_on with | _ u₁ =>
    induction q₂ using QuotientGroup.induction_on with | _ u₂ =>
      have hmk := Ideal.Quotient.eq.mp (congrArg Subtype.val hq)
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_unitFiltration_iff_exists]
      refine ⟨(toU u₁)⁻¹ * toU u₂, ?_, ?_⟩
      · rw [show ((((toU u₁)⁻¹ * toU u₂ : 𝒪[K]ˣ) : 𝒪[K])) - 1 =
            -(((toU u₁)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) * ((toU u₁ : 𝒪[K]) - (toU u₂ : 𝒪[K])) by
          have h1 : (((toU u₁)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) * (toU u₁ : 𝒪[K]) = 1 := Units.inv_mul (toU u₁)
          rw [Units.val_mul]; linear_combination h1]
        exact Ideal.mul_mem_left _ _ hmk
      · have hinv : ((((toU u₁)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) = (((u₁ : Kˣ) : K))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by
            have h1 : ((((toU u₁)⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) * ((toU u₁ : 𝒪[K]) : K) = 1 := by
              rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel]; rfl
            rwa [coe_unitFiltrationToIntegerUnits] at h1)
        simp only [Units.val_mul, Subring.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
          Units.val_inv_eq_inv_val, hinv, toU, coe_unitFiltrationToIntegerUnits],
    fun ⟨r, hr⟩ ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hx : IsUnit x := notMem_maximalIdeal.mp fun h ↦ hr ((hmemI x).mpr h)
      refine ⟨QuotientGroup.mk (unitFiltrationZeroEquivIntegerUnits.symm hx.unit), Subtype.ext ?_⟩
      change mk _ = mk x; congr 1; apply Subtype.ext; simp [toU]⟩
  have hsum_psi (w : Kˣ) (hw : w ∈ unitFiltration K 0) :
      (∑ q : unitQuot K m, Quotient.liftOn' q (fun u : unitFiltration K 0 ↦
          ψ ((ϖ : K) ^ e * (((u : Kˣ) : K) * ((w : K) - 1))))
          (fun _ _ hrel ↦ psi_mul_unit_wd hψ hϖ (sub_mem (mem_O_of_U0 hw) (one_mem 𝒪[K])) hrel)) =
        if w ∈ unitFiltration K m then (Nat.card 𝓀[K] : ℂ) ^ m - (Nat.card 𝓀[K] : ℂ) ^ (m - 1)
        else if w ∈ unitFiltration K (m - 1) then -((Nat.card 𝓀[K] : ℂ) ^ (m - 1)) else 0 := by
    let φ : AddChar R ℂ := AddChar.toMonoidHomEquiv.symm
      { toFun := fun r ↦ Quotient.liftOn' r.toAdd
          (fun x : 𝒪[K] ↦ ψ ((ϖ : K) ^ e * ((x : K) * ((w : K) - 1))))
          (fun x y h ↦ psi_eq_of_sub_mem hψ <| by
            rw [show (ϖ : K) ^ e * ((x : K) * ((w : K) - 1)) -
                (ϖ : K) ^ e * ((y : K) * ((w : K) - 1)) =
                ((ϖ : K) ^ e * ((x - y : 𝒪[K]) : K)) * ((w : K) - 1) by simp; ring]
            have h1 := mul_mem_valuationBall (zpow_unif_mem hϖ e)
              (by rw [← image_maximalIdeal_pow_eq_valuationBall m]
                  exact ⟨x - y, Ideal.Quotient.eq.mp (Quotient.sound' h), rfl⟩)
            rw [sub_add_cancel] at h1
            have h2 := mul_mem_valuationBall h1
              (by rw [valuationBall_zero]; exact sub_mem (mem_O_of_U0 hw) (one_mem _))
            rwa [add_zero] at h2)
        map_one' := by change ψ ((ϖ : K) ^ e * (((0 : 𝒪[K]) : K) * _)) = 1; simp
        map_mul' := fun r₁ r₂ ↦ by
          obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective r₁.toAdd
          obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective r₂.toAdd
          change Quotient.liftOn' (r₁ * r₂).toAdd _ _ = _ * _
          rw [show (r₁ * r₂).toAdd = mk (x + y) by rw [toAdd_mul, ← hx, ← hy, map_add], ← hx, ← hy]
          change ψ ((ϖ : K) ^ e * (((x + y : 𝒪[K]) : K) * ((w : K) - 1))) =
            ψ ((ϖ : K) ^ e * ((x : K) * ((w : K) - 1))) *
              ψ ((ϖ : K) ^ e * ((y : K) * ((w : K) - 1)))
          rw [← AddChar.map_add_eq_mul]; congr 1; push_cast; ring }
    have hsum_ideal (k : ℕ) (hk : k ≤ 1) : (∑ r : (𝓂[K] ^ k).map mk, φ r.1) =
        if w ∈ unitFiltration K (m - k) then (Nat.card 𝓀[K] : ℂ) ^ (m - k) else 0 := by
      by_cases hwk : w ∈ unitFiltration K (m - k)
      · rw [ite_eq_left hwk]
        have hall (r : (𝓂[K] ^ k).map mk) : φ r.1 = 1 := by
          rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp r.2 with
            ⟨x, hx, hxr⟩
          rw [← hxr]; change ψ _ = 1; refine apply_eq_one_of_mem_valuationBall_conductor hψ ?_
          have h2 := mul_mem_valuationBall (mul_mem_valuationBall
            (by rw [← image_maximalIdeal_pow_eq_valuationBall k]; exact ⟨x, hx, rfl⟩)
            (zpow_unif_mem hϖ e)) (sub_one_mem_ball hwk)
          rw [show (k : ℤ) + e + ((m - k : ℕ) : ℤ) = addCharConductor hψ by omega] at h2
          convert h2 using 1; ring
        have hcard : (Fintype.card ((𝓂[K] ^ k).map mk) : ℂ) = (Nat.card 𝓀[K] : ℂ) ^ (m - k) := by
          rw [← Nat.card_eq_fintype_card]
          change (Nat.card ((Ideal.map mk (𝓂[K] ^ k) : Set R)) : ℂ) = _
          rw [Nat.card_coe_set_eq,
            Ideal.map_eq_image_of_surjective mk Ideal.Quotient.mk_surjective,
            ncard_image_quotient_mk_maximalIdeal_pow (by omega)]
          push_cast; rfl
        simp [hall, hcard]
      · rw [ite_eq_right hwk]
        have hmk : m - k ≠ 0 := fun h0 ↦ hwk (h0 ▸ hw)
        have hne : (w : K) - 1 ≠ 0 := fun h0 ↦
          hwk (by rw [show w = 1 from Units.ext (sub_eq_zero.mp h0)]; exact one_mem _)
        set v : ℤ := (normalizedValuation K (Units.mk0 ((w : K) - 1) hne)).toAdd
        have hv_lt : v < ((m - k : ℕ) : ℤ) := by
          by_contra hge; push Not at hge; apply hwk
          rw [mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one hmk
            (fun h1 ↦ hne (by simp [h1]))]
          have hc := normalizedValuationWithZero_coe (Units.mk0 ((w : K) - 1) hne)
          rw [Units.val_mk0] at hc
          rwa [hc, ← ofAdd_toAdd (normalizedValuation K _), ← WithZero.exp_eq_coe_ofAdd,
            WithZero.log_exp]
        obtain ⟨x₀, hx₀, hx₀ne⟩ := exists_mem_valuationBall_pred_ne_one hψ
        have hx₀m : x₀ ∈ valuationBall K (e + (k : ℤ) + v) :=
          hx₀.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans h)
        have hmem_k : x₀ / ((ϖ : K) ^ e * ((w : K) - 1)) ∈ valuationBall K (k : ℤ) := by
          rw [mem_valuationBall_iff_normalizedAbsoluteValue_le] at hx₀m ⊢
          have hϖa : normalizedAbsoluteValue K ((ϖ : K) ^ e) = (Nat.card 𝓀[K] : ℚ≥0) ^ (-e) := by
            rw [← Units.val_zpow_eq_zpow_val, normalizedAbsoluteValue_coe,
              normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def ϖ).mp hϖ), toAdd_ofAdd]
          have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          rw [map_div₀, map_mul, hϖa, normalizedAbsoluteValue_apply_ne_zero _ hne, ← zpow_add₀ hq0,
            div_le_iff₀ (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _), ← zpow_add₀ hq0]
          convert hx₀m using 2; ring
        rw [← image_maximalIdeal_pow_eq_valuationBall k] at hmem_k
        rcases hmem_k with ⟨b, hb, hbeq⟩
        let a₀ : (𝓂[K] ^ k).map mk := ⟨mk b, Ideal.mem_map_of_mem _ hb⟩
        have hs : φ a₀.1 * ∑ a : (𝓂[K] ^ k).map mk, φ a.1 = ∑ a : (𝓂[K] ^ k).map mk, φ a.1 := by
          rw [Finset.mul_sum]
          exact Fintype.sum_equiv (Equiv.addLeft a₀) _ _ fun a ↦ by simp [AddChar.map_add_eq_mul]
        refine (mul_eq_zero.mp (by linear_combination hs : (φ a₀.1 - 1) * _ = 0)).resolve_left
          (sub_ne_zero.mpr ?_)
        change ψ ((ϖ : K) ^ e * ((b : K) * ((w : K) - 1))) ≠ 1
        rwa [hbeq, show (ϖ : K) ^ e * ((x₀ / ((ϖ : K) ^ e * ((w : K) - 1))) * ((w : K) - 1)) = x₀
          by field_simp [mul_ne_zero (zpow_ne_zero _ ϖ.ne_zero) hne]]
    have hsum_R : (∑ r : R, φ r) =
        if w ∈ unitFiltration K m then (Nat.card 𝓀[K] : ℂ) ^ m else 0 := by
      have htop : (𝓂[K] ^ 0).map mk = ⊤ := by rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
      simpa [Nat.sub_zero] using (Fintype.sum_equiv
        (Equiv.subtypeUnivEquiv (p := (· ∈ (𝓂[K] ^ 0).map mk)) fun x ↦ htop ▸ Submodule.mem_top
          (x := x)).symm
        (fun r : R ↦ φ r) (fun r : (𝓂[K] ^ 0).map mk ↦ φ r.1) (fun _ ↦ rfl)).trans
        (hsum_ideal 0 (Nat.zero_le 1))
    have hsum_red : (∑ q : unitQuot K m, Quotient.liftOn' q (fun u : unitFiltration K 0 ↦
          ψ ((ϖ : K) ^ e * (((u : Kˣ) : K) * ((w : K) - 1))))
          (fun _ _ hrel ↦ psi_mul_unit_wd hψ hϖ (sub_mem (mem_O_of_U0 hw) (one_mem 𝒪[K])) hrel)) =
        ∑ r : {r : R // r ∉ I}, φ r.1 :=
      Fintype.sum_equiv (Equiv.ofBijective red hred_bij) _ _ fun q ↦ by
        induction q using QuotientGroup.induction_on with | _ u =>
          change ψ _ = ψ ((ϖ : K) ^ e * (((toU u : 𝒪[K]) : K) * ((w : K) - 1)))
          rw [coe_unitFiltrationToIntegerUnits]
    have hsplit : (∑ r : R, φ r) = (∑ r : I, φ r.1) + ∑ r : {r : R // r ∉ I}, φ r.1 := by
      rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : R ↦ r ∈ I) φ).symm]
      exact congrArg₂ (· + ·) (Finset.sum_subtype _ (p := (· ∈ I)) (fun _ ↦ by simp) φ)
        (Finset.sum_subtype _ (p := (· ∉ I)) (fun _ ↦ by simp) φ)
    have hsum_I : (∑ r : I, φ r.1) =
        if w ∈ unitFiltration K (m - 1) then (Nat.card 𝓀[K] : ℂ) ^ (m - 1) else 0 := by
      have hI1 : I = (𝓂[K] ^ 1).map mk := by simp [I]
      exact (Fintype.sum_equiv (LinearEquiv.ofEq I ((𝓂[K] ^ 1).map mk) hI1).toEquiv
        (fun r : I ↦ φ r.1) (fun r : (𝓂[K] ^ 1).map mk ↦ φ r.1) fun _ ↦ rfl).trans
        (hsum_ideal 1 le_rfl)
    rw [hsum_red, (by linear_combination -hsplit :
      (∑ r : {r : R // r ∉ I}, φ r.1) = (∑ r : R, φ r) - (∑ r : I, φ r.1)), hsum_R, hsum_I]
    by_cases hwm : w ∈ unitFiltration K m
    · have hwm1 : w ∈ unitFiltration K (m - 1) := unitFiltration_antitone (by omega : m - 1 ≤ m) hwm
      simp [hwm, hwm1]
    · by_cases hwm1 : w ∈ unitFiltration K (m - 1) <;> simp [hwm, hwm1]
  have hprod : localGaussSum ψ hψ χ ϖ * star (localGaussSum ψ hψ χ ϖ) =
      (Nat.card 𝓀[K] : ℂ) ^ m := by
    rw [localGaussSum_eq_sum ψ hψ χ hϖ, star_sum, Finset.sum_mul_sum]
    let gTerm : unitQuot K m → ℂ := fun q ↦ Quotient.liftOn' q
      (fun u : unitFiltration K 0 ↦ (χ (u : Kˣ) : ℂ) * ψ ((ϖ : K) ^ e * ((u : Kˣ) : K)))
      (gaussTerm_wd ψ hψ χ hϖ)
    let χQ : unitQuot K m →* ℂˣ := QuotientGroup.lift _
      (χ.toMonoidHom.comp (unitFiltration K 0).subtype)
      (fun v hv ↦ apply_eq_one_of_mem_unitFiltration_conductor χ (Subgroup.mem_subgroupOf.mp hv))
    let S : Subgroup (unitQuot K m) :=
      ((unitFiltration K (m - 1)).subgroupOf (unitFiltration K 0)).map (QuotientGroup.mk' _)
    change (∑ q₁ : unitQuot K m, ∑ q₂ : unitQuot K m, gTerm q₁ * star (gTerm q₂)) = _
    rw [Finset.sum_comm, (Finset.sum_congr rfl fun q₂ _ ↦
      (Fintype.sum_equiv (Equiv.mulRight q₂) _ _ fun _ ↦ rfl).symm).trans Finset.sum_comm]
    have hinner (w : unitQuot K m) :
        (∑ q : unitQuot K m, gTerm (w * q) * star (gTerm q)) =
          (if w = 1 then (Nat.card 𝓀[K] : ℂ) ^ m else 0) -
          (if w ∈ S then ((Nat.card 𝓀[K] : ℂ) ^ (m - 1)) * (χQ w : ℂ) else 0) := by
      induction w using QuotientGroup.induction_on with | _ v =>
        have h1_iff : (QuotientGroup.mk v : unitQuot K m) = 1 ↔ (v : Kˣ) ∈ unitFiltration K m := by
          rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        have hS_iff : (QuotientGroup.mk v : unitQuot K m) ∈ S ↔
            (v : Kˣ) ∈ unitFiltration K (m - 1) := by
          simp only [S, Subgroup.mem_map, QuotientGroup.mk'_apply, Subgroup.mem_subgroupOf]
          refine ⟨?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
          rintro ⟨v', hv', hmk⟩; rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hmk
          rw [show (v : Kˣ) = (v' : Kˣ) * ((v' : Kˣ)⁻¹ * (v : Kˣ)) by group]
          exact mul_mem hv' (unitFiltration_antitone (by omega : m - 1 ≤ m) (by simpa using hmk))
        have hfac : (∑ q : unitQuot K m, gTerm (QuotientGroup.mk v * q) * star (gTerm q)) =
            (χ (v : Kˣ) : ℂ) * ∑ q : unitQuot K m, Quotient.liftOn' q
              (fun u : unitFiltration K 0 ↦
                ψ ((ϖ : K) ^ e * (((u : Kˣ) : K) * (((v : Kˣ) : K) - 1))))
              (fun _ _ hrel ↦ psi_mul_unit_wd hψ hϖ
                (sub_mem (mem_O_of_U0 v.2) (one_mem 𝒪[K])) hrel) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          induction q using QuotientGroup.induction_on with | _ u =>
            change ((χ ((v * u : unitFiltration K 0) : Kˣ) : ℂ) *
                ψ ((ϖ : K) ^ e * (((v * u : unitFiltration K 0) : Kˣ) : K))) *
              star ((χ (u : Kˣ) : ℂ) * ψ ((ϖ : K) ^ e * ((u : Kˣ) : K))) =
              (χ (v : Kˣ) : ℂ) * ψ ((ϖ : K) ^ e * (((u : Kˣ) : K) * (((v : Kˣ) : K) - 1)))
            rw [star_mul', ← hψ.apply_neg, star_U0 χ u.2]
            have hχm : (χ ((v * u : unitFiltration K 0) : Kˣ) : ℂ) * (χ (u : Kˣ) : ℂ)⁻¹ =
                (χ (v : Kˣ) : ℂ) := by simp [Subgroup.coe_mul, map_mul, (χ (u : Kˣ)).ne_zero]
            have hψm : ψ ((ϖ : K) ^ e * (((v * u : unitFiltration K 0) : Kˣ) : K)) *
                ψ (-((ϖ : K) ^ e * ((u : Kˣ) : K))) =
                ψ ((ϖ : K) ^ e * (((u : Kˣ) : K) * (((v : Kˣ) : K) - 1))) := by
              rw [← AddChar.map_add_eq_mul]; congr 1; simp only [Subgroup.coe_mul, Units.val_mul]
              ring
            calc (χ ((v * u : unitFiltration K 0) : Kˣ) : ℂ) *
                  ψ ((ϖ : K) ^ e * (((v * u : unitFiltration K 0) : Kˣ) : K)) *
                  ((χ (u : Kˣ) : ℂ)⁻¹ * ψ (-((ϖ : K) ^ e * ((u : Kˣ) : K))))
                = ((χ ((v * u : unitFiltration K 0) : Kˣ) : ℂ) * (χ (u : Kˣ) : ℂ)⁻¹) *
                  (ψ ((ϖ : K) ^ e * (((v * u : unitFiltration K 0) : Kˣ) : K)) *
                    ψ (-((ϖ : K) ^ e * ((u : Kˣ) : K)))) := by ring
              _ = (χ (v : Kˣ) : ℂ) *
                  ψ ((ϖ : K) ^ e * (((u : Kˣ) : K) * (((v : Kˣ) : K) - 1))) := by rw [hχm, hψm]
        rw [hfac, hsum_psi v v.2]; simp only [h1_iff, hS_iff]
        by_cases hvm : (v : Kˣ) ∈ unitFiltration K m
        · have hχv : (χ (v : Kˣ) : ℂ) = 1 := by
            rw [apply_eq_one_of_mem_unitFiltration_conductor χ hvm, Units.val_one]
          simp [hvm, unitFiltration_antitone (by omega : m - 1 ≤ m) hvm, hχv, χQ]
        · by_cases hvm1 : (v : Kˣ) ∈ unitFiltration K (m - 1)
          · have hχQv : χQ (QuotientGroup.mk v) = χ (v : Kˣ) := rfl
            simp only [hvm, hvm1, ↓reduceIte, zero_sub, hχQv]; ring
          · simp only [hvm, hvm1, ↓reduceIte, mul_zero, sub_zero]
    simp only [Equiv.coe_mulRight]
    rw [Finset.sum_congr rfl fun w _ ↦ hinner w]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (1 : unitQuot K m),
      ite_eq_left (Finset.mem_univ _)]
    have hsub : (∑ w : unitQuot K m, if w ∈ S then ((Nat.card 𝓀[K] : ℂ) ^ (m - 1)) * (χQ w : ℂ)
        else 0) = ((Nat.card 𝓀[K] : ℂ) ^ (m - 1)) * ∑ s : S, (χQ s.1 : ℂ) := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
      exact Finset.sum_subtype _ (p := (· ∈ S)) (fun _ ↦ by simp) (fun w ↦ (χQ w : ℂ))
    obtain ⟨u₀, hu₀, hu₀ne⟩ := exists_mem_unitFiltration_pred_ne_one (by omega : 0 < m)
    have hu₀0 := unitFiltration_antitone (Nat.zero_le _) hu₀
    have hS0 : ∑ s : S, (χQ s.1 : ℂ) = 0 := by
      let s₀ : S := ⟨QuotientGroup.mk ⟨u₀, hu₀0⟩, Subgroup.mem_map.mpr ⟨⟨u₀, hu₀0⟩, hu₀, rfl⟩⟩
      have hs : (χQ s₀.1 : ℂ) * ∑ s : S, (χQ s.1 : ℂ) = ∑ s : S, (χQ s.1 : ℂ) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft s₀) _ _ fun s ↦ by simp [map_mul]
      exact (mul_eq_zero.mp (by linear_combination hs : ((χQ s₀.1 : ℂ) - 1) * _ = 0)).resolve_left
        (sub_ne_zero.mpr (Units.val_injective.ne hu₀ne))
    rw [hsub, hS0, mul_zero, sub_zero]
  exact ofReal_injective (by
    rw [ofReal_pow, ← mul_conj', ← RCLike.star_def, hprod, ofReal_pow, ofReal_natCast])

/-- Product identity: $G(\chi, \psi, \varpi)\,G(\chi^{-1}, \psi, \varpi) =
\chi(-1)\,q^{m(\chi)}$. -/
theorem localGaussSum_mul_inv (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (hm : 1 ≤ localCharConductor χ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    localGaussSum ψ hψ χ ϖ * localGaussSum ψ hψ χ⁻¹ ϖ =
      ((χ (-1) : ℂˣ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (localCharConductor χ) := by
  have hsq : (χ (-1) : ℂ) * (χ (-1) : ℂ) = 1 := by rw [← Units.val_mul, ← map_mul]; simp
  have hstar := star_localGaussSum ψ hψ χ ϖ; rw [localGaussSum_conj_eq_inv] at hstar
  have h1 : localGaussSum ψ hψ χ ϖ * ((χ (-1) : ℂ) * localGaussSum ψ hψ χ⁻¹ ϖ) =
      (Nat.card 𝓀[K] : ℂ) ^ (localCharConductor χ) := by
    rw [← hstar, RCLike.star_def, mul_conj', ← ofReal_pow,
      norm_localGaussSum_sq ψ hψ χ hm hϖ, ofReal_pow, ofReal_natCast]
  linear_combination (χ (-1) : ℂ) * h1 -
    (localGaussSum ψ hψ χ ϖ * localGaussSum ψ hψ χ⁻¹ ϖ) * hsq

/-- The nonarchimedean local Tate $\rho$-factor attached to $(\psi, \chi)$. -/
noncomputable def localRhoNonarch (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) : ℂ :=
  let ϖ := chosenUniformizer K; let q : ℂ := (Nat.card 𝓀[K] : ℂ)
  let c : ℤ := addCharConductor hψ; let m : ℕ := localCharConductor χ
  if m = 0 then
    q ^ ((c : ℂ) / 2) * (χ ϖ : ℂ) ^ c * ((1 - q⁻¹ * (χ ϖ : ℂ)⁻¹) / (1 - (χ ϖ : ℂ)))
  else
    q ^ ((c : ℂ) / 2 - (m : ℂ)) * (χ ϖ : ℂ) ^ (c - (m : ℤ)) * localGaussSum ψ hψ χ ϖ

/-- **Uniformizer independence of `localRhoNonarch`.** -/
theorem localRhoNonarch_eq_of_isUniformizer (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    localRhoNonarch ψ hψ χ =
      if localCharConductor χ = 0 then
        (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor hψ : ℂ) / 2) *
          ((χ ϖ : ℂˣ) : ℂ) ^ (addCharConductor hψ) *
          ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹ * ((χ ϖ : ℂˣ) : ℂ)⁻¹) / (1 - ((χ ϖ : ℂˣ) : ℂ)))
      else
        (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor hψ : ℂ) / 2 - (localCharConductor χ : ℂ)) *
          ((χ ϖ : ℂˣ) : ℂ) ^ (addCharConductor hψ - (localCharConductor χ : ℤ)) *
          localGaussSum ψ hψ χ ϖ := by
  set ϖ₀ := chosenUniformizer K
  have hϖ₀ : IsUniformizer K ϖ₀ := Classical.choose_spec (exists_isUniformizer K)
  set v : Kˣ := ϖ * ϖ₀⁻¹
  have hv : v ∈ unitFiltration K 0 := by
    rw [mem_unitFiltration_zero, ← normalizedValuation_eq_one_iff, map_mul, map_inv,
      (isUniformizer_def ϖ).mp hϖ, (isUniformizer_def ϖ₀).mp hϖ₀, mul_inv_cancel]
  have hϖ_eq : ϖ = v * ϖ₀ := by simp [v]
  simp only [localRhoNonarch]; split_ifs with hm
  · rw [show χ ϖ = χ ϖ₀ by
      rw [hϖ_eq, map_mul, apply_eq_one_of_mem_unitFiltration_conductor χ (hm ▸ hv), one_mul]]
  · rw [hϖ_eq, localGaussSum_mul_left ψ hψ χ hϖ₀ hv, map_mul, Units.val_mul, mul_zpow]
    set e : ℤ := addCharConductor hψ - (localCharConductor χ : ℤ)
    have hc : (χ v : ℂ) ^ e * (χ v : ℂ) ^ (-e) = 1 := by
      rw [← zpow_add₀ (χ v).ne_zero, add_neg_cancel, zpow_zero]
    linear_combination -((Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor hψ : ℂ) / 2 -
      (localCharConductor χ : ℂ)) * (χ ϖ₀ : ℂ) ^ e * localGaussSum ψ hψ χ ϖ₀) * hc

/-- **Functional equation:** $\rho(\chi, \psi)\,\rho(\hat{\chi}, \psi) = \chi(-1)$. -/
theorem localRhoNonarch_mul_dual (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ)
    (h1 : localCharConductor χ = 0 → ((χ ϖ : ℂˣ) : ℂ) ≠ 1)
    (h2 : localCharConductor χ = 0 → ((χ ϖ : ℂˣ) : ℂ) ≠ (Nat.card 𝓀[K] : ℂ)⁻¹) :
    localRhoNonarch ψ hψ χ * localRhoNonarch ψ hψ (dualNonarchChar χ) = ((χ (-1) : ℂˣ) : ℂ) := by
  set q : ℂ := (Nat.card 𝓀[K] : ℂ); set c : ℤ := addCharConductor hψ
  set m : ℕ := localCharConductor χ; set z : ℂ := (χ ϖ : ℂ)
  have hq0 : q ≠ 0 := residueCard_ne_zero_complex; have hz0 : z ≠ 0 := (χ ϖ).ne_zero
  have hdual_ϖ : (dualNonarchChar χ ϖ : ℂ) = q⁻¹ * z⁻¹ := by
    rw [dualNonarchChar_apply, Units.val_mul, coe_nonarchNormCpow_of_isUniformizer 1 hϖ,
      cpow_neg_one, Units.val_inv_eq_inv_val]
  rw [localRhoNonarch_eq_of_isUniformizer ψ hψ χ hϖ,
    localRhoNonarch_eq_of_isUniformizer ψ hψ (dualNonarchChar χ) hϖ, localCharConductor_dual]
  split_ifs with hm
  · rw [show (χ (-1) : ℂ) = 1 by
      rw [apply_eq_one_of_mem_unitFiltration_conductor χ (hm ▸ neg_one_mem_U0), Units.val_one],
      hdual_ϖ, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg]
    have hd1 : 1 - z ≠ 0 := sub_ne_zero.mpr (h1 hm).symm
    have hd2 : 1 - q⁻¹ * z⁻¹ ≠ 0 := fun h0 ↦ h2 hm (by
      have h3 := congrArg (· * z) (eq_of_sub_eq_zero h0)
      rwa [mul_assoc, inv_mul_cancel₀ hz0, mul_one, one_mul] at h3)
    have hpow : q ^ ((c : ℂ) / 2) * q ^ ((c : ℂ) / 2) * q ^ (-c) = 1 := by
      rw [← cpow_add _ _ hq0, add_halves, cpow_intCast, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    have hfrac : ((1 - q⁻¹ * z⁻¹) / (1 - z)) *
        ((1 - q⁻¹ * (q⁻¹ * z⁻¹)⁻¹) / (1 - q⁻¹ * z⁻¹)) = 1 := by
      rw [show q⁻¹ * (q⁻¹ * z⁻¹)⁻¹ = z by field_simp [hq0, hz0], div_mul_div_comm,
        mul_comm (1 - z), div_self (mul_ne_zero hd2 hd1)]
    have hzc : z ^ c * z ^ (-c) = 1 := by rw [← zpow_add₀ hz0, add_neg_cancel, zpow_zero]
    linear_combination (z ^ c * z ^ (-c)) * (((1 - q⁻¹ * z⁻¹) / (1 - z)) *
      ((1 - q⁻¹ * (q⁻¹ * z⁻¹)⁻¹) / (1 - q⁻¹ * z⁻¹))) * hpow +
      (((1 - q⁻¹ * z⁻¹) / (1 - z)) * ((1 - q⁻¹ * (q⁻¹ * z⁻¹)⁻¹) / (1 - q⁻¹ * z⁻¹))) * hzc + hfrac
  · have hG_dual : localGaussSum ψ hψ (dualNonarchChar χ) ϖ = localGaussSum ψ hψ χ⁻¹ ϖ := by
      change localGaussSum ψ hψ (nonarchNormCpow K 1 * χ⁻¹) ϖ = _
      rw [mul_comm]; exact localGaussSum_twist ψ hψ χ⁻¹ 1 ϖ
    rw [hG_dual, hdual_ϖ, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg]
    have hq_exp : q ^ ((c : ℂ) / 2 - (m : ℂ)) * q ^ ((c : ℂ) / 2 - (m : ℂ)) *
        q ^ (-(c - (m : ℤ))) * q ^ m = 1 := by
      rw [← cpow_add _ _ hq0, ← cpow_intCast, ← cpow_natCast, ← cpow_add _ _ hq0,
        ← cpow_add _ _ hq0, show ((c : ℂ) / 2 - (m : ℂ)) + ((c : ℂ) / 2 - (m : ℂ)) +
          ((-(c - (m : ℤ)) : ℤ) : ℂ) + (m : ℂ) = 0 by push_cast; ring, cpow_zero]
    have hzc : z ^ (c - (m : ℤ)) * z ^ (-(c - (m : ℤ))) = 1 := by
      rw [← zpow_add₀ hz0, add_neg_cancel, zpow_zero]
    have hGG := localGaussSum_mul_inv ψ hψ χ (Nat.one_le_iff_ne_zero.mpr hm) hϖ
    linear_combination (q ^ ((c : ℂ) / 2 - (m : ℂ)) * q ^ ((c : ℂ) / 2 - (m : ℂ)) *
      q ^ (-(c - (m : ℤ)))) * (z ^ (c - (m : ℤ)) * z ^ (-(c - (m : ℤ)))) * hGG +
      (q ^ ((c : ℂ) / 2 - (m : ℂ)) * q ^ ((c : ℂ) / 2 - (m : ℂ)) * q ^ (-(c - (m : ℤ))) *
        q ^ m * (χ (-1) : ℂ)) * hzc + (χ (-1) : ℂ) * hq_exp

/-- Functional equation on the critical strip $0 < \mathrm{Re}(s) < 1$ for unitary $\chi$. -/
theorem localRhoNonarch_twist_mul_dual (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ x : Kˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    localRhoNonarch ψ hψ (twistNonarchChar χ s) *
        localRhoNonarch ψ hψ (dualNonarchChar (twistNonarchChar χ s)) = ((χ (-1) : ℂˣ) : ℂ) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have hnt : ‖(twistNonarchChar χ s ϖ : ℂ)‖ = (Nat.card 𝓀[K] : ℝ) ^ (-s.re) := by
    rw [twistNonarchChar_apply, Units.val_mul, norm_mul, hχ ϖ, one_mul,
      coe_nonarchNormCpow_of_isUniformizer s hϖ, norm_natCast_cpow_of_pos Nat.card_pos, neg_re]
  have hval := localRhoNonarch_mul_dual ψ hψ (twistNonarchChar χ s) hϖ
    (fun _ h1 ↦ by
      have hn := congrArg norm h1; rw [hnt, norm_one] at hn
      linarith [Real.rpow_lt_one_of_one_lt_of_neg (residueCard_one_lt (K := K))
        (neg_lt_zero.mpr hs0)])
    (fun _ h2 ↦ by
      have hn := congrArg norm h2; rw [hnt, norm_inv, norm_natCast] at hn
      have hgt : (Nat.card 𝓀[K] : ℝ)⁻¹ < (Nat.card 𝓀[K] : ℝ) ^ (-s.re) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_lt_rpow_of_exponent_lt (residueCard_one_lt (K := K)) (by linarith)
      linarith)
  rwa [twistNonarchChar_apply,
    nonarchNormCpow_apply_of_mem_unitFiltration_zero s neg_one_mem_U0, mul_one] at hval

/-- **Conjugation law:** $\overline{\rho(\chi, \psi)} = \chi(-1)\,\rho(\bar{\chi}, \psi)$. -/
theorem star_localRhoNonarch (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) (χ : Kˣ →ₜ* ℂˣ) :
    star (localRhoNonarch ψ hψ χ) =
      ((χ (-1) : ℂˣ) : ℂ) * localRhoNonarch ψ hψ (conjNonarchChar χ) := by
  set ϖ := chosenUniformizer K
  have hϖ : IsUniformizer K ϖ := Classical.choose_spec (exists_isUniformizer K)
  have hq_real (r : ℝ) : star ((Nat.card 𝓀[K] : ℂ) ^ (r : ℂ)) = (Nat.card 𝓀[K] : ℂ) ^ (r : ℂ) := by
    rw [← ofReal_natCast, ← ofReal_cpow (residueCard_pos (K := K)).le, RCLike.star_def, conj_ofReal]
  rw [localRhoNonarch_eq_of_isUniformizer ψ hψ χ hϖ,
    localRhoNonarch_eq_of_isUniformizer ψ hψ (conjNonarchChar χ) hϖ, localCharConductor_conj]
  split_ifs with hm
  · rw [show (χ (-1) : ℂ) = 1 by
      rw [apply_eq_one_of_mem_unitFiltration_conductor χ (hm ▸ neg_one_mem_U0), Units.val_one],
      one_mul, star_mul', star_mul', star_div₀, star_sub, star_sub, star_one, star_mul',
      star_inv₀, star_inv₀, star_zpow₀,
      show star ((Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor hψ : ℂ) / 2)) = _ by
        simpa using hq_real ((addCharConductor hψ : ℝ) / 2),
      coe_conjNonarchChar_apply, RCLike.star_def, conj_natCast]
  · rw [star_mul', star_mul',
      show star ((Nat.card 𝓀[K] : ℂ) ^
          ((addCharConductor hψ : ℂ) / 2 - (localCharConductor χ : ℂ))) = _ by
        simpa using hq_real ((addCharConductor hψ : ℝ) / 2 - (localCharConductor χ : ℝ)),
      star_zpow₀, star_localGaussSum ψ hψ χ ϖ, coe_conjNonarchChar_apply]; ring

/-- **Critical-line unitarity:** $\lVert \rho(\chi_{1/2 + it}, \psi) \rVert = 1$ for unitary
$\chi$. -/
theorem norm_localRhoNonarch_half_add_mul_I (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ x : Kˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1) (t : ℝ) :
    ‖localRhoNonarch ψ hψ (twistNonarchChar χ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ = 1 := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hdual_eq_conj : dualNonarchChar (twistNonarchChar χ s) =
      conjNonarchChar (twistNonarchChar χ s) := by
    ext x; have hx_pos := normAbs_pos x; set r : ℝ := (normalizedAbsoluteValue K (x : K) : ℝ)
    have hconj_χ : star (χ x : ℂ) = (χ x : ℂ)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [RCLike.star_def, conj_mul', hχ x]; simp)
    have hconj_s : star ((r : ℂ) ^ s) = (r : ℂ) ^ (1 - s) := by
      rw [show (1 : ℂ) - s = star s by
        simp only [s, RCLike.star_def, map_add, map_div₀, map_one, map_ofNat, map_mul,
          conj_ofReal, conj_I]; ring, RCLike.star_def]
      have h := cpow_conj (r : ℂ) s (by
        rw [arg_ofReal_of_nonneg hx_pos.le]; exact Real.pi_ne_zero.symm)
      rw [conj_ofReal] at h; exact h.symm
    have hsplit : (r : ℂ) ^ (1 : ℂ) * ((r : ℂ) ^ s)⁻¹ = (r : ℂ) ^ (1 - s) := by
      rw [sub_eq_add_neg, cpow_add (1 : ℂ) (-s) (ofReal_ne_zero.mpr hx_pos.ne'), cpow_neg]
    change (dualNonarchChar (twistNonarchChar χ s) x : ℂ) = _
    rw [dualNonarchChar_apply, coe_conjNonarchChar_apply, twistNonarchChar_apply, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mul, coe_nonarchNormCpow_apply, coe_nonarchNormCpow_apply,
      star_mul', mul_inv, hconj_χ, hconj_s]
    linear_combination (χ x : ℂ)⁻¹ * hsplit
  have hs0 : 0 < s.re := by simp [s]
  have hs1 : s.re < 1 := by simp [s]; norm_num
  have hfe := localRhoNonarch_twist_mul_dual ψ hψ χ hχ hs0 hs1; rw [hdual_eq_conj] at hfe
  have hmul_star : localRhoNonarch ψ hψ (twistNonarchChar χ s) *
      star (localRhoNonarch ψ hψ (twistNonarchChar χ s)) = 1 := by
    rw [star_localRhoNonarch, twistNonarchChar_apply,
      nonarchNormCpow_apply_of_mem_unitFiltration_zero s neg_one_mem_U0, mul_one,
      mul_left_comm, hfe, ← Units.val_mul, ← map_mul]; simp
  have hsq : ‖localRhoNonarch ψ hψ (twistNonarchChar χ s)‖ ^ 2 = 1 := ofReal_injective (by
    rw [ofReal_pow, ← mul_conj', ← RCLike.star_def, hmul_star, ofReal_one])
  nlinarith [norm_nonneg (localRhoNonarch ψ hψ (twistNonarchChar χ s))]

private lemma localRhoNonarch_twist_eq (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (s : ℂ) :
    localRhoNonarch ψ hψ (twistNonarchChar χ s) =
      if localCharConductor χ = 0 then
        (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor hψ : ℂ) / 2) *
          ((χ ϖ : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (addCharConductor hψ) *
          ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹ * ((χ ϖ : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹) /
            (1 - (χ ϖ : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (-s)))
      else
        (Nat.card 𝓀[K] : ℂ) ^ ((addCharConductor hψ : ℂ) / 2 - (localCharConductor χ : ℂ)) *
          ((χ ϖ : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^
            (addCharConductor hψ - (localCharConductor χ : ℤ)) * localGaussSum ψ hψ χ ϖ := by
  rw [localRhoNonarch_eq_of_isUniformizer ψ hψ (twistNonarchChar χ s) hϖ,
    localCharConductor_twist, localGaussSum_twist, twistNonarchChar_apply, Units.val_mul,
    coe_nonarchNormCpow_of_isUniformizer s hϖ]

/-- **Holomorphy on $\mathrm{Re}(s) > 0$** for unitary $\chi$. -/
theorem analyticOnNhd_localRhoNonarch_twist (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ)
    (χ : Kˣ →ₜ* ℂˣ) (hχ : ∀ x : Kˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
      {s : ℂ | 0 < s.re} := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  rw [analyticOnNhd_iff_differentiableOn (isOpen_lt continuous_const continuous_re)]
  set qC : ℂ := (Nat.card 𝓀[K] : ℂ); have hq0 : qC ≠ 0 := residueCard_ne_zero_complex
  let g : ℂ → ℂ := fun s ↦ (χ ϖ : ℂ) * qC ^ (-s)
  have hgd : Differentiable ℂ g := (differentiable_const _).mul fun s ↦
    (HasDerivAt.const_cpow (hasDerivAt_id s).neg (Or.inl hq0)).differentiableAt
  have hgn (s : ℂ) : g s ≠ 0 :=
    mul_ne_zero (χ ϖ).ne_zero (fun h0 ↦ hq0 ((cpow_eq_zero_iff _ _).mp h0).1)
  have hzd (n : ℤ) : Differentiable ℂ (fun s ↦ (g s) ^ n) := fun s ↦ (hgd s).zpow (Or.inl (hgn s))
  by_cases hm : localCharConductor χ = 0
  · refine DifferentiableOn.congr (f := fun s ↦ qC ^ ((addCharConductor hψ : ℂ) / 2) *
        (g s) ^ (addCharConductor hψ) * ((1 - qC⁻¹ * (g s)⁻¹) / (1 - g s))) ?_
      (fun s _ ↦ by rw [localRhoNonarch_twist_eq ψ hψ χ hϖ s, ite_eq_left hm])
    refine ((differentiableOn_const _).mul (hzd _).differentiableOn).mul
      (DifferentiableOn.div ((differentiableOn_const _).sub ((differentiableOn_const _).mul
          (fun s _ ↦ (hgd s).differentiableWithinAt.inv (hgn s))))
        ((differentiableOn_const _).sub hgd.differentiableOn) fun s hs ↦ sub_ne_zero.mpr fun h1 ↦ by
          have hn := congrArg norm h1
          rw [norm_one, norm_mul, hχ ϖ, one_mul, norm_natCast_cpow_of_pos Nat.card_pos, neg_re]
            at hn
          linarith [Real.rpow_lt_one_of_one_lt_of_neg (residueCard_one_lt (K := K))
            (neg_lt_zero.mpr hs)])
  · refine DifferentiableOn.congr (f := fun s ↦
        qC ^ ((addCharConductor hψ : ℂ) / 2 - (localCharConductor χ : ℂ)) *
          (g s) ^ (addCharConductor hψ - (localCharConductor χ : ℤ)) * localGaussSum ψ hψ χ ϖ)
      (((differentiableOn_const _).mul (hzd _).differentiableOn).mul (differentiableOn_const _))
      (fun s _ ↦ by rw [localRhoNonarch_twist_eq ψ hψ χ hϖ s, ite_eq_right hm])

private lemma cpow_add_period_mul_I (s : ℂ) (n : ℤ) :
    (Nat.card 𝓀[K] : ℂ) ^ (-(s + (((n : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[K])) : ℝ) : ℂ)
      * I)) = (Nat.card 𝓀[K] : ℂ) ^ (-s) := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := residueCard_ne_zero_complex
  rw [neg_add, cpow_add _ _ hq0]
  suffices (Nat.card 𝓀[K] : ℂ) ^ (-((((n : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[K])) : ℝ) : ℂ)
      * I)) = 1 by rw [this, mul_one]
  rw [cpow_def_of_ne_zero hq0, ← ofReal_natCast, ← ofReal_log (residueCard_pos (K := K)).le]
  have hc : Real.log (Nat.card 𝓀[K]) * ((n : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[K]))) =
      (n : ℝ) * (2 * Real.pi) := by field_simp [(Real.log_pos residueCard_one_lt).ne']
  rw [show (Real.log (Nat.card 𝓀[K]) : ℂ) *
      (-((((n : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[K])) : ℝ) : ℂ) * I)) =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by
    rw [show (Real.log (Nat.card 𝓀[K]) : ℂ) *
        (-((((n : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[K])) : ℝ) : ℂ) * I)) =
        -(((Real.log (Nat.card 𝓀[K]) *
          ((n : ℝ) * (2 * Real.pi / Real.log (Nat.card 𝓀[K]))) : ℝ) : ℂ) * I) by push_cast; ring,
      hc]; push_cast; ring, exp_int_mul_two_pi_mul_I]

private lemma exists_period_rem (ψ : AddChar K ℂ) (hψ : IsSmoothUnitaryAddChar ψ) (χ : Kˣ →ₜ* ℂˣ)
    (k : ℕ) (σ τ : ℝ) :
    ∃ r ∈ Icc 0 (2 * Real.pi / Real.log (Nat.card 𝓀[K])),
      iteratedDeriv k (fun s : ℂ ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
        ((σ : ℂ) + (τ : ℂ) * I) =
      iteratedDeriv k (fun s : ℂ ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
        ((σ : ℂ) + (r : ℂ) * I) := by
  set T : ℝ := 2 * Real.pi / Real.log (Nat.card 𝓀[K])
  have hT_pos : 0 < T := div_pos (by positivity) (Real.log_pos residueCard_one_lt)
  set n : ℤ := Int.floor (τ / T); set r : ℝ := τ - (n : ℝ) * T
  refine ⟨r, ⟨by have := mul_le_mul_of_nonneg_right (Int.floor_le (τ / T)) hT_pos.le
                 rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith,
              by have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (τ / T)) hT_pos
                 rw [div_mul_cancel₀ _ hT_pos.ne'] at this; linarith⟩, ?_⟩
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have h1 := congrFun (iteratedDeriv_comp_add_const k
    (fun s : ℂ ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s)) (((n : ℝ) * T : ℝ) * I))
    ((σ : ℂ) + (r : ℂ) * I)
  rw [show (fun x : ℂ ↦ localRhoNonarch ψ hψ (twistNonarchChar χ (x + ((n : ℝ) * T : ℝ) * I))) =
      (fun x ↦ localRhoNonarch ψ hψ (twistNonarchChar χ x)) from funext fun x ↦ by
    simp only [localRhoNonarch_twist_eq ψ hψ χ hϖ, T, cpow_add_period_mul_I]] at h1
  rw [show (σ : ℂ) + (τ : ℂ) * I = ((σ : ℂ) + (r : ℂ) * I) + ((n : ℝ) * T : ℝ) * I by
    rw [(by ring : τ = r + (n : ℝ) * T)]; push_cast; ring]; exact h1.symm

/-- **Uniform vertical-line bound on all iterated derivatives** for unitary $\chi$, $\sigma > 0$. -/
theorem exists_iteratedDeriv_localRhoNonarch_twist_bound (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ x : Kˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ,
      ‖iteratedDeriv k (fun s : ℂ ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
        ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C := by
  set T : ℝ := 2 * Real.pi / Real.log (Nat.card 𝓀[K])
  have hT_pos : 0 < T := div_pos (by positivity) (Real.log_pos residueCard_one_lt)
  have han : AnalyticOnNhd ℂ (iteratedDeriv k fun s ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
      {s : ℂ | 0 < s.re} := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_localRhoNonarch_twist ψ hψ χ hχ).iterated_deriv k
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT_pos.le⟩
    (ContinuousOn.norm (han.continuousOn.comp
      (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I)
      (by fun_prop : Continuous _).continuousOn (fun t _ ↦ by simpa using hσ)))
  refine ⟨‖iteratedDeriv k (fun s ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
      ((σ : ℂ) + (t₀ : ℂ) * I)‖ + 1, by positivity, fun τ ↦ ?_⟩
  obtain ⟨r, hr, heq⟩ := exists_period_rem ψ hψ χ k σ τ
  have hle : ‖iteratedDeriv k (fun s ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
      ((σ : ℂ) + (r : ℂ) * I)‖ ≤
      ‖iteratedDeriv k (fun s ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
        ((σ : ℂ) + (t₀ : ℂ) * I)‖ := ht₀ hr
  rw [heq]; linarith

/-- Logarithmic-growth vertical-line derivative bound for `2 ≤ |τ|`. -/
theorem exists_iteratedDeriv_localRhoNonarch_twist_log_bound (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ x : Kˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    ∃ C > 0, ∀ τ : ℝ, 2 ≤ |τ| →
      ‖iteratedDeriv k (fun s : ℂ ↦ localRhoNonarch ψ hψ (twistNonarchChar χ s))
        ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C * (Real.log |τ|) ^ k := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_iteratedDeriv_localRhoNonarch_twist_bound ψ hψ χ hχ hσ k
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₀ / (Real.log 2) ^ k, div_pos hC₀ (pow_pos hlog2 k), fun τ hτ ↦ (hbd τ).trans ?_⟩
  exact (div_mul_cancel₀ C₀ (pow_ne_zero k hlog2.ne')).symm.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog2.le (Real.log_le_log two_pos hτ) k)
      (div_pos hC₀ (pow_pos hlog2 k)).le)

/-- **Uniform vertical-line lower bound** for unitary $\chi$ and $0 < \sigma$, $\sigma \ne 1$. -/
theorem exists_lower_bound_localRhoNonarch_twist (ψ : AddChar K ℂ)
    (hψ : IsSmoothUnitaryAddChar ψ) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ x : Kˣ, ‖((χ x : ℂˣ) : ℂ)‖ = 1) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    ∃ c > 0, ∀ τ : ℝ,
      c ≤ ‖localRhoNonarch ψ hψ (twistNonarchChar χ ((σ : ℂ) + (τ : ℂ) * I))‖ := by
  set T : ℝ := 2 * Real.pi / Real.log (Nat.card 𝓀[K])
  have hT_pos : 0 < T := div_pos (by positivity) (Real.log_pos residueCard_one_lt)
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have hnz (t : ℝ) : localRhoNonarch ψ hψ (twistNonarchChar χ ((σ : ℂ) + (t : ℂ) * I)) ≠ 0 := by
    set q : ℝ := (Nat.card 𝓀[K] : ℝ); have hq_pos : 0 < q := residueCard_pos
    have hq1 : 1 < q := residueCard_one_lt
    have hzn : ‖(χ ϖ : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ = q ^ (-σ) := by
      simp [hχ ϖ, norm_natCast_cpow_of_pos Nat.card_pos, q]
    have hpn (w : ℂ) : (Nat.card 𝓀[K] : ℂ) ^ w ≠ 0 :=
      fun h0 ↦ residueCard_ne_zero_complex ((cpow_eq_zero_iff _ _).mp h0).1
    have hzn0 := mul_ne_zero (χ ϖ).ne_zero (hpn (-((σ : ℂ) + (t : ℂ) * I)))
    rw [localRhoNonarch_twist_eq ψ hψ χ hϖ]; split_ifs with hm
    · refine mul_ne_zero (mul_ne_zero (hpn _) (zpow_ne_zero _ hzn0)) (div_ne_zero ?_ ?_)
      · refine sub_ne_zero.mpr fun h1 ↦ hσ1 ?_
        have hn := congrArg norm h1.symm
        rw [norm_one, norm_mul, norm_inv, norm_natCast, norm_inv, hzn, ← Real.rpow_neg_one,
          ← Real.rpow_neg hq_pos.le, neg_neg, ← Real.rpow_add hq_pos] at hn
        have hlog := congrArg Real.log hn; rw [Real.log_rpow hq_pos, Real.log_one] at hlog
        linarith [(mul_eq_zero.mp hlog).resolve_right (Real.log_pos hq1).ne']
      · refine sub_ne_zero.mpr fun h1 ↦ ?_
        have hn := congrArg norm h1; rw [norm_one, hzn] at hn
        linarith [Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hσ)]
    · refine mul_ne_zero (mul_ne_zero (hpn _) (zpow_ne_zero _ hzn0)) fun hG ↦ ?_
      have hsq := norm_localGaussSum_sq ψ hψ χ (Nat.one_le_iff_ne_zero.mpr hm) hϖ
      rw [hG, norm_zero, zero_pow two_ne_zero] at hsq; exact (pow_pos hq_pos _).ne hsq
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT_pos.le⟩
    (ContinuousOn.norm ((analyticOnNhd_localRhoNonarch_twist ψ hψ χ hχ).continuousOn.comp
      (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I)
      (by fun_prop : Continuous _).continuousOn (fun t _ ↦ by simpa using hσ)))
  refine ⟨‖localRhoNonarch ψ hψ (twistNonarchChar χ ((σ : ℂ) + (t₀ : ℂ) * I))‖,
    norm_pos_iff.mpr (hnz t₀), fun τ ↦ ?_⟩
  obtain ⟨r, hr, heq⟩ := exists_period_rem ψ hψ χ 0 σ τ
  simp only [iteratedDeriv_zero] at heq; rw [heq]; exact ht₀ hr
end GaussSumAndLocalRho

/-! ### Part 3: Canonical Tate Additive Character on Finite-Place Completions -/
section CanonicalLocalAddChar
open IsDedekindDomain

private lemma valued_algebraMap_rat (v₀ : HeightOneSpectrum (𝓞 ℚ)) (r : ℚ) :
    Valued.v (algebraMap ℚ (v₀.adicCompletion ℚ) r) = v₀.valuation ℚ r := by
  let f : ℚ →+* v₀.adicCompletion ℚ :=
    { toFun := fun q ↦ HeightOneSpectrum.adicCompletion.ofCompletion
        ↑(WithVal.toVal (v₀.valuation ℚ) q)
      map_one' := HeightOneSpectrum.adicCompletion.coe_one ℚ v₀
      map_mul' := HeightOneSpectrum.adicCompletion.coe_mul ℚ v₀
      map_zero' := HeightOneSpectrum.adicCompletion.coe_zero ℚ v₀
      map_add' := HeightOneSpectrum.adicCompletion.coe_add ℚ v₀ }
  rw [congrArg (· r) (Subsingleton.elim (algebraMap ℚ (v₀.adicCompletion ℚ)) f)]
  exact HeightOneSpectrum.adicCompletion.valued_coe ℚ v₀ r

private lemma mem_O_rat_iff (v₀ : HeightOneSpectrum (𝓞 ℚ)) (r : ℚ) :
    algebraMap ℚ (v₀.adicCompletion ℚ) r ∈ 𝒪[v₀.adicCompletion ℚ] ↔ v₀.valuation ℚ r ≤ 1 := by
  rw [HeightOneSpectrum.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
    HeightOneSpectrum.mem_adicCompletionIntegers, valued_algebraMap_rat]

private lemma exists_rat_principal_part (v₀ : HeightOneSpectrum (𝓞 ℚ)) (x : v₀.adicCompletion ℚ) :
    ∃ (a : ℤ) (n : ℕ), x - algebraMap ℚ (v₀.adicCompletion ℚ)
      ((a : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ n) ∈ 𝒪[v₀.adicCompletion ℚ] := by
  set p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v₀
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨r, ⟨y, hy, hry⟩⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := ℚ) v₀).exists_mem_open
    ((Valuation.isOpen_integer (v := ValuativeRel.valuation (v₀.adicCompletion ℚ))).vadd x)
    ⟨x, 0, zero_mem _, by simp⟩
  set n : ℕ := r.den.factorization p; set m : ℕ := ordCompl[p] r.den
  have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp r.den_nz
  let u : ℤ := Nat.gcdA (p ^ n) m; let w : ℤ := Nat.gcdB (p ^ n) m
  have hbez : (1 : ℤ) = (p ^ n : ℕ) * u + m * w := by
    have h := Nat.gcd_eq_gcd_ab (p ^ n) m; rw [(hcop.pow_left n).gcd_eq_one] at h; exact_mod_cast h
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ordCompl_pos p r.den_nz).ne'
  refine ⟨r.num * w, n, ?_⟩
  have hr_diff : r - ((r.num * w : ℤ) : ℚ) / (p : ℚ) ^ n = ((r.num * u : ℤ) : ℚ) / (m : ℚ) := by
    have hden : (r.den : ℚ) = (p : ℚ) ^ n * (m : ℚ) := by
      exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self r.den p).symm
    have hbq : (1 : ℚ) = (p : ℚ) ^ n * (u : ℚ) + (m : ℚ) * (w : ℚ) := by exact_mod_cast hbez
    have hr_eq : r = (r.num : ℚ) / ((p : ℚ) ^ n * (m : ℚ)) := by rw [← hden, Rat.num_div_den]
    conv_lhs =>
      enter [1]
      rw [hr_eq]
    push_cast; field_simp [pow_ne_zero n hp0, hm0]; linear_combination (r.num : ℚ) * hbq
  have hm_val : v₀.valuation ℚ (m : ℚ) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), v₀.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff,
      Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
      Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact hp.coprime_iff_not_dvd.mp hcop
  have hdiff_mem : algebraMap ℚ (v₀.adicCompletion ℚ) (r - ((r.num * w : ℤ) : ℚ) / (p : ℚ) ^ n) ∈
      𝒪[v₀.adicCompletion ℚ] := by
    rw [mem_O_rat_iff, hr_diff, map_div₀, hm_val, div_one, ← map_intCast (algebraMap (𝓞 ℚ) ℚ),
      v₀.valuation_of_algebraMap]; exact v₀.intValuation_le_one _
  have hxr : x - algebraMap ℚ (v₀.adicCompletion ℚ) r ∈ 𝒪[v₀.adicCompletion ℚ] := by
    have hry' : x + y = algebraMap ℚ (v₀.adicCompletion ℚ) r := by simpa [vadd_eq_add] using hry
    rw [show x - algebraMap ℚ (v₀.adicCompletion ℚ) r = -y by linear_combination hry']
    exact neg_mem hy
  convert add_mem hxr hdiff_mem using 1; rw [map_sub]; ring

private lemma rat_principal_part_exp_wd (v₀ : HeightOneSpectrum (𝓞 ℚ))
    {x : v₀.adicCompletion ℚ} {a₁ a₂ : ℤ} {n₁ n₂ : ℕ}
    (h₁ : x - algebraMap ℚ (v₀.adicCompletion ℚ)
      ((a₁ : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ n₁) ∈ 𝒪[v₀.adicCompletion ℚ])
    (h₂ : x - algebraMap ℚ (v₀.adicCompletion ℚ)
      ((a₂ : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ n₂) ∈ 𝒪[v₀.adicCompletion ℚ]) :
    exp (2 * Real.pi * I *
        (((a₁ : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ n₁ : ℚ) : ℂ)) =
      exp (2 * Real.pi * I *
        (((a₂ : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ n₂ : ℚ) : ℂ)) := by
  set p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
  have hp0 : (p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.prime_natGenerator v₀).ne_zero
  set k : ℕ := max n₁ n₂; set d : ℤ := a₂ * (p : ℤ) ^ (k - n₂) - a₁ * (p : ℤ) ^ (k - n₁)
  have hdiff_q : ((a₂ : ℚ) / (p : ℚ) ^ n₂) - ((a₁ : ℚ) / (p : ℚ) ^ n₁) = (d : ℚ) / (p : ℚ) ^ k := by
    field_simp [pow_ne_zero n₁ hp0, pow_ne_zero n₂ hp0, pow_ne_zero k hp0]
    simp only [d, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have h1 : (p : ℚ) ^ n₁ * (p : ℚ) ^ (k - n₁) = (p : ℚ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
    have h2 : (p : ℚ) ^ n₂ * (p : ℚ) ^ (k - n₂) = (p : ℚ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
    linear_combination (a₂ : ℚ) * (p : ℚ) ^ n₁ * h2.symm - (a₁ : ℚ) * (p : ℚ) ^ n₂ * h1.symm
  have hmem : algebraMap ℚ (v₀.adicCompletion ℚ) ((d : ℚ) / (p : ℚ) ^ k) ∈
      𝒪[v₀.adicCompletion ℚ] := by rw [← hdiff_q, map_sub]; convert sub_mem h₁ h₂ using 1; ring
  rw [mem_O_rat_iff, map_div₀, map_pow, Rat.HeightOneSpectrum.valuation_natGenerator] at hmem
  have hval_d : v₀.intValuation (d : 𝓞 ℚ) ≤ WithZero.exp (-(k : ℤ)) := by
    have h1 := (div_le_one₀ (pow_pos (zero_lt_iff.mpr WithZero.exp_ne_zero) k)).mp hmem
    rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ), v₀.valuation_of_algebraMap] at h1
    rwa [← WithZero.exp_nsmul, smul_neg, nsmul_one] at h1
  rcases (Rat.HeightOneSpectrum.intValuation_intCast_le_exp_neg_iff v₀).mp hval_d with ⟨q, hq⟩
  have hc : ((((a₂ : ℚ) / (p : ℚ) ^ n₂ : ℚ) : ℂ) - (((a₁ : ℚ) / (p : ℚ) ^ n₁ : ℚ) : ℂ)) =
      (q : ℂ) := by
    rw [← Rat.cast_sub]; exact_mod_cast (by
      rw [hdiff_q, hq]; push_cast; exact mul_div_cancel_left₀ _ (pow_ne_zero k hp0) :
      ((a₂ : ℚ) / (p : ℚ) ^ n₂) - ((a₁ : ℚ) / (p : ℚ) ^ n₁) = (q : ℚ))
  refine (eq_of_mul_inv_eq_one ?_).symm
  rw [← exp_neg, ← exp_add, show 2 * Real.pi * I * (((a₂ : ℚ) / (p : ℚ) ^ n₂ : ℚ) : ℂ) +
      -(2 * Real.pi * I * (((a₁ : ℚ) / (p : ℚ) ^ n₁ : ℚ) : ℂ)) = (q : ℂ) * (2 * Real.pi * I) by
      linear_combination (2 * Real.pi * I) * hc, exp_int_mul_two_pi_mul_I]

/-- The canonical Tate additive character $\psi_{v_0} : \mathbb{Q}_{v_0} \to \mathbb{C}^\times$. -/
noncomputable def ratLocalAddChar (v₀ : HeightOneSpectrum (𝓞 ℚ)) :
    AddChar (v₀.adicCompletion ℚ) ℂ :=
  AddChar.toMonoidHomEquiv.symm
    { toFun := fun x ↦
        let h := exists_rat_principal_part v₀ x.toAdd
        let a : ℤ := Classical.choose h; let n : ℕ := Classical.choose (Classical.choose_spec h)
        exp (2 * Real.pi * I *
          (((a : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ n : ℚ) : ℂ))
      map_one' := by
        change exp _ = 1; have h := exists_rat_principal_part v₀ 0
        rw [rat_principal_part_exp_wd v₀ (Classical.choose_spec (Classical.choose_spec h))
          (by simp [zero_mem] : (0 : v₀.adicCompletion ℚ) - algebraMap ℚ (v₀.adicCompletion ℚ)
            (((0 : ℤ) : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ (0 : ℕ)) ∈ _)]; simp
      map_mul' := fun x y ↦ by
        have hx := exists_rat_principal_part v₀ x.toAdd
        have hy := exists_rat_principal_part v₀ y.toAdd
        have hxy := exists_rat_principal_part v₀ (x * y).toAdd
        set a₁ := Classical.choose hx; set n₁ := Classical.choose (Classical.choose_spec hx)
        set a₂ := Classical.choose hy; set n₂ := Classical.choose (Classical.choose_spec hy)
        set p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
        have hp0 : (p : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.prime_natGenerator v₀).ne_zero
        have hq : ((a₁ * (p : ℤ) ^ n₂ + a₂ * (p : ℤ) ^ n₁ : ℤ) : ℚ) / (p : ℚ) ^ (n₁ + n₂) =
            ((a₁ : ℚ) / (p : ℚ) ^ n₁) + ((a₂ : ℚ) / (p : ℚ) ^ n₂) := by
          rw [pow_add]; field_simp [pow_ne_zero n₁ hp0, pow_ne_zero n₂ hp0]; push_cast; ring
        have hsm : (x * y).toAdd - algebraMap ℚ (v₀.adicCompletion ℚ)
            (((a₁ * (p : ℤ) ^ n₂ + a₂ * (p : ℤ) ^ n₁ : ℤ) : ℚ) / (p : ℚ) ^ (n₁ + n₂)) ∈
            𝒪[v₀.adicCompletion ℚ] := by
          rw [hq, toAdd_mul, map_add]
          convert add_mem (Classical.choose_spec (Classical.choose_spec hx))
            (Classical.choose_spec (Classical.choose_spec hy)) using 1; ring
        change exp _ = exp _ * exp _
        rw [rat_principal_part_exp_wd v₀ (Classical.choose_spec (Classical.choose_spec hxy)) hsm,
          ← exp_add]; congr 1; rw [hq, Rat.cast_add]; ring }

/-- Principal-part evaluation formula for `ratLocalAddChar v₀`. -/
theorem ratLocalAddChar_eq_exp_of_sub_mem (v₀ : HeightOneSpectrum (𝓞 ℚ))
    {x : v₀.adicCompletion ℚ} {a : ℤ} {n : ℕ}
    (hx : x - algebraMap ℚ (v₀.adicCompletion ℚ)
      ((a : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ n) ∈ 𝒪[v₀.adicCompletion ℚ]) :
    ratLocalAddChar v₀ x =
      exp (2 * Real.pi * I *
        (((a : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ) ^ n : ℚ) : ℂ)) :=
  rat_principal_part_exp_wd v₀
    (Classical.choose_spec (Classical.choose_spec (exists_rat_principal_part v₀ x))) hx

/-- `ratLocalAddChar v₀` is trivial on the valuation ring `𝒪[v₀.adicCompletion ℚ]`. -/
theorem ratLocalAddChar_apply_of_mem_integer (v₀ : HeightOneSpectrum (𝓞 ℚ))
    {x : v₀.adicCompletion ℚ} (hx : x ∈ 𝒪[v₀.adicCompletion ℚ]) : ratLocalAddChar v₀ x = 1 := by
  rw [ratLocalAddChar_eq_exp_of_sub_mem v₀ (a := 0) (n := 0) (by simpa using hx)]; simp

private lemma ratLocalAddChar_inv_prime_ne_one (v₀ : HeightOneSpectrum (𝓞 ℚ)) :
    ratLocalAddChar v₀
      (algebraMap ℚ (v₀.adicCompletion ℚ) ((1 : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ))) ≠
      1 := by
  set p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v₀
  rw [ratLocalAddChar_eq_exp_of_sub_mem v₀ (a := 1) (n := 1)
    (by simp only [p, Int.cast_one, pow_one, sub_self, zero_mem])]
  intro h1; rcases exp_eq_one_iff.mp h1 with ⟨k, hk⟩
  have hkeq : (k : ℂ) = (((1 : ℤ) : ℚ) / (p : ℚ) ^ (1 : ℕ) : ℚ) :=
    mul_right_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero] : (2 * Real.pi * I : ℂ) ≠ 0)
      (by linear_combination hk.symm)
  have hk_rat : (k : ℚ) = (1 : ℚ) / (p : ℚ) :=
    Rat.cast_injective (by simpa using hkeq : ((k : ℚ) : ℂ) = (((1 : ℚ) / (p : ℚ) : ℚ) : ℂ))
  have hk_int : k * (p : ℤ) = 1 := by
    exact_mod_cast (by rw [hk_rat, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)] :
      (k : ℚ) * (p : ℚ) = 1)
  exact (mt Nat.eq_one_of_dvd_one hp.ne_one)
    (Int.natCast_dvd_natCast.mp ⟨k, by linear_combination -hk_int⟩)

private lemma continuous_of_triv_O {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] (ψ : AddChar L ℂ)
    (htriv : ∀ u ∈ 𝒪[L], ψ u = 1) : Continuous ψ :=
  continuous_iff_continuousAt.mpr fun x ↦ (continuousAt_const (y := ψ x)).congr
    (Filter.eventually_of_mem (((Valuation.isOpen_integer (R := L)).vadd x).mem_nhds
      ⟨0, zero_mem _, by simp⟩) (by
        rintro y ⟨u, hu, rfl⟩; dsimp only
        rw [vadd_eq_add, AddChar.map_add_eq_mul, htriv u hu, mul_one]))

/-- `ratLocalAddChar v₀` is a smooth nontrivial unitary additive character. -/
theorem isSmoothUnitaryAddChar_ratLocalAddChar (v₀ : HeightOneSpectrum (𝓞 ℚ)) :
    IsSmoothUnitaryAddChar (ratLocalAddChar v₀) := by
  set p : ℕ := Rat.HeightOneSpectrum.natGenerator v₀
  refine ⟨continuous_of_triv_O _ (fun _ ↦ ratLocalAddChar_apply_of_mem_integer v₀), fun x ↦ ?_,
    ⟨algebraMap ℚ (v₀.adicCompletion ℚ) ((1 : ℚ) / (p : ℚ)), ratLocalAddChar_inv_prime_ne_one v₀⟩⟩
  obtain ⟨a, n, hx⟩ := exists_rat_principal_part v₀ x
  rw [ratLocalAddChar_eq_exp_of_sub_mem v₀ hx,
    show 2 * Real.pi * I * (((a : ℚ) / (p : ℚ) ^ n : ℚ) : ℂ) =
      (((2 * Real.pi * (((a : ℚ) / (p : ℚ) ^ n : ℚ) : ℝ) : ℝ) : ℂ) * I) by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- The canonical rational additive character `ratLocalAddChar v₀` has conductor $0$. -/
theorem addCharConductor_ratLocalAddChar (v₀ : HeightOneSpectrum (𝓞 ℚ)) :
    addCharConductor (isSmoothUnitaryAddChar_ratLocalAddChar v₀) = 0 := by
  symm
  refine eq_addCharConductor (isSmoothUnitaryAddChar_ratLocalAddChar v₀)
    (fun z hz ↦ ratLocalAddChar_apply_of_mem_integer v₀ (by rwa [valuationBall_zero] at hz))
    ⟨algebraMap ℚ (v₀.adicCompletion ℚ) ((1 : ℚ) / (Rat.HeightOneSpectrum.natGenerator v₀ : ℚ)),
      ?_, ratLocalAddChar_inv_prime_ne_one v₀⟩
  rw [mem_valuationBall_iff_inv_normalizedValuationWithZero_le,
    HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, inv_inv,
    valued_algebraMap_rat, map_div₀, map_one, Rat.HeightOneSpectrum.valuation_natGenerator]; simp

/-- The canonical Tate additive character on $F_v$, via $\mathrm{Tr}_{F_v / \mathbb{Q}_{v_0}}$. -/
noncomputable def canonicalLocalAddChar (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : AddChar (v.adicCompletion F) ℂ :=
  let v₀ : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  let : v.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
  (ratLocalAddChar v₀).compAddMonoidHom
    (Algebra.trace (v₀.adicCompletion ℚ) (v.adicCompletion F)).toAddMonoidHom

/-- Over `F = ℚ`, the trace map is the identity, so
`canonicalLocalAddChar ℚ v = ratLocalAddChar v`. -/
theorem canonicalLocalAddChar_rat_eq (v : HeightOneSpectrum (𝓞 ℚ)) :
    canonicalLocalAddChar ℚ v = ratLocalAddChar v := by
  ext x
  have htr : ∀ (v₀ : HeightOneSpectrum (𝓞 ℚ)) (hv₀ : v₀ = v) [v.asIdeal.LiesOver v₀.asIdeal],
      ratLocalAddChar v₀ (Algebra.trace (v₀.adicCompletion ℚ) (v.adicCompletion ℚ) x) =
        ratLocalAddChar v x := by
    rintro v₀ rfl _
    have hEq : HeightOneSpectrum.adicCompletionExtensionAlgebra ℚ ℚ v₀ v₀ =
        Algebra.id (v₀.adicCompletion ℚ) := by
      refine Algebra.algebra_ext _ _ fun r ↦ ?_
      have h1 : @algebraMap (v₀.adicCompletion ℚ) (v₀.adicCompletion ℚ) _ _
          (HeightOneSpectrum.adicCompletionExtensionAlgebra ℚ ℚ v₀ v₀) = RingHom.id _ := by
        rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        exact (v₀.eq_adicCompletionExtension_of_continuous ℚ ℚ v₀ (f := RingHom.id _)
          continuous_id fun q ↦ by simp).symm
      exact congrArg (fun f : v₀.adicCompletion ℚ →+* v₀.adicCompletion ℚ ↦ f r) h1
    have htr1 :
        @Algebra.trace (v₀.adicCompletion ℚ) (v₀.adicCompletion ℚ) _ _
          (HeightOneSpectrum.adicCompletionExtensionAlgebra ℚ ℚ v₀ v₀) x = x := by
      rw [hEq, Algebra.trace_self_apply]
    exact congrArg (ratLocalAddChar v₀) htr1
  let v₀ : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  have _ : v.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
  exact htr v₀ (HeightOneSpectrum.ext (Ideal.comap_id _))

/-- `canonicalLocalAddChar F v` is a smooth nontrivial unitary additive character on $F_v$. -/
theorem isSmoothUnitaryAddChar_canonicalLocalAddChar (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : IsSmoothUnitaryAddChar (canonicalLocalAddChar F v) := by
  set v₀ : HeightOneSpectrum (𝓞 ℚ) := v.under (𝓞 ℚ)
  have : v.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
  have hrat := isSmoothUnitaryAddChar_ratLocalAddChar v₀
  have : Module.Finite (v₀.adicCompletion ℚ) (v.adicCompletion F) :=
    finite_of_valuativeExtension (v₀.adicCompletion ℚ) (v.adicCompletion F)
  have : CharZero (v₀.adicCompletion ℚ) :=
    ⟨fun a b h ↦ Nat.cast_injective (R := ℚ) ((algebraMap ℚ (v₀.adicCompletion ℚ)).injective
      (by simpa only [map_natCast] using h))⟩
  have htriv : ∀ x ∈ 𝒪[v.adicCompletion F], canonicalLocalAddChar F v x = 1 := fun x hx ↦
    ratLocalAddChar_apply_of_mem_integer v₀ (by
      change Algebra.trace (v₀.adicCompletion ℚ) (v.adicCompletion F) x ∈ 𝒪[v₀.adicCompletion ℚ]
      rw [← coe_trace_integerRing (⟨x, hx⟩ : 𝒪[v.adicCompletion F])]
      exact Subtype.prop _)
  refine ⟨continuous_of_triv_O _ htriv, fun _ ↦ hrat.2.1 _, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hrat.2.2
  obtain ⟨y, hy⟩ := Algebra.trace_surjective (v₀.adicCompletion ℚ) (v.adicCompletion F) z₀
  exact ⟨y, by change ratLocalAddChar v₀ (Algebra.trace _ _ y) ≠ 1; rwa [hy]⟩
end CanonicalLocalAddChar

end NumberField.IdelicZeta
