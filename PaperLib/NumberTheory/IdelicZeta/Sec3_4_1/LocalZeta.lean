module

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Places.PowerClasses

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Local Nonarchimedean Tate Zeta Integrals and Modified Zeta Integrals

This module develops local multiplicative quasicharacters, local Tate zeta integrals, and
Euler-factor-modified local zeta integrals on a nonarchimedean local field $L$, together with
their specialization to the finite completions $K_v$ of a number field $K$.

For a continuous quasicharacter $c : L^\times \to \mathbb{C}^\times$, we define unramifiedness
(`TauCeti.IsUnramifiedLocalChar`), the real shift $\sigma(c)$ (`TauCeti.localCharShift`)
satisfying $\|c(u)\| = |u|_L^{\sigma(c)}$, and the norm-power character $u \mapsto |u|_L^s$
(`TauCeti.localNormPow`). For $f \in C_c^\infty(L)$, the local Tate zeta integral
$Z(f, c) = \int_{L^\times} f(u)\,c(u)\,d\mu_L^\times(u)$ (`TauCeti.localTateZeta`) converges
absolutely for $\sigma(c) > 0$, is holomorphic in $s$ on $\{\mathrm{Re}(s) > -\sigma(c)\}$ upon
twisting by $|\cdot|_L^s$, and evaluates to $(1 - c(\pi))^{-1}$ on $\mathbf{1}_{\mathcal{O}_L}$
when $c$ is unramified. The modified local zeta integral (`TauCeti.localModifiedZeta`) multiplies
$Z(f, c)$ by $1 - c(\pi)$ for unramified $c$ via the compactly supported difference integrand
$u \mapsto (f(u) - f(\pi^{-1} u))\,c(u)$ and agrees with $Z(f, c)$ for ramified $c$; it is
independent of the uniformizer $\pi$, entire in $s$ when $c$ is unramified, and equals $1$ on
$\mathbf{1}_{\mathcal{O}_L}$.

In `TauCeti.GlobalNumberFields`, these definitions and theorems specialize to the finite
completions $K_v$ of a number field $K$ (`localMulHaarAt`, `localTateZetaAt`,
`localModifiedZetaAt`) and the finite components of a Hecke character.

## Main declarations

* Local quasicharacters and norm powers: `TauCeti.IsUnramifiedLocalChar`,
  `TauCeti.localCharShift`, `TauCeti.norm_apply_eq_rpow_localCharShift`,
  `TauCeti.localCharShift_eq_of_norm_apply_eq_rpow`, `TauCeti.localNormPow`, and their
  compatibility lemmas.
* Local Tate and modified zeta integrals: `TauCeti.integral_shell_eq_zero_of_not_isUnramified`,
  `TauCeti.localTateZeta`, `TauCeti.localModifiedZeta`, `TauCeti.hasCompactSupport_sub_inv_mul`,
  `TauCeti.integrable_localTateZeta`, `TauCeti.localModifiedZeta_eq_one_sub_mul_localTateZeta`,
  `TauCeti.localTateZeta_indicator_integer`, `TauCeti.localModifiedZeta_indicator_integer`,
  `TauCeti.integral_norm_indicator_integer_mul_char`, `TauCeti.differentiableOn_localTateZeta`,
  `TauCeti.differentiableOn_localModifiedZeta`, and
  `TauCeti.differentiable_localModifiedZeta_of_isUnramified`.
* Number-field specialization: `TauCeti.GlobalNumberFields.localMulHaarAt`,
  `TauCeti.GlobalNumberFields.localTateZetaAt`, `TauCeti.GlobalNumberFields.localModifiedZetaAt`,
  `TauCeti.GlobalNumberFields.localCharShift_finiteComponent`,
  `TauCeti.GlobalNumberFields.finiteComponent_normPow_eq_localNormPow`,
  `TauCeti.GlobalNumberFields.isUnramifiedLocalChar_finiteComponent_iff`,
  `TauCeti.GlobalNumberFields.coe_adicCompletionIntegers_eq_valuationSubring`, and the
  corresponding evaluation, integrability, and holomorphy theorems at finite places.
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal NNRat NNReal Pointwise WithZero

namespace TauCeti

/-! ### Local Quasicharacters, Shifts, and Norm Powers -/

section SchwartzBound

variable {L : Type*} [TopologicalSpace L]

private lemma exists_norm_bound_of_mem_localSchwartz {f : L → ℂ} (hf : f ∈ localSchwartz L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : L, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left C 0)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right C 0

end SchwartzBound

section LocalChars

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- A continuous quasicharacter $c : L^\times \to \mathbb{C}^\times$ is *unramified* if it is
trivial on the depth-zero unit group $U_L^{(0)} = \mathcal{O}_L^\times$. -/
@[expose] def IsUnramifiedLocalChar (c : Lˣ →ₜ* ℂˣ) : Prop :=
  ∀ u ∈ unitFiltration L 0, c u = 1

/-- An unramified local quasicharacter takes the same value on any two uniformizers of $L$. -/
theorem isUnramifiedLocalChar_apply_uniformizer_eq {c : Lˣ →ₜ* ℂˣ}
    (hc : IsUnramifiedLocalChar c) {π₁ π₂ : Lˣ} (hπ₁ : IsUniformizer L π₁)
    (hπ₂ : IsUniformizer L π₂) : c π₁ = c π₂ := by
  have h1 : c (π₁ * π₂⁻¹) = 1 :=
    hc _ (mul_inv_mem_unitFiltration_zero ((isUniformizer_def π₁).mp hπ₁)
      ((isUniformizer_def π₂).mp hπ₂))
  rw [map_mul, map_inv] at h1
  exact eq_of_mul_inv_eq_one h1

private lemma normalizedAbsoluteValue_coe_real_pos (u : Lˣ) :
    (0 : ℝ) < (normalizedAbsoluteValue L (u : L) : ℝ) := by
  rw [normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast]
  exact zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _

private lemma normalizedAbsoluteValue_coe_real_eq_zpow (u : Lˣ) :
    (normalizedAbsoluteValue L (u : L) : ℝ) =
      (Nat.card 𝓀[L] : ℝ) ^ (-(normalizedValuation L u).toAdd : ℤ) := by
  rw [normalizedAbsoluteValue_coe, NNRat.cast_zpow, NNRat.cast_natCast]

private lemma norm_apply_eq_one_of_mem_unitFiltration_zero (c : Lˣ →ₜ* ℂˣ)
    {u : Lˣ} (hu : u ∈ unitFiltration L 0) : ‖(c u : ℂ)‖ = 1 := by
  have _ : CompactSpace (unitFiltration L 0) :=
    isCompact_iff_compactSpace.mp (isCompact_unitFiltration 0)
  exact (c.comp (ContinuousMonoidHom.subgroupSubtype
    (unitFiltration L 0))).norm_apply_eq_one_of_compactSpace ⟨u, hu⟩

private lemma exists_norm_apply_eq_rpow_local (c : Lˣ →ₜ* ℂˣ) :
    ∃ σ : ℝ, ∀ u : Lˣ, ‖(c u : ℂ)‖ = (normalizedAbsoluteValue L (u : L) : ℝ) ^ σ := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer L
  have hπv : normalizedValuation L π = .ofAdd 1 := (isUniformizer_def π).mp hπ
  have hq1 : (1 : ℝ) < (Nat.card 𝓀[L] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[L] : ℝ) := zero_lt_one.trans hq1
  have hlog_pos : 0 < Real.log (Nat.card 𝓀[L] : ℝ) := Real.log_pos hq1
  have hcπ_pos : 0 < ‖(c π : ℂ)‖ := norm_pos_iff.mpr (c π).ne_zero
  refine ⟨-Real.log ‖(c π : ℂ)‖ / Real.log (Nat.card 𝓀[L] : ℝ), fun u ↦ ?_⟩
  set n : ℤ := (normalizedValuation L u).toAdd
  have hv_mem : u * π ^ (-n) ∈ unitFiltration L 0 := mul_zpow_neg_mem_unitFiltration_zero hπv u
  have hu_eq : u = π ^ n * (u * π ^ (-n)) := by
    rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have hnorm_u : ‖(c u : ℂ)‖ = ‖(c π : ℂ)‖ ^ n := by
    conv_lhs => rw [hu_eq]
    rw [map_mul, map_zpow, Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow,
      norm_apply_eq_one_of_mem_unitFiltration_zero c hv_mem, mul_one]
  rw [hnorm_u, normalizedAbsoluteValue_coe_real_eq_zpow,
    Real.rpow_def_of_pos (zpow_pos hq_pos (-n)), Real.log_zpow, Int.cast_neg,
    ← Real.rpow_intCast ‖(c π : ℂ)‖ n, Real.rpow_def_of_pos hcπ_pos]
  congr 1; field_simp [hlog_pos.ne']

/-- The real shift $\sigma(c) \in \mathbb{R}$ of a continuous local quasicharacter
$c : L^\times \to \mathbb{C}^\times$, uniquely characterized by
$\|c(u)\| = |u|_L^{\sigma(c)}$ for all $u \in L^\times$. -/
def localCharShift (c : Lˣ →ₜ* ℂˣ) : ℝ :=
  (exists_norm_apply_eq_rpow_local c).choose

/-- The absolute value of a local quasicharacter is the `localCharShift`-th power of the normalized
absolute value of $L$. -/
theorem norm_apply_eq_rpow_localCharShift (c : Lˣ →ₜ* ℂˣ) (u : Lˣ) :
    ‖(c u : ℂ)‖ = (normalizedAbsoluteValue L u : ℝ) ^ localCharShift c :=
  (exists_norm_apply_eq_rpow_local c).choose_spec u

/-- Uniqueness of `localCharShift`: if $\|c(u)\| = |u|_L^\sigma$ for all $u \in L^\times$, then
`localCharShift c = σ`. -/
theorem localCharShift_eq_of_norm_apply_eq_rpow {c : Lˣ →ₜ* ℂˣ} {σ : ℝ}
    (h : ∀ u : Lˣ, ‖(c u : ℂ)‖ = (normalizedAbsoluteValue L u : ℝ) ^ σ) :
    localCharShift c = σ := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer L
  have hπv : normalizedValuation L π = .ofAdd 1 := (isUniformizer_def π).mp hπ
  have hq1 : (1 : ℝ) < (Nat.card 𝓀[L] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])
  have habs : (normalizedAbsoluteValue L ((π⁻¹ : Lˣ) : L) : ℝ) = (Nat.card 𝓀[L] : ℝ) := by
    rw [normalizedAbsoluteValue_coe_real_eq_zpow, map_inv, toAdd_inv, hπv, toAdd_ofAdd, neg_neg,
      zpow_one]
  have heq := (norm_apply_eq_rpow_localCharShift c π⁻¹).symm.trans (h π⁻¹)
  rwa [habs, Real.rpow_right_inj (zero_lt_one.trans hq1) hq1.ne'] at heq

/-- The trivial local quasicharacter has shift $0$. -/
@[simp]
theorem localCharShift_one : localCharShift (1 : Lˣ →ₜ* ℂˣ) = 0 :=
  localCharShift_eq_of_norm_apply_eq_rpow fun _ ↦ by simp

/-- Shifts add under multiplication of local quasicharacters. -/
@[simp]
theorem localCharShift_mul (c₁ c₂ : Lˣ →ₜ* ℂˣ) :
    localCharShift (c₁ * c₂) = localCharShift c₁ + localCharShift c₂ :=
  localCharShift_eq_of_norm_apply_eq_rpow fun u ↦ by
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul, norm_apply_eq_rpow_localCharShift,
      norm_apply_eq_rpow_localCharShift, ← Real.rpow_add (normalizedAbsoluteValue_coe_real_pos u)]

variable (L) in
private def absUnitsHom : Lˣ →* ℝ≥0ˣ where
  toFun u := Units.mk0 (normalizedAbsoluteValue L (u : L) : ℝ≥0) <| by
    exact_mod_cast (normalizedAbsoluteValue L).ne_zero_iff.mpr u.ne_zero
  map_one' := Units.ext <| by simp
  map_mul' _ _ := Units.ext <| by simp

variable (L) in
private lemma continuous_absUnitsHom : Continuous (absUnitsHom L) := by
  have hfn : (absUnitsHom L : Lˣ → ℝ≥0ˣ) =
      (fun m : Multiplicative ℤ ↦
        Units.mk0 (((Nat.card 𝓀[L] : ℚ≥0) ^ (-m.toAdd) : ℚ≥0) : ℝ≥0) <| by
          have hq : (Nat.card 𝓀[L] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          exact_mod_cast zpow_ne_zero (-m.toAdd) hq) ∘ normalizedValuation L := by
    ext u; simp [absUnitsHom]
  exact hfn ▸ continuous_of_discreteTopology.comp (continuous_normalizedValuation L)

variable (L) in
/-- The local norm-power quasicharacter $u \mapsto |u|_L^s$ on $L^\times$ for $s \in \mathbb{C}$. -/
def localNormPow (s : ℂ) : Lˣ →ₜ* ℂˣ :=
  (absUnitsHom L).cpowCharacter (continuous_absUnitsHom L) s

/-- Evaluating `localNormPow L s` at $u \in L^\times$ yields $|u|_L^s$. -/
@[simp]
theorem coe_localNormPow_apply (s : ℂ) (u : Lˣ) :
    (localNormPow L s u : ℂ) = ((normalizedAbsoluteValue L u : ℝ) : ℂ) ^ s := by
  rw [localNormPow, MonoidHom.coe_cpowCharacter_apply]; simp [absUnitsHom]

/-- The shift of `localNormPow L s` is $\mathrm{Re}(s)$. -/
@[simp]
theorem localCharShift_localNormPow (s : ℂ) : localCharShift (localNormPow L s) = s.re :=
  localCharShift_eq_of_norm_apply_eq_rpow fun u ↦ by
    rw [coe_localNormPow_apply,
      Complex.norm_cpow_eq_rpow_re_of_pos (normalizedAbsoluteValue_coe_real_pos u)]

/-- Every local norm-power character $u \mapsto |u|_L^s$ is unramified. -/
theorem isUnramifiedLocalChar_localNormPow (s : ℂ) :
    IsUnramifiedLocalChar (localNormPow L s) := fun u hu ↦ Units.ext <| by
  have h1 : normalizedAbsoluteValue L (u : L) = 1 :=
    (normalizedAbsoluteValue_eq_one_iff _).mpr ((mem_unitFiltration_zero _).mp hu)
  rw [coe_localNormPow_apply, h1, NNRat.cast_one, Complex.ofReal_one, Complex.one_cpow,
    Units.val_one]

/-- Twisting a local quasicharacter by `localNormPow L s` preserves unramifiedness. -/
@[simp]
theorem isUnramifiedLocalChar_mul_localNormPow_iff (c : Lˣ →ₜ* ℂˣ) (s : ℂ) :
    IsUnramifiedLocalChar (c * localNormPow L s) ↔ IsUnramifiedLocalChar c := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have := h u hu
    rwa [ContinuousMonoidHom.mul_apply, isUnramifiedLocalChar_localNormPow s u hu, mul_one] at this
  · rw [ContinuousMonoidHom.mul_apply, h u hu, isUnramifiedLocalChar_localNormPow s u hu, one_mul]

/-! ### Valuation Shells and Support Bounds for Schwartz--Bruhat Functions -/

private lemma isOpen_valShell (n : ℤ) :
    IsOpen {u : Lˣ | (normalizedValuation L u).toAdd = n} := by
  have hpre : {u : Lˣ | (normalizedValuation L u).toAdd = n} =
      (normalizedValuation L) ⁻¹' {Multiplicative.ofAdd n} := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd _).symm),
      fun h ↦ by rw [h, toAdd_ofAdd]⟩
  exact hpre ▸ (isOpen_discrete _).preimage (continuous_normalizedValuation L)

private lemma valShell_eq_smul_unitFiltration_zero {π : Lˣ} (hπ : IsUniformizer L π) (n : ℤ) :
    {u : Lˣ | (normalizedValuation L u).toAdd = n} = (π ^ n) • (unitFiltration L 0 : Set Lˣ) := by
  have hπv : normalizedValuation L π = .ofAdd 1 := (isUniformizer_def π).mp hπ
  ext u
  simp only [mem_ofPred_eq, mem_smul_set, SetLike.mem_coe, ← ker_normalizedValuation,
    MonoidHom.mem_ker]
  refine ⟨fun hu ↦ ⟨(π ^ n)⁻¹ * u, ?_, by simp [smul_eq_mul]⟩, fun ⟨v, hv, hvu⟩ ↦ ?_⟩
  · rw [map_mul, map_inv, normalizedValuation_zpow_of_eq_ofAdd_one hπv, ← ofAdd_neg,
      ← ofAdd_toAdd (normalizedValuation L u), hu, ← ofAdd_add, neg_add_cancel, ofAdd_zero]
  · subst hvu
    rw [smul_eq_mul, map_mul, normalizedValuation_zpow_of_eq_ofAdd_one hπv, hv, mul_one,
      toAdd_ofAdd]

private lemma isCompact_valShell (n : ℤ) :
    IsCompact {u : Lˣ | (normalizedValuation L u).toAdd = n} := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer L
  rw [valShell_eq_smul_unitFiltration_zero hπ n]
  exact (isCompact_unitFiltration 0).smul (π ^ n)

private lemma pairwiseDisjoint_valShell :
    Pairwise (Function.onFun Disjoint fun n : ℤ ↦
      {u : Lˣ | (normalizedValuation L u).toAdd = n}) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)

private lemma isOpen_valuationBall_aux (n : ℤ) : IsOpen (valuationBall L n) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer L
  exact valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) n ▸
    Valuation.isOpen_integer.smul₀ (π ^ n).ne_zero

private lemma valuationBall_antitone_aux : Antitone (valuationBall L) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

private lemma coe_units_mem_valuationBall_iff {n : ℤ} {u : Lˣ} :
    (u : L) ∈ valuationBall L n ↔ n ≤ (normalizedValuation L u).toAdd := by
  rw [mem_valuationBall_iff, or_iff_right u.ne_zero, normalizedValuationWithZero_coe,
    ← ofAdd_toAdd (normalizedValuation L u), ← WithZero.exp_eq_coe_ofAdd, WithZero.exp_le_exp,
    toAdd_ofAdd]

private lemma exists_valuationBall_subset_of_mem_nhds_zero_aux {U : Set L} (hU : U ∈ 𝓝 (0 : L)) :
    ∃ n : ℤ, valuationBall L n ⊆ U := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨γ, -, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero L).mem_iff.mp hU
  obtain ⟨k, hk⟩ := exists_pow_lt₀ (Valuation.integer.v_irreducible_lt_one (v := valuation L) hϖ) γ
  refine ⟨k, fun x hx ↦ hγ ?_⟩
  rw [← image_maximalIdeal_pow_eq_valuationBall k] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact ((hϖ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation L) k).le hy).trans_lt hk

private lemma exists_bounds_of_mem_localSchwartz {f : L → ℂ} (hf : f ∈ localSchwartz L) :
    ∃ N₀ N₁ : ℤ, N₀ ≤ N₁ ∧
      (∀ u : Lˣ, (normalizedValuation L u).toAdd < N₀ → f (u : L) = 0) ∧
      (∀ u : Lˣ, N₁ ≤ (normalizedValuation L u).toAdd → f (u : L) = f 0) := by
  obtain ⟨N₁, hN₁⟩ := exists_valuationBall_subset_of_mem_nhds_zero_aux (hf.1.eventually_eq 0)
  have hcover : tsupport f ⊆ ⋃ n : ℤ, valuationBall L n := fun x _ ↦ by
    rw [mem_iUnion]
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, zero_mem_valuationBall 0⟩
    · refine ⟨(normalizedValuation L (Units.mk0 x hx)).toAdd, ?_⟩
      simpa using (coe_units_mem_valuationBall_iff (u := Units.mk0 x hx)).mpr le_rfl
  obtain ⟨s, hs⟩ := hf.2.elim_finite_subcover (valuationBall L) isOpen_valuationBall_aux hcover
  have hN₀_exists : ∃ M : ℤ, M ≤ N₁ ∧ ∀ n ∈ s, M ≤ n := by
    by_cases hne : s.Nonempty
    · exact ⟨min N₁ (s.inf' hne id), min_le_left _ _,
        fun n hn ↦ (min_le_right _ _).trans (Finset.inf'_le id hn)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨N₁, le_rfl, fun n hn ↦ (Finset.notMem_empty n hn).elim⟩
  obtain ⟨M, hMN₁, hMs⟩ := hN₀_exists
  refine ⟨M, N₁, hMN₁, fun u hu ↦ ?_, fun u hu ↦ hN₁ (coe_units_mem_valuationBall_iff.mpr hu)⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp (hs hmem)
  exact not_le_of_gt hu <|
    coe_units_mem_valuationBall_iff.mp (valuationBall_antitone_aux (hMs n hn) hxn)

private lemma toAdd_inv_uniformizer_mul {π : Lˣ} (hπ : IsUniformizer L π) (u : Lˣ) :
    (normalizedValuation L (π⁻¹ * u)).toAdd = (normalizedValuation L u).toAdd - 1 := by
  rw [map_mul, map_inv, (isUniformizer_def π).mp hπ, toAdd_mul, toAdd_inv, toAdd_ofAdd]; ring

private lemma lt_of_notMem_iUnion_valShell {N₀ : ℤ} {u : Lˣ}
    (hu : u ∉ ⋃ k : ℕ, {u : Lˣ | (normalizedValuation L u).toAdd = N₀ + k}) :
    (normalizedValuation L u).toAdd < N₀ := by
  by_contra! hge
  exact hu (mem_iUnion.mpr ⟨((normalizedValuation L u).toAdd - N₀).toNat, by
    change (normalizedValuation L u).toAdd = N₀ + _; omega⟩)

private lemma sub_inv_mul_eq_zero_of_notMem_Icc {f : L → ℂ} {N₀ N₁ : ℤ}
    (hN₀ : ∀ u : Lˣ, (normalizedValuation L u).toAdd < N₀ → f (u : L) = 0)
    (hN₁ : ∀ u : Lˣ, N₁ ≤ (normalizedValuation L u).toAdd → f (u : L) = f 0)
    {π : Lˣ} (hπ : IsUniformizer L π) {u : Lˣ}
    (hu : u ∉ ⋃ n ∈ Finset.Icc N₀ N₁, {u : Lˣ | (normalizedValuation L u).toAdd = n}) :
    f (u : L) - f ((π⁻¹ * u : Lˣ) : L) = 0 := by
  have hnot : ¬ (N₀ ≤ (normalizedValuation L u).toAdd ∧ (normalizedValuation L u).toAdd ≤ N₁) :=
    fun h ↦ hu (mem_iUnion₂.mpr ⟨(normalizedValuation L u).toAdd, Finset.mem_Icc.mpr h, rfl⟩)
  rcases lt_or_ge (normalizedValuation L u).toAdd N₀ with hlt | hge
  · rw [hN₀ u hlt, hN₀ (π⁻¹ * u) (by rw [toAdd_inv_uniformizer_mul hπ]; omega), sub_self]
  · have hgt : N₁ < (normalizedValuation L u).toAdd := by omega
    rw [hN₁ u hgt.le, hN₁ (π⁻¹ * u) (by rw [toAdd_inv_uniformizer_mul hπ]; omega), sub_self]

private lemma norm_char_on_valShell (c : Lˣ →ₜ* ℂˣ) {n : ℤ} {u : Lˣ}
    (hu : (normalizedValuation L u).toAdd = n) :
    ‖(c u : ℂ)‖ = (Nat.card 𝓀[L] : ℝ) ^ (-(n : ℝ) * localCharShift c) := by
  have hq : (0 : ℝ) < (Nat.card 𝓀[L] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [norm_apply_eq_rpow_localCharShift, normalizedAbsoluteValue_coe_real_eq_zpow, hu,
    ← Real.rpow_intCast, ← Real.rpow_mul hq.le, Int.cast_neg]

private lemma norm_char_uniformizer_lt_one {c : Lˣ →ₜ* ℂˣ} (hc : 0 < localCharShift c)
    {π : Lˣ} (hπ : IsUniformizer L π) : ‖(c π : ℂ)‖ < 1 := by
  have hq1 : (1 : ℝ) < (Nat.card 𝓀[L] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])
  rw [norm_char_on_valShell c (by rw [(isUniformizer_def π).mp hπ, toAdd_ofAdd]), Int.cast_one,
    neg_one_mul]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hc)

private lemma indicator_integer_mem_localSchwartz :
    ((𝒪[L] : Set L).indicator (1 : L → ℂ)) ∈ localSchwartz L :=
  localSchwartz_indicator_isCompact_isOpen
    (IsNonarchimedeanLocalField.isCompact_closedBall L 1) Valuation.isOpen_integer (1 : ℂ)

private lemma localNormPow_on_valShell (s : ℂ) {n : ℤ} {u : Lˣ}
    (hu : (normalizedValuation L u).toAdd = n) :
    (localNormPow L s u : ℂ) = (((Nat.card 𝓀[L] : ℝ) ^ (-n : ℤ) : ℝ) : ℂ) ^ s := by
  rw [coe_localNormPow_apply, normalizedAbsoluteValue_coe_real_eq_zpow, hu]

private lemma differentiable_valShell_cpow (n : ℤ) :
    Differentiable ℂ (fun s : ℂ ↦ (((Nat.card 𝓀[L] : ℝ) ^ (-n : ℤ) : ℝ) : ℂ) ^ s) := fun s ↦ by
  have hpos : (0 : ℝ) < (Nat.card 𝓀[L] : ℝ) ^ (-n : ℤ) :=
    zpow_pos (Nat.cast_pos.mpr Nat.card_pos) (-n)
  exact ((hasDerivAt_id s).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).differentiableAt

/-- For $f \in C_c^\infty(L)$ and any uniformizer $\pi$ of $L$, the difference function
$u \mapsto f(u) - f(\pi^{-1} u)$ has compact support in $L^\times$. -/
theorem hasCompactSupport_sub_inv_mul {f : L → ℂ} (hf : f ∈ localSchwartz L)
    {π : Lˣ} (hπ : IsUniformizer L π) :
    HasCompactSupport (fun u : Lˣ ↦ f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) := by
  obtain ⟨N₀, N₁, -, hN₀, hN₁⟩ := exists_bounds_of_mem_localSchwartz hf
  let K : Set Lˣ := ⋃ n ∈ Finset.Icc N₀ N₁, {u : Lˣ | (normalizedValuation L u).toAdd = n}
  have hK : IsCompact K := (Finset.Icc N₀ N₁).isCompact_biUnion fun n _ ↦ isCompact_valShell n
  refine HasCompactSupport.of_support_subset_isCompact hK fun u hu ↦ by_contra fun huK ↦ ?_
  exact hu (sub_inv_mul_eq_zero_of_notMem_Icc hN₀ hN₁ hπ huK)

end LocalChars

/-! ### Local Tate Zeta Integrals and Modified Zeta Integrals -/

section LocalZeta

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [MeasurableSpace Lˣ] [BorelSpace Lˣ]

/-- A ramified local quasicharacter has vanishing integral over every valuation shell
$\{u \in L^\times \mid v_L(u) = n\}$. -/
theorem integral_shell_eq_zero_of_not_isUnramified {c : Lˣ →ₜ* ℂˣ}
    (hc : ¬ IsUnramifiedLocalChar c) (n : ℤ) :
    ∫ u in {u : Lˣ | (normalizedValuation L u).toAdd = n}, (c u : ℂ) ∂(localMulHaar L) = 0 := by
  have hne : ∃ v ∈ unitFiltration L 0, c v ≠ 1 := by
    unfold IsUnramifiedLocalChar at hc; push Not at hc; exact hc
  obtain ⟨v, hv_mem, hv_ne⟩ := hne
  let S : Set Lˣ := {u : Lˣ | (normalizedValuation L u).toAdd = n}
  have hS_meas : MeasurableSet S := (isOpen_valShell n).measurableSet
  have hv_val : normalizedValuation L v = 1 := ((ker_normalizedValuation L).ge hv_mem : _)
  have hv_pres (u : Lˣ) : v * u ∈ S ↔ u ∈ S := by simp [S, map_mul, hv_val]
  set I : ℂ := ∫ u in S, (c u : ℂ) ∂(localMulHaar L)
  have hshift : (c v : ℂ) * I = I := by
    calc (c v : ℂ) * I
      _ = (c v : ℂ) * ∫ u : Lˣ, S.indicator (fun w ↦ (c w : ℂ)) u ∂(localMulHaar L) := by
          rw [integral_indicator hS_meas]
      _ = ∫ u : Lˣ, (c v : ℂ) * S.indicator (fun w ↦ (c w : ℂ)) u ∂(localMulHaar L) := by
          rw [← integral_const_mul]
      _ = ∫ u : Lˣ, S.indicator (fun w ↦ (c w : ℂ)) (v * u) ∂(localMulHaar L) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only
          by_cases hu : u ∈ S
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((hv_pres u).mpr hu), map_mul,
              Units.val_mul]
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hv_pres u).mp hu),
              mul_zero]
      _ = ∫ u : Lˣ, S.indicator (fun w ↦ (c w : ℂ)) u ∂(localMulHaar L) :=
          integral_mul_left_eq_self _ v
      _ = I := integral_indicator hS_meas
  have hcv_ne : (c v : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hv_ne (Units.ext (by simpa using h))
  exact mul_left_cancel₀ hcv_ne (by linear_combination hshift)

/-- The local Tate zeta integral $Z(f, c) = \int_{L^\times} f(u)\,c(u)\,d\mu_L^\times(u)$. -/
@[expose] def localTateZeta (f : L → ℂ) (c : Lˣ →ₜ* ℂˣ) : ℂ :=
  ∫ u : Lˣ, f (u : L) * (c u : ℂ) ∂(localMulHaar L)

/-- The Euler-factor-modified local zeta integral: for unramified $c$, the integral of
$u \mapsto (f(u) - f(\pi^{-1} u))\,c(u)$ over $L^\times$ (independent of the uniformizer $\pi$ on
$C_c^\infty(L)$); for ramified $c$, `localTateZeta f c`. -/
@[expose] def localModifiedZeta (f : L → ℂ) (c : Lˣ →ₜ* ℂˣ) : ℂ := by
  classical
  exact if IsUnramifiedLocalChar c then
    let π := (exists_isUniformizer L).choose
    ∫ u : Lˣ, (f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) * (c u : ℂ) ∂(localMulHaar L)
  else localTateZeta f c

/-- For a ramified local quasicharacter $c$, the modified local zeta integral coincides with
`localTateZeta f c`. -/
theorem localModifiedZeta_of_not_isUnramified (f : L → ℂ) {c : Lˣ →ₜ* ℂˣ}
    (hc : ¬ IsUnramifiedLocalChar c) : localModifiedZeta f c = localTateZeta f c := by
  classical
  simp [localModifiedZeta, hc]

/-- For $f \in C_c^\infty(L)$ and any local quasicharacter $c$ with $\sigma(c) > 0$, the local Tate
zeta integrand $u \mapsto f(u)\,c(u)$ is integrable on $L^\times$. -/
theorem integrable_localTateZeta {f : L → ℂ} (hf : f ∈ localSchwartz L)
    {c : Lˣ →ₜ* ℂˣ} (hc : 0 < localCharShift c) :
    Integrable (fun u : Lˣ ↦ f (u : L) * (c u : ℂ)) (localMulHaar L) := by
  obtain ⟨N₀, -, -, hN₀, -⟩ := exists_bounds_of_mem_localSchwartz hf
  obtain ⟨C, hC0, hC⟩ := exists_norm_bound_of_mem_localSchwartz hf
  let g : Lˣ → ℂ := fun u ↦ f (u : L) * (c u : ℂ)
  have hg_cont : Continuous g :=
    (hf.1.continuous.comp Units.continuous_val).mul (Units.continuous_val.comp c.continuous)
  let V : ℕ → Set Lˣ := fun k ↦ {u : Lˣ | (normalizedValuation L u).toAdd = N₀ + k}
  have hV_meas (k : ℕ) : MeasurableSet (V k) := (isOpen_valShell (N₀ + k)).measurableSet
  have hq1 : (1 : ℝ) < (Nat.card 𝓀[L] : ℝ) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[L])
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[L] : ℝ) := zero_lt_one.trans hq1
  let r : ℝ := (Nat.card 𝓀[L] : ℝ) ^ (-localCharShift c)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hq_pos.le _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hc)
  have hbound (k : ℕ) {u : Lˣ} (hu : u ∈ V k) :
      ‖g u‖ ≤ (C * (Nat.card 𝓀[L] : ℝ) ^ (-(N₀ : ℝ) * localCharShift c)) * r ^ k := by
    change ‖f (u : L) * (c u : ℂ)‖ ≤ _
    rw [norm_mul, norm_char_on_valShell c hu]
    have hexp : (Nat.card 𝓀[L] : ℝ) ^ (-((N₀ + k : ℤ) : ℝ) * localCharShift c) =
        (Nat.card 𝓀[L] : ℝ) ^ (-(N₀ : ℝ) * localCharShift c) * r ^ k := by
      rw [Int.cast_add, Int.cast_natCast, neg_add, add_mul, Real.rpow_add hq_pos]
      congr 1; rw [← Real.rpow_natCast r k, ← Real.rpow_mul hq_pos.le]; congr 1; ring
    rw [hexp, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC (u : L)) (by positivity)
  have hint_union : IntegrableOn g (⋃ k : ℕ, V k) (localMulHaar L) := by
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun k ↦ hg_cont.continuousOn.integrableOn_compact (isCompact_valShell (N₀ + k))) ?_
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left
        (C * (Nat.card 𝓀[L] : ℝ) ^ (-(N₀ : ℝ) * localCharShift c)))
    have hle : ∫ u in V k, ‖g u‖ ∂(localMulHaar L) ≤
        ∫ _ in V k, (C * (Nat.card 𝓀[L] : ℝ) ^ (-(N₀ : ℝ) * localCharShift c)) * r ^ k
          ∂(localMulHaar L) :=
      setIntegral_mono_on
        (hg_cont.continuousOn.integrableOn_compact (isCompact_valShell (N₀ + k))).norm
        (integrableOn_const (by rw [localMulHaar_setOf_toAdd_eq]; exact ENNReal.one_ne_top))
        (hV_meas k) (fun u hu ↦ hbound k hu)
    refine hle.trans_eq ?_
    rw [setIntegral_const, Measure.real, localMulHaar_setOf_toAdd_eq, ENNReal.toReal_one, one_smul]
  have hsupp : g = (⋃ k : ℕ, V k).indicator g := by
    ext u
    by_cases hu : u ∈ ⋃ k : ℕ, V k
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]; simp [g, hN₀ u (lt_of_notMem_iUnion_valShell hu)]
  rw [show (fun u : Lˣ ↦ f (u : L) * (c u : ℂ)) = (⋃ k : ℕ, V k).indicator g from hsupp,
    integrable_indicator_iff (MeasurableSet.iUnion hV_meas)]
  exact hint_union

/-- For $f \in C_c^\infty(L)$, any local quasicharacter $c$, and any uniformizer $\pi$, the
modified local zeta integrand $u \mapsto (f(u) - f(\pi^{-1} u))\,c(u)$ is integrable on
$L^\times$. -/
theorem integrable_localModifiedZeta_of_isUnramified {f : L → ℂ} (hf : f ∈ localSchwartz L)
    (c : Lˣ →ₜ* ℂˣ) {π : Lˣ} (hπ : IsUniformizer L π) :
    Integrable (fun u : Lˣ ↦ (f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) * (c u : ℂ))
      (localMulHaar L) := by
  have hcont : Continuous (fun u : Lˣ ↦ (f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) * (c u : ℂ)) :=
    ((hf.1.continuous.comp Units.continuous_val).sub
      (hf.1.continuous.comp (Units.continuous_val.comp
        (continuous_const.mul continuous_id)))).mul (Units.continuous_val.comp c.continuous)
  exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_sub_inv_mul hf hπ).mul_right

/-- For $f \in C_c^\infty(L)$ and an unramified local quasicharacter $c$, `localModifiedZeta f c`
is given by the difference integral for any uniformizer $\pi$ of $L$. -/
theorem localModifiedZeta_eq_of_isUniformizer {f : L → ℂ} (hf : f ∈ localSchwartz L)
    {c : Lˣ →ₜ* ℂˣ} (hc : IsUnramifiedLocalChar c) {π : Lˣ} (hπ : IsUniformizer L π) :
    localModifiedZeta f c =
      ∫ u : Lˣ, (f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) * (c u : ℂ) ∂(localMulHaar L) := by
  classical
  have hdef : localModifiedZeta f c =
      ∫ u : Lˣ, (f (u : L) - f ((((exists_isUniformizer L).choose)⁻¹ * u : Lˣ) : L)) * (c u : ℂ)
        ∂(localMulHaar L) := by simp [localModifiedZeta, hc]
  rw [hdef]
  set π₀ : Lˣ := (exists_isUniformizer L).choose
  have hπ₀ : IsUniformizer L π₀ := (exists_isUniformizer L).choose_spec
  refine sub_eq_zero.mp ?_
  rw [← integral_sub (integrable_localModifiedZeta_of_isUnramified hf c hπ₀)
    (integrable_localModifiedZeta_of_isUnramified hf c hπ)]
  have hdiff_eq : (fun u : Lˣ ↦ (f (u : L) - f ((π₀⁻¹ * u : Lˣ) : L)) * (c u : ℂ) -
        (f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) * (c u : ℂ)) =
      fun u : Lˣ ↦ f ((π⁻¹ * u : Lˣ) : L) * (c u : ℂ) - f ((π₀⁻¹ * u : Lˣ) : L) * (c u : ℂ) := by
    ext u; ring
  rw [hdiff_eq]
  obtain ⟨N₀, N₁, -, hN₀, hN₁⟩ := exists_bounds_of_mem_localSchwartz hf
  let K : Set Lˣ := ⋃ n ∈ Finset.Icc N₀ N₁, {u : Lˣ | (normalizedValuation L u).toAdd = n}
  have hK_comp : IsCompact K := (Finset.Icc N₀ N₁).isCompact_biUnion fun n _ ↦ isCompact_valShell n
  have hK_meas : MeasurableSet K :=
    (Finset.Icc N₀ N₁).measurableSet_biUnion fun n _ ↦ (isOpen_valShell n).measurableSet
  have hzero_compl (u : Lˣ) (hu : u ∉ K) :
      f ((π⁻¹ * u : Lˣ) : L) * (c u : ℂ) - f ((π₀⁻¹ * u : Lˣ) : L) * (c u : ℂ) = 0 := by
    have h1 := sub_inv_mul_eq_zero_of_notMem_Icc hN₀ hN₁ hπ hu
    have h2 := sub_inv_mul_eq_zero_of_notMem_Icc hN₀ hN₁ hπ₀ hu
    linear_combination (c u : ℂ) * (h2 - h1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl]
  have hcont1 : Continuous (fun u : Lˣ ↦ f ((π⁻¹ * u : Lˣ) : L) * (c u : ℂ)) :=
    (hf.1.continuous.comp (Units.continuous_val.comp
      (continuous_const.mul continuous_id))).mul (Units.continuous_val.comp c.continuous)
  have hcont2 : Continuous (fun u : Lˣ ↦ f ((π₀⁻¹ * u : Lˣ) : L) * (c u : ℂ)) :=
    (hf.1.continuous.comp (Units.continuous_val.comp
      (continuous_const.mul continuous_id))).mul (Units.continuous_val.comp c.continuous)
  rw [integral_sub (hcont1.continuousOn.integrableOn_compact hK_comp)
    (hcont2.continuousOn.integrableOn_compact hK_comp)]
  refine sub_eq_zero.mpr ?_
  let v : Lˣ := π₀ * π⁻¹
  have hv_mem : v ∈ unitFiltration L 0 :=
    mul_inv_mem_unitFiltration_zero ((isUniformizer_def π₀).mp hπ₀) ((isUniformizer_def π).mp hπ)
  have hv_val : normalizedValuation L v = 1 := ((ker_normalizedValuation L).ge hv_mem : _)
  have hcv : c v = 1 := hc v hv_mem
  have hv_K (u : Lˣ) : v * u ∈ K ↔ u ∈ K := by simp [K, map_mul, hv_val]
  rw [← integral_indicator hK_meas, ← integral_indicator hK_meas,
    ← integral_mul_left_eq_self
      (K.indicator fun u : Lˣ ↦ f ((π₀⁻¹ * u : Lˣ) : L) * (c u : ℂ)) v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : u ∈ K
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((hv_K u).mpr hu)]
    have hmul : π₀⁻¹ * (v * u) = π⁻¹ * u := by simp [v, ← mul_assoc]
    rw [hmul, map_mul, hcv, one_mul]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hv_K u).mp hu)]

/-- **Euler-factor relation:** for $f \in C_c^\infty(L)$, an unramified local quasicharacter $c$
with $\sigma(c) > 0$, and any uniformizer $\pi$ of $L$,
`localModifiedZeta f c = (1 - c π) * localTateZeta f c`. -/
theorem localModifiedZeta_eq_one_sub_mul_localTateZeta {f : L → ℂ} (hf : f ∈ localSchwartz L)
    {c : Lˣ →ₜ* ℂˣ} (hcu : IsUnramifiedLocalChar c) (hc : 0 < localCharShift c)
    {π : Lˣ} (hπ : IsUniformizer L π) :
    localModifiedZeta f c = (1 - (c π : ℂ)) * localTateZeta f c := by
  rw [localModifiedZeta_eq_of_isUniformizer hf hcu hπ]
  have hint1 : Integrable (fun u : Lˣ ↦ f (u : L) * (c u : ℂ)) (localMulHaar L) :=
    integrable_localTateZeta hf hc
  have hrewrite (u : Lˣ) :
      f ((π⁻¹ * u : Lˣ) : L) * (c u : ℂ) =
        (c π : ℂ) * (f ((π⁻¹ * u : Lˣ) : L) * (c (π⁻¹ * u) : ℂ)) := by
    have hc_eq : (c u : ℂ) = (c π : ℂ) * (c (π⁻¹ * u) : ℂ) := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    rw [hc_eq]; ring
  have hint2 : Integrable (fun u : Lˣ ↦ f ((π⁻¹ * u : Lˣ) : L) * (c u : ℂ)) (localMulHaar L) := by
    simp_rw [hrewrite]
    exact (hint1.comp_mul_left π⁻¹).const_mul (c π : ℂ)
  have hsub : (fun u : Lˣ ↦ (f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) * (c u : ℂ)) =
      fun u : Lˣ ↦ f (u : L) * (c u : ℂ) - f ((π⁻¹ * u : Lˣ) : L) * (c u : ℂ) := by
    ext u; ring
  rw [hsub, integral_sub hint1 hint2]
  have hshift : ∫ u : Lˣ, f ((π⁻¹ * u : Lˣ) : L) * (c u : ℂ) ∂(localMulHaar L) =
      (c π : ℂ) * localTateZeta f c := by
    simp_rw [hrewrite]
    rw [integral_const_mul, integral_mul_left_eq_self (fun u : Lˣ ↦ f (u : L) * (c u : ℂ)) π⁻¹]
    rfl
  rw [hshift]
  change localTateZeta f c - (c π : ℂ) * localTateZeta f c = _
  ring

/-- **Normalized evaluation of the modified local zeta integral:** for an unramified local
quasicharacter $c$, `localModifiedZeta ((𝒪[L] : Set L).indicator 1) c = 1`. -/
theorem localModifiedZeta_indicator_integer {c : Lˣ →ₜ* ℂˣ} (hcu : IsUnramifiedLocalChar c) :
    localModifiedZeta ((𝒪[L] : Set L).indicator 1) c = 1 := by
  classical
  have hdef : localModifiedZeta ((𝒪[L] : Set L).indicator 1) c =
      ∫ u : Lˣ, (((𝒪[L] : Set L).indicator (1 : L → ℂ) (u : L)) -
        ((𝒪[L] : Set L).indicator (1 : L → ℂ) ((((exists_isUniformizer L).choose)⁻¹ * u : Lˣ) : L)))
          * (c u : ℂ) ∂(localMulHaar L) := by simp [localModifiedZeta, hcu]
  rw [hdef]
  set π : Lˣ := (exists_isUniformizer L).choose
  have hπ : IsUniformizer L π := (exists_isUniformizer L).choose_spec
  have hind : (fun u : Lˣ ↦ (((𝒪[L] : Set L).indicator (1 : L → ℂ) (u : L)) -
        ((𝒪[L] : Set L).indicator (1 : L → ℂ) ((π⁻¹ * u : Lˣ) : L))) * (c u : ℂ)) =
      (unitFiltration L 0 : Set Lˣ).indicator (fun _ ↦ (1 : ℂ)) := by
    ext u
    have hu_mem : (u : L) ∈ (𝒪[L] : Set L) ↔ 0 ≤ (normalizedValuation L u).toAdd :=
      mem_integer_iff_toAdd_normalizedValuation_nonneg u
    have hπu_mem : ((π⁻¹ * u : Lˣ) : L) ∈ (𝒪[L] : Set L) ↔
        1 ≤ (normalizedValuation L u).toAdd := by
      rw [SetLike.mem_coe, mem_integer_iff_toAdd_normalizedValuation_nonneg,
        toAdd_inv_uniformizer_mul hπ]; omega
    have hu0 : u ∈ (unitFiltration L 0 : Set Lˣ) ↔ (normalizedValuation L u).toAdd = 0 := by
      rw [SetLike.mem_coe, ← ker_normalizedValuation, MonoidHom.mem_ker, ← toAdd_eq_zero]
    rcases lt_trichotomy (normalizedValuation L u).toAdd 0 with hlt | heq | hgt
    · rw [Set.indicator_of_notMem (by rw [hu_mem]; omega),
        Set.indicator_of_notMem (by rw [hπu_mem]; omega),
        Set.indicator_of_notMem (by rw [hu0]; omega), sub_self, zero_mul]
    · have h3 : u ∈ (unitFiltration L 0 : Set Lˣ) := hu0.mpr heq
      rw [Set.indicator_of_mem (by rw [hu_mem]; omega),
        Set.indicator_of_notMem (by rw [hπu_mem]; omega), Set.indicator_of_mem h3,
        Pi.one_apply, sub_zero, one_mul, hcu u h3, Units.val_one]
    · rw [Set.indicator_of_mem (by rw [hu_mem]; omega),
        Set.indicator_of_mem (by rw [hπu_mem]; omega),
        Set.indicator_of_notMem (by rw [hu0]; omega), Pi.one_apply, Pi.one_apply, sub_self,
        zero_mul]
  rw [hind, integral_indicator_const _ (isOpen_unitFiltration 0).measurableSet, Measure.real,
    localMulHaar_unitFiltration_zero_raw, ENNReal.toReal_one, one_smul]

/-- **Evaluation of the unramified local Tate zeta integral on $\mathbf{1}_{\mathcal{O}_L}$:**
for an unramified local quasicharacter $c$ with $\sigma(c) > 0$ and any uniformizer $\pi$,
`localTateZeta ((𝒪[L] : Set L).indicator 1) c = (1 - c π)⁻¹`. -/
theorem localTateZeta_indicator_integer {c : Lˣ →ₜ* ℂˣ} (hcu : IsUnramifiedLocalChar c)
    (hc : 0 < localCharShift c) {π : Lˣ} (hπ : IsUniformizer L π) :
    localTateZeta ((𝒪[L] : Set L).indicator 1) c = (1 - (c π : ℂ))⁻¹ := by
  have hrel := localModifiedZeta_eq_one_sub_mul_localTateZeta
    indicator_integer_mem_localSchwartz hcu hc hπ
  rw [localModifiedZeta_indicator_integer hcu] at hrel
  exact eq_inv_of_mul_eq_one_right hrel.symm

/-- **Exact $L^1$-norm of the integer-ring zeta integrand:** for any local quasicharacter $c$
with $\sigma(c) > 0$,
$\int_{L^\times} \|\mathbf{1}_{\mathcal{O}_L}(u)\,c(u)\|\,d\mu_L^\times(u)
  = (1 - q^{-\sigma(c)})^{-1}$. -/
theorem integral_norm_indicator_integer_mul_char {c : Lˣ →ₜ* ℂˣ} (hc : 0 < localCharShift c) :
    ∫ u : Lˣ, ‖((𝒪[L] : Set L).indicator (1 : L → ℂ) (u : L)) * (c u : ℂ)‖ ∂(localMulHaar L) =
      (1 - (Nat.card 𝓀[L] : ℝ) ^ (-localCharShift c))⁻¹ := by
  have hmeas : MeasurableSet (integralUnitsLocus L) := by
    have heq : integralUnitsLocus L = ⋃ n : ℕ, {u : Lˣ | (normalizedValuation L u).toAdd = n} := by
      ext u; simp only [mem_integralUnitsLocus_iff, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨(normalizedValuation L u).toAdd.toNat, (Int.toNat_of_nonneg h).symm⟩,
        fun ⟨n, hn⟩ ↦ hn ▸ Int.natCast_nonneg n⟩
    rw [heq]; exact MeasurableSet.iUnion fun n ↦ (isOpen_valShell n).measurableSet
  have hfun : (fun u : Lˣ ↦ ‖((𝒪[L] : Set L).indicator (1 : L → ℂ) (u : L)) * (c u : ℂ)‖) =
      (integralUnitsLocus L).indicator
        (fun u : Lˣ ↦ (normalizedAbsoluteValue L (u : L) : ℝ) ^ localCharShift c) := by
    ext u
    by_cases hu : u ∈ integralUnitsLocus L
    · rw [Set.indicator_of_mem hu,
        Set.indicator_of_mem (mem_integralUnitsLocus_iff_coe_mem_integer.mp hu), Pi.one_apply,
        one_mul, norm_apply_eq_rpow_localCharShift]
    · rw [Set.indicator_of_notMem hu,
        Set.indicator_of_notMem (mt mem_integralUnitsLocus_iff_coe_mem_integer.mpr hu), zero_mul,
        norm_zero]
  rw [hfun, integral_indicator hmeas]
  apply Complex.ofReal_injective
  have hcast_int : ((∫ u in integralUnitsLocus L,
        (normalizedAbsoluteValue L (u : L) : ℝ) ^ localCharShift c ∂(localMulHaar L) : ℝ) : ℂ) =
      ∫ u in integralUnitsLocus L,
        ((normalizedAbsoluteValue L (u : L) : ℝ) : ℂ) ^ (localCharShift c : ℂ)
          ∂(localMulHaar L) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun hmeas fun u _ ↦
      Complex.ofReal_cpow (normalizedAbsoluteValue_coe_real_pos u).le _
  rw [hcast_int, setIntegral_cpow_normalizedAbsoluteValue (by simpa using hc), localEulerFactor_def,
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.ofReal_natCast]

/-! ### Holomorphy of Local Zeta and Modified Zeta Integrals -/

/-- For $f \in C_c^\infty(L)$ and an unramified local quasicharacter $c$, the twisted modified
local zeta function $s \mapsto \widetilde{Z}(f, c \cdot |\cdot|_L^s)$ is entire on $\mathbb{C}$. -/
theorem differentiable_localModifiedZeta_of_isUnramified {f : L → ℂ} (hf : f ∈ localSchwartz L)
    {c : Lˣ →ₜ* ℂˣ} (hcu : IsUnramifiedLocalChar c) :
    Differentiable ℂ (fun s : ℂ ↦ localModifiedZeta f (c * localNormPow L s)) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer L
  obtain ⟨N₀, N₁, -, hN₀, hN₁⟩ := exists_bounds_of_mem_localSchwartz hf
  let S : ℤ → Set Lˣ := fun n ↦ {u : Lˣ | (normalizedValuation L u).toAdd = n}
  have hS_meas (n : ℤ) : MeasurableSet (S n) := (isOpen_valShell n).measurableSet
  let g : Lˣ → ℂ := fun u ↦ (f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) * (c u : ℂ)
  have hg_cont : Continuous g :=
    ((hf.1.continuous.comp Units.continuous_val).sub
      (hf.1.continuous.comp (Units.continuous_val.comp
        (continuous_const.mul continuous_id)))).mul (Units.continuous_val.comp c.continuous)
  have hsum_eq (s : ℂ) : localModifiedZeta f (c * localNormPow L s) =
      ∑ n ∈ Finset.Icc N₀ N₁,
        (∫ u in S n, g u ∂(localMulHaar L)) *
          (((Nat.card 𝓀[L] : ℝ) ^ (-n : ℤ) : ℝ) : ℂ) ^ s := by
    rw [localModifiedZeta_eq_of_isUniformizer hf
      ((isUnramifiedLocalChar_mul_localNormPow_iff c s).mpr hcu) hπ]
    have hmul : (fun u : Lˣ ↦ (f (u : L) - f ((π⁻¹ * u : Lˣ) : L)) *
          ((c * localNormPow L s) u : ℂ)) =
        fun u : Lˣ ↦ g u * (localNormPow L s u : ℂ) := by
      ext u; simp only [g, ContinuousMonoidHom.mul_apply, Units.val_mul, mul_assoc]
    rw [hmul]
    have hzero (u : Lˣ) (hu : u ∉ ⋃ n ∈ Finset.Icc N₀ N₁, S n) :
        g u * (localNormPow L s u : ℂ) = 0 := by
      dsimp only [g]
      rw [sub_inv_mul_eq_zero_of_notMem_Icc hN₀ hN₁ hπ hu, zero_mul, zero_mul]
    have hgs_int (n : ℤ) : IntegrableOn (fun u : Lˣ ↦ g u * (localNormPow L s u : ℂ))
        (S n) (localMulHaar L) :=
      (hg_cont.mul (Units.continuous_val.comp
        (localNormPow L s).continuous)).continuousOn.integrableOn_compact (isCompact_valShell n)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      integral_biUnion_finset (Finset.Icc N₀ N₁) (fun n _ ↦ hS_meas n)
        (fun _ _ _ _ hmn ↦ pairwiseDisjoint_valShell hmn) (fun n _ ↦ hgs_int n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [setIntegral_congr_fun (hS_meas n)
        (fun u hu ↦ by rw [localNormPow_on_valShell s hu]), integral_mul_const]
  simp_rw [hsum_eq]
  exact Differentiable.fun_sum fun n _ ↦ (differentiable_valShell_cpow n).const_mul _

/-- For $f \in C_c^\infty(L)$ and any local quasicharacter $c$, the twisted local Tate zeta
function $s \mapsto Z(f, c \cdot |\cdot|_L^s)$ is holomorphic on the half-plane
$\{s \in \mathbb{C} \mid -\sigma(c) < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_localTateZeta {f : L → ℂ} (hf : f ∈ localSchwartz L) (c : Lˣ →ₜ* ℂˣ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ localTateZeta f (c * localNormPow L s))
      {s : ℂ | -localCharShift c < s.re} := by
  by_cases hcu : IsUnramifiedLocalChar c
  · obtain ⟨π, hπ⟩ := exists_isUniformizer L
    let num : ℂ → ℂ := fun s ↦ localModifiedZeta f (c * localNormPow L s)
    let den : ℂ → ℂ := fun s ↦ 1 - (c π : ℂ) * ((normalizedAbsoluteValue L π : ℝ) : ℂ) ^ s
    have hnum : Differentiable ℂ num := differentiable_localModifiedZeta_of_isUnramified hf hcu
    have hden : Differentiable ℂ den := by
      have hpos : (0 : ℝ) < (normalizedAbsoluteValue L (π : L) : ℝ) :=
        normalizedAbsoluteValue_coe_real_pos π
      have hpow : Differentiable ℂ (fun s : ℂ ↦ ((normalizedAbsoluteValue L π : ℝ) : ℂ) ^ s) :=
        fun s ↦ ((hasDerivAt_id s).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).differentiableAt
      exact (differentiable_const 1).sub (hpow.const_mul (c π : ℂ))
    have hden_ne : ∀ s ∈ {s : ℂ | -localCharShift c < s.re}, den s ≠ 0 := by
      intro s hs
      have hpos : 0 < localCharShift (c * localNormPow L s) := by
        rw [localCharShift_mul, localCharShift_localNormPow]; linarith [mem_ofPred_eq.mp hs]
      have hlt : ‖((c * localNormPow L s) π : ℂ)‖ < 1 := norm_char_uniformizer_lt_one hpos hπ
      rw [ContinuousMonoidHom.mul_apply, Units.val_mul, coe_localNormPow_apply] at hlt
      exact sub_ne_zero.mpr fun h ↦ hlt.ne (by rw [← h, norm_one])
    refine (hnum.differentiableOn.div hden.differentiableOn hden_ne).congr fun s hs ↦ ?_
    have hpos : 0 < localCharShift (c * localNormPow L s) := by
      rw [localCharShift_mul, localCharShift_localNormPow]; linarith [mem_ofPred_eq.mp hs]
    have hrel := localModifiedZeta_eq_one_sub_mul_localTateZeta hf
      ((isUnramifiedLocalChar_mul_localNormPow_iff c s).mpr hcu) hpos hπ
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, coe_localNormPow_apply] at hrel
    exact (eq_div_iff (hden_ne s hs)).mpr (by rw [mul_comm, ← hrel])
  · obtain ⟨N₀, N₁, hN₀₁, hN₀, hN₁⟩ := exists_bounds_of_mem_localSchwartz hf
    let V : ℕ → Set Lˣ := fun k ↦ {u : Lˣ | (normalizedValuation L u).toAdd = N₀ + k}
    have hV_meas (k : ℕ) : MeasurableSet (V k) := (isOpen_valShell (N₀ + k)).measurableSet
    let M : ℕ := (N₁ - N₀).toNat
    have hfin : Differentiable ℂ (fun s : ℂ ↦
        ∑ k ∈ Finset.range M,
          (∫ u in V k, f (u : L) * (c u : ℂ) ∂(localMulHaar L)) *
            (((Nat.card 𝓀[L] : ℝ) ^ (-(N₀ + k : ℤ) : ℤ) : ℝ) : ℂ) ^ s) :=
      Differentiable.fun_sum fun k _ ↦ (differentiable_valShell_cpow (N₀ + k)).const_mul _
    refine hfin.differentiableOn.congr fun s hs ↦ ?_
    have hpos : 0 < localCharShift (c * localNormPow L s) := by
      rw [localCharShift_mul, localCharShift_localNormPow]; linarith [mem_ofPred_eq.mp hs]
    have hint := integrable_localTateZeta hf hpos
    have hzero (u : Lˣ) (hu : u ∉ ⋃ k : ℕ, V k) :
        f (u : L) * ((c * localNormPow L s) u : ℂ) = 0 := by
      rw [hN₀ u (lt_of_notMem_iUnion_valShell hu), zero_mul]
    rw [localTateZeta, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      integral_iUnion hV_meas
        (fun _ _ hmn ↦ pairwiseDisjoint_valShell (by omega)) hint.integrableOn]
    rw [tsum_eq_sum (s := Finset.range M)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcongr : ∫ u in V k, f (u : L) * ((c * localNormPow L s) u : ℂ) ∂(localMulHaar L) =
          ∫ u in V k, (f (u : L) * (c u : ℂ)) *
            (((Nat.card 𝓀[L] : ℝ) ^ (-(N₀ + k : ℤ) : ℤ) : ℝ) : ℂ) ^ s ∂(localMulHaar L) :=
        setIntegral_congr_fun (hV_meas k) fun u hu ↦ by
          rw [ContinuousMonoidHom.mul_apply, Units.val_mul, localNormPow_on_valShell s hu,
            mul_assoc]
      rw [hcongr, integral_mul_const]
    · intro k hk
      have hk_ge : N₁ ≤ N₀ + (k : ℤ) := by
        simp only [Finset.mem_range, not_lt, M] at hk; omega
      have hcongr : ∫ u in V k, f (u : L) * ((c * localNormPow L s) u : ℂ) ∂(localMulHaar L) =
          ∫ u in V k, (f 0 * (((Nat.card 𝓀[L] : ℝ) ^ (-(N₀ + k : ℤ) : ℤ) : ℝ) : ℂ) ^ s) *
            (c u : ℂ) ∂(localMulHaar L) :=
        setIntegral_congr_fun (hV_meas k) fun u hu ↦ by
          have hu' : (normalizedValuation L u).toAdd = N₀ + (k : ℤ) := hu
          rw [hN₁ u (hu' ▸ hk_ge), ContinuousMonoidHom.mul_apply, Units.val_mul,
            localNormPow_on_valShell s hu']; ring
      rw [hcongr, integral_const_mul, integral_shell_eq_zero_of_not_isUnramified hcu (N₀ + k),
        mul_zero]

/-- For $f \in C_c^\infty(L)$ and any local quasicharacter $c$, the twisted modified local zeta
function $s \mapsto \widetilde{Z}(f, c \cdot |\cdot|_L^s)$ is holomorphic on the half-plane
$\{s \in \mathbb{C} \mid -\sigma(c) < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_localModifiedZeta {f : L → ℂ} (hf : f ∈ localSchwartz L)
    (c : Lˣ →ₜ* ℂˣ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ localModifiedZeta f (c * localNormPow L s))
      {s : ℂ | -localCharShift c < s.re} := by
  by_cases hcu : IsUnramifiedLocalChar c
  · exact (differentiable_localModifiedZeta_of_isUnramified hf hcu).differentiableOn
  · refine (differentiableOn_localTateZeta hf c).congr fun s _ ↦ ?_
    exact localModifiedZeta_of_not_isUnramified f
      (mt (isUnramifiedLocalChar_mul_localNormPow_iff c s).mp hcu)

end LocalZeta

/-! ### Specialization to Finite Places of a Number Field -/

namespace GlobalNumberFields

open IsDedekindDomain NumberField
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The canonical normalized multiplicative Haar measure on $K_v^\times$ for a finite place $v$ of
a number field $K$, equipped with its Borel $\sigma$-algebra. -/
@[expose] def localMulHaarAt (v : HeightOneSpectrum (𝓞 K)) :
    @Measure (v.adicCompletion K)ˣ (borel _) :=
  @TauCeti.localMulHaar (v.adicCompletion K) _ _ _ _ (borel _) (@BorelSpace.mk _ _ (borel _) rfl)

/-- The local Tate zeta integral at a finite place $v$ of a number field $K$. -/
@[expose] def localTateZetaAt (v : HeightOneSpectrum (𝓞 K))
    (f : v.adicCompletion K → ℂ) (c : (v.adicCompletion K)ˣ →ₜ* ℂˣ) : ℂ :=
  @TauCeti.localTateZeta (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) f c

/-- The Euler-factor-modified local zeta integral at a finite place $v$ of a number field $K$. -/
@[expose] def localModifiedZetaAt (v : HeightOneSpectrum (𝓞 K))
    (f : v.adicCompletion K → ℂ) (c : (v.adicCompletion K)ˣ →ₜ* ℂˣ) : ℂ :=
  @TauCeti.localModifiedZeta (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) f c

private lemma coe_ideleClassNorm_ofAdicCompletion (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    ((ideleClassNorm (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u) : ℝ≥0) : ℝ) =
      (TauCeti.normalizedAbsoluteValue (v.adicCompletion K) (u : v.adicCompletion K) : ℝ) := by
  rw [IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
    coe_ideleNorm_ofAdicCompletion, v.coe_normalizedAbsoluteValue_adicCompletion]

/-- The local shift of the finite component $c_v$ of a Hecke character $c$ equals the global shift
of $c$. -/
theorem localCharShift_finiteComponent (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.localCharShift (c.finiteComponent v) = c.shift :=
  TauCeti.localCharShift_eq_of_norm_apply_eq_rpow fun u ↦ by
    rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift,
      coe_ideleClassNorm_ofAdicCompletion]

/-- The finite component at $v$ of the global norm-power Hecke character $\|\cdot\|^s$ is the
local norm-power quasicharacter $|\cdot|_v^s$ on $K_v^\times$. -/
theorem finiteComponent_normPow_eq_localNormPow (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) :
    (HeckeCharacter.normPow K s).finiteComponent v =
      TauCeti.localNormPow (v.adicCompletion K) s :=
  ContinuousMonoidHom.ext fun u ↦ Units.ext <| by
    rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.normPow_apply,
      coe_ideleClassNorm_ofAdicCompletion, TauCeti.coe_localNormPow_apply]

/-- The finite component $c_v$ of a Hecke character $c$ is unramified iff the conductor exponent
of $c$ at $v$ vanishes. -/
theorem isUnramifiedLocalChar_finiteComponent_iff (c : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.IsUnramifiedLocalChar (c.finiteComponent v) ↔ c.conductorExponent v = 0 :=
  (c.conductorExponent_eq_zero_iff v).symm

/-- As subsets of $K_v$, the completion integers `v.adicCompletionIntegers K` equal the valuation
subring $\mathcal{O}_{K_v}$. -/
theorem coe_adicCompletionIntegers_eq_valuationSubring (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletionIntegers K : Set (v.adicCompletion K)) =
      (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)) := by
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, v.integer_eq_adicCompletionIntegers (K := K),
    ValuationSubring.mem_toSubring]

/-- Evaluation of the local Tate zeta integral on $\mathbf{1}_{\mathcal{O}_v}$ at an unramified
finite place $v$ of a Hecke character $c$ with positive shift. -/
theorem localTateZetaAt_indicator_integers (c : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : c.conductorExponent v = 0) (hc : 0 < c.shift) {π : (v.adicCompletion K)ˣ}
    (hπ : TauCeti.IsUniformizer (v.adicCompletion K) π) :
    localTateZetaAt v ((v.adicCompletionIntegers K : Set _).indicator 1) (c.finiteComponent v) =
      (1 - (c.finiteComponent v π : ℂ))⁻¹ := by
  rw [coe_adicCompletionIntegers_eq_valuationSubring v, localTateZetaAt]
  exact @TauCeti.localTateZeta_indicator_integer (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) (c.finiteComponent v)
    ((isUnramifiedLocalChar_finiteComponent_iff c v).mpr hv)
    (localCharShift_finiteComponent c v ▸ hc) π hπ

/-- Evaluation of the modified local zeta integral on $\mathbf{1}_{\mathcal{O}_v}$ at an unramified
finite place $v$ of a Hecke character $c$. -/
theorem localModifiedZetaAt_indicator_integers (c : HeckeCharacter K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : c.conductorExponent v = 0) :
    localModifiedZetaAt v ((v.adicCompletionIntegers K : Set _).indicator 1)
      (c.finiteComponent v) = 1 := by
  rw [coe_adicCompletionIntegers_eq_valuationSubring v, localModifiedZetaAt]
  exact @TauCeti.localModifiedZeta_indicator_integer (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) (c.finiteComponent v)
    ((isUnramifiedLocalChar_finiteComponent_iff c v).mpr hv)

/-- Euler-factor relation at an unramified finite place $v$ of a number field $K$. -/
theorem localModifiedZetaAt_eq_one_sub_mul_localTateZetaAt (c : HeckeCharacter K)
    {v : HeightOneSpectrum (𝓞 K)} {f : v.adicCompletion K → ℂ}
    (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion K))
    (hv : c.conductorExponent v = 0) (hc : 0 < c.shift) {π : (v.adicCompletion K)ˣ}
    (hπ : TauCeti.IsUniformizer (v.adicCompletion K) π) :
    localModifiedZetaAt v f (c.finiteComponent v) =
      (1 - (c.finiteComponent v π : ℂ)) * localTateZetaAt v f (c.finiteComponent v) :=
  @TauCeti.localModifiedZeta_eq_one_sub_mul_localTateZeta (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) f hf (c.finiteComponent v)
    ((isUnramifiedLocalChar_finiteComponent_iff c v).mpr hv)
    (localCharShift_finiteComponent c v ▸ hc) π hπ

/-- At a ramified finite place $v$, the modified local zeta integral equals the local Tate zeta
integral. -/
theorem localModifiedZetaAt_of_ramified (c : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    (f : v.adicCompletion K → ℂ) (hv : c.conductorExponent v ≠ 0) :
    localModifiedZetaAt v f (c.finiteComponent v) = localTateZetaAt v f (c.finiteComponent v) :=
  @TauCeti.localModifiedZeta_of_not_isUnramified (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) f (c.finiteComponent v)
    (mt (isUnramifiedLocalChar_finiteComponent_iff c v).mp hv)

/-- Integrability of the local Tate zeta integrand at a finite place $v$ for a Hecke character $c$
with positive shift and $f \in C_c^\infty(K_v)$. -/
theorem integrable_localTateZetaAt (c : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    {f : v.adicCompletion K → ℂ} (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion K))
    (hc : 0 < c.shift) :
    Integrable (fun u : (v.adicCompletion K)ˣ ↦
      f (u : v.adicCompletion K) * (c.finiteComponent v u : ℂ)) (localMulHaarAt v) :=
  @TauCeti.integrable_localTateZeta (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) f hf (c.finiteComponent v)
    (localCharShift_finiteComponent c v ▸ hc)

private lemma finiteComponent_mul_normPow (c : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    (c * HeckeCharacter.normPow K s).finiteComponent v =
      c.finiteComponent v * TauCeti.localNormPow (v.adicCompletion K) s := by
  rw [HeckeCharacter.finiteComponent_mul, finiteComponent_normPow_eq_localNormPow]

/-- Holomorphy of the twisted local Tate zeta integral $s \mapsto Z_v(f, (c \|\cdot\|^s)_v)$ on
$\{s \in \mathbb{C} \mid -\sigma(c) < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_localTateZetaAt (c : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    {f : v.adicCompletion K → ℂ} (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion K)) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ localTateZetaAt v f ((c * HeckeCharacter.normPow K s).finiteComponent v))
      {s : ℂ | -c.shift < s.re} := by
  simp_rw [finiteComponent_mul_normPow]
  rw [← localCharShift_finiteComponent c v]
  exact @TauCeti.differentiableOn_localTateZeta (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) f hf (c.finiteComponent v)

/-- Holomorphy of the twisted modified local zeta integral
$s \mapsto \widetilde{Z}_v(f, (c \|\cdot\|^s)_v)$ on
$\{s \in \mathbb{C} \mid -\sigma(c) < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_localModifiedZetaAt (c : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    {f : v.adicCompletion K → ℂ} (hf : f ∈ TauCeti.localSchwartz (v.adicCompletion K)) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ localModifiedZetaAt v f ((c * HeckeCharacter.normPow K s).finiteComponent v))
      {s : ℂ | -c.shift < s.re} := by
  simp_rw [finiteComponent_mul_normPow]
  rw [← localCharShift_finiteComponent c v]
  exact @TauCeti.differentiableOn_localModifiedZeta (v.adicCompletion K) _ _ _ _ (borel _)
    (@BorelSpace.mk _ _ (borel _) rfl) f hf (c.finiteComponent v)

end GlobalNumberFields

end TauCeti
