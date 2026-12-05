module

public import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Minkowski
public import PaperLib.AlgebraicGeometry.Arakelov.ThetaRiemannRoch
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Arithmetic Volume, Hilbert–Samuel Asymptotics, and Yuan's Arithmetic Siu Inequality

Over a number field $K$ with ring of integers $\mathcal{O}_K$, group of Arakelov divisors
$\mathrm{Div}_{\mathrm{Ar}}(K)$ (`NumberField.ArakelovDivisor K`), and Arakelov class group
$\widehat{\mathrm{Pic}}(\mathcal{O}_K)$ (`NumberField.ArakelovClassGroup K`), this module develops
the unconditional $d = 0$ ($\overline{\mathrm{Spec}(\mathcal{O}_K)}$, arithmetic dimension $1$)
theory of small-section growth, arithmetic volume, the arithmetic Hilbert–Samuel asymptotic
formula, and X. Yuan's arithmetic Siu inequality following S. Zhang (1995) and X. Yuan (2008).

## Main declarations

- `nfSmallSectionCount`, `nfEffectiveH0`, `IsNefArakelovDivisor`: discrete small-section count,
  effective $\widehat{h}^0_{\mathrm{eff}}$, and nefness $\widehat{\deg}(D) \ge 0$.
- `nfSmallSectionCount_principalDivisor_add`, `nfEffectiveH0_eq_zero_of_degree_neg`,
  `nfSmallSectionCount_nsmul_le_zero_of_degree_eq_zero`: linear-equivalence invariance,
  negative-degree vanishing, and degree-zero rigidity.
- `exists_upper_bound_nfSmallSectionCount_nsmul`, `exists_lower_bound_nfSmallSectionCount_nsmul`,
  `exists_const_nfEffectiveH0_add_le_of_unit_mem`: two-sided exponential section bounds and
  quasi-superadditivity over $K$.
- `nfArithVol`, `nfClassArithVol`, `tendsto_nfEffectiveH0_div`, `nfArithVol_eq_limsup`,
  `nfArithVol_eq_degree_of_isNef`: arithmetic volume, class-group descent, and 1D Hilbert–Samuel.
- `nfArithVol_pos_iff_exists_exp_growth`, `arithmetic_siu_inequality`,
  `nfArithVol_sub_pos_of_degree_lt`, `exists_exp_globalSections_sub_of_degree_lt`: bigness
  criterion and Yuan's $d = 0$ arithmetic Siu inequality.
- `isNefArakelovDivisor_zero_rat`, `isNefArakelovDivisor_ofInfinite_one_rat`,
  `nfSmallSectionCount_nsmul_ofInfinite_rat`, `exists_not_isNef_nfArithVol_ne_degree_rat`:
  concrete $\mathbb{Q}$ witnesses, exact $2 \lfloor e^{m c} \rfloor_+ + 1$ formula, and sharpness.
-/

@[expose] public section

open IsDedekindDomain NumberField Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Arakelov.NumberFieldVolume

/-! ### Part 1: Effective Arakelov $\widehat{h}^0$, Small Sections, and Nef Divisors -/

section SmallSectionsAndNef
variable {K : Type*} [Field K] [NumberField K]

/-- Finite cardinality $N^0_{\mathrm{Ar}}(D) := \lvert H^0_{\mathrm{Ar}}(D) \rvert$ of small global
sections of an Arakelov divisor $D$. -/
noncomputable def nfSmallSectionCount (D : ArakelovDivisor K) : ℕ := Nat.card D.globalSections

/-- Definitional unfolding of `nfSmallSectionCount D` as `Nat.card D.globalSections`. -/
@[simp] lemma nfSmallSectionCount_def (D : ArakelovDivisor K) :
    nfSmallSectionCount D = Nat.card D.globalSections := rfl

/-- Effective Arakelov $h^0$ invariant $\log \lvert H^0_{\mathrm{Ar}}(D) \rvert$. -/
noncomputable def nfEffectiveH0 (D : ArakelovDivisor K) : ℝ :=
  Real.log (nfSmallSectionCount D : ℝ)

/-- Definitional unfolding of `nfEffectiveH0 D` via `nfSmallSectionCount D`. -/
lemma nfEffectiveH0_def (D : ArakelovDivisor K) :
    nfEffectiveH0 D = Real.log (nfSmallSectionCount D : ℝ) := rfl

/-- Simp unfolding of `nfEffectiveH0 D` as $\log \lvert H^0_{\mathrm{Ar}}(D) \rvert$. -/
@[simp] lemma nfEffectiveH0_apply (D : ArakelovDivisor K) :
    nfEffectiveH0 D = Real.log (Nat.card D.globalSections : ℝ) := rfl

/-- An Arakelov divisor $D$ is *nef* if $\widehat{\deg}(D) \ge 0$. -/
def IsNefArakelovDivisor (D : ArakelovDivisor K) : Prop := 0 ≤ D.degree

/-- Definitional equality `IsNefArakelovDivisor D = (0 ≤ D.degree)`. -/
lemma isNefArakelovDivisor_def (D : ArakelovDivisor K) :
    IsNefArakelovDivisor D = (0 ≤ D.degree) := rfl

/-- Characterization `IsNefArakelovDivisor D ↔ 0 ≤ D.degree`. -/
@[simp] lemma isNefArakelovDivisor_iff (D : ArakelovDivisor K) :
    IsNefArakelovDivisor D ↔ 0 ≤ D.degree := Iff.rfl

/-- Every Arakelov divisor has at least one small global section ($0 \in H^0_{\mathrm{Ar}}(D)$). -/
theorem one_le_nfSmallSectionCount (D : ArakelovDivisor K) : 1 ≤ nfSmallSectionCount D := by
  rw [nfSmallSectionCount_def]
  exact ArakelovDivisor.one_le_natCard_globalSections D

/-- Strict positivity $N^0_{\mathrm{Ar}}(D) > 0$ of the small-section count. -/
theorem nfSmallSectionCount_pos (D : ArakelovDivisor K) : 0 < nfSmallSectionCount D :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_nfSmallSectionCount D)

/-- Nonnegativity $\widehat{h}^0_{\mathrm{eff}}(D) \ge 0$ of effective $\widehat{h}^0$. -/
theorem nfEffectiveH0_nonneg (D : ArakelovDivisor K) : 0 ≤ nfEffectiveH0 D := by
  rw [nfEffectiveH0_def]
  exact Real.log_nonneg (by exact_mod_cast one_le_nfSmallSectionCount D)

/-- Monotonicity of `nfSmallSectionCount` with respect to the order on Arakelov divisors. -/
theorem nfSmallSectionCount_mono {D E : ArakelovDivisor K} (h : D ≤ E) :
    nfSmallSectionCount D ≤ nfSmallSectionCount E := by
  have hfin : Finite E.globalSections := E.finite_globalSections.to_subtype
  rw [nfSmallSectionCount_def, nfSmallSectionCount_def]
  exact Nat.card_le_card_of_injective
    (Set.inclusion (ArakelovDivisor.globalSections_mono h)) (Set.inclusion_injective _)

/-- Monotonicity of `nfEffectiveH0` with respect to the order on Arakelov divisors. -/
theorem nfEffectiveH0_mono {D E : ArakelovDivisor K} (h : D ≤ E) :
    nfEffectiveH0 D ≤ nfEffectiveH0 E := by
  rw [nfEffectiveH0_def, nfEffectiveH0_def]
  exact Real.log_le_log (by exact_mod_cast nfSmallSectionCount_pos D)
    (by exact_mod_cast nfSmallSectionCount_mono h)

/-- Every effective Arakelov divisor ($0 \le D$) is nef. -/
theorem isNefArakelovDivisor_of_isEffective {D : ArakelovDivisor K} (hD : D.IsEffective) :
    IsNefArakelovDivisor D := by
  rw [isNefArakelovDivisor_iff, ← map_zero (ArakelovDivisor.degree (K := K))]
  exact ArakelovDivisor.degree_mono ((ArakelovDivisor.isEffective_iff_nonneg D).mp hD)

/-- Nef Arakelov divisors are closed under addition. -/
theorem IsNefArakelovDivisor.add {D E : ArakelovDivisor K}
    (hD : IsNefArakelovDivisor D) (hE : IsNefArakelovDivisor E) :
    IsNefArakelovDivisor (D + E) := by
  rw [isNefArakelovDivisor_iff, map_add]
  exact add_nonneg ((isNefArakelovDivisor_iff D).mp hD) ((isNefArakelovDivisor_iff E).mp hE)

/-- Nef Arakelov divisors are closed under natural-number scalar multiples. -/
theorem IsNefArakelovDivisor.nsmul {D : ArakelovDivisor K}
    (hD : IsNefArakelovDivisor D) (m : ℕ) : IsNefArakelovDivisor (m • D) := by
  rw [isNefArakelovDivisor_iff, map_nsmul, nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg m) ((isNefArakelovDivisor_iff D).mp hD)

private lemma inv_coe_mem_globalSections_principalDivisor (f : Kˣ) :
    ((f⁻¹ : Kˣ) : K) ∈ (ArakelovDivisor.principalDivisor f).globalSections := by
  rw [ArakelovDivisor.coe_mem_globalSections_iff, ← ArakelovDivisor.principalDivisor_mul,
    inv_mul_cancel, ArakelovDivisor.principalDivisor_one]

private noncomputable def globalSectionsPrincipalAddEquiv (f : Kˣ) (D : ArakelovDivisor K) :
    D.globalSections ≃ (ArakelovDivisor.principalDivisor f + D).globalSections where
  toFun g := ⟨((f⁻¹ : Kˣ) : K) * g.1,
    ArakelovDivisor.mul_mem_globalSections (inv_coe_mem_globalSections_principalDivisor f) g.2⟩
  invFun h := ⟨(f : K) * h.1, by
    have hf_mem : (f : K) ∈ (ArakelovDivisor.principalDivisor f⁻¹).globalSections := by
      simpa using inv_coe_mem_globalSections_principalDivisor f⁻¹
    have hprod := ArakelovDivisor.mul_mem_globalSections hf_mem h.2
    have hsum : ArakelovDivisor.principalDivisor f⁻¹ +
        (ArakelovDivisor.principalDivisor f + D) = D := by
      rw [← add_assoc, ← ArakelovDivisor.principalDivisor_mul, inv_mul_cancel,
        ArakelovDivisor.principalDivisor_one, zero_add]
    rwa [hsum] at hprod⟩
  left_inv g := Subtype.ext <| by
    change (f : K) * (((f⁻¹ : Kˣ) : K) * g.1) = g.1
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  right_inv h := Subtype.ext <| by
    change ((f⁻¹ : Kˣ) : K) * ((f : K) * h.1) = h.1
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- Linear-equivalence invariance of `nfSmallSectionCount` under left principal shift. -/
theorem nfSmallSectionCount_principalDivisor_add (f : Kˣ) (D : ArakelovDivisor K) :
    nfSmallSectionCount (ArakelovDivisor.principalDivisor f + D) = nfSmallSectionCount D := by
  rw [nfSmallSectionCount_def, nfSmallSectionCount_def]
  exact (Nat.card_congr (globalSectionsPrincipalAddEquiv f D)).symm

/-- Linear-equivalence invariance of `nfSmallSectionCount` under right principal shift. -/
theorem nfSmallSectionCount_add_principalDivisor (D : ArakelovDivisor K) (f : Kˣ) :
    nfSmallSectionCount (D + ArakelovDivisor.principalDivisor f) = nfSmallSectionCount D := by
  rw [add_comm, nfSmallSectionCount_principalDivisor_add]

/-- Linearly equivalent Arakelov divisors have equal small-section counts. -/
theorem nfSmallSectionCount_eq_of_linearlyEquivalent {D E : ArakelovDivisor K}
    (h : D.LinearlyEquivalent E) : nfSmallSectionCount D = nfSmallSectionCount E := by
  obtain ⟨f, hf⟩ := ArakelovDivisor.linearlyEquivalent_iff.mp h
  have hD : D = ArakelovDivisor.principalDivisor f + E := eq_add_of_sub_eq hf.symm
  rw [hD, nfSmallSectionCount_principalDivisor_add]

/-- Linear-equivalence invariance of `nfEffectiveH0` under left principal shift. -/
theorem nfEffectiveH0_principalDivisor_add (f : Kˣ) (D : ArakelovDivisor K) :
    nfEffectiveH0 (ArakelovDivisor.principalDivisor f + D) = nfEffectiveH0 D := by
  rw [nfEffectiveH0_def, nfEffectiveH0_def, nfSmallSectionCount_principalDivisor_add]

/-- Linear-equivalence invariance of `nfEffectiveH0` under right principal shift. -/
theorem nfEffectiveH0_add_principalDivisor (D : ArakelovDivisor K) (f : Kˣ) :
    nfEffectiveH0 (D + ArakelovDivisor.principalDivisor f) = nfEffectiveH0 D := by
  rw [add_comm, nfEffectiveH0_principalDivisor_add]

/-- Linearly equivalent Arakelov divisors have equal effective $\widehat{h}^0$. -/
theorem nfEffectiveH0_eq_of_linearlyEquivalent {D E : ArakelovDivisor K}
    (h : D.LinearlyEquivalent E) : nfEffectiveH0 D = nfEffectiveH0 E := by
  rw [nfEffectiveH0_def, nfEffectiveH0_def, nfSmallSectionCount_eq_of_linearlyEquivalent h]

/-- Multiplication by a nonzero section $f_0 \in H^0_{\mathrm{Ar}}(D) \setminus \{0\}$ injects
$H^0_{\mathrm{Ar}}(E)$ into $H^0_{\mathrm{Ar}}(D + E)$. -/
theorem nfSmallSectionCount_le_add_left_of_unit_mem {D : ArakelovDivisor K}
    (E : ArakelovDivisor K) {f₀ : Kˣ} (hf₀ : (f₀ : K) ∈ D.globalSections) :
    nfSmallSectionCount E ≤ nfSmallSectionCount (D + E) := by
  have hfin : Finite (D + E).globalSections := (D + E).finite_globalSections.to_subtype
  let mulMap : E.globalSections → (D + E).globalSections :=
    fun g ↦ ⟨(f₀ : K) * g.1, ArakelovDivisor.mul_mem_globalSections hf₀ g.2⟩
  have hmul_inj : Function.Injective mulMap := fun g₁ g₂ heq ↦
    Subtype.ext
      (mul_right_injective₀ f₀.ne_zero (congrArg (fun x : (D + E).globalSections ↦ x.1) heq))
  rw [nfSmallSectionCount_def, nfSmallSectionCount_def]
  exact Nat.card_le_card_of_injective mulMap hmul_inj

/-- Symmetric section-multiplication bound when $E$ admits a nonzero global section. -/
theorem nfSmallSectionCount_le_add_right_of_unit_mem (D : ArakelovDivisor K)
    {E : ArakelovDivisor K} {g₀ : Kˣ} (hg₀ : (g₀ : K) ∈ E.globalSections) :
    nfSmallSectionCount D ≤ nfSmallSectionCount (D + E) := by
  rw [add_comm]
  exact nfSmallSectionCount_le_add_left_of_unit_mem D hg₀

/-- Logarithmic section-multiplication bound when $D$ admits a nonzero global section. -/
theorem nfEffectiveH0_le_add_left_of_unit_mem {D : ArakelovDivisor K}
    (E : ArakelovDivisor K) {f₀ : Kˣ} (hf₀ : (f₀ : K) ∈ D.globalSections) :
    nfEffectiveH0 E ≤ nfEffectiveH0 (D + E) := by
  rw [nfEffectiveH0_def, nfEffectiveH0_def]
  exact Real.log_le_log (by exact_mod_cast nfSmallSectionCount_pos E)
    (by exact_mod_cast nfSmallSectionCount_le_add_left_of_unit_mem E hf₀)

/-- Symmetric logarithmic section-multiplication bound when $E$ admits a nonzero section. -/
theorem nfEffectiveH0_le_add_right_of_unit_mem (D : ArakelovDivisor K)
    {E : ArakelovDivisor K} {g₀ : Kˣ} (hg₀ : (g₀ : K) ∈ E.globalSections) :
    nfEffectiveH0 D ≤ nfEffectiveH0 (D + E) := by
  rw [add_comm]
  exact nfEffectiveH0_le_add_left_of_unit_mem D hg₀

/-- Negative-degree vanishing: if $\widehat{\deg}(D) < 0$, then $N^0_{\mathrm{Ar}}(D) = 1$. -/
theorem nfSmallSectionCount_eq_one_of_degree_neg {D : ArakelovDivisor K} (h : D.degree < 0) :
    nfSmallSectionCount D = 1 := by
  rw [nfSmallSectionCount_def, ArakelovDivisor.globalSections_eq_singleton_zero_of_degree_neg h,
    Nat.card_coe_set_eq, Set.ncard_singleton]

/-- Negative-degree vanishing of effective $\widehat{h}^0$. -/
theorem nfEffectiveH0_eq_zero_of_degree_neg {D : ArakelovDivisor K} (h : D.degree < 0) :
    nfEffectiveH0 D = 0 := by
  rw [nfEffectiveH0_def, nfSmallSectionCount_eq_one_of_degree_neg h, Nat.cast_one, Real.log_one]
end SmallSectionsAndNef

section NefUniversalProducers
variable (K : Type*) [Field K] [NumberField K]
/-- The zero Arakelov divisor on $\overline{\mathrm{Spec}(\mathcal{O}_K)}$ is nef. -/
theorem isNefArakelovDivisor_zero : IsNefArakelovDivisor (0 : ArakelovDivisor K) := by
  rw [isNefArakelovDivisor_iff, map_zero]

/-- The canonical Arakelov divisor $K_{\mathrm{Ar}}$ is nef over every number field $K$. -/
theorem isNefArakelovDivisor_canonicalDivisor :
    IsNefArakelovDivisor (ArakelovDivisor.canonicalDivisor K) :=
  isNefArakelovDivisor_of_isEffective ArakelovDivisor.isEffective_canonicalDivisor
end NefUniversalProducers

/-! ### Part 2: Degree-Zero Rigidity and Sublinear Vanishing -/

section DegreeZeroRigidity
variable {K : Type*} [Field K] [NumberField K]

/-- Degree-zero rigidity: if $\widehat{\deg}(D) = 0$, then
$N^0_{\mathrm{Ar}}(D) \le N^0_{\mathrm{Ar}}(0)$. -/
theorem nfSmallSectionCount_le_zero_of_degree_eq_zero {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) :
    nfSmallSectionCount D ≤ nfSmallSectionCount (0 : ArakelovDivisor K) := by
  by_cases hnz : ∃ f : K, f ∈ D.globalSections ∧ f ≠ 0
  · obtain ⟨x, hx_mem, hx_ne⟩ := hnz
    let f₀ : Kˣ := Units.mk0 x hx_ne
    have hf₀_mem : (f₀ : K) ∈ D.globalSections := hx_mem
    have hD_eq : D = ArakelovDivisor.principalDivisor f₀⁻¹ + 0 := by
      rw [add_zero, ArakelovDivisor.principalDivisor_inv]
      exact ArakelovDivisor.eq_neg_principalDivisor_of_degree_eq_zero hdeg hf₀_mem
    rw [hD_eq, nfSmallSectionCount_principalDivisor_add]
  · push Not at hnz
    have hsing : D.globalSections = {0} := by
      ext x
      rw [Set.mem_singleton_iff]
      exact ⟨fun hx ↦ hnz x hx, fun hx ↦ hx ▸ D.zero_mem_globalSections⟩
    rw [nfSmallSectionCount_def, hsing, Nat.card_coe_set_eq, Set.ncard_singleton]
    exact one_le_nfSmallSectionCount (0 : ArakelovDivisor K)

/-- Uniform degree-zero section bound along all multiples $m D$. -/
theorem nfSmallSectionCount_nsmul_le_zero_of_degree_eq_zero {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) (m : ℕ) :
    nfSmallSectionCount (m • D) ≤ nfSmallSectionCount (0 : ArakelovDivisor K) := by
  apply nfSmallSectionCount_le_zero_of_degree_eq_zero
  rw [map_nsmul, hdeg, smul_zero]

/-- Uniform logarithmic degree-zero bound for all multiples $m D$. -/
theorem nfEffectiveH0_nsmul_le_zero_of_degree_eq_zero {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) (m : ℕ) :
    nfEffectiveH0 (m • D) ≤ nfEffectiveH0 (0 : ArakelovDivisor K) := by
  rw [nfEffectiveH0_def, nfEffectiveH0_def]
  exact Real.log_le_log (by exact_mod_cast nfSmallSectionCount_pos (m • D))
    (by exact_mod_cast nfSmallSectionCount_nsmul_le_zero_of_degree_eq_zero hdeg m)

/-- Sublinear asymptotic vanishing for degree-zero Arakelov divisors. -/
theorem tendsto_nfEffectiveH0_div_of_degree_eq_zero {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) :
    Filter.Tendsto (fun m : ℕ ↦ nfEffectiveH0 (m • D) / (m : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (nfEffectiveH0 (0 : ArakelovDivisor K)))
    (fun m ↦ div_nonneg (nfEffectiveH0_nonneg (m • D)) (Nat.cast_nonneg m))
    (fun m ↦ div_le_div_of_nonneg_right
      (nfEffectiveH0_nsmul_le_zero_of_degree_eq_zero hdeg m) (Nat.cast_nonneg m))

/-- Asymptotic vanishing for negative-degree Arakelov divisors. -/
theorem tendsto_nfEffectiveH0_div_of_degree_neg {D : ArakelovDivisor K} (hdeg : D.degree < 0) :
    Filter.Tendsto (fun m : ℕ ↦ nfEffectiveH0 (m • D) / (m : ℝ)) Filter.atTop (nhds 0) := by
  have hzero : ∀ m : ℕ, nfEffectiveH0 (m • D) / (m : ℝ) = 0 := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hm_deg : (m • D).degree < 0 := by
        rw [map_nsmul, nsmul_eq_mul]
        exact mul_neg_of_pos_of_neg hm_pos hdeg
      rw [nfEffectiveH0_eq_zero_of_degree_neg hm_deg, zero_div]
  exact tendsto_const_nhds.congr fun m ↦ (hzero m).symm
end DegreeZeroRigidity

/-! ### Part 3: Two-Sided Exponential Section Bounds over Any Number Field $K$ -/

section FieldSectionConstants
variable (K : Type*) [Field K] [NumberField K]
private noncomputable def minkowskiThreshold : ℝ :=
  (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
    (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi)

private lemma abs_discr_real_pos : 0 < |(NumberField.discr K : ℝ)| := by
  have hone : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
  linarith

private noncomputable def upperSectionConst : ℝ :=
  Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) *
    (ArakelovDivisor.canonicalDivisor K).thetaCount / Real.sqrt |(NumberField.discr K : ℝ)|

private lemma upperSectionConst_pos : 0 < upperSectionConst K :=
  div_pos (mul_pos (Real.exp_pos _)
    (ArakelovDivisor.thetaCount_pos (ArakelovDivisor.canonicalDivisor K)))
    (Real.sqrt_pos.mpr (abs_discr_real_pos K))

private noncomputable def ringOfIntegersBasisBound : ℝ :=
  1 + ∑ w : InfinitePlace K, ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
    w (algebraMap (𝓞 K) K (RingOfIntegers.basis K i))

private lemma one_le_ringOfIntegersBasisBound : 1 ≤ ringOfIntegersBasisBound K := by
  dsimp only [ringOfIntegersBasisBound]
  have hnn : 0 ≤ ∑ w : InfinitePlace K, ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
      w (algebraMap (𝓞 K) K (RingOfIntegers.basis K i)) :=
    Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg w _
  linarith

private lemma ringOfIntegersBasisBound_pos : 0 < ringOfIntegersBasisBound K :=
  zero_lt_one.trans_le (one_le_ringOfIntegersBasisBound K)

private noncomputable def lowerSectionConst : ℝ :=
  (ringOfIntegersBasisBound K)⁻¹ ^ Module.finrank ℚ K * Real.exp (-minkowskiThreshold K)

private lemma lowerSectionConst_pos : 0 < lowerSectionConst K :=
  mul_pos (pow_pos (inv_pos.mpr (ringOfIntegersBasisBound_pos K)) _) (Real.exp_pos _)
end FieldSectionConstants

section ExponentialSectionBounds
variable {K : Type*} [Field K] [NumberField K]

private lemma exists_principalDivisor_add_ge_ofInfinite (E : ArakelovDivisor K) :
    ∃ f : Kˣ,
      ArakelovDivisor.ofInfinite
          (fun _ : InfinitePlace K ↦
            (E.degree - minkowskiThreshold K) / (Module.finrank ℚ K : ℝ)) ≤
        ArakelovDivisor.principalDivisor f + E := by
  set t : ℝ := (E.degree - minkowskiThreshold K) / (Module.finrank ℚ K : ℝ)
  let U : ArakelovDivisor K := ArakelovDivisor.ofInfinite fun _ : InfinitePlace K ↦ t
  have hdeg_EU : minkowskiThreshold K ≤ (E - U).degree := by
    have hU : U.degree = E.degree - minkowskiThreshold K := by
      rw [ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
        InfinitePlace.sum_mult_eq,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
    rw [map_sub, hU]
    linarith
  obtain ⟨f, hf_eff⟩ := ArakelovDivisor.exists_isEffective_principalDivisor_add_of_le_degree hdeg_EU
  refine ⟨f, ?_⟩
  have hnonneg : 0 ≤ ArakelovDivisor.principalDivisor f + (E - U) :=
    (ArakelovDivisor.isEffective_iff_nonneg _).mp hf_eff
  rw [← add_sub_assoc] at hnonneg
  exact sub_nonneg.mp hnonneg

private lemma nfSmallSectionCount_le_upperSectionConst_mul_exp_of_nonneg_add
    {E : ArakelovDivisor K} {f : Kˣ} (hf : 0 ≤ ArakelovDivisor.principalDivisor f + E) :
    (nfSmallSectionCount E : ℝ) ≤ upperSectionConst K * Real.exp E.degree := by
  have hle_div : (ArakelovDivisor.canonicalDivisor K - E) -
      ArakelovDivisor.principalDivisor f ≤ ArakelovDivisor.canonicalDivisor K := by
    have hrew : (ArakelovDivisor.canonicalDivisor K - E) - ArakelovDivisor.principalDivisor f =
        ArakelovDivisor.canonicalDivisor K - (ArakelovDivisor.principalDivisor f + E) := by abel
    rw [hrew]
    exact sub_le_self _ hf
  have hres : (ArakelovDivisor.canonicalDivisor K - E).thetaCount ≤
      (ArakelovDivisor.canonicalDivisor K).thetaCount := by
    rw [← ArakelovDivisor.thetaCount_sub_principalDivisor
      (ArakelovDivisor.canonicalDivisor K - E) f]
    exact ArakelovDivisor.thetaCount_mono hle_div
  have hdisc := ArakelovDivisor.exp_neg_pi_finrank_mul_natCard_globalSections_le_thetaCount E
  have hcard_le : (nfSmallSectionCount E : ℝ) ≤
      Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) * E.thetaCount := by
    rw [nfSmallSectionCount_def]
    have hmul := mul_le_mul_of_nonneg_left hdisc
      (Real.exp_nonneg (Real.pi * (Module.finrank ℚ K : ℝ)))
    have hcancel : Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) *
        Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ)) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    calc (Nat.card E.globalSections : ℝ)
        = (Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) *
            Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ))) *
            (Nat.card E.globalSections : ℝ) := by rw [hcancel, one_mul]
      _ = Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) *
            (Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ)) *
              (Nat.card E.globalSections : ℝ)) := by ring
      _ ≤ Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) * E.thetaCount := hmul
  have hsqrt_pos : 0 < Real.sqrt |(NumberField.discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_discr_real_pos K)
  calc (nfSmallSectionCount E : ℝ)
      ≤ Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) * E.thetaCount := hcard_le
    _ = Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) *
          (Real.exp E.degree / Real.sqrt |(NumberField.discr K : ℝ)| *
            (ArakelovDivisor.canonicalDivisor K - E).thetaCount) := by
        rw [ArakelovDivisor.thetaCount_eq_exp_degree_div_sqrt_discr_mul E]
    _ ≤ Real.exp (Real.pi * (Module.finrank ℚ K : ℝ)) *
          (Real.exp E.degree / Real.sqrt |(NumberField.discr K : ℝ)| *
            (ArakelovDivisor.canonicalDivisor K).thetaCount) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hres (div_nonneg (Real.exp_nonneg _) hsqrt_pos.le))
          (Real.exp_nonneg _)
    _ = upperSectionConst K * Real.exp E.degree := by
        dsimp only [upperSectionConst]
        ring

/-- **Exponential Upper Bound on Small Sections**: if $\widehat{\deg}(D) > 0$, then
$N^0_{\mathrm{Ar}}(m D) \le C_{\mathrm{up}} \exp(m \widehat{\deg}(D))$ eventually along `atTop`. -/
theorem exists_upper_bound_nfSmallSectionCount_nsmul
    {D : ArakelovDivisor K} (hpos : 0 < D.degree) :
    ∃ C_up > 0, ∀ᶠ m : ℕ in Filter.atTop,
      (nfSmallSectionCount (m • D) : ℝ) ≤ C_up * Real.exp ((m : ℝ) * D.degree) := by
  refine ⟨upperSectionConst K, upperSectionConst_pos K, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨⌈minkowskiThreshold K / D.degree⌉₊, fun m hm ↦ ?_⟩
  have hm_deg : minkowskiThreshold K ≤ (m • D).degree := by
    have hdiv : minkowskiThreshold K / D.degree ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    have hmul := (div_le_iff₀ hpos).mp hdiv
    rw [map_nsmul, nsmul_eq_mul]
    linarith
  obtain ⟨f, hf⟩ := exists_principalDivisor_add_ge_ofInfinite (m • D)
  have ht_nn : 0 ≤ ((m • D).degree - minkowskiThreshold K) / (Module.finrank ℚ K : ℝ) :=
    div_nonneg (sub_nonneg.mpr hm_deg) (Nat.cast_nonneg _)
  have hU_nn : (0 : ArakelovDivisor K) ≤ ArakelovDivisor.ofInfinite fun _ : InfinitePlace K ↦
      ((m • D).degree - minkowskiThreshold K) / (Module.finrank ℚ K : ℝ) :=
    ArakelovDivisor.le_def.mpr ⟨fun _ ↦ by simp, fun _ ↦ ht_nn⟩
  have hbound := nfSmallSectionCount_le_upperSectionConst_mul_exp_of_nonneg_add (hU_nn.trans hf)
  rwa [map_nsmul, nsmul_eq_mul] at hbound

private lemma sum_basis_place_le_ringOfIntegersBasisBound (w : InfinitePlace K) :
    (∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
        w (algebraMap (𝓞 K) K (RingOfIntegers.basis K i))) ≤ ringOfIntegersBasisBound K := by
  have hle : (∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
        w (algebraMap (𝓞 K) K (RingOfIntegers.basis K i))) ≤
      ∑ v : InfinitePlace K, ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
        v (algebraMap (𝓞 K) K (RingOfIntegers.basis K i)) :=
    Finset.single_le_sum
      (f := fun v : InfinitePlace K ↦ ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
        v (algebraMap (𝓞 K) K (RingOfIntegers.basis K i)))
      (fun v _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg v _) (Finset.mem_univ w)
  dsimp only [ringOfIntegersBasisBound]
  linarith

private lemma pow_exp_div_le_nfSmallSectionCount_ofInfinite (t : ℝ) :
    (Real.exp t / ringOfIntegersBasisBound K) ^ Module.finrank ℚ K ≤
      (nfSmallSectionCount (ArakelovDivisor.ofInfinite fun _ : InfinitePlace K ↦ t) : ℝ) := by
  let b := RingOfIntegers.basis K
  let B := ringOfIntegersBasisBound K
  have hB_pos : 0 < B := ringOfIntegersBasisBound_pos K
  let N : ℕ := ⌊Real.exp t / B⌋₊
  let U : ArakelovDivisor K := ArakelovDivisor.ofInfinite fun _ : InfinitePlace K ↦ t
  have hN_le : (N : ℝ) ≤ Real.exp t / B :=
    Nat.floor_le (div_nonneg (Real.exp_nonneg t) hB_pos.le)
  let gridElem : (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Fin (N + 1)) → 𝓞 K :=
    fun c ↦ b.equivFun.symm fun i ↦ ((c i : ℕ) : ℤ)
  have hgrid_mem : ∀ c : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Fin (N + 1),
      algebraMap (𝓞 K) K (gridElem c) ∈ U.globalSections := fun c ↦ by
    rw [ArakelovDivisor.mem_globalSections]
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [ArakelovDivisor.fractionalIdeal_ofInfinite, Units.val_one, FractionalIdeal.mem_one_iff]
      exact ⟨gridElem c, rfl⟩
    · rw [ArakelovDivisor.archNormAt_def, ArakelovDivisor.ofInfinite_infPart]
      have hsum_eq : gridElem c =
          ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K), ((c i : ℕ) : ℤ) • b i :=
        b.equivFun_symm_apply _
      have hw_le : w (algebraMap (𝓞 K) K (gridElem c)) ≤ Real.exp t := by
        rw [hsum_eq, map_sum, ← InfinitePlace.norm_embedding_eq, map_sum]
        calc ‖∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
                w.embedding (algebraMap (𝓞 K) K (((c i : ℕ) : ℤ) • b i))‖
            ≤ ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
                ‖w.embedding (algebraMap (𝓞 K) K (((c i : ℕ) : ℤ) • b i))‖ := norm_sum_le _ _
          _ = ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
                ((c i : ℕ) : ℝ) * w (algebraMap (𝓞 K) K (b i)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast, map_mul, map_natCast,
                  norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq]
          _ ≤ ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
                (Real.exp t / B) * w (algebraMap (𝓞 K) K (b i)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                ((show ((c i : ℕ) : ℝ) ≤ (N : ℝ) from
                  Nat.cast_le.mpr (Nat.lt_succ_iff.mp (c i).isLt)).trans hN_le)
                (apply_nonneg w _)
          _ = (Real.exp t / B) * ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
                w (algebraMap (𝓞 K) K (b i)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (Real.exp t / B) * B :=
              mul_le_mul_of_nonneg_left (sum_basis_place_le_ringOfIntegersBasisBound w)
                (div_nonneg (Real.exp_nonneg t) hB_pos.le)
          _ = Real.exp t := div_mul_cancel₀ (Real.exp t) hB_pos.ne'
      calc w (algebraMap (𝓞 K) K (gridElem c)) * Real.exp (-t)
          ≤ Real.exp t * Real.exp (-t) := mul_le_mul_of_nonneg_right hw_le (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let gridMap : (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Fin (N + 1)) → U.globalSections :=
    fun c ↦ ⟨algebraMap (𝓞 K) K (gridElem c), hgrid_mem c⟩
  have hgrid_inj : Function.Injective gridMap := fun c₁ c₂ heq ↦ by
    have hK : algebraMap (𝓞 K) K (gridElem c₁) = algebraMap (𝓞 K) K (gridElem c₂) :=
      congrArg (fun x : U.globalSections ↦ x.1) heq
    have hfun : (fun i ↦ ((c₁ i : ℕ) : ℤ)) = (fun i ↦ ((c₂ i : ℕ) : ℤ)) :=
      b.equivFun.symm.injective (IsFractionRing.injective (𝓞 K) K hK)
    funext i
    exact Fin.ext (Int.ofNat.inj (congrFun hfun i))
  have hfin_U : Finite U.globalSections := U.finite_globalSections.to_subtype
  have hcard_nat : (N + 1) ^ Module.finrank ℚ K ≤ nfSmallSectionCount U := by
    have hdom_card : Nat.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Fin (N + 1)) =
        (N + 1) ^ Module.finrank ℚ K := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Module.finrank_eq_card_basis b, RingOfIntegers.rank K]
    rw [nfSmallSectionCount_def, ← hdom_card]
    exact Nat.card_le_card_of_injective gridMap hgrid_inj
  have hlt_N1 : Real.exp t / B ≤ ((N + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one (Real.exp t / B)).le
  calc (Real.exp t / B) ^ Module.finrank ℚ K
      ≤ ((N + 1 : ℕ) : ℝ) ^ Module.finrank ℚ K :=
        pow_le_pow_left₀ (div_nonneg (Real.exp_nonneg t) hB_pos.le) hlt_N1 _
    _ = (((N + 1) ^ Module.finrank ℚ K : ℕ) : ℝ) := (Nat.cast_pow (N + 1) _).symm
    _ ≤ (nfSmallSectionCount U : ℝ) := by exact_mod_cast hcard_nat

private lemma lowerSectionConst_mul_exp_le_nfSmallSectionCount (E : ArakelovDivisor K) :
    lowerSectionConst K * Real.exp E.degree ≤ (nfSmallSectionCount E : ℝ) := by
  obtain ⟨f, hf⟩ := exists_principalDivisor_add_ge_ofInfinite E
  set t : ℝ := (E.degree - minkowskiThreshold K) / (Module.finrank ℚ K : ℝ)
  have hmono : nfSmallSectionCount (ArakelovDivisor.ofInfinite fun _ : InfinitePlace K ↦ t) ≤
      nfSmallSectionCount E := by
    rw [← nfSmallSectionCount_principalDivisor_add f E]
    exact nfSmallSectionCount_mono hf
  have hgrid := pow_exp_div_le_nfSmallSectionCount_ofInfinite (K := K) t
  have hexp_nt : (Real.exp t) ^ Module.finrank ℚ K =
      Real.exp (-minkowskiThreshold K) * Real.exp E.degree := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),
      ← Real.exp_add]
    congr 1
    ring
  have hpow : (Real.exp t / ringOfIntegersBasisBound K) ^ Module.finrank ℚ K =
      lowerSectionConst K * Real.exp E.degree := by
    rw [div_eq_mul_inv, mul_comm (Real.exp t), mul_pow, hexp_nt]
    dsimp only [lowerSectionConst]
    ring
  exact (hpow ▸ hgrid).trans (by exact_mod_cast hmono)

/-- **Uniform Exponential Lower Bound on Small Sections** over $K$. -/
theorem exists_pos_mul_exp_degree_le_nfSmallSectionCount :
    ∃ c_lo > 0, ∀ E : ArakelovDivisor K,
      c_lo * Real.exp E.degree ≤ (nfSmallSectionCount E : ℝ) :=
  ⟨lowerSectionConst K, lowerSectionConst_pos K, lowerSectionConst_mul_exp_le_nfSmallSectionCount⟩

/-- **Asymptotic Exponential Lower Bound on Small Sections** along `atTop`. -/
theorem exists_lower_bound_nfSmallSectionCount_nsmul (D : ArakelovDivisor K) :
    ∃ c_lo > 0, ∀ᶠ m : ℕ in Filter.atTop,
      c_lo * Real.exp ((m : ℝ) * D.degree) ≤ (nfSmallSectionCount (m • D) : ℝ) := by
  refine ⟨lowerSectionConst K, lowerSectionConst_pos K, Filter.Eventually.of_forall fun m ↦ ?_⟩
  have h := lowerSectionConst_mul_exp_le_nfSmallSectionCount (m • D)
  rwa [map_nsmul, nsmul_eq_mul] at h

/-- **Quantitative Quasi-Superadditivity of Effective $\widehat{h}^0$**. -/
theorem exists_const_nfEffectiveH0_add_le_of_unit_mem :
    ∃ A_K ≥ 0, ∀ (D E : ArakelovDivisor K) (f₀ g₀ : Kˣ),
      (f₀ : K) ∈ D.globalSections → (g₀ : K) ∈ E.globalSections →
        nfEffectiveH0 D + nfEffectiveH0 E ≤ nfEffectiveH0 (D + E) + A_K := by
  let A_K : ℝ := max 0 (2 * Real.log (upperSectionConst K) - Real.log (lowerSectionConst K))
  have hup_log : ∀ (X : ArakelovDivisor K) (u : Kˣ), (u : K) ∈ X.globalSections →
      nfEffectiveH0 X ≤ Real.log (upperSectionConst K) + X.degree := fun X u hu ↦ by
    have hle := nfSmallSectionCount_le_upperSectionConst_mul_exp_of_nonneg_add
      ((ArakelovDivisor.coe_mem_globalSections_iff X u).mp hu)
    have hlog := Real.log_le_log (by exact_mod_cast nfSmallSectionCount_pos X) hle
    rw [Real.log_mul (upperSectionConst_pos K).ne' (Real.exp_pos X.degree).ne',
      Real.log_exp, ← nfEffectiveH0_def] at hlog
    exact hlog
  refine ⟨A_K, le_max_left _ _, fun D E f₀ g₀ hf₀ hg₀ ↦ ?_⟩
  have hD_up := hup_log D f₀ hf₀
  have hE_up := hup_log E g₀ hg₀
  have hDE_lo : Real.log (lowerSectionConst K) + (D + E).degree ≤ nfEffectiveH0 (D + E) := by
    have hlog := Real.log_le_log
      (mul_pos (lowerSectionConst_pos K) (Real.exp_pos (D + E).degree))
      (lowerSectionConst_mul_exp_le_nfSmallSectionCount (D + E))
    rw [Real.log_mul (lowerSectionConst_pos K).ne' (Real.exp_pos (D + E).degree).ne',
      Real.log_exp, ← nfEffectiveH0_def] at hlog
    exact hlog
  have hA_ge : 2 * Real.log (upperSectionConst K) - Real.log (lowerSectionConst K) ≤ A_K :=
    le_max_right _ _
  rw [map_add] at hDE_lo
  linarith

/-- Positive-degree asymptotic limit: if $\widehat{\deg}(D) > 0$, then
$\lim_{m \to \infty} \widehat{h}^0_{\mathrm{eff}}(m D) / m = \widehat{\deg}(D)$. -/
theorem tendsto_nfEffectiveH0_div_of_degree_pos {D : ArakelovDivisor K} (hpos : 0 < D.degree) :
    Filter.Tendsto (fun m : ℕ ↦ nfEffectiveH0 (m • D) / (m : ℝ))
      Filter.atTop (nhds D.degree) := by
  obtain ⟨c_lo, hc_lo_pos, h_lo⟩ := exists_lower_bound_nfSmallSectionCount_nsmul D
  obtain ⟨C_up, hC_up_pos, h_up⟩ := exists_upper_bound_nfSmallSectionCount_nsmul hpos
  have hlo_lim : Filter.Tendsto (fun m : ℕ ↦ Real.log c_lo / (m : ℝ) + D.degree)
      Filter.atTop (nhds D.degree) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log c_lo)).add tendsto_const_nhds
  have hup_lim : Filter.Tendsto (fun m : ℕ ↦ Real.log C_up / (m : ℝ) + D.degree)
      Filter.atTop (nhds D.degree) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log C_up)).add tendsto_const_nhds
  have hev_lo : ∀ᶠ m : ℕ in Filter.atTop,
      Real.log c_lo / (m : ℝ) + D.degree ≤ nfEffectiveH0 (m • D) / (m : ℝ) := by
    filter_upwards [h_lo, Filter.eventually_ge_atTop 1] with m hm_lo hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlog := Real.log_le_log (mul_pos hc_lo_pos (Real.exp_pos _)) hm_lo
    rw [Real.log_mul hc_lo_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← nfEffectiveH0_def] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hm_pos.le
    rwa [add_div, mul_div_cancel_left₀ D.degree hm_pos.ne'] at hdiv
  have hev_up : ∀ᶠ m : ℕ in Filter.atTop,
      nfEffectiveH0 (m • D) / (m : ℝ) ≤ Real.log C_up / (m : ℝ) + D.degree := by
    filter_upwards [h_up, Filter.eventually_ge_atTop 1] with m hm_up hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlog := Real.log_le_log (by exact_mod_cast nfSmallSectionCount_pos (m • D)) hm_up
    rw [Real.log_mul hC_up_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← nfEffectiveH0_def] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hm_pos.le
    rwa [add_div, mul_div_cancel_left₀ D.degree hm_pos.ne'] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim hev_lo hev_up

end ExponentialSectionBounds

/-! ### Part 4: Arithmetic Volume, 1D Arithmetic Hilbert–Samuel, and Class-Group Descent -/

section ArithmeticVolumeAndHilbertSamuel
variable {K : Type*} [Field K] [NumberField K]

/-- One-dimensional arithmetic volume $\widehat{\mathrm{vol}}(D) := \max(\widehat{\deg}(D), 0)$. -/
noncomputable def nfArithVol (D : ArakelovDivisor K) : ℝ := max D.degree 0

/-- Definitional unfolding of `nfArithVol D` as `max D.degree 0`. -/
@[simp] lemma nfArithVol_def (D : ArakelovDivisor K) : nfArithVol D = max D.degree 0 := rfl

/-- Nonnegativity $\widehat{\mathrm{vol}}(D) \ge 0$ of arithmetic volume. -/
theorem nfArithVol_nonneg (D : ArakelovDivisor K) : 0 ≤ nfArithVol D := by
  rw [nfArithVol_def]
  exact le_max_right _ _

/-- The zero Arakelov divisor has arithmetic volume `0`. -/
theorem nfArithVol_zero : nfArithVol (0 : ArakelovDivisor K) = 0 := by simp

/-- Monotonicity of arithmetic volume: $D \le E \implies \widehat{\mathrm{vol}}(D) \le
\widehat{\mathrm{vol}}(E)$. -/
theorem nfArithVol_mono {D E : ArakelovDivisor K} (h : D ≤ E) : nfArithVol D ≤ nfArithVol E := by
  rw [nfArithVol_def, nfArithVol_def]
  exact max_le_max_right 0 (ArakelovDivisor.degree_mono h)

/-- Positive homogeneity: $\widehat{\mathrm{vol}}(m D) = m \widehat{\mathrm{vol}}(D)$ for $m \in
\mathbb{N}$. -/
theorem nfArithVol_nsmul (D : ArakelovDivisor K) (m : ℕ) :
    nfArithVol (m • D) = (m : ℝ) * nfArithVol D := by
  rw [nfArithVol_def, nfArithVol_def, map_nsmul, nsmul_eq_mul,
    mul_max_of_nonneg D.degree 0 (Nat.cast_nonneg m), mul_zero]

/-- Invariance of arithmetic volume under left addition of a principal Arakelov divisor. -/
theorem nfArithVol_principalDivisor_add (f : Kˣ) (D : ArakelovDivisor K) :
    nfArithVol (ArakelovDivisor.principalDivisor f + D) = nfArithVol D := by
  rw [nfArithVol_def, nfArithVol_def, map_add, ArakelovDivisor.degree_principalDivisor, zero_add]

/-- Invariance of arithmetic volume under right addition of a principal Arakelov divisor. -/
theorem nfArithVol_add_principalDivisor (D : ArakelovDivisor K) (f : Kˣ) :
    nfArithVol (D + ArakelovDivisor.principalDivisor f) = nfArithVol D := by
  rw [add_comm, nfArithVol_principalDivisor_add]

/-- Linearly equivalent Arakelov divisors have equal arithmetic volume. -/
theorem nfArithVol_eq_of_linearlyEquivalent {D E : ArakelovDivisor K}
    (h : D.LinearlyEquivalent E) : nfArithVol D = nfArithVol E := by
  rw [nfArithVol_def, nfArithVol_def, h.degree_eq]

/-- Continuity of arithmetic volume on `ArakelovDivisor K` (1D Moriwaki–Yuan continuity). -/
theorem continuous_nfArithVol : Continuous (nfArithVol (K := K)) :=
  ArakelovDivisor.continuous_degree.max continuous_const

/-- Arithmetic volume descended to `ArakelovClassGroup K`. -/
noncomputable def nfClassArithVol (x : ArakelovClassGroup K) : ℝ :=
  Quotient.liftOn' x nfArithVol fun D E hDE ↦ by
    obtain ⟨f, hf⟩ := ArakelovDivisor.mem_principalSubgroup.mp
      ((QuotientAddGroup.leftRel_apply (s := ArakelovDivisor.principalSubgroup K)).mp hDE)
    have hE : E = ArakelovDivisor.principalDivisor f + D := by
      rw [hf]
      abel
    rw [hE, nfArithVol_principalDivisor_add]

/-- Definitional unfolding of `nfClassArithVol` via `Quotient.liftOn'`. -/
lemma nfClassArithVol_def (x : ArakelovClassGroup K) :
    nfClassArithVol x = Quotient.liftOn' x nfArithVol (fun D E hDE ↦ by
      obtain ⟨f, hf⟩ := ArakelovDivisor.mem_principalSubgroup.mp
        ((QuotientAddGroup.leftRel_apply (s := ArakelovDivisor.principalSubgroup K)).mp hDE)
      have hE : E = ArakelovDivisor.principalDivisor f + D := by
        rw [hf]
        abel
      rw [hE, nfArithVol_principalDivisor_add]) := rfl

/-- Evaluation of `nfClassArithVol` on the class of an Arakelov divisor $D$. -/
lemma nfClassArithVol_mk (D : ArakelovDivisor K) :
    nfClassArithVol (ArakelovClassGroup.mk D) = nfArithVol D := rfl

/-- Explicit degree formula `nfClassArithVol x = max x.degree 0` on `ArakelovClassGroup K`. -/
@[simp] theorem nfClassArithVol_apply (x : ArakelovClassGroup K) :
    nfClassArithVol x = max x.degree 0 :=
  ArakelovClassGroup.induction_on x fun D ↦ by
    rw [nfClassArithVol_mk, nfArithVol_def, ArakelovClassGroup.degree_mk]

/-- Continuity of the descended arithmetic volume on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
theorem continuous_nfClassArithVol : Continuous (nfClassArithVol (K := K)) :=
  ArakelovClassGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr continuous_nfArithVol

/-- **Unconditional One-Dimensional Arithmetic Volume Limit**: for every number field $K$ and every
$D \in \mathrm{Div}_{\mathrm{Ar}}(K)$, $\lim_{m \to \infty} \widehat{h}^0_{\mathrm{eff}}(m D) / m
= \max(\widehat{\deg}(D), 0)$. -/
theorem tendsto_nfEffectiveH0_div (D : ArakelovDivisor K) :
    Filter.Tendsto (fun m : ℕ ↦ nfEffectiveH0 (m • D) / (m : ℝ))
      Filter.atTop (nhds (max D.degree 0)) := by
  rcases lt_trichotomy D.degree 0 with hneg | hzero | hpos
  · rw [max_eq_right hneg.le]
    exact tendsto_nfEffectiveH0_div_of_degree_neg hneg
  · rw [hzero, max_self]
    exact tendsto_nfEffectiveH0_div_of_degree_eq_zero hzero
  · rw [max_eq_left hpos.le]
    exact tendsto_nfEffectiveH0_div_of_degree_pos hpos

/-- Convergence of $\widehat{h}^0_{\mathrm{eff}}(m D) / m$ to `nfArithVol D`. -/
theorem tendsto_nfEffectiveH0_div_nfArithVol (D : ArakelovDivisor K) :
    Filter.Tendsto (fun m : ℕ ↦ nfEffectiveH0 (m • D) / (m : ℝ))
      Filter.atTop (nhds (nfArithVol D)) := by
  rw [nfArithVol_def]
  exact tendsto_nfEffectiveH0_div D

/-- Identification of `nfArithVol D` with $\limsup_{m \to \infty}
\widehat{h}^0_{\mathrm{eff}}(m D) / m$. -/
theorem nfArithVol_eq_limsup (D : ArakelovDivisor K) :
    nfArithVol D = Filter.limsup (fun m : ℕ ↦ nfEffectiveH0 (m • D) / (m : ℝ)) Filter.atTop :=
  (tendsto_nfEffectiveH0_div_nfArithVol D).limsup_eq.symm

/-- **One-Dimensional Arithmetic Hilbert–Samuel Formula**: if $D$ is nef, then
$\widehat{\mathrm{vol}}(D) = \widehat{\deg}(D)$. -/
theorem nfArithVol_eq_degree_of_isNef {D : ArakelovDivisor K} (hD : IsNefArakelovDivisor D) :
    nfArithVol D = D.degree := by
  rw [nfArithVol_def]
  exact max_eq_left ((isNefArakelovDivisor_iff D).mp hD)

/-- Equivalence characterization: $\widehat{\mathrm{vol}}(D) = \widehat{\deg}(D)$ iff $D$ is nef. -/
theorem nfArithVol_eq_degree_iff_isNef (D : ArakelovDivisor K) :
    nfArithVol D = D.degree ↔ IsNefArakelovDivisor D := by
  rw [nfArithVol_def, isNefArakelovDivisor_iff]
  exact max_eq_left_iff

/-- Limit form of 1D arithmetic Hilbert–Samuel for nef Arakelov divisors. -/
theorem tendsto_nfEffectiveH0_div_of_isNef {D : ArakelovDivisor K}
    (hD : IsNefArakelovDivisor D) :
    Filter.Tendsto (fun m : ℕ ↦ nfEffectiveH0 (m • D) / (m : ℝ))
      Filter.atTop (nhds D.degree) := by
  rw [← nfArithVol_eq_degree_of_isNef hD]
  exact tendsto_nfEffectiveH0_div_nfArithVol D

end ArithmeticVolumeAndHilbertSamuel

/-! ### Part 5: Yuan's $d = 0$ Arithmetic Siu Inequality and Bigness Criterion -/

section YuanArithmeticSiuAndBigness
variable {K : Type*} [Field K] [NumberField K]

/-- Degree criterion for bigness: $\widehat{\mathrm{vol}}(D) > 0 \iff \widehat{\deg}(D) > 0$. -/
theorem nfArithVol_pos_iff (D : ArakelovDivisor K) : 0 < nfArithVol D ↔ 0 < D.degree := by
  rw [nfArithVol_def]
  exact ⟨fun h ↦ (lt_max_iff.mp h).resolve_right (lt_irrefl 0), fun h ↦ lt_max_of_lt_left h⟩

/-- **Intrinsic Section-Growth Bigness Criterion**: $\widehat{\mathrm{vol}}(D) > 0$ iff
$N^0_{\mathrm{Ar}}(m D)$ grows exponentially in $m$. -/
theorem nfArithVol_pos_iff_exists_exp_growth (D : ArakelovDivisor K) :
    0 < nfArithVol D ↔
      ∃ c > 0, ∃ α > 0, ∀ᶠ m : ℕ in Filter.atTop,
        c * Real.exp ((m : ℝ) * α) ≤ (nfSmallSectionCount (m • D) : ℝ) := by
  constructor
  · intro hvol
    obtain ⟨c, hc_pos, h_lo⟩ := exists_lower_bound_nfSmallSectionCount_nsmul D
    exact ⟨c, hc_pos, D.degree, (nfArithVol_pos_iff D).mp hvol, h_lo⟩
  · rintro ⟨c, hc_pos, α, hα_pos, hev⟩
    have hlow_lim : Filter.Tendsto (fun m : ℕ ↦ Real.log c / (m : ℝ) + α)
        Filter.atTop (nhds α) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).add tendsto_const_nhds
    have hev_log : ∀ᶠ m : ℕ in Filter.atTop,
        Real.log c / (m : ℝ) + α ≤ nfEffectiveH0 (m • D) / (m : ℝ) := by
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with m hm hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hlog := Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) hm
      rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← nfEffectiveH0_def] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hm_pos.le
      rwa [add_div, mul_div_cancel_left₀ α hm_pos.ne'] at hdiv
    exact lt_of_lt_of_le hα_pos (le_of_tendsto_of_tendsto hlow_lim
      (tendsto_nfEffectiveH0_div_nfArithVol D) hev_log)

/-- **Yuan's $d = 0$ Arithmetic Siu Inequality** (divisor form):
$\widehat{\mathrm{vol}}(L - M) \ge \widehat{\deg}(L) - \widehat{\deg}(M)$. -/
theorem arithmetic_siu_inequality (L M : ArakelovDivisor K) :
    L.degree - M.degree ≤ nfArithVol (L - M) := by
  rw [nfArithVol_def, map_sub]
  exact le_max_left _ _

/-- **Yuan's $d = 0$ Arithmetic Siu Inequality** (nef-volume form): if $L$ is nef, then
$\widehat{\mathrm{vol}}(L - M) \ge \widehat{\mathrm{vol}}(L) - \widehat{\deg}(M)$. -/
theorem arithmetic_siu_inequality_of_isNef {L : ArakelovDivisor K}
    (hL : IsNefArakelovDivisor L) (M : ArakelovDivisor K) :
    nfArithVol L - M.degree ≤ nfArithVol (L - M) := by
  rw [nfArithVol_eq_degree_of_isNef hL]
  exact arithmetic_siu_inequality L M

/-- **Yuan's $d = 0$ Arithmetic Siu Inequality for Nef Pairs**: if $L$ and $M$ are nef, then
$\widehat{\mathrm{vol}}(L) - \widehat{\mathrm{vol}}(M) \le \widehat{\mathrm{vol}}(L - M)$. -/
theorem nfArithVol_sub_of_isNef {L M : ArakelovDivisor K}
    (hL : IsNefArakelovDivisor L) (hM : IsNefArakelovDivisor M) :
    nfArithVol L - nfArithVol M ≤ nfArithVol (L - M) := by
  rw [nfArithVol_eq_degree_of_isNef hL, nfArithVol_eq_degree_of_isNef hM]
  exact arithmetic_siu_inequality L M

/-- Strict positivity of $\widehat{\mathrm{vol}}(L - M)$ when $\widehat{\deg}(L) >
\widehat{\deg}(M)$. -/
theorem nfArithVol_sub_pos_of_degree_lt {L M : ArakelovDivisor K} (h : M.degree < L.degree) :
    0 < nfArithVol (L - M) :=
  (sub_pos.mpr h).trans_le (arithmetic_siu_inequality L M)

/-- Exponential production of small global sections of $m (L - M)$ when $\widehat{\deg}(L) >
\widehat{\deg}(M)$. -/
theorem exists_exp_globalSections_sub_of_degree_lt {L M : ArakelovDivisor K}
    (h : M.degree < L.degree) :
    ∃ c > 0, ∃ α ≥ L.degree - M.degree, 0 < α ∧ ∀ᶠ m : ℕ in Filter.atTop,
      c * Real.exp ((m : ℝ) * α) ≤ (nfSmallSectionCount (m • (L - M)) : ℝ) := by
  obtain ⟨c, hc_pos, h_lo⟩ := exists_lower_bound_nfSmallSectionCount_nsmul (L - M)
  refine ⟨c, hc_pos, L.degree - M.degree, le_rfl, sub_pos.mpr h, ?_⟩
  filter_upwards [h_lo] with m hm
  rwa [map_sub] at hm

/-- **Yuan's $d = 0$ Arithmetic Siu Inequality on $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$**. -/
theorem class_arithmetic_siu_inequality (x y : ArakelovClassGroup K) :
    x.degree - y.degree ≤ nfClassArithVol (x - y) := by
  rw [nfClassArithVol_apply, map_sub]
  exact le_max_left _ _

/-- Strict bigness of $x - y \in \widehat{\mathrm{Pic}}(\mathcal{O}_K)$ when
$\widehat{\deg}(x) > \widehat{\deg}(y)$. -/
theorem nfClassArithVol_sub_pos_of_degree_lt {x y : ArakelovClassGroup K}
    (h : y.degree < x.degree) : 0 < nfClassArithVol (x - y) :=
  (sub_pos.mpr h).trans_le (class_arithmetic_siu_inequality x y)
end YuanArithmeticSiuAndBigness

/-! ### Part 6: Concrete Rational Witnesses, Exact Formula, and Sharpness -/

section RationalWitnessesAndSharpness
/-- Over $\mathbb{Q}$, the archimedean divisor $(0, w_\infty \mapsto c)$ has degree $c$. -/
theorem degree_ofInfinite_rat (c : ℝ) :
    (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c).degree = c := by
  rw [ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, Module.finrank_self, Nat.cast_one, one_mul]

/-- Concrete nef producer 1 over $\mathbb{Q}$: $0$ on $\overline{\mathrm{Spec}(\mathbb{Z})}$. -/
theorem isNefArakelovDivisor_zero_rat : IsNefArakelovDivisor (0 : ArakelovDivisor ℚ) :=
  isNefArakelovDivisor_zero ℚ

/-- Concrete nef producer 2 over $\mathbb{Q}$: $D_1 = (0, w_\infty \mapsto 1)$ is nef. -/
theorem isNefArakelovDivisor_ofInfinite_one_rat :
    IsNefArakelovDivisor (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (1 : ℝ)) := by
  rw [isNefArakelovDivisor_iff, degree_ofInfinite_rat]
  norm_num

/-- Parameterized concrete nef family over $\mathbb{Q}$: $D_c$ is nef for every $c \ge 0$. -/
theorem isNefArakelovDivisor_ofInfinite_rat {c : ℝ} (hc : 0 ≤ c) :
    IsNefArakelovDivisor (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c) := by
  rw [isNefArakelovDivisor_iff, degree_ofInfinite_rat]
  exact hc

/-- Concrete non-nef witness over $\mathbb{Q}$: $D_{-1} = (0, w_\infty \mapsto -1)$ is not nef. -/
theorem not_isNefArakelovDivisor_ofInfinite_neg_one_rat :
    ¬ IsNefArakelovDivisor (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (-1 : ℝ)) := by
  rw [isNefArakelovDivisor_iff, degree_ofInfinite_rat]
  norm_num

private lemma mem_globalSections_ofInfinite_rat_iff (c : ℝ) (q : ℚ) :
    q ∈ (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c).globalSections ↔
      ∃ n : ℤ, (n : ℚ) = q ∧ n ∈ Finset.Icc (-(⌊Real.exp c⌋₊ : ℤ)) (⌊Real.exp c⌋₊ : ℤ) := by
  rw [ArakelovDivisor.mem_globalSections, ArakelovDivisor.fractionalIdeal_ofInfinite,
    Units.val_one, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨⟨z, rfl⟩, harch⟩
    let n : ℤ := Rat.ringOfIntegersEquiv z
    have hn_eq : (n : ℚ) = algebraMap (𝓞 ℚ) ℚ z := Rat.ringOfIntegersEquiv_apply_coe z
    refine ⟨n, hn_eq, Finset.mem_Icc.mpr ?_⟩
    have hw := harch Rat.infinitePlace
    rw [ArakelovDivisor.archNormAt_def, ArakelovDivisor.ofInfinite_infPart, ← hn_eq,
      Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast] at hw
    have habs_le : |(n : ℝ)| ≤ Real.exp c := by
      have hmul := mul_le_mul_of_nonneg_right hw (Real.exp_nonneg c)
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    have hnat_le : n.natAbs ≤ ⌊Real.exp c⌋₊ := by
      rw [Nat.le_floor_iff (Real.exp_pos c).le]
      have hcast : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rwa [hcast]
    have hint_abs : |n| ≤ (⌊Real.exp c⌋₊ : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hnat_le
    exact abs_le.mp hint_abs
  · rintro ⟨n, rfl, hn_mem⟩
    refine ⟨⟨Rat.ringOfIntegersEquiv.symm n, Rat.ringOfIntegersEquiv_symm_apply_coe n⟩, fun w ↦ ?_⟩
    rw [ArakelovDivisor.archNormAt_def, ArakelovDivisor.ofInfinite_infPart,
      Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast]
    have hint_abs : |n| ≤ (⌊Real.exp c⌋₊ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn_mem)
    have hnat_le : n.natAbs ≤ ⌊Real.exp c⌋₊ := by
      have hcast : (n.natAbs : ℤ) ≤ (⌊Real.exp c⌋₊ : ℤ) := by rwa [Int.natCast_natAbs]
      exact_mod_cast hcast
    have habs_le : |(n : ℝ)| ≤ Real.exp c := by
      have hfl : ((n.natAbs : ℕ) : ℝ) ≤ Real.exp c :=
        (Nat.le_floor_iff (Real.exp_pos c).le).mp hnat_le
      have hcast : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rwa [← hcast]
    calc |(n : ℝ)| * Real.exp (-c)
        ≤ Real.exp c * Real.exp (-c) := mul_le_mul_of_nonneg_right habs_le (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **Exact Rational Lattice-Interval Section Formula**: for every $c \in \mathbb{R}$,
$N^0_{\mathrm{Ar}}(D_c) = 2 \lfloor e^c \rfloor_+ + 1$. -/
theorem nfSmallSectionCount_ofInfinite_rat (c : ℝ) :
    nfSmallSectionCount (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c) =
      2 * ⌊Real.exp c⌋₊ + 1 := by
  let S : Finset ℤ := Finset.Icc (-(⌊Real.exp c⌋₊ : ℤ)) (⌊Real.exp c⌋₊ : ℤ)
  have hset : (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c).globalSections =
      (Int.cast : ℤ → ℚ) '' (S : Set ℤ) := by
    ext q
    rw [mem_globalSections_ofInfinite_rat_iff, Set.mem_image]
    exact exists_congr fun n ↦ ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  have hcard_S : S.card = 2 * ⌊Real.exp c⌋₊ + 1 := by
    rw [Int.card_Icc]
    omega
  rw [nfSmallSectionCount_def, hset, Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ Int.cast_injective, Set.ncard_coe_finset, hcard_S]

/-- **Exact Tensor-Power Section Formula over $\mathbb{Q}$**: for every $c \in \mathbb{R}$ and
$m \in \mathbb{N}$, $N^0_{\mathrm{Ar}}(m D_c) = 2 \lfloor e^{m c} \rfloor_+ + 1$. -/
theorem nfSmallSectionCount_nsmul_ofInfinite_rat (c : ℝ) (m : ℕ) :
    nfSmallSectionCount (m • ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c) =
      2 * ⌊Real.exp ((m : ℝ) * c)⌋₊ + 1 := by
  have hnsmul : m • (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c) =
      ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (m : ℝ) * c := by
    ext p
    · simp
    · simp [nsmul_eq_mul]
  rw [hnsmul, nfSmallSectionCount_ofInfinite_rat]

/-- On $\overline{\mathrm{Spec}(\mathbb{Z})}$, $0$ has exactly $3$ small sections $\{-1, 0, 1\}$. -/
theorem nfSmallSectionCount_zero_rat : nfSmallSectionCount (0 : ArakelovDivisor ℚ) = 3 := by
  have h0 : (0 : ArakelovDivisor ℚ) =
      0 • ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (0 : ℝ) := (zero_smul _ _).symm
  rw [h0, nfSmallSectionCount_nsmul_ofInfinite_rat]
  norm_num

/-- Arithmetic volume of $D_{-1}$ over $\mathbb{Q}$ vanishes. -/
theorem nfArithVol_ofInfinite_neg_one_rat :
    nfArithVol (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (-1 : ℝ)) = 0 := by
  rw [nfArithVol_def, degree_ofInfinite_rat]
  norm_num

/-- **Sharpness of Nefness in 1D Arithmetic Hilbert–Samuel** (explicit witness $D_{-1}$). -/
theorem nfArithVol_ne_degree_ofInfinite_neg_one_rat :
    nfArithVol (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (-1 : ℝ)) ≠
      (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (-1 : ℝ)).degree := by
  rw [nfArithVol_ofInfinite_neg_one_rat, degree_ofInfinite_rat]
  norm_num

/-- **Sharpness Counterexample for Arithmetic Hilbert–Samuel**: non-nef divisor on
$\overline{\mathrm{Spec}(\mathbb{Z})}$ with $\widehat{\deg}(D) = -1$ and
$\widehat{\mathrm{vol}}(D) = 0 \ne \widehat{\deg}(D)$. -/
theorem exists_not_isNef_nfArithVol_ne_degree_rat :
    ∃ D : ArakelovDivisor ℚ,
      ¬ IsNefArakelovDivisor D ∧ D.degree = -1 ∧ nfArithVol D = 0 ∧ nfArithVol D ≠ D.degree :=
  ⟨ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (-1 : ℝ),
    not_isNefArakelovDivisor_ofInfinite_neg_one_rat, degree_ofInfinite_rat (-1),
    nfArithVol_ofInfinite_neg_one_rat, nfArithVol_ne_degree_ofInfinite_neg_one_rat⟩

/-- **Sharpness Counterexample for Nefness in Yuan's Arithmetic Siu Inequality** over
$\mathbb{Q}$. -/
theorem exists_not_isNef_siu_strict_failure_rat :
    ∃ L M : ArakelovDivisor ℚ,
      ¬ IsNefArakelovDivisor L ∧ nfArithVol (L - M) < nfArithVol L - M.degree := by
  refine ⟨ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (-2 : ℝ),
    ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (-1 : ℝ), ?_, ?_⟩
  · rw [isNefArakelovDivisor_iff, degree_ofInfinite_rat]
    norm_num
  · rw [nfArithVol_def, nfArithVol_def, map_sub, degree_ofInfinite_rat, degree_ofInfinite_rat]
    norm_num

end RationalWitnessesAndSharpness

end AlgebraicGeometry.Arakelov.NumberFieldVolume
