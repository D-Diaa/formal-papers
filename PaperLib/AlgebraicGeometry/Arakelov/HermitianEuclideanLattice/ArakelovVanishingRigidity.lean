module

public import PaperLib.AlgebraicGeometry.Arakelov.ThetaRiemannRoch
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Minkowski
import Mathlib.Analysis.Real.Cardinality
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Arakelov Vanishing, Degree-Zero Rigidity, Torsion Sections, and Canonical Vanishing

On a compactified arithmetic curve $\overline{\mathrm{Spec}(\mathcal{O}_K)}$ over a number field
$K$, the discrete global section set $H^0_{\mathrm{Ar}}(D) = \{f \in \mathcal{O}_K(D) \mid \forall w
\in \Sigma_\infty(K),\; \lVert f \rVert_{D, w} \le 1\}$ records global sections bounded by $1$ at
all infinite places (H. Gillet and C. Soulé, *Israel J. Math.* 74 (1991), 347–357; J.-B. Bost,
*Duke Math. J.* 82 (1996), 21–70). Twisting $D$ by a nonzero $f \in H^0_{\mathrm{Ar}}(D)$ gives an
effective divisor $D + \widehat{\mathrm{div}}(f) \ge 0$ of equal Arakelov degree.

This module develops Arakelov vanishing, degree-zero rigidity, torsion global sections, and
canonical vanishing above $2 g_K$:
1. **Negative-Degree and Dual Canonical ($H^1$) Vanishing**: effectivity of
   $D + \widehat{\mathrm{div}}(f)$ and $\widehat{\deg}(D) \ge 0$ for nonzero
   $f \in H^0_{\mathrm{Ar}}(D)$, Arakelov vanishing when $\widehat{\deg}(D) < 0$, and dual canonical
   vanishing of $H^0_{\mathrm{Ar}}(K_{\mathrm{Ar}} - D)$ when $2 g_K < \widehat{\deg}(D)$.
2. **Effectivity Rigidity, Degree-Zero Rigidity, and Torsion Units**: effectivity rigidity
   ($0 \le E$ and $\widehat{\deg}(E) = 0 \implies E = 0$), twist bijections, degree-zero section
   rigidity ($D + \widehat{\mathrm{div}}(f) = 0$, $[D] = 0$, $\lVert f \rVert_{D, w} = 1$, and
   $H^0_{\mathrm{Ar}}(D) \simeq H^0_{\mathrm{Ar}}(0)$), the root-of-unity formula
   $\lvert H^0_{\mathrm{Ar}}(0) \rvert = w_K + 1 \ge 3$, and the degree-zero dichotomy.
3. **Exact Computations over $\mathbb{Q}$, Cyclotomic Fields, and Sharpness**: exact evaluation
   $H^0_{\mathrm{Ar}}(0_K) = \{-1, 0, 1\}$ when $K$ has a real place, cyclotomic counts over
   $\mathbb{Q}(\zeta_n)$, and balanced archimedean dipole witnesses of non-principal degree-zero
   vanishing whenever $\lvert \Sigma_\infty(K) \rvert \ge 2$ (e.g.\ $\mathbb{Q}(\zeta_5)$).

## Main declarations

- `ArakelovDivisor.smallSectionVanishing`,
  `ArakelovDivisor.smallSectionVanishing_iff_natCard_eq_one`,
  `ArakelovDivisor.smallSectionVanishing_iff_log_natCard_eq_zero`: small-section vanishing.
- `ArakelovDivisor.vanishing_nonneg_add_principalDivisor_of_mem_globalSections`,
  `ArakelovDivisor.vanishing_degree_nonneg_of_mem_globalSections`,
  `ArakelovDivisor.vanishing_globalSections_of_degree_neg`,
  `ArakelovDivisor.vanishing_natCard_globalSections_of_degree_neg`,
  `ArakelovDivisor.vanishing_log_natCard_globalSections_of_degree_neg`,
  `ArakelovDivisor.vanishing_canonicalDivisor_sub_globalSections_of_two_mul_arakelovGenus_lt`,
  `ArakelovDivisor.vanishing_canonicalDivisor_sub_natCard_of_two_mul_arakelovGenus_lt`: Arakelov
  and dual canonical vanishing.
- `ArakelovDivisor.degreeZero_eq_zero_of_isEffective`,
  `ArakelovDivisor.vanishingGlobalSectionsAddPrincipalEquiv`,
  `ArakelovDivisor.degreeZero_add_principalDivisor_eq_zero`,
  `ArakelovDivisor.degreeZero_mk_eq_zero_of_mem_globalSections`,
  `ArakelovDivisor.degreeZero_archNormAt_eq_one`, `ArakelovDivisor.degreeZeroGlobalSectionsEquiv`,
  `ArakelovDivisor.degreeZero_natCard_globalSections_eq_of_mem_globalSections`: degree-zero
  rigidity.
- `ArakelovDivisor.degreeZeroZeroGlobalSectionsEquivOptionTorsion`,
  `ArakelovDivisor.degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one`,
  `ArakelovDivisor.degreeZero_dichotomy_natCard_globalSections`,
  `ArakelovDivisor.degreeZero_nsmul_natCard_globalSections_le`: torsion sections and dichotomy.
- `ArakelovDivisor.degreeZero_zero_globalSections_rat`,
  `ArakelovDivisor.degreeZero_zero_natCard_globalSections_rat`,
  `ArakelovDivisor.degreeZeroArchDipole`,
  `ArakelovDivisor.degreeZero_exists_nonprincipal_archDipole`,
  `ArakelovDivisor.degreeZero_exists_nonprincipal_vanishing_cyclotomic_five`: rational evaluations
  and sharpness witnesses.
-/

@[expose] public section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace NumberField

namespace ArakelovDivisor

section NegativeDegreeAndSerreVanishing

variable {K : Type*} [Field K] [NumberField K]

/-- An Arakelov divisor $D$ satisfies *small-section vanishing* when
$H^0_{\mathrm{Ar}}(D) = \{0\}$. -/
def smallSectionVanishing (D : ArakelovDivisor K) : Prop := D.globalSections = {0}

/-- Definitional unfolding of `smallSectionVanishing D`. -/
lemma smallSectionVanishing_def (D : ArakelovDivisor K) :
    smallSectionVanishing D = (D.globalSections = {0}) := rfl

/-- Twist effectivity characterization: for $f \in K^\times$, $D + \widehat{\mathrm{div}}(f)$ is
effective iff $f \in H^0_{\mathrm{Ar}}(D)$. -/
theorem vanishing_isEffective_add_principalDivisor_iff (D : ArakelovDivisor K) (f : Kˣ) :
    (D + principalDivisor f).IsEffective ↔ (f : K) ∈ D.globalSections := by
  rw [isEffective_iff_nonneg, coe_mem_globalSections_iff, add_comm]

/-- Order form of twisted effectivity: $0 \le D + \widehat{\mathrm{div}}(f)$ for nonzero
$f \in H^0_{\mathrm{Ar}}(D)$. -/
theorem vanishing_nonneg_add_principalDivisor_of_mem_globalSections {D : ArakelovDivisor K} {f : K}
    (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) :
    0 ≤ D + principalDivisor (Units.mk0 f hf0) := by
  rw [add_comm]
  exact (coe_mem_globalSections_iff D (Units.mk0 f hf0)).mp hf

/-- Nonnegativity $0 \le \widehat{\deg}(D)$ whenever $D$ admits a nonzero global section. -/
theorem vanishing_degree_nonneg_of_mem_globalSections {D : ArakelovDivisor K} {f : K}
    (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) : 0 ≤ D.degree := by
  have hle := degree_mono (vanishing_nonneg_add_principalDivisor_of_mem_globalSections hf hf0)
  rw [map_zero, map_add, degree_principalDivisor, add_zero] at hle
  exact hle

/-- Elementwise characterization of `smallSectionVanishing D`. -/
theorem smallSectionVanishing_iff_forall_eq_zero (D : ArakelovDivisor K) :
    smallSectionVanishing D ↔ ∀ f ∈ D.globalSections, f = 0 := by
  rw [smallSectionVanishing_def]
  refine ⟨fun h f hf ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Set.mem_singleton_iff] at hf
    exact hf
  · ext f
    rw [Set.mem_singleton_iff]
    exact ⟨h f, fun hf ↦ hf.symm ▸ zero_mem_globalSections D⟩

/-- Unit-obstruction characterization of `smallSectionVanishing D`. -/
theorem smallSectionVanishing_iff_not_exists_unit (D : ArakelovDivisor K) :
    smallSectionVanishing D ↔ ¬ ∃ f : Kˣ, (f : K) ∈ D.globalSections := by
  rw [smallSectionVanishing_iff_forall_eq_zero]
  refine ⟨fun h ⟨f, hf⟩ ↦ f.ne_zero (h (f : K) hf), fun h f hf ↦ ?_⟩
  by_contra hf0
  exact h ⟨Units.mk0 f hf0, hf⟩

/-- Cardinality characterization: $H^0_{\mathrm{Ar}}(D) = \{0\}$ iff
$\lvert H^0_{\mathrm{Ar}}(D) \rvert = 1$. -/
theorem smallSectionVanishing_iff_natCard_eq_one (D : ArakelovDivisor K) :
    smallSectionVanishing D ↔ Nat.card D.globalSections = 1 := by
  refine ⟨fun h ↦ ?_, fun hcard ↦ ?_⟩
  · rw [smallSectionVanishing_def] at h
    rw [h]
    simp
  · rw [natCard_globalSections_eq_card_toFinset, Finset.card_eq_one] at hcard
    obtain ⟨a, ha⟩ := hcard
    have hzero : (0 : K) ∈ D.finite_globalSections.toFinset :=
      D.finite_globalSections.mem_toFinset.mpr (zero_mem_globalSections D)
    rw [ha, Finset.mem_singleton] at hzero
    rw [smallSectionVanishing_iff_forall_eq_zero]
    intro f hf
    have hf' : f ∈ D.finite_globalSections.toFinset :=
      D.finite_globalSections.mem_toFinset.mpr hf
    rw [ha, ← hzero, Finset.mem_singleton] at hf'
    exact hf'

/-- Logarithmic characterization: $H^0_{\mathrm{Ar}}(D) = \{0\}$ iff
$\log \lvert H^0_{\mathrm{Ar}}(D) \rvert = 0$. -/
theorem smallSectionVanishing_iff_log_natCard_eq_zero (D : ArakelovDivisor K) :
    smallSectionVanishing D ↔ Real.log (Nat.card D.globalSections : ℝ) = 0 := by
  rw [smallSectionVanishing_iff_natCard_eq_one]
  refine ⟨fun h ↦ by rw [h, Nat.cast_one, Real.log_one], fun hlog ↦ ?_⟩
  have hge : (1 : ℝ) ≤ (Nat.card D.globalSections : ℝ) := by
    exact_mod_cast one_le_natCard_globalSections D
  rcases Real.log_eq_zero.mp hlog with hzero | hone | hneg
  · linarith
  · exact_mod_cast hone
  · linarith

/-- **Arakelov Vanishing Theorem** (predicate form): $\widehat{\deg}(D) < 0 \implies
\mathrm{smallSectionVanishing}(D)$. -/
theorem smallSectionVanishing_of_degree_neg {D : ArakelovDivisor K} (h : D.degree < 0) :
    smallSectionVanishing D := by
  rw [smallSectionVanishing_iff_forall_eq_zero]
  intro f hf
  by_contra hf0
  linarith [vanishing_degree_nonneg_of_mem_globalSections hf hf0]

/-- **Arakelov Vanishing Theorem** (set form): $\widehat{\deg}(D) < 0 \implies
H^0_{\mathrm{Ar}}(D) = \{0\}$. -/
theorem vanishing_globalSections_of_degree_neg {D : ArakelovDivisor K} (h : D.degree < 0) :
    D.globalSections = {0} := smallSectionVanishing_of_degree_neg h

/-- **Arakelov Vanishing Theorem** (cardinality form): $\widehat{\deg}(D) < 0 \implies
\lvert H^0_{\mathrm{Ar}}(D) \rvert = 1$. -/
theorem vanishing_natCard_globalSections_of_degree_neg {D : ArakelovDivisor K} (h : D.degree < 0) :
    Nat.card D.globalSections = 1 :=
  (smallSectionVanishing_iff_natCard_eq_one D).mp (smallSectionVanishing_of_degree_neg h)

/-- **Arakelov Vanishing Theorem** (logarithmic form): $\widehat{\deg}(D) < 0 \implies
\log \lvert H^0_{\mathrm{Ar}}(D) \rvert = 0$. -/
theorem vanishing_log_natCard_globalSections_of_degree_neg {D : ArakelovDivisor K}
    (h : D.degree < 0) : Real.log (Nat.card D.globalSections : ℝ) = 0 :=
  (smallSectionVanishing_iff_log_natCard_eq_zero D).mp (smallSectionVanishing_of_degree_neg h)

/-- Every nonzero natural multiple $m \cdot D$ of a negative-degree divisor satisfies
$\lvert H^0_{\mathrm{Ar}}(m D) \rvert = 1$. -/
theorem vanishing_nsmul_natCard_globalSections_of_degree_neg {D : ArakelovDivisor K}
    (h : D.degree < 0) {m : ℕ} (hm : m ≠ 0) : Nat.card (m • D).globalSections = 1 := by
  apply vanishing_natCard_globalSections_of_degree_neg
  rw [map_nsmul, nsmul_eq_mul]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) h

/-- Criterion $\widehat{\deg}(K_{\mathrm{Ar}} - D) < 0 \iff 2 g_K < \widehat{\deg}(D)$. -/
theorem vanishing_canonicalDivisor_sub_degree_neg_iff (D : ArakelovDivisor K) :
    (canonicalDivisor K - D).degree < 0 ↔ 2 * arakelovGenus K < D.degree := by
  rw [map_sub, degree_canonicalDivisor_eq_two_mul_arakelovGenus, sub_lt_zero]

/-- **Dual Canonical Vanishing** (canonical-degree set form). -/
theorem vanishing_canonicalDivisor_sub_globalSections_of_canonicalDivisor_degree_lt
    {D : ArakelovDivisor K} (h : (canonicalDivisor K).degree < D.degree) :
    (canonicalDivisor K - D).globalSections = {0} := by
  apply smallSectionVanishing_of_degree_neg
  rw [map_sub, sub_lt_zero]
  exact h

/-- **Dual Canonical Vanishing** (canonical-degree cardinality form). -/
theorem vanishing_canonicalDivisor_sub_natCard_of_canonicalDivisor_degree_lt
    {D : ArakelovDivisor K} (h : (canonicalDivisor K).degree < D.degree) :
    Nat.card (canonicalDivisor K - D).globalSections = 1 :=
  (smallSectionVanishing_iff_natCard_eq_one _).mp
    (vanishing_canonicalDivisor_sub_globalSections_of_canonicalDivisor_degree_lt h)

/-- **Arithmetic Serre ($H^1$) Vanishing above $2 g_K$** (predicate form). -/
theorem smallSectionVanishing_canonicalDivisor_sub_of_two_mul_arakelovGenus_lt
    {D : ArakelovDivisor K} (h : 2 * arakelovGenus K < D.degree) :
    smallSectionVanishing (canonicalDivisor K - D) :=
  smallSectionVanishing_of_degree_neg ((vanishing_canonicalDivisor_sub_degree_neg_iff D).mpr h)

/-- **Arithmetic Serre ($H^1$) Vanishing above $2 g_K$** (set form). -/
theorem vanishing_canonicalDivisor_sub_globalSections_of_two_mul_arakelovGenus_lt
    {D : ArakelovDivisor K} (h : 2 * arakelovGenus K < D.degree) :
    (canonicalDivisor K - D).globalSections = {0} :=
  smallSectionVanishing_canonicalDivisor_sub_of_two_mul_arakelovGenus_lt h

/-- **Arithmetic Serre ($H^1$) Vanishing above $2 g_K$** (cardinality form). -/
theorem vanishing_canonicalDivisor_sub_natCard_of_two_mul_arakelovGenus_lt
    {D : ArakelovDivisor K} (h : 2 * arakelovGenus K < D.degree) :
    Nat.card (canonicalDivisor K - D).globalSections = 1 :=
  (smallSectionVanishing_iff_natCard_eq_one _).mp
    (smallSectionVanishing_canonicalDivisor_sub_of_two_mul_arakelovGenus_lt h)

/-- Trace-dual formulation of dual canonical vanishing above $2 g_K$. -/
theorem vanishing_traceDual_eq_zero_of_two_mul_arakelovGenus_lt {D : ArakelovDivisor K}
    (h : 2 * arakelovGenus K < D.degree) {y : K}
    (htr : ∀ x ∈ (D.fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K),
      ∃ n : ℤ, Algebra.trace ℚ K (x * y) = n)
    (harch : ∀ w : InfinitePlace K, w y * Real.exp (D.infPart w) ≤ 1) : y = 0 := by
  have hy_mem : y ∈ (canonicalDivisor K - D).globalSections := by
    rw [mem_globalSections, mem_fractionalIdeal_canonicalDivisor_sub_iff]
    refine ⟨htr, fun w ↦ ?_⟩
    rw [archNormAt_def, sub_infPart, canonicalDivisor_infPart, Pi.sub_apply, Pi.zero_apply,
      zero_sub, neg_neg]
    exact harch w
  rw [vanishing_canonicalDivisor_sub_globalSections_of_two_mul_arakelovGenus_lt h,
    Set.mem_singleton_iff] at hy_mem
  exact hy_mem

end NegativeDegreeAndSerreVanishing

section SmallSectionVanishingWitnesses

/-- On every number field $K$, the zero Arakelov divisor fails small-section vanishing. -/
theorem smallSectionVanishing_not_zero (K : Type*) [Field K] [NumberField K] :
    ¬ smallSectionVanishing (0 : ArakelovDivisor K) := by
  rw [smallSectionVanishing_iff_forall_eq_zero]
  push Not
  refine ⟨1, ?_, one_ne_zero⟩
  rw [mem_globalSections, fractionalIdeal_zero, Units.val_one]
  refine ⟨(FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨1, map_one _⟩, ?_⟩
  intro w
  rw [zero_archNormAt, map_one]

/-- Over $\mathbb{Q}$, the zero Arakelov divisor fails small-section vanishing. -/
theorem smallSectionVanishing_not_zero_rat : ¬ smallSectionVanishing (0 : ArakelovDivisor ℚ) :=
  smallSectionVanishing_not_zero ℚ

/-- Over $\mathbb{Q}$, $(0, w \mapsto -1)$ satisfies small-section vanishing. -/
theorem smallSectionVanishing_ofInfinite_neg_one_rat :
    smallSectionVanishing (ofInfinite fun _ : InfinitePlace ℚ ↦ (-1 : ℝ)) := by
  apply smallSectionVanishing_of_degree_neg
  rw [degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    Module.finrank_self]
  norm_num

/-- Over $\mathbb{Q}$, $(0, w \mapsto -2)$ satisfies small-section vanishing. -/
theorem smallSectionVanishing_ofInfinite_neg_two_rat :
    smallSectionVanishing (ofInfinite fun _ : InfinitePlace ℚ ↦ (-2 : ℝ)) := by
  apply smallSectionVanishing_of_degree_neg
  rw [degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
    Module.finrank_self]
  norm_num

end SmallSectionVanishingWitnesses

section EffectivityAndDegreeZeroRigidity

variable {K : Type*} [Field K] [NumberField K]

/-- **Effectivity Rigidity**: an effective Arakelov divisor of degree $0$ vanishes identically. -/
theorem degreeZero_eq_zero_of_isEffective {E : ArakelovDivisor K} (hE : E.IsEffective)
    (hdeg : E.degree = 0) : E = 0 :=
  eq_zero_of_isEffective_of_degree_eq_zero ((isEffective_iff_nonneg E).mp hE) hdeg

/-- Componentwise vanishing $E_{\mathrm{fin}} = 0$ and $E_\infty = 0$ when $0 \le E$ has degree
$0$. -/
theorem degreeZero_finPart_and_infPart_eq_zero_of_nonneg {E : ArakelovDivisor K} (hE : 0 ≤ E)
    (hdeg : E.degree = 0) : E.finPart = 0 ∧ E.infPart = 0 := by
  have hzero : E = 0 := eq_zero_of_isEffective_of_degree_eq_zero hE hdeg
  exact ⟨by rw [hzero, zero_finPart], by rw [hzero, zero_infPart]⟩

/-- Order-degree rigidity: $D \le E$ and $\widehat{\deg}(D) = \widehat{\deg}(E)$ imply $D = E$. -/
theorem degreeZero_eq_of_le_of_degree_eq {D E : ArakelovDivisor K} (hle : D ≤ E)
    (hdeg : D.degree = E.degree) : D = E := by
  have hsub_deg : (E - D).degree = 0 := by
    rw [map_sub, hdeg, sub_self]
  have hzero := eq_zero_of_isEffective_of_degree_eq_zero (sub_nonneg.mpr hle) hsub_deg
  exact (sub_eq_zero.mp hzero).symm

/-- Principal-twist section membership: $h \in H^0_{\mathrm{Ar}}(D + \widehat{\mathrm{div}}(g))$
iff $g h \in H^0_{\mathrm{Ar}}(D)$. -/
theorem vanishing_mem_globalSections_add_principalDivisor_iff (D : ArakelovDivisor K) (g : Kˣ)
    (h : K) :
    h ∈ (D + principalDivisor g).globalSections ↔ (g : K) * h ∈ D.globalSections := by
  refine ⟨fun hh ↦ ?_, fun hgh ↦ ?_⟩
  · rw [mem_globalSections] at hh ⊢
    refine ⟨?_, fun w ↦ ?_⟩
    · have hspan : (g : K) ∈ (toPrincipalIdeal (𝓞 K) K g : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [coe_toPrincipalIdeal]
        exact FractionalIdeal.mem_spanSingleton_self _ _
      have hmul := FractionalIdeal.mul_mem_mul hspan hh.1
      have hunit : toPrincipalIdeal (𝓞 K) K g * (D + principalDivisor g).fractionalIdeal =
          D.fractionalIdeal := by
        rw [fractionalIdeal_add, fractionalIdeal_principalDivisor, mul_comm D.fractionalIdeal,
          mul_inv_cancel_left]
      rwa [← Units.val_mul, hunit] at hmul
    · rw [← archNormAt_add_principalDivisor]
      exact hh.2 w
  · rw [mem_globalSections] at hgh ⊢
    refine ⟨?_, fun w ↦ ?_⟩
    · have hinv : ((g⁻¹ : Kˣ) : K) ∈
          ((principalDivisor g).fractionalIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [coe_fractionalIdeal_principalDivisor]
        exact FractionalIdeal.mem_spanSingleton_self _ _
      have hmul := FractionalIdeal.mul_mem_mul hgh.1 hinv
      have hcancel : (g : K) * h * ((g⁻¹ : Kˣ) : K) = h := by
        rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rwa [hcancel, ← Units.val_mul, ← fractionalIdeal_add] at hmul
    · rw [archNormAt_add_principalDivisor]
      exact hgh.2 w

/-- Multiplication by $g \in K^\times$ gives $H^0_{\mathrm{Ar}}(D + \widehat{\mathrm{div}}(g))
\simeq H^0_{\mathrm{Ar}}(D)$. -/
noncomputable def vanishingGlobalSectionsAddPrincipalEquiv (D : ArakelovDivisor K) (g : Kˣ) :
    (D + principalDivisor g).globalSections ≃ D.globalSections where
  toFun h := ⟨(g : K) * h.1,
    (vanishing_mem_globalSections_add_principalDivisor_iff D g h.1).mp h.2⟩
  invFun x := ⟨((g⁻¹ : Kˣ) : K) * x.1, by
    rw [vanishing_mem_globalSections_add_principalDivisor_iff, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul]
    exact x.2⟩
  left_inv h := Subtype.ext <| by
    change ((g⁻¹ : Kˣ) : K) * ((g : K) * h.1) = h.1
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := Subtype.ext <| by
    change (g : K) * (((g⁻¹ : Kˣ) : K) * x.1) = x.1
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- Forward evaluation of `vanishingGlobalSectionsAddPrincipalEquiv`. -/
@[simp, grind =] lemma vanishingGlobalSectionsAddPrincipalEquiv_apply_coe (D : ArakelovDivisor K)
    (g : Kˣ) (h : (D + principalDivisor g).globalSections) :
    (vanishingGlobalSectionsAddPrincipalEquiv D g h : K) = (g : K) * h.1 := rfl

/-- Inverse evaluation of `vanishingGlobalSectionsAddPrincipalEquiv`. -/
@[simp, grind =] lemma vanishingGlobalSectionsAddPrincipalEquiv_symm_apply_coe
    (D : ArakelovDivisor K) (g : Kˣ) (x : D.globalSections) :
    ((vanishingGlobalSectionsAddPrincipalEquiv D g).symm x : K) = ((g⁻¹ : Kˣ) : K) * x.1 := rfl

/-- Invariance of $\lvert H^0_{\mathrm{Ar}}(D) \rvert$ under twisting by a principal divisor. -/
@[grind =] theorem vanishing_natCard_globalSections_add_principalDivisor
    (D : ArakelovDivisor K) (g : Kˣ) :
    Nat.card (D + principalDivisor g).globalSections = Nat.card D.globalSections :=
  Nat.card_congr (vanishingGlobalSectionsAddPrincipalEquiv D g)

/-- Linearly equivalent Arakelov divisors have equinumerous global section sets. -/
theorem vanishing_natCard_globalSections_eq_of_linearlyEquivalent {D E : ArakelovDivisor K}
    (h : D.LinearlyEquivalent E) : Nat.card D.globalSections = Nat.card E.globalSections := by
  obtain ⟨g, hg⟩ := linearlyEquivalent_iff.mp h
  have hDE : D = E + principalDivisor g := eq_add_of_sub_eq' hg.symm
  rw [hDE, vanishing_natCard_globalSections_add_principalDivisor]

/-- **Degree-Zero Section Rigidity** (unit twist form). -/
theorem degreeZero_add_principalDivisor_unit_eq_zero {D : ArakelovDivisor K} (hdeg : D.degree = 0)
    {f : Kˣ} (hf : (f : K) ∈ D.globalSections) : D + principalDivisor f = 0 := by
  have heff : (D + principalDivisor f).IsEffective :=
    (vanishing_isEffective_add_principalDivisor_iff D f).mpr hf
  have hsum : (D + principalDivisor f).degree = 0 := by
    rw [map_add, hdeg, degree_principalDivisor, add_zero]
  exact degreeZero_eq_zero_of_isEffective heff hsum

/-- **Degree-Zero Section Rigidity** (twist-cancellation form). -/
theorem degreeZero_add_principalDivisor_eq_zero {D : ArakelovDivisor K} (hdeg : D.degree = 0)
    {f : K} (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) :
    D + principalDivisor (Units.mk0 f hf0) = 0 :=
  degreeZero_add_principalDivisor_unit_eq_zero hdeg hf

/-- **Degree-Zero Section Rigidity** (divisor identity $D = -\widehat{\mathrm{div}}(f)$). -/
theorem degreeZero_eq_neg_principalDivisor {D : ArakelovDivisor K} (hdeg : D.degree = 0)
    {f : K} (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) :
    D = -principalDivisor (Units.mk0 f hf0) :=
  eq_neg_of_add_eq_zero_left (degreeZero_add_principalDivisor_eq_zero hdeg hf hf0)

/-- **Degree-Zero Section Rigidity** (principality $D \in \widehat{\mathrm{P}}(K)$). -/
theorem degreeZero_mem_principalSubgroup_of_mem_globalSections {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) {f : K} (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) :
    D ∈ principalSubgroup K := by
  rw [mem_principalSubgroup]
  refine ⟨(Units.mk0 f hf0)⁻¹, ?_⟩
  rw [principalDivisor_inv, ← degreeZero_eq_neg_principalDivisor hdeg hf hf0]

/-- **Degree-Zero Section Rigidity** (class-group vanishing $[D] = 0$). -/
theorem degreeZero_mk_eq_zero_of_mem_globalSections {D : ArakelovDivisor K} (hdeg : D.degree = 0)
    {f : K} (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) : ArakelovClassGroup.mk D = 0 :=
  ArakelovClassGroup.mk_eq_zero_iff.mpr
    (degreeZero_mem_principalSubgroup_of_mem_globalSections hdeg hf hf0)

/-- **Degree-Zero Section Rigidity** (unit archimedean norm $\lVert f \rVert_{D, w} = 1$). -/
theorem degreeZero_archNormAt_eq_one {D : ArakelovDivisor K} (hdeg : D.degree = 0) {f : K}
    (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) (w : InfinitePlace K) :
    D.archNormAt w f = 1 := by
  let u : Kˣ := Units.mk0 f hf0
  have hD : D = principalDivisor u⁻¹ := by
    rw [principalDivisor_inv]
    exact degreeZero_eq_neg_principalDivisor hdeg hf hf0
  have hmul : ((u⁻¹ : Kˣ) : K) * f = 1 := inv_mul_cancel₀ hf0
  rw [hD, archNormAt_principalDivisor, hmul, map_one]

/-- Euclidean norm saturation $\lVert f \rVert_D^2 = [K : \mathbb{Q}]$ at degree zero. -/
theorem degreeZero_globalNormSq_eq_finrank {D : ArakelovDivisor K} (hdeg : D.degree = 0) {f : K}
    (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) : D.globalNormSq f = Module.finrank ℚ K := by
  rw [globalNormSq_def]
  have hcongr : (∑ w : InfinitePlace K, (w.mult : ℝ) * D.archNormAt w f ^ 2) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [degreeZero_archNormAt_eq_one hdeg hf hf0 w, one_pow, mul_one]
  rw [hcongr, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

/-- **Degree-Zero Section Bijection**: division by $f$ gives $H^0_{\mathrm{Ar}}(D) \simeq
H^0_{\mathrm{Ar}}(0)$ with inverse $u \mapsto f u$. -/
noncomputable def degreeZeroGlobalSectionsEquiv {D : ArakelovDivisor K} (hdeg : D.degree = 0)
    {f : K} (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) :
    D.globalSections ≃ (0 : ArakelovDivisor K).globalSections where
  toFun h := ⟨f⁻¹ * h.1, by
    let u : Kˣ := Units.mk0 f hf0
    have hD : 0 + principalDivisor u⁻¹ = D := by
      rw [zero_add, principalDivisor_inv, ← degreeZero_eq_neg_principalDivisor hdeg hf hf0]
    have hmem : h.1 ∈ (0 + principalDivisor u⁻¹).globalSections := hD.symm ▸ h.2
    exact (vanishing_mem_globalSections_add_principalDivisor_iff 0 u⁻¹ h.1).mp hmem⟩
  invFun x := ⟨f * x.1, by
    let u : Kˣ := Units.mk0 f hf0
    have hD : 0 + principalDivisor u⁻¹ = D := by
      rw [zero_add, principalDivisor_inv, ← degreeZero_eq_neg_principalDivisor hdeg hf hf0]
    rw [← hD, vanishing_mem_globalSections_add_principalDivisor_iff]
    have hcancel : ((u⁻¹ : Kˣ) : K) * (f * x.1) = x.1 := inv_mul_cancel_left₀ hf0 x.1
    rw [hcancel]
    exact x.2⟩
  left_inv h := Subtype.ext (mul_inv_cancel_left₀ hf0 h.1)
  right_inv x := Subtype.ext (inv_mul_cancel_left₀ hf0 x.1)

/-- Forward evaluation of `degreeZeroGlobalSectionsEquiv`. -/
@[simp, grind =] lemma degreeZeroGlobalSectionsEquiv_apply_coe {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) {f : K} (hf : f ∈ D.globalSections) (hf0 : f ≠ 0)
    (h : D.globalSections) :
    (degreeZeroGlobalSectionsEquiv hdeg hf hf0 h : K) = f⁻¹ * h.1 := rfl

/-- Inverse evaluation of `degreeZeroGlobalSectionsEquiv` (multiplication by `f`). -/
@[simp, grind =] lemma degreeZeroGlobalSectionsEquiv_symm_apply_coe {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) {f : K} (hf : f ∈ D.globalSections) (hf0 : f ≠ 0)
    (x : (0 : ArakelovDivisor K).globalSections) :
    ((degreeZeroGlobalSectionsEquiv hdeg hf hf0).symm x : K) = f * x.1 := rfl

/-- **Degree-Zero Cardinality Rigidity**: $\lvert H^0_{\mathrm{Ar}}(D) \rvert =
\lvert H^0_{\mathrm{Ar}}(0) \rvert$ when $\widehat{\deg}(D) = 0$ and $f \in H^0_{\mathrm{Ar}}(D)
\setminus \{0\}$. -/
theorem degreeZero_natCard_globalSections_eq_of_mem_globalSections {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) {f : K} (hf : f ∈ D.globalSections) (hf0 : f ≠ 0) :
    Nat.card D.globalSections = Nat.card (0 : ArakelovDivisor K).globalSections :=
  Nat.card_congr (degreeZeroGlobalSectionsEquiv hdeg hf hf0)

end EffectivityAndDegreeZeroRigidity

section TorsionUnitsAndDegreeZeroDichotomy

variable {K : Type*} [Field K] [NumberField K]

/-- Torsion-unit characterization of units in $H^0_{\mathrm{Ar}}(0)$. -/
theorem degreeZero_unit_mem_zero_globalSections_iff_torsion (f : Kˣ) :
    (f : K) ∈ (0 : ArakelovDivisor K).globalSections ↔
      ∃ u : (𝓞 K)ˣ, u ∈ NumberField.Units.torsion K ∧ (u : K) = (f : K) := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · have hzero : (0 : ArakelovDivisor K) + principalDivisor f = 0 :=
      degreeZero_add_principalDivisor_unit_eq_zero (map_zero degree) hf
    rw [zero_add] at hzero
    exact (principalDivisor_eq_zero_iff_mem_torsion f).mp hzero
  · have hzero : principalDivisor f = 0 := (principalDivisor_eq_zero_iff_mem_torsion f).mpr h
    rw [coe_mem_globalSections_iff, hzero, add_zero]

/-- Complete root-of-unity characterization of $H^0_{\mathrm{Ar}}(0)$. -/
theorem degreeZero_mem_zero_globalSections_iff_torsion (f : K) :
    f ∈ (0 : ArakelovDivisor K).globalSections ↔
      f = 0 ∨ ∃ u : (𝓞 K)ˣ, u ∈ NumberField.Units.torsion K ∧ (u : K) = f := by
  by_cases hf0 : f = 0
  · subst hf0
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ zero_mem_globalSections 0⟩
  · refine ⟨fun hf ↦ Or.inr ?_, fun h ↦ ?_⟩
    · exact (degreeZero_unit_mem_zero_globalSections_iff_torsion (Units.mk0 f hf0)).mp hf
    · rcases h with rfl | htor
      · exact (hf0 rfl).elim
      · exact (degreeZero_unit_mem_zero_globalSections_iff_torsion (Units.mk0 f hf0)).mpr htor

/-- Canonical bijection $H^0_{\mathrm{Ar}}(0) \simeq \mathrm{Option}(\mu(K))$. -/
noncomputable def degreeZeroZeroGlobalSectionsEquivOptionTorsion :
    (0 : ArakelovDivisor K).globalSections ≃ Option (NumberField.Units.torsion K) :=
  (Equiv.ofBijective
    (fun o : Option (NumberField.Units.torsion K) ↦
      match o with
      | none => ⟨0, zero_mem_globalSections 0⟩
      | some u => ⟨((u.1 : (𝓞 K)ˣ) : K),
          (degreeZero_mem_zero_globalSections_iff_torsion _).mpr (Or.inr ⟨u.1, u.2, rfl⟩)⟩)
    ⟨by
      rintro (_ | u) (_ | v) h
      · rfl
      · exact ((Units.map (algebraMap (𝓞 K) K).toMonoidHom v.1).ne_zero
          (congrArg Subtype.val h).symm).elim
      · exact ((Units.map (algebraMap (𝓞 K) K).toMonoidHom u.1).ne_zero
          (congrArg Subtype.val h)).elim
      · dsimp only at h
        exact congrArg some (Subtype.ext (Units.ext
          (IsFractionRing.injective (𝓞 K) K (Subtype.mk.inj h)))),
     by
      rintro ⟨f, hf⟩
      rcases (degreeZero_mem_zero_globalSections_iff_torsion f).mp hf with rfl | ⟨u, hu, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨u, hu⟩, rfl⟩⟩).symm

/-- Exact root-of-unity cardinality formula $\lvert H^0_{\mathrm{Ar}}(0_K) \rvert = w_K + 1$. -/
theorem degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one :
    Nat.card (0 : ArakelovDivisor K).globalSections = NumberField.Units.torsionOrder K + 1 := by
  classical
  let _ := Fintype.ofFinite (NumberField.Units.torsion K)
  rw [Nat.card_congr (degreeZeroZeroGlobalSectionsEquivOptionTorsion (K := K)),
    Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  rfl

/-- Membership $1 \in H^0_{\mathrm{Ar}}(0_K)$. -/
theorem degreeZero_one_mem_zero_globalSections : (1 : K) ∈ (0 : ArakelovDivisor K).globalSections :=
  (degreeZero_mem_zero_globalSections_iff_torsion 1).mpr
    (Or.inr ⟨1, (NumberField.Units.torsion K).one_mem, by simp⟩)

/-- Membership $-1 \in H^0_{\mathrm{Ar}}(0_K)$. -/
theorem degreeZero_neg_one_mem_zero_globalSections :
    (-1 : K) ∈ (0 : ArakelovDivisor K).globalSections := by
  refine (degreeZero_mem_zero_globalSections_iff_torsion (-1)).mpr (Or.inr ⟨-1, ?_, by simp⟩)
  rw [NumberField.Units.mem_torsion]
  intro w
  rw [← InfinitePlace.norm_embedding_eq]
  simp

/-- Lower bound $\lvert H^0_{\mathrm{Ar}}(0_K) \rvert \ge 3$ for every number field $K$. -/
theorem degreeZero_three_le_zero_natCard_globalSections :
    3 ≤ Nat.card (0 : ArakelovDivisor K).globalSections := by
  rw [degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one]
  obtain ⟨k, hk⟩ := NumberField.Units.even_torsionOrder K
  have hpos : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos K
  omega

/-- Every Arakelov divisor $D$ with $[D] = 0$ in $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$ satisfies
$\lvert H^0_{\mathrm{Ar}}(D) \rvert = \lvert H^0_{\mathrm{Ar}}(0) \rvert$. -/
theorem degreeZero_natCard_globalSections_of_mk_eq_zero {D : ArakelovDivisor K}
    (hmk : ArakelovClassGroup.mk D = 0) :
    Nat.card D.globalSections = Nat.card (0 : ArakelovDivisor K).globalSections := by
  have hlin : D.LinearlyEquivalent 0 := by
    rw [← ArakelovClassGroup.mk_eq_mk_iff, map_zero]
    exact hmk
  exact vanishing_natCard_globalSections_eq_of_linearlyEquivalent hlin

/-- If $\widehat{\deg}(D) = 0$ and $[D] \ne 0$, then $H^0_{\mathrm{Ar}}(D) = \{0\}$. -/
theorem degreeZero_smallSectionVanishing_of_mk_ne_zero {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) (hmk : ArakelovClassGroup.mk D ≠ 0) : smallSectionVanishing D := by
  rw [smallSectionVanishing_iff_forall_eq_zero]
  intro f hf
  by_contra hf0
  exact hmk (degreeZero_mk_eq_zero_of_mem_globalSections hdeg hf hf0)

/-- If $\widehat{\deg}(D) = 0$ and $[D] \ne 0$, then $\lvert H^0_{\mathrm{Ar}}(D) \rvert = 1$. -/
theorem degreeZero_natCard_globalSections_of_mk_ne_zero {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) (hmk : ArakelovClassGroup.mk D ≠ 0) : Nat.card D.globalSections = 1 :=
  (smallSectionVanishing_iff_natCard_eq_one D).mp
    (degreeZero_smallSectionVanishing_of_mk_ne_zero hdeg hmk)

/-- At degree zero, $[D] = 0$ iff $D$ admits a nonzero global section. -/
theorem degreeZero_mk_eq_zero_iff_not_smallSectionVanishing {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) : ArakelovClassGroup.mk D = 0 ↔ ¬ smallSectionVanishing D := by
  refine ⟨fun hmk hvan ↦ ?_, fun hnot ↦ ?_⟩
  · have hone : Nat.card D.globalSections = 1 :=
      (smallSectionVanishing_iff_natCard_eq_one D).mp hvan
    have hcard := degreeZero_natCard_globalSections_of_mk_eq_zero hmk
    have hthree := degreeZero_three_le_zero_natCard_globalSections (K := K)
    omega
  · by_contra hne
    exact hnot (degreeZero_smallSectionVanishing_of_mk_ne_zero hdeg hne)

/-- At degree zero, $[D] \ne 0$ iff $\lvert H^0_{\mathrm{Ar}}(D) \rvert = 1$. -/
theorem degreeZero_mk_ne_zero_iff_natCard_eq_one {D : ArakelovDivisor K} (hdeg : D.degree = 0) :
    ArakelovClassGroup.mk D ≠ 0 ↔ Nat.card D.globalSections = 1 := by
  rw [← smallSectionVanishing_iff_natCard_eq_one]
  refine ⟨degreeZero_smallSectionVanishing_of_mk_ne_zero hdeg, fun hvan hmk ↦ ?_⟩
  exact ((degreeZero_mk_eq_zero_iff_not_smallSectionVanishing hdeg).mp hmk) hvan

/-- **Degree-Zero Dichotomy**: when $\widehat{\deg}(D) = 0$, either $[D] \ne 0$ and
$\lvert H^0_{\mathrm{Ar}}(D) \rvert = 1$, or $[D] = 0$ and
$\lvert H^0_{\mathrm{Ar}}(D) \rvert = \lvert H^0_{\mathrm{Ar}}(0) \rvert$. -/
theorem degreeZero_dichotomy_natCard_globalSections {D : ArakelovDivisor K}
    (hdeg : D.degree = 0) :
    (ArakelovClassGroup.mk D ≠ 0 ∧ Nat.card D.globalSections = 1) ∨
      (ArakelovClassGroup.mk D = 0 ∧
        Nat.card D.globalSections = Nat.card (0 : ArakelovDivisor K).globalSections) := by
  by_cases hmk : ArakelovClassGroup.mk D = 0
  · exact Or.inr ⟨hmk, degreeZero_natCard_globalSections_of_mk_eq_zero hmk⟩
  · exact Or.inl ⟨hmk, degreeZero_natCard_globalSections_of_mk_ne_zero hdeg hmk⟩

/-- Upper bound $\lvert H^0_{\mathrm{Ar}}(D) \rvert \le \lvert H^0_{\mathrm{Ar}}(0) \rvert$ at
degree zero. -/
theorem degreeZero_natCard_globalSections_le {D : ArakelovDivisor K} (hdeg : D.degree = 0) :
    Nat.card D.globalSections ≤ Nat.card (0 : ArakelovDivisor K).globalSections := by
  rcases degreeZero_dichotomy_natCard_globalSections hdeg with ⟨_, hone⟩ | ⟨_, heq⟩
  · rw [hone]
    exact one_le_natCard_globalSections 0
  · exact heq.le

/-- **Uniform Multiple Bound at Degree Zero** ($\mathbb{N}$-multiples). -/
theorem degreeZero_nsmul_natCard_globalSections_le {D : ArakelovDivisor K} (hdeg : D.degree = 0)
    (m : ℕ) :
    Nat.card (m • D).globalSections ≤ Nat.card (0 : ArakelovDivisor K).globalSections := by
  apply degreeZero_natCard_globalSections_le
  rw [map_nsmul, hdeg, nsmul_zero]

/-- **Uniform Multiple Bound for Nonpositive Degree**: $\widehat{\deg}(D) \le 0 \implies
\lvert H^0_{\mathrm{Ar}}(m D) \rvert \le \lvert H^0_{\mathrm{Ar}}(0) \rvert$. -/
theorem vanishing_nsmul_natCard_globalSections_le_of_degree_nonpos {D : ArakelovDivisor K}
    (hdeg : D.degree ≤ 0) (m : ℕ) :
    Nat.card (m • D).globalSections ≤ Nat.card (0 : ArakelovDivisor K).globalSections := by
  rcases eq_or_lt_of_le hdeg with hzero | hneg
  · exact degreeZero_nsmul_natCard_globalSections_le hzero m
  · by_cases hm : m = 0
    · rw [hm, zero_smul]
    · rw [vanishing_nsmul_natCard_globalSections_of_degree_neg hneg hm]
      exact one_le_natCard_globalSections 0

end TorsionUnitsAndDegreeZeroDichotomy

section RationalAndCyclotomicComputations

/-- Over any number field $K$ admitting a real infinite place,
$H^0_{\mathrm{Ar}}(0_K) = \{-1, 0, 1\}$. -/
theorem degreeZero_zero_globalSections_of_isReal {K : Type*} [Field K] [NumberField K]
    {w : InfinitePlace K} (hw : w.IsReal) :
    (0 : ArakelovDivisor K).globalSections = {(-1 : K), 0, 1} := by
  ext f
  rw [degreeZero_mem_zero_globalSections_iff_torsion]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal hw ⟨u, hu⟩ with
        hone | hneg
      · change u = 1 at hone
        rw [hone]
        exact Or.inr (Or.inr (by simp))
      · change u = -1 at hneg
        rw [hneg]
        exact Or.inl (by simp)
  · rintro (rfl | rfl | rfl)
    · exact (degreeZero_mem_zero_globalSections_iff_torsion (-1)).mp
        degreeZero_neg_one_mem_zero_globalSections
    · exact Or.inl rfl
    · exact (degreeZero_mem_zero_globalSections_iff_torsion 1).mp
        degreeZero_one_mem_zero_globalSections

/-- Over any odd-degree number field $K$, $H^0_{\mathrm{Ar}}(0_K) = \{-1, 0, 1\}$. -/
theorem degreeZero_zero_globalSections_of_odd_finrank {K : Type*} [Field K] [NumberField K]
    (hodd : Odd (Module.finrank ℚ K)) :
    (0 : ArakelovDivisor K).globalSections = {(-1 : K), 0, 1} := by
  classical
  have hpos : 0 < InfinitePlace.nrRealPlaces K :=
    InfinitePlace.nrRealPlaces_pos_of_odd_finrank hodd
  rw [InfinitePlace.nrRealPlaces, Fintype.card_pos_iff] at hpos
  obtain ⟨⟨w, hw⟩⟩ := hpos
  exact degreeZero_zero_globalSections_of_isReal hw

/-- Over any odd-degree number field $K$, $\lvert H^0_{\mathrm{Ar}}(0_K) \rvert = 3$. -/
theorem degreeZero_zero_natCard_globalSections_of_odd_finrank {K : Type*} [Field K]
    [NumberField K] (hodd : Odd (Module.finrank ℚ K)) :
    Nat.card (0 : ArakelovDivisor K).globalSections = 3 := by
  rw [degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one,
    NumberField.Units.torsionOrder_eq_two_of_odd_finrank hodd]

/-- **Exact Global Sections over $\mathbb{Q}$**:
$H^0_{\mathrm{Ar}}(0_{\mathbb{Q}}) = \{-1, 0, 1\}$. -/
@[simp, grind =] theorem degreeZero_zero_globalSections_rat :
    (0 : ArakelovDivisor ℚ).globalSections = {(-1 : ℚ), 0, 1} :=
  degreeZero_zero_globalSections_of_odd_finrank (by simp)

/-- **Exact Global Section Count over $\mathbb{Q}$**:
$\lvert H^0_{\mathrm{Ar}}(0_{\mathbb{Q}}) \rvert = 3$. -/
@[grind =] theorem degreeZero_zero_natCard_globalSections_rat :
    Nat.card (0 : ArakelovDivisor ℚ).globalSections = 3 :=
  degreeZero_zero_natCard_globalSections_of_odd_finrank (by simp)

/-- Over $\mathbb{Q}$, every degree-zero Arakelov divisor satisfies
$\lvert H^0_{\mathrm{Ar}}(D) \rvert = 3$. -/
theorem degreeZero_natCard_globalSections_rat {D : ArakelovDivisor ℚ} (hdeg : D.degree = 0) :
    Nat.card D.globalSections = 3 := by
  have hpic : (⟨ArakelovClassGroup.mk D, by
      rw [ArakelovPicZero.mem_arakelovPicZero, ArakelovClassGroup.degree_mk]
      exact hdeg⟩ : ArakelovPicZero ℚ) = 0 := Subsingleton.elim _ _
  have hmk : ArakelovClassGroup.mk D = 0 := congrArg Subtype.val hpic
  rw [degreeZero_natCard_globalSections_of_mk_eq_zero hmk,
    degreeZero_zero_natCard_globalSections_rat]

/-- Over $\mathbb{Q}$, $H^0_{\mathrm{Ar}}(D) = \{0\}$ holds iff $\widehat{\deg}(D) < 0$. -/
theorem smallSectionVanishing_iff_degree_neg_rat (D : ArakelovDivisor ℚ) :
    smallSectionVanishing D ↔ D.degree < 0 := by
  refine ⟨fun hvan ↦ ?_, smallSectionVanishing_of_degree_neg⟩
  by_contra! hnonneg
  have hmink : (1 / 2 : ℝ) * Real.log |(NumberField.discr ℚ : ℝ)| +
      (InfinitePlace.nrComplexPlaces ℚ : ℝ) * Real.log (2 / Real.pi) ≤ D.degree := by
    simpa using hnonneg
  obtain ⟨f, hf⟩ := exists_unit_mem_globalSections_of_le_degree hmink
  exact ((smallSectionVanishing_iff_not_exists_unit D).mp hvan) ⟨f, hf⟩

/-- Over $\mathbb{Q}(\zeta_n)$ ($n \ge 1$), $\lvert H^0_{\mathrm{Ar}}(0) \rvert$ equals $n + 1$
for even $n$ and $2 n + 1$ for odd $n$. -/
theorem degreeZero_zero_natCard_globalSections_cyclotomic (n : ℕ) [NeZero n] :
    Nat.card (0 : ArakelovDivisor (CyclotomicField n ℚ)).globalSections =
      (if Even n then n else 2 * n) + 1 := by
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  rw [degreeZero_zero_natCard_globalSections_eq_torsionOrder_add_one,
    IsCyclotomicExtension.Rat.torsionOrder_eq (n := n) (K := CyclotomicField n ℚ)]

/-- Over $\mathbb{Q}(i) = \mathbb{Q}(\zeta_4)$, $\lvert H^0_{\mathrm{Ar}}(0) \rvert = 5$. -/
@[grind =] theorem degreeZero_zero_natCard_globalSections_cyclotomic_four :
    Nat.card (0 : ArakelovDivisor (CyclotomicField 4 ℚ)).globalSections = 5 := by
  rw [degreeZero_zero_natCard_globalSections_cyclotomic 4]
  have heven : Even (4 : ℕ) := by decide
  simp [heven]

/-- Over $\mathbb{Q}(\zeta_3)$, $\lvert H^0_{\mathrm{Ar}}(0) \rvert = 7$. -/
@[grind =] theorem degreeZero_zero_natCard_globalSections_cyclotomic_three :
    Nat.card (0 : ArakelovDivisor (CyclotomicField 3 ℚ)).globalSections = 7 := by
  rw [degreeZero_zero_natCard_globalSections_cyclotomic 3]
  have hnot : ¬ Even (3 : ℕ) := by decide
  simp [hnot]

end RationalAndCyclotomicComputations

section SharpnessAndArchimedeanDipoles

variable {K : Type*} [Field K] [NumberField K]

/-- The hypothesis $\widehat{\deg}(D) < 0$ cannot be weakened to $\widehat{\deg}(D) \le 0$. -/
theorem vanishing_not_forall_degree_nonpos_rat :
    ¬ ∀ D : ArakelovDivisor ℚ, D.degree ≤ 0 → D.globalSections = {0} := by
  intro hall
  exact smallSectionVanishing_not_zero_rat (hall 0 (by simp))

/-- Boundary sharpness of dual canonical ($H^1$) vanishing at $D = K_{\mathrm{Ar}}$. -/
theorem vanishing_sharp_canonicalDivisor :
    (canonicalDivisor K).degree = 2 * arakelovGenus K ∧
      ¬ smallSectionVanishing (canonicalDivisor K - canonicalDivisor K) ∧
      3 ≤ Nat.card (canonicalDivisor K - canonicalDivisor K).globalSections := by
  rw [sub_self]
  exact ⟨degree_canonicalDivisor_eq_two_mul_arakelovGenus,
    smallSectionVanishing_not_zero K, degreeZero_three_le_zero_natCard_globalSections⟩

/-- Existence of a degree-zero divisor with $H^0_{\mathrm{Ar}}(D) = \{0\}$ is equivalent to
nontriviality of $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$. -/
theorem degreeZero_exists_nonprincipal_iff_nontrivial_picZero :
    (∃ D : ArakelovDivisor K, D.degree = 0 ∧ smallSectionVanishing D) ↔
      Nontrivial (ArakelovPicZero K) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨D, hdeg, hvan⟩
    have hmk : ArakelovClassGroup.mk D ≠ 0 :=
      (degreeZero_mk_ne_zero_iff_natCard_eq_one hdeg).mpr
        ((smallSectionVanishing_iff_natCard_eq_one D).mp hvan)
    refine ⟨⟨⟨ArakelovClassGroup.mk D, by
        rw [ArakelovPicZero.mem_arakelovPicZero, ArakelovClassGroup.degree_mk]
        exact hdeg⟩, 0, ?_⟩⟩
    intro heq
    exact hmk (congrArg Subtype.val heq)
  · intro hnt
    obtain ⟨x, hx0⟩ := exists_ne (0 : ArakelovPicZero K)
    obtain ⟨D, hD_mk⟩ := ArakelovClassGroup.mk_surjective x.1
    have hdeg : D.degree = 0 := by
      have hx_deg : ArakelovClassGroup.degree x.1 = 0 := x.2
      rwa [← hD_mk, ArakelovClassGroup.degree_mk] at hx_deg
    have hmk : ArakelovClassGroup.mk D ≠ 0 := by
      intro hzero
      apply hx0
      apply Subtype.ext
      rw [← hD_mk]
      exact hzero
    exact ⟨D, hdeg, degreeZero_smallSectionVanishing_of_mk_ne_zero hdeg hmk⟩

/-- The *balanced archimedean dipole* $D_{w_1, w_2}(t) \in \mathrm{Div}_{\mathrm{Ar}}(K)$ assigning
weight $t / n_{w_1} - t / n_{w_2}$ via single-place indicators at $w_1$ and $w_2$. -/
noncomputable def degreeZeroArchDipole (w₁ w₂ : InfinitePlace K) (t : ℝ) : ArakelovDivisor K :=
  ofInfinite fun w ↦
    Set.indicator {w₁} (fun _ ↦ t / (w₁.mult : ℝ)) w -
      Set.indicator {w₂} (fun _ ↦ t / (w₂.mult : ℝ)) w

/-- Definitional unfolding of `degreeZeroArchDipole`. -/
lemma degreeZeroArchDipole_def (w₁ w₂ : InfinitePlace K) (t : ℝ) :
    degreeZeroArchDipole w₁ w₂ t =
      ofInfinite (fun w ↦
        Set.indicator {w₁} (fun _ ↦ t / (w₁.mult : ℝ)) w -
          Set.indicator {w₂} (fun _ ↦ t / (w₂.mult : ℝ)) w) := rfl

/-- The finite part of `degreeZeroArchDipole w₁ w₂ t` vanishes identically. -/
@[simp, grind =] lemma degreeZeroArchDipole_finPart (w₁ w₂ : InfinitePlace K) (t : ℝ) :
    (degreeZeroArchDipole w₁ w₂ t).finPart = 0 := rfl

/-- Coordinate formula for the archimedean part of `degreeZeroArchDipole w₁ w₂ t`. -/
@[simp, grind =] lemma degreeZeroArchDipole_infPart_apply (w₁ w₂ w : InfinitePlace K) (t : ℝ) :
    (degreeZeroArchDipole w₁ w₂ t).infPart w =
      Set.indicator {w₁} (fun _ ↦ t / (w₁.mult : ℝ)) w -
        Set.indicator {w₂} (fun _ ↦ t / (w₂.mult : ℝ)) w := rfl

/-- Evaluation `degreeZeroArchDipole w₁ w₂ 0 = 0`. -/
@[simp, grind =] theorem degreeZeroArchDipole_zero (w₁ w₂ : InfinitePlace K) :
    degreeZeroArchDipole w₁ w₂ 0 = 0 := by
  ext w
  · rfl
  · simp [degreeZeroArchDipole_infPart_apply]

/-- Additivity of `degreeZeroArchDipole w₁ w₂` in `t`. -/
theorem degreeZeroArchDipole_add (w₁ w₂ : InfinitePlace K) (s t : ℝ) :
    degreeZeroArchDipole w₁ w₂ (s + t) =
      degreeZeroArchDipole w₁ w₂ s + degreeZeroArchDipole w₁ w₂ t := by
  ext w
  · simp
  · have hind : ∀ u : InfinitePlace K,
        Set.indicator {u} (fun _ ↦ (s + t) / (u.mult : ℝ)) w =
          Set.indicator {u} (fun _ ↦ s / (u.mult : ℝ)) w +
            Set.indicator {u} (fun _ ↦ t / (u.mult : ℝ)) w := fun u ↦ by
      by_cases hwu : w = u
      · subst hwu
        simp [add_div]
      · simp [Set.mem_singleton_iff, hwu]
    simp only [degreeZeroArchDipole_infPart_apply, add_infPart, Pi.add_apply, hind]
    ring

/-- Degree vanishing `(degreeZeroArchDipole w₁ w₂ t).degree = 0` for $w_1 \ne w_2$. -/
theorem degreeZeroArchDipole_degree {w₁ w₂ : InfinitePlace K} (hw : w₁ ≠ w₂) (t : ℝ) :
    (degreeZeroArchDipole w₁ w₂ t).degree = 0 := by
  classical
  have _ := hw
  rw [degreeZeroArchDipole_def, degree_ofInfinite]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hsingle : ∀ u : InfinitePlace K,
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * Set.indicator {u} (fun _ ↦ t / (u.mult : ℝ)) w) = t := fun u ↦ by
    rw [Finset.sum_eq_single u]
    · simp only [Set.mem_singleton_iff, Set.indicator_of_mem]
      exact mul_div_cancel₀ t InfinitePlace.mult_coe_ne_zero
    · intro w _ hne
      simp [Set.mem_singleton_iff, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ u)).elim
  rw [hsingle w₁, hsingle w₂, sub_self]

/-- Injectivity of `t ↦ degreeZeroArchDipole w₁ w₂ t` for $w_1 \ne w_2$. -/
theorem degreeZeroArchDipole_injective {w₁ w₂ : InfinitePlace K} (hw : w₁ ≠ w₂) :
    Function.Injective (degreeZeroArchDipole w₁ w₂) := by
  intro s t hst
  have heval := congrFun (congrArg ArakelovDivisor.infPart hst) w₁
  simp only [degreeZeroArchDipole_infPart_apply, Set.mem_singleton_iff, Set.indicator_of_mem,
    hw, not_false_eq_true, Set.indicator_of_notMem, sub_zero] at heval
  exact (div_left_inj₀ InfinitePlace.mult_coe_ne_zero).mp heval

private lemma countable_principalSubgroup :
    (principalSubgroup K : Set (ArakelovDivisor K)).Countable := by
  have hK : Countable K :=
    (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.mpr inferInstance
  have hKx : Countable Kˣ := Units.val_injective.countable
  have hAdd : Countable (Additive Kˣ) := Additive.ofMul.symm.countable_iff.mpr hKx
  rw [principalSubgroup_def]
  exact Set.countable_range (principalDivisorAddHom (K := K))

/-- Whenever $\lvert \Sigma_\infty(K) \rvert \ge 2$, there exists a non-principal balanced
archimedean dipole of degree $0$ with $H^0_{\mathrm{Ar}}(D) = \{0\}$ and
$\lvert H^0_{\mathrm{Ar}}(D) \rvert = 1$. -/
theorem degreeZero_exists_nonprincipal_archDipole (hnt : Nontrivial (InfinitePlace K)) :
    ∃ (w₁ w₂ : InfinitePlace K) (t : ℝ),
      w₁ ≠ w₂ ∧
        (degreeZeroArchDipole w₁ w₂ t).degree = 0 ∧
        ArakelovClassGroup.mk (degreeZeroArchDipole w₁ w₂ t) ≠ 0 ∧
        smallSectionVanishing (degreeZeroArchDipole w₁ w₂ t) ∧
        Nat.card (degreeZeroArchDipole w₁ w₂ t).globalSections = 1 := by
  obtain ⟨w₁, w₂, hw⟩ := @exists_pair_ne (InfinitePlace K) hnt
  have hnot_all : ¬ ∀ t : ℝ, degreeZeroArchDipole w₁ w₂ t ∈ principalSubgroup K := by
    intro hall
    have hcnt_sub : Countable (principalSubgroup K) := countable_principalSubgroup.to_subtype
    let φ : ℝ → principalSubgroup K := fun t ↦ ⟨degreeZeroArchDipole w₁ w₂ t, hall t⟩
    have hφ_inj : Function.Injective φ :=
      fun s t hst ↦ degreeZeroArchDipole_injective hw (congrArg Subtype.val hst)
    have hcnt_R : Countable ℝ := hφ_inj.countable
    exact Cardinal.not_countable_real Set.countable_univ
  push Not at hnot_all
  obtain ⟨t, ht⟩ := hnot_all
  have hdeg : (degreeZeroArchDipole w₁ w₂ t).degree = 0 := degreeZeroArchDipole_degree hw t
  have hmk : ArakelovClassGroup.mk (degreeZeroArchDipole w₁ w₂ t) ≠ 0 := by
    rwa [Ne, ArakelovClassGroup.mk_eq_zero_iff]
  have hvan : smallSectionVanishing (degreeZeroArchDipole w₁ w₂ t) :=
    degreeZero_smallSectionVanishing_of_mk_ne_zero hdeg hmk
  exact ⟨w₁, w₂, t, hw, hdeg, hmk, hvan,
    (smallSectionVanishing_iff_natCard_eq_one _).mp hvan⟩

omit [NumberField K] in
private lemma mult_le_two_of_infinitePlace (w : InfinitePlace K) : w.mult ≤ 2 := by
  by_cases hw : w.IsReal
  · rw [hw.mult_eq_one]
    omega
  · rw [(not_isReal_iff_isComplex.mp hw).mult_eq_two]

/-- Every number field of degree $[K : \mathbb{Q}] > 2$ admits a purely archimedean degree-zero
non-principal divisor with $H^0_{\mathrm{Ar}}(D) = \{0\}$. -/
theorem degreeZero_exists_nonprincipal_of_two_lt_finrank (hfin : 2 < Module.finrank ℚ K) :
    ∃ D : ArakelovDivisor K,
      D.finPart = 0 ∧ D.degree = 0 ∧ ArakelovClassGroup.mk D ≠ 0 ∧
        D.globalSections = {0} ∧ Nat.card D.globalSections = 1 := by
  have hsum : Module.finrank ℚ K ≤ 2 * Fintype.card (InfinitePlace K) := by
    rw [← InfinitePlace.sum_mult_eq]
    calc (∑ w : InfinitePlace K, w.mult)
        ≤ ∑ _ : InfinitePlace K, 2 :=
          Finset.sum_le_sum fun w _ ↦ mult_le_two_of_infinitePlace w
      _ = 2 * Fintype.card (InfinitePlace K) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcard : 1 < Fintype.card (InfinitePlace K) := by omega
  obtain ⟨w₁, w₂, t, _, hdeg, hmk, hvan, hnat⟩ :=
    degreeZero_exists_nonprincipal_archDipole (Fintype.one_lt_card_iff_nontrivial.mp hcard)
  exact ⟨degreeZeroArchDipole w₁ w₂ t, degreeZeroArchDipole_finPart w₁ w₂ t, hdeg, hmk, hvan, hnat⟩

/-- Every totally real number field of degree $[K : \mathbb{Q}] > 1$ (e.g.\ $\mathbb{Q}(\sqrt{2})$)
admits a purely archimedean degree-zero non-principal divisor with $H^0_{\mathrm{Ar}}(D) =
\{0\}$. -/
theorem degreeZero_exists_nonprincipal_of_isTotallyReal_of_one_lt_finrank [IsTotallyReal K]
    (hfin : 1 < Module.finrank ℚ K) :
    ∃ D : ArakelovDivisor K,
      D.finPart = 0 ∧ D.degree = 0 ∧ ArakelovClassGroup.mk D ≠ 0 ∧
        D.globalSections = {0} ∧ Nat.card D.globalSections = 1 := by
  have hsum : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
    rw [← InfinitePlace.sum_mult_eq]
    have hones : (∑ w : InfinitePlace K, w.mult) = ∑ _ : InfinitePlace K, 1 :=
      Finset.sum_congr rfl fun w _ ↦ (IsTotallyReal.isReal w).mult_eq_one
    rw [hones, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hcard : 1 < Fintype.card (InfinitePlace K) := by omega
  obtain ⟨w₁, w₂, t, _, hdeg, hmk, hvan, hnat⟩ :=
    degreeZero_exists_nonprincipal_archDipole (Fintype.one_lt_card_iff_nontrivial.mp hcard)
  exact ⟨degreeZeroArchDipole w₁ w₂ t, degreeZeroArchDipole_finPart w₁ w₂ t, hdeg, hmk, hvan, hnat⟩

/-- Concrete unconditional degree-zero non-principal vanishing witness on $\mathbb{Q}(\zeta_5)$. -/
theorem degreeZero_exists_nonprincipal_vanishing_cyclotomic_five :
    ∃ D : ArakelovDivisor (CyclotomicField 5 ℚ),
      D.finPart = 0 ∧ D.degree = 0 ∧ ArakelovClassGroup.mk D ≠ 0 ∧
        D.globalSections = {0} ∧ Nat.card D.globalSections = 1 := by
  apply degreeZero_exists_nonprincipal_of_two_lt_finrank
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  have htor : NumberField.Units.torsionOrder (CyclotomicField 5 ℚ) = 10 := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 5) (K := CyclotomicField 5 ℚ)]
    have hnot : ¬ Even (5 : ℕ) := by decide
    simp [hnot]
  have hle := TauCeti.NumberField.Units.totient_torsionOrder_le_finrank (K := CyclotomicField 5 ℚ)
  rw [htor] at hle
  have htot : Nat.totient 10 = 4 := by decide
  omega

end SharpnessAndArchimedeanDipoles

end ArakelovDivisor

end NumberField
