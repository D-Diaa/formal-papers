/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.ConstructibleFunction
public import PaperLib.AlgebraicGeometry.RiemannRoch.AluffiChernCalculus
public import PaperLib.AlgebraicGeometry.Singularity.EulerObstruction
public import PaperLib.RingTheory.IntegralClosure.Ideal

/-!
# Chern–Fulton, Milnor, Chern–Mather, and Logarithmic SNC Characteristic Classes

This module develops formal power-series, polynomial, and constructible-Euler calculus for
characteristic classes of singular and stratified varieties:

1. **Chern–Fulton classes, hypersurface Segre series, and integral-closure invariance**:
   the formal Chern–Fulton series $c_{\mathrm{F}}(V) = c(TM) \cdot s(V, M)$ on
   $R\llbracket X \rrbracket$ (`chernFultonSeries`), ring-homomorphism functoriality, Fulton's
   bundle-transfer law, the hypersurface Segre and Chern–Fulton series $L X (1 + L X)^{-1}$ and
   $c(TM) \cdot L X (1 + L X)^{-1}$ (`hypersurfaceSegreSeries`, `hypersurfaceChernFultonSeries`),
   and integral-closure invariance `IsSegreIntegralClosureInvariant` bridging Northcott–Rees
   ideal reductions (`Ideal.IsReduction`) and integral generators (`Ideal.IsIntegralOverIdeal`).
2. **Parusiński–Pragacz–Aluffi Milnor series and rational-series identities**:
   the formal hypersurface Milnor class series `hypersurfaceMilnorSeries`, the exact degree-$d$
   two-parameter tensor-twist equivalence `coeff_aluffiMilnor_eq_segreTwist` relating
   $((1 + L X) c(T^* X \otimes \mathcal{O}(L)) (1 + h X)^{-1} s(J, M))_d$ to
   $((1 + (L - h) X)^{-1} \mathcal{M}_d(L, c(T X), s(J, M)))_d$, its $s(J, M) = 1$ specialization,
   and explicit two-parameter coefficient, cleared-denominator, and hypersurface-Segre identities
   for $(1 + a X)^{-1} (1 + b X)^{-1}$ and $(1 + a X)^{-1} s(b)$.
3. **Logarithmic SNC characteristic series and Holme's polar-degree transform**:
   logarithmic tangent and cotangent Chern series `logTangentChernSeries` and
   `logCotangentChernSeries`, stratum inclusion-exclusion
   `snc_stratum_csm_sum_eq_logTangentChernSeries`, and Holme's polar-degree binomial transform
   `holmePolarClass` with its degree-$d$ power-series realization.
4. **CSM–Euler polynomial involution and constructible Euler–Mather pairing**:
   the CSM degree polynomial `csmDegreePoly` and section Euler polynomial `sectionEulerPoly`
   bridging `aluffiEulerInvolution` to $\sum (-1)^j c_j = \chi_0 - \chi_1$, two-divisor
   constructible Euler inclusion-exclusion `constructibleEulerContent_sdiff_union`, and
   `stratifiedEulerMather` pairing `stratumEulerObstruction` with
   `Topology.ConstructibleEulerContent` (recovering the ambient Euler characteristic on a smooth
   single-stratum space).

## Main declarations

In `namespace PaperLib.AlgebraicGeometry`:

* `chernFultonSeries`, `chernFultonSeries_transfer`, `hypersurfaceSegreSeries`,
  `hypersurfaceChernFultonSeries`, `IsSegreIntegralClosureInvariant`,
  `IsSegreIntegralClosureInvariant.eq_of_isReduction`,
  `IsSegreIntegralClosureInvariant.eq_of_le_of_forall_isIntegralOverIdeal`
* `aluffiTensorLine_binomialSeries`, `hypersurfaceMilnorSeries`,
  `coeff_aluffiMilnor_eq_segreTwist`, `coeff_aluffiMilnor_eq_segreTwist_one`,
  `coeff_binomialSeries_neg_one_mul`, `sub_mul_coeff_binomialSeries_neg_one_mul`,
  `coeff_X_pow_mul_binomialSeries_neg_one_mul`,
  `binomialSeries_neg_one_mul_eq_hypersurfaceSegre`,
  `binomialSeries_neg_one_mul_add_hypersurfaceSegre`,
  `coeff_binomialSeries_neg_one_mul_hypersurfaceSegre`,
  `sub_mul_coeff_binomialSeries_neg_one_mul_hypersurfaceSegre`
* `logTangentChernSeries`, `logCotangentChernSeries`, `logCotangentChernSeries_eq`,
  `snc_stratum_csm_sum_eq_logTangentChernSeries`, `holmePolarClass`, `sum_holmePolarClass_eq`,
  `coeff_binomialSeries_one_two_mul_eq_sum_holmePolarClass`
* `csmDegreePoly`, `sectionEulerPoly`,
  `sum_neg_one_pow_mul_eq_sub_of_aluffiEulerInvolution`,
  `constructibleEulerContent_sdiff_union`, `stratifiedEulerMather`,
  `stratifiedEulerMather_single`
-/

public section

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Chern–Fulton Classes, Hypersurface Segre Series, and Integral-Closure Invariance -/

section ChernFultonAndHypersurface

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The formal Chern–Fulton characteristic series $c_{\mathrm{F}}(V) = c(TM) \cdot s(V, M) \in
R\llbracket X \rrbracket$ of a subscheme $V \hookrightarrow M$ with ambient total Chern series
`cTM` and Segre series `sVM`. -/
noncomputable def chernFultonSeries (cTM sVM : PowerSeries R) : PowerSeries R :=
  cTM * sVM

/-- Definitional unfolding of `chernFultonSeries`. -/
lemma chernFultonSeries_def (cTM sVM : PowerSeries R) :
    chernFultonSeries cTM sVM = cTM * sVM := by rfl

/-- Cauchy convolution formula for the $n$-th coefficient of `chernFultonSeries cTM sVM`. -/
@[simp, grind =] lemma coeff_chernFultonSeries (cTM sVM : PowerSeries R) (n : ℕ) :
    (chernFultonSeries cTM sVM).coeff n =
      ∑ p ∈ Finset.antidiagonal n, cTM.coeff p.1 * sVM.coeff p.2 := by
  rw [chernFultonSeries_def, PowerSeries.coeff_mul]

/-- Ring-homomorphism functoriality of `chernFultonSeries` under `PowerSeries.map`. -/
theorem chernFultonSeries_map (φ : R →+* S) (cTM sVM : PowerSeries R) :
    (chernFultonSeries cTM sVM).map φ = chernFultonSeries (cTM.map φ) (sVM.map φ) := by
  rw [chernFultonSeries_def, chernFultonSeries_def, map_mul]

/-- Fulton's bundle-transfer law for formal Chern–Fulton series: if two ambient smooth embeddings
give equal Chern–Fulton series $c_1 s_1 = c_2 s_2$ and $c_1$ has unit constant term
$u \in R^\times$, then $s_1 = c_1^{-1} c_2 s_2$. -/
theorem chernFultonSeries_transfer {c₁ s₁ c₂ s₂ : PowerSeries R} (u : Rˣ)
    (hc₁ : PowerSeries.constantCoeff c₁ = u)
    (h : chernFultonSeries c₁ s₁ = chernFultonSeries c₂ s₂) :
    s₁ = c₁.invOfUnit u * c₂ * s₂ := by
  rw [chernFultonSeries_def, chernFultonSeries_def] at h
  calc
    s₁ = (c₁.invOfUnit u * c₁) * s₁ := by rw [PowerSeries.invOfUnit_mul c₁ u hc₁, one_mul]
    _ = c₁.invOfUnit u * (c₁ * s₁) := by ring
    _ = c₁.invOfUnit u * (c₂ * s₂) := by rw [h]
    _ = c₁.invOfUnit u * c₂ * s₂ := by ring

/-- The formal Segre series $s(D, M) = L X (1 + L X)^{-1} \in R\llbracket X \rrbracket$ of an
effective Cartier divisor $D$ with first Chern class $L \in R$. -/
noncomputable def hypersurfaceSegreSeries (L : R) : PowerSeries R :=
  PowerSeries.C L * PowerSeries.X * binomialSeries L (-1)

/-- Definitional unfolding of `hypersurfaceSegreSeries`. -/
lemma hypersurfaceSegreSeries_def (L : R) :
    hypersurfaceSegreSeries L = PowerSeries.C L * PowerSeries.X * binomialSeries L (-1) := by rfl

/-- Relation $L X (1 + L X)^{-1} = 1 - (1 + L X)^{-1}$ in $R\llbracket X \rrbracket$. -/
theorem hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one (L : R) :
    hypersurfaceSegreSeries L = 1 - binomialSeries L (-1) := by
  have h1 : binomialSeries L 1 * binomialSeries L (-1) = 1 := binomialSeries_mul_neg L 1
  rw [binomialSeries_one, add_mul, one_mul] at h1
  rw [hypersurfaceSegreSeries_def]
  exact eq_sub_of_add_eq' h1

/-- Constant coefficient of `hypersurfaceSegreSeries L` vanishes. -/
@[simp, grind =] lemma coeff_hypersurfaceSegreSeries_zero (L : R) :
    (hypersurfaceSegreSeries L).coeff 0 = 0 := by
  rw [hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one, map_sub,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_one,
    constantCoeff_binomialSeries, sub_self]

/-- For $n \ge 0$, the degree-$(n + 1)$ coefficient of `hypersurfaceSegreSeries L` is
$(-1)^n L^{n + 1}$. -/
@[simp, grind =] lemma coeff_hypersurfaceSegreSeries_succ (L : R) (n : ℕ) :
    (hypersurfaceSegreSeries L).coeff (n + 1) = (-1 : R) ^ n * L ^ (n + 1) := by
  rw [hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one, map_sub, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero n), zero_sub, binomialSeries_neg_one, PowerSeries.coeff_mk,
    neg_eq_neg_one_mul L, mul_pow, pow_succ (-1 : R) n]
  ring

/-- The formal Chern–Fulton series $c_{\mathrm{F}}(D) = c(TM) \cdot L X (1 + L X)^{-1}$ of a
hypersurface $D$ with class $L$ in a smooth ambient variety with total Chern series `cTM`. -/
noncomputable def hypersurfaceChernFultonSeries (cTM : PowerSeries R) (L : R) : PowerSeries R :=
  chernFultonSeries cTM (hypersurfaceSegreSeries L)

/-- Definitional unfolding of `hypersurfaceChernFultonSeries`. -/
lemma hypersurfaceChernFultonSeries_def (cTM : PowerSeries R) (L : R) :
    hypersurfaceChernFultonSeries cTM L = cTM * hypersurfaceSegreSeries L := by rfl

/-- Adjunction difference form $c_{\mathrm{F}}(D) = c(TM) - c(TM)(1 + L X)^{-1}$ in
$R\llbracket X \rrbracket$. -/
theorem hypersurfaceChernFultonSeries_eq_sub (cTM : PowerSeries R) (L : R) :
    hypersurfaceChernFultonSeries cTM L = cTM - cTM * binomialSeries L (-1) := by
  rw [hypersurfaceChernFultonSeries_def, hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one,
    mul_sub, mul_one]

/-- Coefficient formula for `hypersurfaceChernFultonSeries`. -/
@[simp, grind =] lemma coeff_hypersurfaceChernFultonSeries (cTM : PowerSeries R) (L : R) (n : ℕ) :
    (hypersurfaceChernFultonSeries cTM L).coeff n =
      cTM.coeff n - (cTM * binomialSeries L (-1)).coeff n := by
  rw [hypersurfaceChernFultonSeries_eq_sub, map_sub]

/-- A Segre-type invariant $s : \mathrm{Ideal}\, R \to A$ is **integral-closure invariant** if
ideals with the same integral closure have the same value under $s$. -/
def IsSegreIntegralClosureInvariant {A : Type*} (s : Ideal R → A) : Prop :=
  ∀ ⦃I J : Ideal R⦄, I.integralClosureIdeal = J.integralClosureIdeal → s I = s J

/-- Definitional unfolding of `IsSegreIntegralClosureInvariant`. -/
lemma isSegreIntegralClosureInvariant_def {A : Type*} (s : Ideal R → A) :
    IsSegreIntegralClosureInvariant s =
      (∀ ⦃I J : Ideal R⦄, I.integralClosureIdeal = J.integralClosureIdeal → s I = s J) := by rfl

/-- Characterization of `IsSegreIntegralClosureInvariant`. -/
lemma isSegreIntegralClosureInvariant_iff {A : Type*} (s : Ideal R → A) :
    IsSegreIntegralClosureInvariant s ↔
      ∀ ⦃I J : Ideal R⦄, I.integralClosureIdeal = J.integralClosureIdeal → s I = s J := by rfl

/-- Any integral-closure-invariant functional assigns the same value to an ideal and its
Northcott–Rees reduction whenever the ambient ideal is finitely generated. -/
theorem IsSegreIntegralClosureInvariant.eq_of_isReduction {A : Type*} {s : Ideal R → A}
    (hs : IsSegreIntegralClosureInvariant s) {I J : Ideal R} (hred : I.IsReduction J)
    (hJ : J.FG) : s I = s J := by
  exact hs ((Ideal.isReduction_iff_integralClosureIdeal_eq hred.le hJ).mp hred)

/-- If $I \le J$ and every element of $J$ is integral over $I$, then any integral-closure-invariant
functional satisfies $s(I) = s(J)$. -/
theorem IsSegreIntegralClosureInvariant.eq_of_le_of_forall_isIntegralOverIdeal {A : Type*}
    {s : Ideal R → A} (hs : IsSegreIntegralClosureInvariant s) {I J : Ideal R} (hIJ : I ≤ J)
    (hint : ∀ x ∈ J, I.IsIntegralOverIdeal x) : s I = s J := by
  have hle : J ≤ I.integralClosureIdeal := fun x hx ↦
    (Ideal.mem_integralClosureIdeal_iff_isIntegralOverIdeal I x).mpr (hint x hx)
  exact hs (le_antisymm (Ideal.integralClosureIdeal_mono hIJ)
    ((Ideal.integralClosureIdeal_mono hle).trans_eq (Ideal.integralClosureIdeal_idem I)))

end ChernFultonAndHypersurface

/-! ### 2. Parusiński–Pragacz–Aluffi Milnor Series and Tensor-Twist Integral Equivalence -/

section AluffiMilnorSeries

variable {R : Type*} [CommRing R]

/-- Tensor-twist formula on binomial power series:
$(1 + L_1 X)^z \otimes L_2 = (1 + (L_1 + L_2) X)^z (1 + L_2 X)^{-z}$. -/
theorem aluffiTensorLine_binomialSeries (L₁ L₂ : R) (z : ℤ) :
    aluffiTensorLine (binomialSeries L₁ z) L₂ =
      binomialSeries (L₁ + L₂) z * binomialSeries L₂ (-z) := by
  have hinv_u : (((PowerSeries.oneAddLinearUnit L₂)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) =
      binomialSeries L₂ (-1) := by
    rw [binomialSeries_eq_zpow_oneAddLinearUnit L₂ (-1), zpow_neg_one]
  have hsubst : ∀ M : R,
      aluffiTensorLine (1 + PowerSeries.C M * PowerSeries.X) L₂ =
        (1 + PowerSeries.C (M + L₂) * PowerSeries.X) * binomialSeries L₂ (-1) := fun M ↦ by
    rw [aluffiTensorLine_add, aluffiTensorLine_one, aluffiTensorLine_eq_subst,
      PowerSeries.subst_mul (PowerSeries.hasSubst_twistSubstSeries L₂), PowerSeries.subst_C,
      PowerSeries.subst_X (PowerSeries.hasSubst_twistSubstSeries L₂),
      PowerSeries.twistSubstSeries_def, hinv_u]
    have h1 : (1 : PowerSeries R) = binomialSeries L₂ 1 * binomialSeries L₂ (-1) :=
      (binomialSeries_mul_neg L₂ 1).symm
    conv_lhs => rw [h1, binomialSeries_one]
    change (1 + PowerSeries.C L₂ * PowerSeries.X) * binomialSeries L₂ (-1) +
        PowerSeries.C M * (PowerSeries.X * binomialSeries L₂ (-1)) = _
    rw [map_add]
    ring
  have h1 : aluffiTensorLine (binomialSeries L₁ 1) L₂ =
      binomialSeries (L₁ + L₂) 1 * binomialSeries L₂ (-1) := by
    rw [binomialSeries_one, binomialSeries_one, hsubst L₁]
  have hneg1 : aluffiTensorLine (binomialSeries L₁ (-1)) L₂ =
      binomialSeries (L₁ + L₂) (-1) * binomialSeries L₂ 1 := by
    have hmul : aluffiTensorLine (binomialSeries L₁ 1) L₂ *
        aluffiTensorLine (binomialSeries L₁ (-1)) L₂ = 1 := by
      rw [← aluffiTensorLine_mul, binomialSeries_mul_neg, aluffiTensorLine_one]
    have hinv : (binomialSeries (L₁ + L₂) (-1) * binomialSeries L₂ 1) *
        aluffiTensorLine (binomialSeries L₁ 1) L₂ = 1 := by
      rw [h1]
      calc
        binomialSeries (L₁ + L₂) (-1) * binomialSeries L₂ 1 *
            (binomialSeries (L₁ + L₂) 1 * binomialSeries L₂ (-1))
          = (binomialSeries (L₁ + L₂) 1 * binomialSeries (L₁ + L₂) (-1)) *
              (binomialSeries L₂ 1 * binomialSeries L₂ (-1)) := by ring
        _ = 1 := by rw [binomialSeries_mul_neg, binomialSeries_mul_neg, mul_one]
    calc
      aluffiTensorLine (binomialSeries L₁ (-1)) L₂
        = ((binomialSeries (L₁ + L₂) (-1) * binomialSeries L₂ 1) *
            aluffiTensorLine (binomialSeries L₁ 1) L₂) *
            aluffiTensorLine (binomialSeries L₁ (-1)) L₂ := by rw [hinv, one_mul]
      _ = (binomialSeries (L₁ + L₂) (-1) * binomialSeries L₂ 1) *
            (aluffiTensorLine (binomialSeries L₁ 1) L₂ *
              aluffiTensorLine (binomialSeries L₁ (-1)) L₂) := by ring
      _ = binomialSeries (L₁ + L₂) (-1) * binomialSeries L₂ 1 := by rw [hmul, mul_one]
  refine Int.induction_on z ?_ ?_ ?_
  · simp
  · intro n ih
    rw [← binomialSeries_mul, aluffiTensorLine_mul, ih, h1]
    calc
      binomialSeries (L₁ + L₂) n * binomialSeries L₂ (-n) *
          (binomialSeries (L₁ + L₂) 1 * binomialSeries L₂ (-1))
        = (binomialSeries (L₁ + L₂) n * binomialSeries (L₁ + L₂) 1) *
            (binomialSeries L₂ (-n) * binomialSeries L₂ (-1)) := by ring
      _ = binomialSeries (L₁ + L₂) (n + 1) * binomialSeries L₂ (-(n + 1)) := by
          rw [binomialSeries_mul, binomialSeries_mul]; congr 2; omega
  · intro n ih
    rw [sub_eq_add_neg, ← binomialSeries_mul, aluffiTensorLine_mul, ih, hneg1]
    calc
      binomialSeries (L₁ + L₂) (-n) * binomialSeries L₂ (-(-n)) *
          (binomialSeries (L₁ + L₂) (-1) * binomialSeries L₂ 1)
        = (binomialSeries (L₁ + L₂) (-n) * binomialSeries (L₁ + L₂) (-1)) *
            (binomialSeries L₂ n * binomialSeries L₂ 1) := by rw [neg_neg]; ring
      _ = binomialSeries (L₁ + L₂) (-n + -1) * binomialSeries L₂ (-(-n - 1)) := by
          rw [binomialSeries_mul, binomialSeries_mul]; congr 2; omega

/-- Parusiński–Pragacz–Aluffi formal hypersurface Milnor series
$\mathcal{M}_d(L, c(TM), s(J, M)) = (-1)^d (1 + L X)^{-1} c(TM) (s(J, M)^\vee \otimes L) \in
R\llbracket X \rrbracket$. -/
noncomputable def hypersurfaceMilnorSeries (d : ℕ) (L : R) (cTM sJM : PowerSeries R) :
    PowerSeries R :=
  ((-1 : R) ^ d) • (binomialSeries L (-1) * cTM * aluffiTensorLine (aluffiDual sJM) L)

/-- Definitional unfolding of `hypersurfaceMilnorSeries`. -/
lemma hypersurfaceMilnorSeries_def (d : ℕ) (L : R) (cTM sJM : PowerSeries R) :
    hypersurfaceMilnorSeries d L cTM sJM =
      ((-1 : R) ^ d) • (binomialSeries L (-1) * cTM * aluffiTensorLine (aluffiDual sJM) L) := by rfl

/-- Coefficient evaluation of `hypersurfaceMilnorSeries`. -/
@[simp, grind =] lemma coeff_hypersurfaceMilnorSeries (d : ℕ) (L : R) (cTM sJM : PowerSeries R)
    (n : ℕ) :
    (hypersurfaceMilnorSeries d L cTM sJM).coeff n =
      (-1 : R) ^ d *
        (binomialSeries L (-1) * cTM * aluffiTensorLine (aluffiDual sJM) L).coeff n := by
  rw [hypersurfaceMilnorSeries_def, PowerSeries.coeff_smul, smul_eq_mul]

/-- Exact degree-$d$ Parusiński–Pragacz–Aluffi tensor-twist equivalence: for every
$d \in \mathbb{N}$, $L, h \in R$, and formal power series
$c_{TX}, s_{JM} \in R\llbracket X \rrbracket$,
\[
  \bigl[(1 + L X) \, c(T^* X \otimes \mathcal{O}(L)) \, (1 + h X)^{-1} \, s_{JM}\bigr]_d
  = \bigl[(1 + (L - h) X)^{-1} \, \mathcal{M}_d(L, c_{TX}, s_{JM})\bigr]_d.
\] -/
theorem coeff_aluffiMilnor_eq_segreTwist (d : ℕ) (L h : R) (cTX sJM : PowerSeries R) :
    ((binomialSeries L 1 * chernTensorLine d (aluffiDual cTX) L *
        binomialSeries h (-1)) * sJM).coeff d =
      (binomialSeries (L - h) (-1) * hypersurfaceMilnorSeries d L cTX sJM).coeff d := by
  have hlhs :
      binomialSeries L 1 * chernTensorLine d (aluffiDual cTX) L *
          binomialSeries h (-1) * sJM =
        binomialSeries L ((d : ℤ) - 1) *
          (binomialSeries L 2 * aluffiTensorLine (aluffiDual cTX) L *
            binomialSeries h (-1) * sJM) := by
    rw [chernTensorLine_eq_binomialSeries_mul_aluffiTensorLine]
    have hsplit : binomialSeries L 1 * binomialSeries L d =
        binomialSeries L ((d : ℤ) - 1) * binomialSeries L 2 := by
      rw [binomialSeries_mul, binomialSeries_mul]
      congr 1
      omega
    calc
      binomialSeries L 1 *
          (binomialSeries L d * aluffiTensorLine (aluffiDual cTX) L) *
          binomialSeries h (-1) * sJM
        = (binomialSeries L 1 * binomialSeries L d) *
            aluffiTensorLine (aluffiDual cTX) L * binomialSeries h (-1) * sJM := by ring
      _ = binomialSeries L ((d : ℤ) - 1) *
            (binomialSeries L 2 * aluffiTensorLine (aluffiDual cTX) L *
              binomialSeries h (-1) * sJM) := by rw [hsplit]; ring
  rw [hlhs, coeff_binomialSeries_sub_one_mul_eq_aluffiTensorLine_neg]
  have htw :
      aluffiTensorLine (binomialSeries L 2 * aluffiTensorLine (aluffiDual cTX) L *
          binomialSeries h (-1) * sJM) (-L) =
        aluffiDual (binomialSeries (L - h) (-1) * binomialSeries L (-1) * cTX *
          aluffiTensorLine (aluffiDual sJM) L) := by
    rw [aluffiTensorLine_mul, aluffiTensorLine_mul, aluffiTensorLine_mul,
      aluffiTensorLine_binomialSeries, aluffiTensorLine_binomialSeries,
      aluffiTensorLine_neg_cancel]
    have hsum1 : L + -L = 0 := add_neg_cancel L
    have hsum2 : h + -L = -(L - h) := by ring
    rw [hsum1, hsum2, binomialSeries_zero_left, one_mul,
      show -(-1 : ℤ) = (1 : ℤ) by omega,
      aluffiDual_mul, aluffiDual_mul, aluffiDual_mul,
      aluffiDual_binomialSeries, aluffiDual_binomialSeries,
      aluffiDual_aluffiTensorLine, aluffiDual_involutive]
    have hpow : binomialSeries (-L) (-2) * binomialSeries (-L) 1 =
        binomialSeries (-L) (-1) := by
      rw [binomialSeries_mul]; congr 1
    calc
      binomialSeries (-L) (-2) * aluffiDual cTX *
          (binomialSeries (-(L - h)) (-1) * binomialSeries (-L) 1) *
          aluffiTensorLine sJM (-L)
        = binomialSeries (-(L - h)) (-1) *
            (binomialSeries (-L) (-2) * binomialSeries (-L) 1) *
            aluffiDual cTX * aluffiTensorLine sJM (-L) := by ring
      _ = binomialSeries (-(L - h)) (-1) * binomialSeries (-L) (-1) * aluffiDual cTX *
            aluffiTensorLine sJM (-L) := by rw [hpow]
  rw [htw, coeff_aluffiDual, hypersurfaceMilnorSeries_def, mul_smul_comm, PowerSeries.coeff_smul,
    smul_eq_mul]
  congr 2
  ring

/-- Smooth/trivial-Jacobian specialization ($s_{JM} = 1$) of `coeff_aluffiMilnor_eq_segreTwist`:
\[
  \bigl[(1 + L X) \, c(T^* X \otimes \mathcal{O}(L)) \, (1 + h X)^{-1}\bigr]_d
  = \bigl[c_{TX}^\vee (1 + (h - L) X)^{-1} (1 - L X)^{-1}\bigr]_d
  = (-1)^d \bigl[c_{TX} (1 + (L - h) X)^{-1} (1 + L X)^{-1}\bigr]_d.
\] -/
theorem coeff_aluffiMilnor_eq_segreTwist_one (d : ℕ) (L h : R) (cTX : PowerSeries R) :
    (binomialSeries L 1 * chernTensorLine d (aluffiDual cTX) L *
        binomialSeries h (-1)).coeff d =
      (aluffiDual cTX * binomialSeries (h - L) (-1) * binomialSeries (-L) (-1)).coeff d ∧
    (aluffiDual cTX * binomialSeries (h - L) (-1) * binomialSeries (-L) (-1)).coeff d =
      (-1 : R) ^ d * (cTX * binomialSeries (L - h) (-1) * binomialSeries L (-1)).coeff d := by
  have hmain := coeff_aluffiMilnor_eq_segreTwist d L h cTX 1
  rw [mul_one, hypersurfaceMilnorSeries_def, aluffiDual_one, aluffiTensorLine_one, mul_one,
    mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul] at hmain
  have hdual :
      aluffiDual (cTX * binomialSeries (L - h) (-1) * binomialSeries L (-1)) =
        aluffiDual cTX * binomialSeries (h - L) (-1) * binomialSeries (-L) (-1) := by
    rw [aluffiDual_mul, aluffiDual_mul, aluffiDual_binomialSeries, aluffiDual_binomialSeries,
      neg_sub]
  have h2 :
      (aluffiDual cTX * binomialSeries (h - L) (-1) * binomialSeries (-L) (-1)).coeff d =
        (-1 : R) ^ d * (cTX * binomialSeries (L - h) (-1) * binomialSeries L (-1)).coeff d := by
    rw [← hdual, coeff_aluffiDual]
  refine ⟨?_, h2⟩
  rw [hmain, h2]
  congr 2
  ring

/-- Explicit Cauchy convolution coefficient of $(1 + a X)^{-1} (1 + b X)^{-1}$: the degree-$k$
coefficient equals $(-1)^k \sum_{i = 0}^k a^i b^{k - i}$. -/
theorem coeff_binomialSeries_neg_one_mul (a b : R) (k : ℕ) :
    (binomialSeries a (-1) * binomialSeries b (-1)).coeff k =
      (-1 : R) ^ k * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [binomialSeries_neg_one, binomialSeries_neg_one, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow]
  have hpow1 : (-1 : R) ^ i * (-1 : R) ^ (k - i) = (-1 : R) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hik]
  calc
    (-1 : R) ^ i * a ^ i * ((-1 : R) ^ (k - i) * b ^ (k - i))
      = ((-1 : R) ^ i * (-1 : R) ^ (k - i)) * (a ^ i * b ^ (k - i)) := by ring
    _ = (-1 : R) ^ k * (a ^ i * b ^ (k - i)) := by rw [hpow1]

/-- Cleared-denominator geometric-sum identity for $(1 + a X)^{-1} (1 + b X)^{-1}$:
$(b - a) \cdot [(1 + a X)^{-1} (1 + b X)^{-1}]_k = (-1)^k (b^{k + 1} - a^{k + 1})$. -/
theorem sub_mul_coeff_binomialSeries_neg_one_mul (a b : R) (k : ℕ) :
    (b - a) * (binomialSeries a (-1) * binomialSeries b (-1)).coeff k =
      (-1 : R) ^ k * (b ^ (k + 1) - a ^ (k + 1)) := by
  rw [coeff_binomialSeries_neg_one_mul]
  have hgs : (∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)) * (a - b) =
      a ^ (k + 1) - b ^ (k + 1) := by
    simpa [Nat.add_sub_cancel] using geom_sum₂_mul a b (k + 1)
  have hgs' : (b - a) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) =
      b ^ (k + 1) - a ^ (k + 1) := by
    have hneg := congr_arg Neg.neg hgs
    calc
      (b - a) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)
        = -((∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)) * (a - b)) := by ring
      _ = -(a ^ (k + 1) - b ^ (k + 1)) := hneg
      _ = b ^ (k + 1) - a ^ (k + 1) := by ring
  calc
    (b - a) * ((-1 : R) ^ k * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i))
      = (-1 : R) ^ k * ((b - a) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)) := by ring
    _ = (-1 : R) ^ k * (b ^ (k + 1) - a ^ (k + 1)) := by rw [hgs']

/-- Shifted degree-$N$ coefficient of $X^{N - j} (1 + a X)^{-1} (1 + b X)^{-1}$ for $j \le N$. -/
theorem coeff_X_pow_mul_binomialSeries_neg_one_mul {N j : ℕ} (hj : j ≤ N) (a b : R) :
    (PowerSeries.X ^ (N - j) * binomialSeries a (-1) * binomialSeries b (-1)).coeff N =
      (-1 : R) ^ j * ∑ i ∈ Finset.range (j + 1), a ^ i * b ^ (j - i) := by
  have hshift := PowerSeries.coeff_X_pow_mul
    (binomialSeries a (-1) * binomialSeries b (-1)) (N - j) j
  rw [Nat.add_sub_of_le hj] at hshift
  rw [mul_assoc, hshift, coeff_binomialSeries_neg_one_mul]

/-- Expansion of $(1 + a X)^{-1} (1 + b X)^{-1}$ in terms of hypersurface Segre series
$s(a) = a X (1 + a X)^{-1}$ and $s(b) = b X (1 + b X)^{-1}$. -/
theorem binomialSeries_neg_one_mul_eq_hypersurfaceSegre (a b : R) :
    binomialSeries a (-1) * binomialSeries b (-1) =
      1 - hypersurfaceSegreSeries a - hypersurfaceSegreSeries b +
        hypersurfaceSegreSeries a * hypersurfaceSegreSeries b := by
  rw [hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one a,
    hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one b]
  ring

/-- Complementary sum identity
$(1 + a X)^{-1}(1 + b X)^{-1} + (1 + a X)^{-1} s(b) = (1 + a X)^{-1}$. -/
theorem binomialSeries_neg_one_mul_add_hypersurfaceSegre (a b : R) :
    binomialSeries a (-1) * binomialSeries b (-1) +
      binomialSeries a (-1) * hypersurfaceSegreSeries b =
      binomialSeries a (-1) := by
  rw [hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one b]
  ring

/-- Explicit degree-$k$ coefficient of $(1 + a X)^{-1} \cdot b X (1 + b X)^{-1}$:
$(-1)^k \bigl(a^k - \sum_{i = 0}^k a^i b^{k - i}\bigr)$. -/
theorem coeff_binomialSeries_neg_one_mul_hypersurfaceSegre (a b : R) (k : ℕ) :
    (binomialSeries a (-1) * hypersurfaceSegreSeries b).coeff k =
      (-1 : R) ^ k * (a ^ k - ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)) := by
  have hsub : binomialSeries a (-1) * hypersurfaceSegreSeries b =
      binomialSeries a (-1) - binomialSeries a (-1) * binomialSeries b (-1) := by
    rw [hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one b]
    ring
  rw [hsub, map_sub, coeff_binomialSeries_neg_one_mul, binomialSeries_neg_one, PowerSeries.coeff_mk,
    neg_eq_neg_one_mul a, mul_pow]
  ring

/-- Cleared-denominator coefficient identity for $(1 + a X)^{-1} s(b)$:
$(b - a) \cdot [(1 + a X)^{-1} s(b)]_k = (-1)^{k + 1} (b^{k + 1} - b a^k)$. -/
theorem sub_mul_coeff_binomialSeries_neg_one_mul_hypersurfaceSegre (a b : R) (k : ℕ) :
    (b - a) * (binomialSeries a (-1) * hypersurfaceSegreSeries b).coeff k =
      (-1 : R) ^ (k + 1) * (b ^ (k + 1) - b * a ^ k) := by
  have hsub : binomialSeries a (-1) * hypersurfaceSegreSeries b =
      binomialSeries a (-1) - binomialSeries a (-1) * binomialSeries b (-1) := by
    rw [hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one b]
    ring
  rw [hsub, map_sub, mul_sub, sub_mul_coeff_binomialSeries_neg_one_mul, binomialSeries_neg_one,
    PowerSeries.coeff_mk, neg_eq_neg_one_mul a, mul_pow, pow_succ (-1 : R) k]
  ring

end AluffiMilnorSeries

/-! ### 3. Logarithmic SNC Characteristic Series and Holme's Polar-Degree Transform -/

section LogarithmicSNCAndHolme

variable {R : Type*} [CommRing R]

/-- The logarithmic tangent Chern power series
$c(TX(-\log D)) = c(TX) \prod_{i \in s} (1 + D_i X)^{-1} \in R\llbracket X \rrbracket$ of a simple
normal crossing divisor $D = \sum_{i \in s} D_i$. -/
noncomputable def logTangentChernSeries {ι : Type*} (s : Finset ι) (cTX : PowerSeries R)
    (D : ι → R) : PowerSeries R :=
  cTX * ∏ i ∈ s, binomialSeries (D i) (-1)

/-- Definitional unfolding of `logTangentChernSeries`. -/
lemma logTangentChernSeries_def {ι : Type*} (s : Finset ι) (cTX : PowerSeries R) (D : ι → R) :
    logTangentChernSeries s cTX D = cTX * ∏ i ∈ s, binomialSeries (D i) (-1) := by rfl

/-- On an empty divisor set, `logTangentChernSeries` reduces to `cTX`. -/
@[simp, grind =] lemma logTangentChernSeries_empty {ι : Type*} (cTX : PowerSeries R) (D : ι → R) :
    logTangentChernSeries (∅ : Finset ι) cTX D = cTX := by
  rw [logTangentChernSeries_def, Finset.prod_empty, mul_one]

/-- The logarithmic cotangent Chern power series
$c(\Omega^1_X(\log D)) = c(TX(-\log D))^\vee \in R\llbracket X \rrbracket$. -/
noncomputable def logCotangentChernSeries {ι : Type*} (s : Finset ι) (cTX : PowerSeries R)
    (D : ι → R) : PowerSeries R :=
  aluffiDual (logTangentChernSeries s cTX D)

/-- Definitional unfolding of `logCotangentChernSeries`. -/
lemma logCotangentChernSeries_def {ι : Type*} (s : Finset ι) (cTX : PowerSeries R) (D : ι → R) :
    logCotangentChernSeries s cTX D = aluffiDual (logTangentChernSeries s cTX D) := by rfl

private lemma aluffiDual_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries R) :
    aluffiDual (∏ i ∈ s, f i) = ∏ i ∈ s, aluffiDual (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, aluffiDual_mul, ih]

/-- Explicit expansion of the logarithmic cotangent Chern series:
$c(\Omega^1_X(\log D)) = c(TX)^\vee \prod_{i \in s} (1 - D_i X)^{-1}$. -/
@[simp, grind =] theorem logCotangentChernSeries_eq {ι : Type*} (s : Finset ι)
    (cTX : PowerSeries R) (D : ι → R) :
    logCotangentChernSeries s cTX D =
      aluffiDual cTX * ∏ i ∈ s, binomialSeries (-D i) (-1) := by
  rw [logCotangentChernSeries_def, logTangentChernSeries_def, aluffiDual_mul, aluffiDual_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ aluffiDual_binomialSeries (D i) (-1)

/-- Stratum CSM inclusion-exclusion for a simple normal crossing divisor:
$\sum_{I \subseteq s} (-1)^{|I|} c(TX) \prod_{i \in I} D_i X (1 + D_i X)^{-1} =
c(TX(-\log D))$. -/
theorem snc_stratum_csm_sum_eq_logTangentChernSeries {ι : Type*} (s : Finset ι)
    (cTX : PowerSeries R) (D : ι → R) :
    ∑ I ∈ s.powerset, (-1 : R) ^ I.card • (cTX * ∏ i ∈ I, hypersurfaceSegreSeries (D i)) =
      logTangentChernSeries s cTX D := by
  classical
  have hprod : ∏ i ∈ s, (1 - hypersurfaceSegreSeries (D i)) =
      ∏ i ∈ s, binomialSeries (D i) (-1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hypersurfaceSegreSeries_eq_one_sub_binomialSeries_neg_one (D i), sub_sub_cancel]
  have hexp := Finset.prod_add (fun i ↦ -hypersurfaceSegreSeries (D i))
    (fun _ : ι ↦ (1 : PowerSeries R)) s
  have hrew : ∏ i ∈ s, (-hypersurfaceSegreSeries (D i) + 1) =
      ∏ i ∈ s, binomialSeries (D i) (-1) := by
    rw [← hprod]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hrew] at hexp
  rw [logTangentChernSeries_def, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
  have hneg : (-1 : PowerSeries R) ^ I.card = PowerSeries.C ((-1 : R) ^ I.card) := by
    rw [map_pow, map_neg, map_one]
  rw [hneg, PowerSeries.smul_eq_C_mul]
  ring

/-- Holme's $i$-th polar degree / class transform
$\delta_i(c) = \sum_{j = 0}^d (-1)^{d - j} \binom{j + 1}{i + 1} c_j \in R$ attached to Chern
coefficients $c : \mathbb{N} \to R$ in dimension $d$. -/
def holmePolarClass (d : ℕ) (c : ℕ → R) (i : ℕ) : R :=
  ∑ j ∈ Finset.range (d + 1), (-1 : R) ^ (d - j) * (Nat.choose (j + 1) (i + 1) : R) * c j

/-- Definitional unfolding of `holmePolarClass`. -/
lemma holmePolarClass_def (d : ℕ) (c : ℕ → R) (i : ℕ) :
    holmePolarClass d c i =
      ∑ j ∈ Finset.range (d + 1),
        (-1 : R) ^ (d - j) * (Nat.choose (j + 1) (i + 1) : R) * c j := by rfl

/-- Beyond dimension $d$, Holme's polar class vanishes. -/
@[simp, grind =] lemma holmePolarClass_eq_zero_of_lt {d i : ℕ} (hi : d < i) (c : ℕ → R) :
    holmePolarClass d c i = 0 := by
  rw [holmePolarClass_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]

/-- Total sum of Holme's polar classes:
$\sum_{i = 0}^d \delta_i(c) = \sum_{j = 0}^d (-1)^{d - j} (2^{j + 1} - 1) c_j$. -/
theorem sum_holmePolarClass_eq (d : ℕ) (c : ℕ → R) :
    ∑ i ∈ Finset.range (d + 1), holmePolarClass d c i =
      ∑ j ∈ Finset.range (d + 1), (-1 : R) ^ (d - j) * ((2 : R) ^ (j + 1) - 1) * c j := by
  simp_rw [holmePolarClass_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hfactor :
      ∑ i ∈ Finset.range (d + 1), (-1 : R) ^ (d - j) * (Nat.choose (j + 1) (i + 1) : R) * c j =
        (-1 : R) ^ (d - j) *
          (∑ i ∈ Finset.range (d + 1), (Nat.choose (j + 1) (i + 1) : R)) * c j := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hfactor]
  have hsum_nat : ∑ i ∈ Finset.range (d + 1), Nat.choose (j + 1) (i + 1) = 2 ^ (j + 1) - 1 := by
    have hsplit : ∑ i ∈ Finset.range (d + 1), Nat.choose (j + 1) (i + 1) =
        ∑ i ∈ Finset.range (j + 1), Nat.choose (j + 1) (i + 1) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_).symm
      rw [Finset.mem_range] at hi
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hsplit]
    have hfull := Nat.sum_range_choose (j + 1)
    rw [Finset.sum_range_succ', Nat.choose_zero_right] at hfull
    omega
  have hsum_R : ∑ i ∈ Finset.range (d + 1), (Nat.choose (j + 1) (i + 1) : R) =
      (2 : R) ^ (j + 1) - 1 := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_sub (Nat.one_le_two_pow)]
    push_cast
    rfl
  rw [hsum_R]

/-- Direct formal-power-series realization of Holme's total polar-class sum via
$(1 + X)^{-1} (1 + 2 X)^{-1}$: multiplying by the reversed Chern series $\sum_{k=0}^d c_{d-k} X^k$
extracts $(-1)^d \sum_{i=0}^d \delta_i(c)$ in degree $d$. -/
theorem coeff_binomialSeries_one_two_mul_eq_sum_holmePolarClass (d : ℕ) (c : ℕ → R) :
    ((binomialSeries (1 : R) (-1) * binomialSeries (2 : R) (-1)) *
        PowerSeries.mk fun k ↦ if k ≤ d then c (d - k) else 0).coeff d =
      (-1 : R) ^ d * ∑ i ∈ Finset.range (d + 1), holmePolarClass d c i := by
  rw [sum_holmePolarClass_eq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hcoeff := sub_mul_coeff_binomialSeries_neg_one_mul (1 : R) (2 : R) j
  rw [show (2 : R) - 1 = 1 by ring, one_mul, one_pow] at hcoeff
  rw [hcoeff, PowerSeries.coeff_mk, ite_eq_left (Nat.sub_le d j), Nat.sub_sub_self hjd]
  have hsign : (-1 : R) ^ d * (-1 : R) ^ (d - j) = (-1 : R) ^ j := by
    rw [← pow_add, show d + (d - j) = 2 * (d - j) + j by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul]
  calc
    (-1 : R) ^ j * ((2 : R) ^ (j + 1) - 1) * c j
      = ((-1 : R) ^ d * (-1 : R) ^ (d - j)) * ((2 : R) ^ (j + 1) - 1) * c j := by rw [hsign]
    _ = (-1 : R) ^ d * ((-1 : R) ^ (d - j) * ((2 : R) ^ (j + 1) - 1) * c j) := by ring

end LogarithmicSNCAndHolme

/-! ### 4. CSM–Euler Polynomial Involution and Constructible Euler–Mather Pairing -/

section CSMEulerAndConstructibleMather

variable {R : Type*} [CommRing R]

/-- The CSM degree polynomial $p_c(X) = \sum_{j = 0}^d c_j X^j \in R[X]$ associated to
dimension-$j$ Chern–Schwartz–MacPherson degrees $c : \mathbb{N} \to R$. -/
noncomputable def csmDegreePoly (d : ℕ) (c : ℕ → R) : Polynomial R :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * Polynomial.X ^ j

/-- Definitional unfolding of `csmDegreePoly`. -/
lemma csmDegreePoly_def (d : ℕ) (c : ℕ → R) :
    csmDegreePoly d c = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * Polynomial.X ^ j := by rfl

/-- Coefficient lookup for `csmDegreePoly d c`. -/
@[simp, grind =] lemma coeff_csmDegreePoly (d : ℕ) (c : ℕ → R) (j : ℕ) :
    (csmDegreePoly d c).coeff j = if j ≤ d then c j else 0 := by
  rw [csmDegreePoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hne : j ≠ k := fun h ↦ hj (h ▸ hkd)
    simp [hne]

/-- Evaluating `csmDegreePoly d c` at $x \in R$ gives $\sum_{j = 0}^d c_j x^j$. -/
@[simp, grind =] lemma eval_csmDegreePoly (d : ℕ) (c : ℕ → R) (x : R) :
    (csmDegreePoly d c).eval x = ∑ j ∈ Finset.range (d + 1), c j * x ^ j := by
  rw [csmDegreePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- The alternating linear-section Euler polynomial
$q_\chi(X) = \sum_{j = 0}^d (-1)^j \chi_j X^j \in R[X]$ attached to generic codimension-$j$
section Euler characteristics $\chi : \mathbb{N} \to R$. -/
noncomputable def sectionEulerPoly (d : ℕ) (χ : ℕ → R) : Polynomial R :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C ((-1 : R) ^ j * χ j) * Polynomial.X ^ j

/-- Definitional unfolding of `sectionEulerPoly`. -/
lemma sectionEulerPoly_def (d : ℕ) (χ : ℕ → R) :
    sectionEulerPoly d χ =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C ((-1 : R) ^ j * χ j) * Polynomial.X ^ j := by rfl

/-- Coefficient lookup for `sectionEulerPoly d χ`. -/
@[simp, grind =] lemma coeff_sectionEulerPoly (d : ℕ) (χ : ℕ → R) (j : ℕ) :
    (sectionEulerPoly d χ).coeff j = if j ≤ d then (-1 : R) ^ j * χ j else 0 := by
  rw [sectionEulerPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hne : j ≠ k := fun h ↦ hj (h ▸ hkd)
    simp [hne]

/-- Evaluation at $0$ of `sectionEulerPoly d χ` recovers $\chi_0$. -/
@[simp, grind =] lemma eval_zero_sectionEulerPoly (d : ℕ) (χ : ℕ → R) :
    (sectionEulerPoly d χ).eval 0 = χ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_sectionEulerPoly, ite_eq_left (Nat.zero_le d),
    pow_zero, one_mul]

/-- Aluffi's alternating CSM degree sum identity for $d \ge 1$: if
`csmDegreePoly d c = aluffiEulerInvolution (sectionEulerPoly d χ)`, then
$\sum_{j = 0}^d (-1)^j c_j = \chi_0 - \chi_1$. -/
theorem sum_neg_one_pow_mul_eq_sub_of_aluffiEulerInvolution {d : ℕ} (hd : 1 ≤ d)
    {c χ : ℕ → R} (h : csmDegreePoly d c = aluffiEulerInvolution (sectionEulerPoly d χ)) :
    ∑ j ∈ Finset.range (d + 1), (-1 : R) ^ j * c j = χ 0 - χ 1 := by
  have hev := congr_arg (Polynomial.eval (-1 : R)) h
  rw [eval_csmDegreePoly, eval_neg_one_aluffiEulerInvolution, eval_zero_sectionEulerPoly,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Nat.zero_add,
    Nat.cast_zero, zero_add, mul_one, coeff_sectionEulerPoly, ite_eq_left hd, pow_one] at hev
  calc
    ∑ j ∈ Finset.range (d + 1), (-1 : R) ^ j * c j
      = ∑ j ∈ Finset.range (d + 1), c j * (-1 : R) ^ j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = χ 0 + -1 * χ 1 := hev
    _ = χ 0 - χ 1 := by ring

/-- Dimension-$0$ specialization of Aluffi's CSM–Euler involution: when $d = 0$ and
`csmDegreePoly 0 c = aluffiEulerInvolution (sectionEulerPoly 0 χ)`, we have $c_0 = \chi_0$. -/
theorem csmDegreePoly_zero_eq_of_aluffiEulerInvolution {c χ : ℕ → R}
    (h : csmDegreePoly 0 c = aluffiEulerInvolution (sectionEulerPoly 0 χ)) :
    c 0 = χ 0 := by
  have hev := congr_arg (Polynomial.eval (0 : R)) h
  rw [eval_zero_aluffiEulerInvolution, eval_zero_sectionEulerPoly, eval_csmDegreePoly,
    Finset.sum_range_one, pow_zero, mul_one] at hev
  exact hev

/-- Two-divisor inclusion-exclusion for a finitely additive constructible Euler content $\chi$ on
topologically constructible subsets $S, Q, H \subseteq X$:
$\chi(S \setminus (Q \cup H)) = \chi(S) - \chi(S \cap Q) - \chi(S \cap H) + \chi(S \cap Q \cap H)$.
-/
theorem constructibleEulerContent_sdiff_union {X M : Type*} [TopologicalSpace X] [AddCommGroup M]
    (χ : Topology.ConstructibleEulerContent X M) {S Q H : Set X}
    (hS : Topology.IsTopConstructible S) (hQ : Topology.IsTopConstructible Q)
    (hH : Topology.IsTopConstructible H) :
    χ (S \ (Q ∪ H)) = χ S - χ (S ∩ Q) - χ (S ∩ H) + χ (S ∩ Q ∩ H) := by
  have hmem : ∀ {T : Set X}, Topology.IsTopConstructible T →
      T ∈ (Topology.constructibleSubalgebra X : Set (Set X)) :=
    fun hT ↦ Topology.isTopConstructible_iff.mp hT
  have h1 : χ S = χ (S \ (Q ∪ H)) + χ (S ∩ (Q ∪ H)) := by
    have hunion : S = (S \ (Q ∪ H)) ∪ (S ∩ (Q ∪ H)) := (Set.sdiff_union_inter S (Q ∪ H)).symm
    have hdisj : Disjoint (S \ (Q ∪ H)) (S ∩ (Q ∪ H)) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
    conv_lhs => rw [hunion]
    exact MeasureTheory.addContent_union' (hmem (hS.sdiff (hQ.union hH)))
      (hmem (hS.inter (hQ.union hH))) (hmem (hunion ▸ hS)) hdisj
  have h2 : χ (S ∩ (Q ∪ H)) = χ (S ∩ Q) + χ ((S ∩ H) \ (S ∩ Q ∩ H)) := by
    have hunion : S ∩ (Q ∪ H) = (S ∩ Q) ∪ ((S ∩ H) \ (S ∩ Q ∩ H)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      tauto
    have hdisj : Disjoint (S ∩ Q) ((S ∩ H) \ (S ∩ Q ∩ H)) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 ⟨hx₁, hx₂.1.2⟩
    conv_lhs => rw [hunion]
    exact MeasureTheory.addContent_union' (hmem (hS.inter hQ))
      (hmem ((hS.inter hH).sdiff ((hS.inter hQ).inter hH)))
      (hmem (hunion ▸ hS.inter (hQ.union hH))) hdisj
  have h3 : χ (S ∩ H) = χ ((S ∩ H) \ (S ∩ Q ∩ H)) + χ (S ∩ Q ∩ H) := by
    have hunion : S ∩ H = ((S ∩ H) \ (S ∩ Q ∩ H)) ∪ (S ∩ Q ∩ H) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
      tauto
    have hdisj : Disjoint ((S ∩ H) \ (S ∩ Q ∩ H)) (S ∩ Q ∩ H) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂
    conv_lhs => rw [hunion]
    exact MeasureTheory.addContent_union' (hmem ((hS.inter hH).sdiff ((hS.inter hQ).inter hH)))
      (hmem ((hS.inter hQ).inter hH)) (hmem (hunion ▸ hS.inter hH)) hdisj
  have heq : χ (S \ (Q ∪ H)) + χ (S ∩ Q) + χ (S ∩ H) = χ S + χ (S ∩ Q ∩ H) := by
    calc
      χ (S \ (Q ∪ H)) + χ (S ∩ Q) + χ (S ∩ H)
        = χ (S \ (Q ∪ H)) + (χ (S ∩ Q) + χ ((S ∩ H) \ (S ∩ Q ∩ H))) + χ (S ∩ Q ∩ H) := by
            rw [h3]; abel
      _ = (χ (S \ (Q ∪ H)) + χ (S ∩ (Q ∪ H))) + χ (S ∩ Q ∩ H) := by rw [← h2]
      _ = χ S + χ (S ∩ Q ∩ H) := by rw [← h1]
  have hsub := congr_arg (fun z : M ↦ z - χ (S ∩ Q) - χ (S ∩ H)) heq
  calc
    χ (S \ (Q ∪ H))
      = χ (S \ (Q ∪ H)) + χ (S ∩ Q) + χ (S ∩ H) - χ (S ∩ Q) - χ (S ∩ H) := by abel
    _ = χ S + χ (S ∩ Q ∩ H) - χ (S ∩ Q) - χ (S ∩ H) := hsub
    _ = χ S - χ (S ∩ Q) - χ (S ∩ H) + χ (S ∩ Q ∩ H) := by abel

/-- Stratified Euler–Mather characteristic
$\chi_{\mathrm{Eu}}(X, S, b) = \sum_{a \in A} \mathrm{Eu}_{\overline{S_b}}(a) \cdot \chi(S_a)$
pairing Kashiwara's poset-relative local Euler obstruction `stratumEulerObstruction` with a
constructible Euler content `χ`. -/
noncomputable def stratifiedEulerMather {X A : Type*} [TopologicalSpace X] [Fintype A]
    [PartialOrder A] (χ : Topology.ConstructibleEulerContent X R) (S : A → Set X) (d : A → ℕ)
    (c : A → A → R) (b : A) : R :=
  ∑ a : A, stratumEulerObstruction d c b a * χ (S a)

/-- Definitional unfolding of `stratifiedEulerMather`. -/
lemma stratifiedEulerMather_def {X A : Type*} [TopologicalSpace X] [Fintype A] [PartialOrder A]
    (χ : Topology.ConstructibleEulerContent X R) (S : A → Set X) (d : A → ℕ) (c : A → A → R)
    (b : A) :
    stratifiedEulerMather χ S d c b =
      ∑ a : A, stratumEulerObstruction d c b a * χ (S a) := by rfl

/-- On a smooth single-stratum space (`[Unique A]` with $S_b = X$), `stratifiedEulerMather`
recovers the ambient topological Euler characteristic $\chi(X)$. -/
@[simp, grind =] theorem stratifiedEulerMather_single {X A : Type*} [TopologicalSpace X]
    [Fintype A] [PartialOrder A] [Unique A] (χ : Topology.ConstructibleEulerContent X R)
    (S : A → Set X) (hS : S default = Set.univ) (d : A → ℕ) (c : A → A → R) :
    stratifiedEulerMather χ S d c default = χ Set.univ := by
  rw [stratifiedEulerMather_def, Fintype.sum_unique, stratumEulerObstruction_self, one_mul, hS]

end CSMEulerAndConstructibleMather

-- Non-vacuity checks for `IsSegreIntegralClosureInvariant` and `stratifiedEulerMather`.

example :
    (∃ s : Ideal (MvPolynomial (Fin 2) ℚ) → Ideal (MvPolynomial (Fin 2) ℚ),
      IsSegreIntegralClosureInvariant s ∧
        s Ideal.monomialSquareIdeal = s Ideal.monomialQuadIdeal) ∧
    (∃ s : Ideal (MvPolynomial (Fin 2) ℚ) → Ideal (MvPolynomial (Fin 2) ℚ),
      ¬ IsSegreIntegralClosureInvariant s) := by
  have heq : Ideal.monomialSquareIdeal.integralClosureIdeal =
      Ideal.monomialQuadIdeal.integralClosureIdeal := by
    rw [Ideal.integralClosureIdeal_monomialSquareIdeal,
      Ideal.isIntegrallyClosedIdeal_monomialQuadIdeal.integralClosureIdeal_eq]
  refine ⟨⟨Ideal.integralClosureIdeal, fun _ _ h ↦ h, heq⟩, ⟨id, fun hinv ↦ ?_⟩⟩
  exact Ideal.monomialSquareIdeal_lt_monomialQuadIdeal.ne (hinv heq)

example :
    ∃ (χ : Topology.ConstructibleEulerContent (Fin 2) ℤ),
      stratifiedEulerMather χ (fun _ : Unit ↦ Set.univ) (fun _ ↦ 1) (fun _ _ ↦ 0) () = 2 ∧
      stratifiedEulerMather χ (fun b : Bool ↦ if b then ({1} : Set (Fin 2)) else {0})
        (fun b ↦ if b then 1 else 0) nodalCurveLinkEuler true = 3 ∧
      χ Set.univ = 2 := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  let χ : Topology.ConstructibleEulerContent (Fin 2) ℤ :=
    MeasureTheory.IsSetRing.addContent_of_union
      (fun S : Set (Fin 2) ↦ (S.toFinite.toFinset.card : ℤ))
      (Topology.isSetRing_constructibleSubalgebra (Fin 2)) (by simp)
      (fun {S T} _ _ hdisj ↦ by
        classical
        have hfin : (S ∪ T).toFinite.toFinset = S.toFinite.toFinset ∪ T.toFinite.toFinset := by
          ext x; simp
        have hd : Disjoint S.toFinite.toFinset T.toFinite.toFinset :=
          Finset.disjoint_left.mpr fun x hxS hxT ↦
            Set.disjoint_left.mp hdisj (S.toFinite.mem_toFinset.mp hxS)
              (T.toFinite.mem_toFinset.mp hxT)
        rw [hfin, Finset.card_union_of_disjoint hd, Nat.cast_add])
  have huniv : χ Set.univ = 2 := by
    change ((Set.univ : Set (Fin 2)).toFinite.toFinset.card : ℤ) = 2
    have hcard : (Set.univ : Set (Fin 2)).toFinite.toFinset = Finset.univ := by ext x; simp
    rw [hcard]; decide
  have hsing : ∀ x : Fin 2, χ ({x} : Set (Fin 2)) = 1 := fun x ↦ by
    change (({x} : Set (Fin 2)).toFinite.toFinset.card : ℤ) = 1
    have hcard : ({x} : Set (Fin 2)).toFinite.toFinset = {x} := by ext y; simp
    rw [hcard, Finset.card_singleton, Nat.cast_one]
  refine ⟨χ, ?_, ?_, huniv⟩
  · rw [stratifiedEulerMather_single χ _ rfl, huniv]
  · rw [stratifiedEulerMather_def, Fintype.sum_bool, stratumEulerObstruction_self,
      stratumEulerObstruction_nodalCurve_origin]
    simp only [↓reduceIte, Bool.false_eq_true, hsing 1, hsing 0]
    norm_num

end PaperLib.AlgebraicGeometry
