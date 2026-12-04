module

public import PaperLib.Dynamics.MoralesRamisIntegrability.HomogeneousTheorem
public import PaperLib.Dynamics.MoralesRamisIntegrability.IntegrabilityTransfer
public import PaperLib.Dynamics.MoralesRamisIntegrability.TableStructure

/-!
# Extended Morales–Ramis–Simó Obstructions, Special-Degree Spectra, and Transfer Corollaries

This module derives consequences of the Morales–Ramis–Simó homogeneous
potential integrability theorem (`Dynamics.inMoralesRamisTable_of_isMeromorphicallyIntegrable`),
combining the table structure of `PaperLib.Dynamics.MoralesRamisIntegrability.TableStructure`
with the subdomain transfer laws of
`PaperLib.Dynamics.MoralesRamisIntegrability.IntegrabilityTransfer`: Kimura and real-slice
contrapositives, rationality and non-real obstructions, strict discriminant positivity, non-square
rational discriminant exclusion, strict Shibayama bounds, positive- and negative-degree sign
bounds, special-degree ($k \in \{1, 4, -4\}$) and high-degree ($|k| > 5$) spectra, subcone
non-integrability transfer, and global Yoshida and isosceles classifications.

## Main declarations

- `Dynamics.not_isMeromorphicallyIntegrable_of_not_satisfiesKimuraYoshidaTable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_not_inRealMoralesRamisTable`
- `Dynamics.exists_rat_of_isMeromorphicallyIntegrable`,
  `Dynamics.im_eq_zero_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_im_ne_zero`
- `Dynamics.moralesRamisDiscriminant_pos_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_moralesRamisDiscriminant_nonpos`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_not_exists_rat_sq_discriminant`,
  `Dynamics.strict_shibayama_bound_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_le_shibayama`
- `Dynamics.yoshida_nonneg_of_isMeromorphicallyIntegrable_of_pos`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_neg_of_pos`,
  `Dynamics.yoshida_le_one_of_isMeromorphicallyIntegrable_of_neg`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_one_lt_of_neg`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_one_lt_neg_one`
- `Dynamics.exists_int_yoshida_one_of_isMeromorphicallyIntegrable`,
  `Dynamics.inMoralesRamisTable_four_of_isMeromorphicallyIntegrable`,
  `Dynamics.inMoralesRamisTable_neg_four_of_isMeromorphicallyIntegrable`,
  `Dynamics.reducible_or_dihedral_of_isMeromorphicallyIntegrable_of_five_lt_natAbs`
- `Dynamics.not_isMeromorphicallyIntegrable_of_subcone`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_univ_iff`,
  `Dynamics.not_isMeromorphicallyIntegrable_isoscelesThreeBody_of_superset`
-/

public section

namespace Dynamics

section ExtendedObstructions

/-- **Kimura Hypergeometric Non-Integrability Criterion**: a degree-$k$ ($k \ne 0$) homogeneous
analytic potential on an open scaling cone with a Darboux point whose Yoshida coefficient fails
`SatisfiesKimuraYoshidaTable k` is not complex-meromorphically Liouville integrable on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_not_satisfiesKimuraYoshidaTable
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0) {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam)
    (hnot : ¬ SatisfiesKimuraYoshidaTable k lam) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  fun hint ↦ hnot
    (satisfiesKimuraYoshidaTable_of_isMeromorphicallyIntegrable hk hcone hhom hU hint hdarb hyosh)

/-- **Real-Slice Non-Integrability Criterion**: a degree-$k$ ($k \ne 0$) homogeneous analytic
potential on an open scaling cone with a Darboux point whose real Yoshida coefficient lies outside
`InRealMoralesRamisTable k` is not complex-meromorphically Liouville integrable on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_not_inRealMoralesRamisTable
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0) {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hnot : ¬ InRealMoralesRamisTable k lam) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  fun hint ↦ hnot
    (inRealMoralesRamisTable_of_isMeromorphicallyIntegrable hk hcone hhom hU hint hdarb hyosh)

/-- **Rationality of Yoshida Coefficients ($k \notin \{0, 2, -2\}$)**: every Yoshida coefficient
$\lambda \in \mathbb{C}$ at a Darboux point of an integrable degree-$k$ homogeneous analytic
potential on an open scaling cone ($k \notin \{0, 2, -2\}$) is rational. -/
theorem exists_rat_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c lam) :
    ∃ q : ℚ, lam = (q : ℂ) :=
  exists_rat_of_inMoralesRamisTable hk2 hkm2
    ((satisfiesMoralesRamisAt_of_ne_zero hk0 U Ω).inMoralesRamisTable
      hcone hhom hU hint hdarb hyosh)

/-- **Reality of Yoshida Coefficients ($k \notin \{0, 2, -2\}$)**: every Yoshida coefficient
$\lambda \in \mathbb{C}$ at a Darboux point of an integrable degree-$k$ homogeneous analytic
potential on an open scaling cone ($k \notin \{0, 2, -2\}$) satisfies $\mathrm{Im}\,\lambda = 0$.
-/
theorem im_eq_zero_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c lam) :
    lam.im = 0 :=
  im_eq_zero_of_inMoralesRamisTable hk2 hkm2
    ((satisfiesMoralesRamisAt_of_ne_zero hk0 U Ω).inMoralesRamisTable
      hcone hhom hU hint hdarb hyosh)

/-- **Non-Real Yoshida Coefficient Obstruction ($k \notin \{0, 2, -2\}$)**: a non-real Yoshida
coefficient ($\mathrm{Im}\,\lambda \ne 0$) at a Darboux point of a degree-$k$ homogeneous analytic
potential on an open scaling cone ($k \notin \{0, 2, -2\}$) rules out integrability on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_im_ne_zero
    {n : ℕ} [NeZero n] {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam)
    (him : lam.im ≠ 0) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_isMeromorphicallyIntegrable_of_not_inMoralesRamisTable hk0 hcone hhom hU hdarb hyosh
    (not_inMoralesRamisTable_of_im_ne_zero hk2 hkm2 him)

/-- **Strict Discriminant Positivity ($k \notin \{0, 2, -2\}$)**: every real Yoshida coefficient
$\lambda \in \mathbb{R}$ at a Darboux point of an integrable degree-$k$ homogeneous analytic
potential on an open scaling cone ($k \notin \{0, 2, -2\}$) satisfies
$0 < \Delta_{\mathrm{MR}}(k, \lambda)$. -/
theorem moralesRamisDiscriminant_pos_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    0 < moralesRamisDiscriminant k lam :=
  moralesRamisDiscriminant_real_pos hk2 hkm2
    (inRealMoralesRamisTable_of_isMeromorphicallyIntegrable hk0 hcone hhom hU hint hdarb hyosh)

/-- **Nonpositive Discriminant Non-Integrability Criterion ($k \notin \{0, 2, -2\}$)**: a real
Yoshida coefficient with $\Delta_{\mathrm{MR}}(k, \lambda) \le 0$ at a Darboux point of a
degree-$k$ homogeneous analytic potential on an open scaling cone ($k \notin \{0, 2, -2\}$) rules
out complex-meromorphic Liouville integrability on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_moralesRamisDiscriminant_nonpos
    {n : ℕ} [NeZero n] {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hd : moralesRamisDiscriminant k lam ≤ 0) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_isMeromorphicallyIntegrable_of_not_inRealMoralesRamisTable hk0 hcone hhom hU hdarb hyosh
    (not_inRealMoralesRamisTable_of_moralesRamisDiscriminant_nonpos hk2 hkm2 hd)

/-- **Non-Square Rational Discriminant Obstruction ($k \notin \{0, 2, -2\}$)**: if a complex
Yoshida coefficient at a Darboux point of a degree-$k$ homogeneous analytic potential on an open
scaling cone ($k \notin \{0, 2, -2\}$) has discriminant not equal to any rational square, then $U$
is not complex-meromorphically Liouville integrable on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_not_exists_rat_sq_discriminant
    {n : ℕ} [NeZero n] {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam)
    (hnot : ¬ ∃ r : ℚ, moralesRamisDiscriminant k lam = (r : ℂ) ^ 2) :
    ¬ IsMeromorphicallyIntegrable U Ω := fun hint ↦
  let ⟨_, r, _, hr⟩ :=
    exists_rat_sq_discriminant_of_isMeromorphicallyIntegrable hk0 hk2 hkm2 hcone hhom hU hint
      hdarb hyosh
  hnot ⟨r, hr⟩

/-- **Strict Shibayama Bound ($k \notin \{0, 2, -2\}$)**: every real Yoshida coefficient
$\lambda \in \mathbb{R}$ at a Darboux point of an integrable degree-$k$ homogeneous analytic
potential on an open scaling cone ($k \notin \{0, 2, -2\}$) satisfies
$-\frac{1}{8}(k + 2)^2 < (\lambda - 1)k$. -/
theorem strict_shibayama_bound_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2 < (lam - 1) * (k : ℝ) :=
  strict_shibayama_bound_of_inRealMoralesRamisTable hk2 hkm2
    (inRealMoralesRamisTable_of_isMeromorphicallyIntegrable hk0 hcone hhom hU hint hdarb hyosh)

/-- **Contrapositive Strict Shibayama Bound ($k \notin \{0, 2, -2\}$)**: a real Yoshida
coefficient satisfying $(\lambda - 1)k \le -\frac{1}{8}(k + 2)^2$ at a Darboux point of a
degree-$k$ homogeneous analytic potential on an open scaling cone ($k \notin \{0, 2, -2\}$) rules
out complex-meromorphic Liouville integrability on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_le_shibayama
    {n : ℕ} [NeZero n] {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hle : (lam - 1) * (k : ℝ) ≤ -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_isMeromorphicallyIntegrable_of_not_inRealMoralesRamisTable hk0 hcone hhom hU hdarb hyosh
    (not_inRealMoralesRamisTable_of_le_shibayama hk2 hkm2 hle)

/-- **Positive-Degree Nonnegativity Bound ($k > 0, k \ne 2$)**: every real Yoshida coefficient
$\lambda \in \mathbb{R}$ at a Darboux point of an integrable degree-$k$ homogeneous analytic
potential on an open scaling cone ($k > 0, k \ne 2$) satisfies $0 \le \lambda$. -/
theorem yoshida_nonneg_of_isMeromorphicallyIntegrable_of_pos
    {n : ℕ} [NeZero n] {k : ℤ} (hk : 0 < k) (hk2 : k ≠ 2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    0 ≤ lam :=
  nonneg_of_inRealMoralesRamisTable_of_pos hk hk2
    (inRealMoralesRamisTable_of_isMeromorphicallyIntegrable hk.ne' hcone hhom hU hint hdarb hyosh)

/-- **Negative Yoshida Coefficient Obstruction ($k > 0, k \ne 2$)**: a strictly negative real
Yoshida coefficient $\lambda < 0$ at a Darboux point of a degree-$k$ homogeneous analytic potential
on an open scaling cone ($k > 0, k \ne 2$) rules out integrability on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_neg_of_pos
    {n : ℕ} [NeZero n] {k : ℤ} (hk : 0 < k) (hk2 : k ≠ 2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hlam : lam < 0) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_isMeromorphicallyIntegrable_of_not_inRealMoralesRamisTable hk.ne' hcone hhom hU hdarb hyosh
    (not_inRealMoralesRamisTable_of_neg_of_pos hk hk2 hlam)

/-- **Negative-Degree Upper Bound ($k < 0, k \ne -2$)**: every real Yoshida coefficient
$\lambda \in \mathbb{R}$ at a Darboux point of an integrable degree-$k$ homogeneous analytic
potential on an open scaling cone ($k < 0, k \ne -2$) satisfies $\lambda \le 1$. -/
theorem yoshida_le_one_of_isMeromorphicallyIntegrable_of_neg
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k < 0) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    lam ≤ 1 :=
  le_one_of_inRealMoralesRamisTable_of_neg hk hkm2
    (inRealMoralesRamisTable_of_isMeromorphicallyIntegrable hk.ne hcone hhom hU hint hdarb hyosh)

/-- **Upper-Bound Obstruction for Negative Degrees ($k < 0, k \ne -2$)**: a real Yoshida
coefficient $\lambda > 1$ at a Darboux point of a degree-$k$ homogeneous analytic potential on an
open scaling cone ($k < 0, k \ne -2$) rules out integrability on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_one_lt_of_neg
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k < 0) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hlam : 1 < lam) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_isMeromorphicallyIntegrable_of_not_inRealMoralesRamisTable hk.ne hcone hhom hU hdarb hyosh
    (not_inRealMoralesRamisTable_of_one_lt_of_neg hk hkm2 hlam)

/-- **Gravitational Degree $k = -1$ Obstruction ($\lambda > 1$)**: a real Yoshida coefficient
$\lambda > 1$ at a Darboux point of a degree-$-1$ homogeneous analytic potential on an open scaling
cone rules out complex-meromorphic Liouville integrability on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_one_lt_neg_one
    {n : ℕ} [NeZero n] {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn (-1) U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hlam : 1 < lam) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_isMeromorphicallyIntegrable_of_one_lt_of_neg (by decide) (by decide) hcone hhom hU hdarb
    hyosh hlam

end ExtendedObstructions

section SpecialAndHighDegreeSpectra

/-- **Degree $k = 1$ Yoshida Spectrum**: every complex Yoshida coefficient $\lambda \in \mathbb{C}$
at a Darboux point of an integrable degree-$1$ homogeneous analytic potential on an open scaling
cone has the triangular form $\lambda = \frac{1}{2}p(p + 1)$ ($p \in \mathbb{Z}$). -/
theorem exists_int_yoshida_one_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn 1 U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c lam) :
    ∃ p : ℤ, lam = (1 / 2 : ℂ) * (p : ℂ) * ((p : ℂ) + 1) :=
  inMoralesRamisTable_one_iff.mp
    ((satisfiesMoralesRamisAt_of_ne_zero (by decide) U Ω).inMoralesRamisTable
      hcone hhom hU hint hdarb hyosh)

/-- **Quartic Degree $k = 4$ Yoshida Spectrum**: every complex Yoshida coefficient at a Darboux
point of an integrable degree-$4$ homogeneous analytic potential on an open scaling cone belongs to
$p(2p - 1)$, $\frac{3}{8} + 2p(p + 1)$, or $-\frac{1}{8} + \frac{2}{9}(1 + 3p)^2$
($p \in \mathbb{Z}$). -/
theorem inMoralesRamisTable_four_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn 4 U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c lam) :
    (∃ p : ℤ, lam = (p : ℂ) * (2 * (p : ℂ) - 1)) ∨
      (∃ p : ℤ, lam = (3 / 8 : ℂ) + 2 * (p : ℂ) * ((p : ℂ) + 1)) ∨
      (∃ p : ℤ, lam = -(1 / 8 : ℂ) + (2 / 9 : ℂ) * (1 + 3 * (p : ℂ)) ^ 2) :=
  inMoralesRamisTable_four_iff.mp
    ((satisfiesMoralesRamisAt_of_ne_zero (by decide) U Ω).inMoralesRamisTable
      hcone hhom hU hint hdarb hyosh)

/-- **Degree $k = -4$ Yoshida Spectrum**: every complex Yoshida coefficient at a Darboux point of
an integrable degree-$-4$ homogeneous analytic potential on an open scaling cone belongs to
$p - 2p(p - 1)$, $\frac{5}{8} - 2p(p + 1)$, or $\frac{9}{8} - \frac{2}{9}(1 + 3p)^2$
($p \in \mathbb{Z}$). -/
theorem inMoralesRamisTable_neg_four_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn (-4) U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c lam) :
    (∃ p : ℤ, lam = (p : ℂ) - 2 * (p : ℂ) * ((p : ℂ) - 1)) ∨
      (∃ p : ℤ, lam = (5 / 8 : ℂ) - 2 * (p : ℂ) * ((p : ℂ) + 1)) ∨
      (∃ p : ℤ, lam = (9 / 8 : ℂ) - (2 / 9 : ℂ) * (1 + 3 * (p : ℂ)) ^ 2) :=
  inMoralesRamisTable_neg_four_iff.mp
    ((satisfiesMoralesRamisAt_of_ne_zero (by decide) U Ω).inMoralesRamisTable
      hcone hhom hU hint hdarb hyosh)

/-- **High-Degree ($|k| > 5$) Reducible-or-Dihedral Yoshida Spectrum**: for every $|k| > 5$, every
complex Yoshida coefficient at a Darboux point of an integrable degree-$k$ homogeneous analytic
potential on an open scaling cone belongs to the reducible family $p + \frac{k}{2}p(p - 1)$ or the
dihedral family $\frac{1}{2}(\frac{k - 1}{k} + p(p + 1)k)$ ($p \in \mathbb{Z}$). -/
theorem reducible_or_dihedral_of_isMeromorphicallyIntegrable_of_five_lt_natAbs
    {n : ℕ} [NeZero n] {k : ℤ} (hk : 5 < k.natAbs)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ} (hdarb : IsDarbouxPoint U Ω c)
    (hyosh : IsYoshidaCoefficient U c lam) :
    (∃ p : ℤ, lam = (p : ℂ) + ((k : ℂ) / 2) * (p : ℂ) * ((p : ℂ) - 1)) ∨
      (∃ p : ℤ, lam = (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) +
        (p : ℂ) * ((p : ℂ) + 1) * (k : ℂ))) :=
  (inMoralesRamisTable_iff_of_five_lt_natAbs hk).mp
    ((satisfiesMoralesRamisAt_of_ne_zero (by omega) U Ω).inMoralesRamisTable
      hcone hhom hU hint hdarb hyosh)

end SpecialAndHighDegreeSpectra

section SubconeTransferAndClassifications

/-- **Open Scaling Subcone Non-Integrability Transfer**: if $U$ is degree-$k$ ($k \ne 0$)
homogeneous and complex-analytic on an open scaling cone $\Omega_1 \subseteq \Omega_2$ and admits a
Darboux point in $\Omega_1$ with a Yoshida coefficient outside `InMoralesRamisTable k`, then $U$ is
not complex-meromorphically Liouville integrable on $\Omega_2$. -/
theorem not_isMeromorphicallyIntegrable_of_subcone
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0) {U : (Fin n → ℂ) → ℂ} {Ω₁ Ω₂ : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω₁) (hsub : Ω₁ ⊆ Ω₂)
    (hhom : IsComplexHomogeneousOn k U Ω₁) (hU : AnalyticOnNhd ℂ U Ω₁)
    {c : Fin n → ℂ} {lam : ℂ} (hdarb : IsDarbouxPoint U Ω₁ c)
    (hyosh : IsYoshidaCoefficient U c lam) (hnot : ¬ InMoralesRamisTable k lam) :
    ¬ IsMeromorphicallyIntegrable U Ω₂ :=
  not_isMeromorphicallyIntegrable_of_subset hcone.isOpen hsub
    (not_isMeromorphicallyIntegrable_of_not_inMoralesRamisTable hk hcone hhom hU hdarb hyosh hnot)

/-- **Global Integrability Dichotomy for Yoshida's Quartic Potential on $\mathbb{C}^2$**:
`yoshidaQuarticPotential ε` is complex-meromorphically Liouville integrable on all of
$\mathbb{C}^2$ if and only if $\varepsilon \in \{0, 1, 3\}$. -/
theorem isMeromorphicallyIntegrable_yoshidaQuartic_univ_iff (ε : ℂ) :
    IsMeromorphicallyIntegrable (yoshidaQuarticPotential ε) Set.univ ↔
      ε = 0 ∨ ε = 1 ∨ ε = 3 :=
  isMeromorphicallyIntegrable_yoshidaQuartic_iff
    isOpenScalingCone_univ (Set.subset_univ _) ε

/-- **Superset Non-Integrability of the Planar Isosceles Three-Body Problem**: for every positive
mass ratio $\alpha > 0$ and every domain $\Omega \subseteq \mathbb{C}^2$ containing
`isoscelesThreeBodyCone α`, `isoscelesThreeBodyPotential α` is not complex-meromorphically
Liouville integrable on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_isoscelesThreeBody_of_superset
    {α : ℝ} (hα : 0 < α) {Ω : Set (Fin 2 → ℂ)} (hsub : isoscelesThreeBodyCone α ⊆ Ω) :
    ¬ IsMeromorphicallyIntegrable (isoscelesThreeBodyPotential α) Ω :=
  not_isMeromorphicallyIntegrable_of_subset
    (isOpenScalingCone_isoscelesThreeBodyCone hα.ne').isOpen hsub
    (not_isMeromorphicallyIntegrable_isoscelesThreeBody hα)

end SubconeTransferAndClassifications

end Dynamics
