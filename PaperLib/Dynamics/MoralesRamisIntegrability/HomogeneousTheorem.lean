module

public import PaperLib.Dynamics.MoralesRamisIntegrability.IsoscelesThreeBody
public import PaperLib.Dynamics.MoralesRamisIntegrability.YoshidaPotential
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Dynamics.MoralesRamisIntegrability.MoralesRamisProof
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The Morales–Ramis–Simó Criterion and Non-Integrability Classifications

This module assembles the geometric, symplectic, and hypergeometric machinery of complex
homogeneous natural Hamiltonians into the canonical Morales–Ramis–Simó homogeneous potential
integrability theorem, its unconditional regimes, general
non-integrability criteria, Shibayama's bound, Yoshida's complete quartic integrability dichotomy,
and universal non-integrability of the planar isosceles three-body problem:

1. **The Morales–Ramis–Simó Criterion and Canonical Homogeneous Potential Theorem**:
   `Dynamics.SatisfiesMoralesRamisAt` formulates the pointwise Morales–Ramis–Simó implication at
   integer degree $k \in \mathbb{Z}$ for a potential $U : \mathbb{C}^n \to \mathbb{C}$ on
   $\Omega \subseteq \mathbb{C}^n$. The canonical theorem
   `Dynamics.inMoralesRamisTable_of_isMeromorphicallyIntegrable` (and its pointwise bridge
   `Dynamics.satisfiesMoralesRamisAt_of_ne_zero`) establishes the Morales–Ramis–Simó homogeneous
   potential integrability theorem across all $n \ge 1$ and nonzero integer degrees
   $k \in \mathbb{Z} \setminus \{0\}$.
2. **Unconditional Morales–Ramis–Simó Regimes (under standard Lean axioms)**:
   In $n = 1$ degree of freedom (`Dynamics.eq_sub_one_of_isDarbouxPoint_fin_one`,
   `Dynamics.inMoralesRamisTable_of_isDarbouxPoint_fin_one`,
   `Dynamics.satisfiesMoralesRamisAt_fin_one`) and at the dihedral degrees $k = \pm 2$ in arbitrary
   dimension (`Dynamics.satisfiesMoralesRamisAt_two`, `Dynamics.satisfiesMoralesRamisAt_neg_two`,
   `Dynamics.satisfiesMoralesRamisAt_of_eq_two_or_neg_two`), the criterion holds unconditionally.
3. **General Non-Integrability Criteria, Irrationality Obstruction, and Shibayama's Bound**:
   Both pointwise ((under standard Lean axioms) under `Dynamics.SatisfiesMoralesRamisAt`) and
   globally (via
   `Dynamics.inMoralesRamisTable_of_isMeromorphicallyIntegrable`), integrability implies complex
   and real table membership, Kimura hypergeometric solvability, rational-square discriminants for
   $k \notin \{0, 2, -2\}$ (ruling out irrational real Yoshida coefficients), Shibayama's bound
   $-\frac{1}{8}(k + 2)^2 \le (\lambda - 1)k$, and the $k = -1$ bounds
   $\lambda = -\frac{1}{2}p(p - 3) \le 1 < \frac{9}{8}$.
4. **Complete Yoshida Quartic Dichotomy and Planar Isosceles Non-Integrability**:
   Yoshida's quartic potential $U_\varepsilon$ on any open scaling cone
   $\Omega \subseteq \mathbb{C}^2$ containing $\mathbb{C}^2 \setminus \{0\}$ is
   complex-meromorphically Liouville integrable if and only if $\varepsilon \in \{0, 1, 3\}$, and
   `Dynamics.isoscelesThreeBodyPotential` is non-integrable on `Dynamics.isoscelesThreeBodyCone`
   for every positive mass ratio $\alpha > 0$.

## Main declarations

- `Dynamics.SatisfiesMoralesRamisAt`, `Dynamics.SatisfiesMoralesRamisAt.inMoralesRamisTable`,
  `Dynamics.inMoralesRamisTable_of_isMeromorphicallyIntegrable`,
  `Dynamics.satisfiesMoralesRamisAt_of_ne_zero`
- `Dynamics.eq_sub_one_of_isDarbouxPoint_fin_one`,
  `Dynamics.inMoralesRamisTable_of_isDarbouxPoint_fin_one`,
  `Dynamics.satisfiesMoralesRamisAt_fin_one`, `Dynamics.satisfiesMoralesRamisAt_two`,
  `Dynamics.satisfiesMoralesRamisAt_neg_two`,
  `Dynamics.satisfiesMoralesRamisAt_of_eq_two_or_neg_two`
- `Dynamics.not_integrable_of_satisfiesMoralesRamisAt`,
  `Dynamics.satisfiesKimuraYoshidaTable_of_isMeromorphicallyIntegrable`,
  `Dynamics.inRealMoralesRamisTable_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_not_inMoralesRamisTable`,
  `Dynamics.exists_rat_sq_discriminant_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_irrational`,
  `Dynamics.shibayama_bound_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_lt_shibayama`,
  `Dynamics.exists_int_yoshida_neg_one_of_isMeromorphicallyIntegrable`,
  `Dynamics.yoshida_le_one_of_isMeromorphicallyIntegrable_neg_one`,
  `Dynamics.yoshida_lt_nine_eighths_of_isMeromorphicallyIntegrable_neg_one`
- `Dynamics.not_isMeromorphicallyIntegrable_yoshidaQuartic_of_ne`,
  `Dynamics.not_isMeromorphicallyIntegrable_yoshidaQuartic_punctured`,
  `Dynamics.not_isMeromorphicallyIntegrable_yoshidaQuartic_univ`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_iff`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_punctured_iff`,
  `Dynamics.not_isMeromorphicallyIntegrable_yoshidaQuartic_two`,
  `Dynamics.not_isMeromorphicallyIntegrable_isoscelesThreeBody`,
  `Dynamics.not_isMeromorphicallyIntegrable_isoscelesThreeBody_one`
- `Dynamics.exists_nontrivial_satisfiesMoralesRamisAt`,
  `Dynamics.exists_nontrivial_not_satisfiesMoralesRamisAt`

## Source correspondence

- `\label{sec:morales_ramis_homogeneous}`: module overview.
- `\label{def:morales_ramis_criterion}`: `Dynamics.SatisfiesMoralesRamisAt`,
  `Dynamics.satisfiesMoralesRamisAt_def`, `Dynamics.satisfiesMoralesRamisAt_iff`,
  `Dynamics.SatisfiesMoralesRamisAt.inMoralesRamisTable`,
  `Dynamics.exists_nontrivial_satisfiesMoralesRamisAt`,
  `Dynamics.exists_nontrivial_not_satisfiesMoralesRamisAt`.
- `\label{thm:morales_ramis_homogeneous}`:
  `Dynamics.inMoralesRamisTable_of_isMeromorphicallyIntegrable`,
  `Dynamics.satisfiesMoralesRamisAt_of_ne_zero`.
- `\label{rem:morales_ramis_galois_architecture}`: differential Galois Picard–Vessiot architecture
  in `Dynamics.inMoralesRamisTable_of_isMeromorphicallyIntegrable` and
  `Dynamics.satisfiesKimuraYoshidaTable_of_isMeromorphicallyIntegrable`.
- `\label{prop:unconditional_morales_ramis_cases}`:
  `Dynamics.eq_sub_one_of_isDarbouxPoint_fin_one`,
  `Dynamics.inMoralesRamisTable_of_isDarbouxPoint_fin_one`,
  `Dynamics.satisfiesMoralesRamisAt_fin_one`, `Dynamics.satisfiesMoralesRamisAt_two`,
  `Dynamics.satisfiesMoralesRamisAt_neg_two`,
  `Dynamics.satisfiesMoralesRamisAt_of_eq_two_or_neg_two`.
- `\label{cor:general_nonintegrability_and_shibayama}`:
  `Dynamics.satisfiesKimuraTable_of_satisfiesMoralesRamisAt`,
  `Dynamics.inRealMoralesRamisTable_of_satisfiesMoralesRamisAt`,
  `Dynamics.not_integrable_of_satisfiesMoralesRamisAt`,
  `Dynamics.exists_rat_sq_discriminant_of_satisfiesMoralesRamisAt`,
  `Dynamics.not_integrable_irrational_of_satisfiesMoralesRamisAt`,
  `Dynamics.shibayama_bound_of_satisfiesMoralesRamisAt`,
  `Dynamics.not_integrable_shibayama_of_satisfiesMoralesRamisAt`,
  `Dynamics.exists_int_yoshida_neg_one_of_satisfiesMoralesRamisAt`,
  `Dynamics.yoshida_le_one_of_neg_one_of_satisfiesMoralesRamisAt`,
  `Dynamics.yoshida_lt_nine_eighths_of_satisfiesMoralesRamisAt`,
  `Dynamics.satisfiesKimuraYoshidaTable_of_isMeromorphicallyIntegrable`,
  `Dynamics.inRealMoralesRamisTable_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_not_inMoralesRamisTable`,
  `Dynamics.exists_rat_sq_discriminant_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_irrational`,
  `Dynamics.shibayama_bound_of_isMeromorphicallyIntegrable`,
  `Dynamics.not_isMeromorphicallyIntegrable_of_lt_shibayama`,
  `Dynamics.exists_int_yoshida_neg_one_of_isMeromorphicallyIntegrable`,
  `Dynamics.yoshida_le_one_of_isMeromorphicallyIntegrable_neg_one`,
  `Dynamics.yoshida_lt_nine_eighths_of_isMeromorphicallyIntegrable_neg_one`.
- `\label{thm:yoshida_dichotomy_and_isosceles_nonintegrability}`:
  `Dynamics.not_isMeromorphicallyIntegrable_yoshidaQuartic_of_ne`,
  `Dynamics.not_isMeromorphicallyIntegrable_yoshidaQuartic_punctured`,
  `Dynamics.not_isMeromorphicallyIntegrable_yoshidaQuartic_univ`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_iff`,
  `Dynamics.isMeromorphicallyIntegrable_yoshidaQuartic_punctured_iff`,
  `Dynamics.not_isMeromorphicallyIntegrable_yoshidaQuartic_two`,
  `Dynamics.not_isMeromorphicallyIntegrable_isoscelesThreeBody`,
  `Dynamics.not_isMeromorphicallyIntegrable_isoscelesThreeBody_one`.
-/

@[expose] public section

namespace Dynamics

section MoralesRamisCriterion

/-- Pointwise Morales–Ramis–Simó criterion at integer homogeneity degree $k \in \mathbb{Z}$ for a
potential $U : (\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ ($n \ge 1$) and subset
$\Omega \subseteq \mathbb{C}^n$: whenever $\Omega$ is an open $\mathbb{C}^\times$-scaling cone and
$U$ is complex-homogeneous of degree $k$, complex-analytic, and complex-meromorphically Liouville
integrable on $\Omega$, every Yoshida coefficient $\lambda \in \mathbb{C}$ at every complex Darboux
point $c \in \Omega \setminus \{0\}$ of $U$ on $\Omega$ belongs to `InMoralesRamisTable k`. -/
def SatisfiesMoralesRamisAt {n : ℕ} [NeZero n] (k : ℤ)
    (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) : Prop :=
  IsOpenScalingCone Ω → IsComplexHomogeneousOn k U Ω → AnalyticOnNhd ℂ U Ω →
    IsMeromorphicallyIntegrable U Ω →
    ∀ (c : Fin n → ℂ) (lam : ℂ),
      IsDarbouxPoint U Ω c → IsYoshidaCoefficient U c lam → InMoralesRamisTable k lam

/-- Definitional unfolding of `SatisfiesMoralesRamisAt`. -/
lemma satisfiesMoralesRamisAt_def {n : ℕ} [NeZero n] (k : ℤ)
    (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) :
    SatisfiesMoralesRamisAt k U Ω =
      (IsOpenScalingCone Ω → IsComplexHomogeneousOn k U Ω → AnalyticOnNhd ℂ U Ω →
        IsMeromorphicallyIntegrable U Ω →
        ∀ (c : Fin n → ℂ) (lam : ℂ),
          IsDarbouxPoint U Ω c → IsYoshidaCoefficient U c lam → InMoralesRamisTable k lam) := rfl

/-- Equivalence unfolding `SatisfiesMoralesRamisAt k U Ω`. -/
@[simp, grind =]
lemma satisfiesMoralesRamisAt_iff {n : ℕ} [NeZero n] {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} :
    SatisfiesMoralesRamisAt k U Ω ↔
      (IsOpenScalingCone Ω → IsComplexHomogeneousOn k U Ω → AnalyticOnNhd ℂ U Ω →
        IsMeromorphicallyIntegrable U Ω →
        ∀ (c : Fin n → ℂ) (lam : ℂ),
          IsDarbouxPoint U Ω c → IsYoshidaCoefficient U c lam → InMoralesRamisTable k lam) :=
  Iff.rfl

/-- Direct elimination rule for `SatisfiesMoralesRamisAt`. -/
theorem SatisfiesMoralesRamisAt.inMoralesRamisTable {n : ℕ} [NeZero n] {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hMR : SatisfiesMoralesRamisAt k U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω) {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    InMoralesRamisTable k lam :=
  hMR hcone hhom hU hint c lam hdarb hyosh

/-- **Morales–Ramis–Simó Homogeneous Potential Integrability Theorem** (Morales-Ruiz & Ramis 2001;
Morales-Ruiz, Ramis & Simó 2007): if a potential
$U : (\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ ($n \ge 1$) is complex-homogeneous of
nonzero integer degree $k \in \mathbb{Z} \setminus \{0\}$, complex-analytic, and
complex-meromorphically Liouville integrable on an open $\mathbb{C}^\times$-scaling cone
$\Omega \subseteq \mathbb{C}^n$, then every Yoshida coefficient $\lambda \in \mathbb{C}$ at every
complex Darboux point $c \in \Omega \setminus \{0\}$ of $U$ on $\Omega$ belongs to
`InMoralesRamisTable k`. -/
theorem inMoralesRamisTable_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    InMoralesRamisTable k lam :=
  inMoralesRamisTable_of_isMeromorphicallyIntegrable_proof hk hcone hhom hU hint hdarb hyosh

/-- Every potential $U : (\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ ($n \ge 1$) on any
subset $\Omega \subseteq \mathbb{C}^n$ satisfies `SatisfiesMoralesRamisAt k U Ω` at every nonzero
integer degree $k \in \mathbb{Z} \setminus \{0\}$. -/
theorem satisfiesMoralesRamisAt_of_ne_zero {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0)
    (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) :
    SatisfiesMoralesRamisAt k U Ω :=
  fun hcone hhom hU hint _ _ hdarb hyosh ↦
    inMoralesRamisTable_of_isMeromorphicallyIntegrable hk hcone hhom hU hint hdarb hyosh

end MoralesRamisCriterion

section UnconditionalCases

/-- In $n = 1$ degree of freedom, every Yoshida coefficient $\lambda \in \mathbb{C}$ at a complex
Darboux point $c \in \Omega \setminus \{0\}$ of a complex-analytic potential homogeneous of integer
degree $k \in \mathbb{Z}$ on an open scaling cone $\Omega \subseteq \mathbb{C}^1$ equals $k - 1$. -/
theorem eq_sub_one_of_isDarbouxPoint_fin_one {k : ℤ}
    {U : (Fin 1 → ℂ) → ℂ} {Ω : Set (Fin 1 → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin 1 → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    lam = (k : ℂ) - 1 := by
  have hc0 : c 0 ≠ 0 := fun h0 ↦ hdarb.ne_zero (by ext i; fin_cases i; exact h0)
  rw [isYoshidaCoefficient_iff] at hyosh
  obtain ⟨v, hv_mem, hv_ne⟩ := hyosh.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hv_eq : v = (v 0 * (c 0)⁻¹) • c := by
    ext i; fin_cases i; simp [mul_assoc, inv_mul_cancel₀ hc0]
  have hrad := complexHessian_apply_of_isDarbouxPoint hcone hhom hU hdarb
  have h1 : complexHessian U c v = ((k : ℂ) - 1) • v := by
    nth_rw 1 [hv_eq]; rw [map_smul, hrad, smul_comm, ← hv_eq]
  have hsub : (lam - ((k : ℂ) - 1)) • v = 0 := by rw [sub_smul, ← hv_mem, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)

/-- **Unconditional One-Degree-of-Freedom Table Membership**: in $n = 1$ degree of freedom, for
every $k \in \mathbb{Z} \setminus \{0\}$, every Yoshida coefficient at a complex Darboux point of a
complex-analytic degree-$k$ homogeneous potential on an open scaling cone belongs to
`InMoralesRamisTable k`. -/
theorem inMoralesRamisTable_of_isDarbouxPoint_fin_one {k : ℤ} (hk : k ≠ 0)
    {U : (Fin 1 → ℂ) → ℂ} {Ω : Set (Fin 1 → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin 1 → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    InMoralesRamisTable k lam := by
  rw [eq_sub_one_of_isDarbouxPoint_fin_one hcone hhom hU hdarb hyosh]
  exact inMoralesRamisTable_sub_one hk

/-- **Unconditional One-Degree-of-Freedom Morales–Ramis–Simó Criterion**: for every nonzero integer
$k \ne 0$, potential $U : (\mathrm{Fin}\, 1 \to \mathbb{C}) \to \mathbb{C}$, and subset $\Omega$,
`SatisfiesMoralesRamisAt k U Ω` holds unconditionally. -/
theorem satisfiesMoralesRamisAt_fin_one {k : ℤ} (hk : k ≠ 0)
    (U : (Fin 1 → ℂ) → ℂ) (Ω : Set (Fin 1 → ℂ)) :
    SatisfiesMoralesRamisAt k U Ω :=
  fun hcone hhom hU ↦ imp_intro fun _ _ hdarb hyosh ↦
    inMoralesRamisTable_of_isDarbouxPoint_fin_one hk hcone hhom hU hdarb hyosh

/-- **Unconditional Morales–Ramis–Simó Criterion at Degree $k = 2$**: for every $n \ge 1$,
potential $U$, and subset $\Omega \subseteq \mathbb{C}^n$, `SatisfiesMoralesRamisAt 2 U Ω` holds. -/
theorem satisfiesMoralesRamisAt_two {n : ℕ} [NeZero n]
    (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) :
    SatisfiesMoralesRamisAt 2 U Ω :=
  imp_intro (imp_intro (imp_intro (imp_intro fun _ lam ↦
    imp_intro (imp_intro (inMoralesRamisTable_two lam)))))

/-- **Unconditional Morales–Ramis–Simó Criterion at Degree $k = -2$**: for every $n \ge 1$, $U$,
and $\Omega \subseteq \mathbb{C}^n$, `SatisfiesMoralesRamisAt (-2) U Ω` holds. -/
theorem satisfiesMoralesRamisAt_neg_two {n : ℕ} [NeZero n]
    (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) :
    SatisfiesMoralesRamisAt (-2) U Ω :=
  imp_intro (imp_intro (imp_intro (imp_intro fun _ lam ↦
    imp_intro (imp_intro (inMoralesRamisTable_neg_two lam)))))

/-- **Unconditional Morales–Ramis–Simó Criterion at Degrees $k \in \{2, -2\}$**: for every
$n \ge 1$, $k \in \{2, -2\}$, potential $U$, and subset $\Omega \subseteq \mathbb{C}^n$,
`SatisfiesMoralesRamisAt k U Ω` holds unconditionally. -/
theorem satisfiesMoralesRamisAt_of_eq_two_or_neg_two {n : ℕ} [NeZero n] {k : ℤ}
    (hk : k = 2 ∨ k = -2) (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) :
    SatisfiesMoralesRamisAt k U Ω :=
  hk.elim (fun h ↦ h ▸ satisfiesMoralesRamisAt_two U Ω)
    (fun h ↦ h ▸ satisfiesMoralesRamisAt_neg_two U Ω)

end UnconditionalCases

section GeneralCriteriaPointwise

/-- **Pointwise Kimura Solvability Consequence**: under `SatisfiesMoralesRamisAt k U Ω`, every
Yoshida coefficient at a Darboux point of an integrable degree-$k$ homogeneous analytic potential
on an open scaling cone satisfies `SatisfiesKimuraYoshidaTable k lam`. -/
theorem satisfiesKimuraTable_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {k : ℤ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hMR : SatisfiesMoralesRamisAt k U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    SatisfiesKimuraYoshidaTable k lam :=
  satisfiesKimuraYoshidaTable_iff_inMoralesRamisTable.mpr
    (hMR.inMoralesRamisTable hcone hhom hU hint hdarb hyosh)

/-- **Pointwise Real-Slice Table Membership**: under `SatisfiesMoralesRamisAt k U Ω`, every real
Yoshida coefficient at a Darboux point of an integrable degree-$k$ homogeneous analytic potential
on an open scaling cone belongs to `InRealMoralesRamisTable k`. -/
theorem inRealMoralesRamisTable_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {k : ℤ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hMR : SatisfiesMoralesRamisAt k U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    InRealMoralesRamisTable k lam :=
  inMoralesRamisTable_ofReal_iff.mp (hMR.inMoralesRamisTable hcone hhom hU hint hdarb hyosh)

/-- **Pointwise Morales–Ramis–Simó Non-Integrability Criterion**: under
`SatisfiesMoralesRamisAt k U Ω`, a Darboux point of a degree-$k$ homogeneous analytic potential on
an open scaling cone with a Yoshida coefficient outside `InMoralesRamisTable k` rules out
complex-meromorphic Liouville integrability on $\Omega$. -/
theorem not_integrable_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {k : ℤ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hMR : SatisfiesMoralesRamisAt k U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam)
    (hnot : ¬ InMoralesRamisTable k lam) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  fun hint ↦ hnot (hMR.inMoralesRamisTable hcone hhom hU hint hdarb hyosh)

/-- **Pointwise Rationality and Square-Discriminant Obstruction**: under
`SatisfiesMoralesRamisAt k U Ω` ($k \notin \{2, -2\}$), every Yoshida coefficient $\lambda$ at a
Darboux point of an integrable degree-$k$ homogeneous analytic potential on an open scaling cone
satisfies $\lambda = q$ and $\Delta_{\mathrm{MR}}(k, \lambda) = r^2$ ($q, r \in \mathbb{Q}$). -/
theorem exists_rat_sq_discriminant_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hMR : SatisfiesMoralesRamisAt k U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    ∃ q r : ℚ, lam = (q : ℂ) ∧ moralesRamisDiscriminant k lam = (r : ℂ) ^ 2 :=
  exists_rat_and_sq_discriminant_of_inMoralesRamisTable hk2 hkm2
    (hMR.inMoralesRamisTable hcone hhom hU hint hdarb hyosh)

/-- **Pointwise Irrational Yoshida Coefficient Non-Integrability Criterion**: under
`SatisfiesMoralesRamisAt k U Ω` with $k \notin \{2, -2\}$, an irrational real Yoshida coefficient
at a Darboux point of a degree-$k$ homogeneous analytic potential on an open scaling cone rules out
complex-meromorphic Liouville integrability on $\Omega$. -/
theorem not_integrable_irrational_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hMR : SatisfiesMoralesRamisAt k U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hirr : Irrational lam) :
    ¬ IsMeromorphicallyIntegrable U Ω := fun hint ↦ by
  obtain ⟨q, hq⟩ := exists_rat_of_inMoralesRamisTable hk2 hkm2
    (hMR.inMoralesRamisTable hcone hhom hU hint hdarb hyosh)
  exact hirr ⟨q, Complex.ofReal_inj.mp (by simpa using hq.symm)⟩

/-- **Pointwise Shibayama Bound**: under `SatisfiesMoralesRamisAt k U Ω` with $k \notin \{2, -2\}$,
every real Yoshida coefficient $\lambda \in \mathbb{R}$ at a Darboux point of an integrable
degree-$k$ homogeneous analytic potential on an open scaling cone satisfies
$-\frac{1}{8}(k + 2)^2 \le (\lambda - 1)k$. -/
theorem shibayama_bound_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hMR : SatisfiesMoralesRamisAt k U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2 ≤ (lam - 1) * (k : ℝ) :=
  shibayama_bound_of_inRealMoralesRamisTable hk2 hkm2
    (inRealMoralesRamisTable_of_satisfiesMoralesRamisAt hMR hcone hhom hU hint hdarb hyosh)

/-- **Pointwise Contrapositive Shibayama Bound**: under `SatisfiesMoralesRamisAt k U Ω` with
$k \notin \{2, -2\}$, any real Yoshida coefficient $\lambda \in \mathbb{R}$ at a Darboux point of a
degree-$k$ homogeneous analytic potential on an open scaling cone with
$(\lambda - 1)k < -\frac{1}{8}(k + 2)^2$ rules out integrability on $\Omega$. -/
theorem not_integrable_shibayama_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {k : ℤ} (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hMR : SatisfiesMoralesRamisAt k U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hlt : (lam - 1) * (k : ℝ) < -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2) :
    ¬ IsMeromorphicallyIntegrable U Ω := fun hint ↦ by
  linarith [shibayama_bound_of_satisfiesMoralesRamisAt hk2 hkm2 hMR hcone hhom hU hint hdarb hyosh]

/-- **Pointwise Gravitational Degree $k = -1$ Yoshida Spectrum**: under
`SatisfiesMoralesRamisAt (-1) U Ω`, every real Yoshida coefficient $\lambda \in \mathbb{R}$ at a
Darboux point of an integrable degree-$-1$ homogeneous analytic potential on an open scaling cone
has the form $\lambda = -\frac{1}{2}p(p - 3)$ ($p \in \mathbb{Z}$). -/
theorem exists_int_yoshida_neg_one_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hMR : SatisfiesMoralesRamisAt (-1) U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn (-1) U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    ∃ p : ℤ, lam = -(1 / 2 : ℝ) * (p : ℝ) * ((p : ℝ) - 3) :=
  inRealMoralesRamisTable_neg_one_iff.mp
    (inRealMoralesRamisTable_of_satisfiesMoralesRamisAt hMR hcone hhom hU hint hdarb hyosh)

/-- **Pointwise Sharp Degree $k = -1$ Upper Bound $\lambda \le 1$**: under
`SatisfiesMoralesRamisAt (-1) U Ω`, every real Yoshida coefficient $\lambda \in \mathbb{R}$ at a
Darboux point of an integrable degree-$-1$ homogeneous analytic potential on an open scaling cone
satisfies $\lambda \le 1$. -/
theorem yoshida_le_one_of_neg_one_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hMR : SatisfiesMoralesRamisAt (-1) U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn (-1) U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    lam ≤ 1 :=
  le_one_of_inRealMoralesRamisTable_neg_one
    (inRealMoralesRamisTable_of_satisfiesMoralesRamisAt hMR hcone hhom hU hint hdarb hyosh)

/-- **Pointwise Strict Shibayama Threshold $\lambda < 9/8$ at Degree $k = -1$**: under
`SatisfiesMoralesRamisAt (-1) U Ω`, every real Yoshida coefficient $\lambda \in \mathbb{R}$ at a
Darboux point of an integrable degree-$-1$ homogeneous analytic potential on an open scaling cone
satisfies $\lambda < \frac{9}{8}$. -/
theorem yoshida_lt_nine_eighths_of_satisfiesMoralesRamisAt
    {n : ℕ} [NeZero n] {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hMR : SatisfiesMoralesRamisAt (-1) U Ω)
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn (-1) U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    lam < 9 / 8 := by
  linarith [yoshida_le_one_of_neg_one_of_satisfiesMoralesRamisAt hMR hcone hhom hU hint hdarb hyosh]

end GeneralCriteriaPointwise

section GeneralCriteriaGlobal

/-- **Kimura Hypergeometric Solvability Form of the Morales–Ramis–Simó Theorem**: every Yoshida
coefficient $\lambda \in \mathbb{C}$ at a complex Darboux point of an integrable degree-$k$
homogeneous analytic potential ($k \ne 0$) on an open scaling cone satisfies
`SatisfiesKimuraYoshidaTable k lam`. -/
theorem satisfiesKimuraYoshidaTable_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    SatisfiesKimuraYoshidaTable k lam :=
  satisfiesKimuraTable_of_satisfiesMoralesRamisAt
    (satisfiesMoralesRamisAt_of_ne_zero hk U Ω) hcone hhom hU hint hdarb hyosh

/-- **Real-Slice Morales–Ramis–Simó Table Membership**: every real Yoshida coefficient
$\lambda \in \mathbb{R}$ at a complex Darboux point of an integrable degree-$k$ homogeneous
analytic potential ($k \ne 0$) on an open scaling cone belongs to `InRealMoralesRamisTable k`. -/
theorem inRealMoralesRamisTable_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    InRealMoralesRamisTable k lam :=
  inRealMoralesRamisTable_of_satisfiesMoralesRamisAt
    (satisfiesMoralesRamisAt_of_ne_zero hk U Ω) hcone hhom hU hint hdarb hyosh

/-- **General Morales–Ramis–Simó Non-Integrability Criterion**: if a complex-analytic potential $U$
homogeneous of nonzero integer degree $k \ne 0$ on an open scaling cone
$\Omega \subseteq \mathbb{C}^n$ admits a Darboux point with a Yoshida coefficient outside
`InMoralesRamisTable k`, then $U$ is not complex-meromorphically Liouville integrable on
$\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_not_inMoralesRamisTable
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam)
    (hnot : ¬ InMoralesRamisTable k lam) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_integrable_of_satisfiesMoralesRamisAt
    (satisfiesMoralesRamisAt_of_ne_zero hk U Ω) hcone hhom hU hdarb hyosh hnot

/-- **Rationality and Square-Discriminant Obstruction**: for $k \notin \{0, 2, -2\}$, every Yoshida
coefficient $\lambda$ at a Darboux point of an integrable degree-$k$ homogeneous analytic potential
on an open scaling cone satisfies $\lambda = q$ and $\Delta_{\mathrm{MR}}(k, \lambda) = r^2$ for
some $q, r \in \mathbb{Q}$. -/
theorem exists_rat_sq_discriminant_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ}
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    ∃ q r : ℚ, lam = (q : ℂ) ∧ moralesRamisDiscriminant k lam = (r : ℂ) ^ 2 :=
  exists_rat_sq_discriminant_of_satisfiesMoralesRamisAt hk2 hkm2
    (satisfiesMoralesRamisAt_of_ne_zero hk0 U Ω) hcone hhom hU hint hdarb hyosh

/-- **Irrational Yoshida Coefficient Non-Integrability Criterion**: for $k \notin \{0, 2, -2\}$, an
irrational real Yoshida coefficient at a Darboux point of a degree-$k$ homogeneous analytic
potential on an open scaling cone rules out complex-meromorphic Liouville integrability on
$\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_irrational
    {n : ℕ} [NeZero n] {k : ℤ}
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hirr : Irrational lam) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_integrable_irrational_of_satisfiesMoralesRamisAt hk2 hkm2
    (satisfiesMoralesRamisAt_of_ne_zero hk0 U Ω) hcone hhom hU hdarb hyosh hirr

/-- **Shibayama's Bound from Morales–Ramis–Simó Theory**: for $k \in \mathbb{Z} \setminus \{0, 2,
-2\}$, every real Yoshida coefficient $\lambda \in \mathbb{R}$ at a Darboux point of an integrable
degree-$k$ homogeneous analytic potential on an open scaling cone satisfies
$-\frac{1}{8}(k + 2)^2 \le (\lambda - 1)k$. -/
theorem shibayama_bound_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n] {k : ℤ}
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2 ≤ (lam - 1) * (k : ℝ) :=
  shibayama_bound_of_satisfiesMoralesRamisAt hk2 hkm2
    (satisfiesMoralesRamisAt_of_ne_zero hk0 U Ω) hcone hhom hU hint hdarb hyosh

/-- **Contrapositive Shibayama Bound via Morales–Ramis–Simó Theory**: if $k \in \mathbb{Z} \setminus
\{0, 2, -2\}$ and a real Yoshida coefficient $\lambda \in \mathbb{R}$ at a Darboux point on an open
scaling cone satisfies $(\lambda - 1)k < -\frac{1}{8}(k + 2)^2$, then $U$ is not
complex-meromorphically Liouville integrable on $\Omega$. -/
theorem not_isMeromorphicallyIntegrable_of_lt_shibayama
    {n : ℕ} [NeZero n] {k : ℤ}
    (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkm2 : k ≠ -2)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ))
    (hlt : (lam - 1) * (k : ℝ) < -(1 / 8 : ℝ) * ((k : ℝ) + 2) ^ 2) :
    ¬ IsMeromorphicallyIntegrable U Ω :=
  not_integrable_shibayama_of_satisfiesMoralesRamisAt hk2 hkm2
    (satisfiesMoralesRamisAt_of_ne_zero hk0 U Ω) hcone hhom hU hdarb hyosh hlt

/-- **Gravitational Degree $k = -1$ Yoshida Spectrum**: every real Yoshida coefficient
$\lambda \in \mathbb{R}$ at a Darboux point of an integrable degree-$-1$ homogeneous analytic
potential on an open scaling cone has the form $\lambda = -\frac{1}{2}p(p - 3)$ for some
$p \in \mathbb{Z}$. -/
theorem exists_int_yoshida_neg_one_of_isMeromorphicallyIntegrable
    {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn (-1) U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    ∃ p : ℤ, lam = -(1 / 2 : ℝ) * (p : ℝ) * ((p : ℝ) - 3) :=
  exists_int_yoshida_neg_one_of_satisfiesMoralesRamisAt
    (satisfiesMoralesRamisAt_of_ne_zero (by decide) U Ω) hcone hhom hU hint hdarb hyosh

/-- **Sharp Degree $k = -1$ Upper Bound $\lambda \le 1$**: every real Yoshida coefficient
$\lambda \in \mathbb{R}$ at a Darboux point of an integrable degree-$-1$ homogeneous analytic
potential on an open scaling cone satisfies $\lambda \le 1$. -/
theorem yoshida_le_one_of_isMeromorphicallyIntegrable_neg_one
    {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn (-1) U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    lam ≤ 1 :=
  yoshida_le_one_of_neg_one_of_satisfiesMoralesRamisAt
    (satisfiesMoralesRamisAt_of_ne_zero (by decide) U Ω) hcone hhom hU hint hdarb hyosh

/-- **Strict Shibayama Threshold $\lambda < 9/8$ at Degree $k = -1$**: every real Yoshida
coefficient $\lambda \in \mathbb{R}$ at a Darboux point of an integrable degree-$-1$ homogeneous
analytic potential on an open scaling cone satisfies $\lambda < \frac{9}{8}$. -/
theorem yoshida_lt_nine_eighths_of_isMeromorphicallyIntegrable_neg_one
    {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn (-1) U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℝ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c (lam : ℂ)) :
    lam < 9 / 8 :=
  yoshida_lt_nine_eighths_of_satisfiesMoralesRamisAt
    (satisfiesMoralesRamisAt_of_ne_zero (by decide) U Ω) hcone hhom hU hint hdarb hyosh

end GeneralCriteriaGlobal

section YoshidaAndIsoscelesClassification

/-- **Morales–Ramis–Simó Non-Integrability of Yoshida's Quartic Potential on Scaling Cones**: on
any open $\mathbb{C}^\times$-scaling cone $\Omega \subseteq \mathbb{C}^2$ containing
$\mathbb{C}^2 \setminus \{0\}$, `yoshidaQuarticPotential ε` is not complex-meromorphically
Liouville integrable for any $\varepsilon \in \mathbb{C} \setminus \{0, 1, 3\}$. -/
theorem not_isMeromorphicallyIntegrable_yoshidaQuartic_of_ne
    {Ω : Set (Fin 2 → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hsub : {q : Fin 2 → ℂ | q ≠ 0} ⊆ Ω)
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ε ≠ 1) (h3 : ε ≠ 3) :
    ¬ IsMeromorphicallyIntegrable (yoshidaQuarticPotential ε) Ω := by
  rcases not_inMoralesRamisTable_yoshidaQuartic_of_ne h0 h1 h3 with hax | ⟨h1ε, hdiag⟩
  · exact not_isMeromorphicallyIntegrable_of_not_inMoralesRamisTable (by decide) hcone
      (isComplexHomogeneousOn_yoshidaQuarticPotential ε Ω)
      (analyticOnNhd_yoshidaQuarticPotential ε Ω)
      ((isDarbouxPoint_yoshidaQuartic_axis ε).mono hsub)
      (isYoshidaCoefficient_yoshidaQuartic_axis ε) hax
  · obtain ⟨c, hdarb, hyosh⟩ := exists_isDarbouxPoint_yoshidaQuartic_diag h1ε
    exact not_isMeromorphicallyIntegrable_of_not_inMoralesRamisTable (by decide) hcone
      (isComplexHomogeneousOn_yoshidaQuarticPotential ε Ω)
      (analyticOnNhd_yoshidaQuarticPotential ε Ω)
      (hdarb.mono hsub) hyosh hdiag

/-- **Non-Integrability of Yoshida's Quartic Potential on $\mathbb{C}^2 \setminus \{0\}$**:
`yoshidaQuarticPotential ε` is not complex-meromorphically Liouville integrable on
$\mathbb{C}^2 \setminus \{0\}$ for any $\varepsilon \notin \{0, 1, 3\}$. -/
theorem not_isMeromorphicallyIntegrable_yoshidaQuartic_punctured
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ε ≠ 1) (h3 : ε ≠ 3) :
    ¬ IsMeromorphicallyIntegrable (yoshidaQuarticPotential ε) {q : Fin 2 → ℂ | q ≠ 0} :=
  not_isMeromorphicallyIntegrable_yoshidaQuartic_of_ne
    isOpenScalingCone_puncturedPlane Set.Subset.rfl h0 h1 h3

/-- **Non-Integrability of Yoshida's Quartic Potential on $\mathbb{C}^2$**:
`yoshidaQuarticPotential ε` is not complex-meromorphically Liouville integrable on $\mathbb{C}^2$
for any $\varepsilon \notin \{0, 1, 3\}$. -/
theorem not_isMeromorphicallyIntegrable_yoshidaQuartic_univ
    {ε : ℂ} (h0 : ε ≠ 0) (h1 : ε ≠ 1) (h3 : ε ≠ 3) :
    ¬ IsMeromorphicallyIntegrable (yoshidaQuarticPotential ε) Set.univ :=
  not_isMeromorphicallyIntegrable_yoshidaQuartic_of_ne
    isOpenScalingCone_univ (Set.subset_univ _) h0 h1 h3

/-- **Complete Integrability Dichotomy for Yoshida's Quartic Potential on Scaling Cones**: on every
open scaling cone $\Omega \subseteq \mathbb{C}^2$ containing $\mathbb{C}^2 \setminus \{0\}$,
`yoshidaQuarticPotential ε` is complex-meromorphically Liouville integrable if and only if
$\varepsilon \in \{0, 1, 3\}$. -/
theorem isMeromorphicallyIntegrable_yoshidaQuartic_iff
    {Ω : Set (Fin 2 → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hsub : {q : Fin 2 → ℂ | q ≠ 0} ⊆ Ω) (ε : ℂ) :
    IsMeromorphicallyIntegrable (yoshidaQuarticPotential ε) Ω ↔ ε = 0 ∨ ε = 1 ∨ ε = 3 := by
  refine ⟨fun hint ↦ ?_, isMeromorphicallyIntegrable_yoshidaQuartic_of_eq hcone.isOpen⟩
  by_contra hnot; push Not at hnot
  exact not_isMeromorphicallyIntegrable_yoshidaQuartic_of_ne
    hcone hsub hnot.1 hnot.2.1 hnot.2.2 hint

/-- **Complete Integrability Dichotomy for Yoshida's Quartic Potential**:
`yoshidaQuarticPotential ε` is complex-meromorphically Liouville integrable on
$\mathbb{C}^2 \setminus \{0\}$ if and only if $\varepsilon \in \{0, 1, 3\}$. -/
theorem isMeromorphicallyIntegrable_yoshidaQuartic_punctured_iff (ε : ℂ) :
    IsMeromorphicallyIntegrable (yoshidaQuarticPotential ε) {q : Fin 2 → ℂ | q ≠ 0} ↔
      ε = 0 ∨ ε = 1 ∨ ε = 3 :=
  isMeromorphicallyIntegrable_yoshidaQuartic_iff
    isOpenScalingCone_puncturedPlane Set.Subset.rfl ε

/-- Concrete specialization: Yoshida's coupled quartic potential at $\varepsilon = 2$ is not
complex-meromorphically Liouville integrable on $\mathbb{C}^2 \setminus \{0\}$. -/
theorem not_isMeromorphicallyIntegrable_yoshidaQuartic_two :
    ¬ IsMeromorphicallyIntegrable (yoshidaQuarticPotential 2) {q : Fin 2 → ℂ | q ≠ 0} :=
  not_isMeromorphicallyIntegrable_yoshidaQuartic_punctured
    (by norm_num) (by norm_num) (by norm_num)

/-- **Universal Non-Integrability of the Planar Isosceles Three-Body Problem**: for every positive
mass ratio $\alpha > 0$, `isoscelesThreeBodyPotential α` is not complex-meromorphically Liouville
integrable on `isoscelesThreeBodyCone α`. -/
theorem not_isMeromorphicallyIntegrable_isoscelesThreeBody
    {α : ℝ} (hα : 0 < α) :
    ¬ IsMeromorphicallyIntegrable (isoscelesThreeBodyPotential α) (isoscelesThreeBodyCone α) := by
  obtain ⟨c, hdarb, hyosh⟩ := exists_isDarbouxPoint_isoscelesThreeBody hα
  exact not_isMeromorphicallyIntegrable_of_not_inMoralesRamisTable (by decide)
    (isOpenScalingCone_isoscelesThreeBodyCone hα.ne')
    (isComplexHomogeneousOn_isoscelesThreeBodyPotential hα.ne')
    (analyticOnNhd_isoscelesThreeBodyPotential hα.ne')
    hdarb hyosh (not_inMoralesRamisTable_isoscelesThreeBody hα)

/-- Concrete specialization: the equal-mass ($\alpha = 1$) planar isosceles three-body potential is
not complex-meromorphically Liouville integrable on `isoscelesThreeBodyCone 1`. -/
theorem not_isMeromorphicallyIntegrable_isoscelesThreeBody_one :
    ¬ IsMeromorphicallyIntegrable (isoscelesThreeBodyPotential 1) (isoscelesThreeBodyCone 1) :=
  not_isMeromorphicallyIntegrable_isoscelesThreeBody zero_lt_one

end YoshidaAndIsoscelesClassification

section SeparationWitnesses

open scoped Topology

private lemma eq_zero_or_three_of_yoshida_zero {c : Fin 2 → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint (yoshidaQuarticPotential 0) {q : Fin 2 → ℂ | q ≠ 0} c)
    (hyosh : IsYoshidaCoefficient (yoshidaQuarticPotential 0) c lam) :
    lam = 0 ∨ lam = 3 := by
  obtain ⟨v, hv_mem, hv_ne⟩ := (isYoshidaCoefficient_iff.mp hyosh).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hv0 : (3 * c 0 ^ 2 + 0 * c 1 ^ 2) * v 0 + 2 * 0 * c 0 * c 1 * v 1 = lam * v 0 := by
    rw [← complexHessian_yoshidaQuarticPotential_apply_zero]; simpa using congr_fun hv_mem 0
  have hv1 : 2 * 0 * c 0 * c 1 * v 0 + (3 * c 1 ^ 2 + 0 * c 0 ^ 2) * v 1 = lam * v 1 := by
    rw [← complexHessian_yoshidaQuarticPotential_apply_one]; simpa using congr_fun hv_mem 1
  have hc : ∀ i : Fin 2, c i = 0 ∨ c i ^ 2 = 1 := fun i ↦ by
    have hi := congr_fun hdarb.complexGrad_eq i
    have hcube : c i ^ 3 = c i := by
      fin_cases i
      · rw [Fin.zero_eta] at hi ⊢
        rw [complexGrad_yoshidaQuarticPotential_apply_zero] at hi; linear_combination hi
      · rw [Fin.mk_one] at hi ⊢
        rw [complexGrad_yoshidaQuarticPotential_apply_one] at hi; linear_combination hi
    exact (mul_eq_zero.mp (by linear_combination hcube : c i * (c i ^ 2 - 1) = 0)).imp id
      sub_eq_zero.mp
  by_cases hv0_ne : v 0 ≠ 0
  · have hlam_eq : lam = 3 * c 0 ^ 2 := mul_right_cancel₀ hv0_ne (by linear_combination -hv0)
    exact (hc 0).imp (fun h0 ↦ by rw [hlam_eq, h0]; ring) (fun h1 ↦ by rw [hlam_eq, h1]; ring)
  · push Not at hv0_ne
    have hv1_ne : v 1 ≠ 0 := fun h ↦ hv_ne (by
      ext i; fin_cases i
      · exact hv0_ne
      · exact h)
    have hlam_eq : lam = 3 * c 1 ^ 2 := mul_right_cancel₀ hv1_ne (by linear_combination -hv1)
    exact (hc 1).imp (fun h0 ↦ by rw [hlam_eq, h0]; ring) (fun h1 ↦ by rw [hlam_eq, h1]; ring)

/-- Active non-vacuity witness for `SatisfiesMoralesRamisAt` on $\mathbb{C}^2$: Yoshida's
decoupled quartic potential $U_0(q_0, q_1) = \frac{1}{4}(q_0^4 + q_1^4)$ on
$\mathbb{C}^2 \setminus \{0\}$ simultaneously satisfies `SatisfiesMoralesRamisAt 4` and all
hypotheses of the Morales–Ramis–Simó implication. -/
theorem exists_nontrivial_satisfiesMoralesRamisAt :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ),
      IsOpenScalingCone Ω ∧ IsComplexHomogeneousOn 4 U Ω ∧ AnalyticOnNhd ℂ U Ω ∧
        IsMeromorphicallyIntegrable U Ω ∧ IsDarbouxPoint U Ω c ∧
        SatisfiesMoralesRamisAt 4 U Ω := by
  refine ⟨yoshidaQuarticPotential 0, {q : Fin 2 → ℂ | q ≠ 0}, Pi.single 0 1,
    isOpenScalingCone_puncturedPlane,
    isComplexHomogeneousOn_yoshidaQuarticPotential 0 {q : Fin 2 → ℂ | q ≠ 0},
    analyticOnNhd_yoshidaQuarticPotential 0 {q : Fin 2 → ℂ | q ≠ 0},
    isMeromorphicallyIntegrable_yoshidaQuartic_zero isOpen_ne,
    isDarbouxPoint_yoshidaQuartic_axis 0,
    imp_intro (imp_intro (imp_intro (imp_intro fun c lam hdarb hyosh ↦ ?_)))⟩
  rcases eq_zero_or_three_of_yoshida_zero hdarb hyosh with rfl | rfl
  · exact inMoralesRamisTable_ofReal_iff.mpr
      (inRealMoralesRamisTable_four_iff.mpr (Or.inl ⟨0, by norm_num⟩))
  · exact inMoralesRamisTable_ofReal_iff.mpr
      (inRealMoralesRamisTable_four_iff.mpr (Or.inl ⟨-1, by norm_num⟩))

private noncomputable def nullRatioPotential (q : Fin 2 → ℂ) : ℂ :=
  2 * (q 0 + Complex.I * q 1) * (q 0 - Complex.I * q 1)⁻¹

private noncomputable def plusCoord : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) 0 + Complex.I • ContinuousLinearMap.proj (R := ℂ) 1

private noncomputable def minusCoord : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) 0 - Complex.I • ContinuousLinearMap.proj (R := ℂ) 1

private def nullCone : Set (Fin 2 → ℂ) := {q : Fin 2 → ℂ | minusCoord q ≠ 0}

private lemma isOpenScalingCone_nullCone : IsOpenScalingCone nullCone :=
  isOpenScalingCone_iff.mpr ⟨isOpen_ne.preimage minusCoord.continuous,
    ⟨Pi.single 0 1, by simp [nullCone, minusCoord]⟩,
    fun ζ hζ q hq ↦ by
      change minusCoord (ζ • q) ≠ 0; rw [map_smul, smul_eq_mul]; exact mul_ne_zero hζ hq⟩

private lemma isComplexHomogeneousOn_nullRatioPotential :
    IsComplexHomogeneousOn 0 nullRatioPotential nullCone := by
  rw [isComplexHomogeneousOn_iff]
  intro ζ hζ q (hq : minusCoord q ≠ 0)
  have hq' : q 0 - Complex.I * q 1 ≠ 0 := by simpa [minusCoord] using hq
  simp only [nullRatioPotential, Pi.smul_apply, smul_eq_mul, zpow_zero, one_mul]
  field_simp [hζ, hq']

private lemma analyticOnNhd_nullRatioPotential :
    AnalyticOnNhd ℂ nullRatioPotential nullCone := fun q (hq : minusCoord q ≠ 0) ↦
  (analyticAt_const.mul (plusCoord.analyticAt q)).mul ((minusCoord.analyticAt q).inv hq)

private lemma hasFDerivAt_nullRatioPotential {q : Fin 2 → ℂ} (hq : q ∈ nullCone) :
    HasFDerivAt nullRatioPotential
      (((-4 * Complex.I * q 1) * (minusCoord q ^ 2)⁻¹) •
          ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) +
        ((4 * Complex.I * q 0) * (minusCoord q ^ 2)⁻¹) •
          ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) q := by
  have hm : minusCoord q ≠ 0 := hq
  have hinv : HasFDerivAt (fun x ↦ (minusCoord x)⁻¹) (-(minusCoord q ^ 2)⁻¹ • minusCoord) q :=
    (hasDerivAt_inv hm).comp_hasFDerivAt q minusCoord.hasFDerivAt
  refine ((plusCoord.hasFDerivAt.const_mul (2 : ℂ)).mul hinv).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have hm' : q 0 - Complex.I * q 1 ≠ 0 := by simpa [minusCoord] using hm
  simp only [plusCoord, minusCoord, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hm']; ring

private def nullDarbouxVec : Fin 2 → ℂ := Pi.single 0 1 + Pi.single 1 Complex.I

private lemma isDarbouxPoint_nullRatioPotential :
    IsDarbouxPoint nullRatioPotential nullCone nullDarbouxVec := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hc0 : nullDarbouxVec 0 = 1 := by simp [nullDarbouxVec]
  have hc1 : nullDarbouxVec 1 = Complex.I := by simp [nullDarbouxVec]
  have hmc : minusCoord nullDarbouxVec = 2 := by
    change nullDarbouxVec 0 - Complex.I * nullDarbouxVec 1 = 2; rw [hc0, hc1]
    linear_combination -hI2
  have hc_mem : nullDarbouxVec ∈ nullCone := by
    change minusCoord nullDarbouxVec ≠ 0; rw [hmc]; norm_num
  refine isDarbouxPoint_iff.mpr ⟨hc_mem, fun h ↦ one_ne_zero (hc0.symm.trans (congr_fun h 0)),
    analyticOnNhd_nullRatioPotential _ hc_mem, ?_⟩
  ext j; rw [complexGrad_apply, (hasFDerivAt_nullRatioPotential hc_mem).fderiv, hmc]
  fin_cases j
  · rw [Fin.zero_eta, hc0]
    simp only [Fin.isValue, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_eq_mul, mul_one, mul_zero, add_zero, hc1]
    norm_num; linear_combination -hI2
  · rw [Fin.mk_one, hc1]
    simp only [Fin.isValue, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_eq_mul, mul_one, mul_zero, zero_add, hc0]
    ring

private noncomputable def mpProj (i : Fin 2) : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))

private noncomputable def qpProj (i : Fin 2) : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))

@[simp] private lemma mpProj_apply (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    mpProj i z = z.1 i := rfl

@[simp] private lemma qpProj_apply (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    qpProj i z = z.2 i := rfl

private noncomputable def nullExpIntegral (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  (qpProj 0 z - Complex.I * qpProj 1 z) *
    Complex.exp ((8 : ℂ)⁻¹ * (mpProj 0 z - Complex.I * mpProj 1 z) ^ 2)

private lemma isMeromorphicallyIntegrable_nullRatioPotential :
    IsMeromorphicallyIntegrable nullRatioPotential nullCone := by
  let D := complexPhaseDomain nullCone
  let qpMinus : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ := qpProj 0 - Complex.I • qpProj 1
  let mpMinus : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ := mpProj 0 - Complex.I • mpProj 1
  let W := {z : (Fin 2 → ℂ) × (Fin 2 → ℂ) | minusCoord z.2 ≠ 0 ∧ z.1 0 - Complex.I * z.1 1 ≠ 0}
  have hH_fd : ∀ z ∈ D, HasFDerivAt (naturalHamiltonian nullRatioPotential)
      (z.1 0 • mpProj 0 + z.1 1 • mpProj 1 +
        ((-4 * Complex.I * z.2 1) * (minusCoord z.2 ^ 2)⁻¹) • qpProj 0 +
        ((4 * Complex.I * z.2 0) * (minusCoord z.2 ^ 2)⁻¹) • qpProj 1) z := fun z hz ↦ by
    have hq : z.2 ∈ nullCone := mem_complexPhaseDomain_iff.mp hz
    have heq : (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ complexKineticEnergy w.1) =
        fun w ↦ (2 : ℂ)⁻¹ * (mpProj 0 w ^ 2 + mpProj 1 w ^ 2) := by
      ext w; simp [complexKineticEnergy_apply, Fin.sum_univ_two]
    have ht : HasFDerivAt (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ complexKineticEnergy w.1)
        (z.1 0 • mpProj 0 + z.1 1 • mpProj 1) z := by
      rw [heq]
      exact (((mpProj 0 |>.hasFDerivAt (x := z)).pow 2).add
        ((mpProj 1 |>.hasFDerivAt (x := z)).pow 2)).const_mul (2 : ℂ)⁻¹ |>.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
    have hu : HasFDerivAt (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ nullRatioPotential w.2)
        (((-4 * Complex.I * z.2 1) * (minusCoord z.2 ^ 2)⁻¹) • qpProj 0 +
          ((4 * Complex.I * z.2 0) * (minusCoord z.2 ^ 2)⁻¹) • qpProj 1) z :=
      ((hasFDerivAt_nullRatioPotential hq).comp z
        (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [qpProj, smul_eq_mul])
    rw [naturalHamiltonian_def]
    exact (ht.add hu).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [add_assoc])
  have hF_fd : ∀ z, HasFDerivAt nullExpIntegral
      (((4 : ℂ)⁻¹ * qpMinus z * mpMinus z * Complex.exp ((8 : ℂ)⁻¹ * mpMinus z ^ 2)) • mpProj 0 +
        (-(4 : ℂ)⁻¹ * Complex.I * qpMinus z * mpMinus z *
          Complex.exp ((8 : ℂ)⁻¹ * mpMinus z ^ 2)) • mpProj 1 +
        (Complex.exp ((8 : ℂ)⁻¹ * mpMinus z ^ 2)) • qpProj 0 +
        (-Complex.I * Complex.exp ((8 : ℂ)⁻¹ * mpMinus z ^ 2)) • qpProj 1) z := fun z ↦ by
    have hexp_arg : HasFDerivAt (fun w ↦ (8 : ℂ)⁻¹ * mpMinus w ^ 2)
        (((4 : ℂ)⁻¹ * mpMinus z) • mpMinus) z :=
      ((mpMinus.hasFDerivAt (x := z)).pow 2).const_mul (8 : ℂ)⁻¹ |>.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
    have hexp := (Complex.hasDerivAt_exp _).comp_hasFDerivAt z hexp_arg
    change HasFDerivAt (fun w ↦ qpMinus w * Complex.exp ((8 : ℂ)⁻¹ * mpMinus w ^ 2)) _ z
    exact ((qpMinus.hasFDerivAt (x := z)).mul hexp).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [qpMinus, mpMinus, smul_eq_mul]; ring)
  refine isMeromorphicallyIntegrable_of_analyticOnNhd_fin_two (W := W) (F := nullExpIntegral)
    (isOpen_ne.preimage minusCoord.continuous) (fun z hz ↦ ?_)
    (fun z ↦ imp_intro ((qpMinus.analyticAt z).mul
      ((analyticAt_const.mul ((mpMinus.analyticAt z).pow 2)).cexp)))
    (fun z hz ↦ ?_) (fun z hz ↦ mem_complexPhaseDomain_iff.mpr hz.1)
    ((isOpen_ne.preimage (minusCoord.comp
        (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).continuous).inter
      (isOpen_ne.preimage mpMinus.continuous)) ?_ ?_
  · have hq : z.2 ∈ nullCone := mem_complexPhaseDomain_iff.mp hz
    have ht : AnalyticAt ℂ (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ complexKineticEnergy w.1) z := by
      have heq : (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ complexKineticEnergy w.1) =
          fun w ↦ (2 : ℂ)⁻¹ * (mpProj 0 w ^ 2 + mpProj 1 w ^ 2) := by
        ext w; simp [complexKineticEnergy_apply, Fin.sum_univ_two]
      rw [heq]
      exact analyticAt_const.mul ((((mpProj 0).analyticAt z).pow 2).add
        (((mpProj 1).analyticAt z).pow 2))
    rw [naturalHamiltonian_def]
    exact ht.add ((analyticOnNhd_nullRatioPotential z.2 hq).comp
      ((ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).analyticAt z))
  · have hq : minusCoord z.2 ≠ 0 := mem_complexPhaseDomain_iff.mp hz
    have hqm : qpMinus z = minusCoord z.2 := by simp [qpMinus, minusCoord]
    rw [complexPoissonBracket_apply, Fin.sum_univ_two, (hF_fd z).fderiv, (hH_fd z hz).fderiv]
    simp only [Fin.isValue, add_apply, smul_apply, mpProj_apply, qpProj_apply, Pi.zero_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, hqm]
    set E := Complex.exp ((8 : ℂ)⁻¹ * mpMinus z ^ 2)
    rw [show mpMinus z = z.1 0 - Complex.I * z.1 1 by simp [mpMinus]]
    field_simp [hq]
    rw [show minusCoord z.2 = z.2 0 - Complex.I * z.2 1 by simp [minusCoord]]
    linear_combination
      (-4 * E * z.2 0 * Complex.I * z.2 1 * z.1 0 +
        4 * E * z.2 0 * Complex.I ^ 2 * z.2 1 * z.1 1 -
        4 * E * z.2 0 ^ 2 * Complex.I * z.1 1 + 4 * E * z.2 0 ^ 2 * z.1 0) * Complex.I_sq
  · intro z hz
    have hq : minusCoord z.2 ≠ 0 := mem_complexPhaseDomain_iff.mp hz
    rw [mem_closure_iff]
    intro V hV hzV
    by_cases hpm : z.1 0 - Complex.I * z.1 1 ≠ 0
    · exact ⟨z, hzV, hq, hpm⟩
    · push Not at hpm
      obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hV z hzV
      let δ : ℂ := ((r / 2 : ℝ) : ℂ)
      refine ⟨(z.1 + Pi.single 0 δ, z.2), hball ?_, hq, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
        exact ⟨(dist_pi_lt_iff hr0).mpr fun i ↦ by
          fin_cases i <;> simp [δ, abs_of_pos hr0, half_lt_self hr0, hr0], hr0⟩
      · simp only [Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
        rw [show (z.1 0 + δ) - Complex.I * z.1 1 = δ by linear_combination hpm]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
  · intro z hz
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hzD : z ∈ D := mem_complexPhaseDomain_iff.mpr hz.1
    set E := Complex.exp ((8 : ℂ)⁻¹ * mpMinus z ^ 2)
    have e0 : g 0 * z.1 0 + g 1 * ((4 : ℂ)⁻¹ * qpMinus z * mpMinus z * E) = 0 := by
      have hv := DFunLike.congr_fun hg (Pi.single 0 1, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two] at hv; dsimp at hv
      rw [(hH_fd z hzD).fderiv, (hF_fd z).fderiv] at hv; simpa [E] using hv
    have e1 : g 0 * z.1 1 + g 1 * (-(4 : ℂ)⁻¹ * Complex.I * qpMinus z * mpMinus z * E) = 0 := by
      have hv := DFunLike.congr_fun hg (Pi.single 1 1, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two] at hv; dsimp at hv
      rw [(hH_fd z hzD).fderiv, (hF_fd z).fderiv] at hv; simpa [E] using hv
    have hg0 : g 0 * (z.1 0 - Complex.I * z.1 1) = 0 := by
      linear_combination e0 - Complex.I * e1 -
        g 1 * ((4 : ℂ)⁻¹ * qpMinus z * mpMinus z * E) * Complex.I_sq
    have hg0_eq : g 0 = 0 := (mul_eq_zero.mp hg0).resolve_right hz.2
    rw [hg0_eq, zero_mul, zero_add] at e0
    have hprod_ne : (4 : ℂ)⁻¹ * qpMinus z * mpMinus z * E ≠ 0 := by
      rw [show qpMinus z = minusCoord z.2 by simp [qpMinus, minusCoord],
        show mpMinus z = z.1 0 - Complex.I * z.1 1 by simp [mpMinus]]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz.1) hz.2) (Complex.exp_ne_zero _)
    intro i; fin_cases i
    · exact hg0_eq
    · exact (mul_eq_zero.mp e0).resolve_right hprod_ne

/-- Non-tautology witness for `SatisfiesMoralesRamisAt` on $\mathbb{C}^2$ showing necessity of
$k \ne 0$: at $k = 0$, the complex-analytic degree-$0$ potential
$U(q_0, q_1) = 2(q_0 + i q_1)(q_0 - i q_1)^{-1}$ on
$\{q \in \mathbb{C}^2 \mid q_0 - i q_1 \ne 0\}$ is complex-meromorphically Liouville
integrable and admits the Darboux point $(1, i)$, so `SatisfiesMoralesRamisAt 0 U Ω` fails. -/
theorem exists_nontrivial_not_satisfiesMoralesRamisAt :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)),
      IsOpenScalingCone Ω ∧ IsComplexHomogeneousOn 0 U Ω ∧ AnalyticOnNhd ℂ U Ω ∧
        IsMeromorphicallyIntegrable U Ω ∧ ¬ SatisfiesMoralesRamisAt 0 U Ω := by
  refine ⟨nullRatioPotential, nullCone, isOpenScalingCone_nullCone,
    isComplexHomogeneousOn_nullRatioPotential, analyticOnNhd_nullRatioPotential,
    isMeromorphicallyIntegrable_nullRatioPotential, fun hMR ↦ ?_⟩
  have htab := hMR.inMoralesRamisTable isOpenScalingCone_nullCone
    isComplexHomogeneousOn_nullRatioPotential analyticOnNhd_nullRatioPotential
    isMeromorphicallyIntegrable_nullRatioPotential isDarbouxPoint_nullRatioPotential
    (isYoshidaCoefficient_radial_of_isDarbouxPoint isOpenScalingCone_nullCone
      isComplexHomogeneousOn_nullRatioPotential analyticOnNhd_nullRatioPotential
      isDarbouxPoint_nullRatioPotential)
  rw [inMoralesRamisTable_iff, inMoralesRamisFieldTable_iff] at htab
  exact htab.1 rfl

end SeparationWitnesses

end Dynamics
