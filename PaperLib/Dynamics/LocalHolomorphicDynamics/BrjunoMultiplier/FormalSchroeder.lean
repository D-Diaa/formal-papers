module

public import Mathlib.RingTheory.PowerSeries.Substitution

import TauCeti.RingTheory.PowerSeries.SubstInv

/-!
# Formal Schröder Conjugacy and Linearization Power Series

This module develops univariate normalized formal Schröder conjugacy and linearization power series
over commutative rings and fields: compositional-inverse equivalence
between conjugacies and linearizers, the resonant obstruction for $\mu X + X^{q + 1}$ when
$\mu^q = 1$, explicit recursive construction, and unique existence over fields under the
non-resonance condition $\mu \ne 0$ and $\mu^m \ne 1$ ($m \ge 1$).

## Main declarations

- `PowerSeries.IsFormalSchroederConj`, `PowerSeries.IsFormalSchroederLin`: normalized formal
  Schröder conjugacy $F(H(X)) = H(\mu X)$ and linearizer $\Phi(F(X)) = \mu \Phi(X)$ predicates
  over commutative rings.
- `PowerSeries.IsFormalSchroederConj.isFormalSchroederLin_substInvOfIsUnit`,
  `PowerSeries.IsFormalSchroederLin.isFormalSchroederConj_substInvOfIsUnit`,
  `PowerSeries.exists_isFormalSchroederConj_iff_exists_isFormalSchroederLin`: compositional-inverse
  equivalence between normalized formal Schröder conjugacies and linearizers.
- `PowerSeries.not_exists_isFormalSchroederConj_resonant`,
  `PowerSeries.not_exists_isFormalSchroederLin_resonant`: resonant obstruction for
  $\mu X + X^{q + 1}$ when $\mu^q = 1$ over any nontrivial commutative ring.
- `PowerSeries.formalSchroederCoeff`, `PowerSeries.formalSchroederConj`,
  `PowerSeries.formalSchroederLin`, `PowerSeries.coeff_formalSchroederConj_of_two_le`,
  `PowerSeries.existsUnique_isFormalSchroederConj`,
  `PowerSeries.existsUnique_isFormalSchroederLin`: explicit recursive series and unique existence
  over fields for non-resonant nonzero multipliers.
-/

@[expose] public section

namespace PowerSeries

section CommRing

variable {K : Type*} [CommRing K]

/-- Normalized formal Schröder conjugacy $H \in K\llbracket X \rrbracket$ of
$F \in K\llbracket X \rrbracket$ with multiplier $\mu \in K$: $H(0) = 0$, $H'(0) = 1$, and
$F(H(X)) = H(\mu X)$. -/
def IsFormalSchroederConj (F : K⟦X⟧) (μ : K) (H : K⟦X⟧) : Prop :=
  constantCoeff H = 0 ∧ coeff 1 H = 1 ∧ F.subst H = H.subst (C μ * X)

/-- Definitional equality expanding `PowerSeries.IsFormalSchroederConj F μ H`. -/
lemma isFormalSchroederConj_def (F : K⟦X⟧) (μ : K) (H : K⟦X⟧) :
    IsFormalSchroederConj F μ H =
      (constantCoeff H = 0 ∧ coeff 1 H = 1 ∧ F.subst H = H.subst (C μ * X)) := rfl

/-- Simp characterization of `PowerSeries.IsFormalSchroederConj F μ H`. -/
@[simp, grind =] lemma isFormalSchroederConj_iff {F : K⟦X⟧} {μ : K} {H : K⟦X⟧} :
    IsFormalSchroederConj F μ H ↔
      constantCoeff H = 0 ∧ coeff 1 H = 1 ∧ F.subst H = H.subst (C μ * X) := Iff.rfl

/-- Normalized formal Schröder linearizer $\Phi \in K\llbracket X \rrbracket$ of
$F \in K\llbracket X \rrbracket$ with multiplier $\mu \in K$: $\Phi(0) = 0$, $\Phi'(0) = 1$, and
$\Phi(F(X)) = \mu \Phi(X)$. -/
def IsFormalSchroederLin (F : K⟦X⟧) (μ : K) (Φ : K⟦X⟧) : Prop :=
  constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧ Φ.subst F = C μ * Φ

/-- Definitional equality expanding `PowerSeries.IsFormalSchroederLin F μ Φ`. -/
lemma isFormalSchroederLin_def (F : K⟦X⟧) (μ : K) (Φ : K⟦X⟧) :
    IsFormalSchroederLin F μ Φ =
      (constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧ Φ.subst F = C μ * Φ) := rfl

/-- Simp characterization of `PowerSeries.IsFormalSchroederLin F μ Φ`. -/
@[simp, grind =] lemma isFormalSchroederLin_iff {F : K⟦X⟧} {μ : K} {Φ : K⟦X⟧} :
    IsFormalSchroederLin F μ Φ ↔
      constantCoeff Φ = 0 ∧ coeff 1 Φ = 1 ∧ Φ.subst F = C μ * Φ := Iff.rfl

private lemma hasSubst_C_mul_X (μ : K) : HasSubst (C μ * X : K⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (by simp)

private lemma subst_C_mul_X_apply {G : K⟦X⟧} (hG : HasSubst G) (μ : K) :
    PowerSeries.subst G (C μ * X) = C μ * G := by
  rw [subst_mul hG, subst_C, ← C_apply, subst_X hG]

private lemma subst_C_mul_X_eq_rescale (μ : K) (G : K⟦X⟧) : G.subst (C μ * X) = rescale μ G := by
  rw [rescale_eq_subst, Algebra.smul_def, algebraMap_eq]

private lemma coeff_one_substInvOfIsUnit_of_eq_one {P : K⟦X⟧} (h1 : coeff 1 P = 1) :
    coeff 1 (P.substInvOfIsUnit (h1.symm ▸ isUnit_one)) = 1 := by
  have hu : IsUnit (coeff 1 P) := h1.symm ▸ isUnit_one
  change coeff 1 (P.substInvOfIsUnit hu) = 1
  rw [coeff_one_substInvOfIsUnit, show hu.unit = 1 from Units.ext h1, inv_one, Units.val_one]

/-- Compositional inversion sends any normalized formal Schröder conjugacy $H$ to a normalized
formal Schröder linearizer when $F(0) = 0$. -/
theorem IsFormalSchroederConj.isFormalSchroederLin_substInvOfIsUnit {F H : K⟦X⟧} {μ : K}
    (hF0 : constantCoeff F = 0) (hH : IsFormalSchroederConj F μ H) :
    IsFormalSchroederLin F μ (H.substInvOfIsUnit (hH.2.1.symm ▸ isUnit_one)) := by
  have hu : IsUnit (coeff 1 H) := hH.2.1.symm ▸ isUnit_one
  have hHs : HasSubst H := .of_constantCoeff_zero' hH.1
  have hsub : PowerSeries.subst H ((H.substInvOfIsUnit hu).subst F) = C μ * X := by
    rw [subst_comp_subst_apply (.of_constantCoeff_zero' hF0) hHs (H.substInvOfIsUnit hu), hH.2.2,
      ← subst_comp_subst_apply hHs (hasSubst_C_mul_X μ) (H.substInvOfIsUnit hu),
      H.subst_substInvOfIsUnit_left hH.1 hu, subst_X (hasSubst_C_mul_X μ)]
  refine ⟨constantCoeff_substInvOfIsUnit H hu, coeff_one_substInvOfIsUnit_of_eq_one hH.2.1, ?_⟩
  rw [(subst_eq_iff_eq_subst_substInvOfIsUnit hH.1 hu).mp hsub,
    subst_C_mul_X_apply (HasSubst.substInvOfIsUnit H hu) μ]

/-- Compositional inversion sends any normalized formal Schröder linearizer $\Phi$ to a normalized
formal Schröder conjugacy when $F(0) = 0$. -/
theorem IsFormalSchroederLin.isFormalSchroederConj_substInvOfIsUnit {F Φ : K⟦X⟧} {μ : K}
    (hF0 : constantCoeff F = 0) (hΦ : IsFormalSchroederLin F μ Φ) :
    IsFormalSchroederConj F μ (Φ.substInvOfIsUnit (hΦ.2.1.symm ▸ isUnit_one)) := by
  have hu : IsUnit (coeff 1 Φ) := hΦ.2.1.symm ▸ isUnit_one
  have hH0 : constantCoeff (Φ.substInvOfIsUnit hu) = 0 := constantCoeff_substInvOfIsUnit Φ hu
  have hHs : HasSubst (Φ.substInvOfIsUnit hu) := HasSubst.substInvOfIsUnit Φ hu
  have hΦs : HasSubst Φ := .of_constantCoeff_zero' hΦ.1
  have hsub : PowerSeries.subst (F.subst (Φ.substInvOfIsUnit hu)) Φ =
      PowerSeries.subst ((Φ.substInvOfIsUnit hu).subst (C μ * X)) Φ := by
    rw [← subst_comp_subst_apply (.of_constantCoeff_zero' hF0) hHs Φ, hΦ.2.2, subst_mul hHs,
      subst_C, ← C_apply, Φ.subst_substInvOfIsUnit_right hΦ.1 hu,
      ← subst_comp_subst_apply hHs (hasSubst_C_mul_X μ) Φ,
      Φ.subst_substInvOfIsUnit_right hΦ.1 hu, subst_X (hasSubst_C_mul_X μ)]
  have hFH0 : constantCoeff (F.subst (Φ.substInvOfIsUnit hu)) = 0 :=
    constantCoeff_subst_eq_zero hH0 F hF0
  have hHμ0 : constantCoeff ((Φ.substInvOfIsUnit hu).subst (C μ * X)) = 0 :=
    constantCoeff_subst_eq_zero (show MvPowerSeries.constantCoeff (C μ * X : K⟦X⟧) = 0 by
      change constantCoeff (C μ * X : K⟦X⟧) = 0; simp) (Φ.substInvOfIsUnit hu) hH0
  refine ⟨hH0, coeff_one_substInvOfIsUnit_of_eq_one hΦ.2.1, ?_⟩
  calc F.subst (Φ.substInvOfIsUnit hu)
    _ = PowerSeries.subst (PowerSeries.subst (F.subst (Φ.substInvOfIsUnit hu)) Φ)
          (Φ.substInvOfIsUnit hu) := by
      rw [← subst_comp_subst_apply hΦs (.of_constantCoeff_zero' hFH0) (Φ.substInvOfIsUnit hu),
        Φ.subst_substInvOfIsUnit_left hΦ.1 hu, subst_X (.of_constantCoeff_zero' hFH0)]
    _ = (Φ.substInvOfIsUnit hu).subst (C μ * X) := by
      rw [hsub, ← subst_comp_subst_apply hΦs (.of_constantCoeff_zero' hHμ0) (Φ.substInvOfIsUnit hu),
        Φ.subst_substInvOfIsUnit_left hΦ.1 hu, subst_X (.of_constantCoeff_zero' hHμ0)]

/-- Existence of a normalized formal Schröder conjugacy is equivalent to existence of a normalized
formal Schröder linearizer whenever $F(0) = 0$. -/
theorem exists_isFormalSchroederConj_iff_exists_isFormalSchroederLin {F : K⟦X⟧} {μ : K}
    (hF0 : constantCoeff F = 0) :
    (∃ H : K⟦X⟧, IsFormalSchroederConj F μ H) ↔ (∃ Φ : K⟦X⟧, IsFormalSchroederLin F μ Φ) :=
  ⟨fun ⟨_, hH⟩ ↦ ⟨_, hH.isFormalSchroederLin_substInvOfIsUnit hF0⟩,
   fun ⟨_, hΦ⟩ ↦ ⟨_, hΦ.isFormalSchroederConj_substInvOfIsUnit hF0⟩⟩

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {G : K⟦X⟧} (hG : constantCoeff G = 0)
    {k n : ℕ} (hk : n < k) : coeff n (G ^ k) = 0 := by
  obtain ⟨Q, rfl⟩ := X_dvd_iff.mpr hG
  rw [mul_pow, coeff_X_pow_mul']
  exact ite_eq_right (not_le_of_gt hk)

private lemma coeff_pow_eq_coeff_trunc_pow {G : K⟦X⟧} (hG : constantCoeff G = 0)
    {k n : ℕ} (hk : 2 ≤ k) :
    coeff n (G ^ k) = coeff n ((∑ m ∈ Finset.Ico 1 n, C (coeff m G) * X ^ m) ^ k) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [coeff_pow_eq_zero_of_constantCoeff_zero hG (by omega),
      coeff_pow_eq_zero_of_constantCoeff_zero (by simp) (by omega)]
  set T : K⟦X⟧ := ∑ m ∈ Finset.Ico 1 n, C (coeff m G) * X ^ m
  obtain ⟨A, hA⟩ : X ^ n ∣ G - T := by
    rw [X_pow_dvd_iff]; intro m hm; rw [map_sub, map_sum]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [coeff_zero_eq_constantCoeff_apply, hG, Finset.sum_eq_zero (fun i hi ↦ ?_), sub_zero]
      have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [coeff_C_mul, coeff_X_pow, hi0.symm]
    · have hmem : m ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, hm⟩
      rw [Finset.sum_eq_single m (fun i _ him ↦ by simp [coeff_C_mul, coeff_X_pow, him.symm])
        (fun hnot ↦ absurd hmem hnot)]
      simp [coeff_C_mul]
  obtain ⟨B, hB⟩ : X ∣ T := by
    rw [X_dvd_iff, map_sum]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
    simp [map_pow, zero_pow hi0]
  have hsub_dvd : X ^ (n + 1) ∣ G ^ k - T ^ k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [← geom_sum₂_mul G T (k' + 2), hA, Finset.sum_mul]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [pow_zero, one_mul, show k' + 2 - 1 - 0 = k' + 1 by omega, hB, mul_pow]
      exact dvd_trans (pow_dvd_pow X (by omega : n + 1 ≤ (k' + 1) + n)) ⟨B ^ (k' + 1) * A, by ring⟩
    · obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hG; rw [hQ, mul_pow]
      exact dvd_trans (pow_dvd_pow X (by omega : n + 1 ≤ i + n))
        ⟨Q ^ i * T ^ (k' + 2 - 1 - i) * A, by ring⟩
  have hc0 : coeff n (G ^ k - T ^ k) = 0 := (X_pow_dvd_iff.mp hsub_dvd) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at hc0

private lemma coeff_subst_eq_linear_add_trunc {F G : K⟦X⟧} (hF0 : constantCoeff F = 0)
    (hG0 : constantCoeff G = 0) {n : ℕ} (hn : 2 ≤ n) :
    coeff n (F.subst G) = coeff 1 F * coeff n G +
      coeff n (∑ k ∈ Finset.Icc 2 n,
        C (coeff k F) * (∑ m ∈ Finset.Ico 1 n, C (coeff m G) * X ^ m) ^ k) := by
  rw [coeff_subst' (.of_constantCoeff_zero' hG0) F n]
  have hsupp : Function.support (fun d ↦ coeff d F • coeff n (G ^ d)) ⊆ ↑(Finset.Icc 1 n) := by
    intro d hd; simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨by by_contra hd0; obtain rfl : d = 0 := by omega
              rw [coeff_zero_eq_constantCoeff_apply, hF0, zero_mul] at hd; exact hd rfl,
      by by_contra hdn
         rw [coeff_pow_eq_zero_of_constantCoeff_zero hG0 (by omega), mul_zero] at hd; exact hd rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  simp only [pow_one, smul_eq_mul, map_sum, coeff_C_mul]
  exact congr_arg _ (Finset.sum_congr rfl fun k hk ↦ by
    rw [coeff_pow_eq_coeff_trunc_pow hG0 (Finset.mem_Icc.mp hk).1])

/-- Resonant obstruction to formal Schröder conjugacy: if $\mu^q = 1$ over a nontrivial commutative
ring $K$, then $\mu X + X^{q + 1}$ admits no normalized formal Schröder conjugacy $H$. -/
theorem not_exists_isFormalSchroederConj_resonant [Nontrivial K] {μ : K} {q : ℕ}
    (hμq : μ ^ q = 1) : ¬ ∃ H : K⟦X⟧, IsFormalSchroederConj (C μ * X + X ^ (q + 1)) μ H := by
  rintro ⟨H, hH0, hH1, heq⟩
  have hHs : HasSubst H := .of_constantCoeff_zero' hH0
  rw [subst_add hHs, subst_C_mul_X_apply hHs μ, subst_pow hHs, subst_X hHs,
    subst_C_mul_X_eq_rescale μ H] at heq
  obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr hH0
  have hQ0 : constantCoeff Q = 1 := by
    have h1 := congr_arg (coeff 1) hQ
    rwa [hH1, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, eq_comm] at h1
  have hpow : coeff (q + 1) (H ^ (q + 1)) = 1 := by
    rw [hQ, mul_pow, coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_pow, hQ0, one_pow]
  have hc := congr_arg (coeff (q + 1)) heq
  rw [map_add, coeff_C_mul, hpow, coeff_rescale, pow_add, hμq, one_mul, pow_one] at hc
  exact one_ne_zero (add_left_cancel (hc.trans (add_zero _).symm))

/-- Resonant obstruction to formal Schröder linearization: if $\mu^q = 1$ over a nontrivial
commutative ring $K$, then $\mu X + X^{q + 1}$ admits no normalized formal Schröder linearizer. -/
theorem not_exists_isFormalSchroederLin_resonant [Nontrivial K] {μ : K} {q : ℕ}
    (hμq : μ ^ q = 1) : ¬ ∃ Φ : K⟦X⟧, IsFormalSchroederLin (C μ * X + X ^ (q + 1)) μ Φ :=
  fun ⟨_, hΦ⟩ ↦ not_exists_isFormalSchroederConj_resonant hμq
    ⟨_, IsFormalSchroederLin.isFormalSchroederConj_substInvOfIsUnit
      (by simp [zero_pow (Nat.succ_ne_zero q)]) hΦ⟩

/-- Positive witness for `PowerSeries.IsFormalSchroederConj`: `X` is a normalized formal Schröder
conjugacy for the linear power series $\mu X$ over any commutative ring $K$. -/
theorem isFormalSchroederConj_C_mul_X_X (μ : K) : IsFormalSchroederConj (C μ * X) μ X := by
  refine ⟨constantCoeff_X, coeff_one_X, ?_⟩
  rw [subst_C_mul_X_apply (.of_constantCoeff_zero' constantCoeff_X), subst_X (hasSubst_C_mul_X μ)]

/-- Positive witness for `PowerSeries.IsFormalSchroederLin`: `X` is a normalized formal Schröder
linearizer for the linear power series $\mu X$ over any commutative ring $K$. -/
theorem isFormalSchroederLin_C_mul_X_X (μ : K) : IsFormalSchroederLin (C μ * X) μ X :=
  ⟨constantCoeff_X, coeff_one_X, subst_X (hasSubst_C_mul_X μ)⟩

/-- Direct negative witness for `PowerSeries.IsFormalSchroederConj`: when $\mu^q = 1$ over a
nontrivial commutative ring $K$, no series $H \in K\llbracket X \rrbracket$ satisfies
`IsFormalSchroederConj (C μ * X + X ^ (q + 1)) μ H`. -/
theorem not_isFormalSchroederConj_resonant [Nontrivial K] {μ : K} {q : ℕ}
    (hμq : μ ^ q = 1) (H : K⟦X⟧) : ¬ IsFormalSchroederConj (C μ * X + X ^ (q + 1)) μ H :=
  fun hH ↦ not_exists_isFormalSchroederConj_resonant hμq ⟨H, hH⟩

/-- Direct negative witness for `PowerSeries.IsFormalSchroederLin`: when $\mu^q = 1$ over a
nontrivial commutative ring $K$, no series $\Phi \in K\llbracket X \rrbracket$ satisfies
`IsFormalSchroederLin (C μ * X + X ^ (q + 1)) μ Φ`. -/
theorem not_isFormalSchroederLin_resonant [Nontrivial K] {μ : K} {q : ℕ}
    (hμq : μ ^ q = 1) (Φ : K⟦X⟧) : ¬ IsFormalSchroederLin (C μ * X + X ^ (q + 1)) μ Φ :=
  fun hΦ ↦ not_exists_isFormalSchroederLin_resonant hμq ⟨Φ, hΦ⟩

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Recursive coefficient sequence of the normalized formal Schröder conjugacy series
$H \in K\llbracket X \rrbracket$ associated to $F \in K\llbracket X \rrbracket$ and $\mu \in K$. -/
noncomputable def formalSchroederCoeff (F : K⟦X⟧) (μ : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      let trunc : K⟦X⟧ :=
        ∑ i : Fin (n + 2), if i.1 = 0 then 0 else C (formalSchroederCoeff F μ i.1) * X ^ i.1
      (μ ^ (n + 2) - μ)⁻¹ * coeff (n + 2) (∑ k ∈ Finset.Icc 2 (n + 2), C (coeff k F) * trunc ^ k)

/-- Canonical normalized formal Schröder conjugacy series $H \in K\llbracket X \rrbracket$
associated to $F \in K\llbracket X \rrbracket$ and multiplier $\mu \in K$. -/
noncomputable def formalSchroederConj (F : K⟦X⟧) (μ : K) : K⟦X⟧ :=
  PowerSeries.mk (formalSchroederCoeff F μ)

/-- Definitional equality expanding `PowerSeries.formalSchroederConj F μ`. -/
lemma formalSchroederConj_def (F : K⟦X⟧) (μ : K) :
    formalSchroederConj F μ = PowerSeries.mk (formalSchroederCoeff F μ) := rfl

/-- The degree-$0$ coefficient of `PowerSeries.formalSchroederConj F μ` is $0$. -/
@[simp, grind =] lemma coeff_formalSchroederConj_zero (F : K⟦X⟧) (μ : K) :
    coeff 0 (formalSchroederConj F μ) = 0 := by simp [formalSchroederConj, formalSchroederCoeff]

/-- The constant coefficient of `PowerSeries.formalSchroederConj F μ` is $0$. -/
@[simp, grind =] lemma constantCoeff_formalSchroederConj (F : K⟦X⟧) (μ : K) :
    constantCoeff (formalSchroederConj F μ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalSchroederConj_zero]

/-- The degree-$1$ coefficient of `PowerSeries.formalSchroederConj F μ` is $1$. -/
@[simp, grind =] lemma coeff_formalSchroederConj_one (F : K⟦X⟧) (μ : K) :
    coeff 1 (formalSchroederConj F μ) = 1 := by simp [formalSchroederConj, formalSchroederCoeff]

/-- Degree-$n$ ($n \ge 2$) recursive formula for `PowerSeries.formalSchroederConj`. -/
theorem coeff_formalSchroederConj_of_two_le (F : K⟦X⟧) (μ : K) {n : ℕ} (hn : 2 ≤ n) :
    coeff n (formalSchroederConj F μ) = (μ ^ n - μ)⁻¹ *
      coeff n (∑ k ∈ Finset.Icc 2 n,
        C (coeff k F) *
          (∑ m ∈ Finset.Ico 1 n, C (coeff m (formalSchroederConj F μ)) * X ^ m) ^ k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [formalSchroederConj, coeff_mk]; conv_lhs => rw [formalSchroederCoeff]
  rw [Fin.sum_univ_eq_sum_range
    (fun m ↦ if m = 0 then (0 : K⟦X⟧) else C (formalSchroederCoeff F μ m) * X ^ m) (r + 2),
    Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ r + 2),
    show ∑ m ∈ Finset.Ico 0 1,
      (if m = 0 then (0 : K⟦X⟧) else C (formalSchroederCoeff F μ m) * X ^ m) = 0 by simp, zero_add]
  have hsum : (∑ m ∈ Finset.Ico 1 (r + 2),
      if m = 0 then (0 : K⟦X⟧) else C (formalSchroederCoeff F μ m) * X ^ m) =
      ∑ m ∈ Finset.Ico 1 (r + 2), C (formalSchroederCoeff F μ m) * X ^ m :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
      simp [hm0]
  rw [hsum]

private lemma pow_sub_self_ne_zero {μ : K} (hμ0 : μ ≠ 0) (hμ : ∀ m : ℕ, 1 ≤ m → μ ^ m ≠ 1)
    {n : ℕ} (hn : 2 ≤ n) : μ ^ n - μ ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show μ ^ (k + 2) - μ = μ * (μ ^ (k + 1) - 1) by ring]
  exact mul_ne_zero hμ0 (sub_ne_zero.mpr (hμ (k + 1) (by omega)))

/-- When $F(0) = 0$, $F'(0) = \mu \ne 0$, and $\mu^m \ne 1$ ($m \ge 1$),
`PowerSeries.formalSchroederConj` satisfies `PowerSeries.IsFormalSchroederConj`. -/
theorem isFormalSchroederConj_formalSchroederConj {F : K⟦X⟧} {μ : K}
    (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = μ) (hμ0 : μ ≠ 0)
    (hμ : ∀ m : ℕ, 1 ≤ m → μ ^ m ≠ 1) :
    IsFormalSchroederConj F μ (formalSchroederConj F μ) := by
  refine ⟨constantCoeff_formalSchroederConj F μ, coeff_formalSchroederConj_one F μ, ?_⟩
  rw [subst_C_mul_X_eq_rescale]; ext n
  rcases n with _ | _ | r
  · have hc0 : constantCoeff (F.subst (formalSchroederConj F μ)) = 0 :=
      constantCoeff_subst_eq_zero (constantCoeff_formalSchroederConj F μ) F hF0
    rw [coeff_zero_eq_constantCoeff_apply, hc0, coeff_rescale, pow_zero, one_mul,
      coeff_formalSchroederConj_zero]
  · rw [coeff_subst' (.of_constantCoeff_zero' (constantCoeff_formalSchroederConj F μ)) F 1]
    have hsupp : Function.support
        (fun d ↦ coeff d F • coeff 1 ((formalSchroederConj F μ) ^ d)) ⊆ ({1} : Finset ℕ) := by
      intro d hd; simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
      rw [Finset.mem_coe, Finset.mem_singleton]; by_contra hd1
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [coeff_zero_eq_constantCoeff_apply, hF0, zero_mul] at hd; exact hd rfl
      · rw [coeff_pow_eq_zero_of_constantCoeff_zero (constantCoeff_formalSchroederConj F μ)
          (by omega : 1 < d), mul_zero] at hd; exact hd rfl
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, pow_one, smul_eq_mul,
      hF1, coeff_formalSchroederConj_one, coeff_rescale, zero_add, pow_one,
      coeff_formalSchroederConj_one]
  · have hn : 2 ≤ r + 2 := by omega
    change coeff (r + 2) (F.subst (formalSchroederConj F μ)) =
      coeff (r + 2) (rescale μ (formalSchroederConj F μ))
    rw [coeff_subst_eq_linear_add_trunc hF0 (constantCoeff_formalSchroederConj F μ) hn, hF1,
      coeff_rescale]
    have hmul : (μ ^ (r + 2) - μ) * coeff (r + 2) (formalSchroederConj F μ) =
        coeff (r + 2) (∑ k ∈ Finset.Icc 2 (r + 2),
          C (coeff k F) *
            (∑ m ∈ Finset.Ico 1 (r + 2), C (coeff m (formalSchroederConj F μ)) * X ^ m) ^ k) := by
      rw [coeff_formalSchroederConj_of_two_le F μ hn,
        mul_inv_cancel_left₀ (pow_sub_self_ne_zero hμ0 hμ hn)]
    rw [← hmul]; ring

/-- Any normalized formal Schröder conjugacy of $F$ with non-resonant nonzero multiplier $\mu$
equals `PowerSeries.formalSchroederConj`. -/
theorem eq_formalSchroederConj_of_isFormalSchroederConj {F H : K⟦X⟧} {μ : K}
    (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = μ) (hμ0 : μ ≠ 0)
    (hμ : ∀ m : ℕ, 1 ≤ m → μ ^ m ≠ 1) (hH : IsFormalSchroederConj F μ H) :
    H = formalSchroederConj F μ := by
  ext n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | r
    · rw [coeff_zero_eq_constantCoeff_apply, hH.1, coeff_formalSchroederConj_zero]
    · rw [zero_add, hH.2.1, coeff_formalSchroederConj_one]
    · have hn : 2 ≤ r + 2 := by omega
      change coeff (r + 2) H = coeff (r + 2) (formalSchroederConj F μ)
      have heq := congr_arg (coeff (r + 2)) hH.2.2
      rw [subst_C_mul_X_eq_rescale, coeff_rescale,
        coeff_subst_eq_linear_add_trunc hF0 hH.1 hn, hF1] at heq
      have hsub : (μ ^ (r + 2) - μ) * coeff (r + 2) H =
          coeff (r + 2) (∑ k ∈ Finset.Icc 2 (r + 2),
            C (coeff k F) * (∑ m ∈ Finset.Ico 1 (r + 2), C (coeff m H) * X ^ m) ^ k) := by
        rw [sub_mul, ← heq, add_sub_cancel_left]
      have htrunc : (∑ m ∈ Finset.Ico 1 (r + 2), C (coeff m H) * X ^ m) =
          ∑ m ∈ Finset.Ico 1 (r + 2), C (coeff m (formalSchroederConj F μ)) * X ^ m :=
        Finset.sum_congr rfl fun m hm ↦ by rw [ih m (Finset.mem_Ico.mp hm).2]
      rw [coeff_formalSchroederConj_of_two_le F μ hn, ← htrunc, ← hsub,
        inv_mul_cancel_left₀ (pow_sub_self_ne_zero hμ0 hμ hn)]

/-- Unique existence of the normalized formal Schröder conjugacy $F(H(X)) = H(\mu X)$ over any field
when $F(0) = 0$, $F'(0) = \mu \ne 0$, and $\mu^m \ne 1$ ($m \ge 1$). -/
theorem existsUnique_isFormalSchroederConj {F : K⟦X⟧} {μ : K}
    (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = μ) (hμ0 : μ ≠ 0)
    (hμ : ∀ m : ℕ, 1 ≤ m → μ ^ m ≠ 1) : ∃! H : K⟦X⟧, IsFormalSchroederConj F μ H :=
  ⟨formalSchroederConj F μ, isFormalSchroederConj_formalSchroederConj hF0 hF1 hμ0 hμ,
    fun _ hH ↦ eq_formalSchroederConj_of_isFormalSchroederConj hF0 hF1 hμ0 hμ hH⟩

/-- Canonical normalized formal Schröder linearizer $\Phi \in K\llbracket X \rrbracket$, defined as
the compositional inverse of `PowerSeries.formalSchroederConj`. -/
noncomputable def formalSchroederLin (F : K⟦X⟧) (μ : K) : K⟦X⟧ :=
  (formalSchroederConj F μ).substInvOfIsUnit
    ((coeff_formalSchroederConj_one F μ).symm ▸ isUnit_one)

/-- Definitional equality expanding `PowerSeries.formalSchroederLin F μ`. -/
lemma formalSchroederLin_def (F : K⟦X⟧) (μ : K) :
    formalSchroederLin F μ = (formalSchroederConj F μ).substInvOfIsUnit
      ((coeff_formalSchroederConj_one F μ).symm ▸ isUnit_one) := rfl

/-- The constant coefficient of `PowerSeries.formalSchroederLin F μ` is $0$. -/
@[simp, grind =] lemma constantCoeff_formalSchroederLin (F : K⟦X⟧) (μ : K) :
    constantCoeff (formalSchroederLin F μ) = 0 := constantCoeff_substInvOfIsUnit _ _

/-- The degree-$0$ coefficient of `PowerSeries.formalSchroederLin F μ` is $0$. -/
@[simp, grind =] lemma coeff_formalSchroederLin_zero (F : K⟦X⟧) (μ : K) :
    coeff 0 (formalSchroederLin F μ) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_formalSchroederLin]

/-- The degree-$1$ coefficient of `PowerSeries.formalSchroederLin F μ` is $1$. -/
@[simp, grind =] lemma coeff_formalSchroederLin_one (F : K⟦X⟧) (μ : K) :
    coeff 1 (formalSchroederLin F μ) = 1 :=
  coeff_one_substInvOfIsUnit_of_eq_one (coeff_formalSchroederConj_one F μ)

/-- When $F(0) = 0$, $F'(0) = \mu \ne 0$, and $\mu^m \ne 1$ ($m \ge 1$),
`PowerSeries.formalSchroederLin` satisfies `PowerSeries.IsFormalSchroederLin`. -/
theorem isFormalSchroederLin_formalSchroederLin {F : K⟦X⟧} {μ : K}
    (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = μ) (hμ0 : μ ≠ 0)
    (hμ : ∀ m : ℕ, 1 ≤ m → μ ^ m ≠ 1) : IsFormalSchroederLin F μ (formalSchroederLin F μ) :=
  IsFormalSchroederConj.isFormalSchroederLin_substInvOfIsUnit hF0
    (isFormalSchroederConj_formalSchroederConj hF0 hF1 hμ0 hμ)

/-- Unique existence of the normalized formal Schröder linearizer $\Phi(F(X)) = \mu \Phi(X)$ over
any field when $F(0) = 0$, $F'(0) = \mu \ne 0$, and $\mu^m \ne 1$ ($m \ge 1$). -/
theorem existsUnique_isFormalSchroederLin {F : K⟦X⟧} {μ : K}
    (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = μ) (hμ0 : μ ≠ 0)
    (hμ : ∀ m : ℕ, 1 ≤ m → μ ^ m ≠ 1) : ∃! Φ : K⟦X⟧, IsFormalSchroederLin F μ Φ := by
  refine ⟨formalSchroederLin F μ, isFormalSchroederLin_formalSchroederLin hF0 hF1 hμ0 hμ,
    fun Φ hΦ ↦ ?_⟩
  have huΦ : IsUnit (coeff 1 Φ) := hΦ.2.1.symm ▸ isUnit_one
  have hH_eq : Φ.substInvOfIsUnit huΦ = formalSchroederConj F μ :=
    eq_formalSchroederConj_of_isFormalSchroederConj hF0 hF1 hμ0 hμ
      (IsFormalSchroederLin.isFormalSchroederConj_substInvOfIsUnit hF0 hΦ)
  exact (formalSchroederConj F μ).eq_substInvOfIsUnit_of_subst_eq_X
    (constantCoeff_formalSchroederConj F μ)
    ((coeff_formalSchroederConj_one F μ).symm ▸ isUnit_one)
    (.of_constantCoeff_zero' hΦ.1) (hH_eq ▸ Φ.subst_substInvOfIsUnit_left hΦ.1 huΦ)

end Field

end PowerSeries
