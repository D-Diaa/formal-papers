/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Nonarchimedean.LinearOrbit
public import PaperLib.Dynamics.Nonarchimedean.SmallDivisor

import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Parametric Formal and Ultrametric Analytic Linearization along a Fixed Subvariety

This module develops formal and ultrametric analytic
linearization of power series maps along a positive-dimensional smooth fixed subvariety
$F = \{X_r = \dots = X_{n-1} = 0\}$ where the tangential eigenvalues satisfy $\lambda_i = 1$
($i < r$) and the normal eigenvalues are transversely non-resonant
(`Dynamics.IsTransverselyNonResonant`).

## Main declarations

- `Dynamics.isTransverselyNonResonant_of_normal`: reduces full transverse non-resonance (all
  $j < n$) to normal-index transverse non-resonance ($r \le j$).
- `Dynamics.parametricFormalLinearizerTrunc`, `Dynamics.parametricFormalLinearizer`: canonical
  normalized parametric formal linearizer along an $r$-dimensional fixed subvariety.
- `Dynamics.coeff_parametricFormalLinearizer_of_transverseDegree_lt_two`,
  `Dynamics.coeff_parametricFormalLinearizer_of_two_le_transverseDegree`: definitional recursion
  equations for the parametric formal linearizer.
- `Dynamics.existsUnique_parametricFormalLinearizer`,
  `Dynamics.existsUnique_parametricFormalLinearizer_of_normal`: existence and uniqueness of the
  normalized parametric formal linearizer over any field $K$.
- `Dynamics.norm_coeff_parametricFormalLinearizer_le_of_ultrametric`: unconditional ultrametric
  geometric coefficient bound $\|\mathrm{coeff}_d(h_j)\| \le R^{\deg(d) - 1}$ whenever the
  transverse resonance denominators admit a uniform lower bound $c > 0$.
- `Dynamics.summable_eval_parametricFormalLinearizer_of_ultrametric`: unconditional open-polydisc
  analytic convergence of the parametric formal linearizer over any complete ultrametric field $K$.
-/

@[expose] public section

open scoped BigOperators

namespace Dynamics

section NormalReduction

/-- **Normal-Index Transverse Non-Resonance Equivalence**: along an $r$-dimensional fixed
subvariety ($\lambda_i = 1$ for $i < r$), non-resonance for normal indices $j \ge r$
($\prod_{i \ge r} \lambda_i^{m_i} \ne \lambda_j$ for $|m|_\perp \ge 2$) automatically implies
full transverse non-resonance `Dynamics.IsTransverselyNonResonant r eig` (including $j < r$, where
$\lambda_j = 1$). -/
theorem isTransverselyNonResonant_of_normal {R : Type*} [CommRing R] {n r : ℕ}
    {eig : Fin n → R} (hfix : IsFixedSubvarietyEigenvalues r eig)
    (hnorm : ∀ m : Fin n → ℕ, 2 ≤ transverseDegree r m → ∀ j : Fin n, r ≤ j.1 →
      transverseMonomial r eig m ≠ eig j) :
    IsTransverselyNonResonant r eig := by
  refine ⟨hfix, fun m hm j ↦ sub_ne_zero.mpr ?_⟩
  by_cases hj : r ≤ j.1
  · exact hnorm m hm j hj
  · rw [hfix j (not_le.mp hj)]
    intro h1
    have hex : ∃ k : Fin n, r ≤ k.1 ∧ 0 < m k := by
      by_contra! h0
      have hsum : transverseDegree r m = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Nat.eq_zero_of_le_zero (h0 k (Finset.mem_filter.mp hk).2)
      omega
    obtain ⟨k, hk, _⟩ := hex
    let m' : Fin n → ℕ := fun i ↦ m i + if i = k then 1 else 0
    have hm'_deg : 2 ≤ transverseDegree r m' := by
      have hle : transverseDegree r m ≤ transverseDegree r m' :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_add_right _ _
      omega
    have hm'_mon : transverseMonomial r eig m' = eig k := by
      classical
      have hk_mem : k ∈ Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1) := by simp [hk]
      rw [transverseMonomial_def, ← Finset.mul_prod_erase _ _ hk_mem]
      have hrest : (∏ i ∈ (Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1)).erase k,
          eig i ^ m' i) =
          ∏ i ∈ (Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1)).erase k, eig i ^ m i :=
        Finset.prod_congr rfl fun i hi ↦ by simp [m', Finset.ne_of_mem_erase hi]
      rw [hrest, show m' k = m k + 1 by simp [m'], pow_succ, mul_comm (eig k ^ m k), mul_assoc,
        Finset.mul_prod_erase _ (fun i ↦ eig i ^ m i) hk_mem, ← transverseMonomial_def, h1, mul_one]
    exact hnorm m' hm'_deg k hk hm'_mon

end NormalReduction

section ParametricRecursion

variable {R : Type*} [CommRing R] {n : ℕ}

private lemma transverseDegree_add (r : ℕ) (m₁ m₂ : Fin n → ℕ) :
    transverseDegree r (m₁ + m₂) = transverseDegree r m₁ + transverseDegree r m₂ := by
  simp [transverseDegree_def, Finset.sum_add_distrib]

private lemma transverseDegree_le_degree (r : ℕ) (d : Fin n →₀ ℕ) :
    transverseDegree r (fun i ↦ d i) ≤ d.degree := by
  rw [transverseDegree_def, ← multiIndexDegree_finsupp_eq_degree, multiIndexDegree_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma coeff_mul_eq_zero_of_transverseDegree_lt (r : ℕ) {p q : ℕ}
    {a b : MvPowerSeries (Fin n) R}
    (ha : ∀ d : Fin n →₀ ℕ, transverseDegree r (fun i ↦ d i) < p → MvPowerSeries.coeff d a = 0)
    (hb : ∀ d : Fin n →₀ ℕ, transverseDegree r (fun i ↦ d i) < q → MvPowerSeries.coeff d b = 0)
    {d : Fin n →₀ ℕ} (hd : transverseDegree r (fun i ↦ d i) < p + q) :
    MvPowerSeries.coeff d (a * b) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have htd : transverseDegree r (fun i ↦ x.1 i) + transverseDegree r (fun i ↦ x.2 i) =
      transverseDegree r (fun i ↦ d i) := by
    rw [← transverseDegree_add]; congr 1; ext i
    exact congrFun (congrArg DFunLike.coe (Finset.mem_antidiagonal.mp hx)) i
  by_cases h1 : transverseDegree r (fun i ↦ x.1 i) < p
  · rw [ha x.1 h1, zero_mul]
  · rw [hb x.2 (by omega), mul_zero]

private lemma coeff_pow_eq_zero_of_transverseDegree_lt (r : ℕ) {p : ℕ}
    {a : MvPowerSeries (Fin n) R}
    (ha : ∀ d : Fin n →₀ ℕ, transverseDegree r (fun i ↦ d i) < p → MvPowerSeries.coeff d a = 0)
    (k : ℕ) {d : Fin n →₀ ℕ} (hd : transverseDegree r (fun i ↦ d i) < k * p) :
    MvPowerSeries.coeff d (a ^ k) = 0 := by
  induction k generalizing d with
  | zero => simp at hd
  | succ k ih =>
    rw [pow_succ]; exact coeff_mul_eq_zero_of_transverseDegree_lt r (fun _ h ↦ ih h) ha
      (by rwa [Nat.succ_mul] at hd)

private lemma coeff_prod_pow_eq_zero_of_transverseDegree_lt (r : ℕ)
    {h : Fin n → MvPowerSeries (Fin n) R}
    (hh : ∀ k : Fin n, r ≤ k.1 → ∀ c : Fin n →₀ ℕ,
      transverseDegree r (fun i ↦ c i) < 1 → MvPowerSeries.coeff c (h k) = 0)
    (s : Finset (Fin n)) (e : Fin n →₀ ℕ) {d : Fin n →₀ ℕ}
    (hd : transverseDegree r (fun i ↦ d i) < ∑ k ∈ s.filter (fun k : Fin n ↦ r ≤ k.1), e k) :
    MvPowerSeries.coeff d (∏ k ∈ s, h k ^ e k) = 0 := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simp at hd
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]; rw [Finset.filter_insert] at hd
    by_cases har : r ≤ a.1
    · rw [ite_eq_left har, Finset.sum_insert (fun hm ↦ ha (Finset.mem_filter.mp hm).1)] at hd
      exact coeff_mul_eq_zero_of_transverseDegree_lt r (p := e a)
        (q := ∑ k ∈ s.filter (fun k : Fin n ↦ r ≤ k.1), e k)
        (fun c hc ↦ coeff_pow_eq_zero_of_transverseDegree_lt r (hh a har) (e a)
          (by simpa using hc)) (fun _ hc ↦ ih hc) hd
    · rw [ite_eq_right har] at hd
      exact coeff_mul_eq_zero_of_transverseDegree_lt r (p := 0)
        (q := ∑ k ∈ s.filter (fun k : Fin n ↦ r ≤ k.1), e k)
        (fun _ hc ↦ absurd hc (Nat.not_lt_zero _)) (fun _ hc ↦ ih hc) (by simpa using hd)

private lemma coeff_subst_eq_zero_of_transverseDegree_lt_two (r : ℕ)
    {g : MvPowerSeries (Fin n) R}
    (hg : ∀ e : Fin n →₀ ℕ, transverseDegree r (fun i ↦ e i) < 2 → MvPowerSeries.coeff e g = 0)
    {h : Fin n → MvPowerSeries (Fin n) R}
    (hh0 : ∀ i, MvPowerSeries.constantCoeff (h i) = 0)
    (hh_tr : ∀ k : Fin n, r ≤ k.1 → ∀ c : Fin n →₀ ℕ,
      transverseDegree r (fun i ↦ c i) < 1 → MvPowerSeries.coeff c (h k) = 0)
    {d : Fin n →₀ ℕ} (hd : transverseDegree r (fun i ↦ d i) < 2) :
    MvPowerSeries.coeff d (MvPowerSeries.subst h g) = 0 := by
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hh0)]
  refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
  by_cases he : transverseDegree r (fun i ↦ e i) < 2
  · rw [hg e he, zero_smul]
  · rw [Finsupp.prod_fintype e (fun i k ↦ h i ^ k) (fun _ ↦ pow_zero _),
      coeff_prod_pow_eq_zero_of_transverseDegree_lt r hh_tr Finset.univ e
        (by change transverseDegree r (fun i ↦ d i) < transverseDegree r (fun i ↦ e i); omega),
      smul_zero]

/-- Degree-$(k+1)$ truncation of the normalized parametric formal linearizer along an
$r$-dimensional fixed subvariety. -/
noncomputable def parametricFormalLinearizerTrunc (r : ℕ) (eig : Fin n → R)
    (f : Fin n → MvPowerSeries (Fin n) R) : ℕ → Fin n → MvPowerSeries (Fin n) R
  | 0 => MvPowerSeries.X
  | k + 1 => fun j d ↦ by
      classical
      exact if d.degree = k + 2 then
        if 2 ≤ transverseDegree r (fun i ↦ d i) then
          if hu : IsUnit (resonanceDenom eig (fun i ↦ d i) j) then
            formalLinearizerStep hu.unit (MvPowerSeries.coeff d
              (MvPowerSeries.subst (parametricFormalLinearizerTrunc r eig f k)
                (nonlinearPart eig f j)))
          else 0
        else 0
      else MvPowerSeries.coeff d (parametricFormalLinearizerTrunc r eig f k j)

/-- The canonical normalized parametric formal linearizer along an $r$-dimensional fixed subvariety
$F = \{X_r = \dots = X_{n-1} = 0\}$. -/
noncomputable def parametricFormalLinearizer (r : ℕ) (eig : Fin n → R)
    (f : Fin n → MvPowerSeries (Fin n) R) (j : Fin n) : MvPowerSeries (Fin n) R :=
  fun d ↦
    if d.degree < 2 then MvPowerSeries.coeff d (MvPowerSeries.X j)
    else MvPowerSeries.coeff d (parametricFormalLinearizerTrunc r eig f (d.degree - 1) j)

/-- Definitional characterization of `Dynamics.parametricFormalLinearizer` on multi-indices
with $|d|_\perp < 2$. -/
@[simp, grind =]
lemma coeff_parametricFormalLinearizer_of_transverseDegree_lt_two (r : ℕ) (eig : Fin n → R)
    (f : Fin n → MvPowerSeries (Fin n) R) (j : Fin n) {d : Fin n →₀ ℕ}
    (htd : transverseDegree r (fun i ↦ d i) < 2) :
    MvPowerSeries.coeff d (parametricFormalLinearizer r eig f j) =
      MvPowerSeries.coeff d (MvPowerSeries.X j) := by
  classical
  change (if d.degree < 2 then MvPowerSeries.coeff d (MvPowerSeries.X j)
    else MvPowerSeries.coeff d (parametricFormalLinearizerTrunc r eig f (d.degree - 1) j)) = _
  split_ifs with hd2
  · rfl
  · have hd_ge : 2 ≤ d.degree := not_lt.mp hd2
    rw [show d.degree - 1 = (d.degree - 2) + 1 by omega]
    change (if d.degree = (d.degree - 2) + 2 then
        if 2 ≤ transverseDegree r (fun i ↦ d i) then _ else 0
      else _) = MvPowerSeries.coeff d (MvPowerSeries.X j)
    rw [ite_eq_left (by omega), ite_eq_right (not_le.mpr htd)]
    have hne : d ≠ Finsupp.single j 1 := fun h ↦ by rw [h, Finsupp.degree_single] at hd_ge; omega
    simp [MvPowerSeries.coeff_X, hne]

/-- The canonical parametric formal linearizer is always tangent to the identity. -/
instance instIsTangentToIdentity_parametricFormalLinearizer (r : ℕ) (eig : Fin n → R)
    (f : Fin n → MvPowerSeries (Fin n) R) :
    IsTangentToIdentity (parametricFormalLinearizer r eig f) :=
  ⟨fun j d hd ↦ coeff_parametricFormalLinearizer_of_transverseDegree_lt_two r eig f j
    (lt_of_le_of_lt (transverseDegree_le_degree r d) hd)⟩

private lemma coeff_parametricTrunc_eq_of_le (r : ℕ) (eig : Fin n → R)
    (f : Fin n → MvPowerSeries (Fin n) R) (k : ℕ) (j : Fin n) (d : Fin n →₀ ℕ)
    (hd : d.degree ≤ k + 1) :
    MvPowerSeries.coeff d (parametricFormalLinearizerTrunc r eig f k j) =
      MvPowerSeries.coeff d (parametricFormalLinearizer r eig f j) := by
  induction k with
  | zero =>
    change MvPowerSeries.coeff d (MvPowerSeries.X j) =
      if d.degree < 2 then MvPowerSeries.coeff d (MvPowerSeries.X j) else _
    rw [ite_eq_left (by omega : d.degree < 2)]
  | succ k ih =>
    by_cases heq : d.degree = k + 2
    · change MvPowerSeries.coeff d (parametricFormalLinearizerTrunc r eig f (k + 1) j) =
        if d.degree < 2 then MvPowerSeries.coeff d (MvPowerSeries.X j)
        else MvPowerSeries.coeff d (parametricFormalLinearizerTrunc r eig f (d.degree - 1) j)
      rw [ite_eq_right (by omega : ¬ d.degree < 2), show d.degree - 1 = k + 1 by omega]
    · change (if d.degree = k + 2 then _ else
          MvPowerSeries.coeff d (parametricFormalLinearizerTrunc r eig f k j)) = _
      rw [ite_eq_right heq]; exact ih (by omega)

private lemma coeff_X_eq_zero_of_transverseDegree_lt_one (r : ℕ) {k : Fin n} (hk : r ≤ k.1)
    {c : Fin n →₀ ℕ} (hc : transverseDegree r (fun i ↦ c i) < 1) :
    MvPowerSeries.coeff c (MvPowerSeries.X k : MvPowerSeries (Fin n) R) = 0 := by
  classical
  rw [MvPowerSeries.coeff_X]
  have hne : c ≠ Finsupp.single k 1 := fun h ↦ by
    subst h
    have h1 : 1 ≤ transverseDegree r (fun i ↦ Finsupp.single k 1 i) := by
      rw [transverseDegree_def]
      exact (by simp : 1 ≤ Finsupp.single k 1 k).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp [hk]))
    omega
  simp [hne]

/-- Explicit recursive formula for `parametricFormalLinearizer` at multi-indices with
$2 \le |d|_\perp$ whenever the resonance denominator is a unit. -/
lemma coeff_parametricFormalLinearizer_of_two_le_transverseDegree {r : ℕ} {eig : Fin n → R}
    {f : Fin n → MvPowerSeries (Fin n) R}
    (hf_diag : ∀ (j : Fin n) (d : Fin n →₀ ℕ), d.degree < 2 →
      MvPowerSeries.coeff d (nonlinearPart eig f j) = 0)
    (j : Fin n) {d : Fin n →₀ ℕ} (htd : 2 ≤ transverseDegree r (fun i ↦ d i))
    (u : Rˣ) (hu_eq : (u : R) = resonanceDenom eig (fun i ↦ d i) j) :
    MvPowerSeries.coeff d (parametricFormalLinearizer r eig f j) =
      formalLinearizerStep u
        (MvPowerSeries.coeff d
          (MvPowerSeries.subst (parametricFormalLinearizer r eig f) (nonlinearPart eig f j))) := by
  have hd2 : 2 ≤ d.degree := htd.trans (transverseDegree_le_degree r d)
  have hu : IsUnit (resonanceDenom eig (fun i ↦ d i) j) := ⟨u, hu_eq⟩
  have hunit_eq : hu.unit = u := Units.ext ((IsUnit.unit_spec hu).trans hu_eq.symm)
  have htrunc0 : ∀ i, MvPowerSeries.constantCoeff
      (parametricFormalLinearizerTrunc r eig f (d.degree - 2) i) = 0 := fun i ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_parametricTrunc_eq_of_le r eig f (d.degree - 2) i 0 (by simp),
      coeff_parametricFormalLinearizer_of_transverseDegree_lt_two r eig f i
        (by simp [transverseDegree_def]),
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_X]
  have hcausal := coeff_subst_eq_of_coeff_eq_of_lt (k := d.degree) (by omega)
    (fun e he ↦ hf_diag j e he) htrunc0 IsTangentToIdentity.constantCoeff_eq_zero
    (fun i d' hd' ↦ coeff_parametricTrunc_eq_of_le r eig f (d.degree - 2) i d' (by omega))
    (d := d) le_rfl
  change (if d.degree < 2 then _ else
    MvPowerSeries.coeff d (parametricFormalLinearizerTrunc r eig f (d.degree - 1) j)) = _
  rw [ite_eq_right (not_lt.mpr hd2), show d.degree - 1 = (d.degree - 2) + 1 by omega]
  classical
  change (if d.degree = (d.degree - 2) + 2 then
    if 2 ≤ transverseDegree r (fun i ↦ d i) then
      if hu' : IsUnit (resonanceDenom eig (fun i ↦ d i) j) then
        formalLinearizerStep hu'.unit (MvPowerSeries.coeff d
          (MvPowerSeries.subst (parametricFormalLinearizerTrunc r eig f (d.degree - 2))
            (nonlinearPart eig f j)))
      else 0 else 0 else _) = _
  rw [ite_eq_left (by omega), ite_eq_left htd, dite_eq_left hu, hunit_eq, hcausal]

/-- **Existence of Parametric Formal Linearization**: `parametricFormalLinearizer r eig f` is a
formal linearizer (`IsFormalLinearizer eig f`) whenever `eig` is transversely non-resonant relative
to `r` and `nonlinearPart eig f` vanishes for $|d|_\perp < 2$. -/
theorem isFormalLinearizer_parametricFormalLinearizer {K : Type*} [Field K] {r : ℕ}
    {eig : Fin n → K} (htrans : IsTransverselyNonResonant r eig)
    (f : Fin n → MvPowerSeries (Fin n) K)
    (hf : ∀ (j : Fin n) (d : Fin n →₀ ℕ),
      transverseDegree r (fun i ↦ d i) < 2 →
        MvPowerSeries.coeff d (nonlinearPart eig f j) = 0) :
    IsFormalLinearizer eig f (parametricFormalLinearizer r eig f) := by
  have hf_diag : ∀ (j : Fin n) (d : Fin n →₀ ℕ), d.degree < 2 →
      MvPowerSeries.coeff d (nonlinearPart eig f j) = 0 := fun j d hd ↦
    hf j d (lt_of_le_of_lt (transverseDegree_le_degree r d) hd)
  let h := parametricFormalLinearizer r eig f
  have hh_lt : ∀ (j : Fin n) (d : Fin n →₀ ℕ), transverseDegree r (fun i ↦ d i) < 2 →
      MvPowerSeries.coeff d (h j) = MvPowerSeries.coeff d (MvPowerSeries.X j) :=
    fun j _ htd ↦ coeff_parametricFormalLinearizer_of_transverseDegree_lt_two r eig f j htd
  have hh_tr : ∀ k : Fin n, r ≤ k.1 → ∀ c : Fin n →₀ ℕ,
      transverseDegree r (fun i ↦ c i) < 1 → MvPowerSeries.coeff c (h k) = 0 := fun k hk c hc ↦ by
    rw [hh_lt k c (by omega)]; exact coeff_X_eq_zero_of_transverseDegree_lt_one r hk hc
  refine ⟨IsTangentToIdentity.coeff_eq_of_degree_lt_two, fun j ↦ ?_⟩
  ext d
  rw [MvPowerSeries.coeff_rescale, ← multiIndexMonomial_finsupp,
    subst_eq_smul_add_subst_nonlinearPart IsTangentToIdentity.hasSubst eig f j, map_add, map_smul,
    smul_eq_mul]
  by_cases htd : transverseDegree r (fun i ↦ d i) < 2
  · rw [coeff_subst_eq_zero_of_transverseDegree_lt_two r (hf j)
      IsTangentToIdentity.constantCoeff_eq_zero hh_tr htd, add_zero, hh_lt j d htd]
    classical
    rw [MvPowerSeries.coeff_X]; split_ifs with hsingle
    · subst hsingle; rw [multiIndexMonomial_finsupp_single, pow_one, mul_one]
    · rw [mul_zero, mul_zero]
  · have htd2 : 2 ≤ transverseDegree r (fun i ↦ d i) := not_lt.mp htd
    let u : Kˣ := Units.mk0 _ (htrans.resonanceDenom_ne_zero htd2 j)
    rw [coeff_parametricFormalLinearizer_of_two_le_transverseDegree hf_diag j htd2 u rfl]
    exact formalLinearizerStep_spec eig (fun i ↦ d i) j u rfl _

/-- **Full Parametric Formal Linearization along a Smooth Fixed Subvariety**: over a field $K$, if
$\lambda$ is transversely non-resonant relative to $r$ (`Dynamics.IsTransverselyNonResonant r eig`)
and $f$ fixes the tangential locus $\{X_i = 0 \text{ for } i \ge r\}$ pointwise with constant
diagonal differential along it, then there exists a **unique** formal power series map $h$ agreeing
with $X$ for $|d|_\perp < 2$ and solving `IsFormalLinearizer eig f h`. -/
theorem existsUnique_parametricFormalLinearizer {K : Type*} [Field K] {r : ℕ}
    {eig : Fin n → K} (htrans : IsTransverselyNonResonant r eig)
    (f : Fin n → MvPowerSeries (Fin n) K)
    (hf : ∀ (j : Fin n) (d : Fin n →₀ ℕ),
      transverseDegree r (fun i ↦ d i) < 2 →
        MvPowerSeries.coeff d (nonlinearPart eig f j) = 0) :
    ∃! h : Fin n → MvPowerSeries (Fin n) K,
      (∀ (j : Fin n) (d : Fin n →₀ ℕ), transverseDegree r (fun i ↦ d i) < 2 →
        MvPowerSeries.coeff d (h j) = MvPowerSeries.coeff d (MvPowerSeries.X j)) ∧
      IsFormalLinearizer eig f h := by
  have hf_diag : ∀ (j : Fin n) (d : Fin n →₀ ℕ), d.degree < 2 →
      MvPowerSeries.coeff d (nonlinearPart eig f j) = 0 := fun j d hd ↦
    hf j d (lt_of_le_of_lt (transverseDegree_le_degree r d) hd)
  let h := parametricFormalLinearizer r eig f
  have hh_lt : ∀ (j : Fin n) (d : Fin n →₀ ℕ), transverseDegree r (fun i ↦ d i) < 2 →
      MvPowerSeries.coeff d (h j) = MvPowerSeries.coeff d (MvPowerSeries.X j) :=
    fun j _ htd ↦ coeff_parametricFormalLinearizer_of_transverseDegree_lt_two r eig f j htd
  have hh_lin : IsFormalLinearizer eig f h :=
    isFormalLinearizer_parametricFormalLinearizer htrans f hf
  refine ⟨h, ⟨hh_lt, hh_lin⟩, fun h' ⟨hh'_lt, hh'_lin⟩ ↦ ?_⟩
  have hh'_id : IsTangentToIdentity h' := IsFormalLinearizer.isTangentToIdentity eig f h'
  have hdeg : ∀ (k : ℕ) (j : Fin n) (d : Fin n →₀ ℕ), d.degree = k →
      MvPowerSeries.coeff d (h' j) = MvPowerSeries.coeff d (h j) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j d hk
      by_cases htd : transverseDegree r (fun i ↦ d i) < 2
      · rw [hh'_lt j d htd, hh_lt j d htd]
      · have htd2 : 2 ≤ transverseDegree r (fun i ↦ d i) := not_lt.mp htd
        have hd2 : 2 ≤ d.degree := htd2.trans (transverseDegree_le_degree r d)
        let u : Kˣ := Units.mk0 _ (htrans.resonanceDenom_ne_zero htd2 j)
        have hcausal := coeff_subst_eq_of_coeff_eq_of_lt (k := d.degree) (by omega)
          (fun e he ↦ hf_diag j e he) hh'_id.constantCoeff_eq_zero
          IsTangentToIdentity.constantCoeff_eq_zero
          (fun i d' hd' ↦ ih d'.degree (hk ▸ hd') i d' rfl) (d := d) le_rfl
        have hconj := IsFormalLinearizer.coeff_conjugacy eig f h' j d
        rw [hcausal] at hconj
        rw [coeff_parametricFormalLinearizer_of_two_le_transverseDegree hf_diag j htd2 u rfl]
        exact formalLinearizerStep_unique eig (fun i ↦ d i) j u rfl _ _ hconj
  ext j d; exact hdeg d.degree j d rfl

/-- **Parametric Formal Linearization under Normal-Index Non-Resonance**: exact normal-index
hypothesis version ($r \le j$), deriving full transverse non-resonance via
`isTransverselyNonResonant_of_normal` and applying `existsUnique_parametricFormalLinearizer`. -/
theorem existsUnique_parametricFormalLinearizer_of_normal {K : Type*} [Field K] {r : ℕ}
    {eig : Fin n → K} (hfix : IsFixedSubvarietyEigenvalues r eig)
    (hnorm : ∀ m : Fin n → ℕ, 2 ≤ transverseDegree r m → ∀ j : Fin n, r ≤ j.1 →
      transverseMonomial r eig m ≠ eig j)
    (f : Fin n → MvPowerSeries (Fin n) K)
    (hf : ∀ (j : Fin n) (d : Fin n →₀ ℕ),
      transverseDegree r (fun i ↦ d i) < 2 →
        MvPowerSeries.coeff d (nonlinearPart eig f j) = 0) :
    ∃! h : Fin n → MvPowerSeries (Fin n) K,
      (∀ (j : Fin n) (d : Fin n →₀ ℕ), transverseDegree r (fun i ↦ d i) < 2 →
        MvPowerSeries.coeff d (h j) = MvPowerSeries.coeff d (MvPowerSeries.X j)) ∧
      IsFormalLinearizer eig f h :=
  existsUnique_parametricFormalLinearizer (isTransverselyNonResonant_of_normal hfix hnorm) f hf

end ParametricRecursion

/-! ### Ultrametric Analytic Convergence of the Parametric Formal Linearizer -/

section UltrametricParametricConvergence

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {n : ℕ}

private lemma norm_coeff_pow_le_of_ultrametric_param {a : MvPowerSeries (Fin n) K} {R : ℝ}
    (hR : 1 ≤ R) (ha0 : MvPowerSeries.constantCoeff a = 0)
    (ha : ∀ d : Fin n →₀ ℕ, 1 ≤ d.degree → ‖MvPowerSeries.coeff d a‖ ≤ R ^ (d.degree - 1)) :
    ∀ (m : ℕ) (d : Fin n →₀ ℕ),
      (d.degree < m → MvPowerSeries.coeff d (a ^ m) = 0) ∧
      (m ≤ d.degree → ‖MvPowerSeries.coeff d (a ^ m)‖ ≤ R ^ (d.degree - m)) := by
  intro m
  induction m with
  | zero =>
    intro d
    refine ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ ?_⟩
    classical
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs
    · simp [one_le_pow₀ hR]
    · simp [pow_nonneg (zero_le_one.trans hR)]
  | succ m ih =>
    intro d
    constructor
    · intro hlt
      classical
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hdeg : p.1.degree + p.2.degree = d.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp]
      by_cases hp2 : p.2.degree = 0
      · have hz : p.2 = 0 := (Finsupp.degree_eq_zero_iff p.2).mp hp2
        rw [hz, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha0, mul_zero]
      · rw [(ih p.1).1 (by omega), zero_mul]
    · intro hle
      classical
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg (zero_le_one.trans hR) _) fun p hp ↦ ?_
      have hdeg : p.1.degree + p.2.degree = d.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp]
      by_cases hp2 : p.2.degree = 0
      · have hz : p.2 = 0 := (Finsupp.degree_eq_zero_iff p.2).mp hp2
        rw [hz, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha0, mul_zero, norm_zero]
        exact pow_nonneg (zero_le_one.trans hR) _
      · by_cases hp1 : p.1.degree < m
        · rw [(ih p.1).1 hp1, zero_mul, norm_zero]
          exact pow_nonneg (zero_le_one.trans hR) _
        · rw [norm_mul]
          calc ‖MvPowerSeries.coeff p.1 (a ^ m)‖ * ‖MvPowerSeries.coeff p.2 a‖
            _ ≤ R ^ (p.1.degree - m) * R ^ (p.2.degree - 1) :=
                mul_le_mul ((ih p.1).2 (not_lt.mp hp1)) (ha p.2 (by omega))
                  (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
            _ = R ^ ((p.1.degree - m) + (p.2.degree - 1)) := (pow_add R _ _).symm
            _ = R ^ (d.degree - (m + 1)) := by congr 1; omega

private lemma norm_coeff_prod_pow_le_of_ultrametric_param {h : Fin n → MvPowerSeries (Fin n) K}
    {R : ℝ} (hR : 1 ≤ R) (hh0 : ∀ i, MvPowerSeries.constantCoeff (h i) = 0)
    (hh : ∀ (i : Fin n) (d : Fin n →₀ ℕ), 1 ≤ d.degree →
      ‖MvPowerSeries.coeff d (h i)‖ ≤ R ^ (d.degree - 1))
    (s : Finset (Fin n)) (e : Fin n →₀ ℕ) :
    ∀ d : Fin n →₀ ℕ,
      (d.degree < ∑ i ∈ s, e i → MvPowerSeries.coeff d (∏ i ∈ s, h i ^ e i) = 0) ∧
      (∑ i ∈ s, e i ≤ d.degree →
        ‖MvPowerSeries.coeff d (∏ i ∈ s, h i ^ e i)‖ ≤ R ^ (d.degree - ∑ i ∈ s, e i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d
    refine ⟨fun hlt ↦ absurd hlt (by simp), fun _ ↦ ?_⟩
    simp only [Finset.prod_empty, Finset.sum_empty, Nat.sub_zero, MvPowerSeries.coeff_one]
    split_ifs
    · simp [one_le_pow₀ hR]
    · simp [pow_nonneg (zero_le_one.trans hR)]
  | @insert a s ha ih =>
    intro d
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · intro hlt
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hdeg : p.1.degree + p.2.degree = d.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp]
      by_cases h1 : p.1.degree < e a
      · rw [(norm_coeff_pow_le_of_ultrametric_param hR (hh0 a) (hh a) (e a) p.1).1 h1, zero_mul]
      · rw [(ih p.2).1 (by omega), mul_zero]
    · intro hle
      rw [MvPowerSeries.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (pow_nonneg (zero_le_one.trans hR) _) fun p hp ↦ ?_
      have hdeg : p.1.degree + p.2.degree = d.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp]
      by_cases h1 : p.1.degree < e a
      · rw [(norm_coeff_pow_le_of_ultrametric_param hR (hh0 a) (hh a) (e a) p.1).1 h1,
          zero_mul, norm_zero]
        exact pow_nonneg (zero_le_one.trans hR) _
      · by_cases h2 : p.2.degree < ∑ i ∈ s, e i
        · rw [(ih p.2).1 h2, mul_zero, norm_zero]
          exact pow_nonneg (zero_le_one.trans hR) _
        · rw [norm_mul]
          calc ‖MvPowerSeries.coeff p.1 (h a ^ e a)‖ *
                ‖MvPowerSeries.coeff p.2 (∏ i ∈ s, h i ^ e i)‖
            _ ≤ R ^ (p.1.degree - e a) * R ^ (p.2.degree - ∑ i ∈ s, e i) :=
                mul_le_mul
                  ((norm_coeff_pow_le_of_ultrametric_param hR (hh0 a) (hh a) (e a) p.1).2
                    (not_lt.mp h1))
                  ((ih p.2).2 (not_lt.mp h2)) (norm_nonneg _)
                  (pow_nonneg (zero_le_one.trans hR) _)
            _ = R ^ ((p.1.degree - e a) + (p.2.degree - ∑ i ∈ s, e i)) := (pow_add R _ _).symm
            _ = R ^ (d.degree - (e a + ∑ i ∈ s, e i)) := by congr 1; omega

/-- **Unconditional Ultrametric Coefficient Bound for `parametricFormalLinearizer`**:
over any ultrametric normed field $K$, if the transverse resonance denominators satisfy a uniform
lower bound $c \le \|\lambda^m - \lambda_j\|$ for all $|m|_\perp \ge 2$ and $j \in \mathrm{Fin}\,n$,
and `nonlinearPart eig f j` vanishes for $|e|_\perp < 2$ and satisfies
$\|\mathrm{coeff}_e(\mathrm{nonlinearPart}\,\lambda\,f\,j)\| \le M B^{|e|}$ ($M \ge 1, B > 0$),
then the canonical parametric formal linearizer satisfies
$\|\mathrm{coeff}_d(h_j)\| \le R^{|d|-1}$ for all $|d| \ge 1$, where
$R = \max(1, \max(B, M B^2 / c))$. -/
theorem norm_coeff_parametricFormalLinearizer_le_of_ultrametric {r : ℕ} {eig : Fin n → K}
    {c M B : ℝ} (hc : 0 < c) (hM : 1 ≤ M) (hB : 0 < B)
    (hdenom : ∀ m : Fin n → ℕ, 2 ≤ transverseDegree r m → ∀ j : Fin n,
      c ≤ ‖resonanceDenom eig m j‖)
    (f : Fin n → MvPowerSeries (Fin n) K)
    (hf_van : ∀ (j : Fin n) (e : Fin n →₀ ℕ), transverseDegree r (fun i ↦ e i) < 2 →
      MvPowerSeries.coeff e (nonlinearPart eig f j) = 0)
    (hf : ∀ (j : Fin n) (e : Fin n →₀ ℕ), 2 ≤ e.degree →
      ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ ≤ M * B ^ e.degree) :
    ∀ (j : Fin n) (d : Fin n →₀ ℕ), 1 ≤ d.degree →
      ‖MvPowerSeries.coeff d (parametricFormalLinearizer r eig f j)‖ ≤
        (max 1 (max B (M * B ^ 2 / c))) ^ (d.degree - 1) := by
  classical
  let R : ℝ := max 1 (max B (M * B ^ 2 / c))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRB : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRMBc : M * B ^ 2 / c ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hf_diag : ∀ (j : Fin n) (d : Fin n →₀ ℕ), d.degree < 2 →
      MvPowerSeries.coeff d (nonlinearPart eig f j) = 0 := fun j d hd ↦
    hf_van j d (lt_of_le_of_lt (transverseDegree_le_degree r d) hd)
  have hmain : ∀ (k : ℕ), 1 ≤ k → ∀ (j : Fin n) (d : Fin n →₀ ℕ), d.degree = k →
      ‖MvPowerSeries.coeff d (parametricFormalLinearizer r eig f j)‖ ≤ R ^ (d.degree - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 j d hd
      by_cases htd : transverseDegree r (fun i ↦ d i) < 2
      · rw [coeff_parametricFormalLinearizer_of_transverseDegree_lt_two r eig f j htd,
          MvPowerSeries.coeff_X]
        split_ifs
        · simp [one_le_pow₀ hR1]
        · simp [pow_nonneg hRpos.le]
      · have htd2 : 2 ≤ transverseDegree r (fun i ↦ d i) := not_lt.mp htd
        have hd2 : 2 ≤ d.degree := htd2.trans (transverseDegree_le_degree r d)
        have hres_ne : resonanceDenom eig (fun i ↦ d i) j ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le hc (hdenom _ htd2 j))
        let u : Kˣ := Units.mk0 _ hres_ne
        rw [coeff_parametricFormalLinearizer_of_two_le_transverseDegree hf_diag j htd2 u rfl,
          formalLinearizerStep_def, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv]
        let htrunc : Fin n → MvPowerSeries (Fin n) K :=
          parametricFormalLinearizerTrunc r eig f (d.degree - 2)
        have htrunc0 : ∀ i, MvPowerSeries.constantCoeff (htrunc i) = 0 := fun i ↦ by
          rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
            coeff_parametricTrunc_eq_of_le r eig f (d.degree - 2) i 0 (by simp),
            coeff_parametricFormalLinearizer_of_transverseDegree_lt_two r eig f i
              (by simp [transverseDegree_def]),
            MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_X]
        have htrunc_le : ∀ (i : Fin n) (c' : Fin n →₀ ℕ), 1 ≤ c'.degree →
            ‖MvPowerSeries.coeff c' (htrunc i)‖ ≤ R ^ (c'.degree - 1) := by
          intro i c' hc'1
          by_cases hlt : c'.degree < d.degree
          · rw [coeff_parametricTrunc_eq_of_le r eig f (d.degree - 2) i c' (by omega)]
            exact ih c'.degree (by omega) hc'1 i c' rfl
          · have hzero : ∀ (m : ℕ) (i' : Fin n) (e' : Fin n →₀ ℕ), m + 1 < e'.degree →
                MvPowerSeries.coeff e' (parametricFormalLinearizerTrunc r eig f m i') = 0 := by
              intro m
              induction m with
              | zero =>
                intro i' e' he'
                change MvPowerSeries.coeff e' (MvPowerSeries.X i') = 0
                have hne : e' ≠ Finsupp.single i' 1 := fun h ↦ by
                  rw [h, Finsupp.degree_single] at he'; omega
                simp [MvPowerSeries.coeff_X, hne]
              | succ m ihm =>
                intro i' e' he'
                change (if e'.degree = m + 2 then _ else
                  MvPowerSeries.coeff e' (parametricFormalLinearizerTrunc r eig f m i')) = 0
                rw [ite_eq_right (by omega : e'.degree ≠ m + 2)]
                exact ihm i' e' (by omega)
            rw [hzero (d.degree - 2) i c' (by omega), norm_zero]
            exact pow_nonneg hRpos.le _
        have hcausal := coeff_subst_eq_of_coeff_eq_of_lt (k := d.degree) (by omega)
          (fun e he ↦ hf_diag j e he) htrunc0 IsTangentToIdentity.constantCoeff_eq_zero
          (fun i d' hd' ↦ coeff_parametricTrunc_eq_of_le r eig f (d.degree - 2) i d' (by omega))
          (d := d) le_rfl
        rw [← hcausal,
          MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero htrunc0)]
        let S : Finset (Fin n →₀ ℕ) :=
          ((Finset.univ : Finset (Fin n)).pi fun _ : Fin n ↦ Finset.Iic d.degree).image
            (fun g ↦ Finsupp.equivFunOnFinite.symm fun i ↦ g i (Finset.mem_univ i))
        have hsupp : Function.support (fun e : Fin n →₀ ℕ ↦
            MvPowerSeries.coeff e (nonlinearPart eig f j) •
              MvPowerSeries.coeff d (e.prod fun i k ↦ htrunc i ^ k)) ⊆ S := by
          intro e he
          rw [Function.mem_support] at he
          have he_deg : e.degree ≤ d.degree := by
            by_contra hgt
            rw [Finsupp.prod_fintype e (fun i k ↦ htrunc i ^ k) (fun _ ↦ pow_zero _)] at he
            have hsum_eq : ∑ i : Fin n, e i = e.degree := (Finsupp.degree_eq_sum e).symm
            rw [(norm_coeff_prod_pow_le_of_ultrametric_param hR1 htrunc0 htrunc_le
              Finset.univ e d).1 (by omega), smul_zero] at he
            exact he rfl
          refine Finset.mem_image.mpr ⟨fun i _ ↦ e i, Finset.mem_pi.mpr fun i _ ↦
            Finset.mem_Iic.mpr ((Finsupp.le_degree i e).trans he_deg), ?_⟩
          ext i; simp [Finsupp.equivFunOnFinite]
        rw [finsum_eq_sum_of_support_subset _ hsupp]
        have hsum_le : ‖∑ e ∈ S, MvPowerSeries.coeff e (nonlinearPart eig f j) •
            MvPowerSeries.coeff d (e.prod fun i k ↦ htrunc i ^ k)‖ ≤
            c * R ^ (d.degree - 1) := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
            (mul_nonneg hc.le (pow_nonneg hRpos.le _)) fun e _ ↦ ?_
          by_cases he2 : e.degree < 2
          · rw [hf_diag j e he2, zero_smul, norm_zero]
            exact mul_nonneg hc.le (pow_nonneg hRpos.le _)
          · have he2' : 2 ≤ e.degree := not_lt.mp he2
            rw [Finsupp.prod_fintype e (fun i k ↦ htrunc i ^ k) (fun _ ↦ pow_zero _)]
            have hsum_eq : ∑ i : Fin n, e i = e.degree := (Finsupp.degree_eq_sum e).symm
            by_cases hed : d.degree < e.degree
            · rw [(norm_coeff_prod_pow_le_of_ultrametric_param hR1 htrunc0 htrunc_le
                Finset.univ e d).1 (by omega), smul_zero, norm_zero]
              exact mul_nonneg hc.le (pow_nonneg hRpos.le _)
            · rw [smul_eq_mul, norm_mul]
              have hprod_le := (norm_coeff_prod_pow_le_of_ultrametric_param hR1 htrunc0 htrunc_le
                Finset.univ e d).2 (by omega)
              rw [hsum_eq] at hprod_le
              have hMB : M * B ^ 2 ≤ c * R := (div_le_iff₀ hc).mp hRMBc |>.trans_eq (mul_comm R c)
              have hBpow : B ^ (e.degree - 2) ≤ R ^ (e.degree - 2) :=
                pow_le_pow_left₀ hB.le hRB _
              calc ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ *
                    ‖MvPowerSeries.coeff d (∏ i : Fin n, htrunc i ^ e i)‖
                _ ≤ (M * B ^ e.degree) * R ^ (d.degree - e.degree) :=
                    mul_le_mul (hf j e he2') hprod_le (norm_nonneg _)
                      (mul_nonneg (zero_le_one.trans hM) (pow_nonneg hB.le _))
                _ = (M * B ^ 2) * (B ^ (e.degree - 2) * R ^ (d.degree - e.degree)) := by
                    rw [show M * B ^ e.degree = (M * B ^ 2) * B ^ (e.degree - 2) by
                      rw [mul_assoc, ← pow_add, show 2 + (e.degree - 2) = e.degree by omega]]
                    ring
                _ ≤ (c * R) * (R ^ (e.degree - 2) * R ^ (d.degree - e.degree)) :=
                    mul_le_mul hMB
                      (mul_le_mul_of_nonneg_right hBpow (pow_nonneg hRpos.le _))
                      (mul_nonneg (pow_nonneg hB.le _) (pow_nonneg hRpos.le _))
                      (mul_nonneg hc.le hRpos.le)
                _ = c * R ^ (d.degree - 1) := by
                    rw [← pow_add, mul_assoc, ← pow_succ']
                    congr 2; omega
        have hinv_le : ‖resonanceDenom eig (fun i ↦ d i) j‖⁻¹ ≤ c⁻¹ :=
          inv_anti₀ hc (hdenom _ htd2 j)
        calc ‖resonanceDenom eig (fun i ↦ d i) j‖⁻¹ *
              ‖∑ e ∈ S, MvPowerSeries.coeff e (nonlinearPart eig f j) •
                MvPowerSeries.coeff d (e.prod fun i k ↦ htrunc i ^ k)‖
          _ ≤ c⁻¹ * (c * R ^ (d.degree - 1)) :=
              mul_le_mul hinv_le hsum_le (norm_nonneg _) (inv_nonneg.mpr hc.le)
          _ = R ^ (d.degree - 1) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  exact fun j d hd ↦ hmain d.degree hd j d rfl

/-- **Unconditional Ultrametric Open-Polydisc Convergence of `parametricFormalLinearizer`**:
over any complete ultrametric normed field $K$, under a uniform transverse small-divisor lower
bound $c > 0$ and Cauchy bounds $M B^{|e|}$ on the nonlinear part, `parametricFormalLinearizer`
converges on the open polydisc $\|x_i\| < (\max(1, \max(B, M B^2 / c)))^{-1}$. -/
theorem summable_eval_parametricFormalLinearizer_of_ultrametric [CompleteSpace K] {r : ℕ}
    {eig : Fin n → K} {c M B : ℝ} (hc : 0 < c) (hM : 1 ≤ M) (hB : 0 < B)
    (hdenom : ∀ m : Fin n → ℕ, 2 ≤ transverseDegree r m → ∀ j : Fin n,
      c ≤ ‖resonanceDenom eig m j‖)
    (f : Fin n → MvPowerSeries (Fin n) K)
    (hf_van : ∀ (j : Fin n) (e : Fin n →₀ ℕ), transverseDegree r (fun i ↦ e i) < 2 →
      MvPowerSeries.coeff e (nonlinearPart eig f j) = 0)
    (hf : ∀ (j : Fin n) (e : Fin n →₀ ℕ), 2 ≤ e.degree →
      ‖MvPowerSeries.coeff e (nonlinearPart eig f j)‖ ≤ M * B ^ e.degree)
    (j : Fin n) {x : Fin n → K} (hx : ∀ i, ‖x i‖ < (max 1 (max B (M * B ^ 2 / c)))⁻¹) :
    Summable fun d : Fin n →₀ ℕ ↦
      MvPowerSeries.coeff d (parametricFormalLinearizer r eig f j) *
        d.prod (fun i k ↦ x i ^ k) := by
  let R : ℝ := max 1 (max B (M * B ^ 2 / c))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine Summable.of_norm (summable_norm_series_mul_prod_of_coeff_bound (M := 1)
    (parametricFormalLinearizer r eig f j) hRpos (fun d _ ↦ ?_) hx)
  rw [one_mul]
  rcases Nat.eq_zero_or_pos d.degree with hd0 | hd1
  · have hz : d = 0 := (Finsupp.degree_eq_zero_iff d).mp hd0
    rw [hz, IsTangentToIdentity.coeff_zero_eq_zero j, map_zero, norm_zero, pow_zero]
    exact zero_le_one
  · exact (norm_coeff_parametricFormalLinearizer_le_of_ultrametric hc hM hB hdenom f hf_van hf
      j d hd1).trans (pow_le_pow_right₀ hR1 (Nat.sub_le _ 1))

end UltrametricParametricConvergence

end Dynamics
