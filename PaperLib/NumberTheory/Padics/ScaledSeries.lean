/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Scaled $p$-adic Power Series and the Multivariate Implicit Function Theorem

This module develops scaled multivariate formal power series over $\mathbb{Z}_p$ and a
self-contained multivariate $p$-adic Implicit Function Theorem:

1. **Scaled multivariate $p$-adic power series**
   (`PaperLib.NumberTheory.Padics.ScaledSeries.IsScaledSeries`):
   a formal power series $f = \sum_\nu c_\nu Y^\nu \in \mathbb{Z}_p\llbracket \sigma \rrbracket$
   satisfying $p^{s|\nu|} \mid c_\nu$ for every multi-index $\nu : \sigma \to_0 \mathbb{N}$. For
   all $s \in \mathbb{N}$, scaled series form a $\mathbb{Z}_p$-subalgebra closed under
   polynomial substitution and multiplicative inversion of elements with unit constant term. For
   $s \ge 1$ and finite $\sigma$, scaled series evaluate convergently
   (`PaperLib.NumberTheory.Padics.ScaledSeries.evalScaled`) at every $u : \sigma \to \mathbb{Z}_p$
   as a $\mathbb{Z}_p$-algebra homomorphism.
2. **Multivariate $p$-adic Implicit Function Theorem**
   (`PaperLib.NumberTheory.Padics.ScaledSeries.exists_implicit_scaledSeries`): for any scaling
   $s \ge 1$, a polynomial system $h(y_0 + p^s Y, Z(Y)) = 0$ with invertible $z$-Jacobian over
   $\mathbb{Z}_p$ admits a unique $s$-scaled power-series solution $Z$ with $Z(0) = z_0$, explicit
   degree-$1$ derivative, and pointwise uniqueness on the mod-$p$ disc around $(y_0, z_0)$.

## Main definitions

* `PaperLib.NumberTheory.Padics.ScaledSeries.multiDeg`,
  `PaperLib.NumberTheory.Padics.ScaledSeries.IsScaledSeries`,
  `PaperLib.NumberTheory.Padics.ScaledSeries.evalScaled`.

## Main results

* `PaperLib.NumberTheory.Padics.ScaledSeries.IsScaledSeries.aeval`,
  `PaperLib.NumberTheory.Padics.ScaledSeries.IsScaledSeries.exists_inv`,
  `PaperLib.NumberTheory.Padics.ScaledSeries.evalScaled_aeval`,
  `PaperLib.NumberTheory.Padics.ScaledSeries.dvd_evalScaled_sub_constantCoeff`,
  `PaperLib.NumberTheory.Padics.ScaledSeries.exists_implicit_scaledSeries`.
-/

public section

open Filter Topology
open scoped Matrix BigOperators

namespace PaperLib.NumberTheory.Padics.ScaledSeries
/-! ### 1. Multi-index degree and scaled $p$-adic power series -/

/-- Total degree $|\nu| = \sum_i \nu_i$ of a multi-index `ν : σ →₀ ℕ`. -/
def multiDeg {σ : Type*} (ν : σ →₀ ℕ) : ℕ :=
  ν.sum fun _ k ↦ k

theorem multiDeg_def {σ : Type*} (ν : σ →₀ ℕ) :
    multiDeg ν = ν.sum fun _ k ↦ k := by rfl

@[simp]
theorem multiDeg_zero {σ : Type*} : multiDeg (0 : σ →₀ ℕ) = 0 := by
  simp [multiDeg]

@[simp]
theorem multiDeg_single {σ : Type*} (i : σ) (k : ℕ) :
    multiDeg (Finsupp.single i k) = k := by
  simp [multiDeg]

theorem multiDeg_add {σ : Type*} (α β : σ →₀ ℕ) :
    multiDeg (α + β) = multiDeg α + multiDeg β := by
  simp only [multiDeg]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem eq_zero_of_multiDeg_eq_zero {σ : Type*} {ν : σ →₀ ℕ} (h : multiDeg ν = 0) :
    ν = 0 := by
  ext i
  have hle : ν i ≤ multiDeg ν := by
    by_cases hi : i ∈ ν.support
    · exact Finset.single_le_sum (f := fun j ↦ ν j) (fun _ _ ↦ Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
  simp only [Finsupp.coe_zero, Pi.zero_apply]; omega

theorem exists_single_of_multiDeg_eq_one {σ : Type*} {ν : σ →₀ ℕ} (h : multiDeg ν = 1) :
    ∃ j : σ, ν = Finsupp.single j 1 := by
  classical
  have hν0 : ν ≠ 0 := fun h0 ↦ by simp [h0] at h
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hν0
  have hj1 : ν j = 1 := by
    have hle : ν j ≤ multiDeg ν := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
    have hpos : 1 ≤ ν j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    omega
  refine ⟨j, ?_⟩
  ext l
  by_cases hlj : l = j
  · subst hlj; simp [hj1]
  · rw [Finsupp.single_eq_of_ne hlj]
    by_contra hl0
    have hl : l ∈ ν.support := Finsupp.mem_support_iff.mpr hl0
    have hsub : ({j, l} : Finset σ) ⊆ ν.support := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hj
      · rwa [Finset.mem_singleton.mp hx]
    have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ ν x) hsub
    rw [Finset.sum_pair (Ne.symm hlj)] at hle
    have hl_pos : 1 ≤ ν l := Nat.pos_of_ne_zero hl0
    rw [multiDeg, Finsupp.sum] at h
    omega

theorem finite_multiDeg_le {σ : Type*} [Finite σ] (n : ℕ) :
    {ν : σ →₀ ℕ | multiDeg ν ≤ n}.Finite := by
  have := Fintype.ofFinite σ
  classical
  let f : (σ → Fin (n + 1)) → (σ →₀ ℕ) :=
    fun g ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (g i).1)
  refine (Set.finite_range f).subset fun ν hν ↦ ?_
  have hν' : multiDeg ν ≤ n := hν
  have hlt : ∀ i : σ, ν i < n + 1 := fun i ↦ by
    have hle : ν i ≤ multiDeg ν := by
      by_cases hi : i ∈ ν.support
      · exact Finset.single_le_sum (f := fun j ↦ ν j) (fun _ _ ↦ Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    omega
  refine ⟨fun i ↦ ⟨ν i, hlt i⟩, ?_⟩
  ext i
  simp [f]

/-- A formal power series `f : MvPowerSeries σ ℤ_[p]` is **`s`-scaled** if
`p ^ (s * |ν|) ∣ coeff ν f` for every multi-index `ν`. -/
def IsScaledSeries {p : ℕ} [Fact p.Prime] {σ : Type*} (s : ℕ)
    (f : MvPowerSeries σ ℤ_[p]) : Prop :=
  ∀ ν : σ →₀ ℕ, ((p : ℤ_[p]) ^ (s * multiDeg ν)) ∣ MvPowerSeries.coeff ν f

theorem isScaledSeries_def {p : ℕ} [Fact p.Prime] {σ : Type*} (s : ℕ)
    (f : MvPowerSeries σ ℤ_[p]) :
    IsScaledSeries s f ↔
      ∀ ν : σ →₀ ℕ, ((p : ℤ_[p]) ^ (s * multiDeg ν)) ∣ MvPowerSeries.coeff ν f :=
  Iff.rfl

section ScaledRing
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*} {s : ℕ}

theorem IsScaledSeries.mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    {f : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s₂ f) : IsScaledSeries s₁ f := fun ν ↦
  (pow_dvd_pow (p : ℤ_[p]) (Nat.mul_le_mul_right (multiDeg ν) h)).trans (hf ν)

theorem isScaledSeries_C (a : ℤ_[p]) :
    IsScaledSeries s (MvPowerSeries.C (σ := σ) a) := by
  classical
  intro ν
  by_cases hν : ν = 0
  · subst hν; simp
  · simp [MvPowerSeries.coeff_C, hν]

theorem isScaledSeries_zero : IsScaledSeries s (0 : MvPowerSeries σ ℤ_[p]) := by
  intro ν; simp

theorem isScaledSeries_one : IsScaledSeries s (1 : MvPowerSeries σ ℤ_[p]) := by
  simpa using isScaledSeries_C (p := p) (σ := σ) (s := s) 1

theorem isScaledSeries_pow_mul_X (i : σ) :
    IsScaledSeries s (MvPowerSeries.C ((p : ℤ_[p]) ^ s) * MvPowerSeries.X i) := by
  classical
  intro ν
  rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem IsScaledSeries.add {f g : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (hg : IsScaledSeries s g) : IsScaledSeries s (f + g) := by
  intro ν
  rw [map_add]
  exact dvd_add (hf ν) (hg ν)

theorem IsScaledSeries.neg {f : MvPowerSeries σ ℤ_[p]} (hf : IsScaledSeries s f) :
    IsScaledSeries s (-f) := by
  intro ν
  rw [map_neg]
  exact dvd_neg.mpr (hf ν)

theorem IsScaledSeries.sub {f g : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (hg : IsScaledSeries s g) : IsScaledSeries s (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsScaledSeries.smul (c : ℤ_[p]) {f : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) : IsScaledSeries s (c • f) := by
  intro ν
  rw [map_smul, smul_eq_mul]
  exact dvd_mul_of_dvd_right (hf ν) c

theorem IsScaledSeries.mul {f g : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (hg : IsScaledSeries s g) : IsScaledSeries s (f * g) := by
  classical
  intro ν
  rw [MvPowerSeries.coeff_mul]
  refine Finset.dvd_sum fun x hx ↦ ?_
  have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx
  have hdeg : s * multiDeg ν = s * multiDeg x.1 + s * multiDeg x.2 := by
    rw [← hadd, multiDeg_add]; ring
  rw [hdeg, pow_add]
  exact mul_dvd_mul (hf x.1) (hg x.2)

theorem IsScaledSeries.pow {f : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (n : ℕ) : IsScaledSeries s (f ^ n) := by
  induction n with
  | zero => simpa using isScaledSeries_one (p := p) (σ := σ) (s := s)
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem IsScaledSeries.sum {ι : Type*} (t : Finset ι)
    {f : ι → MvPowerSeries σ ℤ_[p]} (hf : ∀ i ∈ t, IsScaledSeries s (f i)) :
    IsScaledSeries s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [isScaledSeries_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsScaledSeries.aeval {τ : Type*} (P : MvPolynomial τ ℤ_[p])
    {W : τ → MvPowerSeries σ ℤ_[p]} (hW : ∀ i, IsScaledSeries s (W i)) :
    IsScaledSeries s (MvPolynomial.aeval W P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact isScaledSeries_C a
  | add P Q hP hQ => rw [map_add]; exact hP.add hQ
  | mul_X P i hP => rw [map_mul, MvPolynomial.aeval_X]; exact hP.mul (hW i)

/-- Inversion of an `s`-scaled series with unit constant term stays `s`-scaled. -/
theorem IsScaledSeries.exists_inv {f : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (hu : IsUnit (MvPowerSeries.constantCoeff f)) :
    ∃ g : MvPowerSeries σ ℤ_[p], f * g = 1 ∧ IsScaledSeries s g := by
  classical
  obtain ⟨u, hu_eq⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr hu
  refine ⟨((u⁻¹ : (MvPowerSeries σ ℤ_[p])ˣ) : MvPowerSeries σ ℤ_[p]),
    by rw [← hu_eq, Units.mul_inv], ?_⟩
  set g : MvPowerSeries σ ℤ_[p] := (u⁻¹ : (MvPowerSeries σ ℤ_[p])ˣ).val
  have hfg : f * g = 1 := by rw [← hu_eq, Units.mul_inv]
  intro ν
  suffices ∀ n : ℕ, ∀ μ : σ →₀ ℕ, multiDeg μ = n →
      ((p : ℤ_[p]) ^ (s * n)) ∣ MvPowerSeries.coeff μ g from this (multiDeg ν) ν rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro μ hμ
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hμ0 : μ ≠ 0 := fun h ↦ hn (by rw [← hμ, h, multiDeg_zero])
      have h0 : MvPowerSeries.coeff μ (f * g) = 0 := by
        simp [hfg, MvPowerSeries.coeff_one, hμ0]
      rw [MvPowerSeries.coeff_mul] at h0
      have hmem : (0, μ) ∈ Finset.antidiagonal μ := Finset.mem_antidiagonal.mpr (zero_add μ)
      rw [← Finset.add_sum_erase _ _ hmem] at h0
      have hdvd_sum : ((p : ℤ_[p]) ^ (s * n)) ∣
          ∑ x ∈ (Finset.antidiagonal μ).erase (0, μ),
            MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff x.2 g := by
        refine Finset.dvd_sum fun x hx ↦ ?_
        have hadd : x.1 + x.2 = μ := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
        have hx1 : x.1 ≠ 0 :=
          fun h ↦ (Finset.ne_of_mem_erase hx) (Prod.ext h (by simpa [h] using hadd))
        have hdeg1 : 0 < multiDeg x.1 :=
          Nat.pos_of_ne_zero fun h ↦ hx1 (eq_zero_of_multiDeg_eq_zero h)
        have hdeg_add : multiDeg x.1 + multiDeg x.2 = n := by
          rw [← multiDeg_add, hadd, hμ]
        have hdeg2 : multiDeg x.2 < n := by omega
        have hpow : s * n = s * multiDeg x.1 + s * multiDeg x.2 := by
          rw [← hdeg_add, mul_add]
        rw [hpow, pow_add]
        exact mul_dvd_mul (hf x.1) (ih (multiDeg x.2) hdeg2 x.2 rfl)
      have hdvd_term : ((p : ℤ_[p]) ^ (s * n)) ∣
          MvPowerSeries.coeff 0 f * MvPowerSeries.coeff μ g := by
        have heq : MvPowerSeries.coeff 0 f * MvPowerSeries.coeff μ g =
            -(∑ x ∈ (Finset.antidiagonal μ).erase (0, μ),
              MvPowerSeries.coeff x.1 f * MvPowerSeries.coeff x.2 g) :=
          eq_neg_of_add_eq_zero_left h0
        rw [heq]; exact dvd_neg.mpr hdvd_sum
      have hu0 : IsUnit (MvPowerSeries.coeff 0 f) := by
        simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using hu
      exact hu0.dvd_mul_left.mp hdvd_term

end ScaledRing

/-! ### 2. Convergent evaluation of scaled $p$-adic power series -/

section EvalScaled
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- Pointwise evaluation of a multivariate power series over `ℤ_[p]` at `u`. -/
noncomputable def evalScaled (f : MvPowerSeries σ ℤ_[p])
    (u : σ → ℤ_[p]) : ℤ_[p] :=
  ∑' ν : σ →₀ ℕ, MvPowerSeries.coeff ν f * ν.prod fun i k ↦ u i ^ k

/-- Definitional unfolding of `evalScaled`. -/
theorem evalScaled_def (f : MvPowerSeries σ ℤ_[p]) (u : σ → ℤ_[p]) :
    evalScaled f u = ∑' ν : σ →₀ ℕ, MvPowerSeries.coeff ν f * ν.prod fun i k ↦ u i ^ k := by
  rfl

/-- Divisibility by `p ^ k` in `ℤ_[p]` implies `‖x‖ ≤ (p⁻¹) ^ k`. -/
theorem norm_padicInt_pow_le {k : ℕ} {x : ℤ_[p]} (h : ((p : ℤ_[p]) ^ k) ∣ x) :
    ‖x‖ ≤ ((p : ℝ)⁻¹) ^ k := by
  obtain ⟨y, rfl⟩ := h
  rw [norm_mul, norm_pow, PadicInt.norm_p]
  have hp_pos : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ k := by positivity
  exact mul_le_of_le_one_right hp_pos (PadicInt.norm_le_one y)

private lemma norm_prod_pow_le_one (u : σ → ℤ_[p]) (ν : σ →₀ ℕ) :
    ‖ν.prod fun i k ↦ u i ^ k‖ ≤ 1 :=
  PadicInt.norm_le_one _

/-- If every term of a summable family in `ℤ_[p]` is divisible by `p ^ m`, so is the sum. -/
theorem pow_dvd_tsum {ι : Type*} {a : ι → ℤ_[p]} (hs : Summable a) {m : ℕ}
    (hdvd : ∀ i, ((p : ℤ_[p]) ^ m) ∣ a i) : ((p : ℤ_[p]) ^ m) ∣ ∑' i, a i := by
  have hnorm : ‖∑' i, a i‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    refine le_of_tendsto hs.hasSum.norm (Eventually.of_forall fun t ↦ ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (zpow_nonneg (Nat.cast_nonneg p) _) fun i _ ↦ ?_
    have hi := norm_padicInt_pow_le (hdvd i)
    rwa [inv_pow, ← zpow_natCast, ← zpow_neg] at hi
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at hnorm
  exact hnorm

theorem tendsto_evalScaled_term [Finite σ] {s : ℕ} (hs : 1 ≤ s) {f : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (u : σ → ℤ_[p]) :
    Tendsto (fun ν : σ →₀ ℕ ↦ MvPowerSeries.coeff ν f * ν.prod fun i k ↦ u i ^ k)
      cofinite (𝓝 0) := by
  have hf1 : IsScaledSeries 1 f := hf.mono hs
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
  refine ⟨fun b hb ↦ .of_forall fun _ ↦ hb.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
  have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt1
  rw [eventually_cofinite]
  refine (finite_multiDeg_le (σ := σ) N).subset fun ν hν ↦ ?_
  change multiDeg ν ≤ N
  by_contra hgt; push Not at hgt; apply hν
  have hle1 : ‖MvPowerSeries.coeff ν f * ν.prod fun i k ↦ u i ^ k‖ ≤
      ((p : ℝ)⁻¹) ^ multiDeg ν := by
    rw [norm_mul]
    calc ‖MvPowerSeries.coeff ν f‖ * ‖ν.prod fun i k ↦ u i ^ k‖
        ≤ ‖MvPowerSeries.coeff ν f‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_prod_pow_le_one u ν) (norm_nonneg _)
      _ = ‖MvPowerSeries.coeff ν f‖ := mul_one _
      _ ≤ ((p : ℝ)⁻¹) ^ (1 * multiDeg ν) := norm_padicInt_pow_le (hf1 ν)
      _ = ((p : ℝ)⁻¹) ^ multiDeg ν := by rw [one_mul]
  exact (hle1.trans (pow_le_pow_of_le_one h0 hlt1.le (by omega))).trans_lt hN

theorem summable_evalScaled_term [Finite σ] {s : ℕ} (hs : 1 ≤ s) {f : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (u : σ → ℤ_[p]) :
    Summable fun ν : σ →₀ ℕ ↦ MvPowerSeries.coeff ν f * ν.prod fun i k ↦ u i ^ k :=
  (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
    (tendsto_evalScaled_term hs hf u)

theorem evalScaled_C (a : ℤ_[p]) (u : σ → ℤ_[p]) :
    evalScaled (MvPowerSeries.C a) u = a := by
  classical
  unfold evalScaled
  rw [tsum_eq_single (0 : σ →₀ ℕ)]
  · simp
  · intro ν hν; simp [MvPowerSeries.coeff_C, hν]

theorem evalScaled_zero (u : σ → ℤ_[p]) :
    evalScaled (0 : MvPowerSeries σ ℤ_[p]) u = 0 := by
  simp [evalScaled]

theorem evalScaled_one (u : σ → ℤ_[p]) :
    evalScaled (1 : MvPowerSeries σ ℤ_[p]) u = 1 := by
  simpa using evalScaled_C (p := p) (σ := σ) 1 u

theorem evalScaled_pow_mul_X (s : ℕ) (i : σ) (u : σ → ℤ_[p]) :
    evalScaled (MvPowerSeries.C ((p : ℤ_[p]) ^ s) * MvPowerSeries.X i) u =
      (p : ℤ_[p]) ^ s * u i := by
  classical
  unfold evalScaled
  rw [tsum_eq_single (Finsupp.single i 1)]
  · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]; simp
  · intro ν hν; rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]; simp [hν]

theorem evalScaled_add [Finite σ] {s : ℕ} (hs : 1 ≤ s) {f g : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (hg : IsScaledSeries s g) (u : σ → ℤ_[p]) :
    evalScaled (f + g) u = evalScaled f u + evalScaled g u := by
  unfold evalScaled
  simp_rw [map_add, add_mul]
  exact (summable_evalScaled_term hs hf u).tsum_add (summable_evalScaled_term hs hg u)

theorem evalScaled_neg {f : MvPowerSeries σ ℤ_[p]} (u : σ → ℤ_[p]) :
    evalScaled (-f) u = -evalScaled f u := by
  unfold evalScaled
  simp_rw [map_neg, neg_mul]
  exact tsum_neg

theorem evalScaled_sub [Finite σ] {s : ℕ} (hs : 1 ≤ s) {f g : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (hg : IsScaledSeries s g) (u : σ → ℤ_[p]) :
    evalScaled (f - g) u = evalScaled f u - evalScaled g u := by
  rw [sub_eq_add_neg, evalScaled_add hs hf hg.neg, evalScaled_neg, ← sub_eq_add_neg]

theorem evalScaled_smul [Finite σ] {s : ℕ} (hs : 1 ≤ s) (c : ℤ_[p])
    {f : MvPowerSeries σ ℤ_[p]} (hf : IsScaledSeries s f) (u : σ → ℤ_[p]) :
    evalScaled (c • f) u = c * evalScaled f u := by
  unfold evalScaled
  simp_rw [map_smul, smul_eq_mul, mul_assoc]
  exact (summable_evalScaled_term hs hf u).tsum_mul_left c

private lemma prod_add_finsupp (u : σ → ℤ_[p]) (α β : σ →₀ ℕ) :
    (α + β).prod (fun i k ↦ u i ^ k) =
      (α.prod fun i k ↦ u i ^ k) * (β.prod fun i k ↦ u i ^ k) :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

theorem evalScaled_mul [Finite σ] {s : ℕ} (hs : 1 ≤ s) {f g : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (hg : IsScaledSeries s g) (u : σ → ℤ_[p]) :
    evalScaled (f * g) u = evalScaled f u * evalScaled g u := by
  classical
  have hf1 : IsScaledSeries 1 f := hf.mono hs
  have hg1 : IsScaledSeries 1 g := hg.mono hs
  have h1 := summable_evalScaled_term hs hf u
  have h2 := summable_evalScaled_term hs hg u
  have hpair : Summable fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦
      (MvPowerSeries.coeff x.1 f * x.1.prod fun i k ↦ u i ^ k) *
      (MvPowerSeries.coeff x.2 g * x.2.prod fun i k ↦ u i ^ k) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
      tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
    refine ⟨fun b hb ↦ .of_forall fun _ ↦ hb.trans_le (norm_nonneg _), fun ε hε ↦ ?_⟩
    have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt1
    rw [eventually_cofinite]
    refine ((finite_multiDeg_le (σ := σ) N).prod (finite_multiDeg_le (σ := σ) N)).subset ?_
    intro x hx; by_contra hnot; apply hx
    simp only [Set.mem_prod, Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    have hdeg : N < multiDeg x.1 + multiDeg x.2 := by omega
    have hle1 : ‖(MvPowerSeries.coeff x.1 f * x.1.prod fun i k ↦ u i ^ k) *
        (MvPowerSeries.coeff x.2 g * x.2.prod fun i k ↦ u i ^ k)‖ ≤
        ((p : ℝ)⁻¹) ^ (multiDeg x.1 + multiDeg x.2) := by
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖MvPowerSeries.coeff x.1 f‖ * ‖x.1.prod fun i k ↦ u i ^ k‖ *
            (‖MvPowerSeries.coeff x.2 g‖ * ‖x.2.prod fun i k ↦ u i ^ k‖)
          ≤ ((p : ℝ)⁻¹) ^ (1 * multiDeg x.1) * 1 *
            (((p : ℝ)⁻¹) ^ (1 * multiDeg x.2) * 1) := by
            gcongr
            · exact norm_padicInt_pow_le (hf1 x.1)
            · exact norm_prod_pow_le_one u x.1
            · exact norm_padicInt_pow_le (hg1 x.2)
            · exact norm_prod_pow_le_one u x.2
        _ = ((p : ℝ)⁻¹) ^ (multiDeg x.1 + multiDeg x.2) := by
            rw [one_mul, one_mul, mul_one, mul_one, pow_add]
    exact (hle1.trans (pow_le_pow_of_le_one h0 hlt1.le (by omega))).trans_lt hN
  rw [evalScaled, evalScaled, evalScaled, h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 hpair]
  refine tsum_congr fun ν ↦ ?_
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx
  rw [← hadd, prod_add_finsupp]; ring

theorem evalScaled_pow [Finite σ] {s : ℕ} (hs : 1 ≤ s) {f : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (n : ℕ) (u : σ → ℤ_[p]) :
    evalScaled (f ^ n) u = evalScaled f u ^ n := by
  induction n with
  | zero => simpa using evalScaled_one (p := p) (σ := σ) u
  | succ n ih => rw [pow_succ, pow_succ, evalScaled_mul hs (hf.pow n) hf, ih]

theorem evalScaled_aeval [Finite σ] {s : ℕ} {τ : Type*} (hs : 1 ≤ s)
    (P : MvPolynomial τ ℤ_[p])
    {W : τ → MvPowerSeries σ ℤ_[p]} (hW : ∀ i, IsScaledSeries s (W i))
    (u : σ → ℤ_[p]) :
    evalScaled (MvPolynomial.aeval W P) u = MvPolynomial.eval (fun i ↦ evalScaled (W i) u) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact evalScaled_C a u
  | add P Q hP hQ =>
    rw [map_add, map_add, evalScaled_add hs (IsScaledSeries.aeval P hW) (IsScaledSeries.aeval Q hW),
      hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_X,
      evalScaled_mul hs (IsScaledSeries.aeval P hW) (hW i), hP]

theorem evalScaled_zero_arg (f : MvPowerSeries σ ℤ_[p]) :
    evalScaled f 0 = MvPowerSeries.constantCoeff f := by
  unfold evalScaled
  rw [tsum_eq_single (0 : σ →₀ ℕ)]
  · simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  · intro ν hν
    have hex : ∃ i, ν i ≠ 0 := by
      by_contra hall; push Not at hall; exact hν (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    have hprod : (ν.prod fun j k ↦ (0 : σ → ℤ_[p]) j ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by simp [zero_pow hi])
    rw [hprod, mul_zero]

theorem pow_dvd_evalScaled_of_forall_dvd [Finite σ] {s : ℕ} (hs : 1 ≤ s)
    {f : MvPowerSeries σ ℤ_[p]} (hf : IsScaledSeries s f) {m : ℕ}
    (hdvd : ∀ ν : σ →₀ ℕ, ((p : ℤ_[p]) ^ m) ∣ MvPowerSeries.coeff ν f)
    (u : σ → ℤ_[p]) :
    ((p : ℤ_[p]) ^ m) ∣ evalScaled f u :=
  pow_dvd_tsum (summable_evalScaled_term hs hf u) fun ν ↦ dvd_mul_of_dvd_left (hdvd ν) _

theorem dvd_evalScaled_sub_constantCoeff [Finite σ] {s : ℕ} (hs : 1 ≤ s)
    {f : MvPowerSeries σ ℤ_[p]}
    (hf : IsScaledSeries s f) (u : σ → ℤ_[p]) :
    ((p : ℤ_[p]) ^ s) ∣ (evalScaled f u - MvPowerSeries.constantCoeff f) := by
  classical
  rw [← evalScaled_C (MvPowerSeries.constantCoeff f) u,
    ← evalScaled_sub hs hf (isScaledSeries_C _)]
  refine pow_dvd_evalScaled_of_forall_dvd hs (hf.sub (isScaledSeries_C _)) (fun ν ↦ ?_) u
  by_cases hν : ν = 0
  · subst hν; simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  · simp only [map_sub, MvPowerSeries.coeff_C, hν, ↓reduceIte, sub_zero]
    have hdeg : 1 ≤ multiDeg ν :=
      Nat.pos_of_ne_zero fun h ↦ hν (eq_zero_of_multiDeg_eq_zero h)
    exact (pow_dvd_pow (p : ℤ_[p]) (Nat.le_mul_of_pos_right s hdeg)).trans (hf ν)

end EvalScaled

/-! ### 3. Multivariate $p$-adic Implicit Function Theorem (at scaling `s ≥ 1`) -/

section ImplicitFunction

private lemma coeff_aeval_add_highDeg {R : Type*} [CommRing R] {d m : ℕ} (n : ℕ)
    (hn : 1 ≤ n) (P : MvPolynomial (Fin m) R)
    (A Δ : Fin m → MvPolynomial (Fin d) R)
    (hΔ : ∀ x ν, multiDeg ν < n → (Δ x).coeff ν = 0) :
    ∀ ν, multiDeg ν ≤ n →
      (MvPolynomial.aeval (fun x ↦ A x + Δ x) P).coeff ν =
        (MvPolynomial.aeval A P).coeff ν +
          ∑ x : Fin m, MvPolynomial.eval (fun y ↦ (A y).coeff 0)
            (MvPolynomial.pderiv x P) * (Δ x).coeff ν := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro ν _; simp
  | add P Q hP hQ =>
    intro ν hν
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
      Finset.sum_add_distrib]
    rw [hP ν hν, hQ ν hν]; ring
  | mul_X P j hP =>
    intro ν hν
    have hconst : ∀ Q : MvPolynomial (Fin m) R,
        (MvPolynomial.aeval (fun x ↦ A x + Δ x) Q).coeff 0 =
          MvPolynomial.eval (fun y ↦ (A y).coeff 0) Q := by
      intro Q
      have h0 : MvPolynomial.constantCoeff (MvPolynomial.aeval (fun x ↦ A x + Δ x) Q) =
          MvPolynomial.eval (fun y ↦ (A y).coeff 0) Q := by
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add Q₁ Q₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X Q₁ k h₁ =>
          simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, h₁]
          rw [MvPolynomial.constantCoeff_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            hΔ k 0 (by simp; omega), add_zero]
      rwa [← MvPolynomial.constantCoeff_eq]
    rw [map_mul, MvPolynomial.aeval_X, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    have hsum2 : ∑ x ∈ Finset.antidiagonal ν,
        (MvPolynomial.aeval (fun x ↦ A x + Δ x) P).coeff x.1 *
          (Δ j).coeff x.2 =
        MvPolynomial.eval (fun y ↦ (A y).coeff 0) P * (Δ j).coeff ν := by
      rw [Finset.sum_eq_single (0, ν)]
      · rw [hconst P]
      · intro x hx hne
        have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx
        have hx1 : x.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using hadd))
        have hdeg1 : 0 < multiDeg x.1 :=
          Nat.pos_of_ne_zero fun h ↦ hx1 (eq_zero_of_multiDeg_eq_zero h)
        have hdeg2 : multiDeg x.2 < n := by
          have := multiDeg_add x.1 x.2; rw [hadd] at this; omega
        rw [hΔ j x.2 hdeg2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add ν)) hnot
    have hsum1 : ∑ x ∈ Finset.antidiagonal ν,
        (MvPolynomial.aeval (fun x ↦ A x + Δ x) P).coeff x.1 *
          (A j).coeff x.2 =
        (MvPolynomial.aeval A (P * MvPolynomial.X j)).coeff ν +
          ∑ y : Fin m, (MvPolynomial.eval (fun z ↦ (A z).coeff 0)
            (MvPolynomial.pderiv y P) * (A j).coeff 0) *
            (Δ y).coeff ν := by
      have hterm : ∀ x ∈ Finset.antidiagonal ν,
          (MvPolynomial.aeval (fun x ↦ A x + Δ x) P).coeff x.1 *
            (A j).coeff x.2 =
          (MvPolynomial.aeval A P).coeff x.1 * (A j).coeff x.2 +
            (∑ y : Fin m, MvPolynomial.eval (fun z ↦ (A z).coeff 0)
              (MvPolynomial.pderiv y P) * (Δ y).coeff x.1) *
              (A j).coeff x.2 := by
        intro x hx
        have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx
        have hdeg1 : multiDeg x.1 ≤ n := by
          have := multiDeg_add x.1 x.2; rw [hadd] at this; omega
        rw [hP x.1 hdeg1, add_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]
      · rw [Finset.sum_eq_single (ν, 0)]
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ by ring
        · intro x hx hne
          have hadd : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx
          have hx2 : x.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using hadd) h)
          have hdeg2 : 0 < multiDeg x.2 :=
            Nat.pos_of_ne_zero fun h ↦ hx2 (eq_zero_of_multiDeg_eq_zero h)
          have hdeg1 : multiDeg x.1 < n := by
            have := multiDeg_add x.1 x.2; rw [hadd] at this; omega
          have hzero : ∀ y : Fin m, (Δ y).coeff x.1 = 0 := fun y ↦ hΔ y x.1 hdeg1
          simp [hzero]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero ν)) hnot
    rw [hsum1, hsum2, add_assoc]
    congr 1
    have hpd : ∀ y : Fin m, MvPolynomial.eval (fun z ↦ (A z).coeff 0)
        (MvPolynomial.pderiv y (P * MvPolynomial.X j)) =
        MvPolynomial.eval (fun z ↦ (A z).coeff 0) (MvPolynomial.pderiv y P) *
          (A j).coeff 0 +
        MvPolynomial.eval (fun z ↦ (A z).coeff 0) P *
          if y = j then 1 else 0 := by
      intro y
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hy : y = j <;> simp [hy, Ne.symm] <;> ring
    simp_rw [hpd, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro y _ hy; simp [hy]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot

private lemma eval_sub_eq_linear_add_p_mul {p : ℕ} [Fact p.Prime] {d r : ℕ}
    (P : MvPolynomial (Fin d ⊕ Fin r) ℤ_[p])
    (y y₀ : Fin d → ℤ_[p]) (z₁ z₂ z₀ : Fin r → ℤ_[p])
    (hy : ∀ k, (p : ℤ_[p]) ∣ (y k - y₀ k))
    (hz₁ : ∀ j, (p : ℤ_[p]) ∣ (z₁ j - z₀ j))
    (hz₂ : ∀ j, (p : ℤ_[p]) ∣ (z₂ j - z₀ j)) :
    ∃ M : Fin r → ℤ_[p],
      MvPolynomial.eval (Sum.elim y z₁) P - MvPolynomial.eval (Sum.elim y z₂) P =
        ∑ j : Fin r, (MvPolynomial.eval (Sum.elim y₀ z₀) (MvPolynomial.pderiv (Sum.inr j) P) +
          (p : ℤ_[p]) * M j) * (z₁ j - z₂ j) := by
  classical
  have hmod : ∀ Q : MvPolynomial (Fin d ⊕ Fin r) ℤ_[p], ∀ w : Fin r → ℤ_[p],
      (∀ j, (p : ℤ_[p]) ∣ (w j - z₀ j)) →
      (p : ℤ_[p]) ∣
        (MvPolynomial.eval (Sum.elim y w) Q - MvPolynomial.eval (Sum.elim y₀ z₀) Q) := by
    intro Q w hw
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add Q₁ Q₂ h₁ h₂ =>
      have : MvPolynomial.eval (Sum.elim y w) (Q₁ + Q₂) -
          MvPolynomial.eval (Sum.elim y₀ z₀) (Q₁ + Q₂) =
          (MvPolynomial.eval (Sum.elim y w) Q₁ - MvPolynomial.eval (Sum.elim y₀ z₀) Q₁) +
          (MvPolynomial.eval (Sum.elim y w) Q₂ -
            MvPolynomial.eval (Sum.elim y₀ z₀) Q₂) := by
        simp; ring
      rw [this]; exact dvd_add h₁ h₂
    | mul_X Q₁ x h₁ =>
      have hx : (p : ℤ_[p]) ∣ (Sum.elim y w x - Sum.elim y₀ z₀ x) := by
        cases x with
        | inl k => exact hy k
        | inr j => exact hw j
      have : MvPolynomial.eval (Sum.elim y w) (Q₁ * MvPolynomial.X x) -
          MvPolynomial.eval (Sum.elim y₀ z₀) (Q₁ * MvPolynomial.X x) =
          (MvPolynomial.eval (Sum.elim y w) Q₁ - MvPolynomial.eval (Sum.elim y₀ z₀) Q₁) *
            Sum.elim y w x +
          MvPolynomial.eval (Sum.elim y₀ z₀) Q₁ *
            (Sum.elim y w x - Sum.elim y₀ z₀ x) := by
        simp; ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right hx _)
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨MP, hMP⟩ := hP
    obtain ⟨MQ, hMQ⟩ := hQ
    refine ⟨MP + MQ, ?_⟩
    simp only [map_add, Pi.add_apply, mul_add]
    calc MvPolynomial.eval (Sum.elim y z₁) P + MvPolynomial.eval (Sum.elim y z₁) Q -
          (MvPolynomial.eval (Sum.elim y z₂) P + MvPolynomial.eval (Sum.elim y z₂) Q)
        = (MvPolynomial.eval (Sum.elim y z₁) P - MvPolynomial.eval (Sum.elim y z₂) P) +
          (MvPolynomial.eval (Sum.elim y z₁) Q - MvPolynomial.eval (Sum.elim y z₂) Q) := by ring
      _ = _ := by
          rw [hMP, hMQ, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  | mul_X P x hP =>
    obtain ⟨MP, hMP⟩ := hP
    obtain ⟨cP, hcP⟩ := hmod P z₁ hz₁
    have hsplit : MvPolynomial.eval (Sum.elim y z₁) (P * MvPolynomial.X x) -
        MvPolynomial.eval (Sum.elim y z₂) (P * MvPolynomial.X x) =
        (MvPolynomial.eval (Sum.elim y z₁) P - MvPolynomial.eval (Sum.elim y z₂) P) *
          Sum.elim y z₂ x +
        MvPolynomial.eval (Sum.elim y z₁) P * (Sum.elim y z₁ x - Sum.elim y z₂ x) := by
      simp; ring
    have hx_mod : ∃ cx : ℤ_[p],
        Sum.elim y z₂ x - Sum.elim y₀ z₀ x = (p : ℤ_[p]) * cx := by
      cases x with
      | inl k => exact hy k
      | inr j => exact hz₂ j
    obtain ⟨cx, hcx⟩ := hx_mod
    have hx_eq : Sum.elim y z₂ x = Sum.elim y₀ z₀ x + (p : ℤ_[p]) * cx := by
      rw [← hcx]; ring
    have hP_eq : MvPolynomial.eval (Sum.elim y z₁) P =
        MvPolynomial.eval (Sum.elim y₀ z₀) P + (p : ℤ_[p]) * cP := by
      rw [← hcP]; ring
    cases x with
    | inl k =>
      refine ⟨fun j ↦ MP j * Sum.elim y z₂ (Sum.inl k) +
        MvPolynomial.eval (Sum.elim y₀ z₀) (MvPolynomial.pderiv (Sum.inr j) P) * cx, ?_⟩
      rw [hsplit, Sum.elim_inl, Sum.elim_inl, sub_self, mul_zero, add_zero, hMP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        MvPolynomial.eval_X,
        MvPolynomial.pderiv_X, Pi.single_eq_of_ne (by simp), map_zero, mul_zero, zero_add]
      dsimp only [Sum.elim_inl] at hx_eq ⊢
      rw [hx_eq]; ring
    | inr l =>
      refine ⟨fun j ↦ MP j * z₂ l +
        MvPolynomial.eval (Sum.elim y₀ z₀) (MvPolynomial.pderiv (Sum.inr j) P) * cx +
        if j = l then cP else 0, ?_⟩
      rw [hsplit, hMP, Finset.sum_mul]
      have hterm2 : MvPolynomial.eval (Sum.elim y z₁) P * (z₁ l - z₂ l) =
          ∑ j : Fin r, (if j = l then MvPolynomial.eval (Sum.elim y₀ z₀) P +
            (p : ℤ_[p]) * cP else 0) * (z₁ j - z₂ j) := by
        rw [Finset.sum_eq_single l]
        · simp [hP_eq]
        · intro j _ hne; simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ l) hnot
      dsimp only [Sum.elim_inr] at hx_eq ⊢
      rw [hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hjl : j = l
      · subst hjl; simp only [↓reduceIte, map_one, mul_one, Sum.elim_inr]; rw [hx_eq]; ring
      · simp [hjl, Ne.symm hjl, hx_eq]; ring

private lemma det_one_add_p_mul_ne_zero {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℤ_[p]) :
    (1 + (p : ℤ_[p]) • M).det ≠ 0 := by
  have hmod : (p : ℤ_[p]) ∣ ((1 + (p : ℤ_[p]) • M).det - 1) := by
    let red : ℤ_[p] →+* ZMod (p ^ 1) := PadicInt.toZModPow 1
    have hred_p : red (p : ℤ_[p]) = 0 := by
      have hp1 : ((p : ℤ_[p]) ^ 1) ∈ RingHom.ker red := by
        rw [PadicInt.ker_toZModPow]; exact Ideal.subset_span rfl
      simpa using RingHom.mem_ker.mp hp1
    have hker : red ((1 + (p : ℤ_[p]) • M).det - 1) = 0 := by
      rw [map_sub, map_one, RingHom.map_det]
      have hmat : red.mapMatrix (1 + (p : ℤ_[p]) • M) = 1 := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hred_p, zero_mul, add_zero]
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [hmat, Matrix.det_one, sub_self]
    have hmem : ((1 + (p : ℤ_[p]) • M).det - 1) ∈ Ideal.span {(p : ℤ_[p]) ^ 1} := by
      rw [← PadicInt.ker_toZModPow]; exact RingHom.mem_ker.mp hker
    simpa [Ideal.mem_span_singleton] using hmem
  intro h0
  rw [h0, zero_sub, dvd_neg] at hmod
  have hnorm := norm_padicInt_pow_le (k := 1) (p := p) (by simpa using hmod)
  simp only [norm_one, pow_one] at hnorm
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  linarith

/-- **Multivariate $p$-adic Implicit Function Theorem** for polynomial systems over `ℤ_[p]`
at arbitrary scaling `s ≥ 1`. -/
theorem exists_implicit_scaledSeries {p : ℕ} [hp : Fact p.Prime] {d r : ℕ}
    (s : ℕ) (hs : 1 ≤ s)
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) ℤ_[p])
    (y₀ : Fin d → ℤ_[p]) (z₀ : Fin r → ℤ_[p])
    (hh0 : ∀ i, MvPolynomial.eval (Sum.elim y₀ z₀) (h i) = 0)
    (Jinv : Matrix (Fin r) (Fin r) ℤ_[p])
    (hJ : Jinv * Matrix.of (fun i j ↦
      MvPolynomial.eval (Sum.elim y₀ z₀) (MvPolynomial.pderiv (Sum.inr j) (h i))) = 1) :
    ∃ Z : Fin r → MvPowerSeries (Fin d) ℤ_[p],
      (∀ j, IsScaledSeries s (Z j)) ∧
      (∀ j, MvPowerSeries.constantCoeff (Z j) = z₀ j) ∧
      (∀ i, MvPolynomial.aeval
        (Sum.elim (fun k ↦ MvPowerSeries.C (y₀ k) + MvPowerSeries.C ((p : ℤ_[p]) ^ s) *
          MvPowerSeries.X k) Z) (h i) = 0) ∧
      (∀ (k : Fin d) (j : Fin r), MvPowerSeries.coeff (Finsupp.single k 1) (Z j) =
        -(p : ℤ_[p]) ^ s * ∑ i : Fin r, Jinv j i *
          MvPolynomial.eval (Sum.elim y₀ z₀) (MvPolynomial.pderiv (Sum.inl k) (h i))) ∧
      (∀ (u : Fin d → ℤ_[p]) (z : Fin r → ℤ_[p]),
        (∀ j, (p : ℤ_[p]) ∣ (z j - z₀ j)) →
        (∀ i, MvPolynomial.eval
          (Sum.elim (fun k ↦ y₀ k + (p : ℤ_[p]) ^ s * u k) z) (h i) = 0) →
        ∀ j, z j = evalScaled (Z j) u) := by
  classical
  let Jz : Matrix (Fin r) (Fin r) ℤ_[p] := Matrix.of fun i j ↦
    MvPolynomial.eval (Sum.elim y₀ z₀) (MvPolynomial.pderiv (Sum.inr j) (h i))
  have hJ_right : Jz * Jinv = 1 := mul_eq_one_comm.mp hJ
  let linY : Fin d → MvPolynomial (Fin d) ℤ_[p] :=
    fun k ↦ MvPolynomial.C (y₀ k) + MvPolynomial.C ((p : ℤ_[p]) ^ s) * MvPolynomial.X k
  let degSet (n : ℕ) : Finset (Fin d →₀ ℕ) :=
    ((finite_multiDeg_le (σ := Fin d) n).toFinset).filter fun ν ↦ multiDeg ν = n
  have hmem_degSet (n : ℕ) (ν : Fin d →₀ ℕ) : ν ∈ degSet n ↔ multiDeg ν = n := by
    simp only [degSet, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩
  let step : (Fin r → MvPolynomial (Fin d) ℤ_[p]) → ℕ →
      (Fin r → MvPolynomial (Fin d) ℤ_[p]) :=
    fun W n j ↦
      W j + ∑ ν ∈ degSet (n + 1), MvPolynomial.monomial ν
        (-∑ i : Fin r, Jinv j i * (MvPolynomial.aeval (Sum.elim linY W) (h i)).coeff ν)
  let Ztrunc : ℕ → Fin r → MvPolynomial (Fin d) ℤ_[p] :=
    Nat.rec (fun j ↦ MvPolynomial.C (z₀ j)) (fun n W ↦ step W n)
  let IsScaledPoly (P : MvPolynomial (Fin d) ℤ_[p]) : Prop :=
    ∀ ν, ((p : ℤ_[p]) ^ (s * multiDeg ν)) ∣ P.coeff ν
  have hscaled_aeval : ∀ (P : MvPolynomial (Fin d ⊕ Fin r) ℤ_[p])
      (W : Fin r → MvPolynomial (Fin d) ℤ_[p]),
      (∀ j, IsScaledPoly (W j)) → IsScaledPoly (MvPolynomial.aeval (Sum.elim linY W) P) := by
    intro P W hW
    have harg : ∀ x : Fin d ⊕ Fin r, IsScaledPoly (Sum.elim linY W x) := by
      intro x; cases x with
      | inl k =>
        intro ν
        rw [Sum.elim_inl]
        dsimp only [linY]
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases h1 : (0 : Fin d →₀ ℕ) = ν
        · subst h1; simp
        · by_cases h2 : Finsupp.single k 1 = ν
          · subst h2; simp [h1]
          · simp [h1, h2]
      | inr j => exact hW j
    induction P using MvPolynomial.induction_on with
    | C a =>
      intro ν; by_cases hν : ν = 0
      · subst hν; simp
      · rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
        simp [Ne.symm hν]
    | add P₁ P₂ h₁ h₂ =>
      intro ν
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact dvd_add (h₁ ν) (h₂ ν)
    | mul_X P₁ x h₁ =>
      intro ν
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]
      refine Finset.dvd_sum fun y hy ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hy
      have hdeg : s * multiDeg ν = s * multiDeg y.1 + s * multiDeg y.2 := by
        rw [← hadd, multiDeg_add]; ring
      rw [hdeg, pow_add]
      exact mul_dvd_mul (h₁ y.1) (harg x y.2)
  have hinv : ∀ n : ℕ,
      (∀ j, IsScaledPoly (Ztrunc n j)) ∧
      (∀ j, (Ztrunc n j).coeff 0 = z₀ j) ∧
      (∀ j ν, n < multiDeg ν → (Ztrunc n j).coeff ν = 0) ∧
      (∀ i ν, multiDeg ν ≤ n →
        (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h i)).coeff ν = 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j ν ↦ ?_, fun j ↦ by simp [Ztrunc],
        fun j ν hν ↦ ?_, fun i ν hν ↦ ?_⟩
      · by_cases hν : ν = 0
        · subst hν; simp [Ztrunc]
        · simp [Ztrunc, MvPolynomial.coeff_C, Ne.symm hν]
      · have hne : ν ≠ 0 := fun h ↦ by simp [h] at hν
        simp [Ztrunc, MvPolynomial.coeff_C, Ne.symm hne]
      · have h0 : ν = 0 := eq_zero_of_multiDeg_eq_zero (Nat.eq_zero_of_le_zero hν)
        subst h0
        have hconst : (MvPolynomial.aeval (Sum.elim linY (Ztrunc 0)) (h i)).coeff 0 =
            MvPolynomial.eval (Sum.elim y₀ z₀) (h i) := by
          rw [← MvPolynomial.constantCoeff_eq]
          induction (h i) using MvPolynomial.induction_on with
          | C a => simp
          | add P Q hP hQ => simp [map_add, hP, hQ]
          | mul_X P x hP =>
            simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hP]
            cases x with
            | inl k => simp [linY]
            | inr j => simp [Ztrunc]
        rw [hconst, hh0 i]
    | succ n ih =>
      obtain ⟨hSc, hC0, hHigh, hRes⟩ := ih
      let Δpoly : Fin r → MvPolynomial (Fin d) ℤ_[p] := fun j ↦
        ∑ ν ∈ degSet (n + 1), MvPolynomial.monomial ν
          (-∑ i : Fin r, Jinv j i *
            (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h i)).coeff ν)
      have hΔ_coeff : ∀ j ν, (Δpoly j).coeff ν =
          if multiDeg ν = n + 1 then
            -∑ i : Fin r, Jinv j i *
              (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h i)).coeff ν
          else 0 := by
        intro j ν
        simp only [Δpoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hdeg : multiDeg ν = n + 1
        · simp only [hdeg, ↓reduceIte]
          rw [Finset.sum_eq_single ν]
          · simp
          · intro μ _ hne; simp [hne]
          · intro hnot; exact absurd ((hmem_degSet (n + 1) ν).mpr hdeg) hnot
        · simp only [hdeg, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro μ hμ
          have hne : μ ≠ ν := fun h ↦ hdeg (h ▸ (hmem_degSet (n + 1) μ).mp hμ)
          simp [hne]
      have hZsucc : ∀ j, Ztrunc (n + 1) j = Ztrunc n j + Δpoly j := fun _ ↦ rfl
      refine ⟨fun j ν ↦ ?_, fun j ↦ ?_, fun j ν hν ↦ ?_, fun i ν hν ↦ ?_⟩
      · rw [hZsucc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hΔ_coeff]
        refine dvd_add (hSc j ν) ?_
        split_ifs with hdeg
        · refine dvd_neg.mpr (Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _)
          exact hscaled_aeval (h i) (Ztrunc n) hSc ν
        · exact dvd_zero _
      · rw [hZsucc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hC0 j, hΔ_coeff]; simp
      · rw [hZsucc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          hHigh j ν (by omega), hΔ_coeff]
        simp [show multiDeg ν ≠ n + 1 by omega]
      · let e := finSumFinEquiv (m := d) (n := r)
        let P' : MvPolynomial (Fin (d + r)) ℤ_[p] := MvPolynomial.rename e (h i)
        let A : Fin (d + r) → MvPolynomial (Fin d) ℤ_[p] :=
          Sum.elim linY (Ztrunc n) ∘ e.symm
        let Δ : Fin (d + r) → MvPolynomial (Fin d) ℤ_[p] :=
          Sum.elim (fun _ ↦ 0) Δpoly ∘ e.symm
        have hΔ0 : ∀ x μ, multiDeg μ < n + 1 → (Δ x).coeff μ = 0 := by
          intro x μ hμ
          dsimp only [Δ, Function.comp_apply]
          cases hx : e.symm x with
          | inl k => simp
          | inr j => simp [hΔ_coeff, Nat.ne_of_lt hμ]
        have hAΔ_eq : MvPolynomial.aeval (fun x ↦ A x + Δ x) P' =
            MvPolynomial.aeval (Sum.elim linY (Ztrunc (n + 1))) (h i) := by
          rw [MvPolynomial.aeval_rename]
          congr 1; ext x; cases x with
          | inl k => simp [A, Δ, e]
          | inr j => simp [A, Δ, e, hZsucc]
        have hA_eq : MvPolynomial.aeval A P' =
            MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h i) := by
          rw [MvPolynomial.aeval_rename]; congr 1; ext x; simp [A, e]
        have hA0 : (fun y ↦ (A y).coeff 0) = Sum.elim y₀ z₀ ∘ e.symm := by
          ext y; dsimp only [A, Function.comp_apply]
          cases e.symm y with
          | inl k =>
            rw [Sum.elim_inl, Sum.elim_inl]
            dsimp only [linY]
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
              MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            simp
          | inr j => simp [hC0 j]
        rw [← hAΔ_eq, coeff_aeval_add_highDeg (n + 1) (Nat.succ_pos n) P' A Δ hΔ0 ν hν,
          hA_eq, hA0]
        by_cases hdeg : multiDeg ν = n + 1
        · have hsum_eq : ∑ x : Fin (d + r),
              MvPolynomial.eval (Sum.elim y₀ z₀ ∘ e.symm) (MvPolynomial.pderiv x P') *
                (Δ x).coeff ν =
              ∑ j : Fin r, Jz i j * (Δpoly j).coeff ν := by
            rw [← e.sum_comp, Fintype.sum_sum_type]
            have hleft : ∑ k : Fin d,
                MvPolynomial.eval (Sum.elim y₀ z₀ ∘ e.symm)
                  (MvPolynomial.pderiv (e (Sum.inl k)) P') *
                  (Δ (e (Sum.inl k))).coeff ν = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ by simp [Δ]
            rw [hleft, zero_add]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hpderiv : MvPolynomial.pderiv (e (Sum.inr j)) (MvPolynomial.rename e (h i)) =
                MvPolynomial.rename e (MvPolynomial.pderiv (Sum.inr j) (h i)) :=
              MvPolynomial.pderiv_rename e.injective (Sum.inr j) (h i)
            simp only [P', Δ, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, hpderiv,
              MvPolynomial.eval_rename, Jz, Matrix.of_apply]
            congr 1; congr 1; congr 1; funext x; simp
          rw [hsum_eq]
          simp only [hΔ_coeff, hdeg, ↓reduceIte, mul_neg, Finset.sum_neg_distrib,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          have hcollapse : ∑ k : Fin r, ∑ j : Fin r,
              Jz i j * (Jinv j k *
                (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h k)).coeff ν) =
              (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h i)).coeff ν := by
            calc ∑ k : Fin r, ∑ j : Fin r,
                  Jz i j * (Jinv j k *
                    (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h k)).coeff ν)
                = ∑ k : Fin r, (∑ j : Fin r, Jz i j * Jinv j k) *
                    (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h k)).coeff ν := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
              _ = ∑ k : Fin r, (1 : Matrix (Fin r) (Fin r) ℤ_[p]) i k *
                    (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h k)).coeff ν := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  have hk := congrFun (congrFun hJ_right i) k
                  rw [Matrix.mul_apply] at hk
                  rw [hk]
              _ = (MvPolynomial.aeval (Sum.elim linY (Ztrunc n)) (h i)).coeff ν := by
                  rw [Finset.sum_eq_single i]
                  · simp
                  · intro k _ hki; simp [Matrix.one_apply_ne (Ne.symm hki)]
                  · intro hnot; exact absurd (Finset.mem_univ i) hnot
          rw [hcollapse, add_neg_cancel]
        · have hlt : multiDeg ν ≤ n := by omega
          rw [hRes i ν hlt, zero_add]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [hΔ0 x ν (by omega), mul_zero]
  have hstab : ∀ m n : ℕ, m ≤ n → ∀ j ν, multiDeg ν ≤ m →
      (Ztrunc n j).coeff ν = (Ztrunc m j).coeff ν := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _ _; rfl
    | @step k hmk ih =>
      intro j ν hν
      change (Ztrunc k j + ∑ μ ∈ degSet (k + 1), _).coeff ν = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
        Finset.sum_eq_zero, add_zero]
      · exact ih j ν hν
      · intro μ hμ
        have hne : μ ≠ ν := by
          intro hEq; subst hEq
          have hdeg := (hmem_degSet (k + 1) μ).mp hμ
          have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_succ_of_le hmk)
          omega
        simp [MvPolynomial.coeff_monomial, hne]
  let Z : Fin r → MvPowerSeries (Fin d) ℤ_[p] :=
    fun j ν ↦ (Ztrunc (multiDeg ν) j).coeff ν
  have hZ_coeff (j : Fin r) (ν : Fin d →₀ ℕ) :
      MvPowerSeries.coeff ν (Z j) = (Ztrunc (multiDeg ν) j).coeff ν := rfl
  have hZ_scaled : ∀ j, IsScaledSeries s (Z j) := fun j ν ↦ (hinv (multiDeg ν)).1 j ν
  have hZ_const : ∀ j, MvPowerSeries.constantCoeff (Z j) = z₀ j := fun j ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hZ_coeff, multiDeg_zero]
    exact (hinv 0).2.1 j
  have haeval_eq : ∀ (N : ℕ)
      (P : MvPolynomial (Fin d ⊕ Fin r) ℤ_[p]) (ν : Fin d →₀ ℕ),
      multiDeg ν ≤ N →
      MvPowerSeries.coeff ν (MvPolynomial.aeval
        (Sum.elim (fun k ↦ MvPowerSeries.C (y₀ k) + MvPowerSeries.C ((p : ℤ_[p]) ^ s) *
          MvPowerSeries.X k) Z) P) =
      (MvPolynomial.aeval (Sum.elim linY (Ztrunc N)) P).coeff ν := by
    intro N P
    induction P using MvPolynomial.induction_on with
    | C a =>
      intro ν _
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      change MvPowerSeries.coeff ν (MvPowerSeries.C a) = (MvPolynomial.C a).coeff ν
      by_cases hν : ν = 0
      · subst hν; simp
      · simp [MvPowerSeries.coeff_C, MvPolynomial.coeff_C, hν, Ne.symm hν]
    | add P Q hP hQ =>
      intro ν hν
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP ν hν, hQ ν hν]
    | mul_X P x hP =>
      intro ν hν
      rw [map_mul, MvPolynomial.aeval_X, MvPowerSeries.coeff_mul,
        map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hadd := Finset.mem_antidiagonal.mp hy
      have hd1 : multiDeg y.1 ≤ N := by
        have := multiDeg_add y.1 y.2; rw [hadd] at this; omega
      have hd2 : multiDeg y.2 ≤ N := by
        have := multiDeg_add y.1 y.2; rw [hadd] at this; omega
      rw [hP y.1 hd1]; congr 1
      cases x with
      | inl k =>
        simp only [Sum.elim_inl, linY, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPowerSeries.coeff_C, MvPolynomial.coeff_C, MvPowerSeries.coeff_C_mul,
          MvPolynomial.coeff_C_mul, MvPowerSeries.coeff_X, MvPolynomial.coeff_X]
        congr 1
        · by_cases h0 : y.2 = 0 <;> simp [h0, Ne.symm]
        · by_cases h1 : y.2 = Finsupp.single k 1 <;> simp [h1, Ne.symm]
      | inr j =>
        simp only [Sum.elim_inr, hZ_coeff]
        exact (hstab (multiDeg y.2) N hd2 j y.2 le_rfl).symm
  have hZ_vanish : ∀ i, MvPolynomial.aeval
      (Sum.elim (fun k ↦ MvPowerSeries.C (y₀ k) + MvPowerSeries.C ((p : ℤ_[p]) ^ s) *
        MvPowerSeries.X k) Z) (h i) = 0 := by
    intro i; ext ν
    rw [haeval_eq (multiDeg ν) (h i) ν le_rfl, (hinv (multiDeg ν)).2.2.2 i ν le_rfl, map_zero]
  have hZ_lin : ∀ (k : Fin d) (j : Fin r),
      MvPowerSeries.coeff (Finsupp.single k 1) (Z j) =
        -(p : ℤ_[p]) ^ s * ∑ i : Fin r, Jinv j i *
          MvPolynomial.eval (Sum.elim y₀ z₀) (MvPolynomial.pderiv (Sum.inl k) (h i)) := by
    intro k j
    rw [hZ_coeff, multiDeg_single]
    change (Ztrunc 0 j + ∑ ν ∈ degSet 1, _).coeff (Finsupp.single k 1) = _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, (hinv 0).2.2.1 j _ (by simp), zero_add,
      MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (Finsupp.single k 1)]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
      have hres1 : ∀ i : Fin r,
          (MvPolynomial.aeval (Sum.elim linY (Ztrunc 0)) (h i)).coeff (Finsupp.single k 1) =
            (p : ℤ_[p]) ^ s * MvPolynomial.eval (Sum.elim y₀ z₀)
              (MvPolynomial.pderiv (Sum.inl k) (h i)) := by
        intro i
        let e := finSumFinEquiv (m := d) (n := r)
        let P' : MvPolynomial (Fin (d + r)) ℤ_[p] := MvPolynomial.rename e (h i)
        let A : Fin (d + r) → MvPolynomial (Fin d) ℤ_[p] :=
          (fun x ↦ MvPolynomial.C (Sum.elim y₀ z₀ x)) ∘ e.symm
        let Δ : Fin (d + r) → MvPolynomial (Fin d) ℤ_[p] :=
          Sum.elim (fun l ↦ MvPolynomial.C ((p : ℤ_[p]) ^ s) * MvPolynomial.X l)
            (fun _ ↦ 0) ∘
            e.symm
        have hΔ0 : ∀ x μ, multiDeg μ < 1 → (Δ x).coeff μ = 0 := by
          intro x μ hμ
          have hμ0 : μ = 0 := eq_zero_of_multiDeg_eq_zero (by omega)
          subst hμ0; dsimp only [Δ, Function.comp_apply]
          cases e.symm x with
          | inl l => rw [Sum.elim_inl, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]; simp
          | inr j' => simp
        have hAΔ : MvPolynomial.aeval (fun x ↦ A x + Δ x) P' =
            MvPolynomial.aeval (Sum.elim linY (Ztrunc 0)) (h i) := by
          rw [MvPolynomial.aeval_rename]; congr 1; ext x; cases x with
          | inl l => simp [A, Δ, e, linY]
          | inr j' => simp [A, Δ, e, Ztrunc]
        have hA0 : (fun y ↦ (A y).coeff 0) = Sum.elim y₀ z₀ ∘ e.symm := by
          ext y; simp [A]
        have hAC : (MvPolynomial.aeval A P').coeff (Finsupp.single k 1) = 0 := by
          have : MvPolynomial.aeval A P' =
              MvPolynomial.C (MvPolynomial.eval (Sum.elim y₀ z₀) (h i)) := by
            rw [MvPolynomial.aeval_rename]
            induction (h i) using MvPolynomial.induction_on with
            | C a => simp
            | add P Q hP hQ => simp [map_add, hP, hQ]
            | mul_X P x hP => simp [map_mul, hP, A, e]
          rw [this, MvPolynomial.coeff_C]
          simp [Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)]
        rw [← hAΔ, coeff_aeval_add_highDeg 1 le_rfl P' A Δ hΔ0 _ (by simp), hAC, zero_add, hA0,
          ← e.sum_comp, Fintype.sum_sum_type]
        have hright : ∑ j' : Fin r,
            MvPolynomial.eval (Sum.elim y₀ z₀ ∘ e.symm)
              (MvPolynomial.pderiv (e (Sum.inr j')) P') *
              (Δ (e (Sum.inr j'))).coeff (Finsupp.single k 1) = 0 :=
          Finset.sum_eq_zero fun j' _ ↦ by simp [Δ]
        rw [hright, add_zero, Finset.sum_eq_single k]
        · have hpderiv : MvPolynomial.pderiv (e (Sum.inl k)) (MvPolynomial.rename e (h i)) =
              MvPolynomial.rename e (MvPolynomial.pderiv (Sum.inl k) (h i)) :=
            MvPolynomial.pderiv_rename e.injective (Sum.inl k) (h i)
          simp only [P', Δ, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, hpderiv,
            MvPolynomial.eval_rename, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ↓reduceIte,
            mul_one]
          rw [mul_comm]; congr 1; congr 1; congr 1; funext x; simp
        · intro l _ hlk
          simp only [Δ, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
            MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne : Finsupp.single l 1 ≠ Finsupp.single k 1 := fun hEq ↦
            hlk ((Finsupp.single_left_inj one_ne_zero).mp hEq)
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [neg_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Jinv j i * ((MvPolynomial.aeval (Sum.elim linY (Ztrunc 0))) (h i)).coeff
          (Finsupp.single k 1) = _
      rw [hres1 i]; ring
    · intro μ _ hne; simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
    · intro hnot; exact absurd ((hmem_degSet 1 _).mpr (by simp)) hnot
  have huniq : ∀ (u : Fin d → ℤ_[p]) (z : Fin r → ℤ_[p]),
      (∀ j, (p : ℤ_[p]) ∣ (z j - z₀ j)) →
      (∀ i, MvPolynomial.eval
        (Sum.elim (fun k ↦ y₀ k + (p : ℤ_[p]) ^ s * u k) z) (h i) = 0) →
      ∀ j, z j = evalScaled (Z j) u := by
    intro u z hz hhz
    let y : Fin d → ℤ_[p] := fun k ↦ y₀ k + (p : ℤ_[p]) ^ s * u k
    let z₂ : Fin r → ℤ_[p] := fun j ↦ evalScaled (Z j) u
    have hy_mod : ∀ k, (p : ℤ_[p]) ∣ (y k - y₀ k) := fun k ↦ by
      simpa [y] using (dvd_pow_self (p : ℤ_[p]) (by omega : s ≠ 0)).mul_right (u k)
    have hz₂_mod : ∀ j, (p : ℤ_[p]) ∣ (z₂ j - z₀ j) := fun j ↦ by
      have hs' := dvd_evalScaled_sub_constantCoeff hs (hZ_scaled j) u
      rw [hZ_const j] at hs'
      exact (dvd_pow_self (p : ℤ_[p]) (by omega : s ≠ 0)).trans hs'
    have hhz₂ : ∀ i, MvPolynomial.eval (Sum.elim y z₂) (h i) = 0 := by
      intro i
      let e := finSumFinEquiv (m := d) (n := r)
      have hW : ∀ x : Fin (d + r), IsScaledSeries s
          ((Sum.elim (fun k ↦ MvPowerSeries.C (y₀ k) + MvPowerSeries.C ((p : ℤ_[p]) ^ s) *
            MvPowerSeries.X k) Z) (e.symm x)) := by
        intro x; cases e.symm x with
        | inl k => exact (isScaledSeries_C (y₀ k)).add (isScaledSeries_pow_mul_X k)
        | inr j => exact hZ_scaled j
      have hev := evalScaled_aeval hs (MvPolynomial.rename e (h i)) hW u
      have hlhs : MvPolynomial.aeval (fun x ↦
          Sum.elim (fun k ↦ MvPowerSeries.C (y₀ k) + MvPowerSeries.C ((p : ℤ_[p]) ^ s) *
            MvPowerSeries.X k) Z (e.symm x)) (MvPolynomial.rename e (h i)) = 0 := by
        rw [MvPolynomial.aeval_rename]
        convert hZ_vanish i using 2
        ext x; simp [e]
      rw [hlhs, evalScaled_zero, MvPolynomial.eval_rename] at hev
      rw [← hev.symm]
      refine congrArg (fun f ↦ MvPolynomial.eval f (h i)) (funext fun x ↦ ?_)
      cases x with
      | inl k =>
        dsimp only [y, Function.comp_apply]
        rw [Sum.elim_inl, Equiv.symm_apply_apply, Sum.elim_inl,
          evalScaled_add hs (isScaledSeries_C (y₀ k))
            (isScaledSeries_pow_mul_X k), evalScaled_C, evalScaled_pow_mul_X]
      | inr j => simp [z₂, e]
    have hM_exists : ∀ i : Fin r, ∃ M : Fin r → ℤ_[p],
        ∑ j : Fin r, (Jz i j + (p : ℤ_[p]) * M j) * (z j - z₂ j) = 0 := by
      intro i
      obtain ⟨M, hM⟩ :=
        eval_sub_eq_linear_add_p_mul (h i) y y₀ z z₂ z₀ hy_mod hz hz₂_mod
      rw [hhz i, hhz₂ i, sub_self] at hM
      exact ⟨M, hM.symm⟩
    choose M hM using hM_exists
    let A : Matrix (Fin r) (Fin r) ℤ_[p] := Matrix.of fun i j ↦ Jz i j + (p : ℤ_[p]) * M i j
    have hAv : A *ᵥ (z - z₂) = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply]
      exact hM i
    have hJA : Jinv * A = 1 + (p : ℤ_[p]) • (Jinv * Matrix.of M) := by
      have hA_eq : A = Jz + (p : ℤ_[p]) • Matrix.of M := by ext i j; simp [A]
      rw [hA_eq, Matrix.mul_add, hJ, Matrix.mul_smul]
    have hJA_v : (1 + (p : ℤ_[p]) • (Jinv * Matrix.of M)) *ᵥ (z - z₂) = 0 := by
      rw [← hJA, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
    have hdet : (1 + (p : ℤ_[p]) • (Jinv * Matrix.of M)).det ≠ 0 :=
      det_one_add_p_mul_ne_zero (Jinv * Matrix.of M)
    have hadj : (1 + (p : ℤ_[p]) • (Jinv * Matrix.of M)).det • (z - z₂) = 0 := by
      have h1 := Matrix.adjugate_mul (1 + (p : ℤ_[p]) • (Jinv * Matrix.of M))
      have h2 := congrArg (fun B ↦ B *ᵥ (z - z₂)) h1
      rw [← Matrix.mulVec_mulVec, hJA_v, Matrix.mulVec_zero, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h2
      exact h2.symm
    intro j
    have hj := congrFun hadj j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, mul_eq_zero] at hj
    exact sub_eq_zero.mp (hj.resolve_left hdet)
  exact ⟨Z, hZ_scaled, hZ_const, hZ_vanish, hZ_lin, huniq⟩

end ImplicitFunction

end PaperLib.NumberTheory.Padics.ScaledSeries
