module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Power Series Homomorphisms and Formal Automorphisms

This module provides reusable infrastructure for multivariate formal power series homomorphisms
`MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` and formal automorphisms of `MvPowerSeries (Fin n) k`
of the form `X i ↦ X i + h i` where every `h i` has order at least `2`.

## Main results

* `AlgebraicGeometry.CurveParametrization.mem_ker_constantCoeff_pow_of_coeff_eq_zero`:
  a multivariate power series whose coefficients vanish below total degree `N` belongs to the
  `N`-th power of the kernel of `MvPowerSeries.constantCoeff`.
* `AlgebraicGeometry.CurveParametrization.map_ker_constantCoeff_pow_le`:
  a `k`-algebra homomorphism `MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` mapping every `X i`
  to zero constant coefficient sends `(ker constantCoeff)^N` into `(Ideal.span {PowerSeries.X})^N`.
* `AlgebraicGeometry.CurveParametrization.algHom_eq_of_eqOn_X`:
  two `k`-algebra homomorphisms `MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` mapping every `X i`
  to zero constant coefficient and agreeing on every `X i` are equal.
* `AlgebraicGeometry.CurveParametrization.algHomOfLocalParam`:
  construction of a `k`-algebra homomorphism `MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` from a
  family of univariate power series with zero constant coefficient.
* `AlgebraicGeometry.CurveParametrization.substAlgEquivOfOrderGeTwo`:
  the formal inverse function theorem for `X i + h i` with `h i` of order at least `2`.

All declarations in this file use standard Lean axioms.
-/

public section

namespace AlgebraicGeometry.CurveParametrization

private theorem decomposes_sum_X_mul {n : ℕ} {R : Type*} [CommRing R]
    {f : MvPowerSeries (Fin n) R} (hf0 : f.coeff 0 = 0) :
    ∃ g : Fin n → MvPowerSeries (Fin n) R,
      (f = ∑ i : Fin n, MvPowerSeries.X i * g i) ∧
        ∀ i (γ : Fin n →₀ ℕ), (g i).coeff γ =
          if ∀ j < i, γ j = 0 then f.coeff (γ + Finsupp.single i 1) else 0 := by
  let g : Fin n → MvPowerSeries (Fin n) R := fun i γ ↦
    if ∀ j < i, γ j = 0 then f.coeff (γ + Finsupp.single i 1) else 0
  have hg_coeff (i : Fin n) (γ : Fin n →₀ ℕ) : (g i).coeff γ =
      if ∀ j < i, γ j = 0 then f.coeff (γ + Finsupp.single i 1) else 0 := rfl
  refine ⟨g, ?_, hg_coeff⟩
  ext β
  rw [map_sum]
  have hterm (i : Fin n) : (MvPowerSeries.X i * g i).coeff β =
      if β i ≠ 0 ∧ ∀ j < i, β j = 0 then f.coeff β else 0 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
    have hle : Finsupp.single i 1 ≤ β ↔ β i ≠ 0 := by
      rw [Finsupp.single_le_iff]
      omega
    have hsub_iff :
        (∀ j < i, ((β - Finsupp.single i 1 : Fin n →₀ ℕ) j = 0)) ↔ ∀ j < i, β j = 0 := by
      refine forall₂_congr fun j hj ↦ ?_
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.ne_of_lt hj), tsub_zero]
    by_cases h1 : Finsupp.single i 1 ≤ β
    · rw [ite_eq_left h1, hg_coeff, if_congr hsub_iff rfl rfl, tsub_add_cancel_of_le h1]
      by_cases h2 : ∀ j < i, β j = 0
      · rw [ite_eq_left h2, ite_eq_left ⟨hle.mp h1, h2⟩]
      · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2)]
    · rw [ite_eq_right h1, ite_eq_right]
      intro h
      exact h1 (hle.mpr h.1)
  simp_rw [hterm]
  by_cases hβ : β = 0
  · subst hβ
    simp [hf0]
  · have hS : (Finset.univ.filter fun i : Fin n ↦ β i ≠ 0).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      apply hβ
      ext i
      simpa using hne (Finset.mem_univ i)
    set i₀ := (Finset.univ.filter fun i : Fin n ↦ β i ≠ 0).min' hS
    have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ β i ≠ 0 := Finset.min'_mem _ hS
    have hi₀_ne : β i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_min : ∀ j < i₀, β j = 0 := by
      intro j hj
      by_contra hne
      have hj_mem : j ∈ Finset.univ.filter fun i : Fin n ↦ β i ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact (Finset.min'_le _ j hj_mem).not_gt hj
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left ⟨hi₀_ne, hi₀_min⟩]
    · intro i _ hii₀
      rw [ite_eq_right]
      rintro ⟨hi_ne, hi_min⟩
      have hi_mem : i ∈ Finset.univ.filter fun j : Fin n ↦ β j ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne⟩
      have hle : i₀ ≤ i := Finset.min'_le _ i hi_mem
      exact hi₀_ne (hi_min i₀ (lt_of_le_of_ne hle hii₀.symm))
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot

/-- A multivariate power series whose coefficients vanish below total degree `N` belongs to the
`N`-th power of the kernel of `MvPowerSeries.constantCoeff`. -/
theorem mem_ker_constantCoeff_pow_of_coeff_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    {f : MvPowerSeries (Fin n) R} {N : ℕ}
    (hf : ∀ β : Fin n →₀ ℕ, β.degree < N → f.coeff β = 0) :
    f ∈ (RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) R →+* R)) ^ N := by
  induction N generalizing f with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ N ih =>
    have hf0 : f.coeff 0 = 0 := hf 0 (by simp)
    obtain ⟨g, hg_eq, hg_coeff⟩ := decomposes_sum_X_mul hf0
    rw [hg_eq, pow_succ']
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    refine Ideal.mul_mem_mul ?_ (ih fun γ hγ ↦ ?_)
    · rw [RingHom.mem_ker, MvPowerSeries.constantCoeff_X]
    · rw [hg_coeff i γ]
      split_ifs with hmin
      · apply hf
        rw [map_add, Finsupp.degree_single]
        omega
      · rfl

/-- A `k`-algebra homomorphism `MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` mapping every `X i`
to a series with zero constant coefficient maps `(ker constantCoeff) ^ N` into
`(Ideal.span {PowerSeries.X}) ^ N`. -/
theorem map_ker_constantCoeff_pow_le {n : ℕ} {k : Type*} [Field k]
    (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k)
    (hφ : ∀ i : Fin n, PowerSeries.constantCoeff (φ (MvPowerSeries.X i)) = 0) (N : ℕ) :
    Ideal.map φ
        ((RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) k →+* k)) ^ N) ≤
      (Ideal.span ({PowerSeries.X} : Set (PowerSeries k))) ^ N := by
  have h1 :
      Ideal.map φ
          (RingHom.ker (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) k →+* k)) ≤
        Ideal.span ({PowerSeries.X} : Set (PowerSeries k)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap]
    have hf0 : f.coeff 0 = 0 := by simpa using RingHom.mem_ker.mp hf
    obtain ⟨g, hg_eq, _⟩ := decomposes_sum_X_mul hf0
    rw [hg_eq, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    exact hφ i
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono h1 N

/-- Elementwise corollary of `map_ker_constantCoeff_pow_le`: if all coefficients of `f` of total
degree `< N` vanish, then `φ f ∈ (Ideal.span {PowerSeries.X}) ^ N`. -/
theorem map_mem_span_X_pow_of_coeff_eq_zero {n : ℕ} {k : Type*} [Field k]
    (φ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k)
    (hφ : ∀ i : Fin n, PowerSeries.constantCoeff (φ (MvPowerSeries.X i)) = 0)
    {f : MvPowerSeries (Fin n) k} {N : ℕ}
    (hf : ∀ β : Fin n →₀ ℕ, β.degree < N → f.coeff β = 0) :
    φ f ∈ (Ideal.span ({PowerSeries.X} : Set (PowerSeries k))) ^ N :=
  map_ker_constantCoeff_pow_le φ hφ N
    (Ideal.mem_map_of_mem φ (mem_ker_constantCoeff_pow_of_coeff_eq_zero hf))

/-- Two `k`-algebra homomorphisms `MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` mapping every
`X i` to zero constant coefficient and agreeing on every `X i` are equal. -/
theorem algHom_eq_of_eqOn_X {n : ℕ} {k : Type*} [Field k]
    {φ ψ : MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k}
    (hφ : ∀ i : Fin n, PowerSeries.constantCoeff (φ (MvPowerSeries.X i)) = 0)
    (hψ : ∀ i : Fin n, PowerSeries.constantCoeff (ψ (MvPowerSeries.X i)) = 0)
    (heq : ∀ i : Fin n, φ (MvPowerSeries.X i) = ψ (MvPowerSeries.X i)) :
    φ = ψ := by
  ext1 f
  refine PowerSeries.ext fun m ↦ ?_
  rw [← sub_eq_zero, ← map_sub]
  set N := m + 1
  let p : MvPolynomial (Fin n) k := f.truncTotal N
  have hp_eq : φ (p : MvPowerSeries (Fin n) k) = ψ (p : MvPowerSeries (Fin n) k) := by
    have hcomp : φ.comp (MvPolynomial.coeToMvPowerSeries.algHom k) =
        ψ.comp (MvPolynomial.coeToMvPowerSeries.algHom k) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp [MvPolynomial.coeToMvPowerSeries.algHom_apply, heq i]
    have hp' := congrArg (fun (α : MvPolynomial (Fin n) k →ₐ[k] PowerSeries k) ↦ α p) hcomp
    simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using hp'
  have hrem : ∀ β : Fin n →₀ ℕ, β.degree < N →
      (f - (p : MvPowerSeries (Fin n) k)).coeff β = 0 := by
    intro β hβ
    rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal f hβ, sub_self]
  have hmem_φ := map_mem_span_X_pow_of_coeff_eq_zero φ hφ hrem
  have hmem_ψ := map_mem_span_X_pow_of_coeff_eq_zero ψ hψ hrem
  have hmem : φ f - ψ f ∈ (Ideal.span ({PowerSeries.X} : Set (PowerSeries k))) ^ N := by
    have hsub : φ f - ψ f =
        φ (f - (p : MvPowerSeries (Fin n) k)) - ψ (f - (p : MvPowerSeries (Fin n) k)) := by
      simp [map_sub, hp_eq]
    rw [hsub]
    exact Ideal.sub_mem _ hmem_φ hmem_ψ
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hmem
  exact hmem m (Nat.lt_succ_self m)

/-- Construct a `k`-algebra homomorphism `MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k` sending
`MvPowerSeries.X i` to `a i`, given `PowerSeries.constantCoeff (a i) = 0` for all `i`. -/
noncomputable def algHomOfLocalParam {n : ℕ} {k : Type*} [Field k]
    {a : Fin n → PowerSeries k}
    (ha : ∀ i : Fin n, PowerSeries.constantCoeff (a i) = 0) :
    MvPowerSeries (Fin n) k →ₐ[k] PowerSeries k :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero ha)

/-- Evaluating `algHomOfLocalParam ha` at `MvPowerSeries.X i` returns `a i`. -/
@[simp]
theorem algHomOfLocalParam_X {n : ℕ} {k : Type*} [Field k]
    {a : Fin n → PowerSeries k}
    (ha : ∀ i : Fin n, PowerSeries.constantCoeff (a i) = 0) (i : Fin n) :
    algHomOfLocalParam ha (MvPowerSeries.X i) = a i :=
  MvPowerSeries.substAlgHom_X _ i

/-- Evaluating `algHomOfLocalParam ha` at a multivariate power series `f` agrees with
`MvPowerSeries.subst a f`. -/
theorem algHomOfLocalParam_apply {n : ℕ} {k : Type*} [Field k]
    {a : Fin n → PowerSeries k}
    (ha : ∀ i : Fin n, PowerSeries.constantCoeff (a i) = 0)
    (f : MvPowerSeries (Fin n) k) :
    algHomOfLocalParam ha f = MvPowerSeries.subst a f :=
  MvPowerSeries.substAlgHom_apply _ f

private theorem degree_le_order_prod_pow {n : ℕ} {k : Type*} [Field k]
    {a : Fin n → MvPowerSeries (Fin n) k} (ha : ∀ i, (a i).constantCoeff = 0)
    (γ : Fin n →₀ ℕ) :
    (γ.degree : ℕ∞) ≤ (γ.prod fun s e ↦ (a s) ^ e).order := by
  have h1 : ∀ s, (1 : ℕ∞) ≤ (a s).order := fun s ↦
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (ha s)
  calc
    (γ.degree : ℕ∞) = ∑ s ∈ γ.support, (γ s : ℕ∞) := by
      rw [Finsupp.degree_apply, Nat.cast_sum]
    _ = ∑ s ∈ γ.support, (γ s) • (1 : ℕ∞) := by simp [nsmul_eq_mul]
    _ ≤ ∑ s ∈ γ.support, (γ s) • (a s).order :=
      Finset.sum_le_sum fun s _ ↦ nsmul_le_nsmul_right (h1 s) (γ s)
    _ ≤ ∑ s ∈ γ.support, ((a s) ^ (γ s)).order :=
      Finset.sum_le_sum fun s _ ↦ MvPowerSeries.le_order_pow (γ s)
    _ ≤ (∏ s ∈ γ.support, (a s) ^ (γ s)).order := MvPowerSeries.le_order_prod _ _
    _ = (γ.prod fun s e ↦ (a s) ^ e).order := rfl

private theorem exists_single_of_degree_eq_one {n : ℕ} {γ : Fin n →₀ ℕ}
    (hγ : γ.degree = 1) : ∃ s : Fin n, γ = Finsupp.single s 1 := by
  have hne : γ ≠ 0 := fun h ↦ by simp [h] at hγ
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hs1 : 1 ≤ γ s := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs)
  have hle : Finsupp.single s 1 ≤ γ := Finsupp.single_le_iff.mpr hs1
  refine ⟨s, ?_⟩
  have hdeg : (γ - Finsupp.single s 1).degree = 0 := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, hγ] at this
    omega
  have hzero : γ - Finsupp.single s 1 = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hpos : 0 < (γ - Finsupp.single s 1 : Fin n →₀ ℕ) t :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
    have hle_sum : (γ - Finsupp.single s 1 : Fin n →₀ ℕ) t ≤ (γ - Finsupp.single s 1).degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht
    omega
  exact (tsub_eq_zero_iff_le.mp hzero).antisymm hle

private theorem order_prod_pow_sub_ge {n M : ℕ} {k : Type*} [Field k]
    {a b : Fin n → MvPowerSeries (Fin n) k}
    (ha : ∀ i, (a i).constantCoeff = 0) (hb : ∀ i, (b i).constantCoeff = 0)
    (hab : ∀ i (β : Fin n →₀ ℕ), β.degree < M → (a i - b i).coeff β = 0) :
    ∀ d : ℕ, 1 ≤ d → ∀ γ : Fin n →₀ ℕ, γ.degree = d →
      ((M + (d - 1) : ℕ) : ℕ∞) ≤
        ((γ.prod fun s e ↦ (a s) ^ e) - (γ.prod fun s e ↦ (b s) ^ e)).order := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro γ hγ
    obtain ⟨s, rfl⟩ := exists_single_of_degree_eq_one hγ
    simp only [Nat.sub_self, add_zero, Finsupp.prod_single_index, pow_zero, pow_one]
    exact MvPowerSeries.nat_le_order (hab s)
  | succ d hd ih =>
    intro γ hγ
    have hne : γ ≠ 0 := fun h ↦ by simp [h] at hγ
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hle : Finsupp.single s 1 ≤ γ :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hs))
    set γ' := γ - Finsupp.single s 1
    have hsum : γ = Finsupp.single s 1 + γ' :=
      (tsub_add_cancel_of_le hle).symm.trans (add_comm _ _)
    have hdeg' : γ'.degree = d := by
      have h1 := congrArg Finsupp.degree hsum
      rw [map_add, Finsupp.degree_single, hγ] at h1
      omega
    have hPa : (γ.prod fun t e ↦ (a t) ^ e) = a s * (γ'.prod fun t e ↦ (a t) ^ e) := by
      rw [hsum, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      rw [Finsupp.prod_single_index (h := fun t e ↦ (a t) ^ e) (pow_zero _), pow_one]
    have hPb : (γ.prod fun t e ↦ (b t) ^ e) = b s * (γ'.prod fun t e ↦ (b t) ^ e) := by
      rw [hsum, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      rw [Finsupp.prod_single_index (h := fun t e ↦ (b t) ^ e) (pow_zero _), pow_one]
    have hdecomp :
        (γ.prod fun t e ↦ (a t) ^ e) - (γ.prod fun t e ↦ (b t) ^ e) =
          (a s - b s) * (γ'.prod fun t e ↦ (a t) ^ e) +
            b s * ((γ'.prod fun t e ↦ (a t) ^ e) - (γ'.prod fun t e ↦ (b t) ^ e)) := by
      rw [hPa, hPb]
      ring
    rw [hdecomp, Nat.add_sub_cancel]
    have hord1 : ((M + d : ℕ) : ℕ∞) ≤ ((a s - b s) * (γ'.prod fun t e ↦ (a t) ^ e)).order := by
      have hdiff : (M : ℕ∞) ≤ (a s - b s).order := MvPowerSeries.nat_le_order (hab s)
      have hprod : (d : ℕ∞) ≤ (γ'.prod fun t e ↦ (a t) ^ e).order :=
        hdeg' ▸ degree_le_order_prod_pow ha γ'
      calc
        ((M + d : ℕ) : ℕ∞) = (M : ℕ∞) + (d : ℕ∞) := by push_cast; rfl
        _ ≤ (a s - b s).order + (γ'.prod fun t e ↦ (a t) ^ e).order := add_le_add hdiff hprod
        _ ≤ ((a s - b s) * (γ'.prod fun t e ↦ (a t) ^ e)).order := MvPowerSeries.le_order_mul
    have hord2 : ((M + d : ℕ) : ℕ∞) ≤
        (b s * ((γ'.prod fun t e ↦ (a t) ^ e) - (γ'.prod fun t e ↦ (b t) ^ e))).order := by
      have hb1 : (1 : ℕ∞) ≤ (b s).order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hb s)
      have hrec := ih γ' hdeg'
      have heq : M + d = 1 + (M + (d - 1)) := by omega
      calc
        ((M + d : ℕ) : ℕ∞) = (1 : ℕ∞) + ((M + (d - 1) : ℕ) : ℕ∞) := by
          rw [heq]; push_cast; rfl
        _ ≤ (b s).order + ((γ'.prod fun t e ↦ (a t) ^ e) - (γ'.prod fun t e ↦ (b t) ^ e)).order :=
          add_le_add hb1 hrec
        _ ≤ _ := MvPowerSeries.le_order_mul
    exact le_trans (le_min hord1 hord2) MvPowerSeries.min_order_le_add

private theorem coeff_subst_sub_eq_zero {n M : ℕ} {k : Type*} [Field k]
    {a b : Fin n → MvPowerSeries (Fin n) k}
    (ha : ∀ i, (a i).constantCoeff = 0) (hb : ∀ i, (b i).constantCoeff = 0)
    (hab : ∀ i (β : Fin n →₀ ℕ), β.degree < M → (a i - b i).coeff β = 0)
    {f : MvPowerSeries (Fin n) k} (hf : ∀ γ : Fin n →₀ ℕ, γ.degree < 2 → f.coeff γ = 0)
    {β : Fin n →₀ ℕ} (hβ : β.degree < M + 1) :
    (f.subst a - f.subst b).coeff β = 0 := by
  have has : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  have hbs : MvPowerSeries.HasSubst b := MvPowerSeries.hasSubst_of_constantCoeff_zero hb
  rw [map_sub, MvPowerSeries.coeff_subst has, MvPowerSeries.coeff_subst hbs,
    ← finsum_sub_distrib (MvPowerSeries.coeff_subst_finite has f β)
      (MvPowerSeries.coeff_subst_finite hbs f β)]
  refine finsum_eq_zero_of_forall_eq_zero fun γ ↦ ?_
  rw [← smul_sub, ← map_sub]
  by_cases hγ : γ.degree < 2
  · rw [hf γ hγ, zero_smul]
  · have hγ2 : 2 ≤ γ.degree := not_lt.mp hγ
    have hord := order_prod_pow_sub_ge ha hb hab γ.degree (by omega) γ rfl
    have hlt : (β.degree : ℕ∞) <
        ((γ.prod fun s e ↦ (a s) ^ e) - (γ.prod fun s e ↦ (b s) ^ e)).order := by
      refine lt_of_lt_of_le ?_ hord
      exact Nat.cast_lt.mpr (by omega)
    rw [MvPowerSeries.coeff_of_lt_order hlt, smul_zero]

private theorem exists_left_inv_of_order_ge_two {n : ℕ} {k : Type*} [Field k]
    {h : Fin n → MvPowerSeries (Fin n) k}
    (hh : ∀ i (β : Fin n →₀ ℕ), β.degree < 2 → (h i).coeff β = 0) :
    ∃ g : Fin n → MvPowerSeries (Fin n) k,
      (∀ i, (g i).constantCoeff = 0) ∧
        ∀ i, g i + (h i).subst g = MvPowerSeries.X i := by
  let G : ℕ → Fin n → MvPowerSeries (Fin n) k :=
    Nat.rec MvPowerSeries.X fun _ prev i ↦ MvPowerSeries.X i - (h i).subst prev
  have hG0 : ∀ m i, (G m i).constantCoeff = 0 := by
    intro m
    induction m with
    | zero => intro i; exact MvPowerSeries.constantCoeff_X i
    | succ m ih =>
      intro i
      change (MvPowerSeries.X i - (h i).subst (G m)).constantCoeff = 0
      rw [map_sub, MvPowerSeries.constantCoeff_X, zero_sub, neg_eq_zero]
      exact MvPowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.hasSubst_of_constantCoeff_zero ih) ih (hh i 0 (by simp))
  have hGdiff : ∀ m i (β : Fin n →₀ ℕ), β.degree < m + 2 → (G (m + 1) i - G m i).coeff β = 0 := by
    intro m
    induction m with
    | zero =>
      intro i β hβ
      have hG1 : G 1 i - G 0 i = -h i := by
        change (MvPowerSeries.X i - (h i).subst MvPowerSeries.X) - MvPowerSeries.X i = -h i
        rw [MvPowerSeries.subst_self, id_eq, sub_sub_cancel_left]
      rw [Nat.zero_add, hG1, map_neg, hh i β hβ, neg_zero]
    | succ m ih =>
      intro i β hβ
      have hdiff : G (m + 2) i - G (m + 1) i = -((h i).subst (G (m + 1)) - (h i).subst (G m)) := by
        change (MvPowerSeries.X i - (h i).subst (G (m + 1))) -
          (MvPowerSeries.X i - (h i).subst (G m)) = _
        abel
      rw [hdiff, map_neg,
        coeff_subst_sub_eq_zero (M := m + 2) (hG0 (m + 1)) (hG0 m) ih (hh i) hβ, neg_zero]
  have hGstab : ∀ m k' i (β : Fin n →₀ ℕ), m ≤ k' → β.degree ≤ m →
      (G k' i).coeff β = (G m i).coeff β := by
    intro m k' i β hmk hdeg
    induction k', hmk using Nat.le_induction with
    | base => rfl
    | succ k' hmk ih =>
      have := hGdiff k' i β (by omega)
      rw [map_sub, sub_eq_zero] at this
      exact this.trans ih
  let gInf : Fin n → MvPowerSeries (Fin n) k := fun i β ↦ (G β.degree i).coeff β
  have hgInf_const : ∀ i, (gInf i).constantCoeff = 0 := by
    intro i
    change (G (0 : Fin n →₀ ℕ).degree i).coeff 0 = 0
    rw [map_zero]
    exact hG0 0 i
  have hgInf_stab : ∀ m i (β : Fin n →₀ ℕ), β.degree ≤ m →
      (gInf i - G m i).coeff β = 0 := by
    intro m i β hβ
    rw [map_sub, sub_eq_zero]
    change (G β.degree i).coeff β = (G m i).coeff β
    exact (hGstab β.degree m i β hβ le_rfl).symm
  refine ⟨gInf, hgInf_const, fun i ↦ ?_⟩
  refine add_eq_of_eq_sub ?_
  ext β
  set m := β.degree
  have h1 : (gInf i).coeff β = (G (m + 1) i).coeff β := by
    change (G m i).coeff β = (G (m + 1) i).coeff β
    exact (hGstab m (m + 1) i β (Nat.le_succ m) le_rfl).symm
  have h2 : ((h i).subst gInf - (h i).subst (G m)).coeff β = 0 := by
    refine coeff_subst_sub_eq_zero (M := m + 1) hgInf_const (hG0 m) ?_ (hh i) (by omega)
    intro j γ hγ
    exact hgInf_stab m j γ (Nat.lt_succ_iff.mp hγ)
  rw [map_sub, sub_eq_zero] at h2
  have hGm : G (m + 1) i = MvPowerSeries.X i - (h i).subst (G m) := rfl
  change (gInf i).coeff β = (MvPowerSeries.X i - (h i).subst gInf).coeff β
  rw [h1, hGm, map_sub, ← h2, ← map_sub]

private theorem substAlgHom_comp_eq_id {n : ℕ} {k : Type*} [Field k]
    {a b : Fin n → MvPowerSeries (Fin n) k}
    (ha : MvPowerSeries.HasSubst a) (hb : MvPowerSeries.HasSubst b)
    (hcomp : ∀ i : Fin n, MvPowerSeries.substAlgHom hb (a i) = MvPowerSeries.X i) :
    (MvPowerSeries.substAlgHom hb).comp (MvPowerSeries.substAlgHom ha) =
      AlgHom.id k (MvPowerSeries (Fin n) k) := by
  ext1 f
  rw [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply,
    MvPowerSeries.substAlgHom_comp_substAlgHom_apply, MvPowerSeries.substAlgHom_apply]
  have hfun : (fun i ↦ MvPowerSeries.substAlgHom hb (a i)) = MvPowerSeries.X := funext hcomp
  rw [hfun, MvPowerSeries.subst_self, id_eq]

private theorem coeff_subst_lt_two {n : ℕ} {k : Type*} [Field k]
    {g : Fin n → MvPowerSeries (Fin n) k}
    (hg : ∀ i : Fin n, (g i).constantCoeff = 0)
    (hg_has : MvPowerSeries.HasSubst g)
    {f : MvPowerSeries (Fin n) k}
    (hf : ∀ β : Fin n →₀ ℕ, β.degree < 2 → f.coeff β = 0)
    {β : Fin n →₀ ℕ} (hβ : β.degree < 2) :
    (f.subst g).coeff β = 0 := by
  have hord_g : (1 : ℕ∞) ≤ ⨅ j, (g j).order :=
    le_iInf fun j ↦ MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hg j)
  have hord_f : (2 : ℕ∞) ≤ f.order := MvPowerSeries.nat_le_order hf
  have hord_sub : (2 : ℕ∞) ≤ (f.subst g).order := by
    refine le_trans ?_ (MvPowerSeries.le_order_subst hg_has f)
    calc
      (2 : ℕ∞) = (1 : ℕ∞) * (2 : ℕ∞) := (one_mul _).symm
      _ ≤ (⨅ j, (g j).order) * f.order := mul_le_mul' hord_g hord_f
  exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hβ) hord_sub)

private theorem algEquiv_of_left_invs {A : Type*} {R : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (φ ψ χ : A →ₐ[R] A) (hψφ : ψ.comp φ = AlgHom.id R A)
    (hχψ : χ.comp ψ = AlgHom.id R A) :
    ∃ σ : A ≃ₐ[R] A, ∀ x : A, σ.symm x = φ x := by
  have hχ_eq_φ : χ = φ := by
    calc
      χ = χ.comp (AlgHom.id R A) := (AlgHom.comp_id χ).symm
      _ = χ.comp (ψ.comp φ) := by rw [hψφ]
      _ = (χ.comp ψ).comp φ := (AlgHom.comp_assoc χ ψ φ).symm
      _ = (AlgHom.id R A).comp φ := by rw [hχψ]
      _ = φ := AlgHom.id_comp φ
  have hφψ : φ.comp ψ = AlgHom.id R A := by rw [← hχ_eq_φ, hχψ]
  exact ⟨AlgEquiv.ofAlgHom ψ φ hψφ hφψ, fun _ ↦ rfl⟩

/-- Formal inverse function theorem for `MvPowerSeries (Fin n) k`: given `h` with all
coefficients of total degree `< 2` vanishing, there is a `k`-algebra automorphism `σ` such that
`σ.symm (X i) = X i + h i` for all `i : Fin n`. -/
theorem substAlgEquivOfOrderGeTwo {n : ℕ} {k : Type*} [Field k]
    {h : Fin n → MvPowerSeries (Fin n) k}
    (hh : ∀ i : Fin n, ∀ β : Fin n →₀ ℕ, β.degree < 2 → (h i).coeff β = 0) :
    ∃ σ : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k,
      ∀ i : Fin n, σ.symm (MvPowerSeries.X i) = MvPowerSeries.X i + h i := by
  obtain ⟨g, hg_const, hg_eq⟩ := exists_left_inv_of_order_ge_two hh
  have hF_const : ∀ i : Fin n, (MvPowerSeries.X i + h i).constantCoeff = 0 := fun i ↦ by
    rw [map_add, MvPowerSeries.constantCoeff_X, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hh i 0 (by simp), add_zero]
  have hg_has : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg_const
  have hF_has : MvPowerSeries.HasSubst (fun i ↦ MvPowerSeries.X i + h i) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hF_const
  have hψφ :
      (MvPowerSeries.substAlgHom hg_has).comp (MvPowerSeries.substAlgHom hF_has) =
        AlgHom.id k (MvPowerSeries (Fin n) k) := by
    refine substAlgHom_comp_eq_id hF_has hg_has fun i ↦ ?_
    rw [map_add, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply, hg_eq i]
  let h' : Fin n → MvPowerSeries (Fin n) k := fun i ↦ g i - MvPowerSeries.X i
  have hh' : ∀ i (β : Fin n →₀ ℕ), β.degree < 2 → (h' i).coeff β = 0 := by
    intro i β hβ
    have heq_neg : h' i = -((h i).subst g) :=
      sub_eq_iff_eq_add.mpr (eq_neg_add_iff_add_eq.mpr (by rw [add_comm]; exact hg_eq i))
    rw [heq_neg, map_neg, coeff_subst_lt_two hg_const hg_has (hh i) hβ, neg_zero]
  obtain ⟨g', hg'_const, hg'_eq⟩ := exists_left_inv_of_order_ge_two hh'
  have hg'_has : MvPowerSeries.HasSubst g' :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hg'_const
  have hχψ :
      (MvPowerSeries.substAlgHom hg'_has).comp (MvPowerSeries.substAlgHom hg_has) =
        AlgHom.id k (MvPowerSeries (Fin n) k) := by
    refine substAlgHom_comp_eq_id hg_has hg'_has fun i ↦ ?_
    have hgi : g i = MvPowerSeries.X i + h' i := (add_sub_cancel (MvPowerSeries.X i) (g i)).symm
    rw [hgi, map_add, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply, hg'_eq i]
  obtain ⟨σ, hσ⟩ := algEquiv_of_left_invs (MvPowerSeries.substAlgHom hF_has)
    (MvPowerSeries.substAlgHom hg_has) (MvPowerSeries.substAlgHom hg'_has) hψφ hχψ
  refine ⟨σ, fun i ↦ ?_⟩
  rw [hσ, MvPowerSeries.substAlgHom_X]

/-- Order-hypothesis variant of `substAlgEquivOfOrderGeTwo`, taking `2 ≤ (h i).order`
directly. -/
theorem substAlgEquivOfTwoLeOrder {n : ℕ} {k : Type*} [Field k]
    {h : Fin n → MvPowerSeries (Fin n) k}
    (hh : ∀ i : Fin n, (2 : ℕ∞) ≤ (h i).order) :
    ∃ σ : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k,
      ∀ i : Fin n, σ.symm (MvPowerSeries.X i) = MvPowerSeries.X i + h i :=
  substAlgEquivOfOrderGeTwo fun i _ hβ ↦
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hβ) (hh i))

end AlgebraicGeometry.CurveParametrization
