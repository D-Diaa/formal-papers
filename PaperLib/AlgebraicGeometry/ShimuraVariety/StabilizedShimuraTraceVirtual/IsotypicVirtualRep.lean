module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.LinearAlgebra.Charpoly.Projective

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Spectral Uniqueness, Virtual Eigenvalue Spectra, and Isotypic Trace Isolation

This module develops the algebraic and linear-algebraic machinery underlying the recovery of
characteristic polynomials, reversed local $L$-factors, virtual dimensions, and isotypic
components of Frobenius endomorphisms from asymptotic power-sum trace identities ($r \ge r_0$).
All results are proved unconditionally under standard Lean axioms.

## Main Results

Inside `PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual`:

* `eq_zero_of_forall_ge_sum_mul_pow_eq_zero`:
  Vandermonde / Prony vanishing theorem over any integral domain for exponential sums agreeing
  with zero for all $r \ge r_0$.
* `finsupp_eq_of_virtualPowerSum_eq_ge`, `virtualPowerSum_eq_forall_int_of_ge`, and
  `virtualDim_eq_of_virtualPowerSum_eq_ge`:
  uniqueness of formal signed eigenvalue multisets `Kˣ →₀ ℤ` in characteristic zero from
  asymptotic power sums, with extension to all integer exponents (including $r = 0$ and $r = 1$).
* `virtualTraceSeries_eq_sum_geom` and `virtualTraceSeries_injective`:
  rational geometric-series expansion and injectivity of formal trace generating series.
* `exists_basis_upperTriangular`, `trace_pow_eq_sum_roots_charpoly`,
  `projectiveCharpolyRev_eq_prod_roots`, and `roots_charpoly_eq_of_trace_pow_eq_ge`:
  Schur triangularization over an algebraically closed field and exact recovery of eigenvalue
  multisets, dimension, all trace powers, and reversed characteristic polynomials from
  asymptotic traces.
* `gradedEigSpectrum_eq_of_trace_eq_ge`:
  virtual spectrum and Euler-characteristic recovery for alternating sums over graded spaces.
* `exists_separating_hecke_element`, `trace_pow_comp_hecke_eq_isotypic`, and
  `exists_hecke_element_isolating_isotypic_trace`:
  character separation for finite families of distinct algebra homomorphisms and isolation of
  the trace of a commuting operator on an isotypic summand.
-/

public section

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual

open Polynomial

/-! ### Section 1: Vandermonde / Prony Exponential Power-Sum Uniqueness -/

/-- **Vandermonde / Prony vanishing theorem** over any integral domain `R`: if `lam` takes distinct
nonzero values on a finite set `S` and `∑ i ∈ S, c i * (lam i) ^ r = 0` for all sufficiently large
natural exponents `r ≥ r₀`, then `c i = 0` for every `i ∈ S`. -/
theorem eq_zero_of_forall_ge_sum_mul_pow_eq_zero {R ι : Type*} [CommRing R] [IsDomain R]
    {S : Finset ι} {c lam : ι → R}
    (hlam : Set.InjOn lam S) (hlam0 : ∀ i ∈ S, lam i ≠ 0)
    (hsum : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∑ i ∈ S, c i * (lam i) ^ r = 0) :
    ∀ i ∈ S, c i = 0 := by
  classical
  rcases hsum with ⟨r₀, hr₀⟩
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f : Fin S.card → R := fun j ↦ lam (e j)
  let v : Fin S.card → R := fun j ↦ c (e j) * (lam (e j)) ^ r₀
  have hf : Function.Injective f := by
    intro j₁ j₂ hjj
    exact e.injective (Subtype.ext (hlam (e j₁).2 (e j₂).2 hjj))
  have hfv : ∀ k : Fin S.card, ∑ j : Fin S.card, v j * f j ^ (k : ℕ) = 0 := by
    intro k
    have hrew : ∑ j : Fin S.card, v j * f j ^ (k : ℕ) =
        ∑ i ∈ S, c i * (lam i) ^ (r₀ + (k : ℕ)) := by
      calc
        ∑ j : Fin S.card, v j * f j ^ (k : ℕ)
            = ∑ j : Fin S.card, c (e j) * (lam (e j)) ^ (r₀ + (k : ℕ)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [v, f, mul_assoc, ← pow_add]
        _ = ∑ x : S, c x * (lam x) ^ (r₀ + (k : ℕ)) :=
              Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        _ = ∑ i ∈ S, c i * (lam i) ^ (r₀ + (k : ℕ)) :=
              Finset.sum_coe_sort S (fun i ↦ c i * (lam i) ^ (r₀ + (k : ℕ)))
    rw [hrew]
    exact hr₀ (r₀ + (k : ℕ)) (Nat.le_add_right r₀ (k : ℕ))
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hfv
  intro i hi
  have hj : v (e.symm ⟨i, hi⟩) = 0 := congr_fun hv0 (e.symm ⟨i, hi⟩)
  simp only [v, Equiv.apply_symm_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_right (pow_ne_zero r₀ (hlam0 i hi))

/-- The formal power sum at exponent `r : ℤ` associated to a finitely supported signed multiset
`m : Kˣ →₀ ℤ` of nonzero eigenvalues. -/
def virtualPowerSum {K : Type*} [Field K] (m : Kˣ →₀ ℤ) (r : ℤ) : K :=
  m.sum fun u c ↦ (c : K) * ((u ^ r : Kˣ) : K)

/-- Unfolding identity for `virtualPowerSum`. -/
theorem virtualPowerSum_def {K : Type*} [Field K] (m : Kˣ →₀ ℤ) (r : ℤ) :
    virtualPowerSum m r = m.sum fun u c ↦ (c : K) * ((u ^ r : Kˣ) : K) := by
  rfl

/-- The virtual dimension (sum of signed multiplicities) of `m : Kˣ →₀ ℤ`. -/
def virtualDim {K : Type*} [Field K] (m : Kˣ →₀ ℤ) : ℤ :=
  m.sum fun _ c ↦ c

/-- Unfolding identity for `virtualDim`. -/
theorem virtualDim_def {K : Type*} [Field K] (m : Kˣ →₀ ℤ) :
    virtualDim m = m.sum fun _ c ↦ c := by
  rfl

@[simp]
theorem virtualPowerSum_zero {K : Type*} [Field K] (r : ℤ) :
    virtualPowerSum (0 : Kˣ →₀ ℤ) r = 0 := by
  simp [virtualPowerSum]

@[simp]
theorem virtualPowerSum_single {K : Type*} [Field K] (u : Kˣ) (c : ℤ) (r : ℤ) :
    virtualPowerSum (Finsupp.single u c) r = (c : K) * ((u ^ r : Kˣ) : K) := by
  simp [virtualPowerSum]

@[simp]
theorem virtualPowerSum_add {K : Type*} [Field K] (m₁ m₂ : Kˣ →₀ ℤ) (r : ℤ) :
    virtualPowerSum (m₁ + m₂) r = virtualPowerSum m₁ r + virtualPowerSum m₂ r := by
  unfold virtualPowerSum
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ c₁ c₂; push_cast; ring

@[simp]
theorem virtualPowerSum_neg {K : Type*} [Field K] (m : Kˣ →₀ ℤ) (r : ℤ) :
    virtualPowerSum (-m) r = -virtualPowerSum m r := by
  have h : virtualPowerSum (-m) r + virtualPowerSum m r = 0 := by
    rw [← virtualPowerSum_add, neg_add_cancel, virtualPowerSum_zero]
  exact eq_neg_of_add_eq_zero_left h

@[simp]
theorem virtualPowerSum_sub {K : Type*} [Field K] (m₁ m₂ : Kˣ →₀ ℤ) (r : ℤ) :
    virtualPowerSum (m₁ - m₂) r = virtualPowerSum m₁ r - virtualPowerSum m₂ r := by
  rw [sub_eq_add_neg, virtualPowerSum_add, virtualPowerSum_neg, sub_eq_add_neg]

@[simp]
theorem virtualPowerSum_zsmul {K : Type*} [Field K] (a : ℤ) (m : Kˣ →₀ ℤ) (r : ℤ) :
    virtualPowerSum (a • m) r = (a : K) * virtualPowerSum m r := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ hm₁ hm₂ =>
    rw [smul_add, virtualPowerSum_add, virtualPowerSum_add, hm₁, hm₂, mul_add]
  | single u c =>
    rw [Finsupp.smul_single, virtualPowerSum_single, virtualPowerSum_single, smul_eq_mul]
    push_cast
    ring

@[simp]
theorem virtualPowerSum_nsmul {K : Type*} [Field K] (a : ℕ) (m : Kˣ →₀ ℤ) (r : ℤ) :
    virtualPowerSum (a • m) r = (a : K) * virtualPowerSum m r := by
  rw [← natCast_zsmul, virtualPowerSum_zsmul]
  norm_cast

theorem virtualPowerSum_sum {K ι : Type*} [Field K] (s : Finset ι) (f : ι → Kˣ →₀ ℤ) (r : ℤ) :
    virtualPowerSum (∑ i ∈ s, f i) r = ∑ i ∈ s, virtualPowerSum (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, virtualPowerSum_add, ih]

/-- At a natural exponent `r : ℕ`, `virtualPowerSum` evaluates ordinary powers `(u : K) ^ r`. -/
theorem virtualPowerSum_natCast {K : Type*} [Field K] (m : Kˣ →₀ ℤ) (r : ℕ) :
    virtualPowerSum m (r : ℤ) = m.sum fun u c ↦ (c : K) * (u : K) ^ r := by
  unfold virtualPowerSum
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

/-- At exponent `0`, `virtualPowerSum` evaluates to the cast of `virtualDim`. -/
@[simp]
theorem virtualPowerSum_zero_exp {K : Type*} [Field K] (m : Kˣ →₀ ℤ) :
    virtualPowerSum m 0 = (virtualDim m : K) := by
  simp [virtualPowerSum, virtualDim, Finsupp.sum]

@[simp]
theorem virtualDim_zero {K : Type*} [Field K] :
    virtualDim (0 : Kˣ →₀ ℤ) = 0 := by
  simp [virtualDim]

@[simp]
theorem virtualDim_single {K : Type*} [Field K] (u : Kˣ) (c : ℤ) :
    virtualDim (Finsupp.single u c) = c := by
  simp [virtualDim]

@[simp]
theorem virtualDim_add {K : Type*} [Field K] (m₁ m₂ : Kˣ →₀ ℤ) :
    virtualDim (m₁ + m₂) = virtualDim m₁ + virtualDim m₂ := by
  unfold virtualDim
  rw [Finsupp.sum_add_index']
  · intro _; rfl
  · intro _ _ _; rfl

@[simp]
theorem virtualDim_neg {K : Type*} [Field K] (m : Kˣ →₀ ℤ) :
    virtualDim (-m) = -virtualDim m := by
  have h : virtualDim (-m) + virtualDim m = 0 := by
    rw [← virtualDim_add, neg_add_cancel, virtualDim_zero]
  exact eq_neg_of_add_eq_zero_left h

@[simp]
theorem virtualDim_sub {K : Type*} [Field K] (m₁ m₂ : Kˣ →₀ ℤ) :
    virtualDim (m₁ - m₂) = virtualDim m₁ - virtualDim m₂ := by
  rw [sub_eq_add_neg, virtualDim_add, virtualDim_neg, sub_eq_add_neg]

@[simp]
theorem virtualDim_zsmul {K : Type*} [Field K] (a : ℤ) (m : Kˣ →₀ ℤ) :
    virtualDim (a • m) = a * virtualDim m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m₁ m₂ hm₁ hm₂ =>
    rw [smul_add, virtualDim_add, virtualDim_add, hm₁, hm₂, mul_add]
  | single u c =>
    simp [Finsupp.smul_single]

@[simp]
theorem virtualDim_nsmul {K : Type*} [Field K] (a : ℕ) (m : Kˣ →₀ ℤ) :
    virtualDim (a • m) = (a : ℤ) * virtualDim m := by
  rw [← natCast_zsmul, virtualDim_zsmul]

theorem virtualDim_sum {K ι : Type*} [Field K] (s : Finset ι) (f : ι → Kˣ →₀ ℤ) :
    virtualDim (∑ i ∈ s, f i) = ∑ i ∈ s, virtualDim (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, virtualDim_add, ih]

/-- Over a field of characteristic zero, if `virtualPowerSum m r = 0` for all `r ≥ r₀`, then
`m = 0`. -/
theorem virtualPowerSum_eq_zero_imp {K : Type*} [Field K] [CharZero K]
    {m : Kˣ →₀ ℤ} {r₀ : ℕ} (h : ∀ r : ℕ, r₀ ≤ r → virtualPowerSum m (r : ℤ) = 0) :
    m = 0 := by
  have hzero : ∀ u ∈ m.support, ((m u : ℤ) : K) = 0 := by
    refine eq_zero_of_forall_ge_sum_mul_pow_eq_zero
      (S := m.support) (c := fun u ↦ (m u : K)) (lam := fun u ↦ (u : K))
      (Units.val_injective.injOn) (fun u _ ↦ Units.ne_zero u) ⟨r₀, fun r hr ↦ ?_⟩
    have hr' := h r hr
    rw [virtualPowerSum_natCast, Finsupp.sum] at hr'
    exact hr'
  ext u
  by_cases hu : u ∈ m.support
  · exact Int.cast_eq_zero.mp (hzero u hu)
  · exact Finsupp.notMem_support_iff.mp hu

/-- Over a field of characteristic zero, two signed eigenvalue multisets whose power sums agree for
all sufficiently large natural exponents `r ≥ r₀` are equal. -/
theorem finsupp_eq_of_virtualPowerSum_eq_ge {K : Type*} [Field K] [CharZero K]
    {m₁ m₂ : Kˣ →₀ ℤ} {r₀ : ℕ}
    (h : ∀ r : ℕ, r₀ ≤ r → virtualPowerSum m₁ (r : ℤ) = virtualPowerSum m₂ (r : ℤ)) :
    m₁ = m₂ := by
  refine sub_eq_zero.mp (virtualPowerSum_eq_zero_imp (r₀ := r₀) fun r hr ↦ ?_)
  rw [virtualPowerSum_sub, h r hr, sub_self]

/-- Agreement of virtual power sums for all `r ≥ r₀` implies agreement for every integer exponent
`r : ℤ` (in particular `r = 1` and `r = 0`). -/
theorem virtualPowerSum_eq_forall_int_of_ge {K : Type*} [Field K] [CharZero K]
    {m₁ m₂ : Kˣ →₀ ℤ} {r₀ : ℕ}
    (h : ∀ r : ℕ, r₀ ≤ r → virtualPowerSum m₁ (r : ℤ) = virtualPowerSum m₂ (r : ℤ)) :
    ∀ r : ℤ, virtualPowerSum m₁ r = virtualPowerSum m₂ r := by
  rw [finsupp_eq_of_virtualPowerSum_eq_ge h]
  intro _; rfl

/-- Agreement of virtual power sums for all `r ≥ r₀` forces equality of virtual dimensions. -/
theorem virtualDim_eq_of_virtualPowerSum_eq_ge {K : Type*} [Field K] [CharZero K]
    {m₁ m₂ : Kˣ →₀ ℤ} {r₀ : ℕ}
    (h : ∀ r : ℕ, r₀ ≤ r → virtualPowerSum m₁ (r : ℤ) = virtualPowerSum m₂ (r : ℤ)) :
    m₁.sum (fun _ c ↦ c) = m₂.sum (fun _ c ↦ c) := by
  rw [finsupp_eq_of_virtualPowerSum_eq_ge h]

/-- The formal power-sum generating series `∑_{r ≥ 0} virtualPowerSum m r · X^r ∈ K⟦X⟧`. -/
noncomputable def virtualTraceSeries {K : Type*} [Field K] (m : Kˣ →₀ ℤ) : PowerSeries K :=
  PowerSeries.mk fun r ↦ virtualPowerSum m (r : ℤ)

/-- Unfolding identity for `virtualTraceSeries`. -/
theorem virtualTraceSeries_def {K : Type*} [Field K] (m : Kˣ →₀ ℤ) :
    virtualTraceSeries m = PowerSeries.mk fun r ↦ virtualPowerSum m (r : ℤ) := by
  rfl

/-- The `r`-th coefficient of `virtualTraceSeries m` is `virtualPowerSum m r`. -/
@[simp]
theorem coeff_virtualTraceSeries {K : Type*} [Field K] (m : Kˣ →₀ ℤ) (r : ℕ) :
    PowerSeries.coeff r (virtualTraceSeries m) = virtualPowerSum m (r : ℤ) := by
  simp [virtualTraceSeries]

/-- The geometric series `∑_{r ≥ 0} a^r X^r` is the multiplicative inverse of `1 - a X` in
`PowerSeries K`. -/
theorem one_sub_C_mul_X_mul_geomSeries {K : Type*} [Field K] (a : K) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun r ↦ a ^ r) = 1 := by
  ext r
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul]
  cases r with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simp [pow_succ']

/-- Partial-fraction / geometric-series decomposition of `virtualTraceSeries m`. -/
theorem virtualTraceSeries_eq_sum_geom {K : Type*} [Field K] (m : Kˣ →₀ ℤ) :
    virtualTraceSeries m =
      m.sum fun u c ↦ (c : K) • PowerSeries.mk (fun r ↦ ((u : K) ^ r)) := by
  ext r
  rw [coeff_virtualTraceSeries, virtualPowerSum_natCast, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]

/-- Over a field of characteristic zero, `virtualTraceSeries` is injective on `Kˣ →₀ ℤ`. -/
theorem virtualTraceSeries_injective {K : Type*} [Field K] [CharZero K] :
    Function.Injective (virtualTraceSeries (K := K)) := by
  intro m₁ m₂ h
  refine finsupp_eq_of_virtualPowerSum_eq_ge (r₀ := 0) fun r _ ↦ ?_
  have hr := congr_arg (PowerSeries.coeff r) h
  simpa using hr

/-! ### Section 2: Schur Triangularization, Spectral Identities, and Characteristic Polynomials -/

private theorem exists_basis_upperTriangular_aux {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = n → ∀ (f : Module.End K V),
        ∃ b : Module.Basis (Fin n) K V, (LinearMap.toMatrix b b f).BlockTriangular id
  | 0, V, _, _, _, hn, _ => by
    refine ⟨Module.finBasisOfFinrankEq K V hn, fun i ↦ Fin.elim0 i⟩
  | n + 1, V, _, _, _, hn, f => by
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (M := V) (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    let S : Submodule K V := K ∙ v
    have hv0 : v ≠ 0 := hv.2
    have hfv : f v = μ • v := hv.apply_eq_smul
    have hS_inv : S ≤ S.comap f := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [Submodule.mem_comap, map_smul, hfv, smul_smul]
      exact Submodule.smul_mem S _ (Submodule.subset_span (Set.mem_singleton v))
    let fQ : Module.End K (V ⧸ S) := S.mapQ S f hS_inv
    have hfinQ : Module.finrank K (V ⧸ S) = n := by
      have hadd := Submodule.finrank_quotient_add_finrank S
      have hS1 : Module.finrank K S = 1 := finrank_span_singleton hv0
      omega
    obtain ⟨bQ, hbQ⟩ := exists_basis_upperTriangular_aux n hfinQ fQ
    choose u hu using fun i : Fin n ↦ Submodule.Quotient.mk_surjective S (bQ i)
    have hmkQ_u : ∀ i : Fin n, S.mkQ (u i) = bQ i := hu
    let w : Fin (n + 1) → V := Fin.cons v u
    have hli : LinearIndependent K w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hq : ∑ i : Fin n, g i.succ • bQ i = 0 := by
        have h0 := congr_arg S.mkQ hg
        rw [map_zero, map_sum, Fin.sum_univ_succ] at h0
        have hv_ker : S.mkQ v = 0 :=
          (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton v))
        simpa [w, map_smul, hv_ker, hmkQ_u] using h0
      have hgs : ∀ i : Fin n, g i.succ = 0 :=
        Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hq
      have hg0 : g 0 = 0 := by
        rw [Fin.sum_univ_succ] at hg
        have hrest : ∑ i : Fin n, g i.succ • w i.succ = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hgs i]
        rw [hrest, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hv0
      intro k
      refine Fin.cases hg0 hgs k
    let b : Module.Basis (Fin (n + 1)) K V :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hn])
    have hb0 : b 0 = v := by simp [b, w]
    have hbs : ∀ i : Fin n, b i.succ = u i := fun i ↦ by simp [b, w]
    have hrepr_succ : ∀ (x : V) (i : Fin n), b.repr x i.succ = bQ.repr (S.mkQ x) i := by
      intro x i
      have hx : x = ∑ k : Fin (n + 1), b.repr x k • b k := (b.sum_repr x).symm
      have hmk : S.mkQ x = ∑ j : Fin n, b.repr x j.succ • bQ j := by
        conv_lhs => rw [hx]
        rw [map_sum, Fin.sum_univ_succ]
        have hv_ker : S.mkQ v = 0 :=
          (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton v))
        simp [hb0, hbs, map_smul, hv_ker, hmkQ_u]
      rw [hmk, map_sum]
      have heval :
          ∀ (s : Finset (Fin n)) (g : Fin n → Fin n →₀ K),
            (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [heval]
      simp [Finsupp.single_apply]
    refine ⟨b, fun i j hij ↦ ?_⟩
    rw [LinearMap.toMatrix_apply]
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ i' =>
        rw [hrepr_succ, hb0, hfv, map_smul]
        have hv_ker : S.mkQ v = 0 :=
          (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton v))
        simp [hv_ker]
    | succ j' =>
      cases i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ i' =>
        have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
        rw [hrepr_succ, hbs]
        have hcomm : S.mkQ (f (u j')) = fQ (bQ j') := by
          rw [← hmkQ_u j']
          rfl
        rw [hcomm]
        have hzero := hbQ hij'
        rw [LinearMap.toMatrix_apply] at hzero
        exact hzero

/-- **Schur triangularization**: every endomorphism `f` of a finite-dimensional vector space `V`
over an algebraically closed field `K` admits a basis in which its matrix is upper triangular. -/
theorem exists_basis_upperTriangular {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    ∃ b : Module.Basis (Fin (Module.finrank K V)) K V,
      (LinearMap.toMatrix b b f).BlockTriangular id :=
  exists_basis_upperTriangular_aux (Module.finrank K V) rfl f

private theorem roots_charpoly_eq_map_diag {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : M.BlockTriangular id) :
    M.charpoly.roots = Finset.univ.val.map fun i ↦ M i i := by
  rw [Matrix.charpoly_of_isUpperTriangular M hM]
  exact Polynomial.roots_prod_X_sub_C_map Finset.univ (fun i ↦ M i i)

/-- Over an algebraically closed field, the number of characteristic-polynomial roots (counted
with multiplicity) equals `Module.finrank K V`. -/
theorem card_roots_charpoly {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    f.charpoly.roots.card = Module.finrank K V := by
  obtain ⟨b, hb⟩ := exists_basis_upperTriangular f
  have hcp : f.charpoly = (LinearMap.toMatrix b b f).charpoly :=
    (LinearMap.charpoly_toMatrix (f := f) b).symm
  rw [hcp, roots_charpoly_eq_map_diag hb]
  simp

/-- Over an algebraically closed field, the trace of `f ^ r` equals the sum of the `r`-th powers
of the roots of `f.charpoly` (counted with multiplicity). -/
theorem trace_pow_eq_sum_roots_charpoly {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) (r : ℕ) :
    LinearMap.trace K V (f ^ r) = (f.charpoly.roots.map (· ^ r)).sum := by
  obtain ⟨b, hb⟩ := exists_basis_upperTriangular f
  have hpow : LinearMap.toMatrix b b (f ^ r) = (LinearMap.toMatrix b b f) ^ r := by
    change LinearMap.toMatrixAlgEquiv b (f ^ r) = (LinearMap.toMatrixAlgEquiv b f) ^ r
    exact map_pow (LinearMap.toMatrixAlgEquiv b) f r
  have hcp : f.charpoly = (LinearMap.toMatrix b b f).charpoly :=
    (LinearMap.charpoly_toMatrix (f := f) b).symm
  rw [LinearMap.trace_eq_matrix_trace K b, hpow, Matrix.trace]
  rw [hcp, roots_charpoly_eq_map_diag hb, Multiset.map_map]
  change ∑ i : Fin (Module.finrank K V), ((LinearMap.toMatrix b b f) ^ r) i i =
    ∑ i : Fin (Module.finrank K V), (LinearMap.toMatrix b b f i i) ^ r
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Matrix.pow_apply_diag_of_isUpperTriangular hb r i

/-- Over an algebraically closed field, the reversed characteristic polynomial
`LinearMap.projectiveCharpolyRev f` factors as `∏ (1 - λ X)` over the multiset
`f.charpoly.roots`. -/
theorem projectiveCharpolyRev_eq_prod_roots {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    LinearMap.projectiveCharpolyRev f =
      (f.charpoly.roots.map fun lam ↦ 1 - Polynomial.C lam * Polynomial.X).prod := by
  obtain ⟨b, hb⟩ := exists_basis_upperTriangular f
  have hcp : f.charpoly = (LinearMap.toMatrix b b f).charpoly :=
    (LinearMap.charpoly_toMatrix (f := f) b).symm
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev b f,
    Matrix.charpolyRev_of_isUpperTriangular hb,
    hcp, roots_charpoly_eq_map_diag hb, Multiset.map_map]
  rfl

/-- An endomorphism of a finite-dimensional vector space is a unit if and only if `0` is not a root
of its characteristic polynomial. -/
theorem isUnit_iff_zero_notMem_roots_charpoly {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    IsUnit f ↔ (0 : K) ∉ f.charpoly.roots := by
  rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Polynomial.mem_roots f.charpoly_monic.ne_zero, Polynomial.IsRoot.def,
    LinearMap.eval_charpoly, map_zero, zero_sub, ← neg_one_smul K f, LinearMap.det_smul]
  have hneg : ((-1 : K) ^ Module.finrank K V) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [hneg]

private noncomputable def multisetUnitsSpectrum {K : Type*} [Field K]
    (s : Multiset K) (hs : (0 : K) ∉ s) : Kˣ →₀ ℤ :=
  (s.attach.map fun x ↦
    Finsupp.single (Units.mk0 x.1 (ne_of_mem_of_not_mem x.2 hs)) (1 : ℤ)).sum

private theorem multisetUnitsSpectrum_zero {K : Type*} [Field K]
    (hs : (0 : K) ∉ (0 : Multiset K)) :
    multisetUnitsSpectrum (0 : Multiset K) hs = 0 := by
  simp [multisetUnitsSpectrum]

private theorem multisetUnitsSpectrum_cons {K : Type*} [Field K]
    (a : K) (s : Multiset K) (hs : (0 : K) ∉ a ::ₘ s) :
    multisetUnitsSpectrum (a ::ₘ s) hs =
      Finsupp.single (Units.mk0 a (fun h ↦ hs (h ▸ Multiset.mem_cons_self a s))) (1 : ℤ) +
        multisetUnitsSpectrum s (fun h ↦ hs (Multiset.mem_cons_of_mem h)) := by
  unfold multisetUnitsSpectrum
  rw [Multiset.attach_cons, Multiset.map_cons, Multiset.map_map, Multiset.sum_cons]
  rfl

/-- The canonical signed eigenvalue spectrum `eigSpectrum f hf : Kˣ →₀ ℤ` of an invertible
endomorphism `f` on a finite-dimensional vector space, assigning to each `u : Kˣ` its multiplicity
as a root of `f.charpoly`. -/
noncomputable def eigSpectrum {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsUnit f) : Kˣ →₀ ℤ :=
  multisetUnitsSpectrum f.charpoly.roots ((isUnit_iff_zero_notMem_roots_charpoly f).mp hf)

private theorem multisetUnitsSpectrum_apply {K : Type*} [Field K] [DecidableEq K]
    (s : Multiset K) (hs : (0 : K) ∉ s) (u : Kˣ) :
    multisetUnitsSpectrum s hs u = (s.count (u : K) : ℤ) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [multisetUnitsSpectrum_zero]
  | cons a s ih =>
    rw [multisetUnitsSpectrum_cons, Finsupp.add_apply, ih, Finsupp.single_apply,
      Multiset.count_cons]
    have ha : a ≠ 0 := fun h ↦ hs (h ▸ Multiset.mem_cons_self a s)
    have hiff : Units.mk0 a ha = u ↔ (u : K) = a := by
      constructor
      · intro h; rw [← h]; rfl
      · intro h; ext; exact h.symm
    by_cases heq : (u : K) = a
    · simp [hiff.mpr heq, heq]; ring
    · simp [mt hiff.mp heq, heq]

/-- Evaluating `eigSpectrum f hf` at `u : Kˣ` gives the multiplicity of `u` in
`f.charpoly.roots`. -/
@[simp]
theorem eigSpectrum_apply {K V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsUnit f) (u : Kˣ) :
    eigSpectrum f hf u = (f.charpoly.roots.count (u : K) : ℤ) :=
  multisetUnitsSpectrum_apply f.charpoly.roots ((isUnit_iff_zero_notMem_roots_charpoly f).mp hf) u

private theorem virtualPowerSum_multisetUnitsSpectrum {K : Type*} [Field K]
    (s : Multiset K) (hs : (0 : K) ∉ s) (r : ℕ) :
    virtualPowerSum (multisetUnitsSpectrum s hs) (r : ℤ) = (s.map (· ^ r)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetUnitsSpectrum_zero]
  | cons a s ih =>
    rw [multisetUnitsSpectrum_cons, virtualPowerSum_add, virtualPowerSum_single, ih,
      Multiset.map_cons, Multiset.sum_cons]
    simp [zpow_natCast]

/-- For an invertible endomorphism `f` over an algebraically closed field, the `r`-th virtual power
sum of `eigSpectrum f hf` equals `LinearMap.trace K V (f ^ r)`. -/
theorem virtualPowerSum_eigSpectrum_nat {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsUnit f) (r : ℕ) :
    virtualPowerSum (eigSpectrum f hf) (r : ℤ) = LinearMap.trace K V (f ^ r) := by
  rw [eigSpectrum, virtualPowerSum_multisetUnitsSpectrum, trace_pow_eq_sum_roots_charpoly]

private theorem virtualDim_multisetUnitsSpectrum {K : Type*} [Field K]
    (s : Multiset K) (hs : (0 : K) ∉ s) :
    virtualDim (multisetUnitsSpectrum s hs) = (s.card : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetUnitsSpectrum_zero]
  | cons a s ih =>
    rw [multisetUnitsSpectrum_cons, virtualDim_add, virtualDim_single, ih, Multiset.card_cons]
    push_cast
    ring

/-- The virtual dimension of `eigSpectrum f hf` equals `Module.finrank K V`. -/
@[simp]
theorem virtualDim_eigSpectrum {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsUnit f) :
    virtualDim (eigSpectrum f hf) = (Module.finrank K V : ℤ) := by
  rw [eigSpectrum, virtualDim_multisetUnitsSpectrum, card_roots_charpoly]

/-- **Fujiwara-to-Eichler–Shimura main recovery theorem**: if an invertible endomorphism `f` of a
finite-dimensional vector space over an algebraically closed field of characteristic zero satisfies
`trace (f ^ r) = a * ∑ j : Fin n, (μ j) ^ r` for all `r ≥ r₀`, then:
1. `f.charpoly.roots = a • (Finset.univ.val.map fun j ↦ (μ j : K))`;
2. `Module.finrank K V = n * a`;
3. the trace identity holds for all `r : ℕ` (in particular `r = 1`);
4. `LinearMap.projectiveCharpolyRev f = ∏ j : Fin n, (1 - C (μ j : K) * X) ^ a`. -/
theorem roots_charpoly_eq_of_trace_pow_eq_ge {K V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) (hf : IsUnit f) {n : ℕ} (a : ℕ) (μ : Fin n → Kˣ) {r₀ : ℕ}
    (htr : ∀ r : ℕ, r₀ ≤ r →
      LinearMap.trace K V (f ^ r) = (a : K) * ∑ j : Fin n, (μ j : K) ^ r) :
    f.charpoly.roots = a • (Finset.univ.val.map fun j ↦ (μ j : K)) ∧
      Module.finrank K V = n * a ∧
      (∀ r : ℕ, LinearMap.trace K V (f ^ r) = (a : K) * ∑ j : Fin n, (μ j : K) ^ r) ∧
      LinearMap.projectiveCharpolyRev f =
        ∏ j : Fin n, (1 - Polynomial.C (μ j : K) * Polynomial.X) ^ a := by
  classical
  let mTarget : Kˣ →₀ ℤ := (a : ℤ) • ∑ j : Fin n, Finsupp.single (μ j) (1 : ℤ)
  have hmTarget_pow : ∀ r : ℕ,
      virtualPowerSum mTarget (r : ℤ) = (a : K) * ∑ j : Fin n, (μ j : K) ^ r := by
    intro r
    simp [mTarget, virtualPowerSum_sum, zpow_natCast]
  have hspec : eigSpectrum f hf = mTarget := by
    refine finsupp_eq_of_virtualPowerSum_eq_ge (r₀ := r₀) fun r hr ↦ ?_
    rw [virtualPowerSum_eigSpectrum_nat, hmTarget_pow, htr r hr]
  have hroots : f.charpoly.roots = a • (Finset.univ.val.map fun j ↦ (μ j : K)) := by
    refine Multiset.ext.mpr fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx
      have h0L : (0 : K) ∉ f.charpoly.roots := (isUnit_iff_zero_notMem_roots_charpoly f).mp hf
      have h0R : (0 : K) ∉ a • (Finset.univ.val.map fun j ↦ (μ j : K)) := by
        intro hmem
        have hmem' : (0 : K) ∈ Finset.univ.val.map fun j ↦ (μ j : K) :=
          Multiset.mem_of_mem_nsmul hmem
        rcases Multiset.mem_map.mp hmem' with ⟨j, _, hj⟩
        exact Units.ne_zero (μ j) hj
      rw [Multiset.count_eq_zero.mpr h0L, Multiset.count_eq_zero.mpr h0R]
    · let u : Kˣ := Units.mk0 x hx
      have hu : (u : K) = x := rfl
      have hcnt : (f.charpoly.roots.count x : ℤ) =
          ((a • (Finset.univ.val.map fun j ↦ (μ j : K))).count x : ℤ) := by
        have hev := congr_arg (fun m : Kˣ →₀ ℤ ↦ m u) hspec
        rw [eigSpectrum_apply, hu] at hev
        rw [hev]
        have heval :
            ∀ (s : Finset (Fin n)) (g : Fin n → Kˣ →₀ ℤ),
              (∑ j ∈ s, g j) u = ∑ j ∈ s, g j u := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | insert b s hb ih =>
            rw [Finset.sum_insert hb, Finset.sum_insert hb, Finsupp.add_apply, ih]
        simp only [mTarget, Finsupp.smul_apply, smul_eq_mul, Multiset.count_nsmul, Nat.cast_mul]
        rw [heval]
        congr 1
        have hmap_cnt :
            (Finset.univ.val.map fun j ↦ (μ j : K)).count x =
              ∑ j : Fin n, if μ j = u then (1 : ℕ) else 0 := by
          rw [Multiset.count_map]
          have hfilter :
              (Finset.univ.val.filter fun j ↦ x = (μ j : K)) =
                (Finset.univ.filter fun j ↦ μ j = u).val := by
            ext j
            simp [← hu, Units.ext_iff, eq_comm]
          rw [hfilter, Finset.card_val, Finset.card_filter]
        rw [hmap_cnt, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finsupp.single_apply]
        split_ifs <;> simp
      exact Int.ofNat.inj hcnt
  have hdim : Module.finrank K V = n * a := by
    rw [← card_roots_charpoly f, hroots, Multiset.card_nsmul, Multiset.card_map,
      Finset.card_val, Finset.card_fin, mul_comm]
  have hall : ∀ r : ℕ, LinearMap.trace K V (f ^ r) = (a : K) * ∑ j : Fin n, (μ j : K) ^ r := by
    intro r
    rw [← virtualPowerSum_eigSpectrum_nat f hf r, hspec, hmTarget_pow]
  have hrev : LinearMap.projectiveCharpolyRev f =
      ∏ j : Fin n, (1 - Polynomial.C (μ j : K) * Polynomial.X) ^ a := by
    rw [projectiveCharpolyRev_eq_prod_roots, hroots, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_map]
    change (∏ j : Fin n, (1 - Polynomial.C (μ j : K) * Polynomial.X)) ^ a = _
    rw [Finset.prod_pow]
  exact ⟨hroots, hdim, hall, hrev⟩

/-! ### Section 3: Graded Virtual Frobenius Representations and Isotypic Trace Isolation -/

/-- Alternating virtual trace `∑_i (-1)^{signShift + i} · tr((Φ i)^r)` on a graded family of
vector spaces `H : Fin (d + 1) → Type*`. -/
noncomputable def gradedVirtualTrace {K : Type*} [Field K] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (signShift : ℕ) (r : ℕ) : K :=
  ∑ i : Fin (d + 1), (-1 : K) ^ (signShift + i.1) * LinearMap.trace K (H i) ((Φ i) ^ r)

/-- Unfolding identity for `gradedVirtualTrace`. -/
theorem gradedVirtualTrace_def {K : Type*} [Field K] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (signShift : ℕ) (r : ℕ) :
    gradedVirtualTrace H Φ signShift r =
      ∑ i : Fin (d + 1), (-1 : K) ^ (signShift + i.1) * LinearMap.trace K (H i) ((Φ i) ^ r) := by
  rfl

/-- Alternating signed eigenvalue spectrum in `Kˣ →₀ ℤ` of a graded family of invertible
endomorphisms `Φ i : Module.End K (H i)`. -/
noncomputable def gradedEigSpectrum {K : Type*} [Field K] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (hΦ : ∀ i, IsUnit (Φ i)) (signShift : ℕ) : Kˣ →₀ ℤ :=
  ∑ i : Fin (d + 1), (-1 : ℤ) ^ (signShift + i.1) • eigSpectrum (Φ i) (hΦ i)

/-- Unfolding identity for `gradedEigSpectrum`. -/
theorem gradedEigSpectrum_def {K : Type*} [Field K] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (hΦ : ∀ i, IsUnit (Φ i)) (signShift : ℕ) :
    gradedEigSpectrum H Φ hΦ signShift =
      ∑ i : Fin (d + 1), (-1 : ℤ) ^ (signShift + i.1) • eigSpectrum (Φ i) (hΦ i) := by
  rfl

/-- The `r`-th virtual power sum of `gradedEigSpectrum` equals `gradedVirtualTrace`. -/
theorem virtualPowerSum_gradedEigSpectrum_nat {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (hΦ : ∀ i, IsUnit (Φ i)) (signShift : ℕ) (r : ℕ) :
    virtualPowerSum (gradedEigSpectrum H Φ hΦ signShift) (r : ℤ) =
      gradedVirtualTrace H Φ signShift r := by
  rw [gradedEigSpectrum, gradedVirtualTrace, virtualPowerSum_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [virtualPowerSum_zsmul, virtualPowerSum_eigSpectrum_nat]
  push_cast
  rfl

/-- The virtual dimension of `gradedEigSpectrum` equals the shifted Euler characteristic
`∑ i, (-1)^(signShift + i) * finrank K (H i)`. -/
@[simp]
theorem virtualDim_gradedEigSpectrum {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}
    (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (hΦ : ∀ i, IsUnit (Φ i)) (signShift : ℕ) :
    virtualDim (gradedEigSpectrum H Φ hΦ signShift) =
      ∑ i : Fin (d + 1), (-1 : ℤ) ^ (signShift + i.1) * (Module.finrank K (H i) : ℤ) := by
  rw [gradedEigSpectrum, virtualDim_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [virtualDim_zsmul, virtualDim_eigSpectrum]

/-- **Graded virtual spectrum recovery**: if `gradedVirtualTrace H Φ signShift r` matches
`m * ∑ j : Fin n, (μ j) ^ r` for all `r ≥ r₀` (with `m : ℤ`), then `gradedEigSpectrum` equals
`m • ∑ j, Finsupp.single (μ j) 1`, the virtual trace identity holds for all `r : ℕ` (including
`r = 1`), and the shifted Euler characteristic equals `n * m`. -/
theorem gradedEigSpectrum_eq_of_trace_eq_ge {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {d : ℕ} (H : Fin (d + 1) → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    [∀ i, FiniteDimensional K (H i)]
    (Φ : ∀ i, Module.End K (H i)) (hΦ : ∀ i, IsUnit (Φ i)) (signShift : ℕ)
    {n : ℕ} (m : ℤ) (μ : Fin n → Kˣ) {r₀ : ℕ}
    (htr : ∀ r : ℕ, r₀ ≤ r →
      gradedVirtualTrace H Φ signShift r = (m : K) * ∑ j : Fin n, (μ j : K) ^ r) :
    gradedEigSpectrum H Φ hΦ signShift = m • ∑ j : Fin n, Finsupp.single (μ j) (1 : ℤ) ∧
      (∀ r : ℕ, gradedVirtualTrace H Φ signShift r = (m : K) * ∑ j : Fin n, (μ j : K) ^ r) ∧
      ∑ i : Fin (d + 1), (-1 : ℤ) ^ (signShift + i.1) * (Module.finrank K (H i) : ℤ) =
        (n : ℤ) * m := by
  let mTarget : Kˣ →₀ ℤ := m • ∑ j : Fin n, Finsupp.single (μ j) (1 : ℤ)
  have hmTarget_pow : ∀ r : ℕ,
      virtualPowerSum mTarget (r : ℤ) = (m : K) * ∑ j : Fin n, (μ j : K) ^ r := by
    intro r
    simp [mTarget, virtualPowerSum_sum, zpow_natCast]
  have hspec : gradedEigSpectrum H Φ hΦ signShift = mTarget := by
    refine finsupp_eq_of_virtualPowerSum_eq_ge (r₀ := r₀) fun r hr ↦ ?_
    rw [virtualPowerSum_gradedEigSpectrum_nat, hmTarget_pow, htr r hr]
  have hall : ∀ r : ℕ,
      gradedVirtualTrace H Φ signShift r = (m : K) * ∑ j : Fin n, (μ j : K) ^ r := by
    intro r
    rw [← virtualPowerSum_gradedEigSpectrum_nat H Φ hΦ signShift r, hspec, hmTarget_pow]
  have heuler :
      ∑ i : Fin (d + 1), (-1 : ℤ) ^ (signShift + i.1) * (Module.finrank K (H i) : ℤ) =
        (n : ℤ) * m := by
    rw [← virtualDim_gradedEigSpectrum H Φ hΦ signShift, hspec]
    simp [mTarget, virtualDim_sum, mul_comm]
  exact ⟨hspec, hall, heuler⟩

/-- The `χ`-isotypic (joint eigenspace) submodule of a representation `ρH : HAlg →ₐ[K] End K V`
for a character `χ : HAlg →ₐ[K] K`. -/
def isotypicSubspace {K V HAlg : Type*} [Field K] [AddCommGroup V] [Module K V]
    [CommRing HAlg] [Algebra K HAlg]
    (ρH : HAlg →ₐ[K] Module.End K V) (χ : HAlg →ₐ[K] K) : Submodule K V :=
  ⨅ f : HAlg, LinearMap.ker (ρH f - χ f • LinearMap.id)

/-- Unfolding identity for `isotypicSubspace`. -/
theorem isotypicSubspace_def {K V HAlg : Type*} [Field K] [AddCommGroup V] [Module K V]
    [CommRing HAlg] [Algebra K HAlg]
    (ρH : HAlg →ₐ[K] Module.End K V) (χ : HAlg →ₐ[K] K) :
    isotypicSubspace ρH χ = ⨅ f : HAlg, LinearMap.ker (ρH f - χ f • LinearMap.id) := by
  rfl

/-- A vector `v : V` belongs to `isotypicSubspace ρH χ` if and only if every `f : HAlg` acts on
`v` by the scalar `χ f`. -/
theorem mem_isotypicSubspace_iff {K V HAlg : Type*} [Field K] [AddCommGroup V] [Module K V]
    [CommRing HAlg] [Algebra K HAlg]
    (ρH : HAlg →ₐ[K] Module.End K V) (χ : HAlg →ₐ[K] K) {v : V} :
    v ∈ isotypicSubspace ρH χ ↔ ∀ f : HAlg, ρH f v = χ f • v := by
  simp [isotypicSubspace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- If `Φ : Module.End K V` commutes with `ρH f` for every `f : HAlg`, then `Φ` preserves
`isotypicSubspace ρH χ` elementwise. -/
theorem mem_isotypicSubspace_of_commute {K V HAlg : Type*} [Field K] [AddCommGroup V] [Module K V]
    [CommRing HAlg] [Algebra K HAlg]
    (ρH : HAlg →ₐ[K] Module.End K V) (χ : HAlg →ₐ[K] K) {Φ : Module.End K V}
    (hcomm : ∀ f : HAlg, Commute Φ (ρH f)) :
    ∀ v ∈ isotypicSubspace ρH χ, Φ v ∈ isotypicSubspace ρH χ := by
  intro v hv
  rw [mem_isotypicSubspace_iff] at hv ⊢
  intro f
  have hcf : ρH f (Φ v) = Φ (ρH f v) :=
    congr_arg (fun T : Module.End K V ↦ T v) (hcomm f).symm
  rw [hcf, hv f, map_smul]

/-- If `Φ : Module.End K V` commutes with `ρH f` for every `f : HAlg`, then
`Submodule.map Φ (isotypicSubspace ρH χ) ≤ isotypicSubspace ρH χ`. -/
theorem isotypicSubspace_map_le_of_commute {K V HAlg : Type*} [Field K] [AddCommGroup V]
    [Module K V] [CommRing HAlg] [Algebra K HAlg]
    (ρH : HAlg →ₐ[K] Module.End K V) (χ : HAlg →ₐ[K] K) {Φ : Module.End K V}
    (hcomm : ∀ f : HAlg, Commute Φ (ρH f)) :
    Submodule.map Φ (isotypicSubspace ρH χ) ≤ isotypicSubspace ρH χ := by
  rintro _ ⟨v, hv, rfl⟩
  exact mem_isotypicSubspace_of_commute ρH χ hcomm v hv

/-- **Finite algebra character separation**: given any finite injective family of `K`-algebra
homomorphisms `χ : ι → (HAlg →ₐ[K] K)` and a distinguished index `i₀ : ι`, there exists an element
`e : HAlg` satisfying `χ i₀ e = 1` and `χ i e = 0` for every `i ≠ i₀`. -/
theorem exists_separating_hecke_element {K HAlg ι : Type*} [Field K]
    [CommRing HAlg] [Algebra K HAlg] [Finite ι]
    (χ : ι → (HAlg →ₐ[K] K)) (hχ : Function.Injective χ) (i₀ : ι) :
    ∃ e : HAlg, χ i₀ e = 1 ∧ ∀ i : ι, i ≠ i₀ → χ i e = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hsep : ∀ i : ι, i ≠ i₀ → ∃ a : HAlg, χ i₀ a = 1 ∧ χ i a = 0 := by
    intro i hi
    have hne : χ i₀ ≠ χ i := fun h ↦ hi (hχ h).symm
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hne
    have hsub : χ i₀ x - χ i x ≠ 0 := sub_ne_zero.mpr hx
    refine ⟨(χ i₀ x - χ i x)⁻¹ • (x - algebraMap K HAlg (χ i x)), ?_, ?_⟩
    · rw [map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        smul_eq_mul, inv_mul_cancel₀ hsub]
    · rw [map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self, smul_zero]
  choose a ha using fun i : {i : ι // i ≠ i₀} ↦ hsep i.1 i.2
  let b : ι → HAlg := fun i ↦ if h : i = i₀ then 1 else a ⟨i, h⟩
  refine ⟨∏ i ∈ Finset.univ.erase i₀, b i, ?_, ?_⟩
  · rw [map_prod]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hbi : b i = a ⟨i, hne⟩ := by
      dsimp only [b]
      split_ifs with h
      · exact absurd h hne
      · rfl
    rw [hbi]
    exact (ha ⟨i, hne⟩).1
  · intro j hj
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) ?_
    have hbj : b j = a ⟨j, hj⟩ := by
      dsimp only [b]
      split_ifs with h
      · exact absurd h hj
      · rfl
    rw [hbj]
    exact (ha ⟨j, hj⟩).2

/-- Trace of an endomorphism preserving every summand of a finite internal direct sum equals the
sum of the traces of its restrictions to the summands. -/
theorem trace_eq_sum_restrict_of_isInternal {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]
    (A : ι → Submodule K V) (hA : DirectSum.IsInternal A)
    (T : Module.End K V) (hT : ∀ i : ι, ∀ v ∈ A i, T v ∈ A i) :
    LinearMap.trace K V T = ∑ i : ι, LinearMap.trace K (A i) (T.restrict (hT i)) := by
  let v : ∀ i : ι, Module.Basis (Fin (Module.finrank K (A i))) K (A i) :=
    fun i ↦ Module.finBasis K (A i)
  let B : Module.Basis (Σ i : ι, Fin (Module.finrank K (A i))) K V := hA.collectedBasis v
  rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_eq_matrix_trace K (v i), Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hB : B ⟨i, a⟩ = (v i a : V) := by
    simp [B]
  rw [hB, hA.collectedBasis_repr_of_mem v (hT i (v i a) (v i a).2)]
  rfl

/-- **Isotypic trace isolation**: when `V` decomposes as an internal direct sum of isotypic
subspaces `isotypicSubspace ρH (χ i)`, multiplying `Φ ^ r` by a separating Hecke element `e`
(`χ i₀ e = 1` and `χ i e = 0` for `i ≠ i₀`) isolates the trace of `Φ ^ r` on the `i₀`-th isotypic
component. -/
theorem trace_pow_comp_hecke_eq_isotypic {K V HAlg ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [CommRing HAlg] [Algebra K HAlg] [Finite ι] [DecidableEq ι]
    (ρH : HAlg →ₐ[K] Module.End K V) (χ : ι → (HAlg →ₐ[K] K))
    (hdec : DirectSum.IsInternal fun i ↦ isotypicSubspace ρH (χ i))
    (Φ : Module.End K V) (hcomm : ∀ f : HAlg, Commute Φ (ρH f))
    (i₀ : ι) (e : HAlg) (he1 : χ i₀ e = 1) (he0 : ∀ i : ι, i ≠ i₀ → χ i e = 0) (r : ℕ) :
    LinearMap.trace K V ((Φ ^ r) ∘ₗ ρH e) =
      LinearMap.trace K (isotypicSubspace ρH (χ i₀))
        ((Φ.restrict (mem_isotypicSubspace_of_commute ρH (χ i₀) hcomm)) ^ r) := by
  have := Fintype.ofFinite ι
  have hΦr : ∀ i : ι, ∀ v ∈ isotypicSubspace ρH (χ i), (Φ ^ r) v ∈ isotypicSubspace ρH (χ i) := by
    intro i
    exact mem_isotypicSubspace_of_commute ρH (χ i) fun f ↦ (hcomm f).pow_left r
  have hT : ∀ i : ι, ∀ v ∈ isotypicSubspace ρH (χ i),
      ((Φ ^ r) ∘ₗ ρH e) v ∈ isotypicSubspace ρH (χ i) := by
    intro i v hv
    rw [LinearMap.comp_apply, (mem_isotypicSubspace_iff ρH (χ i)).mp hv e, map_smul]
    exact Submodule.smul_mem _ _ (hΦr i v hv)
  rw [trace_eq_sum_restrict_of_isInternal (fun i ↦ isotypicSubspace ρH (χ i)) hdec
    ((Φ ^ r) ∘ₗ ρH e) hT]
  rw [Finset.sum_eq_single i₀]
  · congr 1
    ext ⟨v, hv⟩
    have hpow_restrict :
        ∀ (k : ℕ) (w : isotypicSubspace ρH (χ i₀)),
          (((Φ.restrict (mem_isotypicSubspace_of_commute ρH (χ i₀) hcomm)) ^ k) w : V) =
            (Φ ^ k) (w : V) := by
      intro k
      induction k with
      | zero => intro w; rfl
      | succ k ih =>
        intro w
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change Φ (((Φ.restrict _) ^ k) w : V) = _
        rw [ih]
    rw [hpow_restrict r ⟨v, hv⟩]
    change (Φ ^ r) (ρH e v) = (Φ ^ r) v
    rw [(mem_isotypicSubspace_iff ρH (χ i₀)).mp hv e, he1, one_smul]
  · intro i _ hi
    have hzero : ((Φ ^ r) ∘ₗ ρH e).restrict (hT i) = 0 := by
      ext ⟨v, hv⟩
      change (Φ ^ r) (ρH e v) = 0
      rw [(mem_isotypicSubspace_iff ρH (χ i)).mp hv e, he0 i hi, zero_smul, map_zero]
    rw [hzero, map_zero]
  · intro hi₀
    exact absurd (Finset.mem_univ i₀) hi₀

/-- Combining character separation with isotypic trace isolation: for an injective finite family of
characters whose isotypic subspaces internally span `V`, there exists a single Hecke element `e`
isolating the trace of `Φ ^ r` on the `i₀`-th component simultaneously for all `r : ℕ`. -/
theorem exists_hecke_element_isolating_isotypic_trace {K V HAlg ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [CommRing HAlg] [Algebra K HAlg] [Finite ι] [DecidableEq ι]
    (ρH : HAlg →ₐ[K] Module.End K V) (χ : ι → (HAlg →ₐ[K] K)) (hχ : Function.Injective χ)
    (hdec : DirectSum.IsInternal fun i ↦ isotypicSubspace ρH (χ i))
    (Φ : Module.End K V) (hcomm : ∀ f : HAlg, Commute Φ (ρH f)) (i₀ : ι) :
    ∃ e : HAlg, ∀ r : ℕ,
      LinearMap.trace K V ((Φ ^ r) ∘ₗ ρH e) =
        LinearMap.trace K (isotypicSubspace ρH (χ i₀))
          ((Φ.restrict (mem_isotypicSubspace_of_commute ρH (χ i₀) hcomm)) ^ r) := by
  obtain ⟨e, he1, he0⟩ := exists_separating_hecke_element χ hχ i₀
  exact ⟨e, fun r ↦ trace_pow_comp_hecke_eq_isotypic ρH χ hdec Φ hcomm i₀ e he1 he0 r⟩

/-! ### Section 4: Instantiated Sanity and Sharpness Witnesses -/

/-- Positive Vandermonde uniqueness witness over `ℚ` with distinct nonzero bases `2, 3, 5` and
threshold `r₀ = 5`. -/
private theorem vandermonde_rat_witness (c : Fin 3 → ℚ)
    (h : ∀ r : ℕ, 5 ≤ r → c 0 * 2 ^ r + c 1 * 3 ^ r + c 2 * 5 ^ r = 0) :
    c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
  let lam : Fin 3 → ℚ := ![2, 3, 5]
  have hlam : Set.InjOn lam (Finset.univ : Finset (Fin 3)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hlam0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), lam i ≠ 0 := by
    intro i _
    fin_cases i <;> norm_num [lam]
  have hsum : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∑ i : Fin 3, c i * (lam i) ^ r = 0 := by
    refine ⟨5, fun r hr ↦ ?_⟩
    simpa [Fin.sum_univ_three, lam] using h r hr
  have hall := eq_zero_of_forall_ge_sum_mul_pow_eq_zero hlam hlam0 hsum
  exact ⟨hall 0 (Finset.mem_univ _), hall 1 (Finset.mem_univ _), hall 2 (Finset.mem_univ _)⟩

/-- Negative sharpness witness: when two bases coincide (`λ₁ = λ₂ = 2`), the exponential power sum
vanishes identically for nonzero coefficients `c = ![1, -1]`. -/
theorem vandermonde_coincident_bases_counterexample :
    ∃ (c lam : Fin 2 → ℚ),
      (∀ i : Fin 2, lam i ≠ 0) ∧
      (∀ r : ℕ, ∑ i : Fin 2, c i * (lam i) ^ r = 0) ∧
      c 0 ≠ 0 := by
  refine ⟨![1, -1], ![2, 2], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro r; simp [Fin.sum_univ_two]
  · norm_num

private theorem trace_toLin'_diagonal_pow {n : ℕ} (d : Fin n → ℂ) (r : ℕ) :
    LinearMap.trace ℂ (Fin n → ℂ) ((Matrix.toLin' (Matrix.diagonal d)) ^ r) =
      ∑ i : Fin n, (d i) ^ r := by
  have hpow : (Matrix.toLin' (Matrix.diagonal d)) ^ r =
      Matrix.toLin' ((Matrix.diagonal d) ^ r) := by
    change ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) (Matrix.diagonal d)) ^ r =
      (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) ((Matrix.diagonal d) ^ r)
    exact (map_pow (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)) (Matrix.diagonal d) r).symm
  rw [hpow, Matrix.trace_toLin'_eq, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem isUnit_toLin'_diagonal {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.toLin' (Matrix.diagonal d)) := by
  rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.det_toLin', Matrix.det_diagonal,
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i

/-- Concrete recovery witness (`n = 2`, `a = 2`, `V = Fin 4 → ℂ`, eigenvalues `6, 10` each with
multiplicity `2`): asymptotic trace agreement for `r ≥ 7` recovers the exact root multiset,
dimension `4`, `r = 1` trace `32`, and reversed characteristic polynomial
`(1 - 6 X)^2 (1 - 10 X)^2`. -/
theorem recovery_witness_dim_four :
    let Φ : Module.End ℂ (Fin 4 → ℂ) := Matrix.toLin' (Matrix.diagonal ![6, 6, 10, 10])
    let μ : Fin 2 → ℂˣ := ![Units.mk0 6 (by norm_num), Units.mk0 10 (by norm_num)]
    Φ.charpoly.roots = 2 • (Finset.univ.val.map fun j ↦ (μ j : ℂ)) ∧
      Module.finrank ℂ (Fin 4 → ℂ) = 2 * 2 ∧
      LinearMap.trace ℂ (Fin 4 → ℂ) Φ = 32 ∧
      LinearMap.projectiveCharpolyRev Φ =
        (1 - Polynomial.C (6 : ℂ) * Polynomial.X) ^ 2 *
          (1 - Polynomial.C (10 : ℂ) * Polynomial.X) ^ 2 := by
  intro Φ μ
  have hΦ : IsUnit Φ := isUnit_toLin'_diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have htr : ∀ r : ℕ, 7 ≤ r →
      LinearMap.trace ℂ (Fin 4 → ℂ) (Φ ^ r) = ((2 : ℕ) : ℂ) * ∑ j : Fin 2, (μ j : ℂ) ^ r := by
    intro r _
    rw [trace_toLin'_diagonal_pow]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, μ, Units.val_mk0, Nat.cast_ofNat]
    ring
  obtain ⟨hroots, hdim, hall, hrev⟩ :=
    roots_charpoly_eq_of_trace_pow_eq_ge Φ hΦ 2 μ htr
  refine ⟨hroots, hdim, ?_, ?_⟩
  · have h1 := hall 1
    simp only [pow_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      μ, Units.val_mk0, Nat.cast_ofNat] at h1
    norm_num at h1
    exact h1
  · simpa [Fin.prod_univ_two, μ] using hrev

/-- Concrete recovery witness (`n = 3`, `a = 1`, `V = Fin 3 → ℂ`, eigenvalues `8, 12, 28`):
asymptotic trace agreement for `r ≥ 7` recovers the exact root multiset, dimension `3`,
`r = 1` trace `48`, and reversed characteristic polynomial `(1 - 8 X)(1 - 12 X)(1 - 28 X)`. -/
theorem recovery_witness_dim_three :
    let Φ : Module.End ℂ (Fin 3 → ℂ) := Matrix.toLin' (Matrix.diagonal ![8, 12, 28])
    let μ : Fin 3 → ℂˣ :=
      ![Units.mk0 8 (by norm_num), Units.mk0 12 (by norm_num), Units.mk0 28 (by norm_num)]
    Φ.charpoly.roots = 1 • (Finset.univ.val.map fun j ↦ (μ j : ℂ)) ∧
      Module.finrank ℂ (Fin 3 → ℂ) = 3 * 1 ∧
      LinearMap.trace ℂ (Fin 3 → ℂ) Φ = 48 ∧
      LinearMap.projectiveCharpolyRev Φ =
        (1 - Polynomial.C (8 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (12 : ℂ) * Polynomial.X) *
          (1 - Polynomial.C (28 : ℂ) * Polynomial.X) := by
  intro Φ μ
  have hΦ : IsUnit Φ := isUnit_toLin'_diagonal (fun i ↦ by fin_cases i <;> norm_num)
  have htr : ∀ r : ℕ, 7 ≤ r →
      LinearMap.trace ℂ (Fin 3 → ℂ) (Φ ^ r) = ((1 : ℕ) : ℂ) * ∑ j : Fin 3, (μ j : ℂ) ^ r := by
    intro r _
    rw [trace_toLin'_diagonal_pow]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      μ, Units.val_mk0, Nat.cast_one]
    ring
  obtain ⟨hroots, hdim, hall, hrev⟩ :=
    roots_charpoly_eq_of_trace_pow_eq_ge Φ hΦ 1 μ htr
  refine ⟨hroots, hdim, ?_, ?_⟩
  · have h1 := hall 1
    simp only [pow_one, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, μ, Units.val_mk0, Nat.cast_one] at h1
    norm_num at h1
    exact h1
  · simpa [Fin.prod_univ_three, μ, mul_assoc] using hrev

end PaperLib.AlgebraicGeometry.ShimuraVariety.StabilizedShimuraTraceVirtual
