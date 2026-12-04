module

public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.AdicCompletion.Flat.Basic

/-!
# Polynomial Module McCoy Theorem and Adic Completion Permanence for Regular Sequences

This module develops polynomial-module and `I`-adic completion extension / descent properties for
regular elements, weakly regular sequences, and regular sequences over commutative rings:

- **McCoy's theorem and sequence permanence on `PolynomialModule R M`**
  (`PolynomialModule.isSMulRegular_iff_torsionBySet_eq_bot`,
  `PolynomialModule.isSMulRegular_iff_forall_coeff_smul_eq_zero`,
  `PolynomialModule.isWeaklyRegular_map_C_iff`, `PolynomialModule.isWeaklyRegular_iff`,
  `PolynomialModule.isRegular_map_C_iff`, `PolynomialModule.isRegular_iff`,
  `PolynomialModule.isWeaklyRegular_map_C_append_X`,
  `PolynomialModule.isRegular_map_C_append_X_iff`): characterization of `M[X]`-regular polynomials
  in `R[X]` by vanishing simultaneous coefficient torsion on `M`, two-way transfer of weak and
  strict sequence regularity between `M` and `M[X]`, and extension by the indeterminate `X`.
- **Adic completion permanence and faithfully flat descent**
  (`IsSMulRegular.adicCompletion_of_finite`,
  `RingTheory.Sequence.IsWeaklyRegular.adicCompletion_of_finite`,
  `RingTheory.Sequence.IsWeaklyRegular.adicCompletion_map_algebraMap_of_finite`,
  `AdicCompletion.isSMulRegular_iff_of_le_jacobson`,
  `AdicCompletion.isWeaklyRegular_iff_of_le_jacobson`,
  `AdicCompletion.isRegular_iff_of_le_jacobson`, and maximal-ideal local specializations): flat
  ascent of regular elements and weakly regular sequences to `AdicCompletion I M` for finitely
  generated modules over Noetherian rings, and two-way faithfully flat descent when `I` lies in the
  Jacobson radical.

## Main declarations

- `PolynomialModule.isSMulRegular_iff_forall_coeff_smul_eq_zero`,
  `PolynomialModule.isSMulRegular_iff_torsionBySet_eq_bot`,
  `PolynomialModule.isSMulRegular_ring_iff`, `PolynomialModule.isSMulRegular_X`,
  `PolynomialModule.isWeaklyRegular_map_C_iff`, `PolynomialModule.isWeaklyRegular_iff`,
  `PolynomialModule.isRegular_map_C_iff`, `PolynomialModule.isRegular_iff`,
  `PolynomialModule.isWeaklyRegular_map_C_append_X`,
  `PolynomialModule.isRegular_map_C_append_X_iff`
- `IsSMulRegular.adicCompletion_of_finite`,
  `RingTheory.Sequence.IsWeaklyRegular.adicCompletion_map_algebraMap_of_finite`,
  `RingTheory.Sequence.IsWeaklyRegular.adicCompletion_of_finite`,
  `AdicCompletion.isSMulRegular_iff_of_le_jacobson`,
  `AdicCompletion.isWeaklyRegular_iff_of_le_jacobson`,
  `AdicCompletion.isRegular_iff_of_le_jacobson`,
  `AdicCompletion.isSMulRegular_iff_of_le_maximalIdeal`,
  `AdicCompletion.isWeaklyRegular_iff_of_le_maximalIdeal`,
  `AdicCompletion.isRegular_iff_of_le_maximalIdeal`
-/

public section

universe u v w

open RingTheory.Sequence
open scoped Pointwise TensorProduct

/-! ### 1. McCoy's theorem and sequence permanence on `PolynomialModule R M` -/

namespace PolynomialModule

open Polynomial

section McCoyAndSequences

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private noncomputable def maxSupp (q : ℕ →₀ M) : ℕ :=
  q.support.sup id

private lemma coeff_eq_zero_of_maxSupp_lt {g : PolynomialModule R M} {j : ℕ}
    (hj : maxSupp g.coeff < j) : g.coeff j = 0 := by
  by_contra hne
  exact hj.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne))

private lemma coeff_maxSupp_ne_zero {g : PolynomialModule R M} (hg : g ≠ 0) :
    g.coeff (maxSupp g.coeff) ≠ 0 := by
  have hnonempty : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ hg (coeff_eq_zero.mp h)
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup _ hnonempty id
  change maxSupp g.coeff = k at hk_eq
  rw [hk_eq]
  exact Finsupp.mem_support_iff.mp hk_mem

private lemma coeff_smul_ring (r : R) (g : PolynomialModule R M) (j : ℕ) :
    (r • g).coeff j = r • g.coeff j := by
  change ((coeffLinearEquiv R R) (r • g)) j = r • g.coeff j
  simp

/-- **McCoy's theorem for polynomial modules (elementwise form).** A polynomial `f : R[X]` is
regular on `PolynomialModule R M` if and only if every `m : M` annihilated by all coefficients of
`f` vanishes. -/
theorem isSMulRegular_iff_forall_coeff_smul_eq_zero (f : R[X]) :
    IsSMulRegular (PolynomialModule R M) f ↔
      ∀ m : M, (∀ i : ℕ, f.coeff i • m = 0) → m = 0 := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro hf m hm
    have hfg : f • single R 0 m = 0 := by
      ext k
      simp [smul_single_apply, hm k]
    have h0 : single R 0 m = 0 := hf (single R 0 m) hfg
    simpa using congrArg (fun p : PolynomialModule R M ↦ p.coeff 0) h0
  · intro hm g hfg
    by_contra hg
    suffices ∀ d : ℕ, ∀ q : PolynomialModule R M, maxSupp q.coeff = d → f • q = 0 → q = 0 from
      hg (this (maxSupp g.coeff) g rfl hfg)
    intro d
    induction d using Nat.strong_induction_on with
    | ind N ih =>
      intro q hd hfq
      by_contra hq
      have hqN : q.coeff N ≠ 0 := hd ▸ coeff_maxSupp_ne_zero hq
      have hex : ∃ i ∈ f.support, f.coeff i • q ≠ 0 := by
        by_contra! hall
        refine hqN (hm (q.coeff N) fun i ↦ ?_)
        by_cases hi : i ∈ f.support
        · simpa only [coeff_smul_ring, coeff_zero, Finsupp.zero_apply] using
            congrArg (fun p : PolynomialModule R M ↦ p.coeff N) (hall i hi)
        · rw [Polynomial.notMem_support_iff.mp hi, zero_smul]
      classical
      let S := f.support.filter (fun i ↦ f.coeff i • q ≠ 0)
      have hS_ne : S.Nonempty := by
        obtain ⟨i, hi, hne⟩ := hex
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
      let i₀ := S.max' hS_ne
      have hi₀_ne : f.coeff i₀ • q ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hgt : ∀ i > i₀, f.coeff i • q = 0 := by
        intro i hi
        by_cases his : i ∈ f.support
        · by_contra hne
          exact hi.not_ge (Finset.le_max' S i (Finset.mem_filter.mpr ⟨his, hne⟩))
        · rw [Polynomial.notMem_support_iff.mp his, zero_smul]
      have hcoeff0 : (f • q).coeff (i₀ + N) = 0 := by simp [hfq]
      rw [smul_apply] at hcoeff0
      have hsum : ∑ x ∈ Finset.antidiagonal (i₀ + N), f.coeff x.1 • q.coeff x.2 =
          f.coeff i₀ • q.coeff N := by
        refine Finset.sum_eq_single (i₀, N) ?_ (by simp)
        rintro ⟨i, j⟩ hij hne_pair
        rw [Finset.mem_antidiagonal] at hij
        obtain hi_lt | rfl | hi_gt := lt_trichotomy i i₀
        · have hj_gt : maxSupp q.coeff < j := by omega
          rw [coeff_eq_zero_of_maxSupp_lt hj_gt, smul_zero]
        · exfalso; apply hne_pair; ext <;> omega
        · simpa only [coeff_smul_ring, coeff_zero, Finsupp.zero_apply] using
            congrArg (fun p : PolynomialModule R M ↦ p.coeff j) (hgt i hi_gt)
      rw [hsum] at hcoeff0
      let q' : PolynomialModule R M := f.coeff i₀ • q
      have hfq' : f • q' = 0 := by
        change f • (f.coeff i₀ • q) = 0
        rw [smul_comm, hfq, smul_zero]
      have hq'_ge : ∀ j ≥ N, q'.coeff j = 0 := by
        intro j hj
        rw [coeff_smul_ring]
        rcases hj.eq_or_lt with rfl | hj_lt
        · exact hcoeff0
        · rw [coeff_eq_zero_of_maxSupp_lt (g := q) (hd.symm ▸ hj_lt), smul_zero]
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · refine hi₀_ne ?_
        ext j
        simpa using hq'_ge j (Nat.zero_le j)
      · have hmax_lt : maxSupp q'.coeff < N := by
          rw [maxSupp, Finset.sup_lt_iff hN_pos]
          intro j hj
          by_contra! hge
          exact Finsupp.mem_support_iff.mp hj (hq'_ge j hge)
        exact hi₀_ne (ih (maxSupp q'.coeff) hmax_lt q' rfl hfq')

/-- **McCoy's theorem for polynomial modules (torsion-submodule form).** A polynomial `f : R[X]` is
regular on `PolynomialModule R M` if and only if the simultaneous coefficient-torsion submodule
`Submodule.torsionBySet R M (Set.range f.coeff)` is trivial. -/
theorem isSMulRegular_iff_torsionBySet_eq_bot (f : R[X]) :
    IsSMulRegular (PolynomialModule R M) f ↔
      Submodule.torsionBySet R M (Set.range f.coeff) = ⊥ := by
  rw [isSMulRegular_iff_forall_coeff_smul_eq_zero, Submodule.eq_bot_iff]
  refine forall_congr' fun m ↦ ?_
  simp [Submodule.mem_torsionBySet_iff]

private noncomputable def mapLinear {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    PolynomialModule R M →ₗ[R[X]] PolynomialModule R N where
  toFun := map R f
  map_add' := (map R f).map_add
  map_smul' p q := by
    simpa [Polynomial.map_id] using map_smul R f p q

private noncomputable def mapLinearEquiv {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : PolynomialModule R M ≃ₗ[R[X]] PolynomialModule R N :=
  LinearEquiv.ofLinearMap (mapLinear e.toLinearMap) (mapLinear e.symm.toLinearMap)
    (LinearMap.ext fun g ↦ by
      ext j
      change e (e.symm (g.coeff j)) = g.coeff j
      exact e.apply_symm_apply _)
    (LinearMap.ext fun g ↦ by
      ext j
      change e.symm (e (g.coeff j)) = g.coeff j
      exact e.symm_apply_apply _)

private noncomputable def quotMapCSMulTopEquiv (I : Ideal R) :
    (PolynomialModule R M ⧸ (I.map Polynomial.C • (⊤ : Submodule R[X] (PolynomialModule R M))))
      ≃ₗ[R[X]] PolynomialModule R (M ⧸ (I • (⊤ : Submodule R M))) := by
  let π : PolynomialModule R M →ₗ[R[X]] PolynomialModule R (M ⧸ (I • (⊤ : Submodule R M))) :=
    mapLinear (I • (⊤ : Submodule R M)).mkQ
  have hsurj : Function.Surjective π := by
    intro q
    induction q using PolynomialModule.induction_linear with
    | zero => exact ⟨0, map_zero π⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add π x' y'⟩
    | single n y =>
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨single R n m, map_single R _ n m⟩
  have hker : LinearMap.ker π =
      I.map Polynomial.C • (⊤ : Submodule R[X] (PolynomialModule R M)) := by
    apply le_antisymm
    · intro g hg
      rw [LinearMap.mem_ker] at hg
      have hg' : ∀ k : ℕ, g.coeff k ∈ I • (⊤ : Submodule R M) := by
        intro k
        have hk :=
          congrArg (fun p : PolynomialModule R (M ⧸ (I • (⊤ : Submodule R M))) ↦ p.coeff k) hg
        simpa [π, mapLinear, PolynomialModule.map, Submodule.Quotient.mk_eq_zero] using hk
      have hdecomp : g = ∑ k ∈ g.coeff.support, single R k (g.coeff k) := by
        ext j
        simp [Finsupp.single_apply]
      rw [hdecomp]
      refine sum_mem fun k _ ↦ ?_
      refine Submodule.smul_induction_on (hg' k) ?_ ?_
      · intro r hr m _
        have hsingle : single R k (r • m) = Polynomial.C r • single R k m := by
          rw [← Polynomial.monomial_zero_left, monomial_smul_single, zero_add]
        rw [hsingle]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem Polynomial.C hr) Submodule.mem_top
      · intro x y hx hy
        rw [single_add]
        exact add_mem hx hy
    · rw [Submodule.smul_le]
      intro f hf g _
      rw [LinearMap.mem_ker]
      refine Submodule.span_induction (p := fun f _ ↦ π (f • g) = 0) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨r, hr, rfl⟩
        rw [LinearMap.map_smul]
        ext k
        have hk : (Polynomial.C r • π g).coeff k = r • (π g).coeff k := by
          rw [← Polynomial.monomial_zero_left, monomial_smul_apply]
          simp
        rw [hk]
        simp only [coeff_zero, Finsupp.zero_apply]
        obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ ((π g).coeff k)
        rw [← hm, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · simp
      · intro f₁ f₂ _ _ h₁ h₂
        rw [add_smul, map_add, h₁, h₂, add_zero]
      · intro p f₁ _ h₁
        rw [smul_eq_mul, mul_smul, LinearMap.map_smul, h₁, smul_zero]
  exact Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ π.quotKerEquivOfSurjective hsurj

private lemma subsingleton_iff_subsingleton {N : Type*} [AddCommGroup N] [Module R N] :
    Subsingleton (PolynomialModule R N) ↔ Subsingleton N :=
  ⟨fun h ↦ subsingleton_iff_forall_eq 0 |>.mpr fun m ↦ by
      simpa using congrArg (fun p : PolynomialModule R N ↦ p.coeff 0) (h.elim (single R 0 m) 0),
    fun _ ↦ inferInstance⟩

private lemma top_eq_span_X_smul_top_iff :
    (⊤ : Submodule R[X] (PolynomialModule R M)) = Ideal.span {(Polynomial.X : R[X])} • ⊤ ↔
      Subsingleton M := by
  constructor
  · intro h
    refine subsingleton_iff_forall_eq 0 |>.mpr fun m ↦ ?_
    have hmem : single R 0 m ∈
        Ideal.span {(Polynomial.X : R[X])} • (⊤ : Submodule R[X] (PolynomialModule R M)) := by
      rw [← h]; exact Submodule.mem_top
    rw [Submodule.ideal_span_singleton_smul] at hmem
    obtain ⟨g, -, hg⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
    have hk := congrArg (fun p : PolynomialModule R M ↦ p.coeff 0) hg
    rw [← Polynomial.monomial_one_one_eq_X, monomial_smul_apply] at hk
    simpa using hk.symm
  · intro h
    exact Subsingleton.elim _ _

/-- Multiplication by the indeterminate `X : R[X]` is always injective on `PolynomialModule R M`. -/
theorem isSMulRegular_X : IsSMulRegular (PolynomialModule R M) (Polynomial.X : R[X]) := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro g hg
  ext k
  have hk := congrArg (fun p : PolynomialModule R M ↦ p.coeff (k + 1)) hg
  rw [← Polynomial.monomial_one_one_eq_X, monomial_smul_apply] at hk
  simpa using hk

/-- A scalar `r : R` is regular on `PolynomialModule R M` if and only if `r` is regular on `M`. -/
@[simp, grind =]
theorem isSMulRegular_ring_iff (r : R) :
    IsSMulRegular (PolynomialModule R M) r ↔ IsSMulRegular M r := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul, isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro hr m hm
    have h0 : single R 0 m = 0 := hr (single R 0 m) (by rw [← single_smul, hm, single_zero])
    simpa using congrArg (fun p : PolynomialModule R M ↦ p.coeff 0) h0
  · intro hr g hg
    ext k
    exact hr (g.coeff k)
      (by simpa [coeff_smul_ring] using congrArg (fun p : PolynomialModule R M ↦ p.coeff k) hg)

/-- A constant-polynomial sequence `rs.map Polynomial.C` in `R[X]` is weakly regular on
`PolynomialModule R M` if and only if `rs` is weakly `M`-regular. -/
@[simp, grind =]
theorem isWeaklyRegular_map_C_iff (rs : List R) :
    RingTheory.Sequence.IsWeaklyRegular (PolynomialModule R M)
        (rs.map (Polynomial.C : R →+* R[X])) ↔
      RingTheory.Sequence.IsWeaklyRegular M rs := by
  induction rs generalizing M with
  | nil => simp
  | cons r rs' ih =>
    simp only [List.map_cons, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    have hr : IsSMulRegular (PolynomialModule R M) (Polynomial.C r) ↔ IsSMulRegular M r := by
      rw [← Polynomial.algebraMap_eq, isSMulRegular_algebraMap_iff R[X], isSMulRegular_ring_iff]
    have hq_eq : (Polynomial.C r • (⊤ : Submodule R[X] (PolynomialModule R M))) =
        (Ideal.span {r}).map Polynomial.C • ⊤ := by
      rw [Ideal.map_span, Set.image_singleton, Submodule.ideal_span_singleton_smul]
    let e : QuotSMulTop (Polynomial.C r) (PolynomialModule R M) ≃ₗ[R[X]]
        PolynomialModule R (QuotSMulTop r M) :=
      Submodule.quotEquivOfEq _ _ hq_eq ≪≫ₗ quotMapCSMulTopEquiv (Ideal.span {r}) ≪≫ₗ
        mapLinearEquiv (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul r ⊤))
    rw [hr, e.isWeaklyRegular_congr, ih]

/-- A finite sequence `rs : List R` is weakly regular on `PolynomialModule R M` if and only if `rs`
is weakly `M`-regular. -/
@[simp, grind =]
theorem isWeaklyRegular_iff (rs : List R) :
    RingTheory.Sequence.IsWeaklyRegular (PolynomialModule R M) rs ↔
      RingTheory.Sequence.IsWeaklyRegular M rs := by
  rw [← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff R[X] (PolynomialModule R M) rs,
    Polynomial.algebraMap_eq, isWeaklyRegular_map_C_iff]

/-- A constant-polynomial sequence `rs.map Polynomial.C` in `R[X]` is regular on
`PolynomialModule R M` if and only if `rs` is `M`-regular. -/
@[simp, grind =]
theorem isRegular_map_C_iff (rs : List R) :
    RingTheory.Sequence.IsRegular (PolynomialModule R M) (rs.map (Polynomial.C : R →+* R[X])) ↔
      RingTheory.Sequence.IsRegular M rs := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isRegular_iff,
    isWeaklyRegular_map_C_iff]
  refine and_congr_right' ?_
  rw [ne_eq, ne_eq, eq_comm (a := (⊤ : Submodule R[X] _)), eq_comm (a := (⊤ : Submodule R M)),
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff,
    ← Ideal.map_ofList]
  exact not_congr <|
    (quotMapCSMulTopEquiv (M := M) (Ideal.ofList rs)).toEquiv.subsingleton_congr.trans
      subsingleton_iff_subsingleton

/-- A finite sequence `rs : List R` is regular on `PolynomialModule R M` if and only if `rs` is
`M`-regular. -/
@[simp, grind =]
theorem isRegular_iff (rs : List R) :
    RingTheory.Sequence.IsRegular (PolynomialModule R M) rs ↔
      RingTheory.Sequence.IsRegular M rs := by
  rw [← isRegular_map_C_iff (M := M), RingTheory.Sequence.isRegular_iff,
    RingTheory.Sequence.isRegular_iff, isWeaklyRegular_iff, isWeaklyRegular_map_C_iff]
  refine and_congr_right' ?_
  rw [ne_eq, ne_eq, ← Submodule.restrictScalars_inj R R[X], ← Ideal.map_ofList,
    ← Polynomial.algebraMap_eq, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]

/-- If `rs : List R` is weakly `M`-regular, then `rs.map Polynomial.C ++ [Polynomial.X]` is weakly
regular on `PolynomialModule R M`. -/
theorem isWeaklyRegular_map_C_append_X {rs : List R}
    (h : RingTheory.Sequence.IsWeaklyRegular M rs) :
    RingTheory.Sequence.IsWeaklyRegular (PolynomialModule R M)
      (rs.map (Polynomial.C : R →+* R[X]) ++ [Polynomial.X]) := by
  rw [RingTheory.Sequence.isWeaklyRegular_append_iff, isWeaklyRegular_map_C_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff, ← Ideal.map_ofList]
  exact ⟨h, ((quotMapCSMulTopEquiv (M := M) (Ideal.ofList rs)).isSMulRegular_congr
    Polynomial.X).mpr isSMulRegular_X⟩

/-- Given a weakly `M`-regular sequence `rs : List R`, the extended sequence
`rs.map Polynomial.C ++ [Polynomial.X]` in `R[X]` is regular on `PolynomialModule R M` if and only
if `Ideal.ofList rs • ⊤ ≠ ⊤` in `M`. -/
theorem isRegular_map_C_append_X_iff {rs : List R}
    (h : RingTheory.Sequence.IsWeaklyRegular M rs) :
    RingTheory.Sequence.IsRegular (PolynomialModule R M)
        (rs.map (Polynomial.C : R →+* R[X]) ++ [Polynomial.X]) ↔
      (⊤ : Submodule R M) ≠ Ideal.ofList rs • ⊤ := by
  rw [RingTheory.Sequence.isRegular_iff, and_iff_right (isWeaklyRegular_map_C_append_X h),
    ne_eq, ne_eq, eq_comm (a := (⊤ : Submodule R[X] _)), eq_comm (a := (⊤ : Submodule R M)),
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  set I := Ideal.ofList rs
  set J : Submodule R[X] (PolynomialModule R M) :=
    I.map Polynomial.C • (⊤ : Submodule R[X] (PolynomialModule R M))
  set K : Submodule R[X] (PolynomialModule R M) :=
    (Polynomial.X : R[X]) • (⊤ : Submodule R[X] (PolynomialModule R M))
  have heq : (Ideal.ofList (rs.map (Polynomial.C : R →+* R[X]) ++ [Polynomial.X]) •
      (⊤ : Submodule R[X] (PolynomialModule R M))) = J ⊔ K := by
    rw [Ideal.ofList_append, ← Ideal.map_ofList, Ideal.ofList_singleton, Submodule.sup_smul,
      Submodule.ideal_span_singleton_smul]
  let e1 : (PolynomialModule R M ⧸
      (Ideal.ofList (rs.map (Polynomial.C : R →+* R[X]) ++ [Polynomial.X]) •
        (⊤ : Submodule R[X] (PolynomialModule R M)))) ≃ₗ[R[X]]
      QuotSMulTop (Polynomial.X : R[X]) (PolynomialModule R M ⧸ J) :=
    Submodule.quotEquivOfEq _ _ heq ≪≫ₗ
      (Submodule.quotientQuotientEquivQuotientSup J K).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by
        rw [Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ])
  let e2 : QuotSMulTop (Polynomial.X : R[X]) (PolynomialModule R M ⧸ J) ≃ₗ[R[X]]
      QuotSMulTop (Polynomial.X : R[X]) (PolynomialModule R (M ⧸ (I • (⊤ : Submodule R M)))) :=
    QuotSMulTop.congr (Polynomial.X : R[X]) (quotMapCSMulTopEquiv (M := M) I)
  refine not_congr <| (e1.trans e2).toEquiv.subsingleton_congr.trans ?_
  rw [Submodule.Quotient.subsingleton_iff, ← Submodule.ideal_span_singleton_smul,
    eq_comm, top_eq_span_X_smul_top_iff]

end McCoyAndSequences

end PolynomialModule

/-! ### 2. Adic completion permanence and faithfully flat descent -/

section FaithfullyFlatHelpers

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {M : Type w} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]
  [Module S N] [IsScalarTower R S N]

private theorem isSMulRegular_iff_of_faithfullyFlat_of_isBaseChange [Module.FaithfullyFlat R S]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f) (x : R) :
    IsSMulRegular N x ↔ IsSMulRegular M x := by
  have heq : IsSMulRegular N x ↔ IsSMulRegular (S ⊗[R] M) x :=
    (hf.equiv.restrictScalars R).symm.isSMulRegular_congr x
  rw [heq]
  change Function.Injective (DistribSMul.toLinearMap R (S ⊗[R] M) x) ↔
    Function.Injective (DistribSMul.toLinearMap R M x)
  rw [← LinearMap.lTensor_smul_action S M x,
    Module.FaithfullyFlat.lTensor_injective_iff_injective R S]

private theorem isWeaklyRegular_iff_of_faithfullyFlat_of_isBaseChange [Module.FaithfullyFlat R S]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f) (rs : List R) :
    RingTheory.Sequence.IsWeaklyRegular N rs ↔ RingTheory.Sequence.IsWeaklyRegular M rs := by
  rw [← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S N rs]
  induction rs generalizing M N with
  | nil => simp
  | cons x rs' ih =>
    simp only [List.map_cons, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    have e := (QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop x M S).symm ≪≫ₗ
      QuotSMulTop.congr (algebraMap R S x) hf.equiv
    have hg : IsBaseChange S <|
        e.toLinearMap.restrictScalars R ∘ₗ TensorProduct.mk R S (QuotSMulTop x M) 1 :=
      IsBaseChange.of_equiv e fun _ ↦ by simp
    have hx : IsSMulRegular N (algebraMap R S x) ↔ IsSMulRegular M x := by
      rw [isSMulRegular_algebraMap_iff S]
      exact isSMulRegular_iff_of_faithfullyFlat_of_isBaseChange hf x
    rw [hx, ← ih hg, RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S]

private theorem isRegular_iff_of_faithfullyFlat_of_isBaseChange [Module.FaithfullyFlat R S]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f) (rs : List R) :
    RingTheory.Sequence.IsRegular N rs ↔ RingTheory.Sequence.IsRegular M rs := by
  have hmap : RingTheory.Sequence.IsRegular N (rs.map (algebraMap R S)) ↔
      RingTheory.Sequence.IsRegular N rs := by
    rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isRegular_iff,
      RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S N rs]
    refine and_congr_right' ?_
    rw [ne_eq, ne_eq, ← Submodule.restrictScalars_inj R S, ← Ideal.map_ofList,
      Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  rw [← hmap, RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isRegular_iff,
    RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S N rs,
    isWeaklyRegular_iff_of_faithfullyFlat_of_isBaseChange hf rs]
  refine and_congr_right' ?_
  rw [← Ideal.map_ofList]
  simpa [ne_comm] using hf.map_smul_top_ne_top_iff_of_faithfullyFlat R M (Ideal.ofList rs)

end FaithfullyFlatHelpers

section AdicCompletionPermanence

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
  {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

private lemma adicCompletion_ofTensorProduct_bijective :
    Function.Bijective (AdicCompletion.ofTensorProduct I M) := by
  have : Small.{u} M := Module.Finite.small R M
  let e : Shrink.{u} M ≃ₗ[R] M := Shrink.linearEquiv R M
  have : Module.Finite R (Shrink.{u} M) := Module.Finite.equiv e.symm
  let eT : AdicCompletion I R ⊗[R] Shrink.{u} M ≃ₗ[AdicCompletion I R] AdicCompletion I R ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) e
  let eA : AdicCompletion I (Shrink.{u} M) ≃ₗ[AdicCompletion I R] AdicCompletion I M :=
    LinearEquiv.ofLinearMap (AdicCompletion.map I e.toLinearMap)
      (AdicCompletion.map I e.symm.toLinearMap)
      (by ext x; simp)
      (by ext x; simp)
  have hcomp : AdicCompletion.ofTensorProduct I M ∘ₗ eT.toLinearMap =
      eA.toLinearMap ∘ₗ AdicCompletion.ofTensorProduct I (Shrink.{u} M) := by
    ext r x
    simp [eT, eA]
  have hbij := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I (Shrink.{u} M)
  have hbij_rhs : Function.Bijective
      (eA.toLinearMap ∘ₗ AdicCompletion.ofTensorProduct I (Shrink.{u} M)) :=
    eA.bijective.comp hbij
  rw [← hcomp, LinearMap.coe_comp] at hbij_rhs
  exact Function.Bijective.of_comp_iff (AdicCompletion.ofTensorProduct I M)
    eT.bijective |>.mp hbij_rhs

private lemma adicCompletion_isBaseChange_of :
    IsBaseChange (AdicCompletion I R) (AdicCompletion.of I M) := by
  let e := LinearEquiv.ofBijective (AdicCompletion.ofTensorProduct I M)
    (adicCompletion_ofTensorProduct_bijective I)
  exact IsBaseChange.of_equiv e fun m ↦ by simp [e]

/-- Over a commutative Noetherian ring `R`, any `M`-regular element `x : R` on a finitely generated
`R`-module `M` remains regular on its `I`-adic completion `AdicCompletion I M`. -/
theorem IsSMulRegular.adicCompletion_of_finite {x : R} (hx : IsSMulRegular M x) :
    IsSMulRegular (AdicCompletion I M) x := by
  rw [← isSMulRegular_algebraMap_iff (AdicCompletion I R)]
  exact hx.of_flat_of_isBaseChange (adicCompletion_isBaseChange_of I)

/-- Over a commutative Noetherian ring `R`, if `rs : List R` is weakly `M`-regular on a finitely
generated `R`-module `M`, then its image in `AdicCompletion I R` is weakly regular on
`AdicCompletion I M`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.adicCompletion_map_algebraMap_of_finite
    {rs : List R} (hrs : RingTheory.Sequence.IsWeaklyRegular M rs) :
    RingTheory.Sequence.IsWeaklyRegular (AdicCompletion I M)
      (rs.map (algebraMap R (AdicCompletion I R))) :=
  hrs.of_flat_of_isBaseChange (adicCompletion_isBaseChange_of I)

/-- Over a commutative Noetherian ring `R`, any weakly `M`-regular sequence `rs : List R` on a
finitely generated `R`-module `M` remains weakly regular on `AdicCompletion I M`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.adicCompletion_of_finite
    {rs : List R} (hrs : RingTheory.Sequence.IsWeaklyRegular M rs) :
    RingTheory.Sequence.IsWeaklyRegular (AdicCompletion I M) rs :=
  (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (AdicCompletion I R)
    (AdicCompletion I M) rs).mp (hrs.adicCompletion_map_algebraMap_of_finite I)

namespace AdicCompletion

variable {I}

/-- Over a commutative Noetherian ring `R` with `I ≤ (⊥ : Ideal R).jacobson` and a finitely
generated `R`-module `M`, an element `x : R` is regular on `AdicCompletion I M` if and only if `x`
is `M`-regular. -/
theorem isSMulRegular_iff_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson) (x : R) :
    IsSMulRegular (AdicCompletion I M) x ↔ IsSMulRegular M x := by
  have : Module.FaithfullyFlat R (AdicCompletion I R) := faithfullyFlat_of_le_jacobson hI
  exact isSMulRegular_iff_of_faithfullyFlat_of_isBaseChange (adicCompletion_isBaseChange_of I) x

/-- Over a commutative Noetherian ring `R` with `I ≤ (⊥ : Ideal R).jacobson` and a finitely
generated `R`-module `M`, a sequence `rs : List R` is weakly regular on `AdicCompletion I M` if and
only if `rs` is weakly `M`-regular. -/
theorem isWeaklyRegular_iff_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson) (rs : List R) :
    RingTheory.Sequence.IsWeaklyRegular (AdicCompletion I M) rs ↔
      RingTheory.Sequence.IsWeaklyRegular M rs := by
  have : Module.FaithfullyFlat R (AdicCompletion I R) := faithfullyFlat_of_le_jacobson hI
  exact isWeaklyRegular_iff_of_faithfullyFlat_of_isBaseChange
    (adicCompletion_isBaseChange_of I) rs

/-- Over a commutative Noetherian ring `R` with `I ≤ (⊥ : Ideal R).jacobson` and a finitely
generated `R`-module `M`, a sequence `rs : List R` is regular on `AdicCompletion I M` if and only if
`rs` is `M`-regular. -/
theorem isRegular_iff_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson) (rs : List R) :
    RingTheory.Sequence.IsRegular (AdicCompletion I M) rs ↔
      RingTheory.Sequence.IsRegular M rs := by
  have : Module.FaithfullyFlat R (AdicCompletion I R) := faithfullyFlat_of_le_jacobson hI
  exact isRegular_iff_of_faithfullyFlat_of_isBaseChange (adicCompletion_isBaseChange_of I) rs

/-- Over a commutative Noetherian local ring `(R, 𝔪)` with `I ≤ 𝔪` and a finitely generated
`R`-module `M`, an element `x : R` is regular on `AdicCompletion I M` if and only if `x` is
`M`-regular. -/
theorem isSMulRegular_iff_of_le_maximalIdeal [IsLocalRing R]
    (hI : I ≤ IsLocalRing.maximalIdeal R) (x : R) :
    IsSMulRegular (AdicCompletion I M) x ↔ IsSMulRegular M x :=
  isSMulRegular_iff_of_le_jacobson (hI.trans (IsLocalRing.maximalIdeal_le_jacobson ⊥)) x

/-- Over a commutative Noetherian local ring `(R, 𝔪)` with `I ≤ 𝔪` and a finitely generated
`R`-module `M`, a sequence `rs : List R` is weakly regular on `AdicCompletion I M` if and only if
`rs` is weakly `M`-regular. -/
theorem isWeaklyRegular_iff_of_le_maximalIdeal [IsLocalRing R]
    (hI : I ≤ IsLocalRing.maximalIdeal R) (rs : List R) :
    RingTheory.Sequence.IsWeaklyRegular (AdicCompletion I M) rs ↔
      RingTheory.Sequence.IsWeaklyRegular M rs :=
  isWeaklyRegular_iff_of_le_jacobson (hI.trans (IsLocalRing.maximalIdeal_le_jacobson ⊥)) rs

/-- Over a commutative Noetherian local ring `(R, 𝔪)` with `I ≤ 𝔪` and a finitely generated
`R`-module `M`, a sequence `rs : List R` is regular on `AdicCompletion I M` if and only if `rs` is
`M`-regular. -/
theorem isRegular_iff_of_le_maximalIdeal [IsLocalRing R]
    (hI : I ≤ IsLocalRing.maximalIdeal R) (rs : List R) :
    RingTheory.Sequence.IsRegular (AdicCompletion I M) rs ↔
      RingTheory.Sequence.IsRegular M rs :=
  isRegular_iff_of_le_jacobson (hI.trans (IsLocalRing.maximalIdeal_le_jacobson ⊥)) rs

end AdicCompletion

end AdicCompletionPermanence
