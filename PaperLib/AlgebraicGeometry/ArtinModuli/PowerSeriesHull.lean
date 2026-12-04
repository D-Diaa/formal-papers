module

public import PaperLib.RingTheory.DiscreteValuationRing.CohenRing
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.AdicCompletion.Finite

import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Multivariate Power Series Completeness, Nilpotent Evaluation, and Chevalley's Lemma

This module provides the commutative-algebraic toolkit used by Schlessinger's formal hull
construction over an unramified Cohen ring `Λ`:
- `𝔪`-adic completeness of `MvPowerSeries (Fin d) Λ` and of proper quotients of complete
  Noetherian local rings;
- membership of power series vanishing in low total degrees inside powers of `(X₁, …, X_d)`;
- existence and uniqueness of `Λ`-algebra homomorphisms `MvPowerSeries (Fin d) Λ →ₐ[Λ] A`
  into local `Λ`-algebras with nilpotent maximal ideal;
- Chevalley's lemma for descending chains of ideals in complete Noetherian local rings;
- identification of the first-order quotient `MvPowerSeries (Fin d) C.ring ⧸ (p, (X)²)` with
  `TrivSqZeroExt k (Fin d → k)`.

## Main declarations

- `TauCeti.Deformation.isAdicComplete_mvPowerSeries_maximalIdeal`,
- `TauCeti.Deformation.maximalIdeal_mvPowerSeries_eq_comap_constantCoeff`,
- `TauCeti.Deformation.isAdicComplete_quotient_maximalIdeal`,
- `TauCeti.Deformation.mem_pow_span_range_X_of_coeff_eq_zero`,
- `TauCeti.Deformation.mvPowerSeries_sub_truncTotal_mem_pow`,
- `TauCeti.Deformation.mvPowerSeriesEvalOfNilpotent`,
- `TauCeti.Deformation.mvPowerSeriesEvalOfNilpotent_unique`,
- `TauCeti.Deformation.chevalley_lemma`,
- `TauCeti.Deformation.mvPowerSeriesFirstOrderEquiv`.
-/

@[expose] public section

open IsLocalRing

universe u

namespace TauCeti.Deformation

private theorem isAdicComplete_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} [IsAdicComplete I R] :
    IsAdicComplete (I.map e.toRingHom) S := by
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext x; simp
  exact
    { toIsHausdorff := ⟨fun y hy ↦ by
        apply e.symm.injective
        rw [map_zero]
        refine IsHausdorff.haus' (I := I) (e.symm y) fun n ↦ ?_
        have hyn := hy n
        rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top] at hyn ⊢
        rw [← Ideal.map_pow] at hyn
        have hmem : e.symm y ∈ ((I ^ n).map e.toRingHom).map e.symm.toRingHom :=
          Ideal.mem_map_of_mem e.symm.toRingHom hyn
        rwa [Ideal.map_map, hcomp, Ideal.map_id] at hmem⟩
      toIsPrecomplete := ⟨fun f hf ↦ by
        obtain ⟨L, hL⟩ :=
          IsPrecomplete.prec (I := I) inferInstance (f := fun n ↦ e.symm (f n))
          fun {m n} hmn ↦ by
            have hfm := hf hmn
            rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hfm ⊢
            rw [← Ideal.map_pow] at hfm
            have hmem : e.symm (f m - f n) ∈ ((I ^ m).map e.toRingHom).map e.symm.toRingHom :=
              Ideal.mem_map_of_mem e.symm.toRingHom hfm
            rw [Ideal.map_map, hcomp, Ideal.map_id, map_sub] at hmem
            exact hmem
        refine ⟨e L, fun n ↦ ?_⟩
        have hLn := hL n
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hLn ⊢
        rw [← Ideal.map_pow, show f n - e L = e (e.symm (f n) - L) by simp]
        exact Ideal.mem_map_of_mem e.toRingHom hLn⟩ }

private theorem isAdicComplete_maximalIdeal_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S)
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    IsAdicComplete (IsLocalRing.maximalIdeal S) S := by
  have hm : (IsLocalRing.maximalIdeal R).map e.toRingHom = IsLocalRing.maximalIdeal S := by
    apply IsLocalRing.eq_maximalIdeal
    have hker : RingHom.ker e.toRingHom ≤ IsLocalRing.maximalIdeal R := by
      rw [(RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective]; exact bot_le
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le e.surjective hker
  rw [← hm]
  exact isAdicComplete_of_ringEquiv e

private theorem powerSeries_mem_comap_constantCoeff_pow_iff {R : Type*} [CommRing R] (I : Ideal R)
    {N : ℕ} {f : PowerSeries R} :
    f ∈ I.comap PowerSeries.constantCoeff ^ N ↔
      ∀ k, PowerSeries.coeff k f ∈ I ^ (N - k) := by
  constructor
  · intro hf
    induction N generalizing f with
    | zero => simp
    | succ N ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb k ↦ ?_)
        (fun a b ha hb k ↦ by rw [map_add]; exact add_mem (ha k) (hb k))
      rw [PowerSeries.coeff_mul]
      refine Ideal.sum_mem _ fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      have hb' : PowerSeries.coeff ij.2 b ∈ I ^ (1 - ij.2) := by
        rcases Nat.eq_zero_or_pos ij.2 with h | h
        · simpa [h] using hb
        · simp [Nat.sub_eq_zero_of_le h]
      refine Ideal.pow_le_pow_right (show N + 1 - k ≤ (N - ij.1) + (1 - ij.2) by omega) ?_
      rw [pow_add]
      exact Ideal.mul_mem_mul (ih ha ij.1) hb'
  · intro hf
    have hC : I.map PowerSeries.C ≤ I.comap PowerSeries.constantCoeff :=
      Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by simpa using ha
    have hX : (PowerSeries.X : PowerSeries R) ∈ I.comap PowerSeries.constantCoeff := by simp
    rw [PowerSeries.eq_X_pow_mul_shift_add_trunc N f, ← Polynomial.eval₂_C_X_eq_coe,
      PowerSeries.eval₂_trunc_eq_sum_range]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX N))
      (Ideal.sum_mem _ fun k hk ↦ ?_)
    rw [← Nat.sub_add_cancel (Finset.mem_range.mp hk).le, pow_add]
    refine Ideal.mul_mem_mul (Ideal.pow_right_mono hC _ ?_) (Ideal.pow_mem_pow hX k)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem PowerSeries.C (hf k)

private theorem powerSeries_isAdicComplete_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries R)) (PowerSeries R) := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff]
  let I := IsLocalRing.maximalIdeal R
  exact
    { toIsHausdorff := ⟨fun f hf ↦ PowerSeries.ext fun k ↦
        IsHausdorff.haus (I := I) inferInstance _ fun n ↦ by
          simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top,
            powerSeries_mem_comap_constantCoeff_pow_iff] at hf ⊢
          simpa using hf (n + k) k⟩
      toIsPrecomplete := ⟨fun f hf ↦ by
        simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
        have hlim (k : ℕ) : ∃ L : R, ∀ n, PowerSeries.coeff k (f (n + k)) - L ∈ I ^ n := by
          obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance
            (f := fun n ↦ PowerSeries.coeff k (f (n + k))) fun {m n} hmn ↦ by
              rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
              simpa using (powerSeries_mem_comap_constantCoeff_pow_iff I).mp
                (hf (show m + k ≤ n + k by omega)) k
          exact ⟨L, fun n ↦ by simpa [SModEq.sub_mem] using hL n⟩
        choose L hL using hlim
        refine ⟨PowerSeries.mk L, fun n ↦
          (powerSeries_mem_comap_constantCoeff_pow_iff I).mpr fun k ↦ ?_⟩
        rcases le_or_gt k n with h | h
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
          simpa using hL k j
        · simp [Nat.sub_eq_zero_of_le h.le]⟩ }

/-- Multivariate power series over a complete local ring are complete at their maximal ideal. -/
theorem isAdicComplete_mvPowerSeries_maximalIdeal {Λ : Type*} [CommRing Λ] [IsLocalRing Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] (d : ℕ) :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) Λ))
      (MvPowerSeries (Fin d) Λ) := by
  induction d with
  | zero =>
    exact isAdicComplete_maximalIdeal_of_ringEquiv
      (MvPowerSeries.isEmptyEquiv (Fin 0) Λ).symm.toRingEquiv
  | succ d ih =>
    have _ : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) Λ))
        (MvPowerSeries (Fin d) Λ) := ih
    have _ : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries (MvPowerSeries (Fin d) Λ)))
        (PowerSeries (MvPowerSeries (Fin d) Λ)) := powerSeries_isAdicComplete_maximalIdeal
    exact isAdicComplete_maximalIdeal_of_ringEquiv
      (MvPowerSeries.finSuccEquiv Λ d).symm.toRingEquiv

/-- The maximal ideal of `MvPowerSeries σ Λ` over a local ring `Λ` is the preimage of
`maximalIdeal Λ` under `constantCoeff`. -/
theorem maximalIdeal_mvPowerSeries_eq_comap_constantCoeff {σ Λ : Type*} [CommRing Λ]
    [IsLocalRing Λ] :
    IsLocalRing.maximalIdeal (MvPowerSeries σ Λ) =
      (IsLocalRing.maximalIdeal Λ).comap MvPowerSeries.constantCoeff := by
  ext f
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_comap,
    MvPowerSeries.isUnit_iff_constantCoeff]

/-- Any proper quotient of a complete Noetherian local ring is complete at its maximal ideal. -/
theorem isAdicComplete_quotient_maximalIdeal {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (I : Ideal S) (hI : I ≠ ⊤)
    [IsLocalRing (S ⧸ I)] :
    IsAdicComplete (IsLocalRing.maximalIdeal (S ⧸ I)) (S ⧸ I) := by
  have _ : Module.Finite S (S ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap S (S ⧸ I)) Ideal.Quotient.mk_surjective
  have hfin : IsAdicComplete (IsLocalRing.maximalIdeal S) (S ⧸ I) :=
    IsAdicComplete.of_finite (IsLocalRing.maximalIdeal S) (S ⧸ I)
  have hmap : (IsLocalRing.maximalIdeal S).map (algebraMap S (S ⧸ I)) =
      IsLocalRing.maximalIdeal (S ⧸ I) := by
    apply IsLocalRing.eq_maximalIdeal
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact IsLocalRing.le_maximalIdeal hI)
  rw [← hmap]
  exact (IsAdicComplete.map_algebraMap_iff (IsLocalRing.maximalIdeal S) (S ⧸ I)).mpr hfin

/-- A multivariate power series in `Fin d` variables whose coefficients of total degree `< N` vanish
belongs to `(Ideal.span (Set.range MvPowerSeries.X)) ^ N`. -/
theorem mem_pow_span_range_X_of_coeff_eq_zero {Λ : Type*} [CommRing Λ] {d N : ℕ}
    {f : MvPowerSeries (Fin d) Λ}
    (hf : ∀ m : Fin d →₀ ℕ, m.degree < N → f.coeff m = 0) :
    f ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := Λ)))) ^ N := by
  classical
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    let g : Fin d → MvPowerSeries (Fin d) Λ := fun i m ↦
      if ∀ j : Fin d, j < i → m j = 0 then f.coeff (m + Finsupp.single i 1) else 0
    have hf_eq : f = ∑ i : Fin d, MvPowerSeries.X i * g i := by
      ext m
      rw [map_sum]
      have hterm : ∀ i : Fin d, (MvPowerSeries.X i * g i).coeff m =
          if 0 < m i ∧ ∀ j : Fin d, j < i → m j = 0 then f.coeff m else 0 := fun i ↦ by
        rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
        by_cases hmi : 1 ≤ m i
        · have hle : Finsupp.single i 1 ≤ m := fun j ↦ by
            by_cases hj : j = i
            · subst hj; simpa using hmi
            · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
          rw [ite_eq_left hle, one_mul]
          let m' : Fin d →₀ ℕ := m - Finsupp.single i 1
          change (if ∀ j : Fin d, j < i → m' j = 0 then
            f.coeff (m' + Finsupp.single i 1) else 0) = _
          have hadd : m' + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
          have hiff : (∀ j : Fin d, j < i → m' j = 0) ↔ ∀ j : Fin d, j < i → m j = 0 :=
            forall₂_congr fun j hj ↦ by
              simp [m', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hj)]
          rw [hadd]
          exact if_congr (hiff.trans (by simp [show 0 < m i by omega])) rfl rfl
        · have hle : ¬ Finsupp.single i 1 ≤ m := fun h ↦ hmi (by simpa using h i)
          rw [ite_eq_right hle, ite_eq_right (by omega)]
      simp_rw [hterm]
      by_cases hm0 : m = 0
      · subst hm0
        rw [hf 0 (by simp)]
        symm
        exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by simp)
      · let Spos : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ 0 < m i)
        have hne : Spos.Nonempty := by
          by_contra hempty
          apply hm0
          ext i
          by_contra hi
          exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩⟩
        let i₀ := Spos.min' hne
        have hi₀_pos : 0 < m i₀ := (Finset.mem_filter.mp (Finset.min'_mem Spos hne)).2
        have hi₀_min : ∀ j : Fin d, j < i₀ → m j = 0 := fun j hj ↦ by
          by_contra hne0
          have hle := Finset.min'_le Spos j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne0⟩)
          exact not_lt_of_ge hle hj
        rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left ⟨hi₀_pos, hi₀_min⟩]
        · intro i _ hii₀
          rw [ite_eq_right]
          rintro ⟨hipos, himin⟩
          rcases lt_or_gt_of_ne hii₀ with hlt | hgt
          · exact Nat.ne_of_gt hipos (hi₀_min i hlt)
          · exact Nat.ne_of_gt hi₀_pos (himin i₀ hgt)
        · intro hni; exact absurd (Finset.mem_univ i₀) hni
    rw [hf_eq, pow_succ']
    refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul
      (Ideal.subset_span (Set.mem_range_self i)) (ih fun m hm ↦ ?_)
    change (if ∀ j : Fin d, j < i → m j = 0 then f.coeff (m + Finsupp.single i 1) else 0) = 0
    split_ifs
    · apply hf
      have hdeg : (m + Finsupp.single i 1).degree = m.degree + 1 := by
        rw [map_add, Finsupp.degree_apply, Finsupp.degree_apply]
        simp
      omega
    · rfl

/-- Total-degree truncation agrees with a power series modulo `(Ideal.span (Set.range X)) ^ N`. -/
theorem mvPowerSeries_sub_truncTotal_mem_pow {Λ : Type*} [CommRing Λ] {d : ℕ} (N : ℕ)
    (f : MvPowerSeries (Fin d) Λ) :
    f - (f.truncTotal N : MvPowerSeries (Fin d) Λ) ∈
      (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := Λ)))) ^ N := by
  refine mem_pow_span_range_X_of_coeff_eq_zero fun m hm ↦ ?_
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal f hm, sub_self]

/-- **Nilpotent evaluation of multivariate power series.** For any local `Λ`-algebra `A` whose
maximal ideal satisfies `maximalIdeal A ^ N = ⊥` and any `a : Fin d → A` with
`a i ∈ maximalIdeal A`, there is a canonical `Λ`-algebra homomorphism
`MvPowerSeries (Fin d) Λ →ₐ[Λ] A` sending `X i ↦ a i`. -/
noncomputable def mvPowerSeriesEvalOfNilpotent {Λ A : Type*} [CommRing Λ] [CommRing A]
    [Algebra Λ A] [IsLocalRing A] {d N : ℕ} (hN : IsLocalRing.maximalIdeal A ^ N = ⊥)
    (a : Fin d → A) (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) :
    MvPowerSeries (Fin d) Λ →ₐ[Λ] A := by
  let M := max N 2
  have hM : IsLocalRing.maximalIdeal A ^ M = ⊥ :=
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (le_max_left N 2)).trans hN.le)
  have haeval_pow :
      ∀ p ∈ MvPolynomial.idealOfVars (Fin d) Λ ^ M, MvPolynomial.aeval a p = 0 := by
    intro p hp
    have hmap : (MvPolynomial.idealOfVars (Fin d) Λ).map (MvPolynomial.aeval a).toRingHom ≤
        IsLocalRing.maximalIdeal A := by
      rw [MvPolynomial.idealOfVars, Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simpa using ha i
    have hpow := Ideal.pow_right_mono hmap M
    rw [← Ideal.map_pow, hM] at hpow
    exact Ideal.mem_bot.mp (hpow (Ideal.mem_map_of_mem _ hp))
  refine
    { toFun := fun f ↦ MvPolynomial.aeval a (f.truncTotal M)
      map_one' := by
        have h1 : (1 : MvPowerSeries (Fin d) Λ).truncTotal M = 1 := by
          ext m
          by_cases hm : m.degree < M
          · rw [MvPowerSeries.coeff_truncTotal _ hm, MvPowerSeries.coeff_one,
              MvPolynomial.coeff_one]
            simp [eq_comm]
          · have hm0 : m ≠ 0 := fun h0 ↦ hm (by subst h0; simp [M])
            rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hm), MvPolynomial.coeff_one,
              ite_eq_right hm0.symm]
        rw [h1, map_one]
      map_mul' := fun f g ↦ by
        rw [← sub_eq_zero, ← map_mul, ← map_sub]
        exact haeval_pow _ (MvPowerSeries.truncTotal_mul_sub_mul_truncTotal_mem_pow_idealOfVars f g)
      map_zero' := by simp
      map_add' := fun f g ↦ by simp
      commutes' := fun r ↦ by
        have hC :
            (MvPowerSeries.C r : MvPowerSeries (Fin d) Λ).truncTotal M = MvPolynomial.C r := by
          ext m
          by_cases hm : m.degree < M
          · rw [MvPowerSeries.coeff_truncTotal _ hm, MvPowerSeries.coeff_C, MvPolynomial.coeff_C]
            simp [eq_comm]
          · have hm0 : m ≠ 0 := fun h0 ↦ hm (by subst h0; simp [M])
            rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hm), MvPolynomial.coeff_C,
              ite_eq_right hm0.symm]
        change MvPolynomial.aeval a ((MvPowerSeries.C r : MvPowerSeries (Fin d) Λ).truncTotal M) =
          algebraMap Λ A r
        rw [hC, MvPolynomial.aeval_C] }

/-- `mvPowerSeriesEvalOfNilpotent hN a ha` sends the coordinate indeterminate `MvPowerSeries.X i`
to `a i`. -/
@[simp, grind =]
theorem mvPowerSeriesEvalOfNilpotent_X {Λ A : Type*} [CommRing Λ] [CommRing A]
    [Algebra Λ A] [IsLocalRing A] {d N : ℕ} (hN : IsLocalRing.maximalIdeal A ^ N = ⊥)
    (a : Fin d → A) (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) (i : Fin d) :
    mvPowerSeriesEvalOfNilpotent (Λ := Λ) hN a ha (MvPowerSeries.X i) = a i := by
  let M := max N 2
  have hX : (MvPowerSeries.X i : MvPowerSeries (Fin d) Λ).truncTotal M = MvPolynomial.X i := by
    ext m
    by_cases hm : m.degree < M
    · rw [MvPowerSeries.coeff_truncTotal _ hm, MvPowerSeries.coeff_X, MvPolynomial.coeff_X]
      simp [eq_comm]
    · have hne : m ≠ Finsupp.single i 1 := fun h ↦ by
        subst h
        have h1 : (Finsupp.single i 1 : Fin d →₀ ℕ).degree = 1 := by
          simp [Finsupp.degree_apply]
        rw [h1] at hm
        exact hm (lt_of_lt_of_le (by omega) (le_max_right N 2))
      rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hm), MvPolynomial.coeff_X,
        ite_eq_right hne.symm]
  change MvPolynomial.aeval a ((MvPowerSeries.X i : MvPowerSeries (Fin d) Λ).truncTotal M) = a i
  rw [hX, MvPolynomial.aeval_X]

/-- Any `Λ`-algebra homomorphism `φ : MvPowerSeries (Fin d) Λ →ₐ[Λ] A` into a local `Λ`-algebra
with `maximalIdeal A ^ N = ⊥` that agrees with `a` on the variables `MvPowerSeries.X i` equals
`mvPowerSeriesEvalOfNilpotent hN a ha`. -/
theorem mvPowerSeriesEvalOfNilpotent_unique {Λ A : Type*} [CommRing Λ] [CommRing A]
    [Algebra Λ A] [IsLocalRing A] {d N : ℕ} (hN : IsLocalRing.maximalIdeal A ^ N = ⊥)
    (a : Fin d → A) (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A)
    (φ : MvPowerSeries (Fin d) Λ →ₐ[Λ] A) (hφX : ∀ i, φ (MvPowerSeries.X i) = a i) :
    φ = mvPowerSeriesEvalOfNilpotent hN a ha := by
  let M := max N 2
  have hM : IsLocalRing.maximalIdeal A ^ M = ⊥ :=
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (le_max_left N 2)).trans hN.le)
  ext f
  have hdiff := mvPowerSeries_sub_truncTotal_mem_pow M f
  have hmap :
      (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := Λ)))).map φ.toRingHom ≤
      IsLocalRing.maximalIdeal A := by
    rw [Ideal.map_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa [hφX] using ha i
  have hpow := Ideal.pow_right_mono hmap M
  rw [← Ideal.map_pow, hM] at hpow
  have h0 : φ (f - (f.truncTotal M : MvPowerSeries (Fin d) Λ)) = 0 :=
    Ideal.mem_bot.mp (hpow (Ideal.mem_map_of_mem φ.toRingHom hdiff))
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  have hpoly : ∀ p : MvPolynomial (Fin d) Λ,
      φ (p : MvPowerSeries (Fin d) Λ) = MvPolynomial.aeval a p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.coe_C, MvPolynomial.aeval_C]
      exact φ.commutes r
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, MvPolynomial.coe_X, hp, hφX]
  exact hpoly (f.truncTotal M)

/-- **Chevalley's lemma** for a complete Noetherian local ring `S`: for any descending chain of
ideals `I_n` with intersection `I = ⨅ n, I_n`, every power of `maximalIdeal S` contains some `I_N`
modulo `I`. -/
theorem chevalley_lemma {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (I : ℕ → Ideal S) (hI : Antitone I)
    (m : ℕ) :
    ∃ N : ℕ, I N ≤ (⨅ n, I n) ⊔ IsLocalRing.maximalIdeal S ^ m := by
  let 𝔪 := IsLocalRing.maximalIdeal S
  have hstab :
      ∀ k : ℕ, ∃ ν : ℕ, ∀ n ≥ ν, I n ⊔ 𝔪 ^ k = I ν ⊔ 𝔪 ^ k := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; exact ⟨0, fun _ _ ↦ by simp⟩
    · have htop : 𝔪 ^ k ≠ ⊤ := fun h ↦
        (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_unique (h ▸ Ideal.pow_le_self hk))
      have _ : Nontrivial (S ⧸ 𝔪 ^ k) := Ideal.Quotient.nontrivial_iff.mpr htop
      have _ : IsLocalRing (S ⧸ 𝔪 ^ k) :=
        IsLocalRing.of_surjective' (Ideal.Quotient.mk (𝔪 ^ k)) Ideal.Quotient.mk_surjective
      have hmax_q :
          IsLocalRing.maximalIdeal (S ⧸ 𝔪 ^ k) = 𝔪.map (Ideal.Quotient.mk (𝔪 ^ k)) := by
        refine (IsLocalRing.eq_maximalIdeal ?_).symm
        exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact Ideal.pow_le_self hk)
      have hnil : IsNilpotent (IsLocalRing.maximalIdeal (S ⧸ 𝔪 ^ k)) :=
        ⟨k, by rw [hmax_q, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker,
          Ideal.mk_ker]⟩
      have _ : IsArtinianRing (S ⧸ 𝔪 ^ k) :=
        (isArtinianRing_iff_isNilpotent_maximalIdeal (S ⧸ 𝔪 ^ k)).mpr hnil
      let f : ℕ →o (Ideal (S ⧸ 𝔪 ^ k))ᵒᵈ :=
        { toFun := fun n ↦
            OrderDual.toDual ((I n ⊔ 𝔪 ^ k).map (Ideal.Quotient.mk (𝔪 ^ k)))
          monotone' := fun _ _ hab ↦ Ideal.map_mono (sup_le_sup_right (hI hab) _) }
      obtain ⟨ν, hν⟩ := IsArtinian.monotone_stabilizes f
      refine ⟨ν, fun n hn ↦ ?_⟩
      have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk (𝔪 ^ k))) (hν n hn)
      change Ideal.comap (Ideal.Quotient.mk (𝔪 ^ k)) ((I ν ⊔ 𝔪 ^ k).map _) =
        Ideal.comap (Ideal.Quotient.mk (𝔪 ^ k)) ((I n ⊔ 𝔪 ^ k).map _) at hcomap
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        sup_eq_left.mpr le_sup_right, sup_eq_left.mpr le_sup_right] at hcomap
      exact hcomap.symm
  choose ν hν using hstab
  let N : ℕ → ℕ := Nat.rec (ν 0) (fun k Nk ↦ max Nk (ν (k + 1)))
  have hN_ge : ∀ k, ν k ≤ N k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hN_eq : ∀ k n, N k ≤ n → I n ⊔ 𝔪 ^ k = I (N k) ⊔ 𝔪 ^ k := fun k n hn ↦
    (hν k n ((hN_ge k).trans hn)).trans (hν k (N k) (hN_ge k)).symm
  have hN_step : ∀ k, I (N (k + 1)) ⊔ 𝔪 ^ k = I (N k) ⊔ 𝔪 ^ k := fun k ↦
    hN_eq k (N (k + 1)) (le_max_left _ _)
  refine ⟨N m, fun x hx ↦ ?_⟩
  have hstep : ∀ j (z : S), z ∈ I (N (m + j)) →
      ∃ w : S, w ∈ I (N (m + (j + 1))) ∧ z - w ∈ 𝔪 ^ (m + j) := fun j z hz ↦ by
    have hz' : z ∈ I (N (m + j + 1)) ⊔ 𝔪 ^ (m + j) := by
      rw [hN_step (m + j)]; exact Ideal.mem_sup_left hz
    obtain ⟨w, hw, c, hc, hwc⟩ := Submodule.mem_sup.mp hz'
    exact ⟨w, hw, by rw [← hwc, add_sub_cancel_left]; exact hc⟩
  let seq : ∀ j : ℕ, { z : S // z ∈ I (N (m + j)) } := fun j ↦
    Nat.rec ⟨x, hx⟩ (fun j zj ↦
      ⟨(hstep j zj.1 zj.2).choose, (hstep j zj.1 zj.2).choose_spec.1⟩) j
  have hseq_diff : ∀ j : ℕ, (seq j).1 - (seq (j + 1)).1 ∈ 𝔪 ^ (m + j) := fun j ↦
    (hstep j (seq j).1 (seq j).2).choose_spec.2
  have hseq_le : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ →
      (seq j₁).1 - (seq j₂).1 ∈ 𝔪 ^ (m + j₁) := by
    intro j₁ j₂ hle
    induction j₂, hle using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ j₂ hle ih =>
      rw [show (seq j₁).1 - (seq (j₂ + 1)).1 =
          ((seq j₁).1 - (seq j₂).1) + ((seq j₂).1 - (seq (j₂ + 1)).1) by ring]
      exact add_mem ih (Ideal.pow_le_pow_right (Nat.add_le_add_left hle m) (hseq_diff j₂))
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := 𝔪) inferInstance (f := fun j ↦ (seq j).1)
    fun {j₁ j₂} hle ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right (Nat.le_add_left j₁ m) (hseq_le hle)
  have hy_mem_pow : ∀ j : ℕ, (seq j).1 - y ∈ 𝔪 ^ (m + j) := fun j ↦ by
    have h1 := hseq_le (Nat.le_add_left j m)
    have h2 : (seq (m + j)).1 - y ∈ 𝔪 ^ (m + j) := by simpa [SModEq.sub_mem] using hy (m + j)
    rw [show (seq j).1 - y = ((seq j).1 - (seq (m + j)).1) + ((seq (m + j)).1 - y) by ring]
    exact add_mem h1 h2
  have hyI : y ∈ ⨅ n, I n := by
    rw [Ideal.mem_iInf]
    intro n
    by_cases hIn : I n = ⊤
    · rw [hIn]; trivial
    · have _ : Nontrivial (S ⧸ I n) := Ideal.Quotient.nontrivial_iff.mpr hIn
      have _ : Module.Finite S (S ⧸ I n) :=
        Module.Finite.of_surjective (Algebra.linearMap S (S ⧸ I n)) Ideal.Quotient.mk_surjective
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      refine IsHausdorff.haus' (I := 𝔪) (Ideal.Quotient.mk (I n) y) fun r ↦ ?_
      rw [SModEq.sub_mem, sub_zero]
      have hseq_r : (seq r).1 ∈ I n ⊔ 𝔪 ^ (m + r) := by
        let n' := max n (N (m + r))
        have h1 : (seq r).1 ∈ I (N (m + r)) ⊔ 𝔪 ^ (m + r) := Ideal.mem_sup_left (seq r).2
        rw [← hN_eq (m + r) n' (le_max_right n _)] at h1
        exact sup_le_sup_right (hI (le_max_left n _)) _ h1
      have hy_r : y ∈ I n ⊔ 𝔪 ^ (m + r) := by
        rw [show y = (seq r).1 - ((seq r).1 - y) by ring]
        exact sub_mem hseq_r (Ideal.mem_sup_right (hy_mem_pow r))
      have hy_r' : y ∈ I n ⊔ 𝔪 ^ r :=
        sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_add_left r m)) (I n) hy_r
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy_r'
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
      have hsm : b • (1 : S ⧸ I n) = Ideal.Quotient.mk (I n) b := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [← hsm]
      exact Submodule.smul_mem_smul hb trivial
  have hxy : x - y ∈ 𝔪 ^ m := by simpa [seq] using hy_mem_pow 0
  rw [show x = y + (x - y) by ring]
  exact Submodule.add_mem_sup hyI hxy

/-- First-order quotient isomorphism
`MvPowerSeries (Fin d) C.ring ⧸ (C p, X_i X_j) ≃+* TrivSqZeroExt k (Fin d → k)`. -/
noncomputable def mvPowerSeriesFirstOrderEquiv {k : Type u} [Field k]
    (C : PaperLib.UnramifiedCohenRing.{u, u} k) (d : ℕ) :
    MvPowerSeries (Fin d) C.ring ⧸
        (Ideal.span {MvPowerSeries.C (ringChar k : C.ring)} ⊔
          (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring)))) ^ 2) ≃+*
      TrivSqZeroExt k (Fin d → k) := by
  classical
  let S := MvPowerSeries (Fin d) C.ring
  let I₁ : Ideal S := Ideal.span {MvPowerSeries.C (ringChar k : C.ring)} ⊔
    (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring)))) ^ 2
  let θ : S →+* TrivSqZeroExt k (Fin d → k) :=
    { toFun := fun f ↦ TrivSqZeroExt.inl (C.residueMap (MvPowerSeries.constantCoeff f)) +
        TrivSqZeroExt.inr (fun i ↦ C.residueMap (f.coeff (Finsupp.single i 1)))
      map_one' := by
        apply TrivSqZeroExt.ext
        · simp
        · ext i; simp [MvPowerSeries.coeff_one, Finsupp.single_eq_zero]
      map_mul' := fun f g ↦ by
        apply TrivSqZeroExt.ext
        · simp [map_mul]
        · ext i
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          rw [MvPowerSeries.coeff_mul]
          have hanti : Finset.antidiagonal (Finsupp.single i 1) =
              {(0, Finsupp.single i 1), (Finsupp.single i 1, 0)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq]
            constructor
            · intro hab
              have h1 : a i + b i = 1 := by
                have := congrArg (fun x : Fin d →₀ ℕ ↦ x i) hab
                simpa using this
              have hother : ∀ j ≠ i, a j = 0 ∧ b j = 0 := fun j hj ↦ by
                have hj0 : a j + b j = 0 := by
                  have := congrArg (fun x : Fin d →₀ ℕ ↦ x j) hab
                  simpa [Finsupp.single_eq_of_ne hj] using this
                omega
              have hsplit : (a i = 0 ∧ b i = 1) ∨ (a i = 1 ∧ b i = 0) := by omega
              rcases hsplit with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · left
                refine ⟨Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
                · by_cases hj : j = i
                  · subst hj; exact ha
                  · exact (hother j hj).1
                · by_cases hj : j = i
                  · subst hj; simpa using hb
                  · rw [Finsupp.single_eq_of_ne hj]; exact (hother j hj).2
              · right
                refine ⟨Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
                · by_cases hj : j = i
                  · subst hj; simpa using ha
                  · rw [Finsupp.single_eq_of_ne hj]; exact (hother j hj).1
                · by_cases hj : j = i
                  · subst hj; exact hb
                  · exact (hother j hj).2
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
          rw [hanti, Finset.sum_pair (by simp [Finsupp.single_eq_zero])]
          simp [map_add, map_mul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, mul_comm]
      map_zero' := by
        apply TrivSqZeroExt.ext
        · simp
        · ext i; simp
      map_add' := fun f g ↦ by
        apply TrivSqZeroExt.ext
        · simp [map_add]
        · ext i; simp [map_add] }
  have hθ_surj : Function.Surjective θ := fun z ↦ by
    obtain ⟨c, hc⟩ := C.residueMap_surjective z.fst
    choose v hv using fun i ↦ C.residueMap_surjective (z.snd i)
    refine ⟨MvPowerSeries.C c + ∑ i : Fin d, MvPowerSeries.C (v i) * MvPowerSeries.X i, ?_⟩
    apply TrivSqZeroExt.ext
    · simpa [θ] using hc
    · ext j
      have hterm : ∀ i : Fin d,
          (MvPowerSeries.C (v i) * MvPowerSeries.X i).coeff (Finsupp.single j 1) =
            if i = j then v i else 0 := fun i ↦ by
        rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦ by
            have hi := congrArg (fun m : Fin d →₀ ℕ ↦ m i) h
            simp [Finsupp.single_eq_of_ne hij] at hi
          simp [ite_eq_right hne, hij]
      simp only [θ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rw [map_add, map_sum, MvPowerSeries.coeff_C, ite_eq_right (by simp), zero_add]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simpa using hv j
  have hkerθ : RingHom.ker θ = I₁ := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hf0 : C.residueMap (MvPowerSeries.constantCoeff f) = 0 := by
        simpa [θ] using congrArg TrivSqZeroExt.fst hf
      have hf1 : ∀ i : Fin d, C.residueMap (f.coeff (Finsupp.single i 1)) = 0 := fun i ↦ by
        simpa [θ] using congrArg (fun z : TrivSqZeroExt k (Fin d → k) ↦ z.snd i) hf
      have hc0 : MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈ I₁ := by
        have hm : MvPowerSeries.constantCoeff f ∈ Ideal.span {(ringChar k : C.ring)} := by
          rw [← C.maximalIdeal_ring_eq_span_ringChar, ← C.ker_residueMap]; exact hf0
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hm
        refine Ideal.mem_sup_left ?_
        rw [← hu, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      have hc1 : ∑ i : Fin d, MvPowerSeries.C (f.coeff (Finsupp.single i 1)) *
          MvPowerSeries.X i ∈ I₁ := by
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        have hm : f.coeff (Finsupp.single i 1) ∈ Ideal.span {(ringChar k : C.ring)} := by
          rw [← C.maximalIdeal_ring_eq_span_ringChar, ← C.ker_residueMap]; exact hf1 i
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hm
        refine Ideal.mem_sup_left ?_
        rw [← hu, map_mul, mul_assoc]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
      let rem : S := f - (MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
        ∑ i : Fin d, MvPowerSeries.C (f.coeff (Finsupp.single i 1)) * MvPowerSeries.X i)
      have hrem :
          rem ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring)))) ^ 2 := by
        refine mem_pow_span_range_X_of_coeff_eq_zero fun m hm ↦ ?_
        have hlt : m.degree = 0 ∨ m.degree = 1 := by omega
        rcases hlt with h0 | h1
        · have hm0 : m = 0 := Finsupp.ext fun j ↦ by
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            by_contra hj
            have hmem : j ∈ m.support := Finsupp.mem_support_iff.mpr hj
            have hle : m j ≤ m.degree :=
              Finset.single_le_sum (f := fun t ↦ m t) (fun _ _ ↦ Nat.zero_le _) hmem
            omega
          subst hm0
          simp [rem, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        · have hex : ∃ i : Fin d, m = Finsupp.single i 1 := by
            have hne : m.support.Nonempty := by
              by_contra he
              rw [Finset.not_nonempty_iff_eq_empty] at he
              have h0 : m.degree = 0 := by rw [Finsupp.degree_apply, he, Finset.sum_empty]
              omega
            obtain ⟨i, hi⟩ := hne
            have hmi : m i = 1 := by
              have hge : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
              have hle : m i ≤ m.degree :=
                Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hi
              omega
            refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
            by_cases hj : j = i
            · subst hj; simpa using hmi
            · rw [Finsupp.single_eq_of_ne hj]
              by_contra hmj
              have hjm : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
              have hsub : ({i, j} : Finset (Fin d)) ⊆ m.support := by
                intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl <;> assumption
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t ↦ m t) hsub
                (fun _ _ _ ↦ Nat.zero_le _)
              rw [Finset.sum_pair (Ne.symm hj)] at hsum
              have : 1 ≤ m j := Nat.pos_of_ne_zero hmj
              have hdeg : ∑ t ∈ m.support, m t = 1 := h1
              omega
          obtain ⟨i, rfl⟩ := hex
          have hterm : ∀ j : Fin d,
              (MvPowerSeries.C (f.coeff (Finsupp.single j 1)) * MvPowerSeries.X j).coeff
                (Finsupp.single i 1) =
                if j = i then f.coeff (Finsupp.single j 1) else 0 := fun j ↦ by
            rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
            by_cases hji : j = i
            · subst hji; simp
            · have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h ↦ by
                have hj := congrArg (fun m : Fin d →₀ ℕ ↦ m j) h
                simp [Finsupp.single_eq_of_ne hji] at hj
              simp [ite_eq_right hne, hji]
          simp only [rem, map_sub, map_add, map_sum, MvPowerSeries.coeff_C,
            Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, zero_add]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq' Finset.univ i]
          simp
      have hdecomp : f = (MvPowerSeries.C (MvPowerSeries.constantCoeff f) +
          ∑ i : Fin d, MvPowerSeries.C (f.coeff (Finsupp.single i 1)) * MvPowerSeries.X i) +
          rem := by ring
      rw [hdecomp]
      exact add_mem (add_mem hc0 hc1) (Ideal.mem_sup_right hrem)
    · refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        apply TrivSqZeroExt.ext
        · simp only [θ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, MvPowerSeries.constantCoeff_C,
            TrivSqZeroExt.fst_zero]
          rw [← RingHom.mem_ker, C.ker_residueMap, C.maximalIdeal_ring_eq_span_ringChar]
          exact Ideal.mem_span_singleton_self _
        · ext i
          simp only [θ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, MvPowerSeries.coeff_C,
            Finsupp.single_eq_zero, one_ne_zero, ↓reduceIte, map_zero, TrivSqZeroExt.snd_zero,
            Pi.zero_apply]
      · rw [pow_two, Ideal.mul_le]
        intro a ha b hb
        have hfst : ∀ x ∈ Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring))),
            (θ x).fst = 0 := fun x hx ↦ by
          refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv])
            (fun r u _ hu ↦ by simp [hu]) hx
          rintro _ ⟨i, rfl⟩
          simp [θ]
        rw [RingHom.mem_ker, map_mul]
        apply TrivSqZeroExt.ext
        · simp [hfst a ha, hfst b hb]
        · simp [hfst a ha, hfst b hb]
  exact (Ideal.quotEquivOfEq hkerθ.symm).trans (RingHom.quotientKerEquivOfSurjective hθ_surj)

end TauCeti.Deformation
