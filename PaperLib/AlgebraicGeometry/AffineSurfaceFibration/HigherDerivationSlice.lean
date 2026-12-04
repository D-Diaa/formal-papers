module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.MakarLimanov
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Localization.Submodule

/-!
# Generalized Slice Theorem and Transcendence Degree for LFI Higher Derivations

This module develops arbitrary-characteristic domain theory for locally finite iterative (LFI)
Hasse–Schmidt higher derivations (`Algebra.HigherDerivation.IsLFI`): the polynomial coaction
degree `tdeg`, factorial and algebraic closedness of `kerSubalgebra`, localization and quotient
descent of LFI higher derivations, the arbitrary-characteristic Generalized Slice Theorem
(showing `S⁻¹ A ≃ₐ[F] F[T]` over `F = Frac(ker D)`), and the transcendence degree identity
`trdeg K (ker D) + 1 = trdeg K A`.

## Main declarations

* `Algebra.HigherDerivation.tdeg`, `Algebra.HigherDerivation.tdeg_eq_zero_iff`,
  `Algebra.HigherDerivation.tdeg_mul`, `Algebra.HigherDerivation.apply_tdeg_mem_kerSubalgebra`.
* `Algebra.HigherDerivation.IsLFI.mul_mem_kerSubalgebra_iff`,
  `Algebra.HigherDerivation.IsLFI.mem_kerSubalgebra_of_isAlgebraic`,
  `Algebra.HigherDerivation.IsLFI.kerSubalgebra_eq_of_trdeg_eq`.
* `Algebra.HigherDerivation.localize`, `Algebra.HigherDerivation.isLFI_localize`,
  `Algebra.HigherDerivation.quotient`, `Algebra.HigherDerivation.isLFI_quotient`.
* `Algebra.HigherDerivation.IsLFI.exists_algEquiv_polynomial_of_kerSubalgebra_eq_bot`,
  `Algebra.HigherDerivation.IsLFI.minPosTdeg_dvd_tdeg`,
  `Algebra.HigherDerivation.IsLFI.trdeg_kerSubalgebra_add_one`.
-/

@[expose] public section

namespace Algebra
namespace HigherDerivation

/-! ### 1. Coaction degree, factorial closedness, and algebraic closedness -/

section DomainKernel

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The polynomial coaction degree `deg_T (Φ_D a)` of an element `a : A` under a locally finite
higher derivation `D`. -/
noncomputable def tdeg (D : HigherDerivation R A) (hLF : D.IsLocallyFinite) (a : A) : ℕ :=
  (D.expPolyHom hLF a).natDegree

/-- Definitional unfolding of `Algebra.HigherDerivation.tdeg`. -/
theorem tdeg_def (D : HigherDerivation R A) (hLF : D.IsLocallyFinite) (a : A) :
    D.tdeg hLF a = (D.expPolyHom hLF a).natDegree := rfl

/-- For a normalized locally finite higher derivation `D`, `expPolyHom a = 0` iff `a = 0`. -/
theorem expPolyHom_eq_zero_iff {D : HigherDerivation R A} (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) {a : A} : D.expPolyHom hLF a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := congr_arg (fun p : Polynomial A ↦ p.coeff 0) h
  simpa [hN.apply_zero] using h0

/-- For a normalized locally finite higher derivation `D`, `tdeg D a = 0` iff `a ∈ ker(D)`. -/
theorem tdeg_eq_zero_iff {D : HigherDerivation R A} (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) {a : A} :
    D.tdeg hLF a = 0 ↔ a ∈ D.kerSubalgebra hN := by
  rw [tdeg_def, D.mem_kerSubalgebra_iff_expPolyHom hN hLF]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Polynomial.natDegree_C]⟩
  have heq := Polynomial.eq_C_of_natDegree_eq_zero h
  simpa [hN.apply_zero] using heq

/-- Every coefficient strictly above `tdeg D a` vanishes. -/
theorem apply_eq_zero_of_tdeg_lt {D : HigherDerivation R A} (hLF : D.IsLocallyFinite)
    {a : A} {n : ℕ} (hn : D.tdeg hLF a < n) : D n a = 0 := by
  rw [← D.coeff_expPolyHom hLF]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

/-- For any nonzero element `a : A`, the leading coefficient `D (tdeg D a) a` is nonzero. -/
theorem apply_tdeg_ne_zero {D : HigherDerivation R A} (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) {a : A} (ha : a ≠ 0) : D (D.tdeg hLF a) a ≠ 0 := by
  rw [← D.coeff_expPolyHom hLF, tdeg_def]
  exact Polynomial.leadingCoeff_ne_zero.mpr (mt (expPolyHom_eq_zero_iff hN hLF).mp ha)

/-- For an LFI higher derivation `D`, the leading coefficient `D (tdeg D a) a` lies in `ker(D)`. -/
theorem apply_tdeg_mem_kerSubalgebra {D : HigherDerivation R A} (hD : D.IsLFI) (a : A) :
    D (D.tdeg hD.2.1 a) a ∈ D.kerSubalgebra hD.1 := by
  intro i hi
  rw [hD.2.2 i (D.tdeg hD.2.1 a) a, D.apply_eq_zero_of_tdeg_lt hD.2.1 (by omega), smul_zero]

/-- `tdeg` satisfies the ultrametric inequality for addition. -/
theorem tdeg_add_le {D : HigherDerivation R A} (hLF : D.IsLocallyFinite) (a b : A) :
    D.tdeg hLF (a + b) ≤ max (D.tdeg hLF a) (D.tdeg hLF b) := by
  simpa only [tdeg_def, map_add] using Polynomial.natDegree_add_le _ _

/-- `tdeg` is invariant under negation. -/
@[simp] theorem tdeg_neg {D : HigherDerivation R A} (hLF : D.IsLocallyFinite) (a : A) :
    D.tdeg hLF (-a) = D.tdeg hLF a := by
  simp [tdeg_def]

/-- `tdeg` is zero on `0`. -/
@[simp] theorem tdeg_zero {D : HigherDerivation R A} (hLF : D.IsLocallyFinite) :
    D.tdeg hLF 0 = 0 := by
  simp [tdeg_def]

/-- `tdeg` is additive on products of nonzero elements in a domain. -/
theorem tdeg_mul [IsDomain A] {D : HigherDerivation R A} (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    D.tdeg hLF (a * b) = D.tdeg hLF a + D.tdeg hLF b := by
  rw [tdeg_def, map_mul]
  exact Polynomial.natDegree_mul
    (mt (expPolyHom_eq_zero_iff hN hLF).mp ha)
    (mt (expPolyHom_eq_zero_iff hN hLF).mp hb)

/-- `tdeg` of a power of a nonzero element in a domain. -/
theorem tdeg_pow [IsDomain A] {D : HigherDerivation R A} (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) {a : A} (ha : a ≠ 0) (k : ℕ) :
    D.tdeg hLF (a ^ k) = k * D.tdeg hLF a := by
  induction k with
  | zero => simp [tdeg_def]
  | succ k ih =>
    rw [pow_succ, tdeg_mul hN hLF (pow_ne_zero k ha) ha, ih, Nat.succ_mul]

/-- Leading coefficient of a product in a domain. -/
theorem apply_tdeg_mul [IsDomain A] {D : HigherDerivation R A}
    (hLF : D.IsLocallyFinite) (a b : A) :
    D (D.tdeg hLF (a * b)) (a * b) = D (D.tdeg hLF a) a * D (D.tdeg hLF b) b := by
  rw [← D.coeff_expPolyHom hLF, ← D.coeff_expPolyHom hLF, ← D.coeff_expPolyHom hLF,
    tdeg_def, tdeg_def, tdeg_def, map_mul]
  exact Polynomial.leadingCoeff_mul _ _

/-- Leading coefficient of a power in a domain. -/
theorem apply_tdeg_pow [IsDomain A] {D : HigherDerivation R A} (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) (a : A) (k : ℕ) :
    D (D.tdeg hLF (a ^ k)) (a ^ k) = (D (D.tdeg hLF a) a) ^ k := by
  induction k with
  | zero => simp [tdeg_def, hN.apply_zero]
  | succ k ih =>
    rw [pow_succ, apply_tdeg_mul hLF (a ^ k) a, ih, pow_succ]

/-- In a domain, `ker(D)` is factorially closed: if `a * b ∈ ker(D)` with `a, b ≠ 0`, then
both `a` and `b` lie in `ker(D)`. -/
theorem IsLFI.mul_mem_kerSubalgebra_iff [IsDomain A] {D : HigherDerivation R A} (hD : D.IsLFI)
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ∈ D.kerSubalgebra hD.1 ↔
      a ∈ D.kerSubalgebra hD.1 ∧ b ∈ D.kerSubalgebra hD.1 := by
  rw [← tdeg_eq_zero_iff hD.1 hD.2.1, ← tdeg_eq_zero_iff hD.1 hD.2.1,
    ← tdeg_eq_zero_iff hD.1 hD.2.1, tdeg_mul hD.1 hD.2.1 ha hb, Nat.add_eq_zero_iff]

/-- If `a ∈ ker(D)`, then `D n (a * b) = a * D n b`. -/
theorem apply_mul_of_mem_kerSubalgebra_left {D : HigherDerivation R A} (hN : D.IsNormalized)
    {a : A} (ha : a ∈ D.kerSubalgebra hN) (b : A) (n : ℕ) :
    D n (a * b) = a * D n b := by
  rw [D.apply_mul, Finset.sum_eq_single (0, n)]
  · rw [hN.apply_zero]
  · intro ij hij hne
    have hi : 1 ≤ ij.1 := by
      rw [Finset.mem_antidiagonal] at hij
      by_contra h0
      exact hne (Prod.ext (by omega) (by omega))
    rw [ha ij.1 hi, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hmem

/-- If `a ∈ ker(D)` and `a ≠ 0`, then `tdeg (a * b) = tdeg b`. -/
theorem tdeg_mul_of_mem_kerSubalgebra_left [IsDomain A] {D : HigherDerivation R A}
    (hN : D.IsNormalized) (hLF : D.IsLocallyFinite) {a b : A}
    (ha0 : a ≠ 0) (ha : a ∈ D.kerSubalgebra hN) :
    D.tdeg hLF (a * b) = D.tdeg hLF b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · rw [tdeg_mul hN hLF ha0 hb0, (tdeg_eq_zero_iff hN hLF).mpr ha, zero_add]

/-- A normalized higher derivation `D` is nontrivial iff `ker(D) ≠ ⊤`. -/
theorem kerSubalgebra_ne_top_iff {D : HigherDerivation R A} (hN : D.IsNormalized) :
    D.kerSubalgebra hN ≠ ⊤ ↔ ∃ n ≥ 1, ∃ a : A, D n a ≠ 0 := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    ext a
    simp only [Algebra.mem_top, iff_true, mem_kerSubalgebra_iff]
    exact fun n hn ↦ hall n hn a
  · rintro ⟨n, hn, a, ha⟩ htop
    have hmem : a ∈ D.kerSubalgebra hN := by rw [htop]; exact Algebra.mem_top
    exact ha (hmem n hn)

/-- In a domain `A`, `ker(D)` is algebraically closed in `A`: any element satisfying a nonzero
polynomial relation over `ker(D)` lies in `ker(D)`. -/
theorem IsLFI.mem_kerSubalgebra_of_isAlgebraic [IsDomain A] {D : HigherDerivation R A}
    (hD : D.IsLFI) {a : A} (halg : IsAlgebraic (D.kerSubalgebra hD.1) a) :
    a ∈ D.kerSubalgebra hD.1 := by
  rcases halg with ⟨P, hP0, hPa⟩
  rw [← tdeg_eq_zero_iff hD.1 hD.2.1]
  by_contra ht0
  have ht_pos : 0 < D.tdeg hD.2.1 a := Nat.pos_of_ne_zero ht0
  have ha0 : a ≠ 0 := fun h0 ↦ ht0 (by simp [h0])
  set d := D.tdeg hD.2.1 a
  set m := P.natDegree
  have hΦ0 : D.expPolyHom hD.2.1 (Polynomial.aeval a P) = 0 := by rw [hPa, map_zero]
  have hΦP : D.expPolyHom hD.2.1 (Polynomial.aeval a P) =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (P.coeff k : A) * (D.expPolyHom hD.2.1 a) ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self m), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    have hc : (algebraMap (D.kerSubalgebra hD.1) A (P.coeff k)) ∈ D.kerSubalgebra hD.1 :=
      (P.coeff k).2
    rw [(D.mem_kerSubalgebra_iff_expPolyHom hD.1 hD.2.1).mp hc]; rfl
  have hcoeff : (D.expPolyHom hD.2.1 (Polynomial.aeval a P)).coeff (m * d) = 0 := by
    rw [hΦ0, Polynomial.coeff_zero]
  rw [hΦP, Polynomial.finsetSum_coeff] at hcoeff
  have hsum : ∑ k ∈ Finset.range (m + 1),
      (Polynomial.C (P.coeff k : A) * (D.expPolyHom hD.2.1 a) ^ k).coeff (m * d) =
      (P.coeff m : A) * (D d a) ^ m := by
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul]
      have hpow : ((D.expPolyHom hD.2.1 a) ^ m).coeff (m * d) = (D d a) ^ m := by
        have hdeg : ((D.expPolyHom hD.2.1 a) ^ m).natDegree = m * d := by
          have h := tdeg_pow hD.1 hD.2.1 ha0 m
          rw [tdeg_def, tdeg_def, map_pow] at h
          exact h
        rw [← hdeg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow,
          ← Polynomial.coeff_natDegree, ← tdeg_def, coeff_expPolyHom]
      rw [hpow]
    · intro k hk hkm
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_C_mul]
      have hlt : ((D.expPolyHom hD.2.1 a) ^ k).natDegree < m * d := by
        have hle : ((D.expPolyHom hD.2.1 a) ^ k).natDegree ≤ k * d :=
          Polynomial.natDegree_pow_le
        exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right (by omega) ht_pos)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
  rw [hsum] at hcoeff
  have hPm : (P.coeff m : A) ≠ 0 := by
    intro h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0 (Subtype.ext h0)
  exact mul_ne_zero hPm (pow_ne_zero m (apply_tdeg_ne_zero hD.1 hD.2.1 ha0)) hcoeff

end DomainKernel

/-! ### 2. Localization and quotient descent of LFI higher derivations -/

section LocalizationAndQuotient

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Pushforward of an LFI higher derivation `D` along a localization `Localization S` where
`S ⊆ ker(D)`. -/
noncomputable def localize (D : HigherDerivation R A) (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) (S : Submonoid A)
    (hS : ∀ s ∈ S, s ∈ D.kerSubalgebra hN) : HigherDerivation R (Localization S) :=
  let φ : A →ₐ[R] Polynomial (Localization S) :=
    (Polynomial.mapAlgHom (IsScalarTower.toAlgHom R A (Localization S))).comp (D.expPolyHom hLF)
  let hunit : ∀ s : S, IsUnit (φ s.1) := fun s ↦ by
    have hker : D.expPolyHom hLF s.1 = Polynomial.C s.1 :=
      (D.mem_kerSubalgebra_iff_expPolyHom hN hLF).mp (hS s.1 s.2)
    change IsUnit (Polynomial.map (algebraMap A (Localization S)) (D.expPolyHom hLF s.1))
    rw [hker, Polynomial.map_C]
    exact (IsLocalization.map_units (Localization S) s).map Polynomial.C
  ofPolyAlgHom (IsLocalization.liftAlgHom (M := S) (f := φ) hunit)

@[simp] theorem localize_algebraMap (D : HigherDerivation R A) (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) (S : Submonoid A)
    (hS : ∀ s ∈ S, s ∈ D.kerSubalgebra hN) (n : ℕ) (a : A) :
    D.localize hN hLF S hS n (algebraMap A (Localization S) a) =
      algebraMap A (Localization S) (D n a) := by
  simp [localize, Polynomial.coeff_map]

private lemma mk_mul_algebraMap (S : Submonoid A) (a : A) (s : S) :
    Localization.mk a s * algebraMap A (Localization S) s.1 = algebraMap A (Localization S) a := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec (Localization S) a s

/-- Evaluation of `localize D` on fractions `Localization.mk a s`. -/
theorem localize_mk (D : HigherDerivation R A) (hN : D.IsNormalized)
    (hLF : D.IsLocallyFinite) (S : Submonoid A)
    (hS : ∀ s ∈ S, s ∈ D.kerSubalgebra hN) (n : ℕ) (a : A) (s : S) :
    D.localize hN hLF S hS n (Localization.mk a s) = Localization.mk (D n a) s := by
  have hmul : algebraMap A (Localization S) s.1 * Localization.mk a s =
      algebraMap A (Localization S) a := by
    rw [mul_comm]; exact mk_mul_algebraMap S a s
  have hu : IsUnit (algebraMap A (Localization S) s.1) :=
    IsLocalization.map_units (Localization S) s
  have hNloc : (D.localize hN hLF S hS).IsNormalized := by
    rw [localize, isNormalized_ofPolyAlgHom_iff]
    apply IsLocalization.algHom_ext S
    ext a
    change Polynomial.eval 0 (IsLocalization.liftAlgHom _ (algebraMap A (Localization S) a)) =
      algebraMap A (Localization S) a
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    change Polynomial.eval 0
      (Polynomial.map (algebraMap A (Localization S)) (D.expPolyHom hLF a)) = _
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_expPolyHom,
      hN.apply_zero]
  have hker_s : algebraMap A (Localization S) s.1 ∈
      (D.localize hN hLF S hS).kerSubalgebra hNloc := by
    intro k hk
    rw [localize_algebraMap, hS s.1 s.2 k hk, map_zero]
  have h1 : D.localize hN hLF S hS n (algebraMap A (Localization S) s.1 * Localization.mk a s) =
      algebraMap A (Localization S) s.1 * D.localize hN hLF S hS n (Localization.mk a s) :=
    apply_mul_of_mem_kerSubalgebra_left hNloc hker_s _ n
  rw [hmul, localize_algebraMap] at h1
  have h2 : algebraMap A (Localization S) s.1 * Localization.mk (D n a) s =
      algebraMap A (Localization S) (D n a) := by
    rw [mul_comm]; exact mk_mul_algebraMap S (D n a) s
  exact hu.mul_left_cancel (h1.symm.trans h2.symm)

/-- Localization preserves the LFI property. -/
theorem isLFI_localize {D : HigherDerivation R A} (hD : D.IsLFI) (S : Submonoid A)
    (hS : ∀ s ∈ S, s ∈ D.kerSubalgebra hD.1) :
    (D.localize hD.1 hD.2.1 S hS).IsLFI := by
  refine ⟨?_, isLocallyFinite_ofPolyAlgHom _, ?_⟩
  · rw [localize, isNormalized_ofPolyAlgHom_iff]
    apply IsLocalization.algHom_ext S
    ext a
    change Polynomial.eval 0 (IsLocalization.liftAlgHom _ (algebraMap A (Localization S) a)) =
      algebraMap A (Localization S) a
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    change Polynomial.eval 0
      (Polynomial.map (algebraMap A (Localization S)) (D.expPolyHom hD.2.1 a)) = _
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_expPolyHom,
      hD.1.apply_zero]
  · rw [localize, isIterative_ofPolyAlgHom_iff]
    apply IsLocalization.algHom_ext S
    refine AlgHom.ext fun a ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun j ↦
      AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_
    let ψ := IsLocalization.liftAlgHom (M := S) (S := Localization S)
      (f := (Polynomial.mapAlgHom (IsScalarTower.toAlgHom R A (Localization S))).comp
        (D.expPolyHom hD.2.1))
      (fun s ↦ by
        have hker : D.expPolyHom hD.2.1 s.1 = Polynomial.C s.1 :=
          (D.mem_kerSubalgebra_iff_expPolyHom hD.1 hD.2.1).mp (hS s.1 s.2)
        change IsUnit (Polynomial.map (algebraMap A (Localization S)) (D.expPolyHom hD.2.1 s.1))
        rw [hker, Polynomial.map_C]
        exact (IsLocalization.map_units (Localization S) s).map Polynomial.C)
    have hψa : ψ (algebraMap A (Localization S) a) =
        Polynomial.map (algebraMap A (Localization S)) (D.expPolyHom hD.2.1 a) := by
      change IsLocalization.lift _ (algebraMap A (Localization S) a) = _
      rw [IsLocalization.lift_eq]; rfl
    change ((Polynomial.map ψ.toRingHom (ψ (algebraMap A (Localization S) a))).coeff j).coeff i =
      ((polyComulAlgHom (R := R) (ψ (algebraMap A (Localization S) a))).coeff j).coeff i
    rw [hψa, Polynomial.coeff_map, Polynomial.coeff_map, coeff_expPolyHom,
      coeff_coeff_polyComulAlgHom, Polynomial.coeff_map, coeff_expPolyHom]
    change D.localize hD.1 hD.2.1 S hS i (algebraMap A (Localization S) (D j a)) = _
    rw [localize_algebraMap, hD.2.2 i j a, map_nsmul]

/-- Descent of an LFI higher derivation `D` to `A ⧸ I` along a `D`-invariant ideal `I`. -/
noncomputable def quotient (D : HigherDerivation R A) (hLF : D.IsLocallyFinite)
    (I : Ideal A) (hI : ∀ a ∈ I, ∀ n, D n a ∈ I) : HigherDerivation R (A ⧸ I) :=
  let φ : A →ₐ[R] Polynomial (A ⧸ I) :=
    (Polynomial.mapAlgHom (Ideal.Quotient.mkₐ R I)).comp (D.expPolyHom hLF)
  have hkerI : ∀ a ∈ I, φ a = 0 := fun a ha ↦ by
    ext n
    change (Polynomial.map (Ideal.Quotient.mk I) (D.expPolyHom hLF a)).coeff n = 0
    rw [Polynomial.coeff_map, coeff_expPolyHom]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI a ha n)
  ofPolyAlgHom (Ideal.Quotient.liftₐ I φ hkerI)

@[simp] theorem quotient_mk (D : HigherDerivation R A) (hLF : D.IsLocallyFinite)
    (I : Ideal A) (hI : ∀ a ∈ I, ∀ n, D n a ∈ I) (n : ℕ) (a : A) :
    D.quotient hLF I hI n (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (D n a) := by
  change (Polynomial.map (Ideal.Quotient.mk I) (D.expPolyHom hLF a)).coeff n = _
  rw [Polynomial.coeff_map, coeff_expPolyHom]

/-- Quotient descent along a `D`-invariant ideal preserves the LFI property. -/
theorem isLFI_quotient {D : HigherDerivation R A} (hD : D.IsLFI)
    (I : Ideal A) (hI : ∀ a ∈ I, ∀ n, D n a ∈ I) :
    (D.quotient hD.2.1 I hI).IsLFI := by
  refine ⟨?_, isLocallyFinite_ofPolyAlgHom _, ?_⟩
  · rw [quotient, isNormalized_ofPolyAlgHom_iff]
    apply Ideal.Quotient.algHom_ext
    refine AlgHom.ext fun a ↦ ?_
    change Polynomial.eval 0 (Polynomial.map (Ideal.Quotient.mk I) (D.expPolyHom hD.2.1 a)) =
      Ideal.Quotient.mk I a
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, coeff_expPolyHom,
      hD.1.apply_zero]
  · rw [quotient, isIterative_ofPolyAlgHom_iff]
    apply Ideal.Quotient.algHom_ext
    refine AlgHom.ext fun a ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun j ↦
      AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_
    let ψ : A ⧸ I →ₐ[R] Polynomial (A ⧸ I) :=
      Ideal.Quotient.liftₐ I
        ((Polynomial.mapAlgHom (Ideal.Quotient.mkₐ R I)).comp (D.expPolyHom hD.2.1))
        (fun x hx ↦ by
          ext k
          change (Polynomial.map (Ideal.Quotient.mk I) (D.expPolyHom hD.2.1 x)).coeff k = 0
          rw [Polynomial.coeff_map, coeff_expPolyHom]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI x hx k))
    change ((Polynomial.map ψ.toRingHom
      (Polynomial.map (Ideal.Quotient.mk I) (D.expPolyHom hD.2.1 a))).coeff j).coeff i =
      ((polyComulAlgHom (R := R) (Polynomial.map (Ideal.Quotient.mk I)
        (D.expPolyHom hD.2.1 a))).coeff j).coeff i
    rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_expPolyHom, coeff_coeff_polyComulAlgHom,
      Polynomial.coeff_map, coeff_expPolyHom]
    change D.quotient hD.2.1 I hI i (Ideal.Quotient.mk I (D j a)) = _
    rw [quotient_mk, hD.2.2 i j a, map_nsmul]

/-- The principal ideal generated by an element of `ker(D)` is `D`-invariant. -/
theorem span_singleton_invariant {D : HigherDerivation R A} (hN : D.IsNormalized)
    {k : A} (hk : k ∈ D.kerSubalgebra hN) :
    ∀ a ∈ Ideal.span ({k} : Set A), ∀ n, D n a ∈ Ideal.span ({k} : Set A) := by
  intro a ha n
  rcases Ideal.mem_span_singleton.mp ha with ⟨b, rfl⟩
  rw [apply_mul_of_mem_kerSubalgebra_left hN hk b n]
  exact Ideal.mem_span_singleton.mpr ⟨D n b, rfl⟩

end LocalizationAndQuotient

/-! ### 3. Arbitrary-characteristic binomial divisibility and Generalized Slice Theorem -/

section GeneralizedSlice

private lemma coeff_one_add_X_pow {F : Type*} [CommRing F] (n k : ℕ) :
    ((1 + Polynomial.X : Polynomial F) ^ n).coeff k = (n.choose k : F) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  rw [Finset.sum_eq_single k]
  · by_cases hkn : k ≤ n
    · simp
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
  · intro b _ hbk
    by_cases hle : b ≤ k
    · have hne : k - b ≠ 0 := by omega
      simp [hne]
    · simp [hle]
  · intro hk
    rw [Finset.mem_range] at hk
    have hlt : n < k := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma choose_eq_zero_prime_pow {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime]
    [CharP F p] {N : ℕ} (hN : 1 ≤ N)
    (hvan : ∀ k, 0 < k → k < N → (N.choose k : F) = 0) :
    ∃ e : ℕ, N = p ^ e := by
  set e := N.factorization p
  set m := N / p ^ e
  have hpe_dvd : p ^ e ∣ N := Nat.ordProj_dvd N p
  have hN_eq : N = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hN_eq; omega
  have hp_ndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp.out (by omega)
  by_cases hm1 : m = 1
  · exact ⟨e, by rw [hN_eq, hm1, mul_one]⟩
  · exfalso
    have hm_ge : 2 ≤ m :=
      Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero hm_ne) (Ne.symm hm1))
    have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
    have hpe_lt : p ^ e < N := by
      rw [hN_eq]
      exact lt_mul_of_one_lt_right hpe_pos (by omega)
    have h0 := hvan (p ^ e) hpe_pos hpe_lt
    have hpoly : (1 + Polynomial.X : Polynomial F) ^ N =
        (1 + Polynomial.X ^ (p ^ e)) ^ m := by
      rw [hN_eq, pow_mul, add_pow_char_pow, one_pow]
    have hcoeff : ((1 + Polynomial.X ^ (p ^ e) : Polynomial F) ^ m).coeff (p ^ e) = (m : F) := by
      rw [add_comm, add_pow]
      simp only [one_pow, mul_one, ← pow_mul, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb1
        rw [Polynomial.coeff_mul_natCast]
        have hne : p ^ e * b ≠ p ^ e := fun h ↦
          hb1 (Nat.eq_of_mul_eq_mul_left hpe_pos (by simpa using h))
        rw [Polynomial.coeff_X_pow, ite_eq_right (fun h ↦ absurd h.symm hne), zero_mul]
      · intro h1
        exact absurd (Finset.mem_range.mpr (by omega)) h1
    have hm0 : (m : F) = 0 := by
      rw [← hcoeff, ← hpoly, coeff_one_add_X_pow, h0]
    exact hp_ndvd ((CharP.cast_eq_zero_iff F p m).mp hm0)

private lemma choose_mod_prime_pow_eq_one {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime]
    [CharP F p] (e d : ℕ) :
    (d.choose (d % p ^ e) : F) = 1 := by
  set q := d / p ^ e
  set j := d % p ^ e
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hj_lt : j < p ^ e := Nat.mod_lt d hpe_pos
  have hd_eq : d = p ^ e * q + j := (Nat.div_add_mod d (p ^ e)).symm
  rw [← coeff_one_add_X_pow (F := F) d j, hd_eq, pow_add, pow_mul, add_pow_char_pow, one_pow]
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (0, j)]
  · have h0 : ((1 + Polynomial.X ^ (p ^ e) : Polynomial F) ^ q).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hpe_pos.ne',
        add_zero, one_pow]
    rw [h0, one_mul, coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    have ha_pos : 0 < ab.1 := by
      by_contra h0
      exact hne (Prod.ext (by omega) (by omega))
    have ha_lt : ab.1 < p ^ e := by omega
    have hzero : ((1 + Polynomial.X ^ (p ^ e) : Polynomial F) ^ q).coeff ab.1 = 0 := by
      rw [add_comm, add_pow]
      simp only [one_pow, mul_one, ← pow_mul, Polynomial.finsetSum_coeff,
        Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne' : ab.1 ≠ p ^ e * k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [mul_zero]; exact ha_pos.ne'
        · have : p ^ e ≤ p ^ e * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)
          omega
      rw [ite_eq_right (fun h ↦ absurd h hne'), zero_mul]
    rw [hzero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add j)) hmem

/-- **Minimal-degree divisibility (all characteristics)**: if `A` is a domain, `D` is an LFI
higher `R`-derivation on `A`, and `N₀ ≥ 1` is minimal among positive `tdeg D a` (`a ∉ ker D`),
then `N₀ ∣ tdeg D r` for EVERY `r : A`. -/
theorem IsLFI.minPosTdeg_dvd_tdeg {R A : Type*} [CommRing R] [CommRing A] [IsDomain A]
    [Algebra R A] {D : HigherDerivation R A} (hD : D.IsLFI) {N₀ : ℕ}
    (hN₀_pos : 0 < N₀)
    (hN₀_ex : ∃ s : A, D.tdeg hD.2.1 s = N₀)
    (hN₀_min : ∀ a : A, 0 < D.tdeg hD.2.1 a → N₀ ≤ D.tdeg hD.2.1 a)
    (r : A) : N₀ ∣ D.tdeg hD.2.1 r := by
  let F := FractionRing A
  have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  rcases hN₀_ex with ⟨s, hs⟩
  have hs0 : s ≠ 0 := fun h0 ↦ hN₀_pos.ne' (hs.symm.trans (by simp [h0]))
  have hlead_ne : D N₀ s ≠ 0 := hs ▸ apply_tdeg_ne_zero hD.1 hD.2.1 hs0
  have hvan : ∀ k, 0 < k → k < N₀ → (N₀.choose k : F) = 0 := by
    intro k hk0 hkN
    have hdk_le : D.tdeg hD.2.1 (D k s) ≤ N₀ - k := by
      rw [tdeg_def]
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
      rw [coeff_expPolyHom, hD.2.2 i k s,
        D.apply_eq_zero_of_tdeg_lt hD.2.1 (by omega), smul_zero]
    have hdk_zero : D.tdeg hD.2.1 (D k s) = 0 := by
      by_contra hne
      have hle := hN₀_min (D k s) (Nat.pos_of_ne_zero hne)
      omega
    have hdk_ker : D k s ∈ D.kerSubalgebra hD.1 := (tdeg_eq_zero_iff hD.1 hD.2.1).mp hdk_zero
    have hzero : D (N₀ - k) (D k s) = 0 := hdk_ker (N₀ - k) (by omega)
    rw [hD.2.2 (N₀ - k) k s, show N₀ - k + k = N₀ by omega,
      Nat.choose_symm_of_eq_add (show N₀ = (N₀ - k) + k by omega)] at hzero
    have hzeroF : (N₀.choose k : F) * algebraMap A F (D N₀ s) = 0 := by
      have hmap := congr_arg (algebraMap A F) hzero
      rw [map_nsmul, nsmul_eq_mul, map_zero] at hmap
      exact hmap
    have hleadF : algebraMap A F (D N₀ s) ≠ 0 := fun h ↦
      hlead_ne (hinj (h.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hzeroF).resolve_right hleadF
  rcases CharP.exists F with ⟨p, hp⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · have hN1 : N₀ = 1 := by
      by_contra hne
      have hgt : 1 < N₀ := by omega
      have h0 := hvan 1 Nat.zero_lt_one hgt
      rw [Nat.choose_one_right] at h0
      exact hN₀_pos.ne' (zero_dvd_iff.mp ((CharP.cast_eq_zero_iff F 0 N₀).mp h0))
    rw [hN1]; exact one_dvd _
  · have hprime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp0
    have : Fact p.Prime := ⟨hprime⟩
    obtain ⟨e, rfl⟩ := choose_eq_zero_prime_pow (F := F) (p := p) hN₀_pos hvan
    by_contra hndvd
    set d := D.tdeg hD.2.1 r
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0] at hndvd
      exact hndvd (dvd_zero _)
    have hr0 : r ≠ 0 := fun h0 ↦ hd_pos.ne' (by simp [d, h0])
    set j := d % p ^ e
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hj_lt : j < p ^ e := Nat.mod_lt d (pow_pos hprime.pos e)
    have hj_le_d : j ≤ d := Nat.mod_le d (p ^ e)
    let r' := D (d - j) r
    have hdj_ne : D j r' ≠ 0 := by
      dsimp only [r']
      rw [hD.2.2 j (d - j) r, show j + (d - j) = d by omega]
      intro h0
      have hmap := congr_arg (algebraMap A F) h0
      rw [map_nsmul, nsmul_eq_mul, map_zero,
        choose_mod_prime_pow_eq_one (F := F) (p := p) e d, one_mul] at hmap
      exact apply_tdeg_ne_zero hD.1 hD.2.1 hr0 (hinj (hmap.trans (map_zero _).symm))
    have ht_le : D.tdeg hD.2.1 r' ≤ j := by
      rw [tdeg_def]
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
      rw [coeff_expPolyHom]
      dsimp only [r']
      rw [hD.2.2 i (d - j) r, D.apply_eq_zero_of_tdeg_lt hD.2.1 (by omega), smul_zero]
    have ht_pos : 0 < D.tdeg hD.2.1 r' := by
      by_contra h0
      have hker : r' ∈ D.kerSubalgebra hD.1 := (tdeg_eq_zero_iff hD.1 hD.2.1).mp (by omega)
      exact hdj_ne (hker j hj_pos)
    have hge := hN₀_min r' ht_pos
    omega

/-- **Generalized Slice Theorem over a Field (all characteristics)**: if `F` is a field, `A` is an
integral domain `F`-algebra, and `D` is a nontrivial LFI higher `F`-derivation on `A` with
`ker(D) = ⊥` (i.e. `F`), then `A ≃ₐ[F] Polynomial F`. -/
theorem IsLFI.exists_algEquiv_polynomial_of_kerSubalgebra_eq_bot {F A : Type*} [Field F]
    [CommRing A] [IsDomain A] [Algebra F A] {D : HigherDerivation F A} (hD : D.IsLFI)
    (hker : D.kerSubalgebra hD.1 = ⊥) (hnt : D.kerSubalgebra hD.1 ≠ ⊤) :
    Nonempty (Polynomial F ≃ₐ[F] A) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ a : A, D.tdeg hD.2.1 a = n := by
    obtain ⟨n, hn, a, hne⟩ := (kerSubalgebra_ne_top_iff hD.1).mp hnt
    have ht_pos : 0 < D.tdeg hD.2.1 a := by
      by_contra h0
      exact hne (((tdeg_eq_zero_iff hD.1 hD.2.1).mp (by omega)) n hn)
    exact ⟨D.tdeg hD.2.1 a, ht_pos, a, rfl⟩
  let N₀ := Nat.find hex
  have hN₀_spec := Nat.find_spec hex
  have hN₀_pos : 0 < N₀ := hN₀_spec.1
  have hN₀_min : ∀ a : A, 0 < D.tdeg hD.2.1 a → N₀ ≤ D.tdeg hD.2.1 a := fun a ha ↦
    Nat.find_min' hex ⟨ha, a, rfl⟩
  obtain ⟨s₀, hs₀⟩ := hN₀_spec.2
  have hs₀_eq : D.tdeg hD.2.1 s₀ = N₀ := hs₀
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hN₀_pos.ne' (hs₀_eq.symm.trans (by simp [h0]))
  have hlead_ker : D N₀ s₀ ∈ (⊥ : Subalgebra F A) := by
    have h1 := apply_tdeg_mem_kerSubalgebra hD s₀
    rw [hs₀_eq, hker] at h1
    exact h1
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hlead_ker
  have hc_ne : c ≠ 0 := fun h0 ↦
    (hs₀_eq ▸ apply_tdeg_ne_zero hD.1 hD.2.1 hs₀_ne) (by rw [← hc, h0, map_zero])
  let s : A := c⁻¹ • s₀
  have hs_tdeg : D.tdeg hD.2.1 s = N₀ := by
    have h1 : s = algebraMap F A c⁻¹ * s₀ := by dsimp only [s]; rw [Algebra.smul_def]
    rw [h1, tdeg_mul_of_mem_kerSubalgebra_left hD.1 hD.2.1
      (map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective F A)
        (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hc_ne)))
      (Subalgebra.algebraMap_mem _ _), hs₀_eq]
  have hs_ne : s ≠ 0 := fun h0 ↦ hN₀_pos.ne' (hs_tdeg.symm.trans (by simp [h0]))
  have hs_lead : D N₀ s = 1 := by
    dsimp only [s]
    rw [map_smul, ← hc, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  have hsurj : Function.Surjective (Polynomial.aeval s : Polynomial F →ₐ[F] A) := by
    intro r
    induction hd : D.tdeg hD.2.1 r using Nat.strong_induction_on generalizing r with
    | _ d ih =>
      rcases eq_or_ne d 0 with rfl | hd0
      · have hr_ker : r ∈ (⊥ : Subalgebra F A) :=
          hker ▸ (tdeg_eq_zero_iff hD.1 hD.2.1).mp hd
        obtain ⟨u, rfl⟩ := Algebra.mem_bot.mp hr_ker
        exact ⟨Polynomial.C u, by simp⟩
      · have hr_ne : r ≠ 0 := fun h0 ↦ hd0 (by simp [h0] at hd; exact hd.symm)
        obtain ⟨m, hm⟩ := hD.minPosTdeg_dvd_tdeg hN₀_pos ⟨s₀, hs₀_eq⟩ hN₀_min r
        rw [hd] at hm
        have hlr_ker : D d r ∈ (⊥ : Subalgebra F A) := by
          have h1 := apply_tdeg_mem_kerSubalgebra hD r
          rw [hd, hker] at h1
          exact h1
        obtain ⟨u, hu⟩ := Algebra.mem_bot.mp hlr_ker
        let r₁ : A := r - algebraMap F A u * s ^ m
        have hr₁_lt : D.tdeg hD.2.1 r₁ < d := by
          have hpow_tdeg : D.tdeg hD.2.1 (s ^ m) = d := by
            rw [tdeg_pow hD.1 hD.2.1 hs_ne, hs_tdeg, mul_comm, ← hm]
          have hpow_lead : D d (s ^ m) = 1 := by
            rw [← hpow_tdeg, apply_tdeg_pow hD.1 hD.2.1 s m, hs_tdeg, hs_lead, one_pow]
          have hterm_le : D.tdeg hD.2.1 (algebraMap F A u * s ^ m) ≤ d := by
            rcases eq_or_ne u 0 with rfl | hu0
            · simp
            · rw [tdeg_mul_of_mem_kerSubalgebra_left hD.1 hD.2.1
                (map_ne_zero_of_mem_nonZeroDivisors _ (FaithfulSMul.algebraMap_injective F A)
                  (mem_nonZeroDivisors_of_ne_zero hu0))
                (Subalgebra.algebraMap_mem _ _), hpow_tdeg]
          have hle : D.tdeg hD.2.1 r₁ ≤ d := by
            have h1 := tdeg_add_le hD.2.1 r (-(algebraMap F A u * s ^ m))
            rw [tdeg_neg, hd] at h1
            rw [show r₁ = r + -(algebraMap F A u * s ^ m) from sub_eq_add_neg _ _]
            exact h1.trans (max_le le_rfl hterm_le)
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hcoeff0 : D d r₁ = 0 := by
            dsimp only [r₁]
            rw [map_sub, apply_mul_of_mem_kerSubalgebra_left hD.1 (Subalgebra.algebraMap_mem _ _),
              hpow_lead, mul_one, hu, sub_self]
          rcases eq_or_ne r₁ 0 with hr₁0 | hr₁_ne
          · rw [hr₁0, tdeg_zero] at heq; exact hd0 heq.symm
          · exact apply_tdeg_ne_zero hD.1 hD.2.1 hr₁_ne (heq.symm ▸ hcoeff0)
        obtain ⟨Q, hQ⟩ := ih (D.tdeg hD.2.1 r₁) hr₁_lt r₁ rfl
        refine ⟨Q + Polynomial.C u * Polynomial.X ^ m, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hQ]
        dsimp only [r₁]; ring
  have hinj : Function.Injective (Polynomial.aeval s : Polynomial F →ₐ[F] A) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have hs_alg : IsAlgebraic (D.kerSubalgebra hD.1) s := by
      let eBot : F ≃ₐ[F] D.kerSubalgebra hD.1 :=
        (Algebra.botEquiv F A).symm.trans (Subalgebra.equivOfEq ⊥ _ hker.symm)
      refine ⟨P.map eBot.toRingHom, ?_, ?_⟩
      · exact Polynomial.map_ne_zero hP0
      · have hcomp : (algebraMap (D.kerSubalgebra hD.1) A).comp eBot.toRingHom =
            algebraMap F A := by
          ext x
          change (eBot x : A) = algebraMap F A x
          exact congr_arg Subtype.val (eBot.commutes x)
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
        exact hP
    have hs_ker := hD.mem_kerSubalgebra_of_isAlgebraic hs_alg
    exact hN₀_pos.ne' (hs_tdeg.symm.trans ((tdeg_eq_zero_iff hD.1 hD.2.1).mpr hs_ker))
  exact ⟨AlgEquiv.ofBijective (Polynomial.aeval s) ⟨hinj, hsurj⟩⟩

/-- **Transcendence Degree Formula (all characteristics)**: for a field `K`, an integral domain
`K`-algebra `A`, and a nontrivial LFI higher `K`-derivation `D` on `A`,
`trdeg K (ker D) + 1 = trdeg K A`. -/
theorem IsLFI.trdeg_kerSubalgebra_add_one {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] {D : HigherDerivation K A} (hD : D.IsLFI)
    (hnt : D.kerSubalgebra hD.1 ≠ ⊤) :
    Algebra.trdeg K (D.kerSubalgebra hD.1) + 1 = Algebra.trdeg K A := by
  let C := D.kerSubalgebra hD.1
  let S : Submonoid A := (nonZeroDivisors C).map C.val.toMonoidHom
  have hS_le : S ≤ nonZeroDivisors A := by
    rintro _ ⟨c, hc, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ nonZeroDivisors.ne_zero hc (Subtype.ext h0))
  have hS_ker : ∀ s ∈ S, s ∈ D.kerSubalgebra hD.1 := by
    rintro _ ⟨c, _, rfl⟩; exact c.2
  let R := Localization S
  let F := FractionRing C
  have hA_inj : Function.Injective (algebraMap A R) := IsLocalization.injective R hS_le
  have hF_map_unit : ∀ c : nonZeroDivisors C, IsUnit (algebraMap C R c.1) := fun c ↦
    IsLocalization.map_units (M := S) R ⟨c.1.1, ⟨c.1, c.2, rfl⟩⟩
  let φFR : F →ₐ[C] R := IsLocalization.liftAlgHom (M := nonZeroDivisors C)
    (f := Algebra.ofId C R) hF_map_unit
  let _ : Algebra F R := φFR.toRingHom.toAlgebra
  have : IsScalarTower C F R := IsScalarTower.of_algebraMap_eq' (by
    ext c; exact (φFR.commutes c).symm)
  have : IsScalarTower K F R := IsScalarTower.of_algebraMap_eq' (by
    ext k
    change algebraMap K R k = φFR (algebraMap K F k)
    rw [IsScalarTower.algebraMap_apply K C F, φFR.commutes,
      ← IsScalarTower.algebraMap_apply K C R])
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors (M := S) R hS_le
  have : FaithfulSMul C F := ⟨fun h ↦
    IsFractionRing.injective C F (by simpa [Algebra.smul_def] using h 1)⟩
  have : FaithfulSMul F R := ⟨fun h ↦
    (algebraMap F R).injective (by simpa [Algebra.smul_def] using h 1)⟩
  have : FaithfulSMul A R := ⟨fun h ↦ hA_inj (by simpa [Algebra.smul_def] using h 1)⟩
  have : FaithfulSMul K C := ⟨fun h ↦ by simpa [Algebra.smul_def] using h 1⟩
  have : FaithfulSMul K F := ⟨fun h ↦
    (algebraMap K F).injective (by simpa [Algebra.smul_def] using h 1)⟩
  -- Lift D to an F-linear LFI higher derivation on R
  let Dloc := D.localize hD.1 hD.2.1 S hS_ker
  have hDloc : Dloc.IsLFI := isLFI_localize hD S hS_ker
  let DF : HigherDerivation F R :=
    { toFun := fun n ↦
        { toFun := Dloc n
          map_add' := fun x y ↦ map_add (Dloc n) x y
          map_smul' := fun q x ↦ by
            obtain ⟨c, d, hd_mem, rfl⟩ := IsFractionRing.div_surjective (A := C) q
            have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
            have hd_unit : IsUnit (algebraMap C R d) := hF_map_unit ⟨d, hd_mem⟩
            have hker_c : algebraMap C R c ∈ Dloc.kerSubalgebra hDloc.1 := fun k hk ↦ by
              change Dloc k (algebraMap A R c.1) = 0
              rw [localize_algebraMap, c.2 k hk, map_zero]
            have hq : algebraMap F R (algebraMap C F c / algebraMap C F d) * algebraMap C R d =
                algebraMap C R c := by
              rw [IsScalarTower.algebraMap_apply C F R, ← map_mul,
                div_mul_cancel₀ _ (fun h0 ↦ hd_ne
                  (IsFractionRing.injective C F (h0.trans (map_zero _).symm))),
                ← IsScalarTower.algebraMap_apply C F R]
            have hker_q : algebraMap F R (algebraMap C F c / algebraMap C F d) ∈
                Dloc.kerSubalgebra hDloc.1 := by
              have hprod : algebraMap F R (algebraMap C F c / algebraMap C F d) *
                  algebraMap C R d ∈ Dloc.kerSubalgebra hDloc.1 := hq ▸ hker_c
              rcases eq_or_ne (algebraMap F R (algebraMap C F c / algebraMap C F d)) 0 with h0 | hne
              · rw [h0]; exact Subalgebra.zero_mem _
              · exact ((hDloc.mul_mem_kerSubalgebra_iff hne hd_unit.ne_zero).mp hprod).1
            simpa [Algebra.smul_def] using
              apply_mul_of_mem_kerSubalgebra_left hDloc.1 hker_q x n }
      map_one' := Dloc.map_one'
      leibniz' := Dloc.leibniz' }
  have hDF : DF.IsLFI := ⟨by ext x; exact hDloc.1.apply_zero x, hDloc.2.1, hDloc.2.2⟩
  have hDF_ker : DF.kerSubalgebra hDF.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, s, hmk⟩ := IsLocalization.exists_mk'_eq S x
    rw [← Localization.mk_eq_mk'] at hmk
    subst hmk
    rcases s.2 with ⟨c, hc, hcs⟩
    have ha_ker : a ∈ D.kerSubalgebra hD.1 := by
      intro n hn
      have h0 : DF n (Localization.mk a s) = 0 := hx n hn
      change Dloc n (Localization.mk a s) = 0 at h0
      rw [localize_mk] at h0
      have hmk0 : algebraMap A R (D n a) = 0 := by
        have hm := congr_arg (fun z ↦ z * algebraMap A R s.1) h0
        simp only [zero_mul] at hm
        rw [mk_mul_algebraMap] at hm
        exact hm
      exact hA_inj (hmk0.trans (map_zero _).symm)
    let q : F := algebraMap C F ⟨a, ha_ker⟩ / algebraMap C F c
    refine Algebra.mem_bot.mpr ⟨q, ?_⟩
    have hc_unit : IsUnit (algebraMap C R c) := hF_map_unit ⟨c, hc⟩
    apply hc_unit.mul_right_cancel
    change algebraMap F R q * algebraMap C R c = Localization.mk a s * algebraMap C R c
    have hq_lhs : algebraMap F R q * algebraMap C R c = algebraMap A R a := by
      dsimp only [q]
      rw [IsScalarTower.algebraMap_apply C F R c, ← map_mul,
        div_mul_cancel₀ _ (fun h0 ↦ nonZeroDivisors.ne_zero hc
          (IsFractionRing.injective C F (h0.trans (map_zero _).symm))),
        ← IsScalarTower.algebraMap_apply C F R]
      rfl
    have hq_rhs : Localization.mk a s * algebraMap C R c = algebraMap A R a := by
      have hs_eq : algebraMap C R c = algebraMap A R s.1 := by rw [← hcs]; rfl
      rw [hs_eq]
      exact mk_mul_algebraMap S a s
    exact hq_lhs.trans hq_rhs.symm
  have hDF_nt : DF.kerSubalgebra hDF.1 ≠ ⊤ := by
    rw [kerSubalgebra_ne_top_iff]
    obtain ⟨n, hn, a, ha⟩ := (kerSubalgebra_ne_top_iff hD.1).mp hnt
    refine ⟨n, hn, algebraMap A R a, ?_⟩
    change Dloc n (algebraMap A R a) ≠ 0
    rw [localize_algebraMap]
    exact fun h0 ↦ ha (hA_inj (h0.trans (map_zero _).symm))
  obtain ⟨ePoly⟩ := hDF.exists_algEquiv_polynomial_of_kerSubalgebra_eq_bot hDF_ker hDF_nt
  have htr_FR : Algebra.trdeg F R = 1 := by
    rw [← ePoly.trdeg_eq, Polynomial.trdeg_of_isDomain]
  have htr_CF : Algebra.trdeg C F = 0 := by
    have : Algebra.IsAlgebraic C F := by
      refine ⟨fun q ↦ ?_⟩
      obtain ⟨c, d, hd_mem, rfl⟩ := IsFractionRing.div_surjective (A := C) q
      refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C c, ?_, ?_⟩
      · intro h0
        have hc1 := congr_arg (fun p : Polynomial C ↦ p.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc1
        exact nonZeroDivisors.ne_zero hd_mem hc1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [mul_div_cancel₀ _ (fun h0 ↦ nonZeroDivisors.ne_zero hd_mem
          (IsFractionRing.injective C F (h0.trans (map_zero _).symm))), sub_self]
    exact _root_.trdeg_eq_zero
  have htr_AR : Algebra.trdeg A R = 0 := by
    have : Algebra.IsAlgebraic A R := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨a, s, hmk⟩ := IsLocalization.exists_mk'_eq S x
      rw [← Localization.mk_eq_mk'] at hmk
      subst hmk
      refine ⟨Polynomial.C s.1 * Polynomial.X - Polynomial.C a, ?_, ?_⟩
      · intro h0
        have hc1 := congr_arg (fun p : Polynomial A ↦ p.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc1
        exact nonZeroDivisors.ne_zero (hS_le s.2) hc1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [mul_comm, mk_mul_algebraMap, sub_self]
    exact _root_.trdeg_eq_zero
  have h1 : Algebra.trdeg K C = Algebra.trdeg K F := by
    have h := _root_.trdeg_add_eq K C (A := F)
    rw [htr_CF, add_zero] at h
    exact h
  have h2 : Algebra.trdeg K A = Algebra.trdeg K R := by
    have h := _root_.trdeg_add_eq K A (A := R)
    rw [htr_AR, add_zero] at h
    exact h
  have h3 := _root_.trdeg_add_eq K F (A := R)
  rw [h1, h2, ← h3, htr_FR]

/-- If `C₁ ≤ C₂` are `K`-subalgebras of a domain `A` over a field `K`, `C₁` is algebraically closed
in `C₂`, `trdeg K C₂ < ℵ₀`, and `trdeg K C₂ ≤ trdeg K C₁`, then `C₁ = C₂`. -/
theorem subalgebra_eq_of_algClosed_of_trdeg_le {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] {C₁ C₂ : Subalgebra K A} (hle : C₁ ≤ C₂)
    (hclosed : ∀ a ∈ C₂, IsAlgebraic C₁ a → a ∈ C₁)
    (hfin : Algebra.trdeg K C₂ < Cardinal.aleph0)
    (htr : Algebra.trdeg K C₂ ≤ Algebra.trdeg K C₁) : C₁ = C₂ := by
  let incl : C₁ →ₐ[K] C₂ := Subalgebra.inclusion hle
  let _ : Algebra C₁ C₂ := incl.toRingHom.toAlgebra
  have : IsScalarTower K C₁ C₂ := IsScalarTower.of_algebraMap_eq' (by ext k; rfl)
  have : FaithfulSMul K C₁ := ⟨fun h ↦ by simpa [Algebra.smul_def] using h 1⟩
  have : FaithfulSMul C₁ C₂ := ⟨fun h ↦ by
    have h1 := h 1
    simp only [Algebra.smul_def, mul_one] at h1
    exact Subalgebra.inclusion_injective hle h1⟩
  have hadd := _root_.trdeg_add_eq K C₁ (A := C₂)
  have h0 : Algebra.trdeg C₁ C₂ = 0 := by
    have hlt1 : Algebra.trdeg K C₁ < Cardinal.aleph0 := by
      have : Algebra.trdeg K C₁ ≤ Algebra.trdeg K C₂ :=
        _root_.trdeg_le_of_injective incl (Subalgebra.inclusion_injective hle)
      exact lt_of_le_of_lt this hfin
    obtain ⟨n₁, hn₁⟩ := Cardinal.lt_aleph0.mp hlt1
    obtain ⟨n₂, hn₂⟩ := Cardinal.lt_aleph0.mp hfin
    have hfin12 : Algebra.trdeg C₁ C₂ < Cardinal.aleph0 := by
      have : Algebra.trdeg C₁ C₂ ≤ Algebra.trdeg K C₂ := by
        rw [← hadd]; exact le_add_self
      exact lt_of_le_of_lt this hfin
    obtain ⟨n₁₂, hn₁₂⟩ := Cardinal.lt_aleph0.mp hfin12
    rw [hn₁, hn₂, hn₁₂] at hadd
    rw [hn₁, hn₂] at htr
    norm_cast at hadd htr
    rw [hn₁₂]
    exact_mod_cast (by omega : n₁₂ = 0)
  have halg : Algebra.IsAlgebraic C₁ C₂ := _root_.trdeg_eq_zero_iff.mp h0
  refine le_antisymm hle fun a ha ↦ hclosed a ha ?_
  obtain ⟨P, hP0, hPa⟩ := halg.isAlgebraic ⟨a, ha⟩
  refine ⟨P, hP0, ?_⟩
  have hmap := congr_arg Subtype.val hPa
  have hval : ∀ c : C₁, ((algebraMap C₁ C₂ c : C₂) : A) = (c : A) := fun _ ↦ rfl
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hval] using hmap

end GeneralizedSlice

end HigherDerivation
end Algebra
