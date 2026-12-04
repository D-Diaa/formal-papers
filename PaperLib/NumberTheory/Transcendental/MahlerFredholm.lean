module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Mahler–Fredholm Series and Mahler's Transcendence Theorem

For `d ≥ 2`, the Mahler–Fredholm series `f_d(x) = ∑' n : ℕ, x ^ (d ^ n)` satisfies
`f_d(x) = x + f_d(x ^ d)`. We prove transcendence of `PowerSeries.mahlerFredholm F d` over `F[X]`
in characteristic zero, real-analytic properties of `Real.mahlerFredholmSeries`, and Mahler's 1929
transcendence theorem (K. Mahler, *Math. Ann.* 101 (1929), 342–366; K. Nishioka, *Mahler Functions
and Transcendence*, LNM 1631, Springer, 1996, Theorem 1.1.2) with Kempner's corollary.

## Main declarations

* `PowerSeries.mahlerFredholm`, `PowerSeries.mahlerFredholm_def`,
  `PowerSeries.constantCoeff_mahlerFredholm`, `PowerSeries.coeff_mahlerFredholm_pow`,
  `PowerSeries.coeff_mahlerFredholm_of_forall_ne`, `PowerSeries.map_mahlerFredholm`,
  `PowerSeries.mahlerFredholm_eq_X_add_subst_X_pow`, `PowerSeries.transcendental_mahlerFredholm`,
  `PowerSeries.not_exists_smul_eq_coe_mahlerFredholm`.
* `Real.mahlerFredholmSeries`, `Real.mahlerFredholmSeries_def`,
  `Real.summable_pow_pow_of_abs_lt_one`, `Real.mahlerFredholmSeries_zero`,
  `Real.mahlerFredholmSeries_nonneg`, `Real.mahlerFredholmSeries_eq_add_pow`,
  `Real.mahlerFredholmSeries_eq_sum_range_add`, `Real.continuousOn_mahlerFredholmSeries_Ioo`,
  `Real.continuousOn_mahlerFredholmSeries_Ico`, `Real.strictMonoOn_mahlerFredholmSeries_Ico`,
  `Real.tendsto_mahlerFredholmSeries_nhdsLT_one`,
  `Real.existsUnique_mem_Ico_mahlerFredholmSeries_eq`, `Real.transcendental_mahlerFredholmSeries`,
  `Real.transcendental_mahlerFredholmSeries_inv_natCast`,
  `Real.not_transcendental_mahlerFredholmSeries_zero`.
-/

public section

open Filter Polynomial
open scoped Topology NumberField IntermediateField PowerSeries

private lemma add_one_le_pow_of_two_le {d : ℕ} (hd : 2 ≤ d) : ∀ n : ℕ, n + 1 ≤ d ^ n
  | 0 => by simp
  | n + 1 => (by omega : n + 2 ≤ 2 * (n + 1)).trans
      ((Nat.mul_le_mul hd (add_one_le_pow_of_two_le hd n)).trans_eq (pow_succ' d n).symm)

namespace PowerSeries

/-- The formal Mahler–Fredholm power series `∑_{n ≥ 0} X ^ (d ^ n)` in `R⟦X⟧`. -/
def mahlerFredholm (R : Type*) [Semiring R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ if 1 ≤ m ∧ d ^ Nat.log d m = m then 1 else 0

/-- Definitional expansion of `PowerSeries.mahlerFredholm`. -/
theorem mahlerFredholm_def (R : Type*) [Semiring R] (d : ℕ) :
    mahlerFredholm R d = PowerSeries.mk fun m ↦ if 1 ≤ m ∧ d ^ Nat.log d m = m then 1 else 0 := by
  rfl

/-- The constant coefficient of `PowerSeries.mahlerFredholm` vanishes. -/
@[simp, grind =]
theorem constantCoeff_mahlerFredholm (R : Type*) [Semiring R] (d : ℕ) :
    constantCoeff (mahlerFredholm R d) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, mahlerFredholm_def, coeff_mk]; simp

/-- For `2 ≤ d`, the `d ^ n`-th coefficient of `PowerSeries.mahlerFredholm R d` equals `1`. -/
@[simp]
theorem coeff_mahlerFredholm_pow {R : Type*} [Semiring R] {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    coeff (d ^ n) (mahlerFredholm R d) = 1 := by
  rw [mahlerFredholm_def, coeff_mk, ite_eq_left_iff]
  exact fun h ↦ (h ⟨Nat.one_le_pow n d (by omega), by rw [Nat.log_pow (by omega) n]⟩).elim

/-- Every non-power-of-`d` coefficient of `PowerSeries.mahlerFredholm R d` vanishes. -/
theorem coeff_mahlerFredholm_of_forall_ne {R : Type*} [Semiring R] {d m : ℕ}
    (hm : ∀ n : ℕ, d ^ n ≠ m) : coeff m (mahlerFredholm R d) = 0 := by
  rw [mahlerFredholm_def, coeff_mk, ite_eq_right_iff]
  exact fun ⟨_, hlog⟩ ↦ (hm (Nat.log d m) hlog).elim

private lemma one_le_and_pow_log_eq_iff {d m : ℕ} (hd : 2 ≤ d) :
    (1 ≤ m ∧ d ^ Nat.log d m = m) ↔ ∃ n : ℕ, d ^ n = m :=
  ⟨fun ⟨_, h⟩ ↦ ⟨Nat.log d m, h⟩, fun ⟨n, hn⟩ ↦
    hn ▸ ⟨Nat.one_le_pow n d (by omega), by rw [Nat.log_pow (by omega) n]⟩⟩

/-- Mapping `PowerSeries.mahlerFredholm` along any semiring homomorphism yields itself. -/
@[simp]
theorem map_mahlerFredholm {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (d : ℕ) :
    (mahlerFredholm R d).map φ = mahlerFredholm S d := by
  ext m; rw [coeff_map, mahlerFredholm_def, mahlerFredholm_def, coeff_mk, coeff_mk]
  split_ifs <;> simp

/-- Formal Mahler functional equation `F_d(X) = X + F_d(X ^ d)` in `R⟦X⟧` for `2 ≤ d`. -/
theorem mahlerFredholm_eq_X_add_subst_X_pow {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d) :
    mahlerFredholm R d = X + subst (X ^ d) (mahlerFredholm R d) := by
  have hd_pos : 0 < d := by omega
  ext m; rw [map_add, coeff_X, coeff_subst_X_pow hd_pos.ne']
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases hm1 : m = 1
  · subst hm1
    simpa [Nat.not_dvd_of_pos_of_lt zero_lt_one hd] using coeff_mahlerFredholm_pow (R := R) hd 0
  · rw [ite_eq_right_iff.mpr fun h ↦ (hm1 h).elim, zero_add]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left q hd_pos, mahlerFredholm_def, coeff_mk, coeff_mk]
      refine if_congr ?_ rfl rfl
      rw [one_le_and_pow_log_eq_iff hd, one_le_and_pow_log_eq_iff hd]
      refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨k + 1, hk ▸ pow_succ' d k⟩⟩
      rintro ⟨_ | k, hn⟩
      · rcases q with _ | q <;> simp only [pow_zero] at hn <;> omega
      · exact ⟨k, Nat.eq_of_mul_eq_mul_left hd_pos ((pow_succ' d k).symm.trans hn)⟩
    · exact coeff_mahlerFredholm_of_forall_ne fun n hn ↦ by
        rcases n with _ | k
        · exact hm1 hn.symm
        · exact hdvd ⟨d ^ k, hn.symm.trans (pow_succ' d k)⟩

private noncomputable def compPowRingHom (F : Type*) [CommSemiring F] (d : ℕ) : F[X] →+* F[X] :=
  { toFun p := p.comp (Polynomial.X ^ d), map_zero' := Polynomial.zero_comp,
    map_one' := Polynomial.one_comp, map_add' _ _ := by simp [Polynomial.add_comp],
    map_mul' _ _ := by simp [Polynomial.mul_comp] }

private lemma coeff_X_sub_C_pow_pred {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    ∀ m : ℕ, ((Polynomial.X - Polynomial.C c) ^ (m + 1)).coeff m = -((m + 1 : ℕ) : R) * c
  | 0 => by simp
  | m + 1 => by
    have hmon : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
    have htop : ((Polynomial.X - Polynomial.C c) ^ (m + 1)).coeff (m + 1) = 1 := by
      have h := (hmon.pow (m + 1)).leadingCoeff
      rwa [Polynomial.leadingCoeff, hmon.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h
    rw [pow_succ (Polynomial.X - Polynomial.C c) (m + 1), mul_sub, Polynomial.coeff_sub,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, coeff_X_sub_C_pow_pred c m, htop]
    push_cast; ring

private lemma no_poly_diff_comp_pow_eq {F : Type*} [Field F] [CharZero F] {d m : ℕ}
    (hd : 2 ≤ d) (a b : F[X]) (hb_ne : b ≠ 0)
    (hrel : b.comp (Polynomial.X ^ d) * a - b * (a.comp (Polynomial.X ^ d) -
          ((m + 1 : ℕ) : F[X]) * Polynomial.X * b.comp (Polynomial.X ^ d)) = 0) : False := by
  classical
  let φ : F[X] →+* F[X] := compPowRingHom F d
  let g : F[X] := EuclideanDomain.gcd a b
  let x : F[X] := EuclideanDomain.gcdA a b
  let y : F[X] := EuclideanDomain.gcdB a b
  have hab : g = a * x + b * y := EuclideanDomain.gcd_eq_gcd_ab a b
  obtain ⟨u, hu⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨v, hv⟩ := EuclideanDomain.gcd_dvd_right a b
  have hg_ne : g ≠ 0 := fun h0 ↦ hb_ne (by simpa [g, h0] using hv)
  have hv_ne : v ≠ 0 := fun h0 ↦ hb_ne (by simpa [h0] using hv)
  change a = g * u at hu; change b = g * v at hv; rw [hu, hv] at hab
  have hcop : IsCoprime u v := ⟨x, y, mul_left_cancel₀ hg_ne (by linear_combination -hab)⟩
  have hg_phi_ne : φ g ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp <| by
    change (g.comp (Polynomial.X ^ d)).leadingCoeff ≠ 0
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_pow]; omega),
      (Polynomial.monic_X_pow d).leadingCoeff, one_pow, mul_one]
    exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hrel_uv : φ v * u - v * φ u = -((m + 1 : ℕ) : F[X]) * Polynomial.X * v * φ v := by
    apply mul_left_cancel₀ (mul_ne_zero hg_ne hg_phi_ne)
    change φ b * a - b * (φ a - ((m + 1 : ℕ) : F[X]) * Polynomial.X * φ b) = 0 at hrel
    rw [hu, hv, map_mul, map_mul] at hrel; linear_combination hrel
  have hcop_phi : IsCoprime (φ v) (φ u) := by
    rcases hcop.symm with ⟨s, t, hst⟩
    exact ⟨φ s, φ t, by simpa [map_add, map_mul] using congr_arg φ hst⟩
  have hdvd_v : φ v ∣ v := hcop_phi.dvd_of_dvd_mul_left
    ⟨u + ((m + 1 : ℕ) : F[X]) * Polynomial.X * v, by linear_combination -hrel_uv⟩
  have hv_deg_le : v.natDegree * d ≤ v.natDegree := by
    have h := Polynomial.natDegree_le_of_dvd hdvd_v hv_ne
    rwa [show (φ v).natDegree = v.natDegree * d by
      change (v.comp (Polynomial.X ^ d)).natDegree = _; rw [natDegree_comp, natDegree_X_pow]] at h
  rw [Polynomial.eq_C_of_natDegree_eq_zero (by nlinarith : v.natDegree = 0)] at hv_ne hrel_uv
  have hc_ne : v.coeff 0 ≠ 0 := fun h0 ↦ hv_ne (by simp [h0])
  rw [show φ (Polynomial.C (v.coeff 0)) = Polynomial.C (v.coeff 0) from C_comp] at hrel_uv
  have hu_rel : u - φ u = -Polynomial.C (((m + 1 : ℕ) : F) * v.coeff 0) * Polynomial.X := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hc_ne)
    rw [← Polynomial.C_eq_natCast (m + 1)] at hrel_uv; rw [Polynomial.C_mul]
    linear_combination hrel_uv
  have hrhs_deg : (-Polynomial.C (((m + 1 : ℕ) : F) * v.coeff 0) * Polynomial.X).natDegree = 1 := by
    rw [neg_mul, natDegree_neg, natDegree_C_mul_X _
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hc_ne)]
  by_cases hu0 : u.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hu0,
      show φ (Polynomial.C (u.coeff 0)) = Polynomial.C (u.coeff 0) from C_comp, sub_self] at hu_rel
    rw [← hu_rel, Polynomial.natDegree_zero] at hrhs_deg; omega
  · have hu_pos : 1 ≤ u.natDegree := Nat.pos_of_ne_zero hu0
    have hφu_deg : (φ u).natDegree = u.natDegree * d := by
      change (u.comp (Polynomial.X ^ d)).natDegree = _; rw [natDegree_comp, natDegree_X_pow]
    have hlhs_deg : (u - φ u).natDegree = u.natDegree * d := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt
        (by rw [natDegree_neg, hφu_deg]; nlinarith), natDegree_neg, hφu_deg]
    rw [hu_rel, hrhs_deg] at hlhs_deg; nlinarith

/-- Over any field `F` of characteristic zero and `2 ≤ d`, `mahlerFredholm F d` is transcendental
over `F[X]`. -/
theorem transcendental_mahlerFredholm {F : Type*} [Field F] [CharZero F] {d : ℕ} (hd : 2 ≤ d) :
    Transcendental F[X] (mahlerFredholm F d) := by
  classical
  rintro ⟨P₀, hP₀_ne, hP₀_eval⟩
  have hex : ∃ n : ℕ, ∃ P : Polynomial F[X],
      P ≠ 0 ∧ P.natDegree = n ∧ Polynomial.aeval (mahlerFredholm F d) P = 0 :=
    ⟨P₀.natDegree, P₀, hP₀_ne, rfl, hP₀_eval⟩
  let p : ℕ := Nat.find hex
  obtain ⟨P, hP_ne, hP_deg, hP_eval⟩ := Nat.find_spec hex
  change P.natDegree = p at hP_deg
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    rw [Polynomial.eq_C_of_natDegree_eq_zero (hP_deg.trans (by omega))] at hP_ne hP_eval
    rw [Polynomial.aeval_C, PowerSeries.algebraMap_apply'] at hP_eval
    simp only [Algebra.algebraMap_self, PowerSeries.map_id] at hP_eval
    exact hP_ne (by simp [Polynomial.coe_eq_zero_iff.mp hP_eval])
  let m : ℕ := p - 1
  have hp_eq : p = m + 1 := (Nat.sub_add_cancel hp_pos).symm
  have hP_deg_m : P.natDegree = m + 1 := hP_deg.trans hp_eq
  let φ : F[X] →+* F[X] := compPowRingHom F d
  let U : Polynomial F[X] := Polynomial.X - Polynomial.C (Polynomial.X : F[X])
  let Q : Polynomial F[X] := (P.map φ).comp U
  have hQ_eval : Polynomial.aeval (mahlerFredholm F d) Q = 0 := by
    let σ : F⟦X⟧ →ₐ[F] F⟦X⟧ := substAlgHom (HasSubst.X_pow (by omega : d ≠ 0))
    have hcoe : ∀ r : F[X], Polynomial.coeToPowerSeries.algHom (R := F) F r = (r : F⟦X⟧) :=
      fun r ↦ by rw [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, map_id]; rfl
    have hσ_coe : ∀ q : F[X], σ (algebraMap F[X] F⟦X⟧ q) = algebraMap F[X] F⟦X⟧ (φ q) := fun q ↦ by
      rw [PowerSeries.algebraMap_apply', PowerSeries.algebraMap_apply']
      simp only [Algebra.algebraMap_self, PowerSeries.map_id]; dsimp [σ, id]; rw [substAlgHom_coe]
      have h := Polynomial.aeval_algHom_apply (Polynomial.coeToPowerSeries.algHom (R := F) F)
        (Polynomial.X ^ d) q
      rw [hcoe (Polynomial.X ^ d), Polynomial.coe_pow, Polynomial.coe_X, ← Polynomial.comp_eq_aeval,
        hcoe] at h
      exact h
    have hσ_F : σ (mahlerFredholm F d) =
        mahlerFredholm F d - algebraMap F[X] F⟦X⟧ Polynomial.X := by
      have hfe := mahlerFredholm_eq_X_add_subst_X_pow (R := F) hd
      rw [PowerSeries.algebraMap_apply']
      simp only [Algebra.algebraMap_self, PowerSeries.map_id, Polynomial.coe_X]
      dsimp [σ, id]; rw [coe_substAlgHom]; linear_combination -hfe
    have h0 : σ (Polynomial.aeval (mahlerFredholm F d) P) = 0 := by rw [hP_eval, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum, show (∑ i ∈ Finset.range (P.natDegree + 1),
          σ (P.coeff i • mahlerFredholm F d ^ i)) =
        Polynomial.aeval (mahlerFredholm F d - algebraMap F[X] F⟦X⟧ Polynomial.X) (P.map φ) by
      rw [Polynomial.aeval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hσ_coe, hσ_F,
          Polynomial.coeff_map]] at h0
    simpa [Q, U, Polynomial.aeval_comp] using h0
  have hU_mon : U.Monic := Polynomial.monic_X_sub_C _
  have hU_deg : ∀ i : ℕ, (U ^ i).natDegree = i := fun i ↦ by
    rw [hU_mon.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hU_top : ∀ i : ℕ, (U ^ i).coeff i = 1 := fun i ↦ by
    have h := (hU_mon.pow i).leadingCoeff; rwa [Polynomial.leadingCoeff, hU_deg i] at h
  have hQ_sum : Q = ∑ i ∈ Finset.range (m + 2), Polynomial.C (φ (P.coeff i)) * U ^ i := by
    have hmap_sum : P.map φ =
        ∑ i ∈ Finset.range (m + 2), Polynomial.C (φ (P.coeff i)) * Polynomial.X ^ i := by
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' (P.map φ) (m + 2)
        (Polynomial.natDegree_map_le.trans_lt (by omega))
    dsimp [Q]; conv_lhs => rw [hmap_sum]; simp [sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  have hlow_zero : ∀ k j : ℕ, k ≤ j →
      ∑ i ∈ Finset.range k, (Polynomial.C (φ (P.coeff i)) * U ^ i).coeff j = 0 := fun k j hkj ↦
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (p := U ^ i)
        (by rw [hU_deg]; exact (Finset.mem_range.mp hi).trans_le hkj), mul_zero]
  have hQ_top : Q.coeff (m + 1) = φ (P.coeff (m + 1)) := by
    rw [hQ_sum, Finset.sum_range_succ, Polynomial.coeff_add, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [hlow_zero (m + 1) (m + 1) le_rfl, zero_add, Polynomial.coeff_C_mul, hU_top (m + 1),
      mul_one]
  have hQ_sub : Q.coeff m =
      φ (P.coeff m) - ((m + 1 : ℕ) : F[X]) * Polynomial.X * φ (P.coeff (m + 1)) := by
    rw [hQ_sum, Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coeff_add,
      Polynomial.coeff_add, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [hlow_zero m m le_rfl, zero_add, Polynomial.coeff_C_mul, hU_top m, mul_one,
      Polynomial.coeff_C_mul, coeff_X_sub_C_pow_pred (Polynomial.X : F[X]) m]
    ring
  let ap : F[X] := P.coeff (m + 1)
  have hap_ne : ap ≠ 0 := by
    rw [show ap = P.leadingCoeff by rw [Polynomial.leadingCoeff, hP_deg_m]]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let Rpoly : Polynomial F[X] := Polynomial.C (φ ap) * P - Polynomial.C ap * Q
  have hR_zero : Rpoly = 0 := by
    by_contra hR_ne
    have hR_deg : Rpoly.natDegree < p := by
      rw [hp_eq]; by_contra! hge
      have hge_zero : ∀ j ≥ m + 1, Rpoly.coeff j = 0 := fun j hj ↦ by
        dsimp [Rpoly]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rw [hQ_top]; ring
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg_m ▸ hlt),
            show Q.coeff j = 0 by
              rw [hQ_sum, ← Polynomial.lcoeff_apply, map_sum]
              simp only [Polynomial.lcoeff_apply]
              exact hlow_zero (m + 2) j hlt]
          simp
      exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne (hge_zero _ hge)
    exact Nat.find_min hex hR_deg ⟨Rpoly, hR_ne, rfl, by simp [Rpoly, hP_eval, hQ_eval]⟩
  have hR_m : Rpoly.coeff m = 0 := by simp [hR_zero]
  dsimp [Rpoly] at hR_m
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hQ_sub] at hR_m
  exact no_poly_diff_comp_pow_eq hd (P.coeff m) ap hap_ne hR_m

/-- Over any field `F` of characteristic zero and `2 ≤ d`, `mahlerFredholm F d` is irrational
over `F[X]`. -/
theorem not_exists_smul_eq_coe_mahlerFredholm {F : Type*} [Field F] [CharZero F] {d : ℕ}
    (hd : 2 ≤ d) (u v : F[X]) (hv : v ≠ 0) : v • mahlerFredholm F d ≠ (u : F⟦X⟧) := by
  intro heq; apply transcendental_mahlerFredholm (F := F) hd
  refine ⟨Polynomial.C v * Polynomial.X - Polynomial.C u,
    fun h0 ↦ hv (by simpa using congr_arg (fun P : Polynomial F[X] ↦ P.coeff 1) h0), ?_⟩
  simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [← Algebra.smul_def, heq, PowerSeries.algebraMap_apply']; simp

end PowerSeries

namespace Real

/-- The real Mahler–Fredholm series `f_d(x) = ∑' n : ℕ, x ^ (d ^ n)`. -/
noncomputable def mahlerFredholmSeries (d : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (d ^ n)

/-- Definitional expansion of `Real.mahlerFredholmSeries`. -/
theorem mahlerFredholmSeries_def (d : ℕ) (x : ℝ) :
    mahlerFredholmSeries d x = ∑' n : ℕ, x ^ (d ^ n) := by rfl

/-- For `2 ≤ d` and `|x| < 1`, the lacunary series `fun n ↦ x ^ (d ^ n)` is summable. -/
theorem summable_pow_pow_of_abs_lt_one {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ x ^ (d ^ n)) :=
  (summable_geometric_of_lt_one (abs_nonneg x) hx).of_norm_bounded fun n ↦ by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_of_le_one (abs_nonneg x) hx.le
      (Nat.le_of_succ_le (add_one_le_pow_of_two_le hd n))

/-- For `d ≠ 0`, `mahlerFredholmSeries d 0 = 0`. -/
@[simp]
theorem mahlerFredholmSeries_zero {d : ℕ} (hd : d ≠ 0) : mahlerFredholmSeries d 0 = 0 := by
  have h0 : ∀ n : ℕ, (0 : ℝ) ^ (d ^ n) = 0 := fun n ↦ zero_pow (pow_ne_zero n hd)
  simp [mahlerFredholmSeries_def, h0]

/-- On `x ≥ 0`, `mahlerFredholmSeries d x` is nonnegative. -/
theorem mahlerFredholmSeries_nonneg {d : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ mahlerFredholmSeries d x := tsum_nonneg fun n ↦ pow_nonneg hx (d ^ n)

/-- One-step functional equation `f_d(x) = x + f_d(x ^ d)` for `2 ≤ d` and `|x| < 1`. -/
theorem mahlerFredholmSeries_eq_add_pow {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : |x| < 1) :
    mahlerFredholmSeries d x = x + mahlerFredholmSeries d (x ^ d) := by
  rw [mahlerFredholmSeries_def, mahlerFredholmSeries_def,
    (summable_pow_pow_of_abs_lt_one hd hx).tsum_eq_zero_add]
  simp_rw [pow_zero, pow_one, pow_succ', pow_mul]

/-- Iterated `k`-step functional equation for `2 ≤ d` and `|x| < 1`. -/
theorem mahlerFredholmSeries_eq_sum_range_add {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : |x| < 1) :
    ∀ k : ℕ, mahlerFredholmSeries d x =
      (∑ j ∈ Finset.range k, x ^ (d ^ j)) + mahlerFredholmSeries d (x ^ (d ^ k))
  | 0 => by simp
  | k + 1 => by
    rw [mahlerFredholmSeries_eq_sum_range_add hd hx k, mahlerFredholmSeries_eq_add_pow hd
      (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (pow_ne_zero k (by omega))),
      Finset.sum_range_succ, ← pow_mul, ← pow_succ, add_assoc]

/-- For `2 ≤ d`, `mahlerFredholmSeries d` is continuous on `(-1, 1)`. -/
theorem continuousOn_mahlerFredholmSeries_Ioo {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (mahlerFredholmSeries d) (Set.Ioo (-1) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨x, hx⟩ ↦ ?_
  let r : ℝ := (|x| + 1) / 2
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hx_lt_r : |x| < r := by dsimp [r]; linarith
  have hr_nn : 0 ≤ r := (abs_nonneg x).trans hx_lt_r.le
  let U : Set (Set.Ioo (-1 : ℝ) 1) := {y | |(y : ℝ)| ≤ r}
  refine (continuousOn_tsum (s := U) (fun n ↦ (continuous_subtype_val.pow (d ^ n)).continuousOn)
    (summable_geometric_of_lt_one hr_nn hr_lt) fun n y hy ↦ ?_).continuousAt
    (Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((isOpen_lt continuous_abs continuous_const).mem_nhds hx_lt_r))
      fun y hy ↦ le_of_lt (show |(y : ℝ)| < r from hy))
  change ‖(y : ℝ) ^ (d ^ n)‖ ≤ r ^ n; rw [Real.norm_eq_abs, abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (show |(y : ℝ)| ≤ r from hy) _).trans
    (pow_le_pow_of_le_one hr_nn hr_lt.le (Nat.le_of_succ_le (add_one_le_pow_of_two_le hd n)))

/-- For `2 ≤ d`, `mahlerFredholmSeries d` is continuous on `[0, 1)`. -/
theorem continuousOn_mahlerFredholmSeries_Ico {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (mahlerFredholmSeries d) (Set.Ico 0 1) :=
  (continuousOn_mahlerFredholmSeries_Ioo hd).mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- For `2 ≤ d`, `mahlerFredholmSeries d` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_mahlerFredholmSeries_Ico {d : ℕ} (hd : 2 ≤ d) :
    StrictMonoOn (mahlerFredholmSeries d) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy_abs : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  rw [mahlerFredholmSeries_eq_add_pow hd hx_abs, mahlerFredholmSeries_eq_add_pow hd hy_abs]
  exact add_lt_add_of_lt_of_le hxy ((summable_pow_pow_of_abs_lt_one hd
    (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx_abs (by omega))).tsum_le_tsum
    (fun n ↦ pow_le_pow_left₀ (pow_nonneg hx.1 d) (pow_le_pow_left₀ hx.1 hxy.le d) (d ^ n))
    (summable_pow_pow_of_abs_lt_one hd
      (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg y) hy_abs (by omega))))

/-- As `x → 1⁻`, `mahlerFredholmSeries d x` diverges to `+∞` for `2 ≤ d`. -/
theorem tendsto_mahlerFredholmSeries_nhdsLT_one {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (mahlerFredholmSeries d) (nhdsWithin 1 (Set.Iio 1)) atTop := by
  rw [Filter.tendsto_atTop]; intro B
  obtain ⟨k, hk⟩ := exists_nat_ge (max B 0 + 1)
  let P : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range k, x ^ (d ^ j)
  have h1 : P 1 = (k : ℝ) := by simp [P]
  have hP1 : B < P 1 := by linarith [le_max_left B 0]
  filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const
      (by fun_prop : Continuous P)).mem_nhds hP1), Ioo_mem_nhdsLT zero_lt_one] with x hxB hxI
  have hx_abs : |x| < 1 := by rw [abs_of_pos hxI.1]; exact hxI.2
  have heq := mahlerFredholmSeries_eq_sum_range_add hd hx_abs k
  have hnn := mahlerFredholmSeries_nonneg (d := d) (pow_nonneg hxI.1.le (d ^ k))
  change B < P x at hxB; linarith

/-- For `2 ≤ d` and `y ≥ 0`, there is a unique `x ∈ [0, 1)` with `mahlerFredholmSeries d x = y`. -/
theorem existsUnique_mem_Ico_mahlerFredholmSeries_eq {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x, x ∈ Set.Ico (0 : ℝ) 1 ∧ mahlerFredholmSeries d x = y := by
  obtain ⟨V, hV_open, h1V, hV_sub⟩ := mem_nhdsWithin.mp
    ((Filter.tendsto_atTop.mp (tendsto_mahlerFredholmSeries_nhdsLT_one hd)) y)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 1 h1V
  let b : ℝ := max (1 / 2) (1 - ε / 2)
  have hb_Ioo : b ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [le_max_left (1 / 2 : ℝ) (1 - ε / 2)], max_lt (by norm_num) (by linarith)⟩
  have hb_ge : y ≤ mahlerFredholmSeries d b := hV_sub ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hb_Ioo.2])]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]), hb_Ioo.2⟩
  obtain ⟨x, hx_Icc, hx_eq⟩ := intermediate_value_Icc hb_Ioo.1.le
    ((continuousOn_mahlerFredholmSeries_Ico hd).mono fun z hz ↦ ⟨hz.1, hz.2.trans_lt hb_Ioo.2⟩)
    ⟨(mahlerFredholmSeries_zero (d := d) (by omega)).symm ▸ hy, hb_ge⟩
  exact ⟨x, ⟨⟨hx_Icc.1, hx_Icc.2.trans_lt hb_Ioo.2⟩, hx_eq⟩, fun x' ⟨hx'_Ico, hx'_eq⟩ ↦
    (strictMonoOn_mahlerFredholmSeries_Ico hd).injOn hx'_Ico
      ⟨hx_Icc.1, hx_Icc.2.trans_lt hb_Ioo.2⟩ (hx'_eq.trans hx_eq.symm)⟩

section MahlerTranscendence

private lemma summable_and_tsum_mahlerFredholm_real {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : |x| < 1) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (PowerSeries.mahlerFredholm ℝ d) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (PowerSeries.mahlerFredholm ℝ d) * x ^ m) =
        mahlerFredholmSeries d x := by
  refine ⟨(summable_geometric_of_lt_one (abs_nonneg x) hx).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_, ?_⟩
  · rw [PowerSeries.mahlerFredholm_def, PowerSeries.coeff_mk]; split_ifs <;> simp
  · have hhs : HasSum (fun n : ℕ ↦ x ^ (d ^ n)) (mahlerFredholmSeries d x) :=
      mahlerFredholmSeries_def d x ▸ (summable_pow_pow_of_abs_lt_one hd hx).hasSum
    rw [← show (fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.mahlerFredholm ℝ d) * x ^ m) ∘
        (fun n : ℕ ↦ d ^ n) = fun n : ℕ ↦ x ^ (d ^ n) by
      ext n; simp [PowerSeries.coeff_mahlerFredholm_pow hd n]] at hhs
    exact ((Function.Injective.hasSum_iff (Nat.pow_right_injective hd) fun m hm ↦ by
      rw [PowerSeries.coeff_mahlerFredholm_of_forall_ne (fun n hn ↦ hm ⟨n, hn⟩), zero_mul]).mp
        hhs).tsum_eq

private lemma summable_and_tsum_mul_powerSeries (f g : ℝ⟦X⟧) (x : ℝ)
    (hf : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m f * x ^ m‖)
    (hg : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m g * x ^ m‖) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (f * g) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (f * g) * x ^ m) =
        (∑' m : ℕ, PowerSeries.coeff m f * x ^ m) * (∑' m : ℕ, PowerSeries.coeff m g * x ^ m) := by
  have hterm : ∀ m : ℕ, PowerSeries.coeff m (f * g) * x ^ m = ∑ kl ∈ Finset.antidiagonal m,
      (PowerSeries.coeff kl.1 f * x ^ kl.1) * (PowerSeries.coeff kl.2 g * x ^ kl.2) := fun m ↦ by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  exact ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr
    fun m ↦ congr_arg (‖·‖) (hterm m).symm,
    (tsum_congr hterm).trans (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm⟩

private lemma summable_and_tsum_pow_succ_mahlerFredholm_real {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : |x| < 1) : ∀ k : ℕ,
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (PowerSeries.mahlerFredholm ℝ d ^ (k + 1)) *
      x ^ m‖) ∧ (∑' m : ℕ, PowerSeries.coeff m (PowerSeries.mahlerFredholm ℝ d ^ (k + 1)) * x ^ m) =
        mahlerFredholmSeries d x ^ (k + 1)
  | 0 => by simpa using summable_and_tsum_mahlerFredholm_real hd hx
  | k + 1 => by
    obtain ⟨hsi, hti⟩ := summable_and_tsum_pow_succ_mahlerFredholm_real hd hx k
    obtain ⟨hs1, ht1⟩ := summable_and_tsum_mahlerFredholm_real hd hx
    obtain ⟨hsm, htm⟩ := summable_and_tsum_mul_powerSeries _ _ x hsi hs1
    rw [pow_succ _ (k + 1), pow_succ _ (k + 1), htm, hti, ht1]; exact ⟨hsm, rfl⟩

private lemma summable_and_tsum_aux_series {d p : ℕ} (hd : 2 ≤ d) (A : Fin (p + 1) → ℝ[X])
    {x : ℝ} (hx : |x| < 1) :
    let E : ℝ⟦X⟧ := ∑ i : Fin (p + 1), (A i : ℝ⟦X⟧) * PowerSeries.mahlerFredholm ℝ d ^ (i : ℕ)
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m E * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m E * x ^ m) =
        ∑ i : Fin (p + 1), (A i).eval x * mahlerFredholmSeries d x ^ (i : ℕ) := by
  intro E
  have hpoly : ∀ P : ℝ[X], Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m) = P.eval x := fun P ↦ by
    have hsupp : ∀ m ∉ Finset.range (P.natDegree + 1),
        PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m = 0 := fun m hm ↦ by
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simp only [Finset.mem_range, not_lt] at hm; omega), zero_mul]
    exact ⟨summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun m hm ↦ by
      rw [hsupp m hm, norm_zero], by rw [tsum_eq_sum hsupp, Polynomial.eval_eq_sum_range]; simp⟩
  let term : Fin (p + 1) → ℕ → ℝ := fun i m ↦
    PowerSeries.coeff m ((A i : ℝ⟦X⟧) * PowerSeries.mahlerFredholm ℝ d ^ (i : ℕ)) * x ^ m
  have hterm : ∀ i : Fin (p + 1), Summable (fun m ↦ ‖term i m‖) ∧
      (∑' m, term i m) = (A i).eval x * mahlerFredholmSeries d x ^ (i : ℕ) := fun i ↦ by
    dsimp [term]; rcases (i : ℕ) with _ | k
    · simp only [pow_zero, mul_one]; exact hpoly (A i)
    · obtain ⟨hsA, htA⟩ := hpoly (A i)
      obtain ⟨hsF, htF⟩ := summable_and_tsum_pow_succ_mahlerFredholm_real hd hx k
      obtain ⟨hsm, htm⟩ := summable_and_tsum_mul_powerSeries _ _ x hsA hsF
      exact ⟨hsm, by rw [htm, htA, htF]⟩
  have hE_sum : ∀ m : ℕ, PowerSeries.coeff m E * x ^ m = ∑ i : Fin (p + 1), term i m := fun m ↦ by
    dsimp [E, term]; rw [map_sum, Finset.sum_mul]
  refine ⟨(summable_sum (s := Finset.univ) fun i _ ↦ (hterm i).1).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ (hE_sum m) ▸ norm_sum_le Finset.univ _, ?_⟩
  rw [funext hE_sum, Summable.tsum_finsetSum (f := term) fun i _ ↦ (hterm i).1.of_norm]
  exact Finset.sum_congr rfl fun i _ ↦ (hterm i).2

private lemma exists_pos_nat_mul_isIntegral {K : Type*} [Field K] [NumberField K] (s : Finset K) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ x ∈ s, IsIntegral ℤ ((q : K) * x) := by
  obtain ⟨y, hy_ne, hy_int⟩ := exists_integral_multiples ℤ ℚ s
  refine ⟨y.natAbs, Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy_ne), fun x hx ↦ ?_⟩
  have hyx : IsIntegral ℤ ((y : K) * x) := by simpa [zsmul_eq_mul] using hy_int x hx
  rcases Int.natAbs_eq y with heq | heq
  · rw [← Int.cast_natCast, heq.symm]; exact hyx
  · rw [← Int.cast_natCast, show (y.natAbs : ℤ) = -y by omega, Int.cast_neg, neg_mul]
    exact hyx.neg

private lemma isIntegral_pow_mul_pow {R : Type*} [CommRing R] {r N : ℕ} {z x : R}
    (hz : IsIntegral ℤ z) (hzx : IsIntegral ℤ (z * x)) (hr : r ≤ N) :
    IsIntegral ℤ (z ^ N * x ^ r) := by
  rw [show z ^ N * x ^ r = z ^ (N - r) * (z * x) ^ r by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr]]
  exact (hz.pow _).mul (hzx.pow _)

private lemma one_le_prod_embeddings_of_isIntegral {K : Type*} [Field K] [NumberField K] {w : K}
    (hw_int : IsIntegral ℤ w) (hw_ne : w ≠ 0) : (1 : ℝ) ≤ ∏ φ : K →+* ℂ, ‖φ w‖ := by
  classical
  let wO : 𝓞 K := ⟨w, hw_int⟩
  have hnorm_ge : (1 : ℝ) ≤ |(Algebra.norm ℚ w : ℝ)| := by
    have heq : (Algebra.norm ℚ (wO : K) : ℝ) = ((Algebra.norm ℤ wO : ℤ) : ℝ) := by
      exact_mod_cast (Algebra.coe_norm_int wO).symm
    rw [show w = (wO : K) from rfl, heq, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr fun h ↦ hw_ne (congr_arg Subtype.val h))
  have hemb := congr_arg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ w)
  simp only [eq_ratCast] at hemb
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, norm_prod,
    ← Equiv.prod_comp (RingHom.equivRatAlgHom K ℂ)] at hemb
  exact hemb ▸ hnorm_ge

private noncomputable def mahlerAuxPoly {R : Type*} [Semiring R] {p : ℕ}
    (c : Fin (p + 1) × Fin (p + 1) → R) (i : Fin (p + 1)) : R[X] :=
  ∑ j : Fin (p + 1), Polynomial.monomial (j : ℕ) (c (i, j))

private noncomputable def mahlerAuxEval {R : Type*} [CommRing R] {p : ℕ} (d : ℕ)
    (c : Fin (p + 1) × Fin (p + 1) → R) (α ω : R) (k : ℕ) : R :=
  ∑ i : Fin (p + 1),
    (mahlerAuxPoly c i).eval (α ^ (d ^ k)) * (ω - ∑ r ∈ Finset.range k, α ^ (d ^ r)) ^ i.1

private lemma coeff_sum_monomial_fin {R : Type*} [Semiring R] {n : ℕ} (f : Fin n → R)
    (i : Fin n) : (∑ k : Fin n, Polynomial.monomial (k : ℕ) (f k)).coeff (i : ℕ) = f i := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · exact fun k _ hk ↦ by
      rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]; exact fun hv ↦ (hk (Fin.ext hv)).elim
  · simp

private lemma exists_mahler_aux_polynomials {K : Type*} [Field K] [NumberField K] {d p : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) :
    ∃ (c : Fin (p + 1) × Fin (p + 1) → K) (M : ℕ), (∀ ij, IsIntegral ℤ (c ij)) ∧ (p + 1) * p ≤ M ∧
      let E : K⟦X⟧ := ∑ i : Fin (p + 1),
        (mahlerAuxPoly c i : K⟦X⟧) * PowerSeries.mahlerFredholm K d ^ (i : ℕ)
      PowerSeries.coeff M E ≠ 0 ∧ ∀ n < M, PowerSeries.coeff n E = 0 := by
  classical
  let Fd : K⟦X⟧ := PowerSeries.mahlerFredholm K d
  let seriesOf : (Fin (p + 1) × Fin (p + 1) → K) →ₗ[K] K⟦X⟧ :=
    ∑ ij : Fin (p + 1) × Fin (p + 1), (LinearMap.proj (R := K) ij).smulRight
      (((Polynomial.monomial (ij.2 : ℕ) (1 : K) : K[X]) : K⟦X⟧) * Fd ^ (ij.1 : ℕ))
  let Lmap : (Fin (p + 1) × Fin (p + 1) → K) →ₗ[K] (Fin ((p + 1) * p) → K) :=
    LinearMap.pi fun r ↦ (PowerSeries.coeff (r : ℕ)).comp seriesOf
  have hnot_inj : ¬ Function.Injective Lmap := fun hinj ↦ by
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hfr; nlinarith
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨c₀, hc₀_zero, hc₀_ne⟩ := hnot_inj
  obtain ⟨D, hD_pos, hD_int⟩ := exists_pos_nat_mul_isIntegral (Finset.univ.image c₀)
  let c : Fin (p + 1) × Fin (p + 1) → K := fun ij ↦ (D : K) * c₀ ij
  have hc_int : ∀ ij, IsIntegral ℤ (c ij) := fun ij ↦
    hD_int (c₀ ij) (Finset.mem_image_of_mem c₀ (Finset.mem_univ ij))
  have hc_ne : c ≠ 0 := fun h0 ↦ hc₀_ne <| funext fun ij ↦
    (mul_eq_zero.mp (congr_fun h0 ij)).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  let E : K⟦X⟧ := ∑ i : Fin (p + 1), (mahlerAuxPoly c i : K⟦X⟧) * Fd ^ (i : ℕ)
  have hE_eq : E = (D : K) • seriesOf c₀ := by
    have hsc : seriesOf c = E := by
      simp only [seriesOf, Fintype.sum_prod_type, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, E]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ((mahlerAuxPoly c i : K[X]) : K⟦X⟧) =
          ∑ j : Fin (p + 1), c (i, j) • ((Polynomial.monomial (j : ℕ) (1 : K) : K[X]) : K⟦X⟧) by
        dsimp [mahlerAuxPoly]; rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Polynomial.coeToPowerSeries.ringHom_apply, show Polynomial.monomial (j : ℕ) (c (i, j))
            = c (i, j) • Polynomial.monomial (j : ℕ) (1 : K) by
              rw [Polynomial.smul_monomial, smul_eq_mul, mul_one], Polynomial.coe_smul],
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (smul_mul_assoc _ _ _).symm
    rw [← hsc, show c = (D : K) • c₀ from rfl, map_smul]
  have hE_vanish : ∀ n < (p + 1) * p, PowerSeries.coeff n E = 0 := fun n hn ↦ by
    rw [hE_eq, map_smul, show PowerSeries.coeff n (seriesOf c₀) = 0 by
      simpa [Lmap] using congr_fun hc₀_zero ⟨n, hn⟩, smul_zero]
  have hE_ne : E ≠ 0 := fun hE0 ↦ by
    apply PowerSeries.transcendental_mahlerFredholm (F := K) hd
    let PA : Polynomial K[X] := ∑ i : Fin (p + 1), Polynomial.monomial (i : ℕ) (mahlerAuxPoly c i)
    refine ⟨PA, fun hPA0 ↦ hc_ne <| funext fun ⟨i, j⟩ ↦ ?_, ?_⟩
    · have hAi : mahlerAuxPoly c i = 0 := by
        have h := congr_arg (fun P : Polynomial K[X] ↦ P.coeff (i : ℕ)) hPA0
        rwa [Polynomial.coeff_zero, coeff_sum_monomial_fin] at h
      have hcij := congr_arg (fun P : K[X] ↦ P.coeff (j : ℕ)) hAi
      rw [Polynomial.coeff_zero, mahlerAuxPoly, coeff_sum_monomial_fin] at hcij; exact hcij
    · simp only [PA, map_sum, Polynomial.aeval_monomial, ← hE0, E]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [PowerSeries.algebraMap_apply']; simp; rfl
  have hex_M : ∃ n : ℕ, PowerSeries.coeff n E ≠ 0 := by
    by_contra! hall; exact hE_ne (PowerSeries.ext hall)
  refine ⟨c, Nat.find hex_M, hc_int, ?_, Nat.find_spec hex_M,
    fun n hn ↦ Decidable.byContradiction (Nat.find_min hex_M hn)⟩
  by_contra hlt_M; exact Nat.find_spec hex_M (hE_vanish _ (by omega))

private lemma exists_tail_bound_of_aux_series {d p M : ℕ} (hd : 2 ≤ d) (A : Fin (p + 1) → ℝ[X])
    {α : ℝ} (hα_pos : 0 < |α|) (hlt : |α| < 1)
    (hM_zero : ∀ n < M, PowerSeries.coeff n
      (∑ i : Fin (p + 1), (A i : ℝ⟦X⟧) * PowerSeries.mahlerFredholm ℝ d ^ (i : ℕ)) = 0) :
    let ER : ℝ⟦X⟧ := ∑ i : Fin (p + 1), (A i : ℝ⟦X⟧) * PowerSeries.mahlerFredholm ℝ d ^ (i : ℕ)
    ∃ Ctail : ℝ, 0 ≤ Ctail ∧ ∀ {x : ℝ}, |x| ≤ |α| → |x| < 1 →
      |(∑ i : Fin (p + 1), (A i).eval x * mahlerFredholmSeries d x ^ (i : ℕ)) -
        PowerSeries.coeff M ER * x ^ M| ≤ Ctail * |x| ^ (M + 1) := by
  intro ER
  obtain ⟨hsum_α, _⟩ := summable_and_tsum_aux_series hd A hlt
  have hsum_shift : Summable (fun j : ℕ ↦
      |PowerSeries.coeff (M + 1 + j) ER| * |α| ^ (M + 1 + j)) :=
    ((summable_nat_add_iff (M + 1)).mpr hsum_α).congr fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, add_comm j (M + 1)]
  let Stail : ℝ := ∑' j : ℕ, |PowerSeries.coeff (M + 1 + j) ER| * |α| ^ (M + 1 + j)
  refine ⟨Stail / |α| ^ (M + 1),
    div_nonneg (tsum_nonneg fun _ ↦ by positivity) (pow_pos hα_pos _).le, fun {x} hx_le hx_lt1 ↦ ?_⟩
  obtain ⟨hsum_x, htsum_x⟩ := summable_and_tsum_aux_series hd A hx_lt1
  have hsplit := (hsum_x.of_norm).sum_add_tsum_nat_add (M + 1)
  have hinit : ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff n ER * x ^ n =
      PowerSeries.coeff M ER * x ^ M := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun n hn ↦ by
      rw [hM_zero n (Finset.mem_range.mp hn), zero_mul], zero_add]
  rw [← htsum_x, show (∑' n : ℕ, PowerSeries.coeff n ER * x ^ n) - PowerSeries.coeff M ER * x ^ M =
      ∑' j : ℕ, PowerSeries.coeff (j + (M + 1)) ER * x ^ (j + (M + 1)) by
    rw [← hsplit, hinit, add_sub_cancel_left]]
  have hsum_j := (summable_nat_add_iff (M + 1)).mpr hsum_x
  let ratio : ℝ := |x| ^ (M + 1) / |α| ^ (M + 1)
  have hnorm_le : |∑' j : ℕ, PowerSeries.coeff (j + (M + 1)) ER * x ^ (j + (M + 1))| ≤
      ∑' j : ℕ, ‖PowerSeries.coeff (j + (M + 1)) ER * x ^ (j + (M + 1))‖ := by
    rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsum_j
  refine hnorm_le.trans <| (hsum_j.tsum_le_tsum (fun j ↦ ?_) (hsum_shift.mul_left ratio)).trans_eq
      (by rw [tsum_mul_left]; dsimp [ratio]; ring)
  dsimp [ratio]; rw [abs_mul, abs_pow, add_comm j (M + 1), pow_add |x| (M + 1) j,
    pow_add |α| (M + 1) j, show |x| ^ (M + 1) / |α| ^ (M + 1) *
      (|PowerSeries.coeff (M + 1 + j) ER| * (|α| ^ (M + 1) * |α| ^ j)) =
      (|PowerSeries.coeff (M + 1 + j) ER| * |x| ^ (M + 1)) * |α| ^ j by field_simp [hα_pos.ne'],
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le j) (by positivity)

private lemma isIntegral_and_embedding_bound_wk {K : Type*} [Field K] [NumberField K] {d p q : ℕ}
    (hd : 2 ≤ d) {αK ωK : K} (hqα : IsIntegral ℤ ((q : K) * αK))
    (hqω : IsIntegral ℤ ((q : K) * ωK)) {H : ℝ} (hH_two : 2 ≤ H) (hq_le_H : (q : ℝ) ≤ H)
    (hφα : ∀ φ : K →+* ℂ, ‖φ αK‖ ≤ H) (hφω : ∀ φ : K →+* ℂ, ‖φ ωK‖ ≤ H)
    {c : Fin (p + 1) × Fin (p + 1) → K} (hc_int : ∀ ij, IsIntegral ℤ (c ij)) :
    let CA : ℝ := 1 + ∑ φ : K →+* ℂ, ∑ ij : Fin (p + 1) × Fin (p + 1), ‖φ (c ij)‖
    let wk : ℕ → K := fun k ↦ (q : K) ^ (2 * p * d ^ k) * mahlerAuxEval d c αK ωK k
    (∀ k : ℕ, IsIntegral ℤ (wk k)) ∧
      ∀ (k : ℕ) (φ : K →+* ℂ), ‖φ (wk k)‖ ≤ CA * ((2 : ℝ) ^ p * H ^ (4 * p)) ^ (d ^ k) := by
  intro CA wk
  have hH_one : 1 ≤ H := by linarith
  have hq_z : IsIntegral ℤ (q : K) := by simpa using (isIntegral_algebraMap (A := K) (x := (q : ℤ)))
  let ωk : ℕ → K := fun k ↦ ωK - ∑ r ∈ Finset.range k, αK ^ (d ^ r)
  refine ⟨fun k ↦ ?_, fun k φ ↦ ?_⟩
  · have hωk_int : IsIntegral ℤ ((q : K) ^ (d ^ k) * ωk k) := by
      dsimp [ωk]; rw [mul_sub, Finset.mul_sum]; exact IsIntegral.sub
        (pow_one ωK ▸ isIntegral_pow_mul_pow hq_z hqω (Nat.one_le_pow k d (by omega)))
        (IsIntegral.sum _ fun r hr ↦ isIntegral_pow_mul_pow hq_z hqα
          (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hr).le))
    dsimp [wk, mahlerAuxEval]; rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun i _ ↦ ?_
    rw [show (q : K) ^ (2 * p * d ^ k) * ((mahlerAuxPoly c i).eval (αK ^ (d ^ k)) * ωk k ^ i.1) =
        ((q : K) ^ (p * d ^ k) * (mahlerAuxPoly c i).eval (αK ^ (d ^ k))) *
          (((q : K) ^ (d ^ k)) ^ p * ωk k ^ i.1) by
      rw [← pow_mul, show 2 * p * d ^ k = p * d ^ k + d ^ k * p by ring, pow_add]; ring]
    refine IsIntegral.mul ?_ (isIntegral_pow_mul_pow (hq_z.pow _) hωk_int (Nat.le_of_lt_succ i.2))
    dsimp [mahlerAuxPoly]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom]
    rw [Finset.mul_sum]
    refine IsIntegral.sum _ fun j _ ↦ ?_
    rw [Polynomial.eval_monomial, ← pow_mul, mul_left_comm]
    exact (hc_int (i, j)).mul (isIntegral_pow_mul_pow hq_z hqα
      (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.2)))
  · have hωk_le : ‖φ (ωk k)‖ ≤ (2 * H) ^ (d ^ k) := by
      have hω_le : ‖φ ωK‖ ≤ H ^ (d ^ k) :=
        (hφω φ).trans (le_self_pow₀ hH_one (pow_ne_zero k (by omega)))
      have hsum_le : ∑ r ∈ Finset.range k, ‖φ αK‖ ^ (d ^ r) ≤ (k : ℝ) * H ^ (d ^ k) :=
        (Finset.sum_le_sum fun r hr ↦ (pow_le_pow_left₀ (norm_nonneg _) (hφα φ) _).trans
          (pow_le_pow_right₀ hH_one
            (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hr).le))).trans_eq (by simp)
      have hk_two : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (d ^ k) := by
        exact_mod_cast (add_one_le_pow_of_two_le hd k).trans (Nat.lt_two_pow_self (n := d ^ k)).le
      have htri : ‖φ (ωk k)‖ ≤ ‖φ ωK‖ + ∑ r ∈ Finset.range k, ‖φ αK‖ ^ (d ^ r) := by
        rw [show φ (ωk k) = φ ωK - ∑ r ∈ Finset.range k, (φ αK) ^ (d ^ r) by
          simp [ωk, map_sub, map_sum, map_pow]]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl
          (by simpa only [norm_pow] using norm_sum_le (Finset.range k) fun r ↦ (φ αK) ^ (d ^ r)))
      exact (by linarith : ‖φ (ωk k)‖ ≤ (k + 1 : ℝ) * H ^ (d ^ k)).trans
        ((mul_le_mul_of_nonneg_right hk_two (by positivity)).trans_eq (mul_pow 2 H (d ^ k)).symm)
    have hAi_le : ∀ i : Fin (p + 1), ‖φ ((mahlerAuxPoly c i).eval (αK ^ (d ^ k)))‖ ≤
        (∑ j : Fin (p + 1), ‖φ (c (i, j))‖) * H ^ (p * d ^ k) := fun i ↦ by
      rw [show φ ((mahlerAuxPoly c i).eval (αK ^ (d ^ k))) =
          ∑ j : Fin (p + 1), φ (c (i, j)) * (φ αK) ^ ((j : ℕ) * d ^ k) by
        dsimp [mahlerAuxPoly]
        rw [← Polynomial.coe_evalRingHom, map_sum, map_sum]
        simp only [Polynomial.coe_evalRingHom]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Polynomial.eval_monomial, map_mul, map_pow, map_pow, ← pow_mul, mul_comm (d ^ k)],
        Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hφα φ) _).trans
        (pow_le_pow_right₀ hH_one (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.2)))) (norm_nonneg _)
    have hzk_le : ‖φ (mahlerAuxEval d c αK ωK k)‖ ≤ CA * ((2 : ℝ) ^ p * H ^ (2 * p)) ^ (d ^ k) := by
      have h1_2H : 1 ≤ (2 * H) ^ (d ^ k) := one_le_pow₀ (by linarith)
      have h1 : ‖φ (mahlerAuxEval d c αK ωK k)‖ ≤ ∑ i : Fin (p + 1),
          ((∑ j : Fin (p + 1), ‖φ (c (i, j))‖) * H ^ (p * d ^ k)) * ((2 * H) ^ (d ^ k)) ^ p := by
        rw [show φ (mahlerAuxEval d c αK ωK k) = ∑ i : Fin (p + 1),
            φ ((mahlerAuxPoly c i).eval (αK ^ (d ^ k))) * (φ (ωk k)) ^ i.1 by
          simp [mahlerAuxEval, ωk, map_sum, map_mul, map_pow]]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_mul (hAi_le i) ((pow_le_pow_left₀ (norm_nonneg _) hωk_le _).trans
          (pow_le_pow_right₀ h1_2H (Nat.le_of_lt_succ i.2))) (by positivity) (by positivity)
      have h2 : ∑ i : Fin (p + 1), ((∑ j : Fin (p + 1), ‖φ (c (i, j))‖) * H ^ (p * d ^ k)) *
            ((2 * H) ^ (d ^ k)) ^ p =
          (∑ ij : Fin (p + 1) × Fin (p + 1), ‖φ (c ij)‖) *
            ((2 : ℝ) ^ p * H ^ (2 * p)) ^ (d ^ k) := by
        rw [Fintype.sum_prod_type]; simp only [mul_assoc, ← Finset.sum_mul]; congr 1
        simp only [mul_pow, ← pow_mul]; ring
      have hle := Finset.single_le_sum
        (f := fun ψ : K →+* ℂ ↦ ∑ ij : Fin (p + 1) × Fin (p + 1), ‖ψ (c ij)‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ φ)
      exact (h1.trans_eq h2).trans
        (mul_le_mul_of_nonneg_right (by dsimp [CA]; linarith) (by positivity))
    have hq_pow : ‖φ ((q : K) ^ (2 * p * d ^ k))‖ ≤ (H ^ (2 * p)) ^ (d ^ k) := by
      rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast, ← pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_H _
    dsimp [wk]; rw [map_mul, norm_mul]
    exact (mul_le_mul hq_pow hzk_le (norm_nonneg _) (by positivity)).trans_eq
      (by rw [mul_left_comm, ← mul_pow]; ring)

private lemma prod_embeddings_wk_upper {K : Type*} [Field K] [NumberField K] (ι : K →+* ℝ)
    {d p q M k : ℕ} (hd : 2 ≤ d) (hp_pos : 1 ≤ p) (hM_ge : (p + 1) * p ≤ M)
    {α H CA bM : ℝ} (hα_pos : 0 < |α|) (hlt : |α| < 1) (hH_one : 1 ≤ H) (hq_le_H : (q : ℝ) ≤ H)
    (hCA_nonneg : 0 ≤ CA)
    (hp_small : (2 : ℝ) ^ Module.finrank ℚ K * H ^ (4 * Module.finrank ℚ K) * |α| ^ (p + 1) ≤
      1 / 2)
    {zk : K} (hzk_upper : |ι zk| ≤ 2 * |bM| * |α| ^ (M * d ^ k))
    (hφ_le : ∀ φ : K →+* ℂ,
      ‖φ ((q : K) ^ (2 * p * d ^ k) * zk)‖ ≤ CA * ((2 : ℝ) ^ p * H ^ (4 * p)) ^ (d ^ k)) :
    ∏ φ : K →+* ℂ, ‖φ ((q : K) ^ (2 * p * d ^ k) * zk)‖ ≤
      (2 * |bM| * CA ^ (Module.finrank ℚ K - 1)) * (1 / 2 : ℝ) ^ k := by
  classical
  let m : ℕ := Module.finrank ℚ K
  have hm_pos : 1 ≤ m := Module.finrank_pos
  let φ₀ : K →+* ℂ := Complex.ofRealHom.comp ι
  let wk : K := (q : K) ^ (2 * p * d ^ k) * zk
  have hφ₀_wk : ‖φ₀ wk‖ ≤ 2 * |bM| * H ^ (2 * p * d ^ k) * |α| ^ (p * (p + 1) * d ^ k) := by
    have hnorm0 : ‖φ₀ wk‖ = (q : ℝ) ^ (2 * p * d ^ k) * |ι zk| := by
      change ‖Complex.ofRealHom (ι ((q : K) ^ (2 * p * d ^ k) * zk))‖ = _
      rw [Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, map_mul, map_pow,
        map_natCast, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q) _)]
    have hq_le : (q : ℝ) ^ (2 * p * d ^ k) ≤ H ^ (2 * p * d ^ k) :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_H _
    have hα_le : |α| ^ (M * d ^ k) ≤ |α| ^ (p * (p + 1) * d ^ k) :=
      pow_le_pow_of_le_one hα_pos.le hlt.le (Nat.mul_le_mul_right _ (by linarith [hM_ge]))
    rw [hnorm0]; exact ((mul_le_mul hq_le hzk_upper (abs_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα_le (by positivity))
        (by positivity))).trans_eq (by ring)
  have hcard_erase : (Finset.univ.erase φ₀).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ φ₀), Finset.card_univ,
      Fintype.card_congr (RingHom.equivRatAlgHom K ℂ), AlgHom.card ℚ K ℂ]
  have herase_prod : ∏ φ ∈ Finset.univ.erase φ₀, ‖φ wk‖ ≤
      CA ^ (m - 1) * ((2 : ℝ) ^ (m - 1) * H ^ (4 * (m - 1))) ^ (p * d ^ k) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun φ _ ↦ hφ_le φ).trans_eq <| by
      rw [Finset.prod_const, hcard_erase]; simp only [mul_pow, ← pow_mul]; congr 1; ring_nf
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ φ₀)]
  have hbase_le : H ^ (2 * p * d ^ k) *
      ((2 : ℝ) ^ (m - 1) * H ^ (4 * (m - 1))) ^ (p * d ^ k) * |α| ^ (p * (p + 1) * d ^ k) ≤
      ((2 : ℝ) ^ m * H ^ (4 * m) * |α| ^ (p + 1)) ^ (p * d ^ k) := by
    have hH_exp : 2 * p * d ^ k + 4 * (m - 1) * (p * d ^ k) ≤ 4 * m * (p * d ^ k) := by
      have h24 : (2 + 4 * (m - 1)) * (p * d ^ k) ≤ (4 * m) * (p * d ^ k) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith [show 2 * p * d ^ k + 4 * (m - 1) * (p * d ^ k) =
        (2 + 4 * (m - 1)) * (p * d ^ k) by ring]
    rw [mul_pow, ← pow_mul, ← pow_mul, show H ^ (2 * p * d ^ k) *
        ((2 : ℝ) ^ ((m - 1) * (p * d ^ k)) * H ^ (4 * (m - 1) * (p * d ^ k))) *
        |α| ^ (p * (p + 1) * d ^ k) = (2 : ℝ) ^ ((m - 1) * (p * d ^ k)) *
        (H ^ (2 * p * d ^ k) * H ^ (4 * (m - 1) * (p * d ^ k))) *
        |α| ^ ((p + 1) * (p * d ^ k)) by ring,
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (Nat.sub_le m 1)))
      (pow_add H _ _ ▸ pow_le_pow_right₀ hH_one hH_exp) (by positivity) (by positivity))
      (by positivity)
  have hhalf_le : ((2 : ℝ) ^ m * H ^ (4 * m) * |α| ^ (p + 1)) ^ (p * d ^ k) ≤ (1 / 2 : ℝ) ^ k :=
    (pow_le_pow_left₀ (by positivity) hp_small _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((Nat.le_of_succ_le (add_one_le_pow_of_two_le hd k)).trans
          (Nat.le_mul_of_pos_left _ hp_pos)))
  let Ctot : ℝ := 2 * |bM| * CA ^ (m - 1)
  have hm := mul_le_mul hφ₀_wk herase_prod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (by positivity)
  exact (by dsimp [Ctot]; linarith : ‖φ₀ wk‖ * ∏ φ ∈ Finset.univ.erase φ₀, ‖φ wk‖ ≤
    Ctot * (H ^ (2 * p * d ^ k) * ((2 : ℝ) ^ (m - 1) * H ^ (4 * (m - 1))) ^ (p * d ^ k) *
      |α| ^ (p * (p + 1) * d ^ k))).trans
    ((mul_le_mul_of_nonneg_left hbase_le (by dsimp [Ctot]; positivity)).trans
      (mul_le_mul_of_nonneg_left hhalf_le (by dsimp [Ctot]; positivity)))

/-- **Mahler's 1929 transcendence theorem**: For every integer `d ≥ 2` and every nonzero algebraic
number `α : ℝ` with `|α| < 1`, `mahlerFredholmSeries d α` is transcendental over `ℚ`. -/
theorem transcendental_mahlerFredholmSeries {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : IsAlgebraic ℚ α)
    (hne : α ≠ 0) (hlt : |α| < 1) : Transcendental ℚ (mahlerFredholmSeries d α) := by
  classical
  intro hω_alg
  let ω : ℝ := mahlerFredholmSeries d α
  let K : IntermediateField ℚ ℝ := ℚ⟮α, ω⟯
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin_pair hα.isIntegral hω_alg.isIntegral
  have : NumberField K := {}
  let m : ℕ := Module.finrank ℚ K
  let ι : K →+* ℝ := K.val.toRingHom
  let αK : K := ⟨α, IntermediateField.subset_adjoin ℚ {α, ω} (by simp)⟩
  let ωK : K := ⟨ω, IntermediateField.subset_adjoin ℚ {α, ω} (by simp)⟩
  obtain ⟨q, hq_pos, hq_int⟩ := exists_pos_nat_mul_isIntegral ({αK, ωK} : Finset K)
  let H : ℝ := max (2 + q) (∑ φ : K →+* ℂ, (‖φ αK‖ + ‖φ ωK‖))
  have hH_two : 2 ≤ H :=
    (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)] : (2 : ℝ) ≤ 2 + q).trans (le_max_left _ _)
  have hq_le_H : (q : ℝ) ≤ H := (by linarith : (q : ℝ) ≤ 2 + q).trans (le_max_left _ _)
  have hsum_le_H : ∀ φ : K →+* ℂ, ‖φ αK‖ + ‖φ ωK‖ ≤ H := fun φ ↦
    (Finset.single_le_sum (f := fun ψ : K →+* ℂ ↦ ‖ψ αK‖ + ‖ψ ωK‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ φ)).trans (le_max_right _ _)
  have hα_pos : 0 < |α| := abs_pos.mpr hne
  obtain ⟨p₀, hp₀⟩ := Metric.tendsto_atTop.mp (show Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ m * H ^ (4 * m) * |α| ^ (n + 2)) atTop (𝓝 0) by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hlt).comp
      (tendsto_add_atTop_nat 2)).const_mul ((2 : ℝ) ^ m * H ^ (4 * m))) (1 / 2) (by norm_num)
  let p : ℕ := p₀ + 1
  have hp_pos : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le p₀)
  have hp_small : (2 : ℝ) ^ m * H ^ (4 * m) * |α| ^ (p + 1) ≤ 1 / 2 := by
    have hdist := (hp₀ p₀ le_rfl).le
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hdist
  obtain ⟨c, M, hc_int, hM_ge, hM_ne, hM_lt_zero⟩ :=
    exists_mahler_aux_polynomials (K := K) hd hp_pos
  let E : K⟦X⟧ := ∑ i : Fin (p + 1),
    (mahlerAuxPoly c i : K⟦X⟧) * PowerSeries.mahlerFredholm K d ^ (i : ℕ)
  let ER : ℝ⟦X⟧ := ∑ i : Fin (p + 1),
    (((mahlerAuxPoly c i).map ι : ℝ[X]) : ℝ⟦X⟧) * PowerSeries.mahlerFredholm ℝ d ^ (i : ℕ)
  have hER_map : E.map ι = ER := by simp [ER, E, Polynomial.polynomial_map_coe]
  let bM : ℝ := PowerSeries.coeff M ER
  have hbM_ne : bM ≠ 0 := by
    rw [show bM = ι (PowerSeries.coeff M E) by
      change PowerSeries.coeff M ER = _; rw [← hER_map, PowerSeries.coeff_map]]
    exact mt (map_eq_zero_iff ι ι.injective).mp hM_ne
  obtain ⟨Ctail, hCtail_nonneg, htail_bound⟩ :=
    exists_tail_bound_of_aux_series (M := M) hd (fun i ↦ (mahlerAuxPoly c i).map ι) hα_pos hlt
      fun n hn ↦ by
        change PowerSeries.coeff n ER = 0
        rw [← hER_map, PowerSeries.coeff_map, hM_lt_zero n hn, map_zero]
  let CA : ℝ := 1 + ∑ φ : K →+* ℂ, ∑ ij : Fin (p + 1) × Fin (p + 1), ‖φ (c ij)‖
  have hCA_nonneg : 0 ≤ CA := add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let zk : ℕ → K := mahlerAuxEval d c αK ωK
  obtain ⟨hwk_int, hφ_wk_le⟩ := isIntegral_and_embedding_bound_wk hd (hq_int αK (by simp))
    (hq_int ωK (by simp)) hH_two hq_le_H (fun φ ↦ by linarith [hsum_le_H φ, norm_nonneg (φ ωK)])
    (fun φ ↦ by linarith [hsum_le_H φ, norm_nonneg (φ αK)]) hc_int
  let Ctot : ℝ := 2 * |bM| * CA ^ (m - 1)
  obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp (show Tendsto
      (fun k : ℕ ↦ Ctot * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul Ctot) 1 zero_lt_one
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp (show Tendsto
      (fun k : ℕ ↦ Ctail * |α| ^ (d ^ k)) atTop (𝓝 0) by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hlt).comp
      (Filter.tendsto_atTop_mono (fun k ↦ Nat.le_of_succ_le (add_one_le_pow_of_two_le hd k))
        tendsto_natCast_atTop_atTop)).const_mul Ctail) (|bM| / 2) (half_pos (abs_pos.mpr hbM_ne))
  let k : ℕ := max k₁ k₂
  have hk_small1 : Ctot * (1 / 2 : ℝ) ^ k < 1 := by
    have h := hk₁ k (le_max_left k₁ k₂)
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (by dsimp [Ctot]; positivity)] at h
  have hk_small2 : Ctail * |α| ^ (d ^ k) ≤ |bM| / 2 := by
    have h := (hk₂ k (le_max_right k₁ k₂)).le
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at h
  let xk : ℝ := α ^ (d ^ k)
  have hxk_le_α : |xk| ≤ |α| := by
    rw [abs_pow]; exact pow_le_of_le_one hα_pos.le hlt.le (pow_ne_zero k (by omega))
  have hι_zk : ι (zk k) = ∑ i : Fin (p + 1),
      ((mahlerAuxPoly c i).map ι).eval xk * mahlerFredholmSeries d xk ^ (i : ℕ) := by
    have hι_ωk : ι (ωK - ∑ r ∈ Finset.range k, αK ^ (d ^ r)) = mahlerFredholmSeries d xk := by
      have hfe := mahlerFredholmSeries_eq_sum_range_add hd hlt k
      have hval : ι (ωK - ∑ r ∈ Finset.range k, αK ^ (d ^ r)) =
          ω - ∑ r ∈ Finset.range k, α ^ (d ^ r) := by simp [ι, ωK, αK]
      linarith
    simp only [zk, mahlerAuxEval, map_sum, map_mul, map_pow, ← hι_ωk]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show xk = ι (αK ^ (d ^ k)) by simp [xk, ι, αK], Polynomial.eval_map_apply]
  have hdiff := htail_bound hxk_le_α (hxk_le_α.trans_lt hlt); rw [← hι_zk] at hdiff
  have htail_half : Ctail * |xk| ^ (M + 1) ≤ (|bM| / 2) * |xk| ^ M := by
    calc Ctail * |xk| ^ (M + 1) = (Ctail * |α| ^ (d ^ k)) * |xk| ^ M := by
          rw [pow_succ, show |xk| = |α| ^ (d ^ k) by simp [xk, abs_pow]]; ring
      _ ≤ (|bM| / 2) * |xk| ^ M := mul_le_mul_of_nonneg_right hk_small2 (by positivity)
  have hzk_lower : (|bM| / 2) * |xk| ^ M ≤ |ι (zk k)| := by
    have h1 : |bM * xk ^ M| - |ι (zk k)| ≤ |ι (zk k) - bM * xk ^ M| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_pow] at h1; linarith [hdiff.trans htail_half]
  have hzk_upper : |ι (zk k)| ≤ 2 * |bM| * |α| ^ (M * d ^ k) := by
    have h1 := abs_sub_abs_le_abs_sub (ι (zk k)) (bM * xk ^ M); rw [abs_mul, abs_pow] at h1
    rw [← show |xk| ^ M = |α| ^ (M * d ^ k) by dsimp [xk]; rw [abs_pow, ← pow_mul, mul_comm]]
    linarith [hdiff.trans htail_half, mul_nonneg (abs_nonneg bM) (pow_nonneg (abs_nonneg xk) M)]
  have hwk_ne : (q : K) ^ (2 * p * d ^ k) * zk k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) fun h0 ↦ by
      have hpos : 0 < (|bM| / 2) * |xk| ^ M :=
        mul_pos (half_pos (abs_pos.mpr hbM_ne)) (pow_pos (abs_pos.mpr (pow_ne_zero _ hne)) M)
      rw [h0, map_zero, abs_zero] at hzk_lower; linarith
  linarith [one_le_prod_embeddings_of_isIntegral (hwk_int k) hwk_ne, prod_embeddings_wk_upper ι hd
    hp_pos hM_ge hα_pos hlt (by linarith) hq_le_H hCA_nonneg hp_small hzk_upper (hφ_wk_le k),
    hk_small1]

/-- **Kempner's corollary**: For all integers `d ≥ 2` and `b ≥ 2`, `mahlerFredholmSeries d (1 / b)`
is transcendental over `ℚ`. -/
theorem transcendental_mahlerFredholmSeries_inv_natCast {d b : ℕ} (hd : 2 ≤ d) (hb : 2 ≤ b) :
    Transcendental ℚ (mahlerFredholmSeries d (1 / (b : ℝ))) := by
  have hb_gt : (1 : ℝ) < b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := zero_lt_one.trans hb_gt
  have halg : IsAlgebraic ℚ (1 / (b : ℝ)) := by
    rw [show (1 / (b : ℝ)) = algebraMap ℚ ℝ (1 / (b : ℚ)) by simp]; exact isAlgebraic_algebraMap _
  refine transcendental_mahlerFredholmSeries hd halg (one_div_ne_zero hb_pos.ne') ?_
  rw [abs_of_pos (one_div_pos.mpr hb_pos)]; exact (div_lt_one hb_pos).mpr hb_gt

/-- Sharpness witness at `α = 0`: `mahlerFredholmSeries d 0 = 0` is algebraic over `ℚ`. -/
theorem not_transcendental_mahlerFredholmSeries_zero {d : ℕ} (hd : d ≠ 0) :
    ¬ Transcendental ℚ (mahlerFredholmSeries d 0) := by
  rw [mahlerFredholmSeries_zero hd]; exact fun h ↦ h isAlgebraic_zero

end MahlerTranscendence

end Real
