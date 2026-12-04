module

public import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.Annihilator
public import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.Basic
public import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.LaurentAlgebra

import PaperLib.Dynamics.SymbolicDynamics.PatternComplexity.DilationNonDivisibility
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring

/-!
# Binomial-Product Annihilator Decomposition over $\mathbb{Z}[X^{\pm 1}, Y^{\pm 1}]$

Self-contained proof, under standard Lean axioms, of the Kari–Szabados binomial-product
annihilator decomposition theorem for finitary planar integer configurations:

1. **Irreducible annihilator periodicity**: if a finitary planar configuration
   $c : \mathbb{Z}^2 \to \mathbb{Z}$ is annihilated by an irreducible Laurent polynomial
   $q \in \mathbb{Z}[X^{\pm 1}, Y^{\pm 1}]$, then $c$ is periodic. When $q$ is a line polynomial
   this follows from the collinear-annihilator theorem; otherwise Frobenius dilation produces a
   coprime rational annihilator pair $(q(X, Y), q(X^p, Y^p))$ via
   `PaperLib.SymbolicDynamics.not_dvd_dilateBivariateLaurent_of_irreducible_not_line`, and
   polynomial elimination over $\mathbb{Q}(Y)[X]$ yields a vertical collinear annihilator.
2. **Binomial-product annihilator decomposition**: inducting on a UFD prime factorization of a
   nonzero annihilator $f \in \mathbb{Z}[X^{\pm 1}, Y^{\pm 1}]$ yields a nonempty finite product
   $\prod_{k=1}^m (X^{i_k} Y^{j_k} - 1)$ with $(i_k, j_k) \ne (0, 0)$ that annihilates $c$.

## Main declarations

- `PaperLib.SymbolicDynamics.isPeriodicConfig_of_irreducible_mem_configAnnihilator_int`: every
  finitary planar integer configuration annihilated by an irreducible Laurent polynomial over
  $\mathbb{Z}$ is periodic.
- `PaperLib.SymbolicDynamics.exists_binomial_prod_mem_configAnnihilator`: every finitary planar
  integer configuration with a nonzero integer Laurent annihilator is annihilated by a nonempty
  finite product of nonzero-shift difference binomials $\prod_{k=1}^m (X^{v_k} - 1)$.
-/

public section

open scoped BigOperators

namespace PaperLib.SymbolicDynamics

/-! ### 1. Irreducibility Transfer $\mathbb{Z} \to \mathbb{Q}$ and Rational Coprime Annihilators -/

section IrreducibilityAndCoprimeRat

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private noncomputable def mapPolyXY {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial S) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)

private theorem polyXYToBivariateLaurent_mapPolyXY {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (F : Polynomial (Polynomial R)) :
    polyXYToBivariateLaurent S (mapPolyXY φ F) =
      mapBivariateLaurent φ (polyXYToBivariateLaurent R F) := by
  induction F using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [mapPolyXY, polyXYToBivariateLaurent_C_C, polyXYToBivariateLaurent_C_X,
        polyXYToBivariateLaurent_X, map_mul, map_pow]

private theorem exists_natCast_mul_of_dvd_coeff (P : Polynomial (Polynomial ℤ)) (d : ℕ)
    (hd : ∀ i j : ℕ, (d : ℤ) ∣ (P.coeff i).coeff j) :
    (d : Polynomial (Polynomial ℤ)) ∣ P := by
  classical
  let Q : Polynomial (Polynomial ℤ) :=
    ∑ i ∈ P.support, Polynomial.monomial i
      (∑ j ∈ (P.coeff i).support, Polynomial.monomial j ((P.coeff i).coeff j / (d : ℤ)))
  refine ⟨Q, ?_⟩
  ext i j
  rw [Polynomial.coeff_natCast_mul, Polynomial.coeff_natCast_mul]
  simp only [Q, coeff_finset_sum, Polynomial.coeff_monomial_apply]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, coeff_finset_sum, Polynomial.coeff_monomial_apply]
      by_cases hj : j ∈ (P.coeff i).support
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          exact (Int.mul_ediv_cancel' (hd i j)).symm
        · intro k _ hkj; simp [hkj]
        · intro hj'; exact absurd hj hj'
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.notMem_support_iff.mp hj]
        · intro k hk; simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]
    · intro k _ hki; simp [hki]
    · intro hi'; exact absurd hi hi'
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.notMem_support_iff.mp hi]
    · intro k hk; simp [show k ≠ i from fun h ↦ hi (h ▸ hk)]

private def IsIntPrimitiveXY (F : Polynomial (Polynomial ℤ)) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p : Polynomial (Polynomial ℤ)) ∣ F)

private theorem isIntPrimitiveXY_mul {A B : Polynomial (Polynomial ℤ)}
    (hA : IsIntPrimitiveXY A) (hB : IsIntPrimitiveXY B) :
    IsIntPrimitiveXY (A * B) := by
  intro p hp hdvd
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hmap0 : mapPolyXY φ (A * B) = 0 := by
    rcases hdvd with ⟨Q, hQ⟩
    have hp0 : (p : Polynomial (Polynomial (ZMod p))) = 0 := by
      have : (p : Polynomial (Polynomial (ZMod p))) = Polynomial.C (Polynomial.C (p : ZMod p)) := by
        simp
      rw [this, ZMod.natCast_self, map_zero, map_zero]
    rw [hQ, map_mul, map_natCast, hp0, zero_mul]
  rw [map_mul] at hmap0
  rcases mul_eq_zero.mp hmap0 with hA0 | hB0
  · apply hA p hp
    refine exists_natCast_mul_of_dvd_coeff A p fun i j ↦ ?_
    have h := congr_arg (fun P : Polynomial (Polynomial (ZMod p)) ↦ (P.coeff i).coeff j) hA0
    simp only [mapPolyXY, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      Polynomial.coeff_zero, φ, Int.coe_castRingHom] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
  · apply hB p hp
    refine exists_natCast_mul_of_dvd_coeff B p fun i j ↦ ?_
    have h := congr_arg (fun P : Polynomial (Polynomial (ZMod p)) ↦ (P.coeff i).coeff j) hB0
    simp only [mapPolyXY, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      Polynomial.coeff_zero, φ, Int.coe_castRingHom] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h

private theorem exists_int_primitive_of_rat_polyXY {P : Polynomial (Polynomial ℚ)} (hP : P ≠ 0) :
    ∃ (a b : ℕ) (P₀ : Polynomial (Polynomial ℤ)),
      0 < a ∧ 0 < b ∧ IsIntPrimitiveXY P₀ ∧
        (a : Polynomial (Polynomial ℚ)) * P =
          (b : Polynomial (Polynomial ℚ)) * mapPolyXY (Int.castRingHom ℚ) P₀ := by
  classical
  let D : ℕ := ∏ i ∈ P.support, ∏ j ∈ (P.coeff i).support, ((P.coeff i).coeff j).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ Rat.den_pos _
  have hden_dvd : ∀ i j : ℕ, ((P.coeff i).coeff j).den ∣ D := by
    intro i j
    by_cases hi : i ∈ P.support
    · by_cases hj : j ∈ (P.coeff i).support
      · exact dvd_trans
          (Finset.dvd_prod_of_mem (fun k ↦ ((P.coeff i).coeff k).den) hj)
          (Finset.dvd_prod_of_mem
            (fun i' ↦ ∏ k ∈ (P.coeff i').support, ((P.coeff i').coeff k).den) hi)
      · rw [Polynomial.notMem_support_iff.mp hj]
        simp
    · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero]
      simp
  let P₁ : Polynomial (Polynomial ℤ) :=
    ∑ i ∈ P.support, Polynomial.monomial i
      (∑ j ∈ (P.coeff i).support, Polynomial.monomial j
        (((P.coeff i).coeff j).num * ((D / ((P.coeff i).coeff j).den : ℕ) : ℤ)))
  have hDP : (D : Polynomial (Polynomial ℚ)) * P = mapPolyXY (Int.castRingHom ℚ) P₁ := by
    ext i j
    rw [Polynomial.coeff_natCast_mul, Polynomial.coeff_natCast_mul]
    simp only [mapPolyXY, Polynomial.coe_mapRingHom, Polynomial.coeff_map, P₁,
      coeff_finset_sum, Polynomial.coeff_monomial_apply, Int.coe_castRingHom]
    by_cases hi : i ∈ P.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, coeff_finset_sum, Polynomial.coeff_monomial_apply]
        by_cases hj : j ∈ (P.coeff i).support
        · rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]
            set r : ℚ := (P.coeff i).coeff j
            have hd : r.den * (D / r.den) = D := Nat.mul_div_cancel' (hden_dvd i j)
            have hr_eq : (r.den : ℚ) * r = (r.num : ℚ) := by
              rw [mul_comm, Rat.mul_den_eq_num]
            have h1 : (D : ℚ) * r = ((D / r.den : ℕ) : ℚ) * ((r.den : ℚ) * r) := by
              calc (D : ℚ) * r = ((r.den * (D / r.den) : ℕ) : ℚ) * r := by rw [hd]
                _ = ((D / r.den : ℕ) : ℚ) * ((r.den : ℚ) * r) := by
                    rw [Nat.cast_mul]; ring
            rw [h1, hr_eq, Int.cast_mul, Int.cast_natCast, mul_comm]
          · intro k _ hkj; simp [hkj]
          · intro hj'; exact absurd hj hj'
        · rw [Finset.sum_eq_zero]
          · simp [Polynomial.notMem_support_iff.mp hj]
          · intro k hk; simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]
      · intro k _ hki; simp [hki]
      · intro hi'; exact absurd hi hi'
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.notMem_support_iff.mp hi]
      · intro k hk; simp [show k ≠ i from fun h ↦ hi (h ▸ hk)]
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hDP
    have hD_ne : (D : Polynomial (Polynomial ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact hP ((mul_eq_zero.mp hDP).resolve_left hD_ne)
  let g : ℕ :=
    P₁.support.gcd fun i ↦ (P₁.coeff i).support.gcd fun j ↦ ((P₁.coeff i).coeff j).natAbs
  have hg_pos : 0 < g := by
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP₁_ne
    have hPi : P₁.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hPi
    have hPij : (P₁.coeff i).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    have hdvd : g ∣ ((P₁.coeff i).coeff j).natAbs :=
      dvd_trans (Finset.gcd_dvd hi) (Finset.gcd_dvd hj)
    exact Nat.pos_of_ne_zero fun hg0 ↦
      Int.natAbs_ne_zero.mpr hPij (zero_dvd_iff.mp (hg0 ▸ hdvd))
  have hg_dvd : ∀ i j : ℕ, (g : ℤ) ∣ (P₁.coeff i).coeff j := by
    intro i j
    by_cases hi : i ∈ P₁.support
    · by_cases hj : j ∈ (P₁.coeff i).support
      · have hdvd : g ∣ ((P₁.coeff i).coeff j).natAbs :=
          dvd_trans (Finset.gcd_dvd hi) (Finset.gcd_dvd hj)
        exact Int.ofNat_dvd_left.mpr hdvd
      · rw [Polynomial.notMem_support_iff.mp hj]; exact dvd_zero _
    · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero]; exact dvd_zero _
  obtain ⟨P₀, hP₁_eq⟩ := exists_natCast_mul_of_dvd_coeff P₁ g hg_dvd
  have hP₀_prim : IsIntPrimitiveXY P₀ := by
    intro p hp hdvd
    rcases hdvd with ⟨Q, hQ⟩
    have hpg_dvd : ∀ i ∈ P₁.support, ∀ j ∈ (P₁.coeff i).support,
        p * g ∣ ((P₁.coeff i).coeff j).natAbs := by
      intro i _ j _
      have hij : (P₁.coeff i).coeff j = (g : ℤ) * ((p : ℤ) * (Q.coeff i).coeff j) := by
        have h1 := congr_arg (fun T : Polynomial (Polynomial ℤ) ↦ (T.coeff i).coeff j) hP₁_eq
        have h2 := congr_arg (fun T : Polynomial (Polynomial ℤ) ↦ (T.coeff i).coeff j) hQ
        simp only [Polynomial.coeff_natCast_mul] at h1 h2
        rw [h1, h2]
      rw [hij, ← mul_assoc, mul_comm (g : ℤ) (p : ℤ), Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_natCast, Int.natAbs_natCast]
      exact dvd_mul_right _ _
    have hpg_dvd_g : p * g ∣ g :=
      Finset.dvd_gcd fun i hi ↦ Finset.dvd_gcd fun j hj ↦ hpg_dvd i hi j hj
    have hle : p * g ≤ g := Nat.le_of_dvd hg_pos hpg_dvd_g
    have hlt : g < p * g := lt_mul_of_one_lt_left hg_pos hp.one_lt
    omega
  refine ⟨D, g, P₀, hD_pos, hg_pos, hP₀_prim, ?_⟩
  rw [hDP, hP₁_eq, map_mul, map_natCast]

private theorem irreducible_polyXY_rat_of_int {F : Polynomial (Polynomial ℤ)}
    (hF_irr : Irreducible F) (hF_prim : IsIntPrimitiveXY F) :
    Irreducible (mapPolyXY (Int.castRingHom ℚ) F) := by
  have hF_ne : F ≠ 0 := hF_irr.ne_zero
  have hmap_inj : Function.Injective (mapPolyXY (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ Int.cast_injective)
  have hnot_unit : ¬ IsUnit (mapPolyXY (Int.castRingHom ℚ) F) := by
    intro hu
    have hdeg0 : (mapPolyXY (Int.castRingHom ℚ) F).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    have hF_deg0 : F.natDegree = 0 := by
      rwa [mapPolyXY, Polynomial.coe_mapRingHom,
        Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ Int.cast_injective)]
        at hdeg0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hF_deg0] at hu hF_irr hF_prim
    have hc_unit : IsUnit ((F.coeff 0).map (Int.castRingHom ℚ)) := by
      have h1 : (mapPolyXY (Int.castRingHom ℚ) (Polynomial.C (F.coeff 0))) =
          Polynomial.C ((F.coeff 0).map (Int.castRingHom ℚ)) := by
        simp [mapPolyXY]
      rw [h1] at hu
      exact Polynomial.isUnit_C.mp hu
    have hc_deg0 : (F.coeff 0).natDegree = 0 := by
      have h2 := Polynomial.natDegree_eq_zero_of_isUnit hc_unit
      rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h2
    set c : ℤ := (F.coeff 0).coeff 0
    have hF_eq_c : Polynomial.C (F.coeff 0) = Polynomial.C (Polynomial.C c) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg0]
    rw [hF_eq_c] at hF_irr hF_prim
    by_cases hcn : c.natAbs = 1
    · have hcu : IsUnit c := Int.isUnit_iff_natAbs_eq.mpr hcn
      exact hF_irr.not_isUnit ((hcu.map Polynomial.C).map Polynomial.C)
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcn
      apply hF_prim p hp
      have hpz : (p : ℤ) ∣ c := Int.ofNat_dvd_left.mpr hpdvd
      rcases hpz with ⟨k, hk⟩
      refine ⟨Polynomial.C (Polynomial.C k), ?_⟩
      rw [hk, map_mul, map_mul, map_natCast, map_natCast]
  refine ⟨hnot_unit, fun A B hAB ↦ ?_⟩
  have hA0 : A ≠ 0 := fun h ↦ hF_ne (hmap_inj (by rw [hAB, h, zero_mul, map_zero]))
  have hB0 : B ≠ 0 := fun h ↦ hF_ne (hmap_inj (by rw [hAB, h, mul_zero, map_zero]))
  obtain ⟨a₁, b₁, A₀, ha₁, hb₁, hA₀_prim, hA_eq⟩ := exists_int_primitive_of_rat_polyXY hA0
  obtain ⟨a₂, b₂, B₀, ha₂, hb₂, hB₀_prim, hB_eq⟩ := exists_int_primitive_of_rat_polyXY hB0
  have hmul_eq : ((a₁ * a₂ : ℕ) : Polynomial (Polynomial ℤ)) * F =
      ((b₁ * b₂ : ℕ) : Polynomial (Polynomial ℤ)) * (A₀ * B₀) := by
    apply hmap_inj
    simp only [map_mul, map_natCast, Nat.cast_mul, hAB]
    calc (a₁ : Polynomial (Polynomial ℚ)) * (a₂ : Polynomial (Polynomial ℚ)) * (A * B)
        = ((a₁ : Polynomial (Polynomial ℚ)) * A) * ((a₂ : Polynomial (Polynomial ℚ)) * B) := by
          ring
      _ = ((b₁ : Polynomial (Polynomial ℚ)) * mapPolyXY (Int.castRingHom ℚ) A₀) *
            ((b₂ : Polynomial (Polynomial ℚ)) * mapPolyXY (Int.castRingHom ℚ) B₀) := by
          rw [hA_eq, hB_eq]
      _ = (b₁ : Polynomial (Polynomial ℚ)) * (b₂ : Polynomial (Polynomial ℚ)) *
            (mapPolyXY (Int.castRingHom ℚ) A₀ * mapPolyXY (Int.castRingHom ℚ) B₀) := by ring
  set d := Nat.gcd (a₁ * a₂) (b₁ * b₂)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha₁ ha₂)
  set m := a₁ * a₂ / d
  set n := b₁ * b₂ / d
  have hcop : Nat.Coprime m n := Nat.coprime_div_gcd_div_gcd hd_pos
  have hmn_eq : (m : Polynomial (Polynomial ℤ)) * F =
      (n : Polynomial (Polynomial ℤ)) * (A₀ * B₀) := by
    have hd_ne : (d : Polynomial (Polynomial ℤ)) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    apply mul_left_cancel₀ hd_ne
    have hm' : d * m = a₁ * a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hn' : d * n = b₁ * b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    calc (d : Polynomial (Polynomial ℤ)) * ((m : Polynomial (Polynomial ℤ)) * F)
        = ((d * m : ℕ) : Polynomial (Polynomial ℤ)) * F := by rw [Nat.cast_mul, mul_assoc]
      _ = ((d * n : ℕ) : Polynomial (Polynomial ℤ)) * (A₀ * B₀) := by rw [hm', hn', hmul_eq]
      _ = (d : Polynomial (Polynomial ℤ)) * ((n : Polynomial (Polynomial ℤ)) * (A₀ * B₀)) := by
          rw [Nat.cast_mul, mul_assoc]
  have hm1 : m = 1 := by
    by_contra hm_ne1
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_ne1
    have hpn : ¬ p ∣ n := fun hpn ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hpn)
    have hp_dvd_prod : (p : Polynomial (Polynomial ℤ)) ∣ A₀ * B₀ := by
      have : Fact p.Prime := ⟨hp⟩
      let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
      have hmap0 : mapPolyXY φ ((n : Polynomial (Polynomial ℤ)) * (A₀ * B₀)) = 0 := by
        have hm0 : (m : Polynomial (Polynomial (ZMod p))) = 0 := by
          have : (m : Polynomial (Polynomial (ZMod p))) =
              Polynomial.C (Polynomial.C (m : ZMod p)) := by simp
          rw [this, (ZMod.natCast_eq_zero_iff m p).mpr hpm, map_zero, map_zero]
        rw [← hmn_eq, map_mul, map_natCast, hm0, zero_mul]
      rw [map_mul, map_natCast] at hmap0
      have hn0 : (n : Polynomial (Polynomial (ZMod p))) ≠ 0 := by
        intro h0
        have hC : (n : Polynomial (Polynomial (ZMod p))) =
            Polynomial.C (Polynomial.C (n : ZMod p)) := by simp
        rw [hC] at h0
        have hc := congr_arg (fun P : Polynomial (Polynomial (ZMod p)) ↦ (P.coeff 0).coeff 0) h0
        simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at hc
        exact hpn ((ZMod.natCast_eq_zero_iff n p).mp hc)
      have hAB0 : mapPolyXY φ (A₀ * B₀) = 0 := (mul_eq_zero.mp hmap0).resolve_left hn0
      refine exists_natCast_mul_of_dvd_coeff (A₀ * B₀) p fun i j ↦ ?_
      have h := congr_arg (fun P : Polynomial (Polynomial (ZMod p)) ↦ (P.coeff i).coeff j) hAB0
      simp only [mapPolyXY, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        Polynomial.coeff_zero, φ, Int.coe_castRingHom] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    exact isIntPrimitiveXY_mul hA₀_prim hB₀_prim p hp hp_dvd_prod
  have hn1 : n = 1 := by
    by_contra hn_ne1
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn_ne1
    rcases hpn with ⟨r, hr⟩
    rw [hm1, hr, Nat.cast_one, one_mul, Nat.cast_mul, mul_assoc] at hmn_eq
    exact hF_prim p hp ⟨(r : Polynomial (Polynomial ℤ)) * (A₀ * B₀), hmn_eq⟩
  rw [hm1, hn1, Nat.cast_one, one_mul, one_mul] at hmn_eq
  rcases hF_irr.isUnit_or_isUnit hmn_eq with hA₀u | hB₀u
  · left
    have hmapu : IsUnit (mapPolyXY (Int.castRingHom ℚ) A₀) := hA₀u.map _
    have hbu : IsUnit (b₁ : Polynomial (Polynomial ℚ)) := by
      have hne : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁.ne'
      exact ((IsUnit.mk0 (b₁ : ℚ) hne).map Polynomial.C).map Polynomial.C
    have hprod_u : IsUnit ((a₁ : Polynomial (Polynomial ℚ)) * A) := hA_eq ▸ hbu.mul hmapu
    exact isUnit_of_mul_isUnit_right hprod_u
  · right
    have hmapu : IsUnit (mapPolyXY (Int.castRingHom ℚ) B₀) := hB₀u.map _
    have hbu : IsUnit (b₂ : Polynomial (Polynomial ℚ)) := by
      have hne : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂.ne'
      exact ((IsUnit.mk0 (b₂ : ℚ) hne).map Polynomial.C).map Polynomial.C
    have hprod_u : IsUnit ((a₂ : Polynomial (Polynomial ℚ)) * B) := hB_eq ▸ hbu.mul hmapu
    exact isUnit_of_mul_isUnit_right hprod_u

private theorem irreducible_mapBivariateLaurent_rat_of_irreducible_int
    {q : BivariateLaurent ℤ} (hq_irr : Irreducible q) (hcard : 2 ≤ q.coeff.support.card) :
    Irreducible (mapBivariateLaurent (Int.castRingHom ℚ) q) := by
  obtain ⟨m, F, _, hF_eq, hXF, hYF⟩ :=
    exists_polyXY_mul_bivUnitMonomial_of_ne_zero hq_irr.ne_zero
  have hF_laurent_irr : Irreducible (polyXYToBivariateLaurent ℤ F) := by
    rw [hF_eq]
    exact (associated_unit_mul_left q _ (isUnit_bivUnitMonomial ℤ m)).irreducible_iff.mpr hq_irr
  have hunit_poly_of_laurent : ∀ A B : Polynomial (Polynomial ℤ),
      F = A * B → IsUnit (polyXYToBivariateLaurent ℤ A) → IsUnit A := by
    intro A B hAB hAu
    rcases isUnit_bivariateLaurent_iff.mp hAu with ⟨pos, ua, hA_eq⟩
    have hpos1 : pos.1 = 0 := by
      by_contra h1
      apply hXF
      have hXA : Polynomial.X ∣ A := by
        rw [Polynomial.X_dvd_iff]
        ext j
        have hc := coeff_polyXYToBivariateLaurent_nat ℤ A 0 j
        rw [Nat.cast_zero, hA_eq, coeff_bivMonomial] at hc
        have hne : pos ≠ (0, (j : ℤ)) := fun h ↦ h1 (congr_arg Prod.fst h)
        simpa [hne] using hc.symm
      exact dvd_trans hXA ⟨B, hAB⟩
    have hpos2 : pos.2 = 0 := by
      by_contra h2
      apply hYF
      have hYA : Polynomial.C Polynomial.X ∣ A := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro i
        rw [Polynomial.X_dvd_iff]
        have hc := coeff_polyXYToBivariateLaurent_nat ℤ A i 0
        rw [Nat.cast_zero, hA_eq, coeff_bivMonomial] at hc
        have hne : pos ≠ ((i : ℤ), 0) := fun h ↦ h2 (congr_arg Prod.snd h)
        simpa [hne] using hc.symm
      exact dvd_trans hYA ⟨B, hAB⟩
    have hA_const : A = Polynomial.C (Polynomial.C (ua : ℤ)) := by
      have hpos0 : pos = (0, 0) := Prod.ext hpos1 hpos2
      apply polyXYToBivariateLaurent_injective ℤ
      rw [hA_eq, hpos0, polyXYToBivariateLaurent_C_C]
    rw [hA_const]
    exact (ua.isUnit.map Polynomial.C).map Polynomial.C
  have hF_irr : Irreducible F := by
    refine ⟨fun hu ↦ hF_laurent_irr.not_isUnit (hu.map (polyXYToBivariateLaurent ℤ)),
      fun A B hAB ↦ ?_⟩
    have hmap : polyXYToBivariateLaurent ℤ F =
        polyXYToBivariateLaurent ℤ A * polyXYToBivariateLaurent ℤ B := by
      rw [hAB, map_mul]
    rcases hF_laurent_irr.isUnit_or_isUnit hmap with hAu | hBu
    · exact Or.inl (hunit_poly_of_laurent A B hAB hAu)
    · exact Or.inr (hunit_poly_of_laurent B A (by rw [hAB, mul_comm]) hBu)
  have hsupp_F_eq : (polyXYToBivariateLaurent ℤ F).coeff.support.card = q.coeff.support.card := by
    rw [hF_eq]
    have hsupp : (bivUnitMonomial ℤ m * q).coeff.support = q.coeff.support.image (m + ·) := by
      ext z
      rw [Finsupp.mem_support_iff, coeff_bivUnitMonomial_mul, Finset.mem_image]
      constructor
      · intro hz; exact ⟨z - m, Finsupp.mem_support_iff.mpr hz, add_sub_cancel m z⟩
      · rintro ⟨a, ha, rfl⟩; simpa using Finsupp.mem_support_iff.mp ha
    rw [hsupp, Finset.card_image_of_injective _ (add_right_injective m)]
  have hF_prim : IsIntPrimitiveXY F := by
    intro p hp hdvd
    rcases hdvd with ⟨Q, hQ⟩
    have hp_not_unit : ¬ IsUnit (p : Polynomial (Polynomial ℤ)) := by
      intro hu
      have h1 : IsUnit (p : ℤ) :=
        Polynomial.isUnit_C.mp (Polynomial.isUnit_C.mp
          (show IsUnit (Polynomial.C (Polynomial.C (p : ℤ))) by simpa using hu))
      have hp1 : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp h1
      exact hp.ne_one hp1
    have hQu : IsUnit Q := (hF_irr.isUnit_or_isUnit hQ).resolve_left hp_not_unit
    have hF_card1 : (polyXYToBivariateLaurent ℤ F).coeff.support.card = 1 := by
      have hQ_laur : IsUnit (polyXYToBivariateLaurent ℤ Q) := hQu.map _
      rcases isUnit_bivariateLaurent_iff.mp hQ_laur with ⟨pos, uq, hQ_eq⟩
      have hF_mon : polyXYToBivariateLaurent ℤ F = bivMonomial ℤ pos ((p : ℤ) * (uq : ℤ)) := by
        rw [hQ, map_mul, hQ_eq]
        have hp_laur : polyXYToBivariateLaurent ℤ (p : Polynomial (Polynomial ℤ)) =
            bivMonomial ℤ (0, 0) (p : ℤ) := by
          have : (p : Polynomial (Polynomial ℤ)) = Polynomial.C (Polynomial.C (p : ℤ)) := by simp
          rw [this, polyXYToBivariateLaurent_C_C]
        rw [hp_laur, bivMonomial_mul, ← Prod.zero_eq_mk, zero_add]
      rw [hF_mon, support_bivMonomial_of_ne_zero pos
        (mul_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero) uq.ne_zero)]
      simp
    omega
  let Fℚ : Polynomial (Polynomial ℚ) := mapPolyXY (Int.castRingHom ℚ) F
  have hFℚ_irr : Irreducible Fℚ := irreducible_polyXY_rat_of_int hF_irr hF_prim
  have hXFℚ : ¬ Polynomial.X ∣ Fℚ := by
    intro hX
    rw [Polynomial.X_dvd_iff] at hX
    apply hXF
    rw [Polynomial.X_dvd_iff]
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by
      simpa [Fℚ, mapPolyXY] using hX)
  have hYFℚ : ¬ Polynomial.C Polynomial.X ∣ Fℚ := by
    intro hY
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hY
    apply hYF
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [Polynomial.X_dvd_iff]
    have hi := Polynomial.X_dvd_iff.mp (hY i)
    have hcast : ((F.coeff i).coeff 0 : ℚ) = 0 := by simpa [Fℚ, mapPolyXY] using hi
    exact Int.cast_eq_zero.mp hcast
  have hFℚ_laurent_irr : Irreducible (polyXYToBivariateLaurent ℚ Fℚ) := by
    refine ⟨?_, fun f g hfg ↦ ?_⟩
    · rw [isUnit_bivariateLaurent_iff_card_support_eq_one]
      intro hcard1
      have hcard_eq : (polyXYToBivariateLaurent ℚ Fℚ).coeff.support.card =
          (polyXYToBivariateLaurent ℤ F).coeff.support.card := by
        rw [polyXYToBivariateLaurent_mapPolyXY]
        have hsupp : (mapBivariateLaurent (Int.castRingHom ℚ)
            (polyXYToBivariateLaurent ℤ F)).coeff.support =
            (polyXYToBivariateLaurent ℤ F).coeff.support := by
          ext p
          simp [Finsupp.mem_support_iff]
        rw [hsupp]
      omega
    · have hFℚ_laur_ne : polyXYToBivariateLaurent ℚ Fℚ ≠ 0 := fun h0 ↦
        hFℚ_irr.ne_zero (polyXYToBivariateLaurent_injective ℚ (h0.trans (map_zero _).symm))
      have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hFℚ_laur_ne)
      have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hFℚ_laur_ne)
      obtain ⟨m₁, A, _, hA_eq, hXA, hYA⟩ := exists_polyXY_mul_bivUnitMonomial_of_ne_zero hf0
      obtain ⟨m₂, B, _, hB_eq, hXB, hYB⟩ := exists_polyXY_mul_bivUnitMonomial_of_ne_zero hg0
      have hAB_eq : polyXYToBivariateLaurent ℚ (A * B) =
          bivUnitMonomial ℚ (m₁ + m₂) * polyXYToBivariateLaurent ℚ Fℚ := by
        rw [map_mul, hA_eq, hB_eq, hfg]
        calc (bivUnitMonomial ℚ m₁ * f) * (bivUnitMonomial ℚ m₂ * g)
            = (bivUnitMonomial ℚ m₁ * bivUnitMonomial ℚ m₂) * (f * g) := by ring
          _ = bivUnitMonomial ℚ (m₁ + m₂) * (f * g) := by rw [bivUnitMonomial_mul]
      have hXAB : ¬ Polynomial.X ∣ A * B := by
        rw [Polynomial.X_dvd_iff, Polynomial.mul_coeff_zero]
        exact mul_ne_zero (fun h ↦ hXA (Polynomial.X_dvd_iff.mpr h))
          (fun h ↦ hXB (Polynomial.X_dvd_iff.mpr h))
      have hYAB : ¬ Polynomial.C Polynomial.X ∣ A * B := by
        let evY0 : Polynomial (Polynomial ℚ) →+* Polynomial ℚ :=
          Polynomial.mapRingHom (Polynomial.constantCoeff (R := ℚ))
        have hev : ∀ P : Polynomial (Polynomial ℚ),
            ¬ Polynomial.C Polynomial.X ∣ P → evY0 P ≠ 0 := by
          intro P hYP h0
          apply hYP
          rw [Polynomial.C_dvd_iff_dvd_coeff]
          intro i
          rw [Polynomial.X_dvd_iff]
          have hi := congr_arg (fun r : Polynomial ℚ ↦ r.coeff i) h0
          simpa [evY0] using hi
        intro hY
        rw [Polynomial.C_dvd_iff_dvd_coeff] at hY
        apply mul_ne_zero (hev A hYA) (hev B hYB)
        rw [← map_mul]
        ext i
        have hi := Polynomial.X_dvd_iff.mp (hY i)
        simpa only [evY0, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          Polynomial.constantCoeff_apply, Polynomial.coeff_zero] using hi
      have hmin_zero : ∀ P : Polynomial (Polynomial ℚ),
          ¬ Polynomial.X ∣ P → ¬ Polynomial.C Polynomial.X ∣ P →
          (∃ j : ℕ, (polyXYToBivariateLaurent ℚ P).coeff (0, (j : ℤ)) ≠ 0) ∧
          (∃ i : ℕ, (polyXYToBivariateLaurent ℚ P).coeff ((i : ℤ), 0) ≠ 0) := by
        intro P hXP hYP
        constructor
        · have hP0 : P.coeff 0 ≠ 0 := fun h ↦ hXP (Polynomial.X_dvd_iff.mpr h)
          obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hP0
          refine ⟨j, ?_⟩
          have hc := coeff_polyXYToBivariateLaurent_nat ℚ P 0 j
          rw [Nat.cast_zero] at hc
          rw [hc]
          exact Polynomial.mem_support_iff.mp hj
        · by_contra hall
          push Not at hall
          apply hYP
          rw [Polynomial.C_dvd_iff_dvd_coeff]
          intro i
          rw [Polynomial.X_dvd_iff]
          have hc := coeff_polyXYToBivariateLaurent_nat ℚ P i 0
          rw [Nat.cast_zero] at hc
          exact hc.symm.trans (hall i)
      obtain ⟨⟨j₁, hj₁⟩, ⟨i₁, hi₁⟩⟩ := hmin_zero (A * B) hXAB hYAB
      obtain ⟨⟨j₂, hj₂⟩, ⟨i₂, hi₂⟩⟩ := hmin_zero Fℚ hXFℚ hYFℚ
      have hm_le0 : (m₁ + m₂).1 ≤ 0 ∧ (m₁ + m₂).2 ≤ 0 := by
        constructor
        · by_contra hgt
          rw [hAB_eq, coeff_bivUnitMonomial_mul] at hj₁
          rw [coeff_polyXYToBivariateLaurent_of_neg ℚ Fℚ
            (Or.inl (by simp only [Prod.fst_sub]; omega))] at hj₁
          exact hj₁ rfl
        · by_contra hgt
          rw [hAB_eq, coeff_bivUnitMonomial_mul] at hi₁
          rw [coeff_polyXYToBivariateLaurent_of_neg ℚ Fℚ
            (Or.inr (by simp only [Prod.snd_sub]; omega))] at hi₁
          exact hi₁ rfl
      have hm_ge0 : 0 ≤ (m₁ + m₂).1 ∧ 0 ≤ (m₁ + m₂).2 := by
        constructor
        · by_contra hlt
          have hc : (polyXYToBivariateLaurent ℚ (A * B)).coeff
              ((m₁ + m₂).1, (m₁ + m₂).2 + (j₂ : ℤ)) ≠ 0 := by
            rw [hAB_eq, coeff_bivUnitMonomial_mul]
            have hsub : ((m₁ + m₂).1, (m₁ + m₂).2 + (j₂ : ℤ)) - (m₁ + m₂) = (0, (j₂ : ℤ)) := by
              ext <;> simp
            rw [hsub]
            exact hj₂
          rw [coeff_polyXYToBivariateLaurent_of_neg ℚ (A * B) (Or.inl (by omega))] at hc
          exact hc rfl
        · by_contra hlt
          have hc : (polyXYToBivariateLaurent ℚ (A * B)).coeff
              ((m₁ + m₂).1 + (i₂ : ℤ), (m₁ + m₂).2) ≠ 0 := by
            rw [hAB_eq, coeff_bivUnitMonomial_mul]
            have hsub : ((m₁ + m₂).1 + (i₂ : ℤ), (m₁ + m₂).2) - (m₁ + m₂) = ((i₂ : ℤ), 0) := by
              ext <;> simp
            rw [hsub]
            exact hi₂
          rw [coeff_polyXYToBivariateLaurent_of_neg ℚ (A * B) (Or.inr (by omega))] at hc
          exact hc rfl
      have hm_zero : m₁ + m₂ = (0, 0) := Prod.ext (by omega) (by omega)
      have hAB_Fℚ : Fℚ = A * B := by
        apply polyXYToBivariateLaurent_injective ℚ
        rw [hAB_eq, hm_zero, ← Prod.zero_eq_mk, bivUnitMonomial_zero, one_mul]
      rcases hFℚ_irr.isUnit_or_isUnit hAB_Fℚ with hAu | hBu
      · left
        have hu := hA_eq ▸ hAu.map (polyXYToBivariateLaurent ℚ)
        have hmul : bivUnitMonomial ℚ (-m₁) * (bivUnitMonomial ℚ m₁ * f) = f := by
          rw [← mul_assoc, bivUnitMonomial_neg_mul, one_mul]
        exact hmul ▸ (isUnit_bivUnitMonomial ℚ (-m₁)).mul hu
      · right
        have hu := hB_eq ▸ hBu.map (polyXYToBivariateLaurent ℚ)
        have hmul : bivUnitMonomial ℚ (-m₂) * (bivUnitMonomial ℚ m₂ * g) = g := by
          rw [← mul_assoc, bivUnitMonomial_neg_mul, one_mul]
        exact hmul ▸ (isUnit_bivUnitMonomial ℚ (-m₂)).mul hu
  have hmap_eq : mapBivariateLaurent (Int.castRingHom ℚ) q =
      bivUnitMonomial ℚ (-m) * polyXYToBivariateLaurent ℚ Fℚ := by
    have h1 := congr_arg (mapBivariateLaurent (Int.castRingHom ℚ)) hF_eq
    rw [← polyXYToBivariateLaurent_mapPolyXY, map_mul, mapBivariateLaurent_bivUnitMonomial] at h1
    calc mapBivariateLaurent (Int.castRingHom ℚ) q
        = bivUnitMonomial ℚ (-m) *
            (bivUnitMonomial ℚ m * mapBivariateLaurent (Int.castRingHom ℚ) q) := by
          rw [← mul_assoc, bivUnitMonomial_neg_mul, one_mul]
      _ = bivUnitMonomial ℚ (-m) * polyXYToBivariateLaurent ℚ Fℚ := by rw [← h1]
  rw [hmap_eq]
  exact (associated_unit_mul_left _ _ (isUnit_bivUnitMonomial ℚ (-m))).irreducible_iff.mpr
    hFℚ_laurent_irr

private theorem exists_elim_Y_of_isRelPrime_polyXY_rat {F G : Polynomial (Polynomial ℚ)}
    (hrel : IsRelPrime F G) :
    ∃ (α β : Polynomial (Polynomial ℚ)) (d : Polynomial ℚ),
      d ≠ 0 ∧ α * F + β * G = Polynomial.C d := by
  classical
  let A := Polynomial ℚ
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  let mapK : Polynomial A →+* Polynomial K := Polynomial.mapRingHom ι
  have hι_inj : Function.Injective ι := IsFractionRing.injective A K
  have hmapK_inj : Function.Injective mapK := Polynomial.map_injective ι hι_inj
  have hcop : IsCoprime (mapK F) (mapK G) := by
    by_cases hF0 : F = 0
    · subst hF0
      have hGu : IsUnit G := isRelPrime_zero_left.mp hrel
      rw [map_zero]
      exact isCoprime_zero_left.mpr (hGu.map mapK)
    · by_cases hG0 : G = 0
      · subst hG0
        have hFu : IsUnit F := isRelPrime_zero_right.mp hrel
        rw [map_zero]
        exact isCoprime_zero_right.mpr (hFu.map mapK)
      · by_contra hnot_cop
        let q : Polynomial K := EuclideanDomain.gcd (mapK F) (mapK G)
        have hq_not_unit : ¬ IsUnit q := by
          rintro ⟨u, hu⟩
          refine hnot_cop ⟨(u⁻¹ : (Polynomial K)ˣ).1 * EuclideanDomain.gcdA (mapK F) (mapK G),
            (u⁻¹ : (Polynomial K)ˣ).1 * EuclideanDomain.gcdB (mapK F) (mapK G), ?_⟩
          have hgab := EuclideanDomain.gcd_eq_gcd_ab (mapK F) (mapK G)
          calc ((u⁻¹ : (Polynomial K)ˣ).1 * EuclideanDomain.gcdA (mapK F) (mapK G)) * mapK F +
                ((u⁻¹ : (Polynomial K)ˣ).1 * EuclideanDomain.gcdB (mapK F) (mapK G)) * mapK G
              = (u⁻¹ : (Polynomial K)ˣ).1 *
                  (mapK F * EuclideanDomain.gcdA (mapK F) (mapK G) +
                    mapK G * EuclideanDomain.gcdB (mapK F) (mapK G)) := by ring
            _ = (u⁻¹ : (Polynomial K)ˣ).1 * (u : Polynomial K) := by rw [← hgab, hu]
            _ = 1 := u.inv_mul
        have hFK0 : mapK F ≠ 0 := fun h ↦ hF0 (hmapK_inj (h.trans (map_zero _).symm))
        have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero hFK0 (EuclideanDomain.gcd_dvd_left _ _)
        let qNorm : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) q
        let q₀ : Polynomial A := qNorm.primPart
        have hq₀_not_unit : ¬ IsUnit q₀ := fun hu ↦
          hq_not_unit (Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hq0 hu)
        have hq₀_prim : q₀.IsPrimitive := Polynomial.isPrimitive_primPart qNorm
        obtain ⟨b, hb_mem, hb_spec⟩ :=
          IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
        have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
        have hib : ι b ≠ 0 := fun h ↦ hb0 (hι_inj (h.trans (map_zero _).symm))
        have hq₀_dvd_q : q₀.map ι ∣ q := by
          have hfactor := Polynomial.eq_C_content_mul_primPart qNorm
          have hmap_eq : Polynomial.C (ι b) * q = Polynomial.C (ι qNorm.content) * q₀.map ι := by
            have hsmul : ι b • q = b • q := by ext n; simp [ι, Algebra.smul_def]
            rw [Polynomial.C_mul', hsmul, ← hb_spec]
            change qNorm.map ι = _
            conv_lhs => rw [hfactor]
            rw [Polynomial.map_mul, Polynomial.map_C]
          refine ⟨Polynomial.C ((ι b)⁻¹ * ι qNorm.content), ?_⟩
          calc q = Polynomial.C ((ι b)⁻¹ * ι b) * q := by rw [inv_mul_cancel₀ hib, map_one, one_mul]
            _ = Polynomial.C (ι b)⁻¹ * (Polynomial.C (ι b) * q) := by rw [map_mul, mul_assoc]
            _ = q₀.map ι * Polynomial.C ((ι b)⁻¹ * ι qNorm.content) := by
                rw [hmap_eq, map_mul]; ring
        have hdvd_prim : ∀ H : Polynomial A, H ≠ 0 → q ∣ mapK H → q₀ ∣ H := by
          intro H hH0 hqH
          have hHc : H.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hH0
          have hHci : ι H.content ≠ 0 := fun h ↦ hHc (hι_inj (h.trans (map_zero _).symm))
          have h1 : q₀.map ι ∣ H.primPart.map ι := by
            have h2 : q₀.map ι ∣ H.map ι := dvd_trans hq₀_dvd_q hqH
            have hfac := Polynomial.eq_C_content_mul_primPart H
            have h3 : H.map ι = Polynomial.C (ι H.content) * H.primPart.map ι := by
              conv_lhs => rw [hfac]
              rw [Polynomial.map_mul, Polynomial.map_C]
            rw [h3] at h2
            rcases h2 with ⟨r, hr⟩
            refine ⟨Polynomial.C (ι H.content)⁻¹ * r, ?_⟩
            calc H.primPart.map ι
                = Polynomial.C ((ι H.content)⁻¹ * ι H.content) * H.primPart.map ι := by
                  rw [inv_mul_cancel₀ hHci, map_one, one_mul]
              _ = Polynomial.C (ι H.content)⁻¹ *
                    (Polynomial.C (ι H.content) * H.primPart.map ι) := by
                  rw [map_mul, mul_assoc]
              _ = q₀.map ι * (Polynomial.C (ι H.content)⁻¹ * r) := by rw [hr]; ring
          exact dvd_trans (hq₀_prim.dvd_of_fraction_map_dvd_fraction_map h1)
            ⟨Polynomial.C H.content, by rw [mul_comm, ← Polynomial.eq_C_content_mul_primPart H]⟩
        exact hq₀_not_unit
          (hrel (hdvd_prim F hF0 (EuclideanDomain.gcd_dvd_left _ _))
            (hdvd_prim G hG0 (EuclideanDomain.gcd_dvd_right _ _)))
  rcases hcop with ⟨u, v, huv⟩
  obtain ⟨b₁, hb₁_mem, hb₁_spec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) u
  obtain ⟨b₂, hb₂_mem, hb₂_spec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) v
  let u₀ : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) u
  let v₀ : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) v
  have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁_mem
  have hb₂0 : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂_mem
  refine ⟨Polynomial.C b₂ * u₀, Polynomial.C b₁ * v₀, b₁ * b₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
  apply hmapK_inj
  have h1 : mapK (Polynomial.C b₂ * u₀) = Polynomial.C (ι b₂) * (Polynomial.C (ι b₁) * u) := by
    rw [map_mul]
    have hu_eq : mapK u₀ = Polynomial.C (ι b₁) * u := by
      change u₀.map ι = _
      rw [hb₁_spec, Polynomial.C_mul']
      ext n
      simp [ι, Algebra.smul_def]
    rw [hu_eq]
    simp [mapK]
  have h2 : mapK (Polynomial.C b₁ * v₀) = Polynomial.C (ι b₁) * (Polynomial.C (ι b₂) * v) := by
    rw [map_mul]
    have hv_eq : mapK v₀ = Polynomial.C (ι b₂) * v := by
      change v₀.map ι = _
      rw [hb₂_spec, Polynomial.C_mul']
      ext n
      simp [ι, Algebra.smul_def]
    rw [hv_eq]
    simp [mapK]
  rw [map_add, map_mul _ (Polynomial.C b₂ * u₀) F, map_mul _ (Polynomial.C b₁ * v₀) G, h1, h2]
  have h3 : mapK (Polynomial.C (b₁ * b₂)) = Polynomial.C (ι b₁) * Polynomial.C (ι b₂) := by
    simp [mapK, map_mul]
  rw [h3]
  calc Polynomial.C (ι b₂) * (Polynomial.C (ι b₁) * u) * mapK F +
        Polynomial.C (ι b₁) * (Polynomial.C (ι b₂) * v) * mapK G
      = Polynomial.C (ι b₁) * Polynomial.C (ι b₂) * (u * mapK F + v * mapK G) := by ring
    _ = Polynomial.C (ι b₁) * Polynomial.C (ι b₂) := by rw [huv, mul_one]

private theorem isPeriodicInDir_vert_of_relPrime_annihilators_rat {c : ℤ × ℤ → ℚ}
    (hc_fin : IsFinitaryConfig c) {f g : BivariateLaurent ℚ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hrel : IsRelPrime f g)
    (hf_ann : f ∈ configAnnihilator ℚ c) (hg_ann : g ∈ configAnnihilator ℚ c) :
    IsPeriodicInDir (0, 1) c := by
  obtain ⟨m₁, m₂, F, G, _, _, hF_eq, hG_eq, _, _, _, _, hrelFG⟩ :=
    exists_relPrime_polyXY_of_isRelPrime hf hg hrel
  obtain ⟨α, β, d, hd0, hcomb⟩ := exists_elim_Y_of_isRelPrime_polyXY_rat hrelFG
  have hF_ann : polyXYToBivariateLaurent ℚ F ∈ configAnnihilator ℚ c := by
    rw [hF_eq]
    exact Ideal.mul_mem_left _ _ hf_ann
  have hG_ann : polyXYToBivariateLaurent ℚ G ∈ configAnnihilator ℚ c := by
    rw [hG_eq]
    exact Ideal.mul_mem_left _ _ hg_ann
  have hd_ann : polyXYToBivariateLaurent ℚ (Polynomial.C d) ∈ configAnnihilator ℚ c := by
    rw [← hcomb, map_add, map_mul, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hF_ann) (Ideal.mul_mem_left _ _ hG_ann)
  have hd_laur_ne : polyXYToBivariateLaurent ℚ (Polynomial.C d) ≠ 0 := by
    intro h0
    apply hd0
    apply Polynomial.C_injective
    apply polyXYToBivariateLaurent_injective ℚ
    rw [h0, map_zero, map_zero]
  have hcol : ∀ x ∈ (polyXYToBivariateLaurent ℚ (Polynomial.C d)).coeff.support,
      ∀ y ∈ (polyXYToBivariateLaurent ℚ (Polynomial.C d)).coeff.support,
        z2Dot (x - y) (z2Perp (0, 1)) = 0 := by
    have hfst : ∀ x ∈ (polyXYToBivariateLaurent ℚ (Polynomial.C d)).coeff.support, x.1 = 0 := by
      intro x hx
      rw [Finsupp.mem_support_iff, coeff_polyXYToBivariateLaurent] at hx
      split_ifs at hx with hnn
      · by_contra h1
        have hpos : 0 < x.1.toNat := by omega
        simp [Polynomial.coeff_C, hpos.ne'] at hx
      · exact (hx rfl).elim
    intro x hx y hy
    simp [z2Dot_def, z2Perp_def, hfst x hx, hfst y hy]
  exact isPeriodicInDir_of_collinear_annihilator (by decide) hd_laur_ne hcol hc_fin hd_ann

private theorem isPeriodicConfig_of_relPrime_annihilators_rat {c : ℤ × ℤ → ℚ}
    (hc_fin : IsFinitaryConfig c) {f g : BivariateLaurent ℚ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hrel : IsRelPrime f g)
    (hf_ann : f ∈ configAnnihilator ℚ c) (hg_ann : g ∈ configAnnihilator ℚ c) :
    IsPeriodicConfig c :=
  (isPeriodicInDir_vert_of_relPrime_annihilators_rat hc_fin hf hg hrel hf_ann
    hg_ann).isPeriodicConfig

end IrreducibilityAndCoprimeRat

/-! ### 2. Irreducible Annihilators and Binomial-Product Decomposition over $\mathbb{Z}$ -/

section MainDecomposition

/-- Every finitary planar integer configuration $c : \mathbb{Z}^2 \to \mathbb{Z}$ annihilated by
an irreducible Laurent polynomial $q \in \mathbb{Z}[X^{\pm 1}, Y^{\pm 1}]$ is periodic. -/
theorem isPeriodicConfig_of_irreducible_mem_configAnnihilator_int {c : ℤ × ℤ → ℤ}
    (hfin : IsFinitaryConfig c) {q : BivariateLaurent ℤ} (hq_irr : Irreducible q)
    (hq_ann : q ∈ configAnnihilator ℤ c) :
    IsPeriodicConfig c := by
  classical
  by_cases hcard2 : 2 ≤ q.coeff.support.card
  · by_cases hline : IsLinePolynomial q
    · rcases hline with ⟨u, hu⟩
      exact (hu.isPeriodicInDir_of_mem_configAnnihilator hfin hq_ann).isPeriodicConfig
    · have hrange_fin : (Set.range c).Finite := hfin
      let S : Finset ℤ := hrange_fin.toFinset
      let B : ℕ := S.sup Int.natAbs
      have hB : ∀ x : ℤ × ℤ, (c x).natAbs ≤ B := by
        intro x
        exact Finset.le_sup (f := Int.natAbs) (hrange_fin.mem_toFinset.mpr ⟨x, rfl⟩)
      let N : ℕ := (∑ m ∈ q.coeff.support, (q.coeff m).natAbs) * B + 2
      obtain ⟨p, hNp, hp_prime⟩ := Nat.exists_infinite_primes N
      have hlt : (∑ m ∈ q.coeff.support, (q.coeff m).natAbs) * B < p := by omega
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hdil_ann : dilateBivariateLaurent p q ∈ configAnnihilator ℤ c :=
        dilateBivariateLaurent_mem_configAnnihilator_of_prime_gt hB hq_ann hp_prime hlt
      let φ : ℤ →+* ℚ := Int.castRingHom ℚ
      let qℚ : BivariateLaurent ℚ := mapBivariateLaurent φ q
      let cℚ : ℤ × ℤ → ℚ := φ ∘ c
      have hqℚ_irr : Irreducible qℚ :=
        irreducible_mapBivariateLaurent_rat_of_irreducible_int hq_irr hcard2
      have hqℚ_notline : ¬ IsLinePolynomial qℚ := by
        rintro ⟨u, hu_ne, hucard, n₀, husub⟩
        apply hline
        have hsupp : qℚ.coeff.support = q.coeff.support := by
          ext m
          simp [qℚ, φ, Finsupp.mem_support_iff]
        exact ⟨u, hu_ne, hsupp ▸ hucard, n₀, fun y hy ↦ husub y (hsupp.symm ▸ hy)⟩
      have hnot_dvd : ¬ (qℚ ∣ dilateBivariateLaurent p qℚ) :=
        not_dvd_dilateBivariateLaurent_of_irreducible_not_line hqℚ_irr hqℚ_notline hp2
      have hrel : IsRelPrime qℚ (dilateBivariateLaurent p qℚ) := by
        intro d hdq hddil
        rcases hdq with ⟨r, hr⟩
        rcases hqℚ_irr.isUnit_or_isUnit hr with hdu | hru
        · exact hdu
        · exfalso
          apply hnot_dvd
          rcases hru with ⟨u, hu⟩
          have hq_dvd_d : qℚ ∣ d := by
            refine ⟨(u⁻¹ : (BivariateLaurent ℚ)ˣ).1, ?_⟩
            rw [hr, ← hu, mul_assoc, u.mul_inv, mul_one]
          exact dvd_trans hq_dvd_d hddil
      have hqℚ_ann : qℚ ∈ configAnnihilator ℚ cℚ :=
        mem_configAnnihilator_mapBivariateLaurent_of_mem φ hq_ann
      have hdilℚ_ann : dilateBivariateLaurent p qℚ ∈ configAnnihilator ℚ cℚ := by
        rw [← mapBivariateLaurent_dilateBivariateLaurent]
        exact mem_configAnnihilator_mapBivariateLaurent_of_mem φ hdil_ann
      have hdilℚ_ne : dilateBivariateLaurent p qℚ ≠ 0 := by
        intro h0
        exact hqℚ_irr.ne_zero
          (dilateBivariateLaurent_injective hp_prime.ne_zero (h0.trans (map_zero _).symm))
      have hcℚ_per : IsPeriodicConfig cℚ :=
        isPeriodicConfig_of_relPrime_annihilators_rat (hfin.comp φ) hqℚ_irr.ne_zero hdilℚ_ne hrel
          hqℚ_ann hdilℚ_ann
      exact (isPeriodicConfig_comp_iff Int.cast_injective).mp hcℚ_per
  · have hpos : 0 < q.coeff.support.card :=
      Finset.card_pos.mpr
        (Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hq_irr.ne_zero))
    have hcard1 : q.coeff.support.card = 1 := by omega
    obtain ⟨m, a, ha, hq_eq⟩ := card_support_eq_one_iff_exists_bivMonomial.mp hcard1
    have hc0 : c = 0 := by
      ext x
      have h0 := congr_fun (mem_configAnnihilator_iff.mp hq_ann) (x + m)
      rw [hq_eq, groupAlgAction_bivMonomial_apply, add_sub_cancel_right, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left ha
    refine ⟨(1, 0), by decide, ?_⟩
    rw [hc0]
    ext _
    simp [configTranslate_apply]

/-- **Kari–Szabados binomial-product annihilator decomposition**: every finitary planar integer
configuration $c : \mathbb{Z}^2 \to \mathbb{Z}$ annihilated by a nonzero Laurent polynomial
$f \in \mathbb{Z}[X^{\pm 1}, Y^{\pm 1}] \setminus \{0\}$ is annihilated by a nonempty finite
product $\prod_{k=1}^m (X^{i_k} Y^{j_k} - 1)$ with each $(i_k, j_k) \ne (0, 0)$
(J. Kari and M. Szabados, *Inform. and Comput.* **271** (2020), 104481). -/
theorem exists_binomial_prod_mem_configAnnihilator {c : ℤ × ℤ → ℤ}
    (hfin : IsFinitaryConfig c)
    (hann : ∃ f ∈ configAnnihilator ℤ c, f ≠ 0) :
    ∃ (m : ℕ) (v : Fin m → ℤ × ℤ),
      0 < m ∧ (∀ k, v k ≠ 0) ∧
      (∏ k : Fin m, (bivUnitMonomial ℤ (v k) - 1)) ∈ configAnnihilator ℤ c := by
  classical
  have : IsDomain (BivariateLaurent ℤ) := isDomain_bivariateLaurent ℤ
  have : UniqueFactorizationMonoid (BivariateLaurent ℤ) :=
    bivariateLaurent_uniqueFactorizationMonoid
  rcases hann with ⟨f, hf_ann, hf_ne⟩
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf_ne
  set M : Multiset (BivariateLaurent ℤ) := UniqueFactorizationMonoid.factors f
  have hM_irr : ∀ q ∈ M, Irreducible q := fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_factor q hq
  have hM_ann : M.prod ∈ configAnnihilator ℤ c := by
    have hmul : (u⁻¹ : (BivariateLaurent ℤ)ˣ).1 * f = M.prod := by
      rw [← hu, mul_comm M.prod (u : BivariateLaurent ℤ), ← mul_assoc, u.inv_mul, one_mul]
    rw [← hmul]
    exact Ideal.mul_mem_left _ _ hf_ann
  suffices hgen : ∀ (N : Multiset (BivariateLaurent ℤ)),
      (∀ q ∈ N, Irreducible q) →
      ∀ (c₀ : ℤ × ℤ → ℤ), IsFinitaryConfig c₀ →
        N.prod ∈ configAnnihilator ℤ c₀ →
        ∃ (m : ℕ) (v : Fin m → ℤ × ℤ),
          0 < m ∧ (∀ k, v k ≠ 0) ∧
          (∏ k : Fin m, (bivUnitMonomial ℤ (v k) - 1)) ∈ configAnnihilator ℤ c₀ from
    hgen M hM_irr c hfin hM_ann
  intro N
  induction N using Multiset.induction_on with
  | empty =>
    intro _ c₀ _ h1
    rw [Multiset.prod_zero] at h1
    have hc₀ : c₀ = 0 := by
      simpa [mem_configAnnihilator_iff, groupAlgAction_one_left] using h1
    refine ⟨1, fun _ ↦ (1, 0), Nat.one_pos, fun _ ↦ (by decide : ((1 : ℤ), (0 : ℤ)) ≠ 0), ?_⟩
    rw [hc₀, configAnnihilator_zero]
    trivial
  | cons q s ih =>
    intro hall c₀ hfin₀ hprod_ann
    have hq_irr : Irreducible q := hall q (Multiset.mem_cons_self q s)
    have hs_irr : ∀ r ∈ s, Irreducible r := fun r hr ↦ hall r (Multiset.mem_cons_of_mem hr)
    let c₁ : ℤ × ℤ → ℤ := groupAlgAction s.prod c₀
    have hc₁_fin : IsFinitaryConfig c₁ := hfin₀.groupAlgAction s.prod
    have hq_ann_c₁ : q ∈ configAnnihilator ℤ c₁ := by
      rw [mem_configAnnihilator_iff] at hprod_ann ⊢
      rw [Multiset.prod_cons, groupAlgAction_mul] at hprod_ann
      exact hprod_ann
    obtain ⟨w, hw_ne, hw_per⟩ :=
      isPeriodicConfig_of_irreducible_mem_configAnnihilator_int hc₁_fin hq_irr hq_ann_c₁
    let b : BivariateLaurent ℤ := bivUnitMonomial ℤ w - 1
    have hb_ann_c₁ : b ∈ configAnnihilator ℤ c₁ :=
      (bivUnitMonomial_sub_one_mem_configAnnihilator_iff w c₁).mpr hw_per
    let c₂ : ℤ × ℤ → ℤ := groupAlgAction b c₀
    have hc₂_fin : IsFinitaryConfig c₂ := hfin₀.groupAlgAction b
    have hs_ann_c₂ : s.prod ∈ configAnnihilator ℤ c₂ := by
      rw [mem_configAnnihilator_iff] at hb_ann_c₁ ⊢
      rw [show groupAlgAction s.prod c₂ = groupAlgAction (s.prod * b) c₀ by
          rw [← groupAlgAction_mul],
        mul_comm s.prod b, groupAlgAction_mul]
      exact hb_ann_c₁
    obtain ⟨m', v', _, hv'_ne, hv'_ann⟩ := ih hs_irr c₂ hc₂_fin hs_ann_c₂
    refine ⟨m' + 1, Fin.cons w v', Nat.succ_pos m', ?_, ?_⟩
    · intro k
      refine Fin.cases hw_ne hv'_ne k
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [mem_configAnnihilator_iff] at hv'_ann ⊢
      rw [mul_comm, groupAlgAction_mul]
      exact hv'_ann

end MainDecomposition

end PaperLib.SymbolicDynamics
