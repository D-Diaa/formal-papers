module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Nullstellensatz Specialization and Irreducibility Certificates

This file provides pure commutative-algebra specialization tools from an algebraically closed
extension `Ω / k` down to an algebraically closed base field `k` in arbitrary characteristic:

* `AlgebraicGeometry.exists_algHom_of_fg_subalgebra`: Zariski's Lemma specialization `A →ₐ[k] k`
  for any finitely generated `k`-subalgebra `A ⊆ Ω`.
* `AlgebraicGeometry.exists_nullstellensatz_cert`: Weak Nullstellensatz certificate `∑ Qᵢ Eᵢ = 1`
  for any finite system of multivariate polynomials over `Ω` with no common zero.
* `AlgebraicGeometry.monic_factor_xDegree_bound`: if `P(x, Y) ∈ K[x][Y]` is monic in `Y` of
  `Y`-degree `n` and `x`-degree `≤ M`, then every monic factor `Q(x, Y) ∈ K[x][Y]` has
  `x`-degree `≤ n * M`.
* `AlgebraicGeometry.exists_irreducible_spec_cert`: finite Nullstellensatz certificate preserving
  irreducibility of a monic polynomial `P(x, Y) ∈ Ω[x][Y]` over `RatFunc` under specialization.
* `AlgebraicGeometry.matrix_kernel_finrank_eq_of_spec`: exact preservation of matrix kernel
  dimension under ring specialization given invertible rank and nullspace minors.
-/

@[expose] public section

universe u

open Polynomial MvPolynomial
open scoped Matrix

namespace AlgebraicGeometry

section NullstellensatzSpec

/-- Coefficient of a finite sum of polynomials. -/
private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- **Zariski's Lemma specialization**: for any algebraically closed field `k`, field extension
`Ω / k`, and finite subset `S ⊆ Ω`, there exists a `k`-algebra homomorphism
`Algebra.adjoin k (S : Set Ω) →ₐ[k] k`. -/
theorem exists_algHom_of_fg_subalgebra {k Ω : Type u} [Field k] [IsAlgClosed k]
    [Field Ω] [Algebra k Ω] (S : Finset Ω) :
    Nonempty (Algebra.adjoin k (S : Set Ω) →ₐ[k] k) := by
  classical
  let A := Algebra.adjoin k (S : Set Ω)
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let π : MvPolynomial (Fin S.card) k →ₐ[k] A :=
    MvPolynomial.aeval fun i ↦ (⟨(e i : Ω), Algebra.subset_adjoin (e i).2⟩ : A)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      refine ⟨MvPolynomial.X (e.symm ⟨y, hy⟩), Subtype.ext ?_⟩
      simp [π]
    | algebraMap r => exact ⟨MvPolynomial.C r, Subtype.ext (by simp [π])⟩
    | add y z hy hz ihy ihz =>
      obtain ⟨py, hpy⟩ := ihy; obtain ⟨pz, hpz⟩ := ihz
      exact ⟨py + pz, Subtype.ext (by simp [map_add, congrArg Subtype.val hpy,
        congrArg Subtype.val hpz])⟩
    | mul y z hy hz ihy ihz =>
      obtain ⟨py, hpy⟩ := ihy; obtain ⟨pz, hpz⟩ := ihz
      exact ⟨py * pz, Subtype.ext (by simp [map_mul, congrArg Subtype.val hpy,
        congrArg Subtype.val hpz])⟩
  have hker_ne_top : RingHom.ker π.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin S.card) k) ∈ RingHom.ker π.toRingHom :=
      htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hMmax, hker_le⟩ := Ideal.exists_le_maximal _ hker_ne_top
  obtain ⟨pt, hM_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hMmax
  have hker_eval : RingHom.ker π.toRingHom ≤ RingHom.ker (MvPolynomial.aeval pt).toRingHom := by
    intro p hp
    have hpM : p ∈ M := hker_le hp
    rw [hM_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpM
    exact hpM
  let liftRing : A →+* k := RingHom.liftOfSurjective π.toRingHom hπ_surj
    ⟨(MvPolynomial.aeval pt).toRingHom, hker_eval⟩
  exact ⟨{ liftRing with
    commutes' := fun r ↦ by
      have h : π (MvPolynomial.C r) = algebraMap k A r := by simp [π]
      rw [← h]
      change liftRing (π.toRingHom (MvPolynomial.C r)) = r
      rw [RingHom.liftOfSurjective_comp_apply]
      simp }⟩

/-- **Weak Nullstellensatz certificate**: if a finite family `E : Fin m → MvPolynomial (Fin N) Ω`
over an algebraically closed field `Ω` has no common zero in `Ω^N`, then there exist polynomials
`Q : Fin m → MvPolynomial (Fin N) Ω` with `∑ i, Q i * E i = 1`. -/
theorem exists_nullstellensatz_cert {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {N m : ℕ} (E : Fin m → MvPolynomial (Fin N) Ω)
    (hno : ∀ x : Fin N → Ω, ¬ ∀ i : Fin m, MvPolynomial.aeval x (E i) = 0) :
    ∃ Q : Fin m → MvPolynomial (Fin N) Ω, ∑ i : Fin m, Q i * E i = 1 := by
  classical
  let I : Ideal (MvPolynomial (Fin N) Ω) := Ideal.span (Set.range E)
  have hzero : MvPolynomial.zeroLocus Ω I = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    apply hno x
    intro i
    exact hx (E i) (Ideal.subset_span ⟨i, rfl⟩)
  have h1_rad : (1 : MvPolynomial (Fin N) Ω) ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Ω) I, hzero]
    intro x hx
    exact False.elim hx
  obtain ⟨r, hr⟩ := h1_rad
  rw [one_pow] at hr
  rw [Ideal.mem_span_range_iff_exists_fun] at hr
  obtain ⟨Q, hQ⟩ := hr
  exact ⟨Q, by simpa only [smul_eq_mul] using hQ⟩

/-- **Monic factor `x`-degree bound**: if `P(x, Y) ∈ K[x][Y]` is monic in `Y` of `Y`-degree `n`
and every coefficient `P.coeff i ∈ K[x]` has degree `≤ M`, then any monic divisor
`Q(x, Y) ∈ K[x][Y]` of `P` has `deg_x(Q.coeff j) ≤ P.natDegree * M` for all `j`. -/
theorem monic_factor_xDegree_bound {K : Type*} [Field K] {P Q : (Polynomial K)[X]}
    (hP_monic : P.Monic) (hQ_monic : Q.Monic) (hQP : Q ∣ P)
    {M : ℕ} (hPM : ∀ i : ℕ, (P.coeff i).natDegree ≤ M) :
    ∀ j : ℕ, (Q.coeff j).natDegree ≤ P.natDegree * M := by
  classical
  obtain ⟨R, hPR⟩ := hQP
  have hR_monic : R.Monic := Polynomial.Monic.of_mul_monic_left hQ_monic (hPR ▸ hP_monic)
  let xRF : RatFunc K := algebraMap (Polynomial K) (RatFunc K) Polynomial.X
  let invX : RatFunc K := xRF⁻¹
  have hX_ne : xRF ≠ 0 :=
    IsFractionRing.to_map_eq_zero_iff.ne.mpr Polynomial.X_ne_zero
  let cRF : K →+* RatFunc K := (algebraMap (Polynomial K) (RatFunc K)).comp Polynomial.C
  let φ : Polynomial K →+* RatFunc K := Polynomial.eval₂RingHom cRF invX
  have hφ_C : ∀ c : K, φ (Polynomial.C c) = cRF c := fun c ↦ by simp [φ]
  have hφ_X : φ Polynomial.X = invX := by simp [φ]
  have hφ_shift : ∀ (f : Polynomial K) (d : ℕ), f.natDegree ≤ d →
      ∃ g : Polynomial K,
        xRF ^ d * φ f = algebraMap (Polynomial K) (RatFunc K) g := by
    intro f d hfd
    let g : Polynomial K := ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (f.coeff k) * Polynomial.X ^ (d - k)
    refine ⟨g, ?_⟩
    have hf_eq : f = ∑ k ∈ Finset.range (d + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
      ext m
      by_cases hm : m < d + 1
      · rw [coeff_finset_sum, Finset.sum_eq_single m
          (fun k _ hne ↦ by rw [Polynomial.coeff_C_mul_X_pow]; simp [hne.symm])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot)]
        simp
      · rw [coeff_finset_sum, Finset.sum_eq_zero fun k hk ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]
          have hlt : k < d + 1 := Finset.mem_range.mp hk
          have hne : m ≠ k := by omega
          simp [hne]]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    conv_lhs => rw [hf_eq]
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_mul, map_pow, hφ_C, hφ_X, map_mul, map_pow]
    have hpow : xRF ^ d * (invX ^ k) = xRF ^ (d - k) := by
      dsimp only [invX]
      rw [inv_pow]
      conv_lhs => rw [← Nat.sub_add_cancel hkd]
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hX_ne), mul_one]
    calc xRF ^ d * (cRF (f.coeff k) * invX ^ k)
        = cRF (f.coeff k) * (xRF ^ d * invX ^ k) := by ring
      _ = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (f.coeff k)) *
          algebraMap (Polynomial K) (RatFunc K) Polynomial.X ^ (d - k) := by
            rw [hpow]; rfl
  have hshift_deg : ∀ (f g : Polynomial K) (d : ℕ),
      xRF ^ d * φ f = algebraMap (Polynomial K) (RatFunc K) g →
      f.natDegree ≤ d := by
    intro f g d hfg
    by_contra hgt
    push Not at hgt
    let N := f.natDegree
    have hNd : d < f.natDegree := hgt
    have hcoeff_ne : f.coeff N ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hf0; rw [hf0, Polynomial.natDegree_zero] at hNd; omega)
    have hmul : xRF ^ (N - d) * (xRF ^ d * φ f) =
        xRF ^ (N - d) * algebraMap (Polynomial K) (RatFunc K) g :=
      congrArg (xRF ^ (N - d) * ·) hfg
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hNd)] at hmul
    obtain ⟨f_rev, hf_rev⟩ := hφ_shift f N le_rfl
    rw [hf_rev] at hmul
    have hmul_poly : algebraMap (Polynomial K) (RatFunc K) f_rev =
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ (N - d) * g) := by
      rw [map_mul, map_pow]; exact hmul
    have heq_poly : f_rev = Polynomial.X ^ (N - d) * g :=
      IsFractionRing.injective (Polynomial K) (RatFunc K) hmul_poly
    have h0_rev : f_rev.coeff 0 = f.coeff N := by
      have hf_eq : f = ∑ k ∈ Finset.range (N + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ k :=
        Polynomial.as_sum_range_C_mul_X_pow f
      have hfg2 : algebraMap (Polynomial K) (RatFunc K) f_rev =
          algebraMap (Polynomial K) (RatFunc K)
            (∑ k ∈ Finset.range (N + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ (N - k)) := by
        rw [← hf_rev]
        conv_lhs => rw [hf_eq]
        rw [map_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [map_mul, map_pow, hφ_C, hφ_X, map_mul, map_pow]
        have hpow : xRF ^ N * (invX ^ k) = xRF ^ (N - k) := by
          dsimp only [invX]
          rw [inv_pow]
          conv_lhs => rw [← Nat.sub_add_cancel hkN]
          rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hX_ne), mul_one]
        calc xRF ^ N * (cRF (f.coeff k) * invX ^ k)
            = cRF (f.coeff k) * (xRF ^ N * invX ^ k) := by ring
          _ = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (f.coeff k)) *
              algebraMap (Polynomial K) (RatFunc K) Polynomial.X ^ (N - k) := by
                rw [hpow]; rfl
      have hfeq := IsFractionRing.injective (Polynomial K) (RatFunc K) hfg2
      rw [hfeq, coeff_finset_sum, Finset.sum_eq_single N
        (fun k hk hne ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hne0 : (0 : ℕ) ≠ N - k := by omega
          simp [hne0])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hnot)]
      simp
    have h0_rhs : (Polynomial.X ^ (N - d) * g).coeff 0 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      have hpos : ¬ (N - d ≤ 0) := by omega
      simp [hpos]
    rw [heq_poly, h0_rhs] at h0_rev
    exact hcoeff_ne h0_rev.symm
  let scale : (Polynomial K)[X] → (RatFunc K)[X] := fun S ↦
    Polynomial.C (xRF ^ (S.natDegree * M)) *
      (S.map φ).comp (Polynomial.C (invX ^ M) * Polynomial.X)
  have hscale_coeff : ∀ (S : (Polynomial K)[X]) (k : ℕ),
      (scale S).coeff k =
        if k ≤ S.natDegree then xRF ^ ((S.natDegree - k) * M) * φ (S.coeff k) else 0 := by
    intro S k
    dsimp only [scale]
    rw [Polynomial.coeff_C_mul]
    have hcomp : ((S.map φ).comp (Polynomial.C (invX ^ M) * Polynomial.X)).coeff k =
        φ (S.coeff k) * (invX ^ M) ^ k := by
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map]
    rw [hcomp]
    by_cases hk : k ≤ S.natDegree
    · simp only [hk, ↓reduceIte]
      have hpow : xRF ^ (S.natDegree * M) * (invX ^ M) ^ k =
          xRF ^ ((S.natDegree - k) * M) := by
        dsimp only [invX]
        rw [inv_pow, inv_pow, ← pow_mul, mul_comm M k]
        conv_lhs => rw [← Nat.sub_add_cancel hk]
        rw [add_mul, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero (k * M) hX_ne), mul_one]
      calc xRF ^ (S.natDegree * M) * (φ (S.coeff k) * (invX ^ M) ^ k)
          = (xRF ^ (S.natDegree * M) * (invX ^ M) ^ k) * φ (S.coeff k) := by ring
        _ = _ := by rw [hpow]
    · simp only [hk, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul, mul_zero]
  have hscale_monic : ∀ (S : (Polynomial K)[X]), S.Monic →
      (scale S).Monic ∧ (scale S).natDegree = S.natDegree := by
    intro S hSm
    have hdeg_le : (scale S).natDegree ≤ S.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [hscale_coeff]
      have : ¬ k ≤ S.natDegree := by omega
      simp [this]
    have hcoeff_top : (scale S).coeff S.natDegree = 1 := by
      rw [hscale_coeff]
      simp [hSm.coeff_natDegree]
    have hdeg_ge : S.natDegree ≤ (scale S).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero)
    have hdeg : (scale S).natDegree = S.natDegree := le_antisymm hdeg_le hdeg_ge
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_top], hdeg⟩
  have hP_deg : P.natDegree = Q.natDegree + R.natDegree := by
    rw [hPR, hQ_monic.natDegree_mul hR_monic]
  have hscale_mul : scale P = scale Q * scale R := by
    dsimp only [scale]
    rw [hP_deg, add_mul, pow_add, map_mul, hPR, Polynomial.map_mul, Polynomial.mul_comp]
    ring
  have hP_lift : ∃ P_til : (Polynomial K)[X],
      P_til.Monic ∧ P_til.map (algebraMap (Polynomial K) (RatFunc K)) = scale P := by
    have hex : ∀ k : Fin (P.natDegree + 1), ∃ g : Polynomial K,
        xRF ^ ((P.natDegree - k.1) * M) * φ (P.coeff k.1) =
          algebraMap (Polynomial K) (RatFunc K) g := fun k ↦ by
      by_cases hkeq : k.1 = P.natDegree
      · refine ⟨1, ?_⟩; simp [hkeq, hP_monic.coeff_natDegree]
      · exact hφ_shift (P.coeff k.1) ((P.natDegree - k.1) * M)
          (le_trans (hPM k.1) (Nat.le_mul_of_pos_left M (by omega)))
    choose g hg using hex
    let P_til : (Polynomial K)[X] :=
      ∑ k : Fin (P.natDegree + 1), Polynomial.C (g k) * Polynomial.X ^ k.1
    have hmap : P_til.map (algebraMap (Polynomial K) (RatFunc K)) = scale P := by
      ext k
      rw [Polynomial.coeff_map, hscale_coeff]
      dsimp only [P_til]
      rw [coeff_finset_sum]
      by_cases hk : k ≤ P.natDegree
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩
          (fun j _ hne ↦ by
            rw [Polynomial.coeff_C_mul_X_pow]
            have : k ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [this])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        exact (hg ⟨k, Nat.lt_succ_of_le hk⟩).symm
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_zero fun j _ ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]
          have : k ≠ j.1 := by omega
          simp [this], map_zero]
    have hmon : P_til.Monic := by
      have hm := (hscale_monic P hP_monic).1
      rw [← hmap] at hm
      exact Polynomial.monic_of_injective (IsFractionRing.injective (Polynomial K) (RatFunc K)) hm
    exact ⟨P_til, hmon, hmap⟩
  obtain ⟨P_til, hP_til_monic, hP_til_map⟩ := hP_lift
  have hQ_dvd : scale Q ∣ P_til.map (algebraMap (Polynomial K) (RatFunc K)) := by
    rw [hP_til_map, hscale_mul]; exact dvd_mul_right _ _
  obtain ⟨Q_til, hQ_til⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) hP_til_monic hQ_dvd
  have hQ_scale_monic := (hscale_monic Q hQ_monic).1
  rw [hQ_scale_monic.leadingCoeff, Polynomial.C_1, mul_one] at hQ_til
  intro j
  by_cases hj : j ≤ Q.natDegree
  · have hcoeff_eq := congrArg (fun S : (RatFunc K)[X] ↦ S.coeff j) hQ_til
    rw [hscale_coeff, Polynomial.coeff_map] at hcoeff_eq
    simp only [hj, ↓reduceIte] at hcoeff_eq
    have hle := hshift_deg (Q.coeff j) (Q_til.coeff j) ((Q.natDegree - j) * M) hcoeff_eq.symm
    exact le_trans hle (Nat.mul_le_mul_right M (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.natDegree_zero]
    exact Nat.zero_le _

/-- **Irreducibility specialization certificate**: if `P(x, Y) ∈ Ω[x][Y]` is monic in `Y` of
degree `n ≥ 1` and irreducible over `RatFunc Ω`, then there exists a finite subset `S_irr ⊆ Ω`
such that for any subring `A ⊆ Ω` containing `S_irr` and all coefficients of `P`, and any ring
homomorphism `σ : A →+* k` to a field `k`, the specialized polynomial `σ(P) ∈ k[x][Y]` is
irreducible over `RatFunc k`. -/
theorem exists_irreducible_spec_cert {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (P : (Polynomial Ω)[X]) (hP_monic : P.Monic) (hP_pos : 1 ≤ P.natDegree)
    (hP_irr : Irreducible (P.map (algebraMap (Polynomial Ω) (RatFunc Ω)))) :
    ∃ (S_irr : Finset Ω),
      ∀ {k : Type u} [Field k] {A : Subring Ω}
        (_ : ∀ c ∈ S_irr, c ∈ A)
        (hP_mem : ∀ i j, (P.coeff i).coeff j ∈ A)
        (σ : A →+* k),
        let liftP : (Polynomial A)[X] :=
          ∑ i ∈ Finset.range (P.natDegree + 1),
            Polynomial.C (∑ j ∈ Finset.range ((P.coeff i).natDegree + 1),
              Polynomial.C (⟨(P.coeff i).coeff j, hP_mem i j⟩ : A) * Polynomial.X ^ j) *
            Polynomial.X ^ i
        let P_k : (Polynomial k)[X] := liftP.map (Polynomial.mapRingHom σ)
        P_k.Monic ∧ P_k.natDegree = P.natDegree ∧
          Irreducible (P_k.map (algebraMap (Polynomial k) (RatFunc k))) := by
  classical
  let n := P.natDegree
  let M : ℕ := Finset.univ.sup fun i : Fin (n + 1) ↦ (P.coeff i.1).natDegree
  have hPM : ∀ i : ℕ, (P.coeff i).natDegree ≤ M := fun i ↦ by
    by_cases hi : i < n + 1
    · exact Finset.le_sup (f := fun j : Fin (n + 1) ↦ (P.coeff j.1).natDegree)
        (Finset.mem_univ ⟨i, hi⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.natDegree_zero]
      exact Nat.zero_le _
  let B : ℕ := n * M + 1
  let varCount : ℕ := n * B
  let eVar : Fin n × Fin B ≃ Fin varCount := finProdFinEquiv
  let eqCount : ℕ := n * (2 * B)
  let eEq : Fin n × Fin (2 * B) ≃ Fin eqCount := finProdFinEquiv
  let mkPoly : ∀ (d : Fin (n - 1)), Fin eqCount → MvPolynomial (Fin varCount) Ω := fun d idx ↦
    let d₁ := d.1 + 1
    let d₂ := n - d₁
    let it := eEq.symm idx
    let i := it.1.1
    let t := it.2.1
    let coeffQ1 : ℕ → ℕ → MvPolynomial (Fin varCount) Ω := fun a s ↦
      if ha : a < d₁ then
        if hs : s < B then MvPolynomial.X (eVar (⟨a, by omega⟩, ⟨s, hs⟩)) else 0
      else if a = d₁ ∧ s = 0 then 1 else 0
    let coeffQ2 : ℕ → ℕ → MvPolynomial (Fin varCount) Ω := fun b s ↦
      if hb : b < d₂ then
        if hs : s < B then MvPolynomial.X (eVar (⟨d₁ + b, by omega⟩, ⟨s, hs⟩)) else 0
      else if b = d₂ ∧ s = 0 then 1 else 0
    (∑ a ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (t + 1),
        coeffQ1 a s * coeffQ2 (i - a) (t - s)) -
      MvPolynomial.C ((P.coeff i).coeff t)
  have hno_sol : ∀ d : Fin (n - 1), ∀ x : Fin varCount → Ω,
      ¬ ∀ idx : Fin eqCount, MvPolynomial.aeval x (mkPoly d idx) = 0 := by
    intro d x hx
    let d₁ := d.1 + 1
    let d₂ := n - d₁
    have hd1 : 1 ≤ d₁ := Nat.succ_le_succ (Nat.zero_le _)
    have hd2 : 1 ≤ d₂ := by omega
    have hdsum : d₁ + d₂ = n := by omega
    let Q₁ : (Polynomial Ω)[X] :=
      Polynomial.X ^ d₁ + ∑ a : Fin d₁,
        Polynomial.C (∑ s : Fin B, Polynomial.C (x (eVar (⟨a.1, by omega⟩, s))) *
          Polynomial.X ^ s.1) * Polynomial.X ^ a.1
    let Q₂ : (Polynomial Ω)[X] :=
      Polynomial.X ^ d₂ + ∑ b : Fin d₂,
        Polynomial.C (∑ s : Fin B, Polynomial.C (x (eVar (⟨d₁ + b.1, by omega⟩, s))) *
          Polynomial.X ^ s.1) * Polynomial.X ^ b.1
    have hQ1_mon : Q₁.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d₁)).mpr fun a _ ↦ ?_
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le a.1 _) (WithBot.coe_lt_coe.mpr a.2)
    have hQ2_mon : Q₂.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d₂)).mpr fun b _ ↦ ?_
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le b.1 _) (WithBot.coe_lt_coe.mpr b.2)
    have hQ1_deg : Q₁.natDegree = d₁ := by
      have hlt : (∑ a : Fin d₁, Polynomial.C (∑ s : Fin B,
          Polynomial.C (x (eVar (⟨a.1, by omega⟩, s))) * Polynomial.X ^ s.1) *
          Polynomial.X ^ a.1).natDegree < d₁ := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨by omega, fun a _ ↦ lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) a.2⟩
      have hlt' : (∑ a : Fin d₁, Polynomial.C (∑ s : Fin B,
          Polynomial.C (x (eVar (⟨a.1, by omega⟩, s))) * Polynomial.X ^ s.1) *
          Polynomial.X ^ a.1).natDegree < (Polynomial.X ^ d₁ : (Polynomial Ω)[X]).natDegree := by
        rwa [Polynomial.natDegree_X_pow]
      have h := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt'
      rwa [Polynomial.natDegree_X_pow] at h
    have hQ2_deg : Q₂.natDegree = d₂ := by
      have hlt : (∑ b : Fin d₂, Polynomial.C (∑ s : Fin B,
          Polynomial.C (x (eVar (⟨d₁ + b.1, by omega⟩, s))) * Polynomial.X ^ s.1) *
          Polynomial.X ^ b.1).natDegree < d₂ := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨by omega, fun b _ ↦ lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) b.2⟩
      have hlt' : (∑ b : Fin d₂, Polynomial.C (∑ s : Fin B,
          Polynomial.C (x (eVar (⟨d₁ + b.1, by omega⟩, s))) * Polynomial.X ^ s.1) *
          Polynomial.X ^ b.1).natDegree < (Polynomial.X ^ d₂ : (Polynomial Ω)[X]).natDegree := by
        rwa [Polynomial.natDegree_X_pow]
      have h := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt'
      rwa [Polynomial.natDegree_X_pow] at h
    have hQ1_coeff : ∀ a s : ℕ, (Q₁.coeff a).coeff s =
        if ha : a < d₁ then
          if hs : s < B then x (eVar (⟨a, by omega⟩, ⟨s, hs⟩)) else 0
        else if a = d₁ ∧ s = 0 then 1 else 0 := by
      intro a s
      dsimp only [Q₁]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum]
      by_cases ha : a < d₁
      · have hne : a ≠ d₁ := by omega
        simp only [ha, ↓reduceDIte, hne, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single ⟨a, ha⟩
          (fun j _ hne ↦ by
            rw [Polynomial.coeff_C_mul_X_pow]
            have : a ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [this])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, coeff_finset_sum]
        by_cases hs : s < B
        · simp only [hs, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨s, hs⟩
            (fun j _ hne ↦ by
              have : s ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
              simp [this])
            (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
          simp
        · simp only [hs, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have : s ≠ j.1 := by omega
          simp [this]
      · simp only [ha, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun j _ ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]
          have : a ≠ j.1 := by omega
          simp [this], add_zero]
        by_cases hae : a = d₁
        · subst hae; simp [Polynomial.coeff_one]
        · simp [hae]
    have hQ2_coeff : ∀ b s : ℕ, (Q₂.coeff b).coeff s =
        if hb : b < d₂ then
          if hs : s < B then x (eVar (⟨d₁ + b, by omega⟩, ⟨s, hs⟩)) else 0
        else if b = d₂ ∧ s = 0 then 1 else 0 := by
      intro b s
      dsimp only [Q₂]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum]
      by_cases hb : b < d₂
      · have hne : b ≠ d₂ := by omega
        simp only [hb, ↓reduceDIte, hne, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single ⟨b, hb⟩
          (fun j _ hne ↦ by
            rw [Polynomial.coeff_C_mul_X_pow]
            have : b ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [this])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, coeff_finset_sum]
        by_cases hs : s < B
        · simp only [hs, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨s, hs⟩
            (fun j _ hne ↦ by
              have : s ≠ j.1 := fun h ↦ hne (Fin.ext h.symm)
              simp [this])
            (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
          simp
        · simp only [hs, ↓reduceDIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have : s ≠ j.1 := by omega
          simp [this]
      · simp only [hb, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun j _ ↦ by
          rw [Polynomial.coeff_C_mul_X_pow]
          have : b ≠ j.1 := by omega
          simp [this], add_zero]
        by_cases hbe : b = d₂
        · subst hbe; simp [Polynomial.coeff_one]
        · simp [hbe]
    have hmul_eq : Q₁ * Q₂ = P := by
      ext i t
      by_cases hi : i < n
      · by_cases ht : t < 2 * B
        · have h0 := hx (eEq (⟨i, hi⟩, ⟨t, ht⟩))
          dsimp only [mkPoly] at h0
          rw [Equiv.symm_apply_apply, map_sub, MvPolynomial.aeval_C, map_sum, sub_eq_zero] at h0
          simp only [Algebra.algebraMap_self, RingHom.id_apply] at h0
          rw [Polynomial.coeff_mul, coeff_finset_sum,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← h0]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [map_mul, hQ1_coeff, hQ2_coeff]
          dsimp only [d₁, d₂]
          congr 1
          · by_cases ha : a < d.1 + 1
            · by_cases hsB : s < B
              · simp only [ha, hsB, ↓reduceDIte, MvPolynomial.aeval_X]
              · simp only [ha, hsB, ↓reduceDIte, map_zero]
            · by_cases hae : a = d.1 + 1 ∧ s = 0
              · simp only [ha, ↓reduceDIte]; simp only [hae, and_self, ↓reduceIte, map_one]
              · simp only [ha, ↓reduceDIte]; simp only [hae, ↓reduceIte, map_zero]
          · by_cases hb : i - a < n - (d.1 + 1)
            · by_cases hsB : t - s < B
              · simp only [hb, hsB, ↓reduceDIte, MvPolynomial.aeval_X]
              · simp only [hb, hsB, ↓reduceDIte, map_zero]
            · by_cases hbe : i - a = n - (d.1 + 1) ∧ t - s = 0
              · simp only [hb, ↓reduceDIte]; simp only [hbe, and_self, ↓reduceIte, map_one]
              · simp only [hb, ↓reduceDIte]; simp only [hbe, ↓reduceIte, map_zero]
        · have hP0 : (P.coeff i).coeff t = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPM i) (by
              have : M ≤ n * M := Nat.le_mul_of_pos_left M hP_pos; omega))
          rw [hP0, Polynomial.coeff_mul, coeff_finset_sum]
          refine Finset.sum_eq_zero fun ab _ ↦ ?_
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun st hst ↦ ?_
          have hsum : st.1 + st.2 = t := Finset.mem_antidiagonal.mp hst
          by_cases hs1 : st.1 < B
          · have hs2 : ¬ st.2 < B := by omega
            have hne0 : st.2 ≠ 0 := by omega
            have hq0 : (Q₂.coeff ab.2).coeff st.2 = 0 := by
              rw [hQ2_coeff]
              by_cases hb : ab.2 < d₂
              · simp only [hb, hs2, ↓reduceDIte]
              · have hnot : ¬ (ab.2 = d₂ ∧ st.2 = 0) := fun h ↦ hne0 h.2
                simp only [hb, hnot, ↓reduceDIte, ↓reduceIte]
            rw [hq0, mul_zero]
          · have hne0 : st.1 ≠ 0 := by omega
            have hq0 : (Q₁.coeff ab.1).coeff st.1 = 0 := by
              rw [hQ1_coeff]
              by_cases ha : ab.1 < d₁
              · simp only [ha, hs1, ↓reduceDIte]
              · have hnot : ¬ (ab.1 = d₁ ∧ st.1 = 0) := fun h ↦ hne0 h.2
                simp only [ha, hnot, ↓reduceDIte, ↓reduceIte]
            rw [hq0, zero_mul]
      · by_cases hie : i = n
        · subst hie
          have hmon_mul : (Q₁ * Q₂).Monic := hQ1_mon.mul hQ2_mon
          have hdeg_mul : (Q₁ * Q₂).natDegree = n := by
            rw [hQ1_mon.natDegree_mul hQ2_mon, hQ1_deg, hQ2_deg, hdsum]
          have h1 : (Q₁ * Q₂).coeff n = 1 := by rw [← hdeg_mul]; exact hmon_mul.coeff_natDegree
          have h2 : P.coeff n = 1 := hP_monic.coeff_natDegree
          rw [h1, h2]
        · have hdeg_mul : (Q₁ * Q₂).natDegree = n := by
            rw [hQ1_mon.natDegree_mul hQ2_mon, hQ1_deg, hQ2_deg, hdsum]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q₁ * Q₂).natDegree < i),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
    have hred : ¬ Irreducible (P.map (algebraMap (Polynomial Ω) (RatFunc Ω))) := by
      intro hirr
      have hfac : P.map (algebraMap (Polynomial Ω) (RatFunc Ω)) =
          Q₁.map (algebraMap (Polynomial Ω) (RatFunc Ω)) *
          Q₂.map (algebraMap (Polynomial Ω) (RatFunc Ω)) := by
        rw [← Polynomial.map_mul, hmul_eq]
      rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
      · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
        rw [hQ1_mon.natDegree_map, hQ1_deg] at hdeg0; omega
      · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
        rw [hQ2_mon.natDegree_map, hQ2_deg] at hdeg0; omega
    exact hred hP_irr
  choose Qcert hQcert using fun d : Fin (n - 1) ↦ exists_nullstellensatz_cert (mkPoly d) (hno_sol d)
  let S_irr : Finset Ω :=
    Finset.univ.biUnion fun d : Fin (n - 1) ↦
      Finset.univ.biUnion fun idx : Fin eqCount ↦
        (Qcert d idx).support.image (Qcert d idx).coeff
  refine ⟨S_irr, ?_⟩
  intro k _ A hS hP_mem σ liftP P_k
  have hPk_coeff : ∀ i j : ℕ, (P_k.coeff i).coeff j =
      if hi : i < n + 1 then
        if hj : j < (P.coeff i).natDegree + 1 then σ ⟨(P.coeff i).coeff j, hP_mem i j⟩ else 0
      else 0 := by
    intro i j
    dsimp only [P_k, liftP]
    rw [Polynomial.coeff_map]
    change ((liftP.coeff i).map σ).coeff j = _
    rw [Polynomial.coeff_map, coeff_finset_sum]
    by_cases hi : i < n + 1
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single i
        (fun a _ hne ↦ by rw [Polynomial.coeff_C_mul_X_pow]; simp [hne.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr hi) hnot)]
      simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte, coeff_finset_sum]
      by_cases hj : j < (P.coeff i).natDegree + 1
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_single j
          (fun b _ hne ↦ by simp [hne.symm])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hj) hnot)]
        simp
      · simp only [hj, ↓reduceDIte]
        rw [Finset.sum_eq_zero fun b hb ↦ by
          have hlt : b < (P.coeff i).natDegree + 1 := Finset.mem_range.mp hb
          have hne : j ≠ b := by omega
          simp [hne], map_zero]
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_zero fun a ha ↦ by
        rw [Polynomial.coeff_C_mul_X_pow]
        have hlt : a < n + 1 := Finset.mem_range.mp ha
        have hne : i ≠ a := by omega
        simp [hne], Polynomial.coeff_zero, map_zero]
  have hPk_coeff_all : ∀ i j : ℕ, (P_k.coeff i).coeff j = σ ⟨(P.coeff i).coeff j, hP_mem i j⟩ := by
    intro i j
    rw [hPk_coeff]
    by_cases hi : i < n + 1
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j < (P.coeff i).natDegree + 1
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        have h0 : (P.coeff i).coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hsub : (⟨(P.coeff i).coeff j, hP_mem i j⟩ : A) = 0 := Subtype.ext h0
        rw [hsub, map_zero]
    · simp only [hi, ↓reduceDIte]
      have h0 : (P.coeff i).coeff j = 0 := by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
          Polynomial.coeff_zero]
      have hsub : (⟨(P.coeff i).coeff j, hP_mem i j⟩ : A) = 0 := Subtype.ext h0
      rw [hsub, map_zero]
  have hPk_deg_le : P_k.natDegree ≤ n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    ext j
    rw [hPk_coeff]
    have hnot : ¬ i < n + 1 := by omega
    simp [hnot]
  have hPk_top : P_k.coeff n = 1 := by
    ext j
    rw [hPk_coeff_all n j]
    have hPn : P.coeff n = 1 := hP_monic.coeff_natDegree
    by_cases hj : j = 0
    · subst hj
      have hval : (P.coeff n).coeff 0 = 1 := by rw [hPn, (AddMonoidAlgebra.coeff_one_zero (M := ℕ))]
      have h1 : (⟨(P.coeff n).coeff 0, hP_mem n 0⟩ : A) = 1 := Subtype.ext hval
      rw [h1, map_one, (AddMonoidAlgebra.coeff_one_zero (M := ℕ))]
    · have hval : (P.coeff n).coeff j = 0 := by
        rw [hPn, Polynomial.coeff_one]; simp [hj]
      have h0 : (⟨(P.coeff n).coeff j, hP_mem n j⟩ : A) = 0 := Subtype.ext hval
      rw [h0, map_zero, Polynomial.coeff_one]; simp [hj]
  have hPk_deg : P_k.natDegree = n :=
    le_antisymm hPk_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hPk_top]; exact one_ne_zero))
  have hPk_monic : P_k.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPk_deg, hPk_top]
  have hPk_M : ∀ i : ℕ, (P_k.coeff i).natDegree ≤ M := fun i ↦ by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
    rw [hPk_coeff_all]
    have h0 : (P.coeff i).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPM i) hj)
    have hsub : (⟨(P.coeff i).coeff j, hP_mem i j⟩ : A) = 0 := Subtype.ext h0
    rw [hsub, map_zero]
  refine ⟨hPk_monic, hPk_deg, ?_⟩
  rw [← Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k) hPk_monic]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · by_cases ha0 : a.natDegree = 0
    · left
      have ha_mon : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hPk_monic.leadingCoeff]
      have ha_unit : IsUnit (a.coeff 0) := by
        rw [← ha0, ← Polynomial.leadingCoeff]
        exact isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, ha_mon⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      exact Polynomial.isUnit_C.mpr ha_unit
    · by_cases hb0 : b.natDegree = 0
      · right
        have hb_mon : a.leadingCoeff * b.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hab, hPk_monic.leadingCoeff]
        have hb_unit : IsUnit (b.coeff 0) := by
          rw [← hb0, ← Polynomial.leadingCoeff]
          exact isUnit_iff_exists_inv'.mpr ⟨a.leadingCoeff, hb_mon⟩
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        exact Polynomial.isUnit_C.mpr hb_unit
      · exfalso
        have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hab, hPk_monic.leadingCoeff]
        obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
        let Q₁ : (Polynomial k)[X] := Polynomial.C (↑u⁻¹ : Polynomial k) * a
        let Q₂ : (Polynomial k)[X] := Polynomial.C (↑u : Polynomial k) * b
        have hQ12 : Q₁ * Q₂ = P_k := by
          dsimp only [Q₁, Q₂]
          calc Polynomial.C (↑u⁻¹ : Polynomial k) * a * (Polynomial.C (↑u : Polynomial k) * b)
              = Polynomial.C ((↑u⁻¹ : Polynomial k) * (↑u : Polynomial k)) * (a * b) := by
                rw [Polynomial.C_mul]; ring
            _ = P_k := by rw [Units.inv_mul, Polynomial.C_1, one_mul, hab]
        have hQ1_mon : Q₁.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            ← hu, Units.inv_mul]
        have hQ2_mon : Q₂.Monic := by
          have hb_lc : b.leadingCoeff = (↑u⁻¹ : Polynomial k) := by
            have h := congrArg ((↑u⁻¹ : Polynomial k) * ·) hlc
            rw [← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_one] at h; exact h
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            hb_lc, Units.mul_inv]
        have hQ1_deg : 1 ≤ Q₁.natDegree := by
          rw [Polynomial.natDegree_C_mul (Units.ne_zero u⁻¹)]; omega
        have hQ2_deg : 1 ≤ Q₂.natDegree := by
          rw [Polynomial.natDegree_C_mul (Units.ne_zero u)]; omega
        have hsum_deg : Q₁.natDegree + Q₂.natDegree = n := by
          rw [← hQ1_mon.natDegree_mul hQ2_mon, hQ12, hPk_deg]
        let d : Fin (n - 1) := ⟨Q₁.natDegree - 1, by omega⟩
        have hd1 : d.1 + 1 = Q₁.natDegree := by dsimp only [d]; omega
        have hd2 : n - (d.1 + 1) = Q₂.natDegree := by dsimp only [d]; omega
        have hQ1_B : ∀ j, (Q₁.coeff j).natDegree < B := fun j ↦
          Nat.lt_succ_of_le (hPk_deg ▸ monic_factor_xDegree_bound hPk_monic hQ1_mon
            ⟨Q₂, hQ12.symm⟩ hPk_M j)
        have hQ2_B : ∀ j, (Q₂.coeff j).natDegree < B := fun j ↦
          Nat.lt_succ_of_le (hPk_deg ▸ monic_factor_xDegree_bound hPk_monic hQ2_mon
            ⟨Q₁, by rw [mul_comm, hQ12]⟩ hPk_M j)
        let pt : Fin varCount → k := fun idx ↦
          let ab := eVar.symm idx
          if ab.1.1 < d.1 + 1 then (Q₁.coeff ab.1.1).coeff ab.2.1
          else (Q₂.coeff (ab.1.1 - (d.1 + 1))).coeff ab.2.1
        have hlift_mv : ∀ (f : MvPolynomial (Fin varCount) Ω),
            (∀ m ∈ f.support, f.coeff m ∈ A) →
            ∃ fA : MvPolynomial (Fin varCount) A, MvPolynomial.map A.subtype fA = f := fun f hf ↦ by
          let fA : MvPolynomial (Fin varCount) A :=
            ∑ m ∈ f.support.attach,
              MvPolynomial.monomial m.1 ⟨f.coeff m.1, hf m.1 m.2⟩
          refine ⟨fA, ?_⟩
          ext m
          rw [MvPolynomial.coeff_map]
          dsimp only [fA]
          rw [MvPolynomial.coeff_sum]
          by_cases hm : m ∈ f.support
          · rw [Finset.sum_eq_single ⟨m, hm⟩
              (fun j _ hne ↦ by
                rw [MvPolynomial.coeff_monomial]
                have : j.1 ≠ m := fun h ↦ hne (Subtype.ext h)
                simp [this])
              (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
            simp
          · rw [Finset.sum_eq_zero fun j _ ↦ by
              rw [MvPolynomial.coeff_monomial]
              have : j.1 ≠ m := fun h ↦ hm (h ▸ j.2)
              simp [this], map_zero]
            exact (MvPolynomial.notMem_support_iff.mp hm).symm
        choose QcertA hQcertA using fun idx : Fin eqCount ↦ hlift_mv (Qcert d idx) fun m hm ↦
          hS _ (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d,
            Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_image_of_mem _ hm⟩⟩)
        let mkPolyA : Fin eqCount → MvPolynomial (Fin varCount) A := fun idx ↦
          let d₁ := d.1 + 1
          let d₂ := n - d₁
          let it := eEq.symm idx
          let i := it.1.1
          let t := it.2.1
          let coeffQ1 : ℕ → ℕ → MvPolynomial (Fin varCount) A := fun a s ↦
            if ha : a < d₁ then
              if hs : s < B then MvPolynomial.X (eVar (⟨a, by omega⟩, ⟨s, hs⟩)) else 0
            else if a = d₁ ∧ s = 0 then 1 else 0
          let coeffQ2 : ℕ → ℕ → MvPolynomial (Fin varCount) A := fun b s ↦
            if hb : b < d₂ then
              if hs : s < B then MvPolynomial.X (eVar (⟨d₁ + b, by omega⟩, ⟨s, hs⟩)) else 0
            else if b = d₂ ∧ s = 0 then 1 else 0
          (∑ a ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (t + 1),
              coeffQ1 a s * coeffQ2 (i - a) (t - s)) -
            MvPolynomial.C ⟨(P.coeff i).coeff t, hP_mem i t⟩
        have hmkA : ∀ idx, MvPolynomial.map A.subtype (mkPolyA idx) = mkPoly d idx := fun idx ↦ by
          dsimp only [mkPolyA, mkPoly]
          rw [map_sub, MvPolynomial.map_C, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_mul]
          congr 1 <;> (split_ifs <;> simp)
        have hcertA : ∑ idx : Fin eqCount, QcertA idx * mkPolyA idx = 1 := by
          apply MvPolynomial.map_injective A.subtype Subtype.val_injective
          rw [map_sum, map_one]
          refine (Finset.sum_congr rfl fun idx _ ↦ ?_).trans (hQcert d)
          rw [map_mul, hQcertA idx, hmkA idx]
        have heval0 : ∀ idx : Fin eqCount,
            MvPolynomial.eval₂Hom σ pt (mkPolyA idx) = 0 := fun idx ↦ by
          dsimp only [mkPolyA]
          let it := eEq.symm idx
          let i := it.1.1
          let t := it.2.1
          rw [map_sub, MvPolynomial.eval₂Hom_C, map_sum, sub_eq_zero,
            ← hPk_coeff_all i t, ← hQ12, Polynomial.coeff_mul, coeff_finset_sum,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_sum, Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_mul]
          congr 1
          · split_ifs with ha hs hae
            · simp only [MvPolynomial.eval₂Hom_X', pt, Equiv.symm_apply_apply, ha, ↓reduceIte]
            · rw [map_zero]
              exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hQ1_B a)
                (by omega))).symm
            · rw [map_one, hae.1, hae.2, hd1, hQ1_mon.coeff_natDegree,
                (AddMonoidAlgebra.coeff_one_zero (M := ℕ))]
            · rw [map_zero]
              by_cases h1 : a = d.1 + 1
              · have hs0 : s ≠ 0 := fun h0 ↦ hae ⟨h1, h0⟩
                rw [h1, hd1, hQ1_mon.coeff_natDegree, Polynomial.coeff_one]; simp [hs0]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q₁.natDegree < a),
                  Polynomial.coeff_zero]
          · split_ifs with hb hs hbe
            · simp only [MvPolynomial.eval₂Hom_X', pt, Equiv.symm_apply_apply]
              have hnot : ¬ (d.1 + 1 + ((eEq.symm idx).1.1 - a) < d.1 + 1) := by omega
              simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
              rfl
            · rw [map_zero]
              dsimp only [it, i, t]
              exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le
                (hQ2_B ((eEq.symm idx).1.1 - a)) (by omega))).symm
            · rw [map_one, hbe.1, hbe.2, hd2, hQ2_mon.coeff_natDegree,
                (AddMonoidAlgebra.coeff_one_zero (M := ℕ))]
            · rw [map_zero]
              dsimp only [it, i, t]
              by_cases h2 : (eEq.symm idx).1.1 - a = n - (d.1 + 1)
              · have hs0 : (eEq.symm idx).2.1 - s ≠ 0 := fun h0 ↦ hbe ⟨h2, h0⟩
                rw [h2, hd2, hQ2_mon.coeff_natDegree, Polynomial.coeff_one]; simp [hs0]
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                  (by omega : Q₂.natDegree < (eEq.symm idx).1.1 - a),
                  Polynomial.coeff_zero]
        have h10 := congrArg (MvPolynomial.eval₂Hom σ pt) hcertA
        rw [map_sum, map_one] at h10
        have h0 : ∑ idx : Fin eqCount,
            MvPolynomial.eval₂Hom σ pt (QcertA idx * mkPolyA idx) = 0 :=
          Finset.sum_eq_zero fun idx _ ↦ by rw [map_mul, heval0 idx, mul_zero]
        exact zero_ne_one (h0.symm.trans h10)

/-- **Exact kernel dimension under ring specialization**: if `M : Matrix (Fin p) (Fin q) A` has an
`r × r` submatrix whose determinant maps to a unit under `σ : A →+* k`, and `q - r` kernel vectors
`V : Fin (q - r) → Fin q → A` whose `(q - r) × (q - r)` submatrix also has invertible image under
`σ`, then `Module.finrank k (LinearMap.ker (M.map σ).mulVecLin) = q - r`. -/
theorem matrix_kernel_finrank_eq_of_spec {A k : Type*} [CommRing A] [Field k] (σ : A →+* k)
    {p q r : ℕ} (hrq : r ≤ q) (M : Matrix (Fin p) (Fin q) A)
    (rowsR : Fin r → Fin p) (colsR : Fin r → Fin q)
    (hdetR : σ (M.submatrix rowsR colsR).det ≠ 0)
    (V : Fin (q - r) → Fin q → A)
    (hVker : ∀ j : Fin (q - r), M.mulVec (V j) = 0)
    (colsK : Fin (q - r) → Fin q)
    (hdetK : σ (Matrix.of fun j i : Fin (q - r) ↦ V j (colsK i)).det ≠ 0) :
    Module.finrank k (LinearMap.ker (M.map σ).mulVecLin) = q - r := by
  classical
  let Mk : Matrix (Fin p) (Fin q) k := M.map σ
  have hVk_li : LinearIndependent k (fun j : Fin (q - r) ↦ fun i : Fin q ↦ σ (V j i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let Kmat : Matrix (Fin (q - r)) (Fin (q - r)) k :=
      Matrix.of fun i j ↦ σ (V j (colsK i))
    have hKdet : Kmat.det ≠ 0 := by
      have htr : Kmat = ((Matrix.of fun j i : Fin (q - r) ↦ V j (colsK i)).map σ)ᵀ := by
        ext i j; rfl
      rw [htr, Matrix.det_transpose]
      change (RingHom.mapMatrix σ (Matrix.of fun j i : Fin (q - r) ↦ V j (colsK i))).det ≠ 0
      rw [← RingHom.map_det]
      exact hdetK
    have hKmul : Kmat.mulVec c = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hci := congrFun hc (colsK i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      simpa only [Kmat, Matrix.of_apply, mul_comm] using hci
    have hc0 : c = 0 := by
      have h := congrArg (Kmat⁻¹.mulVec) hKmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Kmat (isUnit_iff_ne_zero.mpr hKdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
    intro j; exact congrFun hc0 j
  have hVk_mem : ∀ j : Fin (q - r), (fun i : Fin q ↦ σ (V j i)) ∈ LinearMap.ker Mk.mulVecLin := by
    intro j
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    have h0 := congrArg σ (congrFun (hVker j) i)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at h0 ⊢
    exact h0
  have hge : q - r ≤ Module.finrank k (LinearMap.ker Mk.mulVecLin) := by
    have hspan : Submodule.span k (Set.range fun j : Fin (q - r) ↦ fun i : Fin q ↦ σ (V j i)) ≤
        LinearMap.ker Mk.mulVecLin := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hVk_mem j)
    have h := Submodule.finrank_mono hspan
    rwa [finrank_span_eq_card hVk_li, Fintype.card_fin] at h
  have hR_li : LinearIndependent k (fun j : Fin r ↦ fun i : Fin p ↦ Mk i (colsR j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let Rmat : Matrix (Fin r) (Fin r) k := (M.submatrix rowsR colsR).map σ
    have hRdet : Rmat.det ≠ 0 := by
      change (RingHom.mapMatrix σ (M.submatrix rowsR colsR)).det ≠ 0
      rw [← RingHom.map_det]; exact hdetR
    have hRmul : Rmat.mulVec c = 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hci := congrFun hc (rowsR i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      simpa only [Rmat, Matrix.map_apply, Matrix.submatrix_apply, Mk, mul_comm] using hci
    have hc0 : c = 0 := by
      have h := congrArg (Rmat⁻¹.mulVec) hRmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Rmat (isUnit_iff_ne_zero.mpr hRdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
    intro j; exact congrFun hc0 j
  have hR_le : r ≤ Module.finrank k (LinearMap.range Mk.mulVecLin) := by
    have hspan : Submodule.span k (Set.range fun j : Fin r ↦ fun i : Fin p ↦ Mk i (colsR j)) ≤
        LinearMap.range Mk.mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single (colsR j) 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h := Submodule.finrank_mono hspan
    rwa [finrank_span_eq_card hR_li, Fintype.card_fin] at h
  have hrn := LinearMap.finrank_range_add_finrank_ker Mk.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  change Module.finrank k (LinearMap.ker Mk.mulVecLin) = q - r
  omega

end NullstellensatzSpec

end AlgebraicGeometry
