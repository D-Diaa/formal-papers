module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.FiberFiltration
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.BaseQuotBridge

import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.BaseQuotLinearity
import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.GradedSlice

/-!
# Graded Slice Lifting for Linear Hypersurface Quotients

This module lifts the graded generalized slice structure on `GradedFiberQuot Q d c f` to a
polynomial slice of `BaseQuot Q f`, producing a coordinate polynomial factorization of `f` over
`FractionRing (MvPolynomial σ K)` and deriving a contradiction when `f` is neither linearizable
nor contained in a coordinate subalgebra.
-/

public section

namespace MvPolynomial

open PaperLib.MvPolynomial
open Algebra Algebra.HigherDerivation

section Helpers

variable {K : Type*} [Field K]

private lemma isDomain_gradedFiberQuot {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0)
    (d : ℕ) {c : K} (hc : c ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) :
    IsDomain (GradedFiberQuot Q d c f) :=
  isDomain_quotient_linearHypersurface
    (fiberCoeff_ne_zero hQ d (b := Polynomial.C c) (by simpa using hc))
    (exists_mem_support_ne_zero_of_irreducible hf) _

private lemma aeval_map_eq {A₁ A₂ R' : Type*} [CommRing A₁] [CommRing A₂] [CommRing R']
    [Algebra A₁ R'] [Algebra A₂ R'] (f : A₁ →+* A₂)
    (hf : ∀ a, algebraMap A₂ R' (f a) = algebraMap A₁ R' a) (t : R') (P : Polynomial A₁) :
    Polynomial.aeval (R := A₂) t (P.map f) = Polynomial.aeval (R := A₁) t P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [Polynomial.map_add, map_add, map_add, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X, hf]

private lemma aeval_injective_fractionRing {A R' : Type*} [CommRing A] [IsDomain A]
    [CommRing R'] [Algebra K A] [Algebra K R'] (E : Subalgebra K R')
    (φ : A →ₐ[K] R') (hφ_inj : Function.Injective φ) (hφ_E : ∀ a : A, φ a ∈ E)
    (t : R') (ht_E : Function.Injective (Polynomial.aeval (R := E) t))
    [Algebra (FractionRing A) R']
    (hFR : ∀ a : A, algebraMap (FractionRing A) R' (algebraMap A (FractionRing A) a) = φ a) :
    Function.Injective (Polynomial.aeval (R := FractionRing A) t) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hclear : ∀ Q : Polynomial (FractionRing A), ∃ d₀ : A, d₀ ≠ 0 ∧
      ∃ Q₀ : Polynomial A,
        Q₀.map (algebraMap A (FractionRing A)) =
          Polynomial.C (algebraMap A (FractionRing A) d₀) * Q := fun Q ↦ by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨d₁, hd₁, p₀, hp₀⟩ := ihp
      obtain ⟨d₂, hd₂, q₀, hq₀⟩ := ihq
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, Polynomial.C d₂ * p₀ + Polynomial.C d₁ * q₀, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, hp₀, hq₀, map_mul, Polynomial.C_mul]
      ring
    | monomial n z =>
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
      have hb0 : algebraMap A (FractionRing A) b ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero hb (IsFractionRing.injective A _ (h0.trans (map_zero _).symm))
      refine ⟨b, nonZeroDivisors.ne_zero hb, Polynomial.monomial n a, ?_⟩
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul,
        mul_div_cancel₀ _ hb0]
  obtain ⟨d₀, hd₀, Q₀, hQ₀⟩ := hclear P
  let φE : A →+* E := (φ.codRestrict E hφ_E).toRingHom
  have hφE_inj : Function.Injective φE := fun a₁ a₂ h ↦ hφ_inj (congr_arg Subtype.val h)
  have hev : ∀ q : Polynomial A, Polynomial.aeval (R := E) t (q.map φE) =
      Polynomial.aeval (R := FractionRing A) t (q.map (algebraMap A (FractionRing A))) := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [Polynomial.map_add, Polynomial.map_add, map_add, map_add, ihp, ihq]
    | monomial n a =>
      rw [Polynomial.map_monomial, Polynomial.map_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
        Polynomial.aeval_X, Polynomial.aeval_X]
      congr 1
      exact (hFR a).symm
  have hQ₀_E : Polynomial.aeval (R := E) t (Q₀.map φE) = 0 := by
    rw [hev Q₀, hQ₀, map_mul, hP, mul_zero]
  have hQ₀_map0 : Q₀.map φE = 0 := ht_E (hQ₀_E.trans (map_zero _).symm)
  have hQ₀_zero : Q₀ = 0 := Polynomial.map_injective φE hφE_inj
    (hQ₀_map0.trans (Polynomial.map_zero _).symm)
  rw [hQ₀_zero, Polynomial.map_zero] at hQ₀
  have hd₀_C : Polynomial.C (algebraMap A (FractionRing A) d₀) ≠ 0 := fun h0 ↦
    hd₀ (IsFractionRing.injective A _ ((Polynomial.C_eq_zero.mp h0).trans (map_zero _).symm))
  exact (mul_eq_zero.mp hQ₀.symm).resolve_left hd₀_C

private lemma clear_poly_denom_mem_range {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
    (C₀ : Subalgebra K A) (polyOf : A →ₐ[K] Polynomial (FractionRing C₀))
    (hpolyOf_C₀ : ∀ u : C₀, polyOf u.1 = Polynomial.C (algebraMap C₀ (FractionRing C₀) u))
    (a_base : A) (b_base : C₀) (hb_base_ne : b_base ≠ 0)
    (hpolyOf_a_base :
      polyOf a_base = Polynomial.C (algebraMap C₀ (FractionRing C₀) b_base) * Polynomial.X)
    (P : Polynomial (FractionRing C₀)) :
    ∃ cP : C₀, cP ≠ 0 ∧
      Polynomial.C (algebraMap C₀ (FractionRing C₀) cP) * P ∈ polyOf.range := by
  classical
  let E' := FractionRing C₀
  have hcoeff : ∀ j : ℕ, ∃ (num den : C₀), den ≠ 0 ∧
      algebraMap C₀ E' den * P.coeff j = algebraMap C₀ E' num := fun j ↦ by
    obtain ⟨num, den, hden, hj⟩ := IsFractionRing.div_surjective (A := C₀) (P.coeff j)
    refine ⟨num, den, nonZeroDivisors.ne_zero hden, ?_⟩
    rw [← hj, mul_comm, div_mul_cancel₀ _ (fun h0 ↦ nonZeroDivisors.ne_zero hden
      (IsFractionRing.injective C₀ E' (h0.trans (map_zero _).symm)))]
  let numOf : ℕ → C₀ := fun j ↦ Classical.choose (hcoeff j)
  let denOf : ℕ → C₀ := fun j ↦ Classical.choose (Classical.choose_spec (hcoeff j))
  have hden_ne : ∀ j, denOf j ≠ 0 := fun j ↦
    (Classical.choose_spec (Classical.choose_spec (hcoeff j))).1
  have hden_eq : ∀ j, algebraMap C₀ E' (denOf j) * P.coeff j = algebraMap C₀ E' (numOf j) :=
    fun j ↦ (Classical.choose_spec (Classical.choose_spec (hcoeff j))).2
  let N := P.natDegree
  let D_den : C₀ := ∏ j ∈ Finset.range (N + 1), denOf j
  have hD_den_ne : D_den ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne j
  refine ⟨D_den * b_base ^ N, mul_ne_zero hD_den_ne (pow_ne_zero N hb_base_ne), ?_⟩
  rw [P.as_sum_range, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun j hj ↦ ?_
  have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hD_split : D_den = (∏ i ∈ (Finset.range (N + 1)).erase j, denOf i) * denOf j := by
    dsimp only [D_den]
    rw [← Finset.mul_prod_erase (Finset.range (N + 1)) denOf hj, mul_comm]
  let rem : C₀ := (∏ i ∈ (Finset.range (N + 1)).erase j, denOf i) * numOf j * b_base ^ (N - j)
  refine ⟨rem.1 * a_base ^ j, ?_⟩
  change polyOf (rem.1 * a_base ^ j) = _
  rw [map_mul, map_pow, hpolyOf_C₀ rem, hpolyOf_a_base, mul_pow,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  have hC_eq : Polynomial.C (algebraMap C₀ E' (D_den * b_base ^ N)) *
      Polynomial.C (P.coeff j) =
      Polynomial.C (algebraMap C₀ E' rem) * Polynomial.C (algebraMap C₀ E' b_base) ^ j := by
    rw [← Polynomial.C_pow, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    dsimp only [rem]
    rw [hD_split]
    simp only [map_mul, map_pow]
    have hpow : algebraMap C₀ E' b_base ^ N =
        algebraMap C₀ E' b_base ^ (N - j) * algebraMap C₀ E' b_base ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    rw [hpow]
    calc
      algebraMap C₀ E' (∏ i ∈ (Finset.range (N + 1)).erase j, denOf i) *
          algebraMap C₀ E' (denOf j) *
          (algebraMap C₀ E' b_base ^ (N - j) * algebraMap C₀ E' b_base ^ j) * P.coeff j
        = algebraMap C₀ E' (∏ i ∈ (Finset.range (N + 1)).erase j, denOf i) *
            (algebraMap C₀ E' (denOf j) * P.coeff j) *
            algebraMap C₀ E' b_base ^ (N - j) * algebraMap C₀ E' b_base ^ j := by ring
      _ = _ := by rw [hden_eq j]
  calc
    Polynomial.C (algebraMap C₀ E' rem) *
        (Polynomial.C (algebraMap C₀ E' b_base) ^ j * Polynomial.X ^ j)
      = Polynomial.C (algebraMap C₀ E' rem) * Polynomial.C (algebraMap C₀ E' b_base) ^ j *
          Polynomial.X ^ j := by ring
    _ = Polynomial.C (algebraMap C₀ E' (D_den * b_base ^ N)) * Polynomial.C (P.coeff j) *
          Polynomial.X ^ j := by rw [← hC_eq]
    _ = _ := by ring

private lemma polyShift_one_C_mul_X (E' : Type*) [CommRing E'] (b : E') :
    polyShift E' 1 (Polynomial.C b * Polynomial.X) = Polynomial.C b := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, polyShift_one_X E', Polynomial.smul_eq_C_mul, mul_one]

private lemma pullback_LFI_of_injective_algHom {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (hφ_inj : Function.Injective φ)
    {D : HigherDerivation K B} (hD : D.IsLFI)
    (hD_range : ∀ u : A, ∀ n : ℕ, D n (φ u) ∈ φ.range) :
    ∃ (Ψ : HigherDerivation K A), Ψ.IsLFI ∧
      ∀ (n : ℕ) (u : A), φ (Ψ n u) = D n (φ u) := by
  classical
  let ΨFun : ℕ → A → A := fun n u ↦ Classical.choose (hD_range u n)
  have hΨFun : ∀ n u, φ (ΨFun n u) = D n (φ u) := fun n u ↦
    Classical.choose_spec (hD_range u n)
  let ΨLin : ℕ → A →ₗ[K] A := fun n ↦
    { toFun := ΨFun n
      map_add' := fun x y ↦ hφ_inj (by rw [map_add, hΨFun, hΨFun, hΨFun, map_add, map_add])
      map_smul' := fun r x ↦ hφ_inj (by
        rw [RingHom.id_apply, map_smul, hΨFun, hΨFun, map_smul, map_smul]) }
  have hΨLin : ∀ n u, φ (ΨLin n u) = D n (φ u) := hΨFun
  let Ψ : HigherDerivation K A :=
    { toFun := ΨLin
      map_one' := fun n ↦ hφ_inj (by rw [hΨLin, map_one, D.apply_one]; split_ifs <;> simp)
      leibniz' := fun n x y ↦ hφ_inj (by
        rw [hΨLin, map_mul, D.apply_mul, map_sum]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [map_mul, hΨLin, hΨLin]) }
  have hΨ_eq : ∀ n u, φ (Ψ n u) = D n (φ u) := hΨLin
  have hΨ : Ψ.IsLFI := by
    refine ⟨LinearMap.ext fun u ↦ hφ_inj (by rw [hΨ_eq, hD.1.apply_zero]; rfl),
      fun u ↦ ?_, fun m n u ↦ hφ_inj ?_⟩
    · obtain ⟨N, hN⟩ := hD.2.1 (φ u)
      exact ⟨N, fun n hn ↦ hφ_inj (by rw [hΨ_eq, hN n hn, map_zero])⟩
    · rw [map_nsmul, hΨ_eq, hΨ_eq, hΨ_eq, hD.2.2 m n (φ u)]
  exact ⟨Ψ, hΨ, hΨ_eq⟩

private lemma exists_common_denom_polyShift {A ι : Type*} [Finite ι]
    [CommRing A] [IsDomain A] [Algebra K A] (gen : ι → A) (C₀ : Subalgebra K A)
    (polyOf : A →ₐ[K] Polynomial (FractionRing C₀))
    (hpolyOf_C₀ : ∀ u : C₀, polyOf u.1 = Polynomial.C (algebraMap C₀ (FractionRing C₀) u))
    (a_base : A) (b_base : C₀) (hb_base_ne : b_base ≠ 0)
    (hpolyOf_a_base :
      polyOf a_base = Polynomial.C (algebraMap C₀ (FractionRing C₀) b_base) * Polynomial.X) :
    ∃ c_all : C₀, c_all ≠ 0 ∧
      ∀ (v : ι) (n : ℕ),
        Polynomial.C (algebraMap C₀ (FractionRing C₀) c_all) ^ n *
          polyShift (FractionRing C₀) n (polyOf (gen v)) ∈ polyOf.range := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let E' := FractionRing C₀
  have hDE : (polyShift E').IsLFI := isLFI_polyShift E'
  have hcl : ∀ P : Polynomial E', ∃ cP : C₀, cP ≠ 0 ∧
      Polynomial.C (algebraMap C₀ E' cP) * P ∈ polyOf.range :=
    clear_poly_denom_mem_range C₀ polyOf hpolyOf_C₀ a_base b_base hb_base_ne hpolyOf_a_base
  let maxDeg : ℕ := Finset.univ.sup fun v : ι ↦ (polyShift E').tdeg hDE.2.1 (polyOf (gen v))
  let cGen : ι × Fin (maxDeg + 1) → C₀ := fun p ↦
    Classical.choose (hcl (polyShift E' p.2.1 (polyOf (gen p.1))))
  have hcGen_ne : ∀ p, cGen p ≠ 0 := fun p ↦
    (Classical.choose_spec (hcl (polyShift E' p.2.1 (polyOf (gen p.1))))).1
  have hcGen_mem : ∀ p, Polynomial.C (algebraMap C₀ E' (cGen p)) *
      polyShift E' p.2.1 (polyOf (gen p.1)) ∈ polyOf.range := fun p ↦
    (Classical.choose_spec (hcl (polyShift E' p.2.1 (polyOf (gen p.1))))).2
  let c_all : C₀ := ∏ p : ι × Fin (maxDeg + 1), cGen p
  refine ⟨c_all, Finset.prod_ne_zero_iff.mpr fun p _ ↦ hcGen_ne p, fun v n ↦ ?_⟩
  cases n with
  | zero =>
    rw [pow_zero, one_mul, hDE.1.apply_zero]
    exact ⟨gen v, rfl⟩
  | succ m =>
    by_cases hle : m + 1 ≤ maxDeg
    · let p0 : ι × Fin (maxDeg + 1) := (v, ⟨m + 1, Nat.lt_succ_of_le hle⟩)
      have hsplit : c_all = (∏ p ∈ Finset.univ.erase p0, cGen p) * cGen p0 := by
        dsimp only [c_all]
        rw [← Finset.mul_prod_erase Finset.univ cGen (Finset.mem_univ p0), mul_comm]
      let rest : C₀ := c_all ^ m * ∏ p ∈ Finset.univ.erase p0, cGen p
      have hrest : c_all ^ (m + 1) = rest * cGen p0 := by
        dsimp only [rest]; rw [mul_assoc, ← hsplit, ← pow_succ]
      have heq : Polynomial.C (algebraMap C₀ E' c_all) ^ (m + 1) =
          Polynomial.C (algebraMap C₀ E' rest) * Polynomial.C (algebraMap C₀ E' (cGen p0)) := by
        rw [← Polynomial.C_pow, ← map_pow, hrest, map_mul, Polynomial.C_mul]
      rw [heq, mul_assoc]
      exact polyOf.range.mul_mem ⟨rest.1, hpolyOf_C₀ rest⟩ (hcGen_mem p0)
    · have hgt : (polyShift E').tdeg hDE.2.1 (polyOf (gen v)) < m + 1 := by
        have hle_sup : (polyShift E').tdeg hDE.2.1 (polyOf (gen v)) ≤ maxDeg :=
          Finset.le_sup (f := fun w : ι ↦ (polyShift E').tdeg hDE.2.1 (polyOf (gen w)))
            (Finset.mem_univ v)
        omega
      rw [apply_eq_zero_of_tdeg_lt hDE.2.1 hgt, mul_zero]
      exact polyOf.range.zero_mem

private lemma exists_rescaled_shift_LFI {A ι : Type*} [Finite ι]
    [CommRing A] [IsDomain A] [Algebra K A]
    (gen : ι → A) (hgen : Algebra.adjoin K (Set.range gen) = ⊤)
    (C₀ : Subalgebra K A)
    (polyOf : A →ₐ[K] Polynomial (FractionRing C₀))
    (hpolyOf_inj : Function.Injective polyOf)
    (hpolyOf_C₀ : ∀ u : C₀, polyOf u.1 = Polynomial.C (algebraMap C₀ (FractionRing C₀) u))
    (a_base : A) (b_base : C₀) (hb_base_ne : b_base ≠ 0)
    (hpolyOf_a_base :
      polyOf a_base = Polynomial.C (algebraMap C₀ (FractionRing C₀) b_base) * Polynomial.X) :
    ∃ (Ψ : HigherDerivation K A) (hΨ : Ψ.IsLFI),
      Ψ.kerSubalgebra hΨ.1 ≠ ⊤ ∧ C₀ ≤ Ψ.kerSubalgebra hΨ.1 := by
  let E' := FractionRing C₀
  have hDE : (polyShift E').IsLFI := isLFI_polyShift E'
  let DK : HigherDerivation K (Polynomial E') :=
    { toFun := fun n ↦ (polyShift E' n).restrictScalars K
      map_one' := (polyShift E').map_one'
      leibniz' := (polyShift E').leibniz' }
  have hDK : DK.IsLFI := ⟨LinearMap.ext fun p ↦ hDE.1.apply_zero p, hDE.2.1, hDE.2.2⟩
  obtain ⟨c_all, hc_all_ne, hc_all_gen⟩ :=
    exists_common_denom_polyShift gen C₀ polyOf hpolyOf_C₀ a_base b_base hb_base_ne hpolyOf_a_base
  have hc_all_ker : Polynomial.C (algebraMap C₀ E' c_all) ∈ DK.kerSubalgebra hDK.1 :=
    fun n hn ↦ C_mem_kerSubalgebra_polyShift E' (algebraMap C₀ E' c_all) n hn
  let Dres : HigherDerivation K (Polynomial E') :=
    DK.rescale (Polynomial.C (algebraMap C₀ E' c_all))
  have hDres : Dres.IsLFI := isLFI_rescale hDK hc_all_ker
  have hDres_apply : ∀ (n : ℕ) (P : Polynomial E'),
      Dres n P = Polynomial.C (algebraMap C₀ E' c_all) ^ n * polyShift E' n P := fun _ _ ↦ rfl
  have hDres_range : ∀ u : A, ∀ n : ℕ, Dres n (polyOf u) ∈ polyOf.range := by
    let Ssub : Subalgebra K A :=
      { carrier := { u | ∀ n : ℕ, Dres n (polyOf u) ∈ polyOf.range }
        mul_mem' := fun {u₁ u₂} hu₁ hu₂ n ↦ by
          rw [map_mul, Dres.apply_mul]
          exact Subalgebra.sum_mem _ fun ij _ ↦ Subalgebra.mul_mem _ (hu₁ ij.1) (hu₂ ij.2)
        one_mem' := fun n ↦ by
          rw [map_one, Dres.apply_one]
          split_ifs
          · exact polyOf.range.one_mem
          · exact polyOf.range.zero_mem
        add_mem' := fun {u₁ u₂} hu₁ hu₂ n ↦ by
          rw [map_add, map_add]; exact Subalgebra.add_mem _ (hu₁ n) (hu₂ n)
        zero_mem' := fun n ↦ by rw [map_zero, map_zero]; exact polyOf.range.zero_mem
        algebraMap_mem' := fun r n ↦ by
          rw [AlgHom.commutes, Dres.apply_algebraMap]
          split_ifs
          · exact polyOf.range.algebraMap_mem r
          · exact polyOf.range.zero_mem }
    have htop : Ssub = ⊤ := by
      rw [_root_.eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
      rintro _ ⟨v, rfl⟩ n
      exact hc_all_gen v n
    intro u n
    have hu : u ∈ Ssub := htop.symm ▸ trivial
    exact hu n
  obtain ⟨Ψ, hΨ, hΨ_poly⟩ := pullback_LFI_of_injective_algHom polyOf hpolyOf_inj hDres hDres_range
  have hΨ_nt : Ψ.kerSubalgebra hΨ.1 ≠ ⊤ := by
    rw [kerSubalgebra_ne_top_iff]
    refine ⟨1, Nat.one_pos, a_base, fun h0 ↦ ?_⟩
    have h1 := congr_arg polyOf h0
    rw [hΨ_poly, hDres_apply, map_zero, hpolyOf_a_base, pow_one, polyShift_one_C_mul_X,
      ← Polynomial.C_mul, ← map_mul] at h1
    have h2 : algebraMap C₀ E' (c_all * b_base) = 0 := Polynomial.C_eq_zero.mp h1
    exact mul_ne_zero hc_all_ne hb_base_ne
      (IsFractionRing.injective C₀ E' (h2.trans (map_zero _).symm))
  have hC₀_le_Ψ : C₀ ≤ Ψ.kerSubalgebra hΨ.1 := fun u hu n hn ↦ hpolyOf_inj (by
    rw [hΨ_poly, hDres_apply, map_zero, hpolyOf_C₀ ⟨u, hu⟩,
      C_mem_kerSubalgebra_polyShift E' (algebraMap C₀ E' ⟨u, hu⟩) n hn, mul_zero])
  exact ⟨Ψ, hΨ, hΨ_nt, hC₀_le_Ψ⟩

private lemma trdeg_le_one_of_adjoin_singleton_eq_top {R A : Type*} [CommRing R] [CommRing A]
    [IsDomain A] [Algebra R A] (y : A) (hy : Algebra.adjoin R ({y} : Set A) = ⊤) :
    Algebra.trdeg R A ≤ 1 := by
  have : Algebra.IsAlgebraic (Algebra.adjoin R ({y} : Set A)) A :=
    ⟨fun z ↦ by
      have hz : z ∈ Algebra.adjoin R ({y} : Set A) := hy.symm ▸ trivial
      refine ⟨Polynomial.X - Polynomial.C ⟨z, hz⟩, ?_, ?_⟩
      · intro h0
        have hc1 := congr_arg (fun p : Polynomial _ ↦ p.coeff 1) h0
        simp at hc1
      · simp⟩
  calc Algebra.trdeg R A
      ≤ Cardinal.mk ({y} : Set A) := Algebra.IsAlgebraic.trdeg_le_cardinalMk R ({y} : Set A)
    _ = 1 := Cardinal.mk_singleton y

private lemma trdeg_comap_ge_of_gradedKer {σ : Type*} [Fintype σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) {d : ℕ} {c : K} (hc : c ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    {M : ℚ} {Dh : HigherDerivation K (GradedFiberQuot Q d c f)} (hDh : Dh.IsLFI)
    (hDh_nt : Dh.kerSubalgebra hDh.1 ≠ ⊤)
    (hHom : IsHomogeneousOfSlope (gradedComp Q d c f) Dh M)
    (hyB_ker : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
      (X (Sum.inr (Sum.inl ()))) ∈ Dh.kerSubalgebra hDh.1)
    (hker_hom : ∀ (k : ℤ) (a : GradedFiberQuot Q d c f), a ≠ 0 →
      gradedComp Q d c f k a = a → a ∈ Dh.kerSubalgebra hDh.1 →
      ∃ (b₀ : GradedFiberQuot Q d c f) (r : ℕ), b₀ ∈ Dh.kerSubalgebra hDh.1 ∧
        gradedComp Q d c f 0 b₀ = b₀ ∧
        a = b₀ * (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
          (X (Sum.inr (Sum.inl ())))) ^ r)
    (hfin : Algebra.trdeg K ((Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f)) <
      Cardinal.aleph0) :
    ((Fintype.card σ + 1 : ℕ) : Cardinal) ≤
      Algebra.trdeg K ((Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f)) := by
  let B := GradedFiberQuot Q d c f
  have : IsDomain B := isDomain_gradedFiberQuot hQ d hc hf
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  let yB : B := Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))
  let C₀ : Subalgebra K (BaseQuot Q f) :=
    (Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f)
  let KC := Dh.kerSubalgebra hDh.1
  let inclKC : C₀ →ₐ[K] KC :=
    ((baseQuotToGraded Q d c f).comp C₀.val).codRestrict KC fun u ↦ u.2
  have hincl_inj : Function.Injective inclKC := fun x y h ↦
    Subtype.ext (baseQuotToGraded_injective Q d hc f (congr_arg Subtype.val h))
  let _ : Algebra C₀ KC := inclKC.toRingHom.toAlgebra
  have : IsScalarTower K C₀ KC := IsScalarTower.of_algebraMap_eq' (by
    ext k
    exact (AlgHom.commutes (baseQuotToGraded Q d c f) k).symm)
  have : FaithfulSMul K C₀ := ⟨fun h ↦ by simpa [Algebra.smul_def] using h 1⟩
  have : FaithfulSMul C₀ KC := ⟨fun h ↦ hincl_inj (by
    have h1 := h 1
    simp only [Algebra.smul_def, mul_one] at h1
    exact h1)⟩
  have hcomp_mem_KC : ∀ (z : KC) (k : ℤ), gradedComp Q d c f k z.1 ∈ KC := fun z k n hn ↦ by
    by_cases hex : ∃ l : ℤ, (n : ℚ) * M = l
    · rcases hex with ⟨l, hl⟩
      obtain ⟨s, hs⟩ := gradedComp_sum Q d c f z.1
      have h0 : Dh n z.1 = 0 := z.2 n hn
      have hcomp0 := congr_arg (gradedComp Q d c f (k + l)) h0
      rw [map_zero] at hcomp0
      conv_lhs at hcomp0 => rw [hs, map_sum, map_sum]
      have hsingle : ∀ j ∈ s, gradedComp Q d c f (k + l) (Dh n (gradedComp Q d c f j z.1)) =
          if j = k then Dh n (gradedComp Q d c f k z.1) else 0 := fun j _ ↦ by
        have hj := (hHom n j (gradedComp Q d c f j z.1) (gradedComp_idem Q d c f j z.1)).1 l hl
        split_ifs with hjk
        · subst hjk; exact hj
        · rw [← hj]; exact gradedComp_orth Q d c f (k + l) (j + l) _ (by omega)
      by_cases hks : k ∈ s
      · rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' s k] at hcomp0
        simpa [hks] using hcomp0
      · have hkz0 : gradedComp Q d c f k z.1 = 0 := by
          conv_lhs => rw [hs, map_sum]
          exact Finset.sum_eq_zero fun j hj ↦
            gradedComp_orth Q d c f k j z.1 (fun h ↦ hks (h ▸ hj))
        rw [hkz0, map_zero]
    · push Not at hex
      exact (hHom n k (gradedComp Q d c f k z.1) (gradedComp_idem Q d c f k z.1)).2 hex
  have hadj_top : Algebra.adjoin C₀ ({⟨yB, hyB_ker⟩} : Set KC) = ⊤ := by
    rw [_root_.eq_top_iff]
    intro z _
    obtain ⟨s, hs⟩ := gradedComp_sum Q d c f z.1
    have hz_eq : z = ∑ k ∈ s, (⟨gradedComp Q d c f k z.1, hcomp_mem_KC z k⟩ : KC) := by
      apply Subtype.ext
      exact hs.trans
        (map_sum KC.val (fun k ↦ (⟨gradedComp Q d c f k z.1, hcomp_mem_KC z k⟩ : KC)) s).symm
    rw [hz_eq]
    refine Subalgebra.sum_mem _ fun k _ ↦ ?_
    by_cases hk0 : gradedComp Q d c f k z.1 = 0
    · have : (⟨gradedComp Q d c f k z.1, hcomp_mem_KC z k⟩ : KC) = 0 := Subtype.ext hk0
      rw [this]; exact Subalgebra.zero_mem _
    · obtain ⟨b₀, r, hb₀k, hb₀h, hkeq⟩ :=
        hker_hom k (gradedComp Q d c f k z.1) hk0 (gradedComp_idem Q d c f k z.1)
          (hcomp_mem_KC z k)
      let u₀ : BaseQuot Q f := gradedEvalXOne Q d hc f b₀
      have hu₀_back : baseQuotToGraded Q d c f u₀ = b₀ :=
        congr_arg Subtype.val
          ((gradedDegZeroAlgEquivBaseQuot Q d hc f).symm_apply_apply ⟨b₀, hb₀h⟩)
      have hu₀_C₀ : u₀ ∈ C₀ := by
        change baseQuotToGraded Q d c f u₀ ∈ Dh.kerSubalgebra hDh.1; rwa [hu₀_back]
      have hterm : (⟨gradedComp Q d c f k z.1, hcomp_mem_KC z k⟩ : KC) =
          algebraMap C₀ KC ⟨u₀, hu₀_C₀⟩ * (⟨yB, hyB_ker⟩ : KC) ^ r := by
        apply Subtype.ext
        change gradedComp Q d c f k z.1 = baseQuotToGraded Q d c f u₀ * yB ^ r
        rw [hu₀_back]; exact hkeq
      rw [hterm]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) r)
  have htr_step : Algebra.trdeg C₀ KC ≤ 1 :=
    trdeg_le_one_of_adjoin_singleton_eq_top (⟨yB, hyB_ker⟩ : KC) hadj_top
  have htr_KC_add := hDh.trdeg_kerSubalgebra_add_one hDh_nt
  have htr_B : Algebra.trdeg K B = (Fintype.card σ + 3 : ℕ) := by
    have hF := trdeg_quotient_linearHypersurface
      (fiberCoeff_ne_zero hQ d (b := Polynomial.C c) (by simpa using hc))
      (exists_mem_support_ne_zero_of_irreducible hf) 0
    rw [Fintype.card_option] at hF
    change Algebra.trdeg K (MvPolynomial _ K ⧸
      Ideal.span {fiberPoly Q d (Polynomial.C c) f 0}) = _
    rw [fiberPoly_def, map_zero, zero_mul]
    simpa [Nat.add_assoc] using hF
  rw [htr_B] at htr_KC_add
  have hadd := _root_.trdeg_add_eq K C₀ (A := KC)
  have hle_sum : ((Fintype.card σ + 3 : ℕ) : Cardinal) ≤ Algebra.trdeg K C₀ + 2 := by
    calc ((Fintype.card σ + 3 : ℕ) : Cardinal)
        = Algebra.trdeg K KC + 1 := htr_KC_add.symm
      _ = Algebra.trdeg K C₀ + Algebra.trdeg C₀ KC + 1 := by rw [← hadd]
      _ ≤ Algebra.trdeg K C₀ + 1 + 1 := add_le_add (add_le_add le_rfl htr_step) le_rfl
      _ = Algebra.trdeg K C₀ + 2 := by rw [add_assoc]; norm_num
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
  change ((Fintype.card σ + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg K C₀
  rw [hm] at hle_sum ⊢
  norm_cast at hle_sum ⊢
  omega

private lemma comap_eq_kerSubalgebra_of_le {σ : Type*} [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) {d : ℕ} {c : K} (hc : c ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    {M : ℚ} {Dh : HigherDerivation K (GradedFiberQuot Q d c f)} (hDh : Dh.IsLFI)
    (hDh_nt : Dh.kerSubalgebra hDh.1 ≠ ⊤)
    (hHom : IsHomogeneousOfSlope (gradedComp Q d c f) Dh M)
    (hyB_ker : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
      (X (Sum.inr (Sum.inl ()))) ∈ Dh.kerSubalgebra hDh.1)
    (hker_hom : ∀ (k : ℤ) (a : GradedFiberQuot Q d c f), a ≠ 0 →
      gradedComp Q d c f k a = a → a ∈ Dh.kerSubalgebra hDh.1 →
      ∃ (b₀ : GradedFiberQuot Q d c f) (r : ℕ), b₀ ∈ Dh.kerSubalgebra hDh.1 ∧
        gradedComp Q d c f 0 b₀ = b₀ ∧
        a = b₀ * (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
          (X (Sum.inr (Sum.inl ())))) ^ r)
    {Ψ : HigherDerivation K (BaseQuot Q f)} (hΨ : Ψ.IsLFI) (hΨ_nt : Ψ.kerSubalgebra hΨ.1 ≠ ⊤)
    (hC₀_le_Ψ : (Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f) ≤
      Ψ.kerSubalgebra hΨ.1) :
    (Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f) = Ψ.kerSubalgebra hΨ.1 := by
  let _ : Fintype σ := Fintype.ofFinite σ
  have : IsDomain (GradedFiberQuot Q d c f) := isDomain_gradedFiberQuot hQ d hc hf
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  let C₀ : Subalgebra K (BaseQuot Q f) :=
    (Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f)
  have hC₀_closed : ∀ a ∈ Ψ.kerSubalgebra hΨ.1, IsAlgebraic C₀ a → a ∈ C₀ := by
    intro a _ halg
    obtain ⟨P, hP0, hPa⟩ := halg
    change baseQuotToGraded Q d c f a ∈ Dh.kerSubalgebra hDh.1
    let inclB : C₀ →ₐ[K] Dh.kerSubalgebra hDh.1 :=
      (baseQuotToGraded Q d c f).comp C₀.val |>.codRestrict (Dh.kerSubalgebra hDh.1) fun u ↦ u.2
    have hinclB_inj : Function.Injective inclB := fun x y h ↦
      Subtype.ext (baseQuotToGraded_injective Q d hc f (congr_arg Subtype.val h))
    have hev : ∀ q : Polynomial C₀,
        Polynomial.aeval (baseQuotToGraded Q d c f a) (q.map inclB.toRingHom) =
          baseQuotToGraded Q d c f (Polynomial.aeval a q) := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add p q ihp ihq => rw [Polynomial.map_add, map_add, map_add, map_add, ihp, ihq]
      | monomial n u =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X,
          map_mul, map_pow]
        rfl
    apply hDh.mem_kerSubalgebra_of_isAlgebraic
    refine ⟨P.map inclB.toRingHom, ?_, ?_⟩
    · intro h0; exact hP0 (Polynomial.map_injective inclB.toRingHom hinclB_inj
        (h0.trans (Polynomial.map_zero _).symm))
    · rw [hev P, hPa, map_zero]
  have htr_Ψ : Algebra.trdeg K (Ψ.kerSubalgebra hΨ.1) = (Fintype.card σ + 1 : ℕ) := by
    have h1 := hΨ.trdeg_kerSubalgebra_add_one hΨ_nt
    have hB0 : Algebra.trdeg K (BaseQuot Q f) = (Fintype.card σ + 2 : ℕ) := by
      change Algebra.trdeg K (MvPolynomial _ K ⧸ Ideal.span {basePoly Q f}) = _
      rw [basePoly_def]
      exact trdeg_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
    rw [hB0] at h1
    have hlt : Algebra.trdeg K (Ψ.kerSubalgebra hΨ.1) < Cardinal.aleph0 := by
      have : Algebra.trdeg K (Ψ.kerSubalgebra hΨ.1) ≤ (Fintype.card σ + 2 : ℕ) := by
        rw [← h1]; exact le_self_add
      exact lt_of_le_of_lt this (Cardinal.lt_aleph0.mpr ⟨_, rfl⟩)
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
    rw [hn] at h1 ⊢
    norm_cast at h1 ⊢
    omega
  have hfin_C₀ : Algebra.trdeg K C₀ < Cardinal.aleph0 := by
    have h1 : Algebra.trdeg K C₀ ≤ Algebra.trdeg K (Ψ.kerSubalgebra hΨ.1) :=
      _root_.trdeg_le_of_injective (Subalgebra.inclusion hC₀_le_Ψ)
        (Subalgebra.inclusion_injective hC₀_le_Ψ)
    rw [htr_Ψ] at h1
    exact lt_of_le_of_lt h1 (Cardinal.lt_aleph0.mpr ⟨_, rfl⟩)
  have htr_C₀_ge : ((Fintype.card σ + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg K C₀ :=
    trdeg_comap_ge_of_gradedKer hQ hc hf hDh hDh_nt hHom hyB_ker hker_hom hfin_C₀
  exact subalgebra_eq_of_algClosed_of_trdeg_le hC₀_le_Ψ hC₀_closed
    (by rw [htr_Ψ]; exact Cardinal.lt_aleph0.mpr ⟨_, rfl⟩) (by rw [htr_Ψ]; exact htr_C₀_ge)

private lemma neg_baseQuotToGraded_f_eq {σ : Type*} (Q : MvPolynomial σ K) (d : ℕ) (c : K)
    (f : MvPolynomial (Fin 2) K) :
    -baseQuotToGraded Q d c f
        (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f)) =
      algebraMap K (GradedFiberQuot Q d c f) c *
        baseQuotToGraded Q d c f
          (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl Q)) *
        (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
            (X (Sum.inl none)) ^ d *
          Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
            (X (Sum.inr (Sum.inl ())))) := by
  have hbase_inl : ∀ p : MvPolynomial σ K, baseQuotToGraded Q d c f
      (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl p)) =
      Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
        (rename (Sum.inl ∘ Option.some) p) := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [rename_C, rename_C, C_eq_algebraMap, C_eq_algebraMap]
      exact AlgHom.commutes _ r
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p₁ i ih =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, rename_X, rename_X, ih,
        Function.comp_apply, baseQuotToGraded_X_inl]
  have hbase_Z : ∀ g : MvPolynomial (Fin 2) K, baseQuotToGraded Q d c f
      (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) g)) =
      Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
        (rename (Sum.inr ∘ Sum.inr) g) := fun g ↦ by
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [rename_C, rename_C, C_eq_algebraMap, C_eq_algebraMap]
      exact AlgHom.commutes _ r
    | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X g₁ j ih =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, rename_X, rename_X, ih,
        Function.comp_apply, Function.comp_apply, baseQuotToGraded_X_Z]
  rw [hbase_Z f, hbase_inl Q]
  let I : Ideal (MvPolynomial (Option σ ⊕ Unit ⊕ Fin 2) K) :=
    Ideal.span {fiberPoly Q d (Polynomial.C c) f 0}
  have h0 : Ideal.Quotient.mk I (fiberPoly Q d (Polynomial.C c) f 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [fiberPoly_def, fiberCoeff_def, linearHypersurface_def] at h0
  simp only [Polynomial.aeval_C, map_zero, zero_mul, add_zero, map_add, map_mul, map_pow,
    rename_X, rename_C, rename_rename, ← C_eq_algebraMap] at h0
  have hneg := eq_neg_of_add_eq_zero_left h0
  have hC : algebraMap K (GradedFiberQuot Q d c f) c = Ideal.Quotient.mk I (C c) := by
    rw [C_eq_algebraMap]; rfl
  change -Ideal.Quotient.mk I (rename (Sum.inr ∘ Sum.inr) f) =
    algebraMap K (GradedFiberQuot Q d c f) c *
      Ideal.Quotient.mk I (rename (Sum.inl ∘ Option.some) Q) *
      (Ideal.Quotient.mk I (X (Sum.inl none)) ^ d *
        Ideal.Quotient.mk I (X (Sum.inr (Sum.inl ()))))
  rw [hC, ← hneg]
  ring

private lemma false_of_baseQuot_poly_slice [Infinite K] {σ : Type*} [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) {c : K} (hc : c ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hnlin : ¬ (IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K))))
    {R' : Type*} [CommRing R'] [IsDomain R'] [Algebra K R']
    (C₀ : Subalgebra K (BaseQuot Q f))
    {Ψ : HigherDerivation K (BaseQuot Q f)} (hΨ : Ψ.IsLFI) (hΨ_nt : Ψ.kerSubalgebra hΨ.1 ≠ ⊤)
    (hC₀_eq_Ψ : C₀ = Ψ.kerSubalgebra hΨ.1)
    (hX_Ψ : ∀ i : σ,
      Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈ Ψ.kerSubalgebra hΨ.1)
    (φ₀ : BaseQuot Q f →ₐ[K] R') (hφ₀_inj : Function.Injective φ₀)
    (hC₀_unit : ∀ u : nonZeroDivisors C₀, IsUnit (φ₀ u.1.1))
    [Algebra (FractionRing C₀) R'] [IsScalarTower K (FractionRing C₀) R']
    (htoR'_C₀ : ∀ u : C₀,
      algebraMap (FractionRing C₀) R' (algebraMap C₀ (FractionRing C₀) u) = φ₀ u.1)
    (t : R') (ht_inj_E' : Function.Injective (Polynomial.aeval (R := FractionRing C₀) t))
    (hφ₀_in_Et : ∀ u : BaseQuot Q f,
      ∃ P : Polynomial (FractionRing C₀), Polynomial.aeval (R := FractionRing C₀) t P = φ₀ u)
    (a_base : BaseQuot Q f) (b_base : C₀) (hb_base_ne : b_base ≠ 0)
    (ht_base : t * φ₀ b_base.1 = φ₀ a_base)
    (hfac_f : ∃ (k d' : ℕ) (P : Polynomial (FractionRing C₀)), 1 ≤ k ∧ 2 ≤ d' ∧
      -φ₀ (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f)) =
        algebraMap K R' c *
          φ₀ (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl Q)) *
          (t ^ k * Polynomial.aeval (R := FractionRing C₀) t P ^ d')) : False := by
  classical
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  let E' := FractionRing C₀
  let R := MvPolynomial σ K
  let L := FractionRing R
  let Sx := baseQuotXSubmonoid Q f
  let eLoc := baseQuotLocAlgEquiv hQ f
  obtain ⟨ΨL, hΨL, hΨL_nt, _, hΨL_ker_iff⟩ :=
    exists_LFI_mvPolynomial_of_baseQuot hQ hf hΨ hΨ_nt hX_Ψ
  obtain ⟨uCoord, ⟨i₀, e₀, he₀⟩, he_ker⟩ :=
    exists_isCoordinate_kerSubalgebra_eq_adjoin hΨL hΨL_nt
  let e : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
    (renameEquiv L (Equiv.swap (0 : Fin 2) i₀)).trans e₀
  have he0 : e (X 0) = uCoord := by
    change e₀ (rename (Equiv.swap (0 : Fin 2) i₀) (X 0)) = uCoord
    rw [rename_X, Equiv.swap_apply_left, he₀]
  rw [← he0] at he_ker
  let fL : MvPolynomial (Fin 2) L := MvPolynomial.map (algebraMap K L) f
  have hfL_irr : Irreducible fL := irreducible_map_fractionRing_mvPolynomial hf
  have hfL_not : fL ∉ Algebra.adjoin L ({e (X 0)} : Set (MvPolynomial (Fin 2) L)) := fun hmem ↦ by
    rw [← he_ker] at hmem
    exact hnlin (Or.inr (exists_isCoordinate_adjoin_of_fractionRing_mvPolynomial
      (exists_isCoordinate_adjoin_of_mem_kerSubalgebra hΨL hΨL_nt hmem)))
  have hren_C₀ : ∀ p : R, Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl p) ∈
      C₀ := fun p ↦ by
    rw [hC₀_eq_Ψ]
    induction p using MvPolynomial.induction_on with
    | C r => rw [rename_C, C_eq_algebraMap]; exact (Ψ.kerSubalgebra hΨ.1).algebraMap_mem r
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add]; exact (Ψ.kerSubalgebra hΨ.1).add_mem ih₁ ih₂
    | mul_X p₁ i ih =>
      rw [map_mul, map_mul, rename_X]
      exact (Ψ.kerSubalgebra hΨ.1).mul_mem ih (hX_Ψ i)
  have hren_ne : ∀ p : R, p ≠ 0 →
      (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl p) : BaseQuot Q f) ≠ 0 :=
    fun p hp0 h0 ↦ by
      have h1 := congr_arg (fun u ↦ eLoc (algebraMap (BaseQuot Q f) (Localization Sx) u)) h0
      rw [baseQuotLocAlgEquiv_rename_inl, map_zero, map_zero] at h1
      have h2 : algebraMap R L p = 0 := C_injective (Fin 2) L (h1.trans (map_zero C).symm)
      exact hp0 (IsFractionRing.injective R L (h2.trans (map_zero _).symm))
  let RtoC₀ : R →ₐ[K] C₀ :=
    ((Ideal.Quotient.mkₐ K (Ideal.span {basePoly Q f})).comp (rename Sum.inl)).codRestrict
      C₀ hren_C₀
  let LtoE' : L →ₐ[K] E' :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors R)
      (f := (IsScalarTower.toAlgHom K C₀ E').comp RtoC₀) fun p ↦ by
        have hne : RtoC₀ p.1 ≠ 0 := fun h0 ↦
          hren_ne p.1 (nonZeroDivisors.ne_zero p.2) (congr_arg Subtype.val h0)
        exact IsUnit.mk0 _ fun h0 ↦
          hne (IsFractionRing.injective C₀ E' (h0.trans (map_zero _).symm))
  let _ : Algebra L E' := LtoE'.toRingHom.toAlgebra
  let _ : Algebra L R' := ((algebraMap E' R').comp LtoE'.toRingHom).toAlgebra
  have : IsScalarTower L E' R' := IsScalarTower.of_algebraMap_eq' (by ext q; rfl)
  have hSx_C₀ : ∀ s : Sx, s.1 ∈ C₀ ∧ s.1 ≠ 0 := fun s ↦ by
    rcases s.2 with ⟨p, hp, hps⟩
    rw [← hps]
    exact ⟨hren_C₀ p, hren_ne p (nonZeroDivisors.ne_zero hp)⟩
  let φLoc : Localization Sx →ₐ[K] R' :=
    IsLocalization.liftAlgHom (M := Sx) (f := φ₀) fun s ↦
      hC₀_unit ⟨⟨s.1, (hSx_C₀ s).1⟩, mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        (hSx_C₀ s).2 (congr_arg Subtype.val h0)⟩
  let ιK : MvPolynomial (Fin 2) L →ₐ[K] R' := φLoc.comp eLoc.symm.toAlgHom
  have hφLoc_alg : ∀ u : BaseQuot Q f,
      φLoc (algebraMap (BaseQuot Q f) (Localization Sx) u) = φ₀ u := fun u ↦ by
    change IsLocalization.lift _ (algebraMap (BaseQuot Q f) (Localization Sx) u) = _
    exact IsLocalization.lift_eq _ u
  have hιK_C : ∀ q : L, ιK (C q) = algebraMap L R' q := fun q ↦ by
    obtain ⟨p, d₀, hd₀, rfl⟩ := IsFractionRing.div_surjective (A := R) q
    have hd₀_ne : algebraMap R L d₀ ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero hd₀ (IsFractionRing.injective R L (h0.trans (map_zero _).symm))
    have hC_r : ∀ r : R, ιK (C (algebraMap R L r)) = algebraMap L R' (algebraMap R L r) :=
      fun r ↦ by
        have h1 : eLoc.symm (C (algebraMap R L r)) =
            algebraMap (BaseQuot Q f) (Localization Sx)
              (Ideal.Quotient.mk _ (rename Sum.inl r)) := by
          rw [← baseQuotLocAlgEquiv_rename_inl hQ f r, AlgEquiv.symm_apply_apply]
        change φLoc (eLoc.symm (C (algebraMap R L r))) =
          algebraMap E' R' (LtoE' (algebraMap R L r))
        rw [h1, hφLoc_alg]
        have h2 : LtoE' (algebraMap R L r) = algebraMap C₀ E' (RtoC₀ r) := by
          change IsLocalization.lift _ (algebraMap R L r) = _
          exact IsLocalization.lift_eq _ r
        rw [h2, htoR'_C₀]
        rfl
    have hmul : algebraMap L R' (algebraMap R L d₀) ≠ 0 := fun h0 ↦
      hd₀_ne ((algebraMap L R').injective (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hmul
    calc ιK (C (algebraMap R L p / algebraMap R L d₀)) * algebraMap L R' (algebraMap R L d₀)
        = ιK (C (algebraMap R L p / algebraMap R L d₀)) * ιK (C (algebraMap R L d₀)) := by
            rw [hC_r d₀]
      _ = ιK (C (algebraMap R L p / algebraMap R L d₀ * algebraMap R L d₀)) := by
            rw [← map_mul, ← map_mul]
      _ = ιK (C (algebraMap R L p)) := by rw [div_mul_cancel₀ _ hd₀_ne]
      _ = algebraMap L R' (algebraMap R L p) := hC_r p
      _ = algebraMap L R' (algebraMap R L p / algebraMap R L d₀ * algebraMap R L d₀) := by
            rw [div_mul_cancel₀ _ hd₀_ne]
      _ = algebraMap L R' (algebraMap R L p / algebraMap R L d₀) *
            algebraMap L R' (algebraMap R L d₀) := by rw [map_mul]
  let ι : MvPolynomial (Fin 2) L →ₐ[L] R' :=
    { ιK.toRingHom with
      commutes' := fun q ↦ by rw [← C_eq_algebraMap]; exact hιK_C q }
  have hι_base : ∀ u : BaseQuot Q f,
      ι (eLoc (algebraMap (BaseQuot Q f) (Localization Sx) u)) = φ₀ u := fun u ↦ by
    change φLoc (eLoc.symm (eLoc (algebraMap (BaseQuot Q f) (Localization Sx) u))) = _
    rw [AlgEquiv.symm_apply_apply, hφLoc_alg]
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    obtain ⟨u, s, hmk⟩ := IsLocalization.exists_mk'_eq Sx (eLoc.symm g)
    have hg_eq : g * eLoc (algebraMap (BaseQuot Q f) (Localization Sx) s.1) =
        eLoc (algebraMap (BaseQuot Q f) (Localization Sx) u) := by
      apply eLoc.symm.injective
      rw [map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, ← hmk, mul_comm,
        IsLocalization.mk'_spec']
    have hφu : φ₀ u = 0 := by
      rw [← hι_base u, ← hg_eq, map_mul, hg, zero_mul]
    have hu0 : u = 0 := hφ₀_inj (hφu.trans (map_zero _).symm)
    have hgs : g * eLoc (algebraMap (BaseQuot Q f) (Localization Sx) s.1) = 0 := by
      rw [hg_eq, hu0, map_zero, map_zero]
    have hs0 : eLoc (algebraMap (BaseQuot Q f) (Localization Sx) s.1) ≠ 0 := fun h0 ↦ by
      have h1 : ι (eLoc (algebraMap (BaseQuot Q f) (Localization Sx) s.1)) = 0 := by
        rw [h0, map_zero]
      rw [hι_base] at h1
      exact (hSx_C₀ s).2 (hφ₀_inj (h1.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hgs).resolve_right hs0
  obtain ⟨u₀, s₀, hmk₀⟩ := IsLocalization.exists_mk'_eq Sx (eLoc.symm (e (X 0)))
  have hu₀_eq : e (X 0) * eLoc (algebraMap (BaseQuot Q f) (Localization Sx) s₀.1) =
      eLoc (algebraMap (BaseQuot Q f) (Localization Sx) u₀) := by
    apply eLoc.symm.injective
    rw [map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, ← hmk₀, mul_comm,
      IsLocalization.mk'_spec']
  have hu₀_C₀ : u₀ ∈ C₀ := by
    rw [hC₀_eq_Ψ, hΨL_ker_iff, ← hu₀_eq]
    have he0_ker : e (X 0) ∈ ΨL.kerSubalgebra hΨL.1 := by
      rw [he_ker]; exact Algebra.subset_adjoin (Set.mem_singleton _)
    have hs0_ker : eLoc (algebraMap (BaseQuot Q f) (Localization Sx) s₀.1) ∈
        ΨL.kerSubalgebra hΨL.1 := (hΨL_ker_iff _).mp (hC₀_eq_Ψ ▸ (hSx_C₀ s₀).1)
    exact (ΨL.kerSubalgebra hΨL.1).mul_mem he0_ker hs0_ker
  let uE : E' := algebraMap C₀ E' ⟨u₀, hu₀_C₀⟩ / algebraMap C₀ E' ⟨s₀.1, (hSx_C₀ s₀).1⟩
  have hu_E : algebraMap E' R' uE = ι (e (X 0)) := by
    have hs0_ne : algebraMap C₀ E' ⟨s₀.1, (hSx_C₀ s₀).1⟩ ≠ 0 := fun h0 ↦
      (hSx_C₀ s₀).2 (congr_arg Subtype.val
        (IsFractionRing.injective C₀ E' (h0.trans (map_zero _).symm)))
    have hφs0 : φ₀ s₀.1 ≠ 0 := fun h0 ↦ (hSx_C₀ s₀).2 (hφ₀_inj (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hφs0
    rw [← htoR'_C₀ ⟨s₀.1, (hSx_C₀ s₀).1⟩, ← map_mul,
      div_mul_cancel₀ _ hs0_ne, htoR'_C₀ ⟨u₀, hu₀_C₀⟩, htoR'_C₀ ⟨s₀.1, (hSx_C₀ s₀).1⟩,
      ← hι_base s₀.1, ← map_mul, hu₀_eq, hι_base u₀]
  have hE'_frac : ∀ z : E', ∃ p q : Polynomial L, q ≠ 0 ∧
      algebraMap E' R' z * ι (Polynomial.aeval (e (X 0)) q) =
        ι (Polynomial.aeval (e (X 0)) p) := fun z ↦ by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C₀) z
    have ha_adj : eLoc (algebraMap (BaseQuot Q f) (Localization Sx) a.1) ∈
        Algebra.adjoin L ({e (X 0)} : Set (MvPolynomial (Fin 2) L)) := by
      rw [← he_ker, ← hΨL_ker_iff, ← hC₀_eq_Ψ]; exact a.2
    have hb_adj : eLoc (algebraMap (BaseQuot Q f) (Localization Sx) b.1) ∈
        Algebra.adjoin L ({e (X 0)} : Set (MvPolynomial (Fin 2) L)) := by
      rw [← he_ker, ← hΨL_ker_iff, ← hC₀_eq_Ψ]; exact b.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha_adj hb_adj
    obtain ⟨p, hp⟩ := ha_adj
    obtain ⟨q, hq⟩ := hb_adj
    change Polynomial.aeval (e (X 0)) p = _ at hp
    change Polynomial.aeval (e (X 0)) q = _ at hq
    have hb0 : algebraMap C₀ E' b ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero hb (IsFractionRing.injective C₀ E' (h0.trans (map_zero _).symm))
    refine ⟨p, q, fun hq0 ↦ ?_, ?_⟩
    · rw [hq0, map_zero] at hq
      have h1 := congr_arg ι hq
      rw [map_zero, hι_base b.1] at h1
      exact nonZeroDivisors.ne_zero hb (Subtype.ext (hφ₀_inj (h1.symm.trans (map_zero _).symm)))
    · rw [hq, hp, hι_base b.1, hι_base a.1, ← htoR'_C₀ b, ← map_mul,
        div_mul_cancel₀ _ hb0, htoR'_C₀ a]
  have hι_le : ∀ g : MvPolynomial (Fin 2) L, ι g ∈ Algebra.adjoin E' ({t} : Set R') := fun g ↦ by
    obtain ⟨u, s, hmk⟩ := IsLocalization.exists_mk'_eq Sx (eLoc.symm g)
    have hg_eq : g * eLoc (algebraMap (BaseQuot Q f) (Localization Sx) s.1) =
        eLoc (algebraMap (BaseQuot Q f) (Localization Sx) u) := by
      apply eLoc.symm.injective
      rw [map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, ← hmk, mul_comm,
        IsLocalization.mk'_spec']
    have hs_ne : algebraMap C₀ E' ⟨s.1, (hSx_C₀ s).1⟩ ≠ 0 := fun h0 ↦
      (hSx_C₀ s).2 (congr_arg Subtype.val
        (IsFractionRing.injective C₀ E' (h0.trans (map_zero _).symm)))
    have hφs_ne : φ₀ s.1 ≠ 0 := fun h0 ↦ (hSx_C₀ s).2 (hφ₀_inj (h0.trans (map_zero _).symm))
    have hιg : ι g = algebraMap E' R' (algebraMap C₀ E' ⟨s.1, (hSx_C₀ s).1⟩)⁻¹ * φ₀ u := by
      apply mul_right_cancel₀ hφs_ne
      rw [mul_assoc, mul_comm (φ₀ u), ← mul_assoc, ← htoR'_C₀ ⟨s.1, (hSx_C₀ s).1⟩,
        ← map_mul, inv_mul_cancel₀ hs_ne, map_one, one_mul, htoR'_C₀ ⟨s.1, (hSx_C₀ s).1⟩,
        ← hι_base s.1, ← map_mul, hg_eq, hι_base u]
    rw [hιg]
    obtain ⟨P, hP⟩ := hφ₀_in_Et u
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    rw [← hP, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨P, rfl⟩
  have ht_mem : ∃ (a : MvPolynomial (Fin 2) L) (b : E'), b ≠ 0 ∧ t * algebraMap E' R' b = ι a := by
    refine ⟨eLoc (algebraMap (BaseQuot Q f) (Localization Sx) a_base),
      algebraMap C₀ E' b_base, fun h0 ↦
        hb_base_ne (IsFractionRing.injective C₀ E' (h0.trans (map_zero _).symm)), ?_⟩
    rw [htoR'_C₀, hι_base]
    exact ht_base
  have hfac : ∃ (cE : E') (k d' : ℕ) (P : Polynomial E'), cE ≠ 0 ∧ 1 ≤ k ∧ 2 ≤ d' ∧
      -ι fL = algebraMap E' R' cE * t ^ k * Polynomial.aeval (R := E') t P ^ d' := by
    obtain ⟨k_x, d', P', hk_pos, hd', hfx⟩ := hfac_f
    have hQ_C₀ : Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl Q) ∈ C₀ :=
      hren_C₀ Q
    let cE : E' := algebraMap K E' c * algebraMap C₀ E' ⟨_, hQ_C₀⟩
    have hcE_ne : cE ≠ 0 := mul_ne_zero
      (fun h0 ↦ hc ((algebraMap K E').injective (h0.trans (map_zero _).symm)))
      (fun h0 ↦ hren_ne Q hQ (congr_arg Subtype.val
        (IsFractionRing.injective C₀ E' (h0.trans (map_zero _).symm))))
    refine ⟨cE, k_x, d', P', hcE_ne, hk_pos, hd', ?_⟩
    have hι_fL : ι fL =
        φ₀ (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f)) := by
      dsimp only [fL]
      rw [← baseQuotLocAlgEquiv_rename_Z hQ f f, hι_base]
    have hcE_map : algebraMap E' R' cE =
        algebraMap K R' c *
          φ₀ (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl Q)) := by
      dsimp only [cE]
      rw [map_mul, ← IsScalarTower.algebraMap_apply K E' R' c, htoR'_C₀]
    rw [hι_fL, hfx, hcE_map]
    ring
  have hfL_lin : IsLinearizable fL :=
    isLinearizable_of_coordinate_poly_factor ι hι_inj t ht_inj_E' e hfL_irr hfL_not uE hu_E
      hE'_frac hι_le ht_mem hfac
  exact hnlin (Or.inl (isLinearizable_of_isLinearizable_fractionRing_mvPolynomial hfL_lin))

private lemma exists_poly_factor_of_graded_slice {σ : Type*}
    {Q : MvPolynomial σ K} {d : ℕ} (hd : 2 ≤ d) {c : K} {f : MvPolynomial (Fin 2) K}
    {R' : Type*} [CommRing R'] [Algebra K R']
    [Algebra (GradedFiberQuot Q d c f) R'] [IsScalarTower K (GradedFiberQuot Q d c f) R']
    {E : Subalgebra K R'} {E' : Type*} [CommRing E'] [Algebra E' R']
    (toE' : E →+* E') (yU : R'ˣ) (w_s : ℤ) (s' t : R')
    (ht_def : t = ((yU ^ (-w_s) : R'ˣ) : R') * s' ^ d)
    (hyU_eq : (yU : R') = algebraMap (GradedFiberQuot Q d c f) R'
      (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
        (X (Sum.inr (Sum.inl ())))))
    (haeval_toE' : ∀ P : Polynomial E,
      Polynomial.aeval (R := E) t P = Polynomial.aeval (R := E') t (P.map toE'))
    (hnorm_x : ∃ (e : ℤ) (k : ℕ) (P : Polynomial E), k < d ∧ e * (d : ℤ) + (k : ℤ) * w_s = -1 ∧
      algebraMap (GradedFiberQuot Q d c f) R'
        (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0}) (X (Sum.inl none))) =
        ((yU ^ e : R'ˣ) : R') * s' ^ k * Polynomial.aeval (R := E) t P) :
    ∃ (k d' : ℕ) (P : Polynomial E'), 1 ≤ k ∧ 2 ≤ d' ∧
      -algebraMap (GradedFiberQuot Q d c f) R'
          (baseQuotToGraded Q d c f
            (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename (Sum.inr ∘ Sum.inr) f))) =
        algebraMap K R' c *
          algebraMap (GradedFiberQuot Q d c f) R'
            (baseQuotToGraded Q d c f
              (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (rename Sum.inl Q))) *
          (t ^ k * Polynomial.aeval (R := E') t P ^ d') := by
  let B := GradedFiberQuot Q d c f
  let xB : B := Ideal.Quotient.mk _ (X (Sum.inl none))
  let yB : B := Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))
  obtain ⟨e_x, k_x, P_x, hk_lt, hdeg_x, hx_val⟩ := hnorm_x
  have hk_pos : 1 ≤ k_x := by
    by_contra h0
    have hkx0 : k_x = 0 := by omega
    rw [hkx0, Nat.cast_zero, zero_mul, add_zero] at hdeg_x
    have hd1 : (d : ℤ) ∣ 1 := ⟨-e_x, by linarith only [hdeg_x]⟩
    have := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp hd1)
    omega
  let P' : Polynomial E' := P_x.map toE'
  have hP'_eq : Polynomial.aeval (R := E) t P_x = Polynomial.aeval (R := E') t P' :=
    haeval_toE' P_x
  refine ⟨k_x, d, P', hk_pos, hd, ?_⟩
  have hrel := congr_arg (algebraMap B R') (neg_baseQuotToGraded_f_eq Q d c f)
  rw [map_neg, map_mul, map_mul, ← IsScalarTower.algebraMap_apply K B R' c] at hrel
  have hxy : algebraMap B R' (xB ^ d * yB) = t ^ k_x * Polynomial.aeval (R := E') t P' ^ d := by
    have hs_pow : s' ^ d = ((yU ^ w_s : R'ˣ) : R') * t := by
      rw [ht_def, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_mul]
    rw [map_mul, map_pow, hx_val, hP'_eq, ← hyU_eq, mul_pow, mul_pow, ← pow_mul, mul_comm k_x d,
      pow_mul, hs_pow, mul_pow]
    have hyU_pow : (((yU ^ e_x : R'ˣ) : R') ^ d) * (((yU ^ w_s : R'ˣ) : R') ^ k_x) * (yU : R') =
        1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
        ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
        ← zpow_add, ← zpow_add_one]
      have hexp : e_x * (d : ℤ) + w_s * (k_x : ℤ) + 1 = 0 := by linarith only [hdeg_x]
      rw [hexp, zpow_zero, Units.val_one]
    calc
      ((yU ^ e_x : R'ˣ) : R') ^ d * (((yU ^ w_s : R'ˣ) : R') ^ k_x * t ^ k_x) *
          Polynomial.aeval (R := E') t P' ^ d * (yU : R')
        = (((yU ^ e_x : R'ˣ) : R') ^ d * ((yU ^ w_s : R'ˣ) : R') ^ k_x * (yU : R')) *
            (t ^ k_x * Polynomial.aeval (R := E') t P' ^ d) := by ring
      _ = t ^ k_x * Polynomial.aeval (R := E') t P' ^ d := by rw [hyU_pow, one_mul]
  rw [hrel]
  exact congr_arg _ hxy

end Helpers

/-- In `GradedFiberQuot Q d c f`, the image of `Y` is nonzero whenever `Q ≠ 0`, `c ≠ 0`,
and `f` is irreducible. -/
theorem gradedFiberQuot_mk_Y_ne_zero {K : Type*} [Field K] {σ : Type*}
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (d : ℕ)
    {c : K} (hc : c ≠ 0) {f : MvPolynomial (Fin 2) K} (hf : Irreducible f) :
    (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
      (X (Sum.inr (Sum.inl ()))) : GradedFiberQuot Q d c f) ≠ 0 := by
  intro h0
  have h1 := congr_arg (fun u ↦ baseQuotToMvPolyL hQ f (gradedEvalXOne Q d hc f u)) h0
  rw [gradedEvalXOne_X_Y, map_mul, map_mul, baseQuotToMvPolyL_mk_X_Y, map_zero, map_zero] at h1
  have hC : baseQuotToMvPolyL hQ f (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (C c⁻¹)) =
      algebraMap K (MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K))) c⁻¹ := by
    rw [← Ideal.Quotient.algebraMap_eq, C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (σ ⊕ Unit ⊕ Fin 2) K) (BaseQuot Q f),
      AlgHom.commutes]
  rw [hC] at h1
  have hQ0 : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q ≠ 0 := fun h ↦
    hQ (IsFractionRing.injective (MvPolynomial σ K) _ (h.trans (map_zero _).symm))
  have hfL : MvPolynomial.map (algebraMap K (FractionRing (MvPolynomial σ K))) f ≠ 0 := fun h ↦
    hf.ne_zero (map_injective (algebraMap K _) (algebraMap K _).injective
      (h.trans (map_zero _).symm))
  have hc_ne : (algebraMap K (MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K))) c⁻¹) ≠ 0 :=
    fun h ↦ inv_ne_zero hc ((algebraMap K _).injective (h.trans (map_zero _).symm))
  have hC_ne : (-C (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) Q)⁻¹ :
      MvPolynomial (Fin 2) (FractionRing (MvPolynomial σ K))) ≠ 0 := by
    rw [neg_ne_zero]
    intro h
    exact inv_ne_zero hQ0 (C_injective _ _ (h.trans (map_zero _).symm))
  exact mul_ne_zero hc_ne (mul_ne_zero hC_ne hfL) h1

/-- Given a graded generalized slice structure on `GradedFiberQuot Q d c f` with `2 ≤ d` and `f`
irreducible non-linearizable over an infinite field `K`, derive a contradiction by lifting to a
polynomial slice of `BaseQuot Q f` and obtaining a coordinate polynomial factorization of `f`. -/
theorem false_of_graded_slice_structure {K : Type*} [Field K] [Infinite K] {σ : Type*} [Finite σ]
    {Q : MvPolynomial σ K} (hQ : Q ≠ 0) {d : ℕ} (hd : 2 ≤ d) {c : K} (hc : c ≠ 0)
    {f : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hnlin : ¬ (IsLinearizable f ∨ ∃ u : MvPolynomial (Fin 2) K, u.IsCoordinate ∧
      f ∈ Algebra.adjoin K ({u} : Set (MvPolynomial (Fin 2) K))))
    (hIH : ∀ (D₀ : HigherDerivation K (BaseQuot Q f)) (hD₀ : D₀.IsLFI) (i : σ),
      Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X (Sum.inl i)) ∈ D₀.kerSubalgebra hD₀.1)
    {M : ℚ} {Dh : HigherDerivation K (GradedFiberQuot Q d c f)} (hDh : Dh.IsLFI)
    (hDh_nt : Dh.kerSubalgebra hDh.1 ≠ ⊤)
    (hHom : IsHomogeneousOfSlope (gradedComp Q d c f) Dh M)
    (hyB_ker : Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
      (X (Sum.inr (Sum.inl ()))) ∈ Dh.kerSubalgebra hDh.1)
    (hker_hom : ∀ (k : ℤ) (a : GradedFiberQuot Q d c f), a ≠ 0 →
      gradedComp Q d c f k a = a → a ∈ Dh.kerSubalgebra hDh.1 →
      ∃ (b₀ : GradedFiberQuot Q d c f) (r : ℕ), b₀ ∈ Dh.kerSubalgebra hDh.1 ∧
        gradedComp Q d c f 0 b₀ = b₀ ∧
        a = b₀ * (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
          (X (Sum.inr (Sum.inl ())))) ^ r)
    {R' : Type*} [CommRing R'] [IsDomain R'] [Algebra K R']
    [Algebra (GradedFiberQuot Q d c f) R'] [IsScalarTower K (GradedFiberQuot Q d c f) R']
    (hB_inj : Function.Injective (algebraMap (GradedFiberQuot Q d c f) R'))
    (hC₀_unit : ∀ u : nonZeroDivisors ((Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f)),
      IsUnit (algebraMap (GradedFiberQuot Q d c f) R' (baseQuotToGraded Q d c f u.1.1)))
    (E : Subalgebra K R') (yU : R'ˣ) (w_s : ℤ) (s' t : R')
    (ht_def : t = ((yU ^ (-w_s) : R'ˣ) : R') * s' ^ d)
    (hyU_eq : (yU : R') = algebraMap (GradedFiberQuot Q d c f) R'
      (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
        (X (Sum.inr (Sum.inl ())))))
    (hmem_E : ∀ a : GradedFiberQuot Q d c f, a ∈ Dh.kerSubalgebra hDh.1 →
      gradedComp Q d c f 0 a = a → algebraMap (GradedFiberQuot Q d c f) R' a ∈ E)
    (hE_frac : ∀ e : E, ∃ a₀ b₀ : GradedFiberQuot Q d c f, b₀ ≠ 0 ∧
      a₀ ∈ Dh.kerSubalgebra hDh.1 ∧ gradedComp Q d c f 0 a₀ = a₀ ∧
      b₀ ∈ Dh.kerSubalgebra hDh.1 ∧ gradedComp Q d c f 0 b₀ = b₀ ∧
      e.1 * algebraMap (GradedFiberQuot Q d c f) R' b₀ =
        algebraMap (GradedFiberQuot Q d c f) R' a₀)
    (hgcd : Int.gcd (d : ℤ) w_s = 1)
    (ht_inj_E : Function.Injective (Polynomial.aeval (R := E) t))
    (hnorm : ∀ (n : ℤ) (a : GradedFiberQuot Q d c f), gradedComp Q d c f n a = a →
      ∃ (e : ℤ) (k : ℕ) (P : Polynomial E), k < d ∧ e * (d : ℤ) + (k : ℤ) * w_s = n ∧
        algebraMap (GradedFiberQuot Q d c f) R' a =
          ((yU ^ e : R'ˣ) : R') * s' ^ k * Polynomial.aeval (R := E) t P)
    (ht_frac : ∃ (a b₀ : GradedFiberQuot Q d c f) (k : ℕ), b₀ ≠ 0 ∧
      b₀ ∈ Dh.kerSubalgebra hDh.1 ∧ gradedComp Q d c f 0 b₀ = b₀ ∧
      gradedComp Q d c f ((k : ℤ) * (d : ℤ)) a = a ∧
      t * algebraMap (GradedFiberQuot Q d c f) R' (b₀ *
        (Ideal.Quotient.mk (Ideal.span {fiberPoly Q d (Polynomial.C c) f 0})
          (X (Sum.inr (Sum.inl ())))) ^ k) =
        algebraMap (GradedFiberQuot Q d c f) R' a) : False := by
  classical
  let B := GradedFiberQuot Q d c f
  have : IsDomain B := isDomain_gradedFiberQuot hQ d hc hf
  have : IsDomain (BaseQuot Q f) :=
    isDomain_quotient_linearHypersurface hQ (exists_mem_support_ne_zero_of_irreducible hf) 0
  let xB : B := Ideal.Quotient.mk _ (X (Sum.inl none))
  let yB : B := Ideal.Quotient.mk _ (X (Sum.inr (Sum.inl ())))
  have hyB_ne : yB ≠ 0 := gradedFiberQuot_mk_Y_ne_zero hQ d hc hf
  have hxB_hom : gradedComp Q d c f (-1) xB = xB := by
    simpa [xB] using gradedComp_mk_X Q d c f (Sum.inl none)
  let C₀ : Subalgebra K (BaseQuot Q f) :=
    (Dh.kerSubalgebra hDh.1).comap (baseQuotToGraded Q d c f)
  let E' := FractionRing C₀
  let φ₀ : BaseQuot Q f →ₐ[K] R' :=
    (IsScalarTower.toAlgHom K B R').comp (baseQuotToGraded Q d c f)
  have hφ₀_inj : Function.Injective φ₀ :=
    hB_inj.comp (baseQuotToGraded_injective Q d hc f)
  let toR' : E' →ₐ[K] R' :=
    IsLocalization.liftAlgHom (M := nonZeroDivisors C₀) (f := φ₀.comp C₀.val) hC₀_unit
  let _ : Algebra E' R' := toR'.toRingHom.toAlgebra
  have : IsScalarTower K E' R' := IsScalarTower.of_algebraMap_eq' (by
    ext k; exact (toR'.commutes k).symm)
  have htoR'_alg : ∀ z : E', algebraMap E' R' z = toR' z := fun _ ↦ rfl
  have htoR'_inj : Function.Injective toR' := (toR'.toRingHom).injective
  have htoR'_C₀ : ∀ u : C₀, toR' (algebraMap C₀ E' u) = φ₀ u.1 := fun u ↦ by
    change IsLocalization.lift _ (algebraMap C₀ E' u) = _
    exact IsLocalization.lift_eq _ u
  have hex_E' : ∀ e : E, ∃ z : E', toR' z = e.1 := fun e ↦ by
    obtain ⟨a₀, b₀, hb₀0, ha₀k, ha₀h, hb₀k, hb₀h, heq⟩ := hE_frac e
    let a : BaseQuot Q f := gradedEvalXOne Q d hc f a₀
    let b : BaseQuot Q f := gradedEvalXOne Q d hc f b₀
    have ha_back : baseQuotToGraded Q d c f a = a₀ :=
      congr_arg Subtype.val ((gradedDegZeroAlgEquivBaseQuot Q d hc f).symm_apply_apply ⟨a₀, ha₀h⟩)
    have hb_back : baseQuotToGraded Q d c f b = b₀ :=
      congr_arg Subtype.val ((gradedDegZeroAlgEquivBaseQuot Q d hc f).symm_apply_apply ⟨b₀, hb₀h⟩)
    have ha_C₀ : a ∈ C₀ := by
      change baseQuotToGraded Q d c f a ∈ Dh.kerSubalgebra hDh.1; rwa [ha_back]
    have hb_C₀ : b ∈ C₀ := by
      change baseQuotToGraded Q d c f b ∈ Dh.kerSubalgebra hDh.1; rwa [hb_back]
    have hb_ne : (⟨b, hb_C₀⟩ : C₀) ≠ 0 := fun h0 ↦
      hb₀0 (by rw [← hb_back, show b = 0 from congr_arg Subtype.val h0, map_zero])
    have hbE0 : algebraMap C₀ E' ⟨b, hb_C₀⟩ ≠ 0 := fun h0 ↦
      hb_ne (IsFractionRing.injective C₀ E' (h0.trans (map_zero _).symm))
    refine ⟨algebraMap C₀ E' ⟨a, ha_C₀⟩ / algebraMap C₀ E' ⟨b, hb_C₀⟩, ?_⟩
    have hφb0 : φ₀ b ≠ 0 := fun h0 ↦ hb_ne (Subtype.ext (hφ₀_inj (h0.trans (map_zero _).symm)))
    apply mul_right_cancel₀ hφb0
    rw [← htoR'_C₀ ⟨b, hb_C₀⟩, ← map_mul, div_mul_cancel₀ _ hbE0, htoR'_C₀ ⟨a, ha_C₀⟩,
      htoR'_C₀ ⟨b, hb_C₀⟩]
    change algebraMap B R' (baseQuotToGraded Q d c f a) =
      e.1 * algebraMap B R' (baseQuotToGraded Q d c f b)
    rw [ha_back, hb_back]
    exact heq.symm
  let toE'Fun : E → E' := fun e ↦ Classical.choose (hex_E' e)
  have htoE' : ∀ e : E, toR' (toE'Fun e) = e.1 := fun e ↦ Classical.choose_spec (hex_E' e)
  let toE' : E →ₐ[K] E' :=
    { toFun := toE'Fun
      map_one' := htoR'_inj (by rw [htoE', map_one]; rfl)
      map_mul' := fun x y ↦ htoR'_inj (by rw [map_mul, htoE', htoE', htoE']; rfl)
      map_zero' := htoR'_inj (by rw [htoE', map_zero]; rfl)
      map_add' := fun x y ↦ htoR'_inj (by rw [map_add, htoE', htoE', htoE']; rfl)
      commutes' := fun r ↦ htoR'_inj (by rw [htoE', AlgHom.commutes]; rfl) }
  have haeval_toE' : ∀ P : Polynomial E,
      Polynomial.aeval (R := E) t P = Polynomial.aeval (R := E') t (P.map toE'.toRingHom) :=
    fun P ↦ (aeval_map_eq toE'.toRingHom htoE' t P).symm
  have ht_inj_E' : Function.Injective (Polynomial.aeval (R := E') t) :=
    aeval_injective_fractionRing E (φ₀.comp C₀.val) (hφ₀_inj.comp Subtype.val_injective)
      (fun u ↦ hmem_E _ u.2 (gradedComp_baseQuotToGraded Q d c f u.1)) t ht_inj_E htoR'_C₀
  have hφ₀_in_Et : ∀ u : BaseQuot Q f,
      ∃ P : Polynomial E', Polynomial.aeval (R := E') t P = φ₀ u := fun u ↦ by
    obtain ⟨e_u, k_u, P, hk_lt, hdeg_eq, hval⟩ :=
      hnorm 0 (baseQuotToGraded Q d c f u) (gradedComp_baseQuotToGraded Q d c f u)
    have hd_dvd_kw : (d : ℤ) ∣ (k_u : ℤ) * w_s := ⟨-e_u, by linarith only [hdeg_eq]⟩
    have hd_dvd_k : (d : ℤ) ∣ (k_u : ℤ) :=
      (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).dvd_of_dvd_mul_right hd_dvd_kw
    have hk0 : k_u = 0 := by
      have hd_nat : d ∣ k_u := Int.ofNat_dvd.mp hd_dvd_k
      rcases eq_or_ne k_u 0 with rfl | hk_ne
      · rfl
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk_ne) hd_nat) (by omega)
    have he0 : e_u = 0 := by
      rw [hk0, Nat.cast_zero, zero_mul, add_zero] at hdeg_eq
      exact (mul_eq_zero.mp hdeg_eq).resolve_right (by omega)
    refine ⟨P.map toE'.toRingHom, ?_⟩
    rw [← haeval_toE' P]
    change Polynomial.aeval (R := E) t P = algebraMap B R' (baseQuotToGraded Q d c f u)
    rw [hval, he0, hk0, zpow_zero, pow_zero, Units.val_one, one_mul, one_mul]
  obtain ⟨a_t, b₀_t, k_t, hb₀_t_ne, hb₀_t_ker, hb₀_t_hom, ha_t_hom, ht_eq⟩ := ht_frac
  obtain ⟨a₀_t, ha₀_t_hom, ha_t_eq⟩ :=
    exists_deg_zero_mul_y_pow_of_gradedComp Q (by omega) c f k_t ha_t_hom
  let a_base : BaseQuot Q f := gradedEvalXOne Q d hc f a₀_t
  let b_base_val : BaseQuot Q f := gradedEvalXOne Q d hc f b₀_t
  have ha_t_back : baseQuotToGraded Q d c f a_base = a₀_t :=
    congr_arg Subtype.val
      ((gradedDegZeroAlgEquivBaseQuot Q d hc f).symm_apply_apply ⟨a₀_t, ha₀_t_hom⟩)
  have hb_t_back : baseQuotToGraded Q d c f b_base_val = b₀_t :=
    congr_arg Subtype.val
      ((gradedDegZeroAlgEquivBaseQuot Q d hc f).symm_apply_apply ⟨b₀_t, hb₀_t_hom⟩)
  have hb_base_C₀ : b_base_val ∈ C₀ := by
    change baseQuotToGraded Q d c f b_base_val ∈ Dh.kerSubalgebra hDh.1; rwa [hb_t_back]
  let b_base : C₀ := ⟨b_base_val, hb_base_C₀⟩
  have hb_base_ne : b_base ≠ 0 := fun h0 ↦
    hb₀_t_ne (by rw [← hb_t_back, show b_base_val = 0 from congr_arg Subtype.val h0, map_zero])
  have ht_base : t * φ₀ b_base.1 = φ₀ a_base := by
    have hyk_ne : algebraMap B R' (yB ^ k_t) ≠ 0 := fun h0 ↦
      pow_ne_zero k_t hyB_ne (hB_inj (h0.trans (map_zero _).symm))
    apply mul_right_cancel₀ hyk_ne
    change t * algebraMap B R' (baseQuotToGraded Q d c f b_base_val) *
        algebraMap B R' (yB ^ k_t) =
      algebraMap B R' (baseQuotToGraded Q d c f a_base) * algebraMap B R' (yB ^ k_t)
    rw [ha_t_back, hb_t_back, mul_assoc, ← map_mul, ← map_mul, ← ha_t_eq]
    exact ht_eq
  let polyOfFun : BaseQuot Q f → Polynomial E' := fun u ↦ Classical.choose (hφ₀_in_Et u)
  have hpolyOf : ∀ u : BaseQuot Q f, Polynomial.aeval (R := E') t (polyOfFun u) = φ₀ u :=
    fun u ↦ Classical.choose_spec (hφ₀_in_Et u)
  let polyOf : BaseQuot Q f →ₐ[K] Polynomial E' :=
    { toFun := polyOfFun
      map_one' := ht_inj_E' (by rw [hpolyOf, map_one, map_one])
      map_mul' := fun x y ↦ ht_inj_E' (by rw [map_mul, hpolyOf, hpolyOf, hpolyOf, map_mul])
      map_zero' := ht_inj_E' (by rw [hpolyOf, map_zero, map_zero])
      map_add' := fun x y ↦ ht_inj_E' (by rw [map_add, hpolyOf, hpolyOf, hpolyOf, map_add])
      commutes' := fun r ↦ ht_inj_E' (by
        rw [hpolyOf, AlgHom.commutes]
        change algebraMap K R' r = Polynomial.aeval (R := E') t (Polynomial.C (algebraMap K E' r))
        rw [Polynomial.aeval_C, htoR'_alg, AlgHom.commutes]) }
  have hpolyOf_app : ∀ u : BaseQuot Q f, Polynomial.aeval (R := E') t (polyOf u) = φ₀ u := hpolyOf
  have hpolyOf_inj : Function.Injective polyOf := fun u₁ u₂ h ↦
    hφ₀_inj (by rw [← hpolyOf_app, ← hpolyOf_app, h])
  have hpolyOf_C₀ : ∀ u : C₀, polyOf u.1 = Polynomial.C (algebraMap C₀ E' u) := fun u ↦
    ht_inj_E' (by rw [hpolyOf_app, Polynomial.aeval_C, htoR'_alg, htoR'_C₀])
  have hpolyOf_a_base : polyOf a_base = Polynomial.C (algebraMap C₀ E' b_base) * Polynomial.X :=
    ht_inj_E' (by
      rw [hpolyOf_app, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, htoR'_alg, htoR'_C₀,
        mul_comm]
      exact ht_base.symm)
  have hgen_base : Algebra.adjoin K (Set.range (fun v : σ ⊕ Unit ⊕ Fin 2 ↦
      (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X v) : BaseQuot Q f))) = ⊤ := by
    rw [_root_.eq_top_iff]
    rintro u -
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective u
    induction H using MvPolynomial.induction_on with
    | C r => rw [C_eq_algebraMap]; exact Subalgebra.algebraMap_mem _ r
    | add p q ihp ihq => rw [map_add]; exact Subalgebra.add_mem _ ihp ihq
    | mul_X p v ih => rw [map_mul]; exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨v, rfl⟩)
  obtain ⟨Ψ, hΨ, hΨ_nt, hC₀_le_Ψ⟩ :=
    exists_rescaled_shift_LFI (fun v : σ ⊕ Unit ⊕ Fin 2 ↦
      (Ideal.Quotient.mk (Ideal.span {basePoly Q f}) (X v) : BaseQuot Q f))
      hgen_base C₀ polyOf hpolyOf_inj hpolyOf_C₀ a_base b_base hb_base_ne hpolyOf_a_base
  have hC₀_eq_Ψ : C₀ = Ψ.kerSubalgebra hΨ.1 :=
    comap_eq_kerSubalgebra_of_le hQ hc hf hDh hDh_nt hHom hyB_ker hker_hom hΨ hΨ_nt hC₀_le_Ψ
  have hfac_f := exists_poly_factor_of_graded_slice hd toE'.toRingHom yU w_s s' t ht_def hyU_eq
    haeval_toE' (hnorm (-1) xB hxB_hom)
  exact false_of_baseQuot_poly_slice hQ hc hf hnlin C₀ hΨ hΨ_nt hC₀_eq_Ψ (hIH Ψ hΨ)
    φ₀ hφ₀_inj hC₀_unit htoR'_C₀ t ht_inj_E' hφ₀_in_Et a_base b_base hb_base_ne ht_base hfac_f


end MvPolynomial
