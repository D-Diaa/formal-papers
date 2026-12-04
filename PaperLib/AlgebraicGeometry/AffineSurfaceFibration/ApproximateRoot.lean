module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Adjoin.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Approximate Roots, Bivariate Minimal Polynomials, and Rational Min-Affine IVT

This module provides three algebraic building blocks used in the characteristic-zero proof of the
Abhyankar–Moh–Suzuki epimorphism theorem:

1. **Approximate roots** (`Polynomial.exists_approximateRoot`, `Polynomial.approximateRoot_unique`,
   `Polynomial.approximateRoot_map`): for any monic polynomial `F ∈ A[Y]` of degree `d * q` over a
   nontrivial commutative ring `A` in which `d > 0` is a unit, there exists a unique monic
   `G ∈ A[Y]` of degree `q` with `deg (F - G ^ d) < (d - 1) * q`, and formation of `G` commutes
   with ring homomorphisms.
2. **Bivariate minimal polynomial and derivative divisibility**
   (`Polynomial.exists_bivariate_minpoly`,
   `Polynomial.derivative_eval₂_dvd_derivative_of_X_mem_adjoin`): for `x, y ∈ k[T]` with `x` monic
   of positive degree `m` and `T ∈ k[x, y]`, constructs via Cayley–Hamilton a monic polynomial
   `F ∈ k[X][Y]` of `Y`-degree `m` vanishing at `(x, y)`, and shows that whenever `(x, y)` satisfies
   no nonzero relation of `Y`-degree `< m`, `F_Y(x, y)` divides `x'(T)` in `k[T]`.
3. **Rational piecewise-linear IVT** (`exists_eq_of_min_affine_le_ge`): any two finite pointwise
   minima of rational affine functions that cross on `[t₁, t₂]` agree at some `t₀ ∈ [t₁, t₂] ∩ ℚ`.
-/

@[expose] public section

namespace Polynomial

/-! ### 1. Approximate roots of monic polynomials -/

section ApproximateRoot

private lemma degree_sub_lt_of_monic_eq {A : Type*} [CommRing A] {p q : Polynomial A}
    (hp : p.Monic) (hq : q.Monic) (hdeg : p.natDegree = q.natDegree) :
    (p - q).degree < (p.natDegree : WithBot ℕ) := by
  by_cases h0 : p - q = 0
  · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree h0]
    norm_cast
    apply Nat.lt_of_le_of_ne
    · calc (p - q).natDegree ≤ max p.natDegree q.natDegree := natDegree_sub_le p q
        _ = p.natDegree := by rw [hdeg, max_self]
    · intro heq
      have hlc : (p - q).coeff p.natDegree = 0 := by
        rw [coeff_sub, ← leadingCoeff, hp.leadingCoeff, hdeg, ← leadingCoeff, hq.leadingCoeff,
          sub_self]
      have hne : (p - q).coeff (p - q).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h0
      rw [heq] at hne
      exact hne hlc

private lemma monic_add_C_mul_X_pow {A : Type*} [CommRing A] [Nontrivial A]
    {G : Polynomial A} {q j : ℕ} (hG : G.Monic) (hGq : G.natDegree = q) (hj : j < q) (a : A) :
    (G + C a * X ^ j).Monic ∧ (G + C a * X ^ j).natDegree = q := by
  have hlt : (C a * X ^ j).degree < G.degree := by
    rw [degree_eq_natDegree hG.ne_zero, hGq]
    calc (C a * X ^ j).degree ≤ (j : WithBot ℕ) := degree_C_mul_X_pow_le j a
      _ < (q : WithBot ℕ) := WithBot.coe_lt_coe.mpr hj
  have hmon : (G + C a * X ^ j).Monic := hG.add_of_left hlt
  have hdeg : (G + C a * X ^ j).natDegree = q := by
    have := natDegree_add_eq_left_of_degree_lt hlt
    omega
  exact ⟨hmon, hdeg⟩

private lemma degree_binom_term_lt {A : Type*} [CommRing A] [Nontrivial A]
    {G : Polynomial A} {d q j : ℕ} (hG : G.Monic) (hGq : G.natDegree = q) (hj : j < q)
    (a : A) {i : ℕ} (hi : i ≤ d - 2) (hd : 2 ≤ d) :
    ((C a * X ^ j) ^ (d - i) * G ^ i * C ((d.choose i : ℕ) : A)).degree <
      (((d - 1) * q + j : ℕ) : WithBot ℕ) := by
  have h1 : ((C a * X ^ j) ^ (d - i)).degree ≤ (((d - i) * j : ℕ) : WithBot ℕ) := by
    calc ((C a * X ^ j) ^ (d - i)).degree
        ≤ (d - i) • (C a * X ^ j).degree := degree_pow_le _ _
      _ ≤ (d - i) • (j : WithBot ℕ) := nsmul_le_nsmul_right (degree_C_mul_X_pow_le j a) _
      _ = (((d - i) * j : ℕ) : WithBot ℕ) := by simp [nsmul_eq_mul]
  have h2 : (G ^ i).degree ≤ ((i * q : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree (hG.pow i).ne_zero, hG.natDegree_pow, hGq]
  have h3 : (C ((d.choose i : ℕ) : A)).degree ≤ (0 : WithBot ℕ) := degree_C_le
  have hle : ((C a * X ^ j) ^ (d - i) * G ^ i * C ((d.choose i : ℕ) : A)).degree ≤
      (((d - i) * j + i * q : ℕ) : WithBot ℕ) := by
    calc ((C a * X ^ j) ^ (d - i) * G ^ i * C ((d.choose i : ℕ) : A)).degree
        ≤ ((C a * X ^ j) ^ (d - i) * G ^ i).degree + (C ((d.choose i : ℕ) : A)).degree :=
          degree_mul_le _ _
      _ ≤ ((C a * X ^ j) ^ (d - i)).degree + (G ^ i).degree + 0 :=
          add_le_add (degree_mul_le _ _) h3
      _ ≤ (((d - i) * j : ℕ) : WithBot ℕ) + ((i * q : ℕ) : WithBot ℕ) + 0 :=
          add_le_add (add_le_add h1 h2) le_rfl
      _ = (((d - i) * j + i * q : ℕ) : WithBot ℕ) := by
          rw [add_zero]; exact_mod_cast rfl
  refine lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr ?_)
  have hlt_mul : (d - 1 - i) * j < (d - 1 - i) * q :=
    Nat.mul_lt_mul_of_pos_left hj (by omega)
  have h1' : (d - i) * j = j + (d - 1 - i) * j := by
    calc (d - i) * j = (1 + (d - 1 - i)) * j := by congr 1; omega
      _ = j + (d - 1 - i) * j := by rw [add_mul, one_mul]
  have h2' : (d - 1) * q = i * q + (d - 1 - i) * q := by
    calc (d - 1) * q = (i + (d - 1 - i)) * q := by congr 1; omega
      _ = i * q + (d - 1 - i) * q := add_mul _ _ _
  calc (d - i) * j + i * q = j + (d - 1 - i) * j + i * q := by rw [h1']
    _ < j + (d - 1 - i) * q + i * q := by omega
    _ = (d - 1) * q + j := by rw [h2']; omega

/-- **Existence of approximate roots**: over any nontrivial commutative ring `A` in which `d > 0`
is a unit, every monic polynomial `F ∈ A[Y]` of degree `d * q` admits a monic polynomial
`G ∈ A[Y]` of degree `q` such that `deg (F - G ^ d) < (d - 1) * q`. -/
theorem exists_approximateRoot {A : Type*} [CommRing A] [Nontrivial A] {d q : ℕ}
    (hd_pos : 0 < d) (hd : IsUnit (d : A))
    (F : Polynomial A) (hF_monic : F.Monic) (hF_deg : F.natDegree = d * q) :
    ∃ G : Polynomial A, G.Monic ∧ G.natDegree = q ∧
      (F - G ^ d).degree < (((d - 1) * q : ℕ) : WithBot ℕ) := by
  have hstep : ∀ k ≤ q, ∃ G : Polynomial A, G.Monic ∧ G.natDegree = q ∧
      (F - G ^ d).degree < ((d * q - k : ℕ) : WithBot ℕ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨X ^ q, monic_X_pow q, natDegree_X_pow q, ?_⟩
      have hpow : ((X ^ q : Polynomial A) ^ d).Monic := (monic_X_pow q).pow d
      have hpow_deg : ((X ^ q : Polynomial A) ^ d).natDegree = d * q := by
        rw [(monic_X_pow q).natDegree_pow, natDegree_X_pow]
      have hlt := degree_sub_lt_of_monic_eq hF_monic hpow (hF_deg.trans hpow_deg.symm)
      simpa [hF_deg] using hlt
    | succ k ih =>
      intro hk
      obtain ⟨G, hG, hGq, hGrem⟩ := ih (Nat.le_of_succ_le hk)
      let j : ℕ := q - k - 1
      have hj_lt : j < q := by omega
      let m₀ : ℕ := (d - 1) * q + j
      have hdq_eq : (d - 1) * q + q = d * q := by
        calc (d - 1) * q + q = (d - 1 + 1) * q := by ring
          _ = d * q := by rw [Nat.sub_add_cancel hd_pos]
      have hm₀_eq : m₀ = d * q - (k + 1) := by dsimp only [m₀, j]; omega
      have hm₀_succ : m₀ + 1 = d * q - k := by omega
      let c : A := (F - G ^ d).coeff m₀
      let u : Aˣ := hd.unit
      have hu : (u : A) = (d : A) := IsUnit.unit_spec hd
      let a : A := (u⁻¹ : Aˣ) * c
      have hda : (d : A) * a = c := by
        dsimp only [a]
        rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
      let G' : Polynomial A := G + C a * X ^ j
      obtain ⟨hG', hG'q⟩ := monic_add_C_mul_X_pow hG hGq hj_lt a
      refine ⟨G', hG', hG'q, ?_⟩
      rw [← hm₀_eq]
      have hR_deg : (F - G ^ d).degree ≤ (m₀ : WithBot ℕ) := by
        by_cases h0 : F - G ^ d = 0
        · rw [h0, degree_zero]; exact bot_le
        · rw [degree_eq_natDegree h0] at hGrem ⊢
          norm_cast at hGrem ⊢
          omega
      have hbin : G' ^ d - G ^ d =
          C c * (G ^ (d - 1) * X ^ j) +
            ∑ i ∈ Finset.range (d - 1),
              (C a * X ^ j) ^ (d - i) * G ^ i * C ((d.choose i : ℕ) : A) := by
        have hpow : G' ^ d =
            ∑ i ∈ Finset.range (d + 1),
              (C a * X ^ j) ^ (d - i) * G ^ i * C ((d.choose i : ℕ) : A) := by
          dsimp only [G']
          rw [add_pow]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show (d.choose i : Polynomial A) = C ((d.choose i : ℕ) : A) by simp]
          ring
        rw [hpow, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self,
          Nat.cast_one, map_one, mul_one, add_sub_cancel_right]
        have hd_split : d = (d - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
        conv_lhs => rw [hd_split, Finset.sum_range_succ]
        rw [add_comm]
        congr 1
        · have hsub : (d - 1) + 1 - (d - 1) = 1 := by omega
          have hch : ((d - 1) + 1).choose (d - 1) = d := by
            rw [← hd_split, ← Nat.choose_symm (Nat.sub_le d 1), Nat.sub_sub_self hd_pos,
              Nat.choose_one_right]
          rw [hsub, pow_one, hch]
          calc C a * X ^ j * G ^ (d - 1) * C (d : A)
              = (C (d : A) * C a) * (G ^ (d - 1) * X ^ j) := by ring
            _ = C ((d : A) * a) * (G ^ (d - 1) * X ^ j) := by rw [← C_mul]
            _ = C c * (G ^ (d - 1) * X ^ j) := by rw [hda]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hd_split]
      have hrem_split : F - G' ^ d =
          ((F - G ^ d) - C c * (G ^ (d - 1) * X ^ j)) -
            ∑ i ∈ Finset.range (d - 1),
              (C a * X ^ j) ^ (d - i) * G ^ i * C ((d.choose i : ℕ) : A) := by
        rw [show F - G' ^ d = (F - G ^ d) - (G' ^ d - G ^ d) by ring, hbin]; ring
      rw [hrem_split]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · have hmon : (G ^ (d - 1) * X ^ j).Monic := (hG.pow (d - 1)).mul (monic_X_pow j)
        have hdeg : (G ^ (d - 1) * X ^ j).natDegree = m₀ := by
          rw [(hG.pow (d - 1)).natDegree_mul (monic_X_pow j), hG.natDegree_pow, hGq,
            natDegree_X_pow]
        have hmain_le : (C c * (G ^ (d - 1) * X ^ j)).degree ≤ (m₀ : WithBot ℕ) := by
          calc (C c * (G ^ (d - 1) * X ^ j)).degree
              ≤ (C c).degree + (G ^ (d - 1) * X ^ j).degree := degree_mul_le _ _
            _ ≤ 0 + (m₀ : WithBot ℕ) := by
                rw [degree_eq_natDegree hmon.ne_zero, hdeg]
                exact add_le_add degree_C_le le_rfl
            _ = (m₀ : WithBot ℕ) := zero_add _
        have hdiff_le : ((F - G ^ d) - C c * (G ^ (d - 1) * X ^ j)).degree ≤ (m₀ : WithBot ℕ) :=
          le_trans (degree_sub_le _ _) (max_le hR_deg hmain_le)
        by_cases h0 : (F - G ^ d) - C c * (G ^ (d - 1) * X ^ j) = 0
        · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree h0] at hdiff_le ⊢
          norm_cast at hdiff_le ⊢
          refine Nat.lt_of_le_of_ne hdiff_le fun heq ↦ ?_
          have hmon_c : (G ^ (d - 1) * X ^ j).coeff m₀ = 1 := by
            rw [← hdeg]; exact hmon.leadingCoeff
          have hcoeff : ((F - G ^ d) - C c * (G ^ (d - 1) * X ^ j)).coeff m₀ = 0 := by
            rw [coeff_sub, coeff_C_mul, hmon_c, mul_one]; exact sub_self c
          have hne := leadingCoeff_ne_zero.mpr h0
          rw [leadingCoeff, heq] at hne
          exact hne hcoeff
      · by_cases hd2 : d = 1
        · subst hd2; simp
        · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
          exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m₀)).mpr fun i hi ↦
            degree_binom_term_lt hG hGq hj_lt a
              (by rw [Finset.mem_range] at hi; omega) (by omega)
  obtain ⟨G, hG, hGq, hrem⟩ := hstep q le_rfl
  refine ⟨G, hG, hGq, ?_⟩
  have hmul : d * q - q = (d - 1) * q := by rw [Nat.sub_mul, one_mul]
  rwa [hmul] at hrem

/-- **Uniqueness of approximate roots**: over any nontrivial commutative ring `A` in which `d > 0`
is a unit, two monic polynomials `G₁, G₂ ∈ A[Y]` of degree `q` with
`deg (F - Gᵢ ^ d) < (d - 1) * q` are equal. -/
theorem approximateRoot_unique {A : Type*} [CommRing A] [Nontrivial A] {d q : ℕ}
    (hd_pos : 0 < d) (hd : IsUnit (d : A)) {F G₁ G₂ : Polynomial A}
    (hG₁ : G₁.Monic) (hG₁q : G₁.natDegree = q)
    (hG₁_rem : (F - G₁ ^ d).degree < (((d - 1) * q : ℕ) : WithBot ℕ))
    (hG₂ : G₂.Monic) (hG₂q : G₂.natDegree = q)
    (hG₂_rem : (F - G₂ ^ d).degree < (((d - 1) * q : ℕ) : WithBot ℕ)) :
    G₁ = G₂ := by
  by_contra hne
  have hdiff_ne : G₁ - G₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : (G₁ ^ d - G₂ ^ d).degree < (((d - 1) * q : ℕ) : WithBot ℕ) := by
    have : G₁ ^ d - G₂ ^ d = (F - G₂ ^ d) - (F - G₁ ^ d) := by ring
    rw [this]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hG₂_rem hG₁_rem)
  let S : Polynomial A := ∑ i ∈ Finset.range d, G₁ ^ i * G₂ ^ (d - 1 - i)
  have hfac : (G₁ - G₂) * S = G₁ ^ d - G₂ ^ d := by
    dsimp only [S]
    rw [mul_comm, geom_sum₂_mul]
  have hterm_mon : ∀ i ∈ Finset.range d,
      (G₁ ^ i * G₂ ^ (d - 1 - i)).Monic ∧
        (G₁ ^ i * G₂ ^ (d - 1 - i)).natDegree = (d - 1) * q := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hm1 : (G₁ ^ i).Monic := hG₁.pow i
    have hm2 : (G₂ ^ (d - 1 - i)).Monic := hG₂.pow (d - 1 - i)
    refine ⟨hm1.mul hm2, ?_⟩
    rw [hm1.natDegree_mul hm2, hG₁.natDegree_pow, hG₂.natDegree_pow, hG₁q, hG₂q, ← add_mul]
    congr 1; omega
  have hS_deg_le : S.degree ≤ (((d - 1) * q : ℕ) : WithBot ℕ) := by
    refine le_trans (degree_sum_le _ _) ?_
    rw [Finset.sup_le_iff]
    intro i hi
    obtain ⟨hm, hd'⟩ := hterm_mon i hi
    rw [degree_eq_natDegree hm.ne_zero, hd']
  have hS_coeff : S.coeff ((d - 1) * q) = (d : A) := by
    dsimp only [S]
    change (lcoeff A ((d - 1) * q)) (∑ i ∈ Finset.range d, G₁ ^ i * G₂ ^ (d - 1 - i)) = (d : A)
    rw [map_sum]
    calc ∑ i ∈ Finset.range d, (G₁ ^ i * G₂ ^ (d - 1 - i)).coeff ((d - 1) * q)
        = ∑ _i ∈ Finset.range d, (1 : A) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hm, hd'⟩ := hterm_mon i hi
          rw [← hd', ← leadingCoeff, hm.leadingCoeff]
      _ = (d : A) := by simp
  have hd_ne : (d : A) ≠ 0 := hd.ne_zero
  have hS_ne : S ≠ 0 := fun h0 ↦ hd_ne (by rw [← hS_coeff, h0, coeff_zero])
  have hS_natDeg : S.natDegree = (d - 1) * q := by
    apply le_antisymm
    · rw [degree_eq_natDegree hS_ne] at hS_deg_le
      exact WithBot.coe_le_coe.mp hS_deg_le
    · exact le_natDegree_of_ne_zero (hS_coeff.symm ▸ hd_ne)
  have hS_lc : S.leadingCoeff = (d : A) := by
    rw [leadingCoeff, hS_natDeg, hS_coeff]
  have hmul_lc : (G₁ - G₂).leadingCoeff * S.leadingCoeff ≠ 0 := by
    rw [hS_lc]
    intro h0
    let u : Aˣ := hd.unit
    have hu : (u : A) = (d : A) := IsUnit.unit_spec hd
    have hlc0 : (G₁ - G₂).leadingCoeff = 0 := by
      have := congr_arg (fun x : A ↦ x * ↑(u⁻¹)) h0
      simpa [← hu, mul_assoc] using this
    exact leadingCoeff_ne_zero.mpr hdiff_ne hlc0
  have hmul_ne : (G₁ - G₂) * S ≠ 0 := by
    intro h0
    have hcoeff : ((G₁ - G₂) * S).coeff ((G₁ - G₂).natDegree + S.natDegree) =
        (G₁ - G₂).leadingCoeff * S.leadingCoeff := coeff_mul_degree_add_degree _ _
    rw [h0, coeff_zero] at hcoeff
    exact hmul_lc hcoeff.symm
  have hmul_deg : ((G₁ - G₂) * S).natDegree = (G₁ - G₂).natDegree + (d - 1) * q := by
    rw [natDegree_mul' hmul_lc, hS_natDeg]
  rw [← hfac, degree_eq_natDegree hmul_ne] at hdiff_deg
  have hlt : ((G₁ - G₂) * S).natDegree < (d - 1) * q := WithBot.coe_lt_coe.mp hdiff_deg
  omega

/-- Ring homomorphisms preserve the approximate-root specification. -/
theorem approximateRoot_map {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (ψ : A →+* B) {d q : ℕ} {F G : Polynomial A}
    (hG : G.Monic) (hGq : G.natDegree = q)
    (hrem : (F - G ^ d).degree < (((d - 1) * q : ℕ) : WithBot ℕ)) :
    (G.map ψ).Monic ∧ (G.map ψ).natDegree = q ∧
      (F.map ψ - (G.map ψ) ^ d).degree < (((d - 1) * q : ℕ) : WithBot ℕ) := by
  refine ⟨hG.map ψ, by rw [hG.natDegree_map, hGq], ?_⟩
  rw [← Polynomial.map_pow, ← Polynomial.map_sub]
  exact lt_of_le_of_lt degree_map_le hrem

end ApproximateRoot

/-! ### 2. Bivariate minimal polynomial via Cayley–Hamilton and derivative divisibility -/

section BivariateMinpoly

private lemma exists_comp_basis_repr {k : Type*} [Field k] {x : Polynomial k}
    (hx : x.Monic) (hm : 0 < x.natDegree) (p : Polynomial k) :
    ∃ a : Fin x.natDegree → Polynomial k,
      p = ∑ i : Fin x.natDegree, (a i).comp x * X ^ (i : ℕ) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hlt : p.natDegree < x.natDegree
    · refine ⟨fun i ↦ C (p.coeff i), ?_⟩
      ext j
      change p.coeff j = (lcoeff k j) (∑ i : Fin x.natDegree, (C (p.coeff i)).comp x * X ^ (i : ℕ))
      rw [map_sum]
      by_cases hj : j < x.natDegree
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hi
          have hne : (i : ℕ) ≠ j := fun h ↦ hi (Fin.ext h)
          simp [hne.symm]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hpj : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hpj]
        symm
        apply Finset.sum_eq_zero
        intro i _
        have hne : (i : ℕ) ≠ j := by omega
        simp [hne.symm]
    · have hdiv : p %ₘ x + x * (p /ₘ x) = p := modByMonic_add_div p x
      let q := p /ₘ x
      let r := p %ₘ x
      have hq_deg : q.natDegree < d := by
        rw [← hn]
        have hp_ne : p ≠ 0 := by
          intro h0; subst h0; simp at hlt; omega
        have hq_eq : q.natDegree = p.natDegree - x.natDegree := natDegree_divByMonic p hx
        omega
      obtain ⟨b, hb⟩ := ih q.natDegree hq_deg q rfl
      refine ⟨fun i ↦ X * b i + C (r.coeff i), ?_⟩
      have hr_eq : r = ∑ i : Fin x.natDegree, C (r.coeff i) * X ^ (i : ℕ) := by
        have hr_deg : r.degree < x.degree := degree_modByMonic_lt p hx
        ext j
        change r.coeff j = (lcoeff k j) (∑ i : Fin x.natDegree, C (r.coeff i) * X ^ (i : ℕ))
        rw [map_sum]
        by_cases hj : j < x.natDegree
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro i _ hi
            have hne : (i : ℕ) ≠ j := fun h ↦ hi (Fin.ext h)
            simp [hne.symm]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · have hrj : r.coeff j = 0 := by
            by_cases hr0 : r = 0
            · simp [hr0]
            · apply coeff_eq_zero_of_natDegree_lt
              rw [degree_eq_natDegree hr0, degree_eq_natDegree hx.ne_zero] at hr_deg
              have hlt' : r.natDegree < x.natDegree := by exact_mod_cast hr_deg
              omega
          rw [hrj]
          symm
          apply Finset.sum_eq_zero
          intro i _
          have hne : (i : ℕ) ≠ j := by omega
          simp [hne.symm]
      dsimp only
      rw [← hdiv, add_comm]
      change x * q + r = _
      conv_lhs => rw [hb, hr_eq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [add_comp, mul_comp, add_mul]
      ring

private lemma eval₂_aeval_mulVec_of_mulVec_eq {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (y : S) (B : Matrix (Fin m) (Fin m) R)
    (v : Fin m → S) (hBv : (B.map f).mulVec v = y • v) (P : Polynomial R) :
    (aeval (B.map f) (P.map f)).mulVec v = (P.eval₂ f y) • v := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.map_add, map_add, eval₂_add, Matrix.add_mulVec, add_smul, ihp, ihq]
  | monomial n c =>
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      eval₂_monomial]
    have hpow : ∀ r : ℕ, ((B.map f) ^ r).mulVec v = y ^ r • v := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihr, Matrix.mulVec_smul, hBv, smul_smul, pow_succ',
          mul_comm]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow,
      smul_smul]

/-- **Cayley–Hamilton construction of the bivariate minimal polynomial**: for any monic polynomial
`x ∈ k[T]` of positive degree `m` and any `y ∈ k[T]`, there exists a monic polynomial
`F ∈ k[X][Y]` of `Y`-degree `m` such that `F(x, y) = 0` in `k[T]`. -/
theorem exists_bivariate_minpoly {k : Type*} [Field k] (x y : Polynomial k)
    (hx : x.Monic) (hm : 0 < x.natDegree) :
    ∃ F : Polynomial (Polynomial k), F.Monic ∧ F.natDegree = x.natDegree ∧
      F.eval₂ (aeval x).toRingHom y = 0 := by
  classical
  let m := x.natDegree
  have hrep : ∀ j : Fin m, ∃ a : Fin m → Polynomial k,
      y * X ^ (j : ℕ) = ∑ i : Fin m, (a i).comp x * X ^ (i : ℕ) :=
    fun j ↦ exists_comp_basis_repr hx hm (y * X ^ (j : ℕ))
  let B : Matrix (Fin m) (Fin m) (Polynomial k) :=
    fun j i ↦ (hrep j).choose i
  let v : Fin m → Polynomial k := fun i ↦ X ^ (i : ℕ)
  have hBv : (B.map (aeval x).toRingHom).mulVec v = y • v := by
    funext j
    change ∑ i : Fin m, (aeval x) (B j i) * X ^ (i : ℕ) = y * X ^ (j : ℕ)
    rw [(hrep j).choose_spec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
  let F : Polynomial (Polynomial k) := B.charpoly
  refine ⟨F, B.charpoly_monic, ?_, ?_⟩
  · change B.charpoly.natDegree = m
    rw [Matrix.charpoly_natDegree_eq_dim B, Fintype.card_fin]
  · have hch := eval₂_aeval_mulVec_of_mulVec_eq (aeval x).toRingHom y B v hBv F
    have hmap : F.map (aeval x).toRingHom = (B.map (aeval x).toRingHom).charpoly := by
      dsimp only [F]
      exact (Matrix.charpoly_map B (aeval x).toRingHom).symm
    rw [hmap, Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at hch
    have h0 := congr_fun hch ⟨0, hm⟩
    simpa [v] using h0.symm

private lemma exists_eval₂_eq_of_mem_adjoin {k : Type*} [Field k] {x y p : Polynomial k}
    (hp : p ∈ Algebra.adjoin k ({x, y} : Set (Polynomial k))) :
    ∃ P : Polynomial (Polynomial k), P.eval₂ (aeval x).toRingHom y = p := by
  let S : Subalgebra k (Polynomial k) :=
    { carrier := Set.range fun P : Polynomial (Polynomial k) ↦ P.eval₂ (aeval x).toRingHom y
      mul_mem' := by
        rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
        exact ⟨P * Q, eval₂_mul _ _⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
        exact ⟨P + Q, eval₂_add _ _⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c ↦ ⟨C (C c), by simp⟩ }
  have hle : Algebra.adjoin k ({x, y} : Set (Polynomial k)) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨C X, by simp⟩
    · exact ⟨X, by simp⟩
  exact hle hp

private lemma eval₂_comp_map_C {k : Type*} [Field k] (x y : Polynomial k)
    (p : Polynomial k) (T : Polynomial (Polynomial k)) :
    ((p.map C).comp T).eval₂ (aeval x).toRingHom y = p.comp (T.eval₂ (aeval x).toRingHom y) := by
  induction p using Polynomial.induction_on' with
  | add a b iha ihb =>
    rw [Polynomial.map_add, add_comp, eval₂_add, add_comp, iha, ihb]
  | monomial n c =>
    rw [map_monomial, monomial_comp, eval₂_mul, eval₂_C, eval₂_pow, monomial_comp]
    simp

private lemma derivative_map_C_comp {k : Type*} [Field k]
    (p : Polynomial k) (T : Polynomial (Polynomial k)) :
    derivative ((p.map C).comp T) = ((derivative p).map C).comp T * derivative T := by
  rw [derivative_comp, derivative_map, mul_comm]

/-- **Derivative divisibility**: if `F ∈ k[X][Y]` is monic of degree `m`, vanishes at `(x, y)`,
no nonzero polynomial of `Y`-degree `< m` vanishes at `(x, y)`, and `T ∈ k[x, y]`, then
`(∂F/∂Y)(x, y)` divides `x'(T)` in `k[T]`. -/
theorem derivative_eval₂_dvd_derivative_of_X_mem_adjoin {k : Type*} [Field k]
    {x y : Polynomial k} {F : Polynomial (Polynomial k)}
    (hF_monic : F.Monic) (hF_eval : F.eval₂ (aeval x).toRingHom y = 0)
    (hmin : ∀ R : Polynomial (Polynomial k), R.degree < F.degree →
      R.eval₂ (aeval x).toRingHom y = 0 → R = 0)
    (hX : X ∈ Algebra.adjoin k ({x, y} : Set (Polynomial k))) :
    F.derivative.eval₂ (aeval x).toRingHom y ∣ x.derivative := by
  obtain ⟨T, hT⟩ := exists_eval₂_eq_of_mem_adjoin hX
  have hdvd_of_eval : ∀ P : Polynomial (Polynomial k),
      P.eval₂ (aeval x).toRingHom y = 0 → F ∣ P := by
    intro P hP
    have hdiv : P %ₘ F + F * (P /ₘ F) = P := modByMonic_add_div P F
    have hrem_eval : (P %ₘ F).eval₂ (aeval x).toRingHom y = 0 := by
      have hev := congr_arg (fun q ↦ q.eval₂ (aeval x).toRingHom y) hdiv
      simp only [eval₂_add, eval₂_mul, hF_eval, zero_mul, add_zero] at hev
      exact hev.trans hP
    have hrem0 : P %ₘ F = 0 := hmin _ (degree_modByMonic_lt P hF_monic) hrem_eval
    rw [hrem0, zero_add] at hdiv
    exact ⟨P /ₘ F, hdiv.symm⟩
  obtain ⟨A, hA⟩ := hdvd_of_eval ((x.map C).comp T - C X) (by
    rw [eval₂_sub, eval₂_comp_map_C, hT, comp_X, eval₂_C]
    simp)
  obtain ⟨B, hB⟩ := hdvd_of_eval ((y.map C).comp T - X) (by
    rw [eval₂_sub, eval₂_comp_map_C, hT, comp_X, eval₂_X, sub_self])
  have hdA := congr_arg (fun q ↦ (derivative q).eval₂ (aeval x).toRingHom y) hA
  have hdB := congr_arg (fun q ↦ (derivative q).eval₂ (aeval x).toRingHom y) hB
  simp only [derivative_sub, derivative_map_C_comp, derivative_C, sub_zero, derivative_X,
    derivative_mul, eval₂_sub, eval₂_add, eval₂_mul, eval₂_one, eval₂_comp_map_C, hT, comp_X,
    hF_eval, zero_mul, add_zero] at hdA hdB
  refine ⟨y.derivative * A.eval₂ (aeval x).toRingHom y -
      x.derivative * B.eval₂ (aeval x).toRingHom y, ?_⟩
  calc x.derivative
      = y.derivative * (x.derivative * T.derivative.eval₂ (aeval x).toRingHom y) -
          x.derivative * (y.derivative * T.derivative.eval₂ (aeval x).toRingHom y - 1) := by ring
    _ = y.derivative * (F.derivative.eval₂ (aeval x).toRingHom y * A.eval₂ (aeval x).toRingHom y) -
          x.derivative *
            (F.derivative.eval₂ (aeval x).toRingHom y * B.eval₂ (aeval x).toRingHom y) := by
        rw [hdA, hdB]
    _ = F.derivative.eval₂ (aeval x).toRingHom y *
          (y.derivative * A.eval₂ (aeval x).toRingHom y -
            x.derivative * B.eval₂ (aeval x).toRingHom y) := by ring

end BivariateMinpoly

end Polynomial

/-! ### 3. Pure-ℚ intermediate value theorem for finite minima of affine functions -/

section MinAffineIVT

private def evalMinAffine (L : Finset (ℚ × ℚ)) (hL : L.Nonempty) (t : ℚ) : ℚ :=
  L.inf' hL fun p ↦ p.1 + p.2 * t

private lemma affine_eq_at_crossing {a₁ b₁ a₂ b₂ x y : ℚ} (hxy : x < y)
    (h1 : a₁ + b₁ * x ≤ a₂ + b₂ * x) (h2 : a₂ + b₂ * y < a₁ + b₁ * y) :
    b₁ ≠ b₂ ∧ x ≤ (a₂ - a₁) / (b₁ - b₂) ∧ (a₂ - a₁) / (b₁ - b₂) < y := by
  have hb : b₂ < b₁ := by nlinarith
  have hne : b₁ ≠ b₂ := ne_of_gt hb
  have hpos : 0 < b₁ - b₂ := sub_pos.mpr hb
  refine ⟨hne, ?_, ?_⟩
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

private lemma exists_line_eq_on_interval (L : Finset (ℚ × ℚ)) (hL : L.Nonempty)
    {u v : ℚ} (huv : u < v)
    (hno : ∀ p ∈ L, ∀ q ∈ L, p.2 ≠ q.2 →
      ¬ (u < (q.1 - p.1) / (p.2 - q.2) ∧ (q.1 - p.1) / (p.2 - q.2) < v)) :
    ∃ p ∈ L, ∀ t, u ≤ t → t ≤ v → evalMinAffine L hL t = p.1 + p.2 * t := by
  let m : ℚ := (u + v) / 2
  have hum : u < m := by dsimp only [m]; linarith
  have hmv : m < v := by dsimp only [m]; linarith
  obtain ⟨p, hpL, hpm⟩ := Finset.exists_mem_eq_inf' hL (fun q : ℚ × ℚ ↦ q.1 + q.2 * m)
  refine ⟨p, hpL, fun t hut htv ↦ le_antisymm (Finset.inf'_le _ hpL) ?_⟩
  dsimp only [evalMinAffine]
  rw [Finset.le_inf'_iff]
  intro q hqL
  by_contra hlt
  push Not at hlt
  have hp_le_m : p.1 + p.2 * m ≤ q.1 + q.2 * m := by
    rw [← hpm]; exact Finset.inf'_le _ hqL
  rcases lt_trichotomy t m with htm | rfl | hmt
  · have hb : p.2 < q.2 := by nlinarith
    have hpos : 0 < q.2 - p.2 := sub_pos.mpr hb
    have hcross : u < (p.1 - q.1) / (q.2 - p.2) ∧ (p.1 - q.1) / (q.2 - p.2) < v := by
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ hpos]; nlinarith
      · rw [div_lt_iff₀ hpos]; nlinarith
    exact hno q hqL p hpL (ne_of_gt hb) hcross
  · linarith
  · obtain ⟨hne, h1, h2⟩ := affine_eq_at_crossing hmt hp_le_m hlt
    exact hno p hpL q hqL hne ⟨lt_of_lt_of_le hum h1, lt_of_lt_of_le h2 htv⟩

private lemma exists_adj_sign_change {f : ℚ → ℚ} :
    ∀ (l : List ℚ), l.Pairwise (· < ·) → (hl : l ≠ []) →
      f (l.head hl) ≤ 0 → 0 ≤ f (l.getLast hl) →
      (∃ x ∈ l, f x = 0) ∨
        ∃ i : ℕ, ∃ hi : i + 1 < l.length,
          f (l[i]'(Nat.lt_of_succ_lt hi)) ≤ 0 ∧ 0 ≤ f (l[i + 1]'hi)
  | [], _, hne, _, _ => (hne rfl).elim
  | [x], _, _, h1, h2 => Or.inl ⟨x, List.mem_singleton_self x, le_antisymm h1 h2⟩
  | x :: y :: rest, hp, _, h1, h2 => by
    by_cases hy : 0 ≤ f y
    · exact Or.inr ⟨0, by simp, h1, hy⟩
    · push Not at hy
      have hp' : (y :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      have hlast : (x :: y :: rest).getLast (List.cons_ne_nil _ _) =
          (y :: rest).getLast (List.cons_ne_nil _ _) := rfl
      rw [hlast] at h2
      rcases exists_adj_sign_change (y :: rest) hp' (List.cons_ne_nil _ _) (le_of_lt hy) h2 with
        ⟨z, hz, hfz⟩ | ⟨i, hi, hle, hge⟩
      · exact Or.inl ⟨z, List.mem_cons_of_mem x hz, hfz⟩
      · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hi, hle, hge⟩

private lemma head_le_of_pairwise_lt :
    ∀ (l : List ℚ), l.Pairwise (· < ·) → (hl : l ≠ []) → ∀ x ∈ l, l.head hl ≤ x
  | [], _, hl, _, _ => (hl rfl).elim
  | a :: tl, hp, _, x, hx => by
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_rfl
    · exact le_of_lt ((List.pairwise_cons.mp hp).1 x htl)

/-- **Rational piecewise-linear IVT**: if two finite pointwise minima of rational affine functions
`f` and `g` satisfy `f t₁ ≤ g t₁` and `g t₂ ≤ f t₂` for `t₁ ≤ t₂`, then `f t₀ = g t₀` for some
rational `t₀ ∈ [t₁, t₂]`. -/
theorem exists_eq_of_min_affine_le_ge
    (L₁ L₂ : Finset (ℚ × ℚ)) (hL₁ : L₁.Nonempty) (hL₂ : L₂.Nonempty)
    {t₁ t₂ : ℚ} (ht : t₁ ≤ t₂)
    (h1 : L₁.inf' hL₁ (fun p ↦ p.1 + p.2 * t₁) ≤ L₂.inf' hL₂ (fun p ↦ p.1 + p.2 * t₁))
    (h2 : L₂.inf' hL₂ (fun p ↦ p.1 + p.2 * t₂) ≤ L₁.inf' hL₁ (fun p ↦ p.1 + p.2 * t₂)) :
    ∃ t₀ : ℚ, t₁ ≤ t₀ ∧ t₀ ≤ t₂ ∧
      L₁.inf' hL₁ (fun p ↦ p.1 + p.2 * t₀) = L₂.inf' hL₂ (fun p ↦ p.1 + p.2 * t₀) := by
  classical
  let f : ℚ → ℚ := fun t ↦ evalMinAffine L₁ hL₁ t - evalMinAffine L₂ hL₂ t
  have hf1 : f t₁ ≤ 0 := sub_nonpos.mpr h1
  have hf2 : 0 ≤ f t₂ := sub_nonneg.mpr h2
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact ⟨t₁, le_rfl, le_rfl, sub_eq_zero.mp (le_antisymm hf1 hf2)⟩
  let crossings : Finset (ℚ × ℚ) → Finset ℚ := fun L ↦
    ((L ×ˢ L).filter fun pq ↦ pq.1.2 ≠ pq.2.2).image fun pq ↦
      (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2)
  let pts : Finset ℚ :=
    ({t₁, t₂} : Finset ℚ) ∪ ((crossings L₁ ∪ crossings L₂).filter fun t ↦ t₁ ≤ t ∧ t ≤ t₂)
  let l : List ℚ := pts.sort (· ≤ ·)
  have hl_sorted : l.Pairwise (· < ·) :=
    (pts.pairwise_sort (· ≤ ·)).imp_of_mem (fun {_ _} _ _ h ↦ h) |> fun hle ↦
      (hle.and (pts.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hmem_l : ∀ t, t ∈ l ↔ t ∈ pts := fun t ↦ Finset.mem_sort _
  have ht₁_mem : t₁ ∈ l := (hmem_l t₁).mpr (Finset.mem_union_left _ (by simp))
  have ht₂_mem : t₂ ∈ l := (hmem_l t₂).mpr (Finset.mem_union_left _ (by simp))
  have hl_ne : l ≠ [] := List.ne_nil_of_mem ht₁_mem
  have hbounds : ∀ t ∈ l, t₁ ≤ t ∧ t ≤ t₂ := by
    intro t ht'
    rw [hmem_l] at ht'
    rcases Finset.mem_union.mp ht' with h | h
    · rcases Finset.mem_insert.mp h with rfl | h'
      · exact ⟨le_rfl, le_of_lt hlt⟩
      · rw [Finset.mem_singleton.mp h']; exact ⟨le_of_lt hlt, le_rfl⟩
    · exact (Finset.mem_filter.mp h).2
  have hhead : l.head hl_ne = t₁ :=
    le_antisymm (head_le_of_pairwise_lt l hl_sorted hl_ne t₁ ht₁_mem)
      (hbounds _ (List.head_mem hl_ne)).1
  have hlast : l.getLast hl_ne = t₂ := by
    apply le_antisymm
    · exact (hbounds _ (List.getLast_mem hl_ne)).2
    · have hmax : ∀ x ∈ l, x ≤ l.getLast hl_ne := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        rw [List.getLast_eq_getElem]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with heq | hlt'
        · simp [heq]
        · exact le_of_lt (List.pairwise_iff_getElem.mp hl_sorted k (l.length - 1) hk
            (Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) Nat.zero_lt_one) hlt')
      exact hmax t₂ ht₂_mem
  rw [← hhead] at hf1
  rw [← hlast] at hf2
  rcases exists_adj_sign_change l hl_sorted hl_ne hf1 hf2 with
    ⟨z, hz, hfz⟩ | ⟨i, hi, hle, hge⟩
  · obtain ⟨hz1, hz2⟩ := hbounds z hz
    exact ⟨z, hz1, hz2, sub_eq_zero.mp hfz⟩
  · let u := l[i]'(Nat.lt_of_succ_lt hi)
    let v := l[i + 1]'hi
    have huv : u < v :=
      List.pairwise_iff_getElem.mp hl_sorted i (i + 1) (Nat.lt_of_succ_lt hi) hi
        (Nat.lt_succ_self i)
    have hu_mem : u ∈ l := List.getElem_mem _
    have hv_mem : v ∈ l := List.getElem_mem _
    have hno_in_l : ∀ t ∈ l, ¬ (u < t ∧ t < v) := by
      intro t ht' ⟨hut, htv⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
      have hij : i < j := by
        by_contra hji
        push Not at hji
        rcases eq_or_lt_of_le hji with rfl | hlt'
        · exact lt_irrefl _ hut
        · exact lt_asymm hut (List.pairwise_iff_getElem.mp hl_sorted j i hj
            (Nat.lt_of_succ_lt hi) hlt')
      have hji1 : j < i + 1 := by
        by_contra hij1
        push Not at hij1
        rcases eq_or_lt_of_le hij1 with rfl | hlt'
        · exact lt_irrefl _ htv
        · exact lt_asymm htv (List.pairwise_iff_getElem.mp hl_sorted (i + 1) j hi hj hlt')
      omega
    have hno_cross : ∀ (L : Finset (ℚ × ℚ)), (crossings L ⊆ crossings L₁ ∪ crossings L₂) →
        ∀ p ∈ L, ∀ q ∈ L, p.2 ≠ q.2 →
          ¬ (u < (q.1 - p.1) / (p.2 - q.2) ∧ (q.1 - p.1) / (p.2 - q.2) < v) := by
      intro L hsub p hp q hq hne ⟨h1', h2'⟩
      have hc_mem : (q.1 - p.1) / (p.2 - q.2) ∈ crossings L := by
        dsimp only [crossings]
        exact Finset.mem_image.mpr ⟨(p, q),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩, rfl⟩
      have hpts : (q.1 - p.1) / (p.2 - q.2) ∈ pts :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsub hc_mem,
          le_of_lt (lt_of_le_of_lt (hbounds u hu_mem).1 h1'),
          le_of_lt (lt_of_lt_of_le h2' (hbounds v hv_mem).2)⟩)
      exact hno_in_l _ ((hmem_l _).mpr hpts) ⟨h1', h2'⟩
    obtain ⟨p, _, hp_eq⟩ := exists_line_eq_on_interval L₁ hL₁ huv
      (hno_cross L₁ Finset.subset_union_left)
    obtain ⟨q, _, hq_eq⟩ := exists_line_eq_on_interval L₂ hL₂ huv
      (hno_cross L₂ Finset.subset_union_right)
    have hfu : (p.1 - q.1) + (p.2 - q.2) * u ≤ 0 := by
      have := hle
      dsimp only [f] at this
      rw [hp_eq u le_rfl (le_of_lt huv), hq_eq u le_rfl (le_of_lt huv)] at this
      linarith
    have hfv : 0 ≤ (p.1 - q.1) + (p.2 - q.2) * v := by
      have := hge
      dsimp only [f] at this
      rw [hp_eq v (le_of_lt huv) le_rfl, hq_eq v (le_of_lt huv) le_rfl] at this
      linarith
    by_cases hfu0 : (p.1 - q.1) + (p.2 - q.2) * u = 0
    · refine ⟨u, (hbounds u hu_mem).1, (hbounds u hu_mem).2, ?_⟩
      change evalMinAffine L₁ hL₁ u = evalMinAffine L₂ hL₂ u
      rw [hp_eq u le_rfl (le_of_lt huv), hq_eq u le_rfl (le_of_lt huv)]
      linarith
    · have hfu_lt : (p.1 - q.1) + (p.2 - q.2) * u < 0 := lt_of_le_of_ne hfu hfu0
      have hslope : 0 < p.2 - q.2 := by nlinarith
      let t₀ : ℚ := (q.1 - p.1) / (p.2 - q.2)
      have hut : u ≤ t₀ := by dsimp only [t₀]; rw [le_div_iff₀ hslope]; linarith
      have htv : t₀ ≤ v := by dsimp only [t₀]; rw [div_le_iff₀ hslope]; linarith
      refine ⟨t₀, le_trans (hbounds u hu_mem).1 hut, le_trans htv (hbounds v hv_mem).2, ?_⟩
      change evalMinAffine L₁ hL₁ t₀ = evalMinAffine L₂ hL₂ t₀
      rw [hp_eq t₀ hut htv, hq_eq t₀ hut htv]
      have hmul : (p.2 - q.2) * t₀ = q.1 - p.1 := by
        dsimp only [t₀]; exact mul_div_cancel₀ _ (ne_of_gt hslope)
      linarith

end MinAffineIVT
