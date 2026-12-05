module

public import PaperLib.LinearAlgebra.Projectivization.ProjectiveBlocking.PlaneBlocking
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.LinearAlgebra.LinearSet.Basic
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Polynomial.Bivariate
import TauCeti.RingTheory.Polynomial.Wronskian

/-!
# Blokhuis's Lower Bound over Prime Fields

This module proves **Blokhuis's Theorem (1994)**: every nontrivial blocking set `B` in the finite
Desarguesian projective plane $\mathrm{PG}(2, p) = \mathbb{P}_{\mathbb{F}_p}(V)$ ($\dim V = 3$)
over a finite field of prime order $p = |\mathbb{F}_p|$ satisfies
$|B| \ge \frac{3}{2}(p + 1)$, equivalently $3(p + 1) \le 2|B|$.

It also provides concrete positive and negative sharpness witnesses:
* the nine-point projective triangle in $\mathrm{PG}(2, 5)$ attaining $2|B| = 3(5 + 1)$;
* the seven-point Fano Baer subplane in $\mathrm{PG}(2, 4)$ violating the bound ($14 < 15$) and
  confirming that the prime-order hypothesis is essential.

## Main declarations

* `PaperLib.Projectivization.blokhuis_two_mul_ncard_ge`,
  `PaperLib.Projectivization.blokhuis_two_mul_ncard_ge_of_finrank_three`: integer form
  `3 * (Nat.card K + 1) ≤ 2 * B.ncard` of **Blokhuis's Theorem (1994)** in `ℙ K (Fin 3 → K)` and
  in an arbitrary `3`-dimensional `K`-vector space.
* `PaperLib.Projectivization.blokhuis_ncard_ge`,
  `PaperLib.Projectivization.blokhuis_ncard_ge_of_finrank_three`: real-valued form
  `(3 : ℝ) / 2 * (Nat.card K + 1 : ℝ) ≤ (B.ncard : ℝ)`.
* `PaperLib.Projectivization.exists_isNontrivialBlockingSet_zmod_five`: nine-point projective
  triangle in `ℙ (ZMod 5) (Fin 3 → ZMod 5)` achieving equality in Blokhuis's bound.
* `PaperLib.Projectivization.exists_isNontrivialBlockingSet_galoisField_two_two_lt`: seven-point
  Fano Baer subplane in `ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)` showing sharpness of the
  prime-order hypothesis.
-/

public section

open scoped LinearAlgebra.Projectivization
open _root_.Projectivization hiding Subspace

namespace PaperLib.Projectivization

/-! ### 1. Bivariate Polynomial Division and Homogeneous Top-Component Helpers -/

section PolynomialHelpers

private def bivarDegBound {K : Type*} [Field K] (D : ℕ) (F : Polynomial (Polynomial K)) : Prop :=
  ∀ i ∈ F.support, (F.coeff i).natDegree + i ≤ D

private lemma bivarDegBound_zero {K : Type*} [Field K] (D : ℕ) :
    bivarDegBound D (0 : Polynomial (Polynomial K)) := fun _ hi ↦ by simp at hi

private lemma bivarDegBound_add {K : Type*} [Field K] {D : ℕ}
    {F G : Polynomial (Polynomial K)} (hF : bivarDegBound D F) (hG : bivarDegBound D G) :
    bivarDegBound D (F + G) := by
  classical
  intro i hi
  have hiFG := Finset.mem_union.mp (Polynomial.support_add hi)
  have hFi : (F.coeff i).natDegree + i ≤ D := by
    by_cases hm : i ∈ F.support
    · exact hF i hm
    · have hiD : i ≤ D := by
        rcases hiFG with h1 | h2
        · exact absurd h1 hm
        · have := hG i h2; omega
      simp [Polynomial.notMem_support_iff.mp hm, hiD]
  have hGi : (G.coeff i).natDegree + i ≤ D := by
    by_cases hm : i ∈ G.support
    · exact hG i hm
    · have hiD : i ≤ D := by
        rcases hiFG with h1 | h2
        · have := hF i h1; omega
        · exact absurd h2 hm
      simp [Polynomial.notMem_support_iff.mp hm, hiD]
  rw [Polynomial.coeff_add]
  have := Polynomial.natDegree_add_le (F.coeff i) (G.coeff i)
  omega

private lemma bivarDegBound_sub {K : Type*} [Field K] {D : ℕ}
    {F G : Polynomial (Polynomial K)} (hF : bivarDegBound D F) (hG : bivarDegBound D G) :
    bivarDegBound D (F - G) := by
  rw [sub_eq_add_neg]
  refine bivarDegBound_add hF fun i hi ↦ ?_
  rw [Polynomial.support_neg] at hi
  simpa using hG i hi

private lemma bivarDegBound_C_mul_X_pow {K : Type*} [Field K] {D : ℕ} (a : Polynomial K)
    (n : ℕ) (ha : a.natDegree + n ≤ D) :
    bivarDegBound D (Polynomial.C a * Polynomial.X ^ n) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using bivarDegBound_zero D
  · intro i hi
    rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.support_monomial _ ha0,
      Finset.mem_singleton] at hi
    subst hi
    simpa [Polynomial.coeff_C_mul_X_pow] using ha

private lemma bivarDegBound_mul {K : Type*} [Field K] {D₁ D₂ : ℕ}
    {F G : Polynomial (Polynomial K)} (hF : bivarDegBound D₁ F) (hG : bivarDegBound D₂ G) :
    bivarDegBound (D₁ + D₂) (F * G) := by
  intro k hk
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hk
  obtain ⟨⟨a, b⟩, hab_mem, hab_ne⟩ :
      ∃ x ∈ Finset.antidiagonal k, F.coeff x.1 * G.coeff x.2 ≠ 0 := by
    by_contra! hall; exact hk (Finset.sum_eq_zero hall)
  rw [Finset.mem_antidiagonal] at hab_mem
  have ha := hF a (Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hab_ne))
  have hb := hG b (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hab_ne))
  have hk_le : k ≤ D₁ + D₂ := by omega
  have hterm : ∀ x ∈ Finset.antidiagonal k,
      (F.coeff x.1 * G.coeff x.2).natDegree ≤ D₁ + D₂ - k := fun x hx ↦ by
    rw [Finset.mem_antidiagonal] at hx
    by_cases hFx : F.coeff x.1 = 0
    · simp [hFx]
    · by_cases hGx : G.coeff x.2 = 0
      · simp [hGx]
      · have h1 := hF x.1 (Polynomial.mem_support_iff.mpr hFx)
        have h2 := hG x.2 (Polynomial.mem_support_iff.mpr hGx)
        have hmul := Polynomial.natDegree_mul_le (p := F.coeff x.1) (q := G.coeff x.2)
        omega
  rw [Polynomial.coeff_mul]
  have hsum := Polynomial.natDegree_sum_le_of_forall_le _ _ hterm
  omega

private lemma bivarDegBound_prod_linear {K : Type*} [Field K] (A : Finset (K × K)) :
    bivarDegBound A.card
      (∏ ab ∈ A,
        (Polynomial.X + Polynomial.C (Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2))) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simpa using bivarDegBound_C_mul_X_pow (1 : Polynomial K) 0 (by simp)
  | @insert ab s hab ih =>
    rw [Finset.prod_insert hab, Finset.card_insert_of_notMem hab, add_comm]
    have hX : bivarDegBound 1 (Polynomial.X : Polynomial (Polynomial K)) := by
      simpa using bivarDegBound_C_mul_X_pow (1 : Polynomial K) 1 (by simp)
    have hC : bivarDegBound 1
        (Polynomial.C (Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2)) := by
      have h1 : (Polynomial.C ab.1 * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le ab.1 _).trans (by simp)
      have h2 : (Polynomial.C ab.2 : Polynomial K).natDegree ≤ 1 := by simp
      have hdeg := (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
      convert bivarDegBound_C_mul_X_pow (Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2) 0
        (by simpa using hdeg) using 1
      simp
    exact bivarDegBound_mul (bivarDegBound_add hX hC) ih

private lemma div_mod_X_pow_sub_X_bivarDegBound {K : Type*} [Field K] {p D : ℕ} (hp : 2 ≤ p) :
    ∀ (n : ℕ) {F : Polynomial (Polynomial K)}, F.natDegree ≤ n → bivarDegBound D F →
      bivarDegBound (D - p) (F /ₘ (Polynomial.X ^ p - Polynomial.X)) ∧
        bivarDegBound D (F %ₘ (Polynomial.X ^ p - Polynomial.X)) := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro F hFn hF
  let m : Polynomial (Polynomial K) := Polynomial.X ^ p - Polynomial.X
  have hm : m.Monic :=
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; norm_cast)
  have hm_deg_nat : m.natDegree = p := Polynomial.natDegree_X_pow_sub_X (by omega)
  have hm_deg : m.degree = (p : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hm_deg_nat]
  by_cases hlt : F = 0 ∨ F.natDegree < p
  · have hdeg_lt : F.degree < m.degree := by
      rcases hlt with rfl | hFlt
      · rw [Polynomial.degree_zero, hm_deg]; exact WithBot.bot_lt_coe p
      · by_cases hF0 : F = 0
        · subst hF0; rw [Polynomial.degree_zero, hm_deg]; exact WithBot.bot_lt_coe p
        · rw [hm_deg, Polynomial.degree_eq_natDegree hF0]; exact WithBot.coe_lt_coe.mpr hFlt
    rw [(Polynomial.divByMonic_eq_zero_iff hm).mpr hdeg_lt,
      (Polynomial.modByMonic_eq_self_iff hm).mpr hdeg_lt]
    exact ⟨bivarDegBound_zero (D - p), hF⟩
  · push Not at hlt
    rcases hlt with ⟨hF0, hpF⟩
    let k := F.natDegree
    let a := F.leadingCoeff
    have hak : a.natDegree + k ≤ D :=
      hF k (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hF0))
    let Q₁ : Polynomial (Polynomial K) := Polynomial.C a * Polynomial.X ^ (k - p)
    let F₁ : Polynomial (Polynomial K) := F - m * Q₁
    have hQ₁_deg : bivarDegBound (D - p) Q₁ :=
      bivarDegBound_C_mul_X_pow a (k - p) (by omega)
    have hmQ₁_eq : m * Q₁ =
        Polynomial.C a * Polynomial.X ^ k - Polynomial.C a * Polynomial.X ^ (1 + (k - p)) := by
      dsimp only [m, Q₁]
      calc (Polynomial.X ^ p - Polynomial.X) * (Polynomial.C a * Polynomial.X ^ (k - p))
          = Polynomial.C a * (Polynomial.X ^ p * Polynomial.X ^ (k - p)) -
              Polynomial.C a * (Polynomial.X ^ 1 * Polynomial.X ^ (k - p)) := by ring
        _ = Polynomial.C a * Polynomial.X ^ k -
              Polynomial.C a * Polynomial.X ^ (1 + (k - p)) := by
            rw [← pow_add, ← pow_add, Nat.add_sub_of_le hpF]
    have hmQ₁_deg : bivarDegBound D (m * Q₁) := by
      rw [hmQ₁_eq]
      exact bivarDegBound_sub (bivarDegBound_C_mul_X_pow a k hak)
        (bivarDegBound_C_mul_X_pow a (1 + (k - p)) (by omega))
    have hdeg_le : m.degree ≤ F.degree := by
      rw [hm_deg, Polynomial.degree_eq_natDegree hF0]; exact WithBot.coe_le_coe.mpr hpF
    have hF₁_deg_lt : F₁.degree < F.degree := by
      simpa [F₁, Q₁, m, hm_deg_nat, k, a] using Polynomial.div_wf_lemma ⟨hdeg_le, hF0⟩ hm
    have hF₁_nat_lt : F₁.natDegree < F.natDegree := by
      by_cases hF₁0 : F₁ = 0
      · rw [hF₁0, Polynomial.natDegree_zero]; omega
      · exact Polynomial.natDegree_lt_natDegree hF₁0 hF₁_deg_lt
    obtain ⟨hG₁, hR₁⟩ := ih F₁.natDegree (lt_of_lt_of_le hF₁_nat_lt hFn) le_rfl
      (bivarDegBound_sub hF hmQ₁_deg)
    have huniq := Polynomial.div_modByMonic_unique (Q₁ + F₁ /ₘ m) (F₁ %ₘ m) hm
      ⟨by
        calc F₁ %ₘ m + m * (Q₁ + F₁ /ₘ m)
            = (F₁ %ₘ m + m * (F₁ /ₘ m)) + m * Q₁ := by ring
          _ = F₁ + m * Q₁ := by rw [Polynomial.modByMonic_add_div]
          _ = F := sub_add_cancel F (m * Q₁),
       Polynomial.degree_modByMonic_lt F₁ hm⟩
    rw [huniq.1, huniq.2]
    exact ⟨bivarDegBound_add hQ₁_deg hG₁, hR₁⟩

private lemma totalDegree_equivMvPolynomial_le_of_bivarDegBound {K : Type*} [Field K] {D : ℕ}
    {F : Polynomial (Polynomial K)} (hF : bivarDegBound D F) :
    (Polynomial.Bivariate.equivMvPolynomial K F).totalDegree ≤ D := by
  classical
  have hsum : F = ∑ i ∈ F.support, ∑ j ∈ (F.coeff i).support,
      Polynomial.C (Polynomial.C ((F.coeff i).coeff j) * Polynomial.X ^ j) * Polynomial.X ^ i := by
    conv_lhs => rw [F.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [(F.coeff i).as_sum_support_C_mul_X_pow]
    simp only [map_sum, Finset.sum_mul]
  rw [hsum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
  have hij : j + i ≤ D := by
    have h1 := Polynomial.le_natDegree_of_mem_supp j hj
    have h2 := hF i hi
    omega
  have hterm : Polynomial.Bivariate.equivMvPolynomial K
      (Polynomial.C (Polynomial.C ((F.coeff i).coeff j) * Polynomial.X ^ j) *
        Polynomial.X ^ i) =
      MvPolynomial.C ((F.coeff i).coeff j) *
        MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i := by
    simp only [map_mul, map_pow,
      Polynomial.Bivariate.equivMvPolynomial_C_C, Polynomial.Bivariate.equivMvPolynomial_C_X,
      Polynomial.Bivariate.equivMvPolynomial_X]
  rw [hterm]
  have hd1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.C ((F.coeff i).coeff j) * MvPolynomial.X (0 : Fin 2) ^ j)
    (MvPolynomial.X (1 : Fin 2) ^ i)
  have hd2 := MvPolynomial.totalDegree_mul
    (MvPolynomial.C ((F.coeff i).coeff j)) (MvPolynomial.X (0 : Fin 2) ^ j)
  rw [MvPolynomial.totalDegree_C, zero_add] at hd2
  have hd3 : (MvPolynomial.X (0 : Fin 2) ^ j : MvPolynomial (Fin 2) K).totalDegree ≤ j := by simp
  have hd4 : (MvPolynomial.X (1 : Fin 2) ^ i : MvPolynomial (Fin 2) K).totalDegree ≤ i := by simp
  omega

private lemma homogeneousComponent_mul_of_totalDegree_le {R σ : Type*} [CommSemiring R]
    {f g : MvPolynomial σ R} {m n : ℕ} (hf : f.totalDegree ≤ m) (hg : g.totalDegree ≤ n) :
    MvPolynomial.homogeneousComponent (m + n) (f * g) =
      MvPolynomial.homogeneousComponent m f * MvPolynomial.homogeneousComponent n g := by
  classical
  ext d
  by_cases hd : d.degree = m + n
  · rw [MvPolynomial.coeff_homogeneousComponent]
    simp only [hd, ↓reduceIte, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = m + n := by
      rw [← map_add, hx, hd]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : x.1.degree = m
    · have h2 : x.2.degree = n := by omega
      simp only [h1, h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte, zero_mul]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hgt2 : g.totalDegree < ∑ i ∈ x.2.support, x.2 i := by
          rw [← Finsupp.degree_apply]; omega
        rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt2, mul_zero]
      · have hgt1 : f.totalDegree < ∑ i ∈ x.1.support, x.1 i := by
          rw [← Finsupp.degree_apply]; omega
        rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt1, zero_mul]
  · have hrhs : (MvPolynomial.homogeneousComponent m f *
        MvPolynomial.homogeneousComponent n g).IsHomogeneous (m + n) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous m f).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous n g)
    rw [MvPolynomial.coeff_homogeneousComponent]
    simp only [hd, ↓reduceIte, hrhs.coeff_eq_zero hd]

private lemma homogeneousComponent_prod_linear {K : Type*} [Field K] (A : Finset (K × K)) :
    MvPolynomial.homogeneousComponent A.card
      (∏ ab ∈ A,
        (MvPolynomial.X 1 + MvPolynomial.C ab.1 * MvPolynomial.X 0 + MvPolynomial.C ab.2)) =
      ∏ ab ∈ A, (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C ab.1 * MvPolynomial.X 0) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one (Fin 2) K)]
  | @insert ab s hab ih =>
    rw [Finset.prod_insert hab, Finset.prod_insert hab, Finset.card_insert_of_notMem hab, add_comm]
    let f : MvPolynomial (Fin 2) K :=
      MvPolynomial.X 1 + MvPolynomial.C ab.1 * MvPolynomial.X 0 + MvPolynomial.C ab.2
    let g : MvPolynomial (Fin 2) K :=
      ∏ x ∈ s, (MvPolynomial.X 1 + MvPolynomial.C x.1 * MvPolynomial.X 0 + MvPolynomial.C x.2)
    have hdeg_lin (a b : K) : (MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b).totalDegree ≤ 1 := by
      have h1 : (MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C a * MvPolynomial.X 0).IsHomogeneous 1 :=
        (MvPolynomial.isHomogeneous_X K 1).add (MvPolynomial.isHomogeneous_C_mul_X a 0)
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1.totalDegree_le (by simp))
    have hg_deg : g.totalDegree ≤ s.card := by
      refine (MvPolynomial.totalDegree_finsetProd s _).trans ?_
      exact (Finset.sum_le_sum fun x _ ↦ hdeg_lin x.1 x.2).trans (by simp)
    have hcomp_f : MvPolynomial.homogeneousComponent 1 f =
        MvPolynomial.X 1 + MvPolynomial.C ab.1 * MvPolynomial.X 0 := by
      have h1 : (MvPolynomial.X (1 : Fin 2) +
          MvPolynomial.C ab.1 * MvPolynomial.X 0).IsHomogeneous 1 :=
        (MvPolynomial.isHomogeneous_X K 1).add (MvPolynomial.isHomogeneous_C_mul_X ab.1 0)
      have h0 : (MvPolynomial.C ab.2 : MvPolynomial (Fin 2) K).totalDegree < 1 := by simp
      rw [show f = (MvPolynomial.X 1 + MvPolynomial.C ab.1 * MvPolynomial.X 0) +
          MvPolynomial.C ab.2 from rfl,
        map_add, MvPolynomial.homogeneousComponent_eq_self h1,
        MvPolynomial.homogeneousComponent_eq_zero 1 _ h0, add_zero]
    rw [homogeneousComponent_mul_of_totalDegree_le (hdeg_lin ab.1 ab.2) hg_deg, hcomp_f, ih]

private lemma natDegree_aeval_one_X_le_totalDegree {K : Type*} [Field K]
    (q : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval (R := K) ![(1 : Polynomial K), Polynomial.X] q).natDegree ≤
      q.totalDegree := by
  conv_lhs => rw [q.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  have hterm : MvPolynomial.aeval (R := K) ![(1 : Polynomial K), Polynomial.X]
      (MvPolynomial.monomial d (q.coeff d)) = Polynomial.C (q.coeff d) * Polynomial.X ^ d 1 := by
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod_fintype]
    · simp [Fin.prod_univ_two]
    · intro i; simp
  rw [hterm]
  have hdeg1 : (Polynomial.C (q.coeff d) * Polynomial.X ^ d 1).natDegree ≤ d 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdeg2 : d 1 ≤ q.totalDegree := by
    have hle := MvPolynomial.le_totalDegree hd
    have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  exact hdeg1.trans hdeg2

end PolynomialHelpers

/-! ### 2. Characteristic-p Derivative and Wronskian Helpers -/

section WronskianHelpers

private lemma derivative_eq_zero_of_natDegree_lt_charP {K : Type*} [Field K] {p : ℕ}
    [CharP K p] {f : Polynomial K} (hf_deg : f.natDegree < p)
    (hf_deriv : f.derivative = 0) : f.natDegree = 0 := by
  by_contra hf_ne
  have hf0 : f ≠ 0 := fun h0 ↦ hf_ne (by simp [h0])
  have hcoeff : f.derivative.coeff (f.natDegree - 1) = 0 := by rw [hf_deriv, Polynomial.coeff_zero]
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.pos_of_ne_zero hf_ne)] at hcoeff
  have hcast : ((f.natDegree - 1 : ℕ) : K) + 1 = (f.natDegree : K) := by
    have hsub : ((f.natDegree - 1 : ℕ) : K) + (1 : ℕ) = (f.natDegree : K) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero hf_ne)]
    simpa using hsub
  rw [hcast, mul_eq_zero] at hcoeff
  have hdvd : p ∣ f.natDegree := (CharP.cast_eq_zero_iff K p f.natDegree).mp
    (hcoeff.resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hf0))
  have hle : p ≤ f.natDegree := Nat.le_of_dvd (Nat.pos_of_ne_zero hf_ne) hdvd
  omega

private lemma natDegree_wronskian_le_of_natDegree_le {K : Type*} [Field K] {g h : Polynomial K}
    {k : ℕ} (hk : 2 ≤ k) (hg : g.natDegree ≤ k) (hh : h.natDegree ≤ k) :
    (Polynomial.wronskian g h).natDegree ≤ 2 * k - 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  have hg'_deg : g.derivative.natDegree ≤ k - 1 :=
    (Polynomial.natDegree_derivative_le g).trans (Nat.sub_le_sub_right hg 1)
  have hh'_deg : h.derivative.natDegree ≤ k - 1 :=
    (Polynomial.natDegree_derivative_le h).trans (Nat.sub_le_sub_right hh 1)
  rcases Nat.lt_or_eq_of_le (by omega : 2 * k - 1 ≤ N) with hgt | rfl
  · have h1 : (g * h.derivative).natDegree < N :=
      (Polynomial.natDegree_mul_le (p := g) (q := h.derivative)).trans_lt (by omega)
    have h2 : (g.derivative * h).natDegree < N :=
      (Polynomial.natDegree_mul_le (p := g.derivative) (q := h)).trans_lt (by omega)
    rw [Polynomial.wronskian, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt h1,
      Polynomial.coeff_eq_zero_of_natDegree_lt h2, sub_self]
  · have hsum : 2 * k - 1 = k + (k - 1) := by omega
    rw [hsum, Polynomial.wronskian, Polynomial.coeff_sub,
      Polynomial.coeff_mul_add_eq_of_natDegree_le hg hh'_deg, mul_comm g.derivative h,
      Polynomial.coeff_mul_add_eq_of_natDegree_le hh hg'_deg,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hcast : ((k - 1 : ℕ) : K) + 1 = (k : K) := by
      have hsub : ((k - 1 : ℕ) : K) + (1 : ℕ) = (k : K) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      simpa using hsub
    rw [hcast]
    ring

private lemma wronskian_mul_cancel {K : Type*} [CommRing K] (d g₁ h₁ : Polynomial K) :
    Polynomial.wronskian (d * g₁) (d * h₁) = d ^ 2 * Polynomial.wronskian g₁ h₁ := by
  simp only [Polynomial.wronskian, Polynomial.derivative_mul]
  ring

private lemma wronskian_X_pow_mul_add {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (g h : Polynomial K) :
    Polynomial.wronskian g (Polynomial.X ^ p * g + h) = Polynomial.wronskian g h := by
  rw [Polynomial.wronskian_add_right]
  have h0 : Polynomial.wronskian g (Polynomial.X ^ p * g) = 0 := by
    simp only [Polynomial.wronskian, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      CharP.cast_eq_zero, Polynomial.C_0]
    ring
  rw [h0, zero_add]

end WronskianHelpers

/-! ### 3. Main Steps of Blokhuis's Proof -/

section BlokhuisProofSteps

private lemma exists_tangentLine_of_two_mul_lt {K : Type*} [Field K] [Finite K]
    {B : Set (ℙ K (Fin 3 → K))} (hB : IsNontrivialBlockingSet B)
    (hp3 : 3 ≤ Nat.card K) (hlt : 2 * B.ncard < 3 * (Nat.card K + 1)) :
    ∃ L₀ ∈ planeLines K (Fin 3 → K), ∃ P₀ : ℙ K (Fin 3 → K),
      (L₀ : Set (ℙ K (Fin 3 → K))) ∩ B = {P₀} := by
  classical
  have hdim : Module.finrank K (Fin 3 → K) = 3 := by simp
  have hfinV : Finite (Fin 3 → K) := Module.finite_of_finite K
  have hfin : Finite (ℙ K (Fin 3 → K)) := inferInstance
  have hfinSub : Finite (Projectivization.Subspace K (Fin 3 → K)) :=
    Finite.of_injective
      (SetLike.coe : Projectivization.Subspace K (Fin 3 → K) → Set (ℙ K (Fin 3 → K)))
      SetLike.coe_injective
  have hne_univ : B ≠ Set.univ := fun huniv ↦ by
    have hc : B.ncard = Nat.card K ^ 2 + Nat.card K + 1 := by
      rw [huniv, ncard_univ_plane_eq hdim]
    nlinarith
  obtain ⟨Q, hQB⟩ : ∃ Q : ℙ K (Fin 3 → K), Q ∉ B := by
    by_contra! hall; exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  let Lfin : Finset (Projectivization.Subspace K (Fin 3 → K)) :=
    (Set.toFinite (linePencil Q)).toFinset
  let f : Projectivization.Subspace K (Fin 3 → K) → Finset (ℙ K (Fin 3 → K)) :=
    fun L ↦ (Set.toFinite ((L : Set (ℙ K (Fin 3 → K))) ∩ B)).toFinset
  have hdisj : (Lfin : Set (Projectivization.Subspace K (Fin 3 → K))).PairwiseDisjoint f := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (f L₁) (f L₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Set.Finite.mem_toFinset _).mp hx₁
    have h2 := (Set.Finite.mem_toFinset _).mp hx₂
    have hxQ : x ≠ Q := fun h ↦ hQB (h ▸ h1.2)
    exact Set.disjoint_left.mp
      (linePencil_pairwiseDisjoint Q
        ((Set.Finite.mem_toFinset _).mp hL₁) ((Set.Finite.mem_toFinset _).mp hL₂) hne)
      ⟨h1.1, hxQ⟩ ⟨h2.1, hxQ⟩
  have hbiUnion : Lfin.biUnion f = (Set.toFinite B).toFinset := by
    ext x
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Lfin, f, Set.mem_inter_iff,
      SetLike.mem_coe]
    refine ⟨fun ⟨_, _, _, hxB⟩ ↦ hxB, fun hxB ↦ ?_⟩
    have hxQ : x ≠ Q := fun h ↦ hQB (h ▸ hxB)
    exact ⟨joinLine Q x, joinLine_mem_linePencil hxQ, mem_joinLine_right Q x, hxB⟩
  have hsum : B.ncard = ∑ L ∈ Lfin, ((L : Set (ℙ K (Fin 3 → K))) ∩ B).ncard := by
    rw [Set.ncard_eq_toFinset_card B (Set.toFinite B), ← hbiUnion, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun L _ ↦ (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have hLfin_card : Lfin.card = Nat.card K + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_linePencil, hdim,
      show 3 - 1 = 2 by rfl, qSum_succ, qSum_one, pow_one, add_comm]
  have hge1 : ∀ L ∈ Lfin, 1 ≤ ((L : Set (ℙ K (Fin 3 → K))) ∩ B).ncard := fun L hL ↦
    (Set.ncard_pos (Set.toFinite _)).mpr
      (hB.isBlockingSet L ((Set.Finite.mem_toFinset _).mp hL).2)
  have hex : ∃ L₀ ∈ Lfin, ((L₀ : Set (ℙ K (Fin 3 → K))) ∩ B).ncard = 1 := by
    by_contra! hall
    have hge2 : ∀ L ∈ Lfin, 2 ≤ ((L : Set (ℙ K (Fin 3 → K))) ∩ B).ncard := fun L hL ↦ by
      have h1 := hge1 L hL; have hne := hall L hL; omega
    have h2 : 2 * (Nat.card K + 1) ≤ B.ncard := by
      calc 2 * (Nat.card K + 1)
          = ∑ _ ∈ Lfin, 2 := by rw [Finset.sum_const, smul_eq_mul, hLfin_card, mul_comm]
        _ ≤ ∑ L ∈ Lfin, ((L : Set (ℙ K (Fin 3 → K))) ∩ B).ncard := Finset.sum_le_sum hge2
        _ = B.ncard := hsum.symm
    omega
  obtain ⟨L₀, hL₀_mem, hL₀_card⟩ := hex
  obtain ⟨P₀, hP₀⟩ := Set.ncard_eq_one.mp hL₀_card
  exact ⟨L₀, mem_planeLines_iff.mpr ((Set.Finite.mem_toFinset _).mp hL₀_mem).2, P₀, hP₀⟩

private lemma ne_zero_010 {K : Type*} [Field K] : (![0, 1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ by
  simpa using congrFun h 1

private lemma ne_zero_ab1 {K : Type*} [Field K] (a b : K) : (![a, b, 1] : Fin 3 → K) ≠ 0 :=
  fun h ↦ by simpa using congrFun h 2

private def affPt {K : Type*} [Field K] (ab : K × K) : ℙ K (Fin 3 → K) :=
  mk K ![ab.1, ab.2, 1] (ne_zero_ab1 ab.1 ab.2)

private lemma affPt_injective {K : Type*} [Field K] : Function.Injective (affPt (K := K)) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp heq
  have hc1 : c = 1 := by simpa using congrFun hc 2
  have h0 : c * a₂ = a₁ := by simpa using congrFun hc 0
  have h1 : c * b₂ = b₁ := by simpa using congrFun hc 1
  simp only [hc1, one_mul] at h0 h1
  exact Prod.ext h0.symm h1.symm

private lemma affPt_ne_010 {K : Type*} [Field K] (ab : K × K) :
    affPt ab ≠ mk K ![0, 1, 0] ne_zero_010 := fun heq ↦ by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp heq
  simpa using congrFun hc 2

private lemma exists_line_zero_eval_of_blocking {K : Type*} [Field K]
    {B' : Set (ℙ K (Fin 3 → K))} (hB' : IsNontrivialBlockingSet B') (A : Finset (K × K))
    (hB'_eq : B' = insert (mk K ![0, 1, 0] ne_zero_010) (affPt '' (A : Set (K × K)))) :
    ∀ u v : K, ∃ ab ∈ A, v + ab.1 * u + ab.2 = 0 := by
  intro u v
  let ℓ : MvPolynomial (Fin 3) K :=
    MvPolynomial.C u * MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C v * MvPolynomial.X 2
  have hℓ_hom : ℓ.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_C_mul_X u 0).add (MvPolynomial.isHomogeneous_X K 1)).add
      (MvPolynomial.isHomogeneous_C_mul_X v 2)
  have hℓ0 : ℓ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval ![0, 1, 0]) h0; simp [ℓ] at hev
  obtain ⟨L, hL_dim, hL_eq⟩ := exists_line_eq_projectiveZeroSet_of_linearForm hℓ_hom hℓ0
  obtain ⟨q, hqL, hqB'⟩ := hB'.isBlockingSet L hL_dim
  have hq_ne : q ≠ mk K ![0, 1, 0] ne_zero_010 := fun hq0 ↦ by
    subst hq0
    have hmem : mk K ![0, 1, 0] ne_zero_010 ∈ ℓ.projectiveZeroSet K := hL_eq ▸ hqL
    rw [hℓ_hom.mem_projectiveZeroSet_mk_iff ne_zero_010, MvPolynomial.aeval_eq_eval] at hmem
    simp [ℓ] at hmem
  rw [hB'_eq, Set.mem_insert_iff] at hqB'
  rcases hqB' with rfl | ⟨ab, habA, rfl⟩
  · exact absurd rfl hq_ne
  · refine ⟨ab, habA, ?_⟩
    have hmem : affPt ab ∈ ℓ.projectiveZeroSet K := hL_eq ▸ hqL
    rw [affPt, hℓ_hom.mem_projectiveZeroSet_mk_iff (ne_zero_ab1 ab.1 ab.2),
      MvPolynomial.aeval_eq_eval] at hmem
    simp only [ℓ, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmem
    linear_combination hmem

private lemma blokhuis_bivariate_decomp {K : Type*} [Field K] [Finite K]
    (hp3 : 3 ≤ Nat.card K) {B' : Set (ℙ K (Fin 3 → K))} (hB' : IsNontrivialBlockingSet B')
    (A : Finset (K × K))
    (hB'_eq : B' = insert (mk K ![0, 1, 0] ne_zero_010) (affPt '' (A : Set (K × K))))
    (hA_ge : Nat.card K ≤ A.card) :
    ∃ G H : Polynomial (Polynomial K),
      bivarDegBound (A.card - Nat.card K) G ∧
        bivarDegBound (A.card - Nat.card K) H ∧
        ∏ ab ∈ A,
            (Polynomial.X + Polynomial.C (Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2)) =
          (Polynomial.X ^ Nat.card K - Polynomial.X) * G +
            Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * H := by
  classical
  let instFT : Fintype K := Fintype.ofFinite K
  set p := Nat.card K
  have : 3 ≤ p := hp3
  set k := A.card - p
  have hA_card : A.card = p + k := by omega
  have hp_fintype : Fintype.card K = p := Nat.card_eq_fintype_card.symm
  let P : Polynomial (Polynomial K) :=
    ∏ ab ∈ A, (Polynomial.X + Polynomial.C (Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2))
  let m : Polynomial (Polynomial K) := Polynomial.X ^ p - Polynomial.X
  let m₁ : Polynomial K := Polynomial.X ^ p - Polynomial.X
  have hm₁_monic : m₁.Monic :=
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; norm_cast; omega)
  have hm₁_deg : m₁.natDegree = p := Polynomial.natDegree_X_pow_sub_X (by omega)
  have hm₁_ne1 : m₁ ≠ 1 := fun h1 ↦ by
    have hd := congrArg Polynomial.natDegree h1; rw [hm₁_deg, Polynomial.natDegree_one] at hd; omega
  let G : Polynomial (Polynomial K) := P /ₘ m
  let R : Polynomial (Polynomial K) := P %ₘ m
  have hP_deg : bivarDegBound (p + k) P := by
    have h0 := bivarDegBound_prod_linear A
    rwa [hA_card] at h0
  obtain ⟨hG_deg, hR_deg⟩ :=
    div_mod_X_pow_sub_X_bivarDegBound (by omega : 2 ≤ p) P.natDegree le_rfl hP_deg
  have hR_eq_mod : P %ₘ (Polynomial.X ^ p - Polynomial.X) = R := rfl
  rw [hR_eq_mod] at hR_deg
  have hP_eq : R + m * G = P := Polynomial.modByMonic_add_div P m
  have hm_monic : m.Monic :=
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; norm_cast; omega)
  have hm_deg : m.natDegree = p := Polynomial.natDegree_X_pow_sub_X (by omega)
  have hm_ne1 : m ≠ 1 := fun h1 ↦ by
    have hd := congrArg Polynomial.natDegree h1; rw [hm_deg, Polynomial.natDegree_one] at hd; omega
  have hR_nat_lt : R.natDegree < p :=
    (Polynomial.natDegree_modByMonic_lt P hm_monic hm_ne1).trans_eq hm_deg
  have hvanish : ∀ u v : K, ∃ ab ∈ A, v + ab.1 * u + ab.2 = 0 :=
    exists_line_zero_eval_of_blocking hB' A hB'_eq
  have hR_eval_zero : ∀ u : K, R.map (Polynomial.evalRingHom u) = 0 := fun u ↦ by
    have hRu_deg : (R.map (Polynomial.evalRingHom u)).natDegree < Cardinal.mk K := by
      rw [Cardinal.mk_fintype, hp_fintype]
      exact Nat.cast_lt.mpr ((Polynomial.natDegree_map_le).trans_lt hR_nat_lt)
    refine Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card _ (fun v ↦ ?_) hRu_deg
    have hmap := congrArg (Polynomial.map (Polynomial.evalRingHom u)) hP_eq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_prod, Polynomial.map_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, m, P] at hmap
    have hev := congrArg (Polynomial.eval v) hmap
    have hvp : v ^ p - v = 0 := by rw [← hp_fintype, FiniteField.pow_card, sub_self]
    have hPv : (∏ ab ∈ A, (Polynomial.X + Polynomial.C (ab.1 * u + ab.2))).eval v = 0 := by
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      obtain ⟨ab, hab, hab0⟩ := hvanish u v
      exact ⟨ab, hab, by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        rw [← add_assoc]; exact hab0⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, hvp, zero_mul, add_zero] at hev
    exact hev.trans hPv
  have hm₁_dvd_R : ∀ i : ℕ, m₁ ∣ R.coeff i := fun i ↦ by
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm₁_monic]
    have hrem_deg : ((R.coeff i) %ₘ m₁).natDegree < Cardinal.mk K := by
      rw [Cardinal.mk_fintype, hp_fintype, ← hm₁_deg]
      exact Nat.cast_lt.mpr (Polynomial.natDegree_modByMonic_lt _ hm₁_monic hm₁_ne1)
    refine Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card _ (fun u ↦ ?_) hrem_deg
    have hu_root : m₁.eval u = 0 := by
      simp only [m₁, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← hp_fintype,
        FiniteField.pow_card, sub_self]
    rw [Polynomial.eval, Polynomial.eval₂_modByMonic_eq_self_of_root (by simpa using hu_root)]
    have hcoeff := congrArg (fun q : Polynomial K ↦ q.coeff i) (hR_eval_zero u)
    simpa [Polynomial.coeff_map] using hcoeff
  let H : Polynomial (Polynomial K) :=
    ∑ i ∈ R.support, Polynomial.C (R.coeff i /ₘ m₁) * Polynomial.X ^ i
  have hR_eq : Polynomial.C m₁ * H = R := by
    calc Polynomial.C m₁ * H
        = ∑ i ∈ R.support, Polynomial.C (m₁ * (R.coeff i /ₘ m₁)) * Polynomial.X ^ i := by
          simp only [H, Finset.mul_sum, ← mul_assoc, ← Polynomial.C_mul]
      _ = ∑ i ∈ R.support, Polynomial.C (R.coeff i) * Polynomial.X ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hdiv := Polynomial.modByMonic_add_div (R.coeff i) m₁
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd hm₁_monic).mpr (hm₁_dvd_R i),
            zero_add] at hdiv
          rw [hdiv]
      _ = R := R.as_sum_support_C_mul_X_pow.symm
  have hH_deg : bivarDegBound k H := by
    intro i hi
    have hH_coeff (j : ℕ) :
        H.coeff j = if j ∈ R.support then R.coeff j /ₘ m₁ else 0 := by
      dsimp only [H]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      by_cases hjR : j ∈ R.support
      · simp only [hjR, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj
          rw [Polynomial.coeff_C_mul_X_pow]
          simp [Ne.symm hlj]
        · intro h; exact absurd hjR h
      · simp only [hjR, ↓reduceIte]
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hlj : l = j
        · subst hlj; exact absurd hl hjR
        · simp [Ne.symm hlj]
    have hiR : i ∈ R.support := by
      by_contra hi'
      exact (Polynomial.mem_support_iff.mp hi) (by simp [hH_coeff i, hi'])
    have hi_coeff : H.coeff i = R.coeff i /ₘ m₁ := by simp [hH_coeff i, hiR]
    rw [hi_coeff]
    have hnz : R.coeff i /ₘ m₁ ≠ 0 := by rw [← hi_coeff]; exact Polynomial.mem_support_iff.mp hi
    have hm₁_le : p ≤ (R.coeff i).natDegree := by
      by_contra hlt
      push Not at hlt
      have hdeg_lt : (R.coeff i).degree < m₁.degree := by
        rw [Polynomial.degree_eq_natDegree hm₁_monic.ne_zero, hm₁_deg,
          Polynomial.degree_eq_natDegree (Polynomial.mem_support_iff.mp hiR)]
        exact WithBot.coe_lt_coe.mpr hlt
      exact hnz ((Polynomial.divByMonic_eq_zero_iff hm₁_monic).mpr hdeg_lt)
    rw [Polynomial.natDegree_divByMonic (R.coeff i) hm₁_monic, hm₁_deg]
    have hRi := hR_deg i hiR
    omega
  refine ⟨G, H, by simpa [k] using hG_deg, hH_deg, ?_⟩
  change P = m * G + Polynomial.C m₁ * H
  rw [← hP_eq, ← hR_eq, add_comm]

private lemma blokhuis_reduction_poly {K : Type*} [Field K] [Finite K]
    (hp3 : 3 ≤ Nat.card K) {B' : Set (ℙ K (Fin 3 → K))} (hB' : IsNontrivialBlockingSet B')
    (A : Finset (K × K))
    (hB'_eq : B' = insert (mk K ![0, 1, 0] ne_zero_010) (affPt '' (A : Set (K × K))))
    (hA_ge : Nat.card K ≤ A.card) (hk_lt : A.card - Nat.card K < Nat.card K) :
    ∃ g h : Polynomial K,
      g.Monic ∧ g.natDegree = A.card - Nat.card K ∧ h.natDegree ≤ A.card - Nat.card K ∧
        ∏ ab ∈ A, (Polynomial.X + Polynomial.C ab.1) =
          Polynomial.X ^ Nat.card K * g + h := by
  classical
  set p := Nat.card K
  set k := A.card - p
  have hA_card : A.card = p + k := by omega
  let P : Polynomial (Polynomial K) :=
    ∏ ab ∈ A, (Polynomial.X + Polynomial.C (Polynomial.C ab.1 * Polynomial.X + Polynomial.C ab.2))
  obtain ⟨G, H, hG_deg, hH_deg, hP_decomp⟩ :=
    blokhuis_bivariate_decomp hp3 hB' A hB'_eq hA_ge
  let φ := Polynomial.Bivariate.equivMvPolynomial K
  have hφ_eq : φ P =
      (MvPolynomial.X 1 ^ p - MvPolynomial.X 1) * φ G +
        (MvPolynomial.X 0 ^ p - MvPolynomial.X 0) * φ H := by
    simpa only [P, φ, map_add, map_mul, map_sub, map_pow,
      Polynomial.Bivariate.equivMvPolynomial_X, Polynomial.Bivariate.equivMvPolynomial_C_X,
      Polynomial.C_sub, Polynomial.C_pow] using congrArg φ hP_decomp
  have hφG_deg : (φ G).totalDegree ≤ k :=
    totalDegree_equivMvPolynomial_le_of_bivarDegBound hG_deg
  have hφH_deg : (φ H).totalDegree ≤ k :=
    totalDegree_equivMvPolynomial_le_of_bivarDegBound hH_deg
  have hφP_eq : φ P = ∏ ab ∈ A,
      (MvPolynomial.X 1 + MvPolynomial.C ab.1 * MvPolynomial.X 0 + MvPolynomial.C ab.2) := by
    simp only [P, φ, map_prod, map_add, map_mul, Polynomial.Bivariate.equivMvPolynomial_X,
      Polynomial.Bivariate.equivMvPolynomial_C_C, Polynomial.Bivariate.equivMvPolynomial_C_X]
    exact Finset.prod_congr rfl fun ab _ ↦ by ring
  have hcomp := congrArg (MvPolynomial.homogeneousComponent (p + k)) hφ_eq
  rw [hφP_eq, ← hA_card, homogeneousComponent_prod_linear A, hA_card] at hcomp
  have hrhs_comp : MvPolynomial.homogeneousComponent (p + k)
      ((MvPolynomial.X 1 ^ p - MvPolynomial.X 1) * φ G +
        (MvPolynomial.X 0 ^ p - MvPolynomial.X 0) * φ H) =
      MvPolynomial.X 1 ^ p * MvPolynomial.homogeneousComponent k (φ G) +
        MvPolynomial.X 0 ^ p * MvPolynomial.homogeneousComponent k (φ H) := by
    rw [sub_mul, sub_mul, map_add, map_sub, map_sub]
    have hX1p := MvPolynomial.isHomogeneous_X_pow (R := K) (1 : Fin 2) p
    have hX0p := MvPolynomial.isHomogeneous_X_pow (R := K) (0 : Fin 2) p
    have ht1 : MvPolynomial.homogeneousComponent (p + k) (MvPolynomial.X 1 ^ p * φ G) =
        MvPolynomial.X 1 ^ p * MvPolynomial.homogeneousComponent k (φ G) := by
      rw [homogeneousComponent_mul_of_totalDegree_le hX1p.totalDegree_le hφG_deg,
        MvPolynomial.homogeneousComponent_eq_self hX1p]
    have ht3 : MvPolynomial.homogeneousComponent (p + k) (MvPolynomial.X 0 ^ p * φ H) =
        MvPolynomial.X 0 ^ p * MvPolynomial.homogeneousComponent k (φ H) := by
      rw [homogeneousComponent_mul_of_totalDegree_le hX0p.totalDegree_le hφH_deg,
        MvPolynomial.homogeneousComponent_eq_self hX0p]
    have ht_zero (i : Fin 2) {Q : MvPolynomial (Fin 2) K} (hQ : Q.totalDegree ≤ k) :
        MvPolynomial.homogeneousComponent (p + k) (MvPolynomial.X i * Q) = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero
      have hdeg := MvPolynomial.totalDegree_mul (MvPolynomial.X i : MvPolynomial (Fin 2) K) Q
      rw [MvPolynomial.totalDegree_X] at hdeg
      omega
    rw [ht1, ht_zero 1 hφG_deg, ht3, ht_zero 0 hφH_deg, sub_zero, sub_zero]
  rw [hrhs_comp] at hcomp
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (R := K) ![(1 : Polynomial K), Polynomial.X]
  let g : Polynomial K := ψ (MvPolynomial.homogeneousComponent k (φ G))
  let h : Polynomial K := ψ (MvPolynomial.homogeneousComponent k (φ H))
  have hF_eq : ∏ ab ∈ A, (Polynomial.X + Polynomial.C ab.1) = Polynomial.X ^ p * g + h := by
    have hcomp_eval := congrArg ψ hcomp
    simp only [map_prod, map_add, map_mul, map_pow, ψ, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, one_pow, one_mul] at hcomp_eval
    exact hcomp_eval
  have hg_le : g.natDegree ≤ k :=
    (natDegree_aeval_one_X_le_totalDegree _).trans
      (MvPolynomial.homogeneousComponent_isHomogeneous k (φ G)).totalDegree_le
  have hh_le : h.natDegree ≤ k :=
    (natDegree_aeval_one_X_le_totalDegree _).trans
      (MvPolynomial.homogeneousComponent_isHomogeneous k (φ H)).totalDegree_le
  have hF_monic : (∏ ab ∈ A, (Polynomial.X + Polynomial.C ab.1)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun ab _ ↦ Polynomial.monic_X_add_C ab.1
  have hF_deg : (∏ ab ∈ A, (Polynomial.X + Polynomial.C ab.1)).natDegree = p + k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ab _ ↦ Polynomial.monic_X_add_C ab.1]
    simp [hA_card]
  have hg_ne0 : g ≠ 0 := fun hg0 ↦ by
    rw [hg0, mul_zero, zero_add] at hF_eq
    have hle : p + k ≤ k := by rw [← hF_deg, hF_eq]; exact hh_le
    omega
  have hXpg_ne0 : Polynomial.X ^ p * g ≠ 0 :=
    mul_ne_zero (pow_ne_zero p Polynomial.X_ne_zero) hg_ne0
  have : k < p := hk_lt
  have : h.natDegree ≤ k := hh_le
  have hdeg_lt : h.degree < (Polynomial.X ^ p * g).degree := by
    have h1 : (Polynomial.X ^ p * g).natDegree = p + g.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero p Polynomial.X_ne_zero) hg_ne0,
        Polynomial.natDegree_X_pow]
    by_cases hh0 : h = 0
    · rw [hh0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hXpg_ne0]
      exact WithBot.bot_lt_coe _
    · have hlt_nat : h.natDegree < p + g.natDegree := by omega
      rw [Polynomial.degree_eq_natDegree hh0, Polynomial.degree_eq_natDegree hXpg_ne0, h1]
      exact WithBot.coe_lt_coe.mpr hlt_nat
  have hadd_nat : (Polynomial.X ^ p * g + h).natDegree = (Polynomial.X ^ p * g).natDegree := by
    rw [add_comm, Polynomial.natDegree_add_eq_right_of_degree_lt hdeg_lt]
  have hadd_lc : (Polynomial.X ^ p * g + h).leadingCoeff = (Polynomial.X ^ p * g).leadingCoeff := by
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt]
  have hg_deg : g.natDegree = k := by
    rw [← hF_eq, hF_deg] at hadd_nat
    have h1 : (Polynomial.X ^ p * g).natDegree = p + g.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero p Polynomial.X_ne_zero) hg_ne0,
        Polynomial.natDegree_X_pow]
    omega
  have hg_monic : g.Monic := by
    have hlc1 : (Polynomial.X ^ p * g + h).leadingCoeff = 1 := by rw [← hF_eq]; exact hF_monic
    rw [hadd_lc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow, one_mul] at hlc1
    exact hlc1
  exact ⟨g, h, hg_monic, hg_deg, hh_le, hF_eq⟩

private lemma count_map_neg_fst_eq_filter_card {K : Type*} [Ring K] [DecidableEq K]
    (A : Finset (K × K)) (c : K) :
    (A.val.map (fun ab ↦ -ab.1)).count (-c) = (A.filter (fun ab ↦ ab.1 = c)).card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert ab s hab ih =>
    rw [Finset.insert_val_of_notMem hab, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : ab.1 = c
    · have hmem : ab ∉ s.filter (fun x ↦ x.1 = c) := fun h' ↦ hab (Finset.mem_filter.mp h').1
      simp only [h, ↓reduceIte, Finset.card_insert_of_notMem hmem, ih]
    · have hne : -c ≠ -ab.1 := fun heq ↦ h (neg_inj.mp heq).symm
      simp only [h, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), add_zero, ih]

private lemma blokhuis_wronskian_zero_absurd {K : Type*} [Field K] [Finite K]
    (hp : Nat.Prime (Nat.card K)) [CharP K (Nat.card K)]
    {B' : Set (ℙ K (Fin 3 → K))} (hB' : IsNontrivialBlockingSet B')
    (hPinf : mk K ![0, 1, 0] ne_zero_010 ∈ B')
    (A : Finset (K × K)) (hA_mem : ∀ ab ∈ A, affPt ab ∈ B')
    (hk_lt : A.card - Nat.card K < Nat.card K)
    {g h : Polynomial K} (hg_monic : g.Monic) (hg_deg : g.natDegree = A.card - Nat.card K)
    (hh_le : h.natDegree ≤ A.card - Nat.card K)
    (hF_eq : ∏ ab ∈ A, (Polynomial.X + Polynomial.C ab.1) = Polynomial.X ^ Nat.card K * g + h)
    (hW : Polynomial.wronskian g h = 0) : False := by
  classical
  let instFT : Fintype K := Fintype.ofFinite K
  set p := Nat.card K
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp_fintype : Fintype.card K = p := Nat.card_eq_fintype_card.symm
  have hg0 : g ≠ 0 := hg_monic.ne_zero
  let d := EuclideanDomain.gcd g h
  have hd_ne : d ≠ 0 := fun hd0 ↦ hg0 (zero_dvd_iff.mp (hd0 ▸ EuclideanDomain.gcd_dvd_left g h))
  let g₁ := g / d
  let h₁ := h / d
  have hg_eq : d * g₁ = g :=
    EuclideanDomain.mul_div_cancel' hd_ne (EuclideanDomain.gcd_dvd_left g h)
  have hh_eq : d * h₁ = h :=
    EuclideanDomain.mul_div_cancel' hd_ne (EuclideanDomain.gcd_dvd_right g h)
  have hcop : IsCoprime g₁ h₁ := by
    refine ⟨EuclideanDomain.gcdA g h, EuclideanDomain.gcdB g h, ?_⟩
    apply mul_left_cancel₀ hd_ne
    calc d * (EuclideanDomain.gcdA g h * g₁ + EuclideanDomain.gcdB g h * h₁)
        = (d * g₁) * EuclideanDomain.gcdA g h +
            (d * h₁) * EuclideanDomain.gcdB g h := by ring
      _ = g * EuclideanDomain.gcdA g h + h * EuclideanDomain.gcdB g h := by rw [hg_eq, hh_eq]
      _ = d := (EuclideanDomain.gcd_eq_gcd_ab g h).symm
      _ = d * 1 := (mul_one d).symm
  have hW_mul : d ^ 2 * Polynomial.wronskian g₁ h₁ = 0 := by
    rw [← wronskian_mul_cancel, hg_eq, hh_eq, hW]
  have hW₁ : Polynomial.wronskian g₁ h₁ = 0 :=
    (mul_eq_zero.mp hW_mul).resolve_left (pow_ne_zero 2 hd_ne)
  obtain ⟨hg₁_deriv, hh₁_deriv⟩ := (hcop.wronskian_eq_zero_iff).mp hW₁
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ hg0 (by rw [← hg_eq, h0, mul_zero])
  have hg₁_lt : g₁.natDegree < p := by
    have hdeg : g.natDegree = d.natDegree + g₁.natDegree := by
      rw [← hg_eq, Polynomial.natDegree_mul hd_ne hg₁_ne]
    omega
  have hh₁_lt : h₁.natDegree < p := by
    by_cases hh₁0 : h₁ = 0
    · rw [hh₁0, Polynomial.natDegree_zero]; exact hp.pos
    · have hdeg : h.natDegree = d.natDegree + h₁.natDegree := by
        rw [← hh_eq, Polynomial.natDegree_mul hd_ne hh₁0]
      omega
  have hg₁_C : g₁ = Polynomial.C (g₁.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (derivative_eq_zero_of_natDegree_lt_charP hg₁_lt hg₁_deriv)
  have hh₁_C : h₁ = Polynomial.C (h₁.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (derivative_eq_zero_of_natDegree_lt_charP hh₁_lt hh₁_deriv)
  have hg₁_c0 : g₁.coeff 0 ≠ 0 := fun h0 ↦ hg₁_ne (by rw [hg₁_C, h0, Polynomial.C_0])
  let c : K := h₁.coeff 0 * (g₁.coeff 0)⁻¹
  have hh_eq_Cg : h = Polynomial.C c * g := by
    have hh₁_eq : h₁ = Polynomial.C c * g₁ := by
      rw [hh₁_C, hg₁_C, ← Polynomial.C_mul]
      congr 1
      simp [c, mul_assoc, inv_mul_cancel₀ hg₁_c0]
    calc h = d * h₁ := hh_eq.symm
      _ = d * (Polynomial.C c * g₁) := by rw [hh₁_eq]
      _ = Polynomial.C c * (d * g₁) := by ring
      _ = Polynomial.C c * g := by rw [hg_eq]
  let F := ∏ ab ∈ A, (Polynomial.X + Polynomial.C ab.1)
  have hF_pow : F = (Polynomial.X + Polynomial.C c) ^ p * g := by
    have hcp : c ^ p = c := by rw [← hp_fintype, FiniteField.pow_card]
    have hpow : (Polynomial.X + Polynomial.C c) ^ p = Polynomial.X ^ p + Polynomial.C c := by
      rw [add_pow_char, ← Polynomial.C_pow, hcp]
    dsimp only [F]; rw [hF_eq, hh_eq_Cg, hpow]; ring
  have hF0 : F ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _).ne_zero
  have hdvd : (Polynomial.X - Polynomial.C (-c)) ^ p ∣ F :=
    ⟨g, by simpa [sub_neg_eq_add] using hF_pow⟩
  have hmult_le : p ≤ F.rootMultiplicity (-c) := (Polynomial.le_rootMultiplicity_iff hF0).mpr hdvd
  have hF_roots : F.roots = A.val.map (fun ab ↦ -ab.1) := by
    rw [Polynomial.roots_prod _ _ hF0]
    simp only [Polynomial.roots_X_add_C, Multiset.bind_singleton]
  have hcount : F.rootMultiplicity (-c) = (A.filter (fun ab ↦ ab.1 = c)).card := by
    rw [← Polynomial.count_roots, hF_roots]
    exact count_map_neg_fst_eq_filter_card A c
  let Ac := A.filter (fun ab ↦ ab.1 = c)
  have hAc_univ : Ac.image Prod.snd = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    have hinj : Set.InjOn Prod.snd (Ac : Set (K × K)) := fun ⟨a₁, _⟩ h1 ⟨a₂, _⟩ h2 hb ↦
      Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hb
    rw [Finset.card_image_of_injOn hinj, hp_fintype]
    exact hcount ▸ hmult_le
  have hcb_mem : ∀ b : K, (c, b) ∈ A := fun b ↦ by
    obtain ⟨ab, hab_Ac, hab_snd⟩ := Finset.mem_image.mp (hAc_univ.symm ▸ Finset.mem_univ b)
    have heq : ab = (c, b) := Prod.ext (Finset.mem_filter.mp hab_Ac).2 hab_snd
    exact heq ▸ (Finset.mem_filter.mp hab_Ac).1
  let ℓ : MvPolynomial (Fin 3) K := MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 2
  have hℓ_hom : ℓ.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_C_mul_X c 2)
  have hℓ0 : ℓ ≠ 0 := fun h0 ↦ by
    have hev := congrArg (MvPolynomial.eval ![1, 0, 0]) h0; simp [ℓ] at hev
  obtain ⟨M, hM_dim, hM_eq⟩ := exists_line_eq_projectiveZeroSet_of_linearForm hℓ_hom hℓ0
  refine hB'.not_subset_line hM_dim fun q hqM ↦ ?_
  have hq_zero : q ∈ ℓ.projectiveZeroSet K := hM_eq ▸ hqM
  rw [hℓ_hom.mem_projectiveZeroSet_iff_aeval_rep, MvPolynomial.aeval_eq_eval] at hq_zero
  simp only [ℓ, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at hq_zero
  have hq0_eq : q.rep 0 = c * q.rep 2 := sub_eq_zero.mp hq_zero
  by_cases hq2 : q.rep 2 = 0
  · have hq0 : q.rep 0 = 0 := by rw [hq0_eq, hq2, mul_zero]
    have hq_eq : q = mk K ![0, 1, 0] ne_zero_010 := by
      rw [← q.mk_rep]
      refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨q.rep 1, ?_⟩
      ext i; fin_cases i <;> simp [hq0, hq2]
    exact hq_eq ▸ hPinf
  · let b : K := q.rep 1 * (q.rep 2)⁻¹
    have hq_eq : q = affPt (c, b) := by
      rw [← q.mk_rep, affPt]
      refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨q.rep 2, ?_⟩
      ext i
      fin_cases i
      · simp [hq0_eq, mul_comm]
      · simp [b, mul_left_comm, mul_inv_cancel₀ hq2]
      · simp
    exact hq_eq ▸ hA_mem (c, b) (hcb_mem b)

private lemma blokhuis_wronskian_ne_zero_absurd {K : Type*} [Field K] [Finite K]
    [CharP K (Nat.card K)] {A : Finset (K × K)}
    (hA_ge : Nat.card K ≤ A.card) (hk2 : 2 ≤ A.card - Nat.card K)
    (hkp : 2 * (A.card - Nat.card K) ≤ Nat.card K - 1)
    {g h : Polynomial K} (hg_monic : g.Monic) (hg_deg : g.natDegree = A.card - Nat.card K)
    (hh_le : h.natDegree ≤ A.card - Nat.card K)
    (hF_eq : ∏ ab ∈ A, (Polynomial.X + Polynomial.C ab.1) = Polynomial.X ^ Nat.card K * g + h)
    (hW : Polynomial.wronskian g h ≠ 0) : False := by
  classical
  let instFT : Fintype K := Fintype.ofFinite K
  set p := Nat.card K
  set k := A.card - p
  have hh_le' : h.natDegree ≤ k := hh_le
  have hp_fintype : Fintype.card K = p := Nat.card_eq_fintype_card.symm
  have hA_card : A.card = p + k := by omega
  let F := ∏ ab ∈ A, (Polynomial.X + Polynomial.C ab.1)
  have hF0 : F ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _).ne_zero
  have hF_roots : F.roots = A.val.map (fun ab ↦ -ab.1) := by
    rw [Polynomial.roots_prod _ _ hF0]
    simp only [Polynomial.roots_X_add_C, Multiset.bind_singleton]
  have hF_roots_card : F.roots.card = p + k := by
    rw [hF_roots, Multiset.card_map, Finset.card_val, hA_card]
  let S : Finset K := F.roots.toFinset
  let Q : Polynomial K := Polynomial.X * g + h
  have hg0 : g ≠ 0 := hg_monic.ne_zero
  have hXg_deg : (Polynomial.X * g).natDegree = k + 1 := by
    rw [Polynomial.natDegree_X_mul hg0, hg_deg, add_comm]
  have hXg_ne : Polynomial.X * g ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hg0
  have hQ_deg_lt : h.degree < (Polynomial.X * g).degree := by
    by_cases hh0 : h = 0
    · rw [hh0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hXg_ne]
      exact WithBot.bot_lt_coe _
    · have hlt_deg : h.natDegree < k + 1 := by omega
      rw [Polynomial.degree_eq_natDegree hh0, Polynomial.degree_eq_natDegree hXg_ne, hXg_deg]
      exact WithBot.coe_lt_coe.mpr hlt_deg
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by
    have hQ_rw : Q = h + Polynomial.X * g := add_comm _ _
    rw [hQ_rw] at h0
    have hlc := congrArg Polynomial.leadingCoeff h0
    rw [Polynomial.leadingCoeff_add_of_degree_lt hQ_deg_lt, Polynomial.leadingCoeff_zero] at hlc
    exact hXg_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)
  have hQ_deg : Q.natDegree = k + 1 := by
    have hQ_rw : Q = h + Polynomial.X * g := add_comm _ _
    rw [hQ_rw, Polynomial.natDegree_add_eq_right_of_degree_lt hQ_deg_lt, hXg_deg]
  have hS_sub : S ⊆ Q.roots.toFinset := fun r hr ↦ by
    have hr_root : F.IsRoot r := (Polynomial.mem_roots hF0).mp (Multiset.mem_toFinset.mp hr)
    dsimp only [F] at hr_root
    rw [Polynomial.IsRoot, hF_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X] at hr_root
    have hrp : r ^ p = r := by rw [← hp_fintype, FiniteField.pow_card]
    rw [hrp] at hr_root
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne0).mpr (by simpa [Q] using hr_root))
  have hS_card : S.card ≤ k + 1 := by
    calc S.card ≤ Q.roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = k + 1 := hQ_deg
  have hW_eq : Polynomial.wronskian g F = Polynomial.wronskian g h := by
    dsimp only [F]; rw [hF_eq, wronskian_X_pow_mul_add]
  have hdvd_each : ∀ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (F.rootMultiplicity r - 1) ∣
      Polynomial.wronskian g h := fun r _ ↦ by
    rw [← hW_eq]; exact Polynomial.pow_sub_one_dvd_wronskian_right (F.pow_rootMultiplicity_dvd r)
  have hcop : (S : Set K).Pairwise
      (fun r₁ r₂ ↦ IsCoprime ((Polynomial.X - Polynomial.C r₁) ^ (F.rootMultiplicity r₁ - 1))
        ((Polynomial.X - Polynomial.C r₂) ^ (F.rootMultiplicity r₂ - 1))) := fun r₁ _ r₂ _ hne ↦
    ((Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne).pow_left).pow_right
  have hdeg_le : (∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (F.rootMultiplicity r - 1)).natDegree ≤
      (Polynomial.wronskian g h).natDegree :=
    Polynomial.natDegree_le_of_dvd (Finset.prod_dvd_of_coprime hcop hdvd_each) hW
  have hW_deg : (Polynomial.wronskian g h).natDegree ≤ 2 * k - 2 :=
    natDegree_wronskian_le_of_natDegree_le hk2 hg_deg.le hh_le'
  have hprod_deg :
      (∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (F.rootMultiplicity r - 1)).natDegree =
        ∑ r ∈ S, (F.rootMultiplicity r - 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hsum_mult : ∑ r ∈ S, F.rootMultiplicity r = p + k := by
    have hdeg_eq :=
      congrArg Polynomial.natDegree (Polynomial.prod_multiset_root_eq_finset_root (p := F))
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hF_roots_card,
      Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦
        (Polynomial.monic_X_sub_C r).pow _] at hdeg_eq
    simpa [S, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] using hdeg_eq.symm
  have hmult_pos : ∀ r ∈ S, 1 ≤ F.rootMultiplicity r := fun r hr ↦
    (Polynomial.rootMultiplicity_pos hF0).mpr
      ((Polynomial.mem_roots hF0).mp (Multiset.mem_toFinset.mp hr))
  have hsum_sub : ∑ r ∈ S, (F.rootMultiplicity r - 1) + S.card = p + k := by
    calc ∑ r ∈ S, (F.rootMultiplicity r - 1) + S.card
        = ∑ r ∈ S, (F.rootMultiplicity r - 1) + ∑ _ ∈ S, 1 := by simp
      _ = ∑ r ∈ S, (F.rootMultiplicity r - 1 + 1) := by rw [Finset.sum_add_distrib]
      _ = ∑ r ∈ S, F.rootMultiplicity r :=
          Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel (hmult_pos r hr)
      _ = p + k := hsum_mult
  omega

end BlokhuisProofSteps

/-! ### 4. Blokhuis's Theorem (1994) -/

section BlokhuisTheorem

/-- **Blokhuis's Theorem (1994)**: every nontrivial blocking set `B` in `ℙ K (Fin 3 → K)` over a
finite field `K` of prime order `p = Nat.card K` satisfies `3 * (Nat.card K + 1) ≤ 2 * B.ncard`. -/
theorem blokhuis_two_mul_ncard_ge {K : Type*} [Field K] [Finite K]
    (hp : Nat.Prime (Nat.card K)) {B : Set (ℙ K (Fin 3 → K))}
    (hB : IsNontrivialBlockingSet B) :
    3 * (Nat.card K + 1) ≤ 2 * B.ncard := by
  classical
  let instFT : Fintype K := Fintype.ofFinite K
  set p := Nat.card K
  have hfact : Fact p.Prime := ⟨hp⟩
  have hchar : CharP K p := charP_of_card_eq_prime Nat.card_eq_fintype_card.symm
  by_contra! hlt
  have hdim : Module.finrank K (Fin 3 → K) = 3 := by simp
  have hp3 : 3 ≤ p := by
    by_contra hp_lt
    have hp2 : Nat.card K = 2 := by have := hp.two_le; omega
    have hp2' : p = 2 := hp2
    have hB_ge := natCard_add_one_le_ncard_of_isNontrivialBlockingSet hdim hB
    have hsq := natCard_le_sq_of_isNontrivialBlockingSet hdim hB
    rw [hp2] at hB_ge hsq
    rw [hp2'] at hlt
    have hcases : B.ncard = 3 ∨ B.ncard = 4 := by omega
    rcases hcases with h3 | h4
    · simp [h3] at hsq
    · simp [h4] at hsq
  obtain ⟨L₀, hL₀_plane, P₀, hL₀_inter⟩ := exists_tangentLine_of_two_mul_lt hB hp3 hlt
  have hP₀_mem : P₀ ∈ (L₀ : Set (ℙ K (Fin 3 → K))) ∩ B := by
    rw [hL₀_inter]; exact Set.mem_singleton P₀
  obtain ⟨e, he_pt, he_line⟩ :=
    exists_linearEquiv_line_point (mem_planeLines_iff.mp hL₀_plane) hP₀_mem.1
  let B' : Set (ℙ K (Fin 3 → K)) := mapEquiv e '' B
  have hB' : IsNontrivialBlockingSet B' := (isNontrivialBlockingSet_mapEquiv_image_iff e).mpr hB
  have hB'_card : B'.ncard = B.ncard := Set.ncard_image_of_injective B (mapEquiv e).injective
  have hLinf_inter :
      (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K ∩ B' =
        {mk K ![0, 1, 0] ne_zero_010} := by
    rw [← he_line, Projectivization.Subspace.coe_map]
    change (mapEquiv e '' (L₀ : Set _)) ∩ (mapEquiv e '' B) = _
    rw [← Set.image_inter (mapEquiv e).injective, hL₀_inter, Set.image_singleton, he_pt]
  have hPinf_mem : mk K ![0, 1, 0] ne_zero_010 ∈ B' := by
    have : mk K ![0, 1, 0] ne_zero_010 ∈
        (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K ∩ B' := by
      rw [hLinf_inter]; exact Set.mem_singleton _
    exact this.2
  let A : Finset (K × K) := Finset.univ.filter (fun ab ↦ affPt ab ∈ B')
  have hA_mem : ∀ ab ∈ A, affPt ab ∈ B' := fun ab hab ↦ (Finset.mem_filter.mp hab).2
  have hB'_eq : B' = insert (mk K ![0, 1, 0] ne_zero_010) (affPt '' (A : Set (K × K))) := by
    ext q
    rw [Set.mem_insert_iff]
    constructor
    · intro hqB'
      by_cases hq_inf : q = mk K ![0, 1, 0] ne_zero_010
      · exact Or.inl hq_inf
      · right
        have hq2 : q.rep 2 ≠ 0 := fun h0 ↦ by
          have hmem :
              q ∈ (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K := by
            rw [(MvPolynomial.isHomogeneous_X K (2 : Fin 3)).mem_projectiveZeroSet_iff_aeval_rep,
              MvPolynomial.aeval_X]
            exact h0
          have hinter :
              q ∈ (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K ∩
                B' :=
            ⟨hmem, hqB'⟩
          rw [hLinf_inter, Set.mem_singleton_iff] at hinter
          exact hq_inf hinter
        let a := q.rep 0 * (q.rep 2)⁻¹
        let b := q.rep 1 * (q.rep 2)⁻¹
        have hq_aff : q = affPt (a, b) := by
          rw [← q.mk_rep, affPt]
          refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨q.rep 2, ?_⟩
          ext i
          fin_cases i
          · simp [a, mul_left_comm, mul_inv_cancel₀ hq2]
          · simp [b, mul_left_comm, mul_inv_cancel₀ hq2]
          · simp
        refine ⟨(a, b), ?_, hq_aff.symm⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hq_aff ▸ hqB'⟩
    · rintro (rfl | ⟨ab, hab, rfl⟩)
      · exact hPinf_mem
      · exact hA_mem ab ((Finset.mem_coe).mp hab)
  have hB'_ncard : B'.ncard = A.card + 1 := by
    rw [hB'_eq, Set.ncard_insert_of_notMem (by
      rintro ⟨ab, _, hab⟩; exact affPt_ne_010 ab hab) (Set.toFinite _),
      Set.ncard_image_of_injective _ affPt_injective, Set.ncard_coe_finset]
  have hB'_ge := natCard_add_one_le_ncard_of_isNontrivialBlockingSet hdim hB'
  have hB'_sq := natCard_le_sq_of_isNontrivialBlockingSet hdim hB'
  have hA_ge : p ≤ A.card := by omega
  set k := A.card - p
  have hk2 : 2 ≤ k := by
    have hsq' : p ≤ k ^ 2 := by
      have heq : B'.ncard - p - 1 = k := by omega
      rwa [heq] at hB'_sq
    by_contra hk_lt2
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0] at hsq'; omega
    · simp [h1] at hsq'; omega
  have hkp : 2 * k ≤ p - 1 := by
    have h2k_lt : 2 * k < p + 1 := by omega
    rcases hp.eq_two_or_odd with hp2 | _
    · omega
    · have : 2 * k ≠ p := fun heq ↦ by have := congrArg (· % 2) heq; omega
      omega
  have hk_lt : k < p := by omega
  obtain ⟨g, h, hg_monic, hg_deg, hh_le, hF_eq⟩ :=
    blokhuis_reduction_poly hp3 hB' A hB'_eq hA_ge hk_lt
  by_cases hW : Polynomial.wronskian g h = 0
  · exact blokhuis_wronskian_zero_absurd hp hB' hPinf_mem A hA_mem hk_lt
      hg_monic hg_deg hh_le hF_eq hW
  · exact blokhuis_wronskian_ne_zero_absurd hA_ge hk2 hkp hg_monic hg_deg hh_le hF_eq hW

/-- **Blokhuis's Theorem (1994, arbitrary 3-dimensional vector space)**: every nontrivial blocking
set `B` in `ℙ K V` (`Module.finrank K V = 3`) over a finite field `K` of prime order
`p = Nat.card K` satisfies `3 * (Nat.card K + 1) ≤ 2 * B.ncard`. -/
theorem blokhuis_two_mul_ncard_ge_of_finrank_three {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (hp : Nat.Prime (Nat.card K))
    (hV : Module.finrank K V = 3) {B : Set (ℙ K V)} (hB : IsNontrivialBlockingSet B) :
    3 * (Nat.card K + 1) ≤ 2 * B.ncard := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have hdim3 : Module.finrank K (Fin 3 → K) = 3 := by simp
  let e : V ≃ₗ[K] (Fin 3 → K) := LinearEquiv.ofFinrankEq V (Fin 3 → K) (hV.trans hdim3.symm)
  have hB' : IsNontrivialBlockingSet (mapEquiv e '' B) :=
    (isNontrivialBlockingSet_mapEquiv_image_iff e).mpr hB
  have hcard : (mapEquiv e '' B).ncard = B.ncard :=
    Set.ncard_image_of_injective B (mapEquiv e).injective
  simpa [hcard] using blokhuis_two_mul_ncard_ge hp hB'

/-- **Blokhuis's Theorem (1994, real form in `ℙ K (Fin 3 → K)`)**: every nontrivial blocking set `B`
over a finite field `K` of prime order `p = Nat.card K` satisfies `3 / 2 * (p + 1) ≤ |B|`. -/
theorem blokhuis_ncard_ge {K : Type*} [Field K] [Finite K]
    (hp : Nat.Prime (Nat.card K)) {B : Set (ℙ K (Fin 3 → K))}
    (hB : IsNontrivialBlockingSet B) :
    (3 : ℝ) / 2 * (Nat.card K + 1 : ℝ) ≤ (B.ncard : ℝ) := by
  have hnat : (3 : ℝ) * (Nat.card K + 1 : ℝ) ≤ 2 * (B.ncard : ℝ) := by
    exact_mod_cast blokhuis_two_mul_ncard_ge hp hB
  linarith

/-- **Blokhuis's Theorem (1994, real form in an arbitrary 3-dimensional space)**: every nontrivial
blocking set `B` in `ℙ K V` (`Module.finrank K V = 3`) over a finite field `K` of prime order
`p = Nat.card K` satisfies `3 / 2 * (p + 1) ≤ |B|`. -/
theorem blokhuis_ncard_ge_of_finrank_three {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (hp : Nat.Prime (Nat.card K))
    (hV : Module.finrank K V = 3) {B : Set (ℙ K V)} (hB : IsNontrivialBlockingSet B) :
    (3 : ℝ) / 2 * (Nat.card K + 1 : ℝ) ≤ (B.ncard : ℝ) := by
  have hnat : (3 : ℝ) * (Nat.card K + 1 : ℝ) ≤ 2 * (B.ncard : ℝ) := by
    exact_mod_cast blokhuis_two_mul_ncard_ge_of_finrank_three hp hV hB
  linarith

end BlokhuisTheorem

/-! ### 5. Concrete Sharpness and Non-Prime Separation Witnesses -/

section ZMod5Witness

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private def zmod5TriVec (k : Fin 9) : Fin 3 → ZMod 5 :=
  match k with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, 1, 0]
  | 4 => ![1, 4, 0]
  | 5 => ![0, 1, 1]
  | 6 => ![0, 1, 4]
  | 7 => ![1, 0, 1]
  | 8 => ![4, 0, 1]

private lemma zmod5TriVec_ne_zero : ∀ k : Fin 9, zmod5TriVec k ≠ 0 := by decide

private lemma zmod5TriVec_pairwise_minor :
    ∀ i j : Fin 9, i ≠ j →
      ∃ r s : Fin 3, zmod5TriVec i r * zmod5TriVec j s ≠ zmod5TriVec i s * zmod5TriVec j r := by
  decide

private lemma zmod5_block_check :
    ∀ a b c : ZMod 5, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      ∃ k : Fin 9, a * zmod5TriVec k 0 + b * zmod5TriVec k 1 + c * zmod5TriVec k 2 = 0 := by
  decide

private lemma zmod5_line_inter_le_four :
    ∀ a b c : ZMod 5, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      ((List.finRange 9).countP
        (fun k ↦ decide (a * zmod5TriVec k 0 + b * zmod5TriVec k 1 + c * zmod5TriVec k 2 = 0))) ≤
        4 := by
  decide

private def zmod5TriPt (k : Fin 9) : ℙ (ZMod 5) (Fin 3 → ZMod 5) :=
  mk (ZMod 5) (zmod5TriVec k) (zmod5TriVec_ne_zero k)

private lemma zmod5TriPt_injective : Function.Injective zmod5TriPt := fun i j hij ↦ by
  by_contra hne
  obtain ⟨r, s, hrs⟩ := zmod5TriVec_pairwise_minor i j hne
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 5) _ _ _ _).mp hij
  have hr := congrFun hc r
  have hs := congrFun hc s
  simp only [Pi.smul_apply, smul_eq_mul] at hr hs
  exact hrs (by rw [← hr, ← hs]; ring)

private lemma linearForm_eq_zmod5 {ℓ : MvPolynomial (Fin 3) (ZMod 5)}
    (hℓ : ℓ.IsHomogeneous 1) :
    ℓ = MvPolynomial.C (ℓ.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (ℓ.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (ℓ.coeff (Finsupp.single 2 1)) * MvPolynomial.X 2 := by
  ext m
  by_cases hm : m.degree = 1
  · have hsum : m 0 + m 1 + m 2 = 1 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_three, add_assoc] using hm
    have hcases : (m 0 = 1 ∧ m 1 = 0 ∧ m 2 = 0) ∨ (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 0) ∨
        (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [show m = Finsupp.single 0 1 by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
    · rw [show m = Finsupp.single 1 1 by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
    · rw [show m = Finsupp.single 2 1 by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
  · rw [hℓ.coeff_eq_zero hm]
    have hne0 : Finsupp.single 0 1 ≠ m := fun h ↦ hm (by simp [← h])
    have hne1 : Finsupp.single 1 1 ≠ m := fun h ↦ hm (by simp [← h])
    have hne2 : Finsupp.single 2 1 ≠ m := fun h ↦ hm (by simp [← h])
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne0, hne1, hne2]

private lemma line_coeffs_zmod5 (L : Projectivization.Subspace (ZMod 5) (Fin 3 → ZMod 5))
    (hL : Module.finrank (ZMod 5) L.submodule = 2) :
    ∃ a b c : ZMod 5, ¬ (a = 0 ∧ b = 0 ∧ c = 0) ∧
      ∀ k : Fin 9, zmod5TriPt k ∈ L ↔
        a * zmod5TriVec k 0 + b * zmod5TriVec k 1 + c * zmod5TriVec k 2 = 0 := by
  obtain ⟨ℓ, hℓ, hℓ0, hL_eq⟩ := exists_linearForm_projectiveZeroSet_eq L hL
  let a := ℓ.coeff (Finsupp.single 0 1)
  let b := ℓ.coeff (Finsupp.single 1 1)
  let c := ℓ.coeff (Finsupp.single 2 1)
  have habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨ha, hb, hc⟩
    apply hℓ0; rw [linearForm_eq_zmod5 hℓ]; simp [a, b, c, ha, hb, hc]
  refine ⟨a, b, c, habc, fun k ↦ ?_⟩
  rw [← SetLike.mem_coe, ← hL_eq, zmod5TriPt,
    hℓ.mem_projectiveZeroSet_mk_iff (zmod5TriVec_ne_zero k), MvPolynomial.aeval_eq_eval]
  conv_lhs => rw [linearForm_eq_zmod5 hℓ]
  simp [a, b, c, add_assoc]

/-- Sharpness witness in `ℙ (ZMod 5) (Fin 3 → ZMod 5)`: the nine-point projective triangle is a
nontrivial blocking set of cardinality `9 = (3 / 2) * (5 + 1)`. -/
theorem exists_isNontrivialBlockingSet_zmod_five :
    ∃ B : Set (ℙ (ZMod 5) (Fin 3 → ZMod 5)),
      IsNontrivialBlockingSet B ∧ B.ncard = 9 := by
  let B : Set (ℙ (ZMod 5) (Fin 3 → ZMod 5)) := Set.range zmod5TriPt
  have hB_card : B.ncard = 9 := by
    dsimp only [B]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ zmod5TriPt_injective,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨B, ?_, hB_card⟩
  rw [isNontrivialBlockingSet_iff]
  refine ⟨?_, ?_⟩
  · intro L hL
    obtain ⟨a, b, c, habc, hiff⟩ := line_coeffs_zmod5 L hL
    obtain ⟨k, hk⟩ := zmod5_block_check a b c habc
    exact ⟨zmod5TriPt k, (hiff k).mpr hk, ⟨k, rfl⟩⟩
  · intro L hL hsub
    obtain ⟨a, b, c, habc, hiff⟩ := line_coeffs_zmod5 L hL
    have hL_card : (L : Set (ℙ (ZMod 5) (Fin 3 → ZMod 5))).ncard = 6 := by
      rw [ncard_line_eq_add_one (by simp) (mem_planeLines_iff.mpr hL), Nat.card_zmod]
    have hsub_pre : (L : Set (ℙ (ZMod 5) (Fin 3 → ZMod 5))) ⊆
        zmod5TriPt '' {k : Fin 9 | zmod5TriPt k ∈ L} := fun p hp ↦ by
      obtain ⟨k, rfl⟩ := hsub hp; exact ⟨k, hp, rfl⟩
    let S : Finset (Fin 9) := Finset.univ.filter (fun k ↦
      a * zmod5TriVec k 0 + b * zmod5TriVec k 1 + c * zmod5TriVec k 2 = 0)
    have hS_eq : {k : Fin 9 | zmod5TriPt k ∈ L} = (S : Set (Fin 9)) := by
      ext k
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, S]
      exact hiff k
    have hL_le : 6 ≤ S.card := by
      calc 6 = (L : Set (ℙ (ZMod 5) (Fin 3 → ZMod 5))).ncard := hL_card.symm
        _ ≤ (zmod5TriPt '' (S : Set (Fin 9))).ncard := by
          rw [← hS_eq]; exact Set.ncard_le_ncard hsub_pre (Set.toFinite _)
        _ = S.card := by
          rw [Set.ncard_image_of_injective _ zmod5TriPt_injective, Set.ncard_coe_finset]
    have hS_count : S.card = (List.finRange 9).countP
        (fun k ↦ decide (a * zmod5TriVec k 0 + b * zmod5TriVec k 1 + c * zmod5TriVec k 2 = 0)) := by
      rw [List.countP_eq_length_filter]
      have hnd : ((List.finRange 9).filter (fun k ↦
          decide (a * zmod5TriVec k 0 + b * zmod5TriVec k 1 + c * zmod5TriVec k 2 = 0))).Nodup :=
        (List.nodup_finRange 9).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext k; simp [S]
    have hle4 := zmod5_line_inter_le_four a b c habc
    omega

end ZMod5Witness

section GF4Witness

private abbrev GF4 := GaloisField 2 2

private abbrev V3 := Fin 3 → GF4

private noncomputable def stdEmbed3 : (Fin 3 → ZMod 2) →ₗ[ZMod 2] V3 where
  toFun x i := algebraMap (ZMod 2) GF4 (x i)
  map_add' x y := funext fun i ↦ map_add _ _ _
  map_smul' c x := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Algebra.smul_def]

private noncomputable def baerFanoSubmodule : Submodule (ZMod 2) V3 :=
  LinearMap.range stdEmbed3

private lemma stdEmbed3_injective : Function.Injective stdEmbed3 := fun _ _ hxy ↦
  funext fun i ↦ (algebraMap (ZMod 2) GF4).injective (congrFun hxy i)

private lemma finrank_baerFanoSubmodule : Module.finrank (ZMod 2) baerFanoSubmodule = 3 := by
  rw [baerFanoSubmodule, LinearMap.finrank_range_of_inj stdEmbed3_injective, Module.finrank_fin_fun]

private lemma span_baerFanoSubmodule : Submodule.span GF4 (baerFanoSubmodule : Set V3) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : GF4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (Submodule.subset_span ?_)
  exact ⟨Pi.single i 1, funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [stdEmbed3]
    · simp [stdEmbed3, Pi.single_eq_of_ne hji]⟩

private lemma linearSetWeight_baerFano {P : ℙ GF4 V3} (hP : P ∈ linearSet GF4 baerFanoSubmodule) :
    linearSetWeight GF4 baerFanoSubmodule P = 1 := by
  obtain ⟨u, huU, hu0, rfl⟩ := hP
  rw [linearSetWeight_mk baerFanoSubmodule hu0]
  have heq : (((GF4 ∙ u).restrictScalars (ZMod 2)) ⊓ baerFanoSubmodule) = (ZMod 2) ∙ u := by
    refine le_antisymm ?_ (le_inf ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU)))
    · intro w ⟨hw1, hw2⟩
      simp only [SetLike.mem_coe, Submodule.restrictScalars_mem,
        Submodule.mem_span_singleton] at hw1
      obtain ⟨c, rfl⟩ := hw1
      obtain ⟨x, hx⟩ := huU
      obtain ⟨y, hy⟩ := hw2
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, x i₀ ≠ 0 := by
        by_contra! hall
        exact hu0 (hx ▸ funext fun i ↦ by simp [stdEmbed3, hall i])
      have hxi₀ : x i₀ = 1 :=
        ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (x i₀)).resolve_left hi₀
      have hci₀ : c = algebraMap (ZMod 2) GF4 (y i₀) := by
        have hcoord := congrFun hy i₀
        have hu_coord : u i₀ = 1 := by rw [← hx]; simp [stdEmbed3, hxi₀]
        simp only [Pi.smul_apply, smul_eq_mul, hu_coord, mul_one, stdEmbed3,
          LinearMap.coe_mk, AddHom.coe_mk] at hcoord
        exact hcoord.symm
      rw [hci₀, algebraMap_smul]
      exact Submodule.smul_mem _ (y i₀) (Submodule.mem_span_singleton_self u)
    · intro w hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [Submodule.restrictScalars_mem, ← algebraMap_smul GF4 a u]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  rw [heq, finrank_span_singleton hu0]

/-- Non-prime separation witness in `ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)`: the Fano
Baer subplane is a nontrivial blocking set of cardinality `7`, satisfying
`2 * B.ncard < 3 * (Nat.card (GaloisField 2 2) + 1)` (`14 < 15`), so the prime-order hypothesis in
Blokhuis's theorem cannot be dropped. -/
theorem exists_isNontrivialBlockingSet_galoisField_two_two_lt :
    ∃ B : Set (ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)),
      IsNontrivialBlockingSet B ∧ B.ncard = 7 ∧
        2 * B.ncard < 3 * (Nat.card (GaloisField 2 2) + 1) := by
  classical
  let B : Set (ℙ GF4 V3) := linearSet GF4 baerFanoSubmodule
  have hfinV3 : Finite V3 := Module.finite_of_finite GF4
  have hfinP : Finite (ℙ GF4 V3) := inferInstance
  have hdimV3 : Module.finrank (ZMod 2) V3 = 6 := by
    rw [← Module.finrank_mul_finrank (ZMod 2) GF4 V3, GaloisField.finrank 2 two_ne_zero,
      Module.finrank_fin_fun]
  have hB_card : B.ncard = 7 := by
    let instFT : Fintype (linearSet GF4 baerFanoSubmodule) := Fintype.ofFinite _
    have hsum := sum_pow_linearSetWeight_sub_one (E := GF4) baerFanoSubmodule
    have hterm : ∀ P ∈ (linearSet GF4 baerFanoSubmodule).toFinset,
        Nat.card (ZMod 2) ^ linearSetWeight GF4 baerFanoSubmodule P - 1 = 1 := fun P hP ↦ by
      rw [linearSetWeight_baerFano (Set.mem_toFinset.mp hP), Nat.card_zmod]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card' (linearSet GF4 baerFanoSubmodule),
      finrank_baerFanoSubmodule, Nat.card_zmod] at hsum
    simpa [B] using hsum
  have hblk : IsBlockingSet 2 B := fun S hS ↦ by
    rw [Set.nonempty_iff_ne_empty]
    change (S : Set (ℙ GF4 V3)) ∩ linearSet GF4 baerFanoSubmodule ≠ ∅
    rw [linearSet_inter_subspace, ne_eq, linearSet_eq_empty_iff]
    intro hbot
    have hdimS : Module.finrank (ZMod 2) ↥(S.submodule.restrictScalars (ZMod 2)) = 4 := by
      have : Module.Finite GF4 S.submodule := Module.finite_of_finrank_eq_succ hS
      let eS : ↥(S.submodule.restrictScalars (ZMod 2)) ≃ₗ[ZMod 2] ↥S.submodule :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [eS.finrank_eq, ← Module.finrank_mul_finrank (ZMod 2) GF4 S.submodule,
        GaloisField.finrank 2 two_ne_zero, hS]
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (S.submodule.restrictScalars (ZMod 2)) baerFanoSubmodule
    rw [hbot, finrank_bot, add_zero, hdimS, finrank_baerFanoSubmodule] at hgrass
    have hsup_le : Module.finrank (ZMod 2)
        ↥((S.submodule.restrictScalars (ZMod 2)) ⊔ baerFanoSubmodule) ≤ 6 :=
      hdimV3 ▸ Submodule.finrank_le _
    omega
  have hnontriv : IsNontrivialBlockingSet B := by
    rw [isNontrivialBlockingSet_iff]
    refine ⟨hblk, fun S hS hsub ↦ ?_⟩
    have hdimV3_gf4 : Module.finrank GF4 V3 = 3 := Module.finrank_fin_fun GF4
    have hS_card : (S : Set (ℙ GF4 V3)).ncard = 5 := by
      rw [ncard_line_eq_add_one hdimV3_gf4 (mem_planeLines_iff.mpr hS),
        GaloisField.card 2 2 two_ne_zero]
      norm_num
    have hinter_eq : (S : Set (ℙ GF4 V3)) ∩ B = (S : Set (ℙ GF4 V3)) :=
      Set.inter_eq_left.mpr hsub
    rw [linearSet_inter_subspace] at hinter_eq
    let W : Submodule (ZMod 2) V3 := (S.submodule.restrictScalars (ZMod 2)) ⊓ baerFanoSubmodule
    have hW_lt : Module.finrank (ZMod 2) W < 3 := by
      by_contra! hge
      have hle : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) baerFanoSubmodule :=
        Submodule.finrank_mono (inf_le_right : W ≤ baerFanoSubmodule)
      rw [finrank_baerFanoSubmodule] at hle
      have heq3 : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) baerFanoSubmodule := by
        rw [finrank_baerFanoSubmodule]; omega
      have hW_eq : W = baerFanoSubmodule := Submodule.eq_of_le_of_finrank_eq inf_le_right heq3
      have hU_le_S : baerFanoSubmodule ≤ S.submodule.restrictScalars (ZMod 2) :=
        hW_eq ▸ (inf_le_left : W ≤ _)
      have hspan_le : Submodule.span GF4 (baerFanoSubmodule : Set V3) ≤ S.submodule :=
        Submodule.span_le.mpr hU_le_S
      rw [span_baerFanoSubmodule, top_le_iff] at hspan_le
      have h3 : Module.finrank GF4 S.submodule = 3 := by rw [hspan_le, finrank_top, hdimV3_gf4]
      omega
    have hle_sum := ncard_linearSet_le_sum_pow (E := GF4) W
    have hsum_le : ∑ i ∈ Finset.range (Module.finrank (ZMod 2) W), Nat.card (ZMod 2) ^ i ≤ 3 := by
      have hcases : Module.finrank (ZMod 2) W = 0 ∨ Module.finrank (ZMod 2) W = 1 ∨
          Module.finrank (ZMod 2) W = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2, Finset.sum_range_succ]
    have h5 : (5 : ℕ) ≤ 3 := by
      calc 5 = (S : Set (ℙ GF4 V3)).ncard := hS_card.symm
        _ = (linearSet GF4 W).ncard := by rw [hinter_eq]
        _ ≤ ∑ i ∈ Finset.range (Module.finrank (ZMod 2) W), Nat.card (ZMod 2) ^ i := hle_sum
        _ ≤ 3 := hsum_le
    omega
  have hlt : 2 * B.ncard < 3 * (Nat.card GF4 + 1) := by
    rw [hB_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  exact ⟨B, hnontriv, hB_card, hlt⟩

end GF4Witness

end PaperLib.Projectivization
