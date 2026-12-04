/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.BombieriWeilCurve
import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Projective
import TauCeti.RingTheory.MvPolynomial.CommonZero
import TauCeti.RingTheory.RegularLocalRing.Hypersurface

/-!
# Hasse–Weil Point Count and Bombieri–Weil Character Sum Bounds on Fermat Cubics

Over any finite field $K$ satisfying $3 \mid |K| - 1$ (which automatically implies
$\mathrm{char}(K) \ne 3$ and gives three distinct cube roots of unity in $K$) and any nonzero
parameter $\theta \in K^\times$, the projective Fermat cubic
$G(X_0, X_1, X_2) = X_0^3 + X_1^3 - \theta X_2^3 = 0$ is smooth over $\overline{K}$ of genus
$g = 1$. In its function field $F_\theta = \mathrm{FractionRing}(K[X, Y] / (X^3 + Y^3 - \theta))$,
the line at infinity $X_2 = 0$ cuts out three rational places $P_t$ ($t^3 + 1 = 0$) at which
$x$ and $y$ have simple poles and $x/y - t$ has a zero of order $3$, while the finite rational
places correspond bijectively to the affine solutions $(c, d) \in K^2$ of $c^3 + d^3 = \theta$.

Combining `TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt` and
`ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le` yields:
1. **Hasse–Weil affine point count bound**
   (`PaperLib.AlgebraicGeometry.FermatCubic.abs_fermatCubicAffinePointCount_sub_le`):
   $$|N_{\mathrm{aff}}(K, \theta) - (|K| - 2)| \le 2\sqrt{|K|}.$$
2. **Bombieri–Weil general character sum bound**
   (`PaperLib.AlgebraicGeometry.FermatCubic.norm_sum_addChar_fermatCubic_le`):
   for every nontrivial $\psi : K \to \mathbb{C}^\times$ and $(u, v) \in K^2 \setminus \{(0, 0)\}$,
   $$\left\|\sum_{c^3 + d^3 = \theta} \psi(u c + v d)\right\| \le 6\sqrt{|K|}.$$
3. **Bombieri–Weil diagonal character sum bound**
   (`PaperLib.AlgebraicGeometry.FermatCubic.norm_sum_addChar_fermatCubic_le_of_pow_three_eq`):
   for every nontrivial $\psi : K \to \mathbb{C}^\times$ and $u, v \in K$ with $u \ne 0$ and
   $u^3 = v^3$ (equivalently $-v / u$ is a root of $T^3 + 1 = 0$), $u x + v y$ vanishes at
   $P_{-v/u}$ and has only $2$ simple poles at infinity, yielding
   $$\left\|\sum_{c^3 + d^3 = \theta} \psi(u c + v d)\right\| \le 4\sqrt{|K|} + 1.$$
4. **Sharpness over $\mathbb{F}_4$**: for $|K| = 4$ and $\theta = 1$,
   $N_{\mathrm{aff}}(\mathbb{F}_4, 1) = 6$ and $|6 - (4 - 2)| = 4 = 2\sqrt{4}$.

## Main declarations

* `PaperLib.AlgebraicGeometry.FermatCubic.fermatCubicAffinePointCount`,
  `PaperLib.AlgebraicGeometry.FermatCubic.fermatCubicAffinePointCount_def`,
  `PaperLib.AlgebraicGeometry.FermatCubic.fermatCubicAffinePointCount_eq_card`
* `PaperLib.AlgebraicGeometry.FermatCubic.abs_fermatCubicAffinePointCount_sub_le`
* `PaperLib.AlgebraicGeometry.FermatCubic.norm_sum_addChar_fermatCubic_le`
* `PaperLib.AlgebraicGeometry.FermatCubic.norm_sum_addChar_fermatCubic_le_of_pow_three_eq`
* `PaperLib.AlgebraicGeometry.FermatCubic.fermatCubicAffinePointCount_eq_six_of_card_eq_four`,
  `PaperLib.AlgebraicGeometry.FermatCubic.abs_fermatCubicAffinePointCount_sub_eq_of_card_eq_four`
-/

public section

open scoped IntermediateField BigOperators

namespace PaperLib.AlgebraicGeometry.FermatCubic

/-! ### 1. Affine Fermat cubic point count -/

section PointCount

/-- Number of affine points `(x, y) ∈ K × K` on the Fermat cubic `x ^ 3 + y ^ 3 = θ`. -/
noncomputable def fermatCubicAffinePointCount (K : Type*) [Field K] [Fintype K] (θ : K) : ℕ := by
  classical exact Finset.card (Finset.univ.filter fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ)

/-- Definitional characterization of `fermatCubicAffinePointCount`. -/
theorem fermatCubicAffinePointCount_def (K : Type*) [Field K] [Fintype K] (θ : K)
    [DecidablePred fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ] :
    fermatCubicAffinePointCount K θ =
      Finset.card (Finset.univ.filter fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ) := by
  unfold fermatCubicAffinePointCount
  congr 1
  ext p
  simp

/-- Card expression for `fermatCubicAffinePointCount` under any decidable equality instance. -/
@[simp, grind =]
theorem fermatCubicAffinePointCount_eq_card (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] (θ : K) :
    fermatCubicAffinePointCount K θ =
      (Finset.univ.filter fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ).card := by
  rw [fermatCubicAffinePointCount_def]

private lemma fermatCubicAffinePointCount_eq_fintype_card (K : Type*) [Field K] [Fintype K]
    (θ : K) [DecidablePred fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ] :
    fermatCubicAffinePointCount K θ = Fintype.card {p : K × K // p.1 ^ 3 + p.2 ^ 3 = θ} := by
  rw [fermatCubicAffinePointCount_def, Fintype.card_subtype]

end PointCount

/-! ### 2. Cube roots of unity and roots of $T^3 + 1 = 0$ -/

section CubeRootsOfUnity

private lemma three_ne_zero_of_dvd_card_sub_one {K : Type*} [Field K] [Fintype K]
    (hK : 3 ∣ Fintype.card K - 1) : (3 : K) ≠ 0 := by
  intro h3
  have h3_smul : (3 : ℕ) • (1 : K) = 0 := by simpa using h3
  have hdvd_add : addOrderOf (1 : K) ∣ 3 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h3_smul
  have hne1 : addOrderOf (1 : K) ≠ 1 := fun h1 ↦ by
    have hns := addOrderOf_nsmul_eq_zero (1 : K)
    rw [h1, one_nsmul] at hns
    exact one_ne_zero hns
  have hord3 : addOrderOf (1 : K) = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd_add).resolve_left hne1
  have h3_card : 3 ∣ Fintype.card K := hord3 ▸ addOrderOf_dvd_card
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  have hsub : 3 ∣ Fintype.card K - (Fintype.card K - 1) := Nat.dvd_sub h3_card hK
  rw [Nat.sub_sub_self h1lt.le] at hsub
  norm_num at hsub

private lemma exists_cubeRoot_ne_one {K : Type*} [Field K] [Fintype K]
    (hK : 3 ∣ Fintype.card K - 1) : ∃ ω : K, ω ≠ 1 ∧ ω ^ 3 = 1 := by
  classical
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard_u : 3 ∣ Fintype.card Kˣ := by rwa [Fintype.card_units]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard_u
  refine ⟨(u : K), fun h1 ↦ ?_, ?_⟩
  · have hu1 : u = 1 := Units.ext (by simpa using h1)
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  · have hpow : u ^ 3 = 1 := hu ▸ pow_orderOf_eq_one u
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow

private lemma four_le_card_of_three_dvd_card_sub_one {K : Type*} [Field K] [Fintype K]
    (hK : 3 ∣ Fintype.card K - 1) : 4 ≤ Fintype.card K := by
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  have h3le : 3 ≤ Fintype.card K - 1 := Nat.le_of_dvd (by omega) hK
  omega

private lemma ringChar_prime_of_finite_field (K : Type*) [Field K] [Finite K] :
    (ringChar K).Prime := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · exact hp
  · have hchar : CharP K 0 := ringChar.of_eq h0
    have : CharZero K := CharP.charP_to_charZero K
    exact absurd (CharZero.infinite K) (not_infinite_iff_finite.mpr ‹Finite K›)

private noncomputable def negCubeRoots {K : Type*} [Field K] (ω : K) : Fin 3 → K
  | 0 => -1
  | 1 => -ω
  | 2 => -(ω ^ 2)

private lemma negCubeRoots_injective {K : Type*} [Field K] {ω : K} (hω_ne : ω ≠ 1)
    (hω3 : ω ^ 3 = 1) : Function.Injective (negCubeRoots ω) := by
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hω3; exact zero_ne_one hω3
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h2 ↦ hω_ne (by
    have hmul : (1 : K) = ω * ω ^ 2 := by rw [← hω3]; ring
    simpa [h2] using hmul.symm)
  have hω2_ne : ω ^ 2 ≠ ω := fun h2 ↦ hω_ne (mul_right_cancel₀ hω0 (by simpa [sq] using h2))
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [negCubeRoots, neg_inj] at hij ⊢
  all_goals first | exact absurd hij hω_ne.symm | exact absurd hij hω_ne |
    exact absurd hij hω2_ne1.symm | exact absurd hij hω2_ne1 |
    exact absurd hij hω2_ne.symm | exact absurd hij hω2_ne

private lemma negCubeRoots_pow_three_add_one {K : Type*} [Field K] {ω : K} (hω3 : ω ^ 3 = 1)
    (i : Fin 3) : (negCubeRoots ω i) ^ 3 + 1 = 0 := by
  fin_cases i <;> simp only [negCubeRoots]
  · ring
  · calc (-ω) ^ 3 + 1 = -(ω ^ 3) + 1 := by ring
      _ = 0 := by rw [hω3]; ring
  · calc (-(ω ^ 2)) ^ 3 + 1 = -((ω ^ 3) ^ 2) + 1 := by ring
      _ = 0 := by rw [hω3]; ring

private lemma prod_X_sub_negCubeRoots_eq {K : Type*} [Field K] {ω : K} (hω_ne : ω ≠ 1)
    (hω3 : ω ^ 3 = 1) :
    (∏ i : Fin 3, (Polynomial.X - Polynomial.C (negCubeRoots ω i))) =
      Polynomial.X ^ 3 + 1 := by
  set P : Polynomial K := ∏ i : Fin 3, (Polynomial.X - Polynomial.C (negCubeRoots ω i))
  set Q : Polynomial K := Polynomial.X ^ 3 + 1
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_add_C 1 (by decide)
  have hP_deg : P.natDegree = 3 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hQ_deg : Q.natDegree = 3 := by dsimp only [Q]; exact Polynomial.natDegree_X_pow_add_C
  have hcop : Pairwise fun i j : Fin 3 ↦
      IsCoprime (Polynomial.X - Polynomial.C (negCubeRoots ω i))
        (Polynomial.X - Polynomial.C (negCubeRoots ω j)) := fun i j hne ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr fun heq ↦ hne (negCubeRoots_injective hω_ne hω3 heq)))
  have hdvd : P ∣ Q :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hne ↦ hcop hne) fun i _ ↦ by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_add,
        Polynomial.eval_X_pow, Polynomial.eval_one]
      exact negCubeRoots_pow_three_add_one hω3 i
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP_monic hQ_monic hdvd (by omega)).symm

private lemma prod_sub_negCubeRoots_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ω : K} (hω_ne : ω ≠ 1) (hω3 : ω ^ 3 = 1) (z : F) :
    (∏ i : Fin 3, (z - algebraMap K F (negCubeRoots ω i))) = z ^ 3 + 1 := by
  have h := congrArg (Polynomial.eval z)
    (congrArg (Polynomial.map (algebraMap K F)) (prod_X_sub_negCubeRoots_eq hω_ne hω3))
  simpa [Polynomial.eval_prod] using h

private lemma pow_three_add_one_eq_zero_iff {K : Type*} [Field K] {ω : K} (hω_ne : ω ≠ 1)
    (hω3 : ω ^ 3 = 1) (c : K) :
    c ^ 3 + 1 = 0 ↔ c ∈ Set.range (negCubeRoots ω) := by
  have hprod : (∏ i : Fin 3, (c - negCubeRoots ω i)) = c ^ 3 + 1 := by
    simpa using prod_sub_negCubeRoots_eq (K := K) (F := K) hω_ne hω3 c
  refine ⟨fun hc ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ negCubeRoots_pow_three_add_one hω3 i⟩
  have h0 : (∏ i : Fin 3, (c - negCubeRoots ω i)) = 0 := by rw [hprod, hc]
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
  exact ⟨i, (sub_eq_zero.mp hi).symm⟩

end CubeRootsOfUnity

/-! ### 3. Smooth projective Fermat cubic and its function field $F_\theta$ -/

section FunctionFieldModel

private noncomputable def fermatHomPoly {K : Type*} [CommRing K] (θ : K) :
    MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 - MvPolynomial.C θ * MvPolynomial.X 2 ^ 3

private lemma isHomogeneous_fermatHomPoly {K : Type*} [CommRing K] (θ : K) :
    (fermatHomPoly θ).IsHomogeneous 3 := by
  have hC : (MvPolynomial.C θ : MvPolynomial (Fin 3) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 3) θ
  exact MvPolynomial.IsHomogeneous.sub
    (MvPolynomial.IsHomogeneous.add
      (by simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).pow 3)
      (by simpa using (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).pow 3))
    (by simpa using hC.mul ((MvPolynomial.isHomogeneous_X K (2 : Fin 3)).pow 3))

private lemma pderiv_fermatHomPoly {K : Type*} [CommRing K] (θ : K) :
    MvPolynomial.pderiv 0 (fermatHomPoly θ) = 3 * MvPolynomial.X 0 ^ 2 ∧
      MvPolynomial.pderiv 1 (fermatHomPoly θ) = 3 * MvPolynomial.X 1 ^ 2 ∧
      MvPolynomial.pderiv 2 (fermatHomPoly θ) =
        -(MvPolynomial.C θ * (3 * MvPolynomial.X 2 ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [fermatHomPoly, MvPolynomial.pderiv_X]

private lemma nonsingular_fermatHomPoly {K L : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    [Field L] [Algebra K L] {θ : K} (hθ : θ ≠ 0) :
    ∀ b : Fin 3 → L, b ≠ 0 → MvPolynomial.aeval b (fermatHomPoly θ) = 0 →
      ∃ l, MvPolynomial.aeval b (MvPolynomial.pderiv l (fermatHomPoly θ)) ≠ 0 := by
  intro b hb _
  obtain ⟨hp0, hp1, hp2⟩ := pderiv_fermatHomPoly θ
  have h3L : (3 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap K L) 3]
    exact (map_ne_zero (algebraMap K L)).mpr h3
  by_contra! hall
  have h0 : b 0 = 0 := by
    have h := hall 0
    rw [hp0, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left h3L)
  have h1 : b 1 = 0 := by
    have h := hall 1
    rw [hp1, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X] at h
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left h3L)
  have h2 : b 2 = 0 := by
    have h := hall 2
    rw [hp2, map_neg, neg_eq_zero, map_mul, map_mul, MvPolynomial.aeval_C, map_ofNat, map_pow,
      MvPolynomial.aeval_X] at h
    have hmul : (3 : L) * b 2 ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left ((map_ne_zero _).mpr hθ)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left h3L)
  exact hb (funext fun i ↦ by fin_cases i <;> assumption)

private noncomputable def fermatAffPoly {K : Type*} [CommRing K] (θ : K) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 - MvPolynomial.C θ

private lemma dehomogenize_two_fermatHomPoly {K : Type*} [CommRing K] (θ : K) :
    TauCeti.dehomogenize 2 (fermatHomPoly θ) = fermatAffPoly θ := by
  have h0 : TauCeti.dehomogenize (R := K) (2 : Fin 3) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    simp; rfl
  have h1 : TauCeti.dehomogenize (R := K) (2 : Fin 3) (MvPolynomial.X 1) = MvPolynomial.X 1 := by
    simp; rfl
  simp [fermatHomPoly, fermatAffPoly, h0, h1]

private lemma not_isUnit_fermatAffPoly {K : Type*} [Field K] (θ : K) :
    ¬ IsUnit (fermatAffPoly θ) := by
  intro hu
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hdeg := congrArg MvPolynomial.totalDegree hv
  rw [MvPolynomial.totalDegree_one] at hdeg
  have hpos : 0 < (fermatAffPoly θ).totalDegree := by
    by_contra h0; push Not at h0
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
    have h0' := congrArg (MvPolynomial.eval ![0, 0]) hc
    have h1' := congrArg (MvPolynomial.eval ![1, 0]) hc
    simp only [fermatAffPoly, map_sub, map_add, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, one_pow] at h0' h1'
    rw [← h0', add_zero] at h1'
    exact one_ne_zero (add_right_cancel (sub_eq_sub_iff_add_eq_add.mp h1'))
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hf0 : fermatAffPoly θ ≠ 0 := by rintro h0; rw [h0, zero_mul] at hv; exact zero_ne_one hv
  rw [MvPolynomial.totalDegree_mul_of_isDomain hf0 hv0] at hdeg
  omega

private lemma irreducible_fermatAffPoly {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {θ : K} (hθ : θ ≠ 0) :
    Irreducible (fermatAffPoly θ) := by
  have hirr := TauCeti.irreducible_map_dehomogenize (K := AlgebraicClosure K) (le_refl 2)
    (isHomogeneous_fermatHomPoly θ) (nonsingular_fermatHomPoly h3 hθ) 2
    (by rw [dehomogenize_two_fermatHomPoly]; exact not_isUnit_fermatAffPoly θ)
  rw [dehomogenize_two_fermatHomPoly] at hirr
  refine ⟨not_isUnit_fermatAffPoly θ, fun a b hab ↦ ?_⟩
  have hmap := congrArg (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) hab
  rw [map_mul] at hmap
  have not_unit_of_map : ∀ q : MvPolynomial (Fin 2) K,
      IsUnit (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) q) → IsUnit q := by
    intro q hqu; obtain ⟨_, hnil⟩ := MvPolynomial.isUnit_iff.mp hqu
    have hq_eq : q = MvPolynomial.C (q.coeff 0) := by
      ext m; by_cases hm : m = 0
      · subst hm; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm]
        exact (algebraMap K (AlgebraicClosure K)).injective
          (by rw [map_zero, ← MvPolynomial.coeff_map]; exact (hnil m hm).eq_zero)
    have hc0 : q.coeff 0 ≠ 0 := fun h0 ↦
      not_isUnit_zero (by rw [hq_eq, h0, map_zero, map_zero] at hqu; exact hqu)
    rw [hq_eq]
    exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (q.coeff 0)⁻¹, by
      rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
  exact (hirr.isUnit_or_isUnit hmap).elim (fun h ↦ Or.inl (not_unit_of_map a h))
    (fun h ↦ Or.inr (not_unit_of_map b h))

private lemma span_pderiv_fermatAffPoly_eq_top {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    {θ : K} (hθ : θ ≠ 0) :
    Ideal.span {fermatAffPoly θ, MvPolynomial.pderiv 0 (fermatAffPoly θ),
      MvPolynomial.pderiv 1 (fermatAffPoly θ)} = ⊤ := by
  have h := TauCeti.span_insert_range_pderiv_dehomogenize_eq_top
    (K := AlgebraicClosure K) (isHomogeneous_fermatHomPoly θ) 2
    (fun a ↦ nonsingular_fermatHomPoly h3 hθ _ fun h0 ↦ by simpa using congrFun h0 2)
  rw [dehomogenize_two_fermatHomPoly] at h
  have hset : insert (fermatAffPoly θ)
      (Set.range fun j : Fin 2 ↦ MvPolynomial.pderiv j (fermatAffPoly θ)) =
      {fermatAffPoly θ, MvPolynomial.pderiv 0 (fermatAffPoly θ),
        MvPolynomial.pderiv 1 (fermatAffPoly θ)} := by
    ext r
    simp only [Set.mem_insert_iff, Set.mem_range, Fin.exists_fin_two]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  rwa [hset] at h

universe u in
/-- Construction of the coordinate ring $R_\theta = K[X, Y] / (X^3 + Y^3 - \theta)$ and
function field $F_\theta = \mathrm{FractionRing}(R_\theta)$ of the smooth Fermat cubic. -/
private theorem exists_fermatCubicFunctionField_model {K : Type u} [Field K] (h3 : (3 : K) ≠ 0)
    {θ : K} (hθ : θ ≠ 0) :
    ∃ (R F : Type u) (_ : CommRing R) (_ : IsDedekindDomain R) (_ : Algebra K R)
      (_ : Field F) (_ : Algebra K F) (_ : Algebra R F) (_ : IsScalarTower K R F)
      (_ : IsFractionRing R F) (x y : F),
      x ^ 3 + y ^ 3 = algebraMap K F θ ∧
      MvPolynomial.aeval ![x, y, 1] (fermatHomPoly θ) = 0 ∧
      Transcendental K x ∧
      K⟮x, y⟯ = ⊤ ∧
      TauCeti.IsFunctionField K F ∧
      IsIntegrallyClosedIn K F ∧
      TauCeti.genus K F = 1 ∧
      ∃ π : MvPolynomial (Fin 2) K →ₐ[K] R,
        Function.Surjective π ∧
        RingHom.ker π = Ideal.span {fermatAffPoly θ} ∧
        algebraMap R F (π (MvPolynomial.X 0)) = x ∧
        algebraMap R F (π (MvPolynomial.X 1)) = y := by
  let f := fermatAffPoly θ
  let R := MvPolynomial (Fin 2) K ⧸ Ideal.span {f}
  have hR_ded : IsDedekindDomain R :=
    MvPolynomial.isDedekindDomain_quotient_span_singleton
      (irreducible_fermatAffPoly h3 hθ) (span_pderiv_fermatAffPoly_eq_top h3 hθ)
  let F := FractionRing R
  let π : MvPolynomial (Fin 2) K →ₐ[K] R := Ideal.Quotient.mkₐ K (Ideal.span {f})
  let x : F := algebraMap R F (π (MvPolynomial.X 0))
  let y : F := algebraMap R F (π (MvPolynomial.X 1))
  have haeval : ∀ p : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![x, y] p = algebraMap R F (π p) := by
    intro p
    have heq : (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] F) =
        (IsScalarTower.toAlgHom K R F).comp π := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [x, y]
    exact DFunLike.congr_fun heq p
  have hf_zero : MvPolynomial.aeval ![x, y] f = 0 := by
    rw [haeval, show π f = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  have hxy_eq : x ^ 3 + y ^ 3 = algebraMap K F θ := by
    have h := hf_zero
    simp only [f, fermatAffPoly, map_sub, map_add, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact sub_eq_zero.mp h
  have hhom_zero : MvPolynomial.aeval ![x, y, 1] (fermatHomPoly θ) = 0 := by
    simpa [fermatHomPoly, f, fermatAffPoly] using hf_zero
  have hgen : K⟮x, y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : ∀ p : MvPolynomial (Fin 2) K, algebraMap R F (π p) ∈ K⟮x, y⟯ := by
      intro p
      rw [← haeval]
      induction p using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C]; exact algebraMap_mem K⟮x, y⟯ c
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
      | mul_X p i hp =>
        rw [map_mul, MvPolynomial.aeval_X]
        refine mul_mem hp ?_
        fin_cases i
        · exact IntermediateField.mem_adjoin_pair_left K x y
        · exact IntermediateField.mem_adjoin_pair_right K x y
    exact div_mem (hmem pa) (hmem pb)
  have hx_tr : Transcendental K x := by
    rintro ⟨p, hp, hpx⟩
    have hmem : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) p ∈
        Ideal.span {f} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply IsFractionRing.injective R F
      rw [map_zero]
      change algebraMap R F (π (Polynomial.aeval (MvPolynomial.X 0) p)) = 0
      rw [← haeval]
      have hcomp : MvPolynomial.aeval ![x, y]
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) p) =
          Polynomial.aeval x p := by
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
        rfl
      rw [hcomp, hpx]
    rw [Ideal.mem_span_singleton] at hmem
    let e := Polynomial.Bivariate.equivMvPolynomial K
    have hdvd : e.symm f ∣
        e.symm (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) p) :=
      map_dvd e.symm hmem
    have hf_eq : e.symm f =
        Polynomial.X ^ 3 + Polynomial.C (Polynomial.X ^ 3 - Polynomial.C θ : Polynomial K) := by
      apply e.injective
      simp [e, f, fermatAffPoly]
      ring
    have hp_eq : e.symm (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) p) =
        Polynomial.C p := by
      clear hp hpx hmem hdvd
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | monomial n a =>
        have hC : e.symm (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
          apply e.injective; simp [e]
        have hX0 : e.symm (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
          apply e.injective; simp [e]
        rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow, hC, hX0,
          ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rw [hf_eq, hp_eq] at hdvd
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hp)
    rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at hdeg_le
    omega
  have hF : TauCeti.IsFunctionField K F :=
    TauCeti.isFunctionField_of_aeval_eq_zero (irreducible_fermatAffPoly h3 hθ).ne_zero
      hx_tr hgen hf_zero
  have hex : IsIntegrallyClosedIn K F :=
    TauCeti.isIntegrallyClosedIn_of_isHomogeneous (K := AlgebraicClosure K)
      (isHomogeneous_fermatHomPoly θ) (nonsingular_fermatHomPoly h3 hθ) hx_tr hgen hhom_zero
  have hgenus : TauCeti.genus K F = 1 :=
    TauCeti.genus_eq_of_isHomogeneous (K := AlgebraicClosure K)
      (isHomogeneous_fermatHomPoly θ) (nonsingular_fermatHomPoly h3 hθ) hx_tr hgen hhom_zero
  refine ⟨R, F, inferInstance, hR_ded, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, x, y, hxy_eq, hhom_zero, hx_tr, hgen,
    hF, hex, hgenus, π, Ideal.Quotient.mk_surjective, ?_, rfl, rfl⟩
  ext q
  change Ideal.Quotient.mk (Ideal.span {f}) q = 0 ↔ q ∈ Ideal.span {f}
  exact Ideal.Quotient.eq_zero_iff_mem

end FunctionFieldModel

/-! ### 4. Finite rational places and affine points -/

section FinitePlaces

private lemma y_mem_integers_of_x_mem {K F : Type*} [Field K] [Field F] [Algebra K F]
    {θ : K} {x y : F} (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (P : TauCeti.Place K F) (hxP : x ∈ P.integers) : y ∈ P.integers := by
  have hy3_eq : y ^ 3 = algebraMap K F θ - x ^ 3 := eq_sub_of_add_eq' hxy
  have hy3_mem : y ^ 3 ∈ P.integers := by
    rw [hy3_eq]
    exact sub_mem (P.algebraMap_mem_integers θ) (pow_mem hxP 3)
  rw [TauCeti.Place.mem_integers_iff] at hy3_mem ⊢
  rw [map_pow] at hy3_mem
  by_contra! hgt
  exact not_lt_of_ge hy3_mem (one_lt_pow₀ hgt (by decide))

private lemma mem_integers_iff_forall_algebraMap_mem {K R F : Type*} [Field K]
    [CommRing R] [Algebra K R] [Field F] [Algebra K F] [Algebra R F] [IsScalarTower K R F]
    {θ : K} {x y : F} (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (π : MvPolynomial (Fin 2) K →ₐ[K] R) (hπ_surj : Function.Surjective π)
    (hπx : algebraMap R F (π (MvPolynomial.X 0)) = x)
    (hπy : algebraMap R F (π (MvPolynomial.X 1)) = y) (P : TauCeti.Place K F) :
    x ∈ P.integers ↔ ∀ r : R, algebraMap R F r ∈ P.integers := by
  refine ⟨fun hxP r ↦ ?_, fun hR ↦ hπx ▸ hR (π (MvPolynomial.X 0))⟩
  have hyP : y ∈ P.integers := y_mem_integers_of_x_mem hxy P hxP
  obtain ⟨p, rfl⟩ := hπ_surj r
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply K R F]
    exact P.algebraMap_mem_integers c
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, map_add]
    exact add_mem hp₁ hp₂
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · change algebraMap R F (π (MvPolynomial.X 0)) ∈ P.integers
      rwa [hπx]
    · change algebraMap R F (π (MvPolynomial.X 1)) ∈ P.integers
      rwa [hπy]

private noncomputable def evalAlgHomOfPoint {K R : Type*} [Field K]
    [CommRing R] [Algebra K R] {θ : K} (π : MvPolynomial (Fin 2) K →ₐ[K] R)
    (hπ_surj : Function.Surjective π) (hπ_ker : RingHom.ker π = Ideal.span {fermatAffPoly θ})
    (c d : K) (hcd : c ^ 3 + d ^ 3 = θ) : R →ₐ[K] K :=
  let ev : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval ![c, d]
  have hker_le : RingHom.ker π ≤ RingHom.ker ev := by
    rw [hπ_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp only [ev, fermatAffPoly, map_sub, map_add, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hcd, sub_self]
  (Ideal.Quotient.liftₐ (RingHom.ker π) ev fun _ ha ↦ RingHom.mem_ker.mp (hker_le ha)).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ_surj).symm.toAlgHom

private lemma evalAlgHomOfPoint_apply_X0 {K R : Type*} [Field K]
    [CommRing R] [Algebra K R] {θ : K} (π : MvPolynomial (Fin 2) K →ₐ[K] R)
    (hπ_surj : Function.Surjective π) (hπ_ker : RingHom.ker π = Ideal.span {fermatAffPoly θ})
    (c d : K) (hcd : c ^ 3 + d ^ 3 = θ) :
    evalAlgHomOfPoint π hπ_surj hπ_ker c d hcd (π (MvPolynomial.X 0)) = c := by
  unfold evalAlgHomOfPoint
  simp [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]

private lemma evalAlgHomOfPoint_apply_X1 {K R : Type*} [Field K]
    [CommRing R] [Algebra K R] {θ : K} (π : MvPolynomial (Fin 2) K →ₐ[K] R)
    (hπ_surj : Function.Surjective π) (hπ_ker : RingHom.ker π = Ideal.span {fermatAffPoly θ})
    (c d : K) (hcd : c ^ 3 + d ^ 3 = θ) :
    evalAlgHomOfPoint π hπ_surj hπ_ker c d hcd (π (MvPolynomial.X 1)) = d := by
  unfold evalAlgHomOfPoint
  simp [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]

private noncomputable def heightOneSpectrumOfPoint {K R F : Type*} [Field K]
    [CommRing R] [Algebra K R] [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] {θ : K} {x : F} (hx_tr : Transcendental K x)
    (π : MvPolynomial (Fin 2) K →ₐ[K] R) (hπ_surj : Function.Surjective π)
    (hπ_ker : RingHom.ker π = Ideal.span {fermatAffPoly θ})
    (hπx : algebraMap R F (π (MvPolynomial.X 0)) = x)
    (c d : K) (hcd : c ^ 3 + d ^ 3 = θ) : IsDedekindDomain.HeightOneSpectrum R :=
  let ψ := evalAlgHomOfPoint π hπ_surj hπ_ker c d hcd
  have hψ_surj : Function.Surjective ψ := fun a ↦ ⟨algebraMap K R a, AlgHom.commutes ψ a⟩
  let e := (Ideal.quotientKerAlgEquivOfSurjective hψ_surj).toRingEquiv
  have hmax : (RingHom.ker ψ).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine ⟨⟨e.symm 0, e.symm 1, e.symm.injective.ne zero_ne_one⟩,
      fun a b ↦ mul_comm a b, fun {a} ha ↦ ⟨e.symm (e a)⁻¹, e.injective ?_⟩⟩
    have hea : e a ≠ 0 := fun h0 ↦ ha (e.injective (by rw [h0, map_zero]))
    rw [map_mul, e.apply_symm_apply, mul_inv_cancel₀ hea, map_one]
  have hne_bot : RingHom.ker ψ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).mpr fun a ha ↦ by
      rwa [← RingHom.mem_ker, hbot, Submodule.mem_bot] at ha
    have hxeq : π (MvPolynomial.X 0) = algebraMap K R (ψ (π (MvPolynomial.X 0))) :=
      hinj (by rw [AlgHom.commutes]; rfl)
    have hx_alg : x = algebraMap K F (ψ (π (MvPolynomial.X 0))) := by
      rw [← hπx, congrArg (algebraMap R F) hxeq, ← IsScalarTower.algebraMap_apply K R F]
    exact hx_tr (hx_alg ▸ isAlgebraic_algebraMap _)
  ⟨RingHom.ker ψ, hmax.isPrime, hne_bot⟩

private lemma point_of_place_mem_fermat {K F : Type*} [Field K] [Field F] [Algebra K F]
    {θ : K} {x y : F} (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (P : TauCeti.Place K F) (hdeg : P.degree = 1) (hxP : x ∈ P.integers) :
    let eK := P.residueFieldEquivOfDegreeEqOne hdeg
    let hyP : y ∈ P.integers := y_mem_integers_of_x_mem hxy P hxP
    (eK.symm (IsLocalRing.residue P.integers ⟨x, hxP⟩)) ^ 3 +
      (eK.symm (IsLocalRing.residue P.integers ⟨y, hyP⟩)) ^ 3 = θ := by
  dsimp only
  let eK := P.residueFieldEquivOfDegreeEqOne hdeg
  have hyP : y ∈ P.integers := y_mem_integers_of_x_mem hxy P hxP
  apply (algebraMap K P.ResidueField).injective
  have hc_eq : algebraMap K P.ResidueField (eK.symm (IsLocalRing.residue P.integers ⟨x, hxP⟩)) =
      IsLocalRing.residue P.integers ⟨x, hxP⟩ :=
    (AlgEquiv.commutes eK _).symm.trans (eK.apply_symm_apply _)
  have hd_eq : algebraMap K P.ResidueField (eK.symm (IsLocalRing.residue P.integers ⟨y, hyP⟩)) =
      IsLocalRing.residue P.integers ⟨y, hyP⟩ :=
    (AlgEquiv.commutes eK _).symm.trans (eK.apply_symm_apply _)
  rw [map_add, map_pow, map_pow, hc_eq, hd_eq, ← map_pow, ← map_pow, ← map_add]
  have hsub : (⟨x, hxP⟩ : P.integers) ^ 3 + ⟨y, hyP⟩ ^ 3 = algebraMap K P.integers θ := by
    ext; simp [hxy, TauCeti.Place.coe_algebraMap_constants]
  rw [hsub, TauCeti.Place.algebraMap_residueField]

private noncomputable def placeOfPoint {K R F : Type*} [Field K]
    [CommRing R] [IsDedekindDomain R] [Algebra K R] [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F] {θ : K} {x : F} (hx_tr : Transcendental K x)
    (π : MvPolynomial (Fin 2) K →ₐ[K] R) (hπ_surj : Function.Surjective π)
    (hπ_ker : RingHom.ker π = Ideal.span {fermatAffPoly θ})
    (hπx : algebraMap R F (π (MvPolynomial.X 0)) = x)
    (c d : K) (hcd : c ^ 3 + d ^ 3 = θ) :
    {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1} := by
  let 𝔭 := heightOneSpectrumOfPoint hx_tr π hπ_surj hπ_ker hπx c d hcd
  let ψ := evalAlgHomOfPoint π hπ_surj hπ_ker c d hcd
  have hψ_surj : Function.Surjective ψ := fun a ↦ ⟨algebraMap K R a, AlgHom.commutes ψ a⟩
  let P := TauCeti.Place.ofPrime K F 𝔭
  have hR : ∀ r : R, algebraMap R F r ∈ P.integers :=
    TauCeti.Place.algebraMap_mem_integers_ofPrime K F 𝔭
  have hdeg : P.degree = 1 := by
    rw [P.degree_eq_finrank_quotient_center hR, TauCeti.Place.center_ofPrime K F 𝔭]
    change Module.finrank K (R ⧸ RingHom.ker ψ) = 1
    rw [(Ideal.quotientKerAlgEquivOfSurjective hψ_surj).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  exact ⟨⟨P, hπx ▸ hR (π (MvPolynomial.X 0))⟩, hdeg⟩

private noncomputable def finiteDegreeOnePlaceEquiv {K R F : Type*} [Field K]
    [CommRing R] [IsDedekindDomain R] [Algebra K R] [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F] {θ : K} {x y : F}
    (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ) (hx_tr : Transcendental K x)
    (π : MvPolynomial (Fin 2) K →ₐ[K] R) (hπ_surj : Function.Surjective π)
    (hπ_ker : RingHom.ker π = Ideal.span {fermatAffPoly θ})
    (hπx : algebraMap R F (π (MvPolynomial.X 0)) = x)
    (hπy : algebraMap R F (π (MvPolynomial.X 1)) = y) :
    {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1} ≃
      {p : K × K // p.1 ^ 3 + p.2 ^ 3 = θ} where
  toFun P :=
    let eK := P.1.1.residueFieldEquivOfDegreeEqOne P.2
    let hyP : y ∈ P.1.1.integers := y_mem_integers_of_x_mem hxy P.1.1 P.1.2
    ⟨(eK.symm (IsLocalRing.residue P.1.1.integers ⟨x, P.1.2⟩),
      eK.symm (IsLocalRing.residue P.1.1.integers ⟨y, hyP⟩)),
      point_of_place_mem_fermat hxy P.1.1 P.2 P.1.2⟩
  invFun p := placeOfPoint hx_tr π hπ_surj hπ_ker hπx p.1.1 p.1.2 p.2
  left_inv P := by
    apply Subtype.ext; apply Subtype.ext
    have hR : ∀ r : R, algebraMap R F r ∈ P.1.1.integers :=
      (mem_integers_iff_forall_algebraMap_mem hxy π hπ_surj hπx hπy P.1.1).mp P.1.2
    let eK := P.1.1.residueFieldEquivOfDegreeEqOne P.2
    have hyP : y ∈ P.1.1.integers := y_mem_integers_of_x_mem hxy P.1.1 P.1.2
    let c := eK.symm (IsLocalRing.residue P.1.1.integers ⟨x, P.1.2⟩)
    let d := eK.symm (IsLocalRing.residue P.1.1.integers ⟨y, hyP⟩)
    have hcd : c ^ 3 + d ^ 3 = θ := point_of_place_mem_fermat hxy P.1.1 P.2 P.1.2
    let ψ₁ := evalAlgHomOfPoint π hπ_surj hπ_ker c d hcd
    let ψ₂ : R →ₐ[K] K := eK.symm.toAlgHom.comp (P.1.1.residueHom hR)
    have hψ₂_x : ψ₂ (π (MvPolynomial.X 0)) = c := by
      have hsub : (⟨algebraMap R F (π (MvPolynomial.X 0)), hR (π (MvPolynomial.X 0))⟩ :
          P.1.1.integers) = ⟨x, P.1.2⟩ := Subtype.ext hπx
      simp [ψ₂, c, TauCeti.Place.residueHom_apply, hsub]
    have hψ₂_y : ψ₂ (π (MvPolynomial.X 1)) = d := by
      have hsub : (⟨algebraMap R F (π (MvPolynomial.X 1)), hR (π (MvPolynomial.X 1))⟩ :
          P.1.1.integers) = ⟨y, hyP⟩ := Subtype.ext hπy
      simp [ψ₂, d, TauCeti.Place.residueHom_apply, hsub]
    have hψ_eq : ψ₁ = ψ₂ := by
      ext r; obtain ⟨q, rfl⟩ := hπ_surj r
      have hcomp : ψ₁.comp π = ψ₂.comp π := by
        apply MvPolynomial.algHom_ext; intro i
        fin_cases i <;> simp [ψ₁, evalAlgHomOfPoint_apply_X0, evalAlgHomOfPoint_apply_X1,
          hψ₂_x, hψ₂_y]
      exact DFunLike.congr_fun hcomp q
    have hker_eq : RingHom.ker ψ₁ = (P.1.1.center hR).asIdeal := by
      rw [hψ_eq, ← P.1.1.ker_residueRingHom hR]
      ext r
      simp only [ψ₂, RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply,
        AlgEquiv.coe_toAlgHom, map_eq_zero]
      rw [TauCeti.Place.residueHom_apply, TauCeti.Place.residueRingHom_apply]
    have hspec_eq : heightOneSpectrumOfPoint hx_tr π hπ_surj hπ_ker hπx c d hcd =
        P.1.1.center hR := IsDedekindDomain.HeightOneSpectrum.ext hker_eq
    change TauCeti.Place.ofPrime K F (heightOneSpectrumOfPoint hx_tr π hπ_surj hπ_ker hπx c d hcd) =
      P.1.1
    rw [hspec_eq, TauCeti.Place.ofPrime_center]
  right_inv p := by
    let 𝔭 := heightOneSpectrumOfPoint hx_tr π hπ_surj hπ_ker hπx p.1.1 p.1.2 p.2
    let ψ := evalAlgHomOfPoint π hπ_surj hπ_ker p.1.1 p.1.2 p.2
    let P := TauCeti.Place.ofPrime K F 𝔭
    have hR : ∀ r : R, algebraMap R F r ∈ P.integers :=
      TauCeti.Place.algebraMap_mem_integers_ofPrime K F 𝔭
    have hdeg : P.degree = 1 := (placeOfPoint hx_tr π hπ_surj hπ_ker hπx p.1.1 p.1.2 p.2).2
    have hres_of_val : ∀ (q : MvPolynomial (Fin 2) K) (a : K),
        ψ (π q) = a → P.residueRingHom hR (π q) = algebraMap K P.ResidueField a := by
      intro q a hqa
      have hmem : π q - algebraMap K R a ∈ RingHom.ker ψ := by
        rw [RingHom.mem_ker]; change ψ (π q - algebraMap K R a) = 0
        rw [map_sub, AlgHom.commutes, hqa]; exact sub_self a
      have h0 : P.residueRingHom hR (π q - algebraMap K R a) = 0 := by
        rw [← RingHom.mem_ker, P.ker_residueRingHom hR, TauCeti.Place.center_ofPrime K F 𝔭]
        exact hmem
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, TauCeti.Place.residueRingHom_apply]
      have hsub_eq : (⟨algebraMap R F (algebraMap K R a), hR (algebraMap K R a)⟩ : P.integers) =
          algebraMap K P.integers a := by
        ext
        change algebraMap R F (algebraMap K R a) = ((algebraMap K P.integers a : P.integers) : F)
        rw [TauCeti.Place.coe_algebraMap_constants, IsScalarTower.algebraMap_apply K R F]
      rw [hsub_eq, TauCeti.Place.algebraMap_residueField]
    apply Subtype.ext; ext
    · have h0 := hres_of_val (MvPolynomial.X 0) p.1.1
        (evalAlgHomOfPoint_apply_X0 π hπ_surj hπ_ker p.1.1 p.1.2 p.2)
      have hsub : (⟨algebraMap R F (π (MvPolynomial.X 0)), hR (π (MvPolynomial.X 0))⟩ :
          P.integers) = ⟨x, hπx ▸ hR (π (MvPolynomial.X 0))⟩ := Subtype.ext hπx
      have hres_x : IsLocalRing.residue P.integers ⟨x, hπx ▸ hR (π (MvPolynomial.X 0))⟩ =
          algebraMap K P.ResidueField p.1.1 := by
        rw [← hsub, ← TauCeti.Place.residueRingHom_apply, h0]
      change (P.residueFieldEquivOfDegreeEqOne hdeg).symm
        (IsLocalRing.residue P.integers ⟨x, _⟩) = p.1.1
      rw [hres_x, ← AlgEquiv.commutes (P.residueFieldEquivOfDegreeEqOne hdeg) p.1.1]
      exact (P.residueFieldEquivOfDegreeEqOne hdeg).symm_apply_apply p.1.1
    · have h1 := hres_of_val (MvPolynomial.X 1) p.1.2
        (evalAlgHomOfPoint_apply_X1 π hπ_surj hπ_ker p.1.1 p.1.2 p.2)
      have hsub : (⟨algebraMap R F (π (MvPolynomial.X 1)), hR (π (MvPolynomial.X 1))⟩ :
          P.integers) =
          ⟨y, y_mem_integers_of_x_mem hxy P (hπx ▸ hR (π (MvPolynomial.X 0)))⟩ :=
        Subtype.ext hπy
      have hres_y : IsLocalRing.residue P.integers
          ⟨y, y_mem_integers_of_x_mem hxy P (hπx ▸ hR (π (MvPolynomial.X 0)))⟩ =
          algebraMap K P.ResidueField p.1.2 := by
        rw [← hsub, ← TauCeti.Place.residueRingHom_apply, h1]
      change (P.residueFieldEquivOfDegreeEqOne hdeg).symm
        (IsLocalRing.residue P.integers ⟨y, _⟩) = p.1.2
      rw [hres_y, ← AlgEquiv.commutes (P.residueFieldEquivOfDegreeEqOne hdeg) p.1.2]
      exact (P.residueFieldEquivOfDegreeEqOne hdeg).symm_apply_apply p.1.2

end FinitePlaces

/-! ### 5. Places at infinity, rational place count, and pole divisors -/

section InfinityPlaces

private lemma y_ne_zero_of_fermat {K F : Type*} [Field K] [Field F] [Algebra K F]
    {θ : K} {x y : F} (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (hx_tr : Transcendental K x) : y ≠ 0 := by
  intro hy
  apply hx_tr
  refine ⟨Polynomial.X ^ 3 - Polynomial.C θ,
    (Polynomial.monic_X_pow_sub_C θ (by decide)).ne_zero, ?_⟩
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← hxy, hy,
    zero_pow (by decide), add_zero, sub_self]

private lemma mem_integers_x_iff_mem_integers_y {K F : Type*} [Field K] [Field F]
    [Algebra K F] {θ : K} {x y : F} (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (P : TauCeti.Place K F) : x ∈ P.integers ↔ y ∈ P.integers :=
  ⟨y_mem_integers_of_x_mem hxy P, y_mem_integers_of_x_mem (add_comm (x ^ 3) (y ^ 3) ▸ hxy) P⟩

private lemma ratio_transcendental {K F : Type*} [Field K] [Field F] [Algebra K F]
    {θ : K} (hθ : θ ≠ 0) {x y : F} (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (hx_tr : Transcendental K x) : Transcendental K (x / y) := by
  have hy0 : y ≠ 0 := y_ne_zero_of_fermat hxy hx_tr
  intro hxy_alg
  have hr : (x / y) ^ 3 + 1 = algebraMap K F θ / y ^ 3 := by
    field_simp [hy0]
    exact hxy
  have hcoeff_ne : (x / y) ^ 3 + 1 ≠ 0 := by
    rw [hr]
    exact div_ne_zero ((map_ne_zero _).mpr hθ) (pow_ne_zero 3 hy0)
  have hmul : y ^ 3 * ((x / y) ^ 3 + 1) = algebraMap K F θ := by
    rw [hr, mul_div_cancel₀ _ (pow_ne_zero 3 hy0)]
  have hy3_eq : y ^ 3 = algebraMap K F θ * ((x / y) ^ 3 + 1)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hcoeff_ne).mpr hmul
  have hxy_mem : x / y ∈ algebraicClosure K F := mem_algebraicClosure_iff.mpr hxy_alg
  have hy3_mem : y ^ 3 ∈ algebraicClosure K F := by
    rw [hy3_eq]
    exact mul_mem (algebraMap_mem _ θ) (inv_mem (add_mem (pow_mem hxy_mem 3) (one_mem _)))
  have hy_mem : y ∈ algebraicClosure K F := by
    have hy_alg_AC : IsAlgebraic (algebraicClosure K F) y :=
      ⟨Polynomial.X ^ 3 - Polynomial.C ⟨y ^ 3, hy3_mem⟩,
        Polynomial.X_pow_sub_C_ne_zero (by decide) _, by
        simp [Polynomial.aeval_def, sub_self]⟩
    rw [mem_algebraicClosure_iff]
    exact (Algebra.IsAlgebraic.isAlgebraic_iff (R := K) (S := algebraicClosure K F)).mpr hy_alg_AC
  have hx_mem : x ∈ algebraicClosure K F := by
    rw [show x = (x / y) * y from (div_mul_cancel₀ x hy0).symm]
    exact mul_mem hxy_mem hy_mem
  exact hx_tr (mem_algebraicClosure_iff.mp hx_mem)

private lemma ratio_sub_transcendental {K F : Type*} [Field K] [Field F] [Algebra K F]
    {θ : K} (hθ : θ ≠ 0) {x y : F} (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (hx_tr : Transcendental K x) (c : K) :
    Transcendental K (x / y - algebraMap K F c) := by
  intro hsub
  apply ratio_transcendental hθ hxy hx_tr
  have h1 : x / y - algebraMap K F c ∈ algebraicClosure K F := mem_algebraicClosure_iff.mpr hsub
  have h2 : x / y ∈ algebraicClosure K F := by
    simpa [sub_add_cancel] using add_mem h1 (algebraMap_mem (algebraicClosure K F) c)
  exact mem_algebraicClosure_iff.mp h2

private lemma prod_ratio_sub_negCubeRoots_eq {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ω : K} (hω_ne : ω ≠ 1) (hω3 : ω ^ 3 = 1) {θ : K} {x y : F}
    (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ) (hy0 : y ≠ 0) :
    (∏ i : Fin 3, (x / y - algebraMap K F (negCubeRoots ω i))) =
      algebraMap K F θ / y ^ 3 := by
  rw [prod_sub_negCubeRoots_eq hω_ne hω3 (x / y)]
  field_simp [hy0]
  exact hxy

private lemma ord_sub_eq_min_of_notMem_integers {K F : Type*} [Field K] [Field F] [Algebra K F]
    {P : TauCeti.Place K F} {z : F} (hz : z ∉ P.integers) (c : K) :
    P.ord (z - algebraMap K F c) = P.ord z := by
  have hlt : P.ord z < 0 := lt_of_not_ge fun h ↦ hz (P.mem_integers_iff_ord_nonneg.mpr h)
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hz0 : z ≠ 0 := by rintro rfl; exact hz P.integers.zero_mem
    have hneg := P.ord_neg (algebraMap K F c)
    have hne : P.ord z ≠ P.ord (-algebraMap K F c) := by rw [hneg, P.ord_algebraMap]; omega
    rw [sub_eq_add_neg, P.ord_add_eq_min_of_ord_ne hz0
      (neg_ne_zero.mpr ((map_ne_zero _).mpr hc)) hne, hneg, P.ord_algebraMap]
    omega

private lemma poles_x_eq_poles_y {K F : Type*} [Field K] [Field F] [Algebra K F]
    (hF : TauCeti.IsFunctionField K F) {θ : K} (hθ : θ ≠ 0) {xu yu : Fˣ}
    (hxy : (xu : F) ^ 3 + (yu : F) ^ 3 = algebraMap K F θ) :
    TauCeti.Divisor.poles hF xu = TauCeti.Divisor.poles hF yu := by
  ext P
  rw [TauCeti.Divisor.coeff_poles, TauCeti.Divisor.coeff_poles]
  have h1 : (xu : F) ∈ P.integers ↔ (yu : F) ∈ P.integers :=
    mem_integers_x_iff_mem_integers_y hxy P
  rw [P.mem_integers_iff_ord_nonneg, P.mem_integers_iff_ord_nonneg] at h1
  rcases lt_or_ge (P.ord (xu : F)) 0 with hxn | hxp
  · have hyn : P.ord (yu : F) < 0 := by omega
    have h3 : ((yu : F) ^ 3 : F) = algebraMap K F θ + -((xu : F) ^ 3) := by
      rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq' hxy
    have hord_ne : P.ord (algebraMap K F θ) ≠ P.ord (-((xu : F) ^ 3)) := by
      rw [P.ord_neg, P.ord_pow, P.ord_algebraMap]; omega
    have hy3_ord : P.ord ((yu : F) ^ 3) = 3 * P.ord (yu : F) := by simp
    have hx3_ord : P.ord (-((xu : F) ^ 3)) = 3 * P.ord (xu : F) := by
      rw [P.ord_neg]; simp
    have hord_eq : 3 * P.ord (yu : F) = 3 * P.ord (xu : F) := by
      rw [← hy3_ord, h3, P.ord_add_eq_min_of_ord_ne ((map_ne_zero _).mpr hθ)
        (neg_ne_zero.mpr (pow_ne_zero 3 xu.ne_zero)) hord_ne, hx3_ord, P.ord_algebraMap]
      omega
    have hxy_ord : P.ord (xu : F) = P.ord (yu : F) := by omega
    rw [hxy_ord]
  · have hyp : 0 ≤ P.ord (yu : F) := by omega
    rw [max_eq_right (by omega : -P.ord (xu : F) ≤ 0),
      max_eq_right (by omega : -P.ord (yu : F) ≤ 0)]

private lemma degree_poles_x_eq_three {K F : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    [Field F] [Algebra K F] (hF : TauCeti.IsFunctionField K F) {θ : K} (hθ : θ ≠ 0)
    {xu yu : Fˣ} (hxy : (xu : F) ^ 3 + (yu : F) ^ 3 = algebraMap K F θ)
    (hx_tr : Transcendental K (xu : F)) (hgen : K⟮(xu : F), (yu : F)⟯ = ⊤)
    (hhom : MvPolynomial.aeval ![(xu : F), (yu : F), 1] (fermatHomPoly θ) = 0) :
    TauCeti.Divisor.degree (TauCeti.Divisor.poles hF xu) = 3 := by
  have hsup := poles_x_eq_poles_y hF hθ hxy
  have hdeg_sup := TauCeti.degree_sup_poles_of_isHomogeneous (K := AlgebraicClosure K)
    hF (isHomogeneous_fermatHomPoly θ) (nonsingular_fermatHomPoly h3 hθ) hx_tr hgen hhom
  rwa [← hsup, sup_idem] at hdeg_sup

private lemma exists_infinity_places_data {K F : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    [Field F] [Algebra K F] (hF : TauCeti.IsFunctionField K F)
    {ω : K} (hω_ne : ω ≠ 1) (hω3 : ω ^ 3 = 1) {θ : K} (hθ : θ ≠ 0)
    {x y : F} (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (hx_tr : Transcendental K x) (hgen : K⟮x, y⟯ = ⊤)
    (hhom : MvPolynomial.aeval ![x, y, 1] (fermatHomPoly θ) = 0) :
    ∃ Pinf : Fin 3 → TauCeti.Place K F,
      Function.Injective Pinf ∧
      (∀ i, (Pinf i).degree = 1) ∧
      (∀ i, (Pinf i).ord x = -1) ∧
      (∀ i, (Pinf i).ord y = -1) ∧
      (∀ i, (Pinf i).ord (x / y - algebraMap K F (negCubeRoots ω i)) = 3) ∧
      (∀ i j, j ≠ i →
        (Pinf j).ord (x / y - algebraMap K F (negCubeRoots ω i)) = 0) ∧
      (∀ P : TauCeti.Place K F, x ∉ P.integers ↔ P ∈ Set.range Pinf) := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; exact hx_tr isAlgebraic_zero
  have hy0 : y ≠ 0 := y_ne_zero_of_fermat hxy hx_tr
  let xu : Fˣ := Units.mk0 x hx0
  let yu : Fˣ := Units.mk0 y hy0
  have hxu : (xu : F) = x := rfl
  have hyu : (yu : F) = y := rfl
  have hsup : TauCeti.Divisor.poles hF xu = TauCeti.Divisor.poles hF yu :=
    poles_x_eq_poles_y hF hθ (xu := xu) (yu := yu) (by simpa only [hxu, hyu] using hxy)
  have hdeg_x : TauCeti.Divisor.degree (TauCeti.Divisor.poles hF xu) = 3 :=
    degree_poles_x_eq_three h3 hF hθ (xu := xu) (yu := yu) (by simpa only [hxu, hyu] using hxy)
      (by simpa only [hxu] using hx_tr) (by simpa only [hxu, hyu] using hgen)
      (by simpa only [hxu, hyu] using hhom)
  have hchoice : ∀ i : Fin 3, ∃ P : TauCeti.Place K F,
      0 < P.ord (x / y - algebraMap K F (negCubeRoots ω i)) :=
    fun i ↦ TauCeti.Place.exists_ord_pos hF
      (ratio_sub_transcendental hθ hxy hx_tr (negCubeRoots ω i))
  choose Pinf hPinf_pos using hchoice
  have hPinf_ord_y_neg : ∀ i : Fin 3, (Pinf i).ord y < 0 := by
    intro i
    have hne : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        x / y - algebraMap K F (negCubeRoots ω j) ≠ 0 := fun j _ h0 ↦
      ratio_sub_transcendental hθ hxy hx_tr _ (h0 ▸ isAlgebraic_zero)
    have hprod_pos : 0 < (Pinf i).ord (∏ j : Fin 3,
        (x / y - algebraMap K F (negCubeRoots ω j))) := by
      rw [(Pinf i).ord_prod Finset.univ hne]
      refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, hPinf_pos i⟩
      rcases eq_or_ne j i with rfl | hij
      · exact (hPinf_pos j).le
      · by_contra! hneg
        have hnot : x / y - algebraMap K F (negCubeRoots ω j) ∉ (Pinf i).integers :=
          (Pinf i).mem_integers_iff_ord_nonneg.not.mpr (by omega)
        have hxy_not : x / y ∉ (Pinf i).integers := fun hm ↦
          hnot (sub_mem hm ((Pinf i).algebraMap_mem_integers _))
        have hord_i := ord_sub_eq_min_of_notMem_integers hxy_not (negCubeRoots ω i)
        have hord_i_pos := hPinf_pos i
        have hord_lt := (Pinf i).mem_integers_iff_ord_nonneg.not.mp hxy_not
        omega
    rw [prod_ratio_sub_negCubeRoots_eq hω_ne hω3 hxy hy0,
      (Pinf i).ord_div ((map_ne_zero _).mpr hθ) (pow_ne_zero 3 hy0),
      (Pinf i).ord_algebraMap, (Pinf i).ord_pow, zero_sub] at hprod_pos
    omega
  have hPinf_ord_x_neg : ∀ i : Fin 3, (Pinf i).ord x < 0 := by
    intro i
    have h1 := mem_integers_x_iff_mem_integers_y hxy (Pinf i)
    rw [(Pinf i).mem_integers_iff_ord_nonneg, (Pinf i).mem_integers_iff_ord_nonneg] at h1
    have hy_neg := hPinf_ord_y_neg i
    omega
  have hPinf_inj : Function.Injective Pinf := by
    intro i₁ i₂ heq
    have h1 : (Pinf i₁).valuation (x / y - algebraMap K F (negCubeRoots ω i₁)) < 1 :=
      ((Pinf i₁).valuation_lt_one_iff_ord_pos (fun h0 ↦
        (ratio_sub_transcendental hθ hxy hx_tr _) (h0 ▸ isAlgebraic_zero))).mpr (hPinf_pos i₁)
    have h2 : (Pinf i₁).valuation (x / y - algebraMap K F (negCubeRoots ω i₂)) < 1 := by
      rw [heq]
      exact ((Pinf i₂).valuation_lt_one_iff_ord_pos (fun h0 ↦
        (ratio_sub_transcendental hθ hxy hx_tr _) (h0 ▸ isAlgebraic_zero))).mpr (hPinf_pos i₂)
    exact negCubeRoots_injective hω_ne hω3 ((Pinf i₁).eq_of_valuation_sub_lt_one h1 h2)
  let Dsum : TauCeti.Divisor K F :=
    ∑ i : Fin 3, TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (Pinf i)
  have hDsum_eq_sum : Dsum = ∑ P ∈ Finset.univ.image Pinf,
      TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P :=
    (Finset.sum_image (fun a _ b _ hab ↦ hPinf_inj hab)).symm
  have hDsum_le : Dsum ≤ TauCeti.Divisor.poles hF xu := by
    rw [hDsum_eq_sum, TauCeti.AlgebraicGeometry.WeilDivisor.le_iff]
    intro P
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sum_ofPoint]
    split_ifs with hP
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      rw [TauCeti.Divisor.coeff_poles, hxu]
      have := hPinf_ord_x_neg i
      omega
    · exact TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nonneg
        (TauCeti.Divisor.poles_nonneg hF xu) P
  have hdeg_Dsum : TauCeti.Divisor.degree Dsum = 3 := by
    have hle : TauCeti.Divisor.degree Dsum ≤ 3 :=
      (TauCeti.Divisor.degree_le_of_le hDsum_le).trans_eq hdeg_x
    have hge : 3 ≤ TauCeti.Divisor.degree Dsum := by
      calc (3 : ℤ) = ∑ _i : Fin 3, (1 : ℤ) := by simp
        _ ≤ ∑ i : Fin 3, ((Pinf i).degree : ℤ) := Finset.sum_le_sum fun i _ ↦ by
            exact_mod_cast TauCeti.Place.one_le_degree_of_isFunctionField (P := Pinf i) hF
        _ = TauCeti.Divisor.degree Dsum := by
            simp only [Dsum, map_sum, TauCeti.Divisor.degree_ofPoint]
    omega
  have hDsum_eq : Dsum = TauCeti.Divisor.poles hF xu :=
    TauCeti.Divisor.eq_of_le_of_degree_eq hF hDsum_le (hdeg_Dsum.trans hdeg_x.symm)
  have hPinf_deg : ∀ i, (Pinf i).degree = 1 := by
    intro i
    have hge1 : ∀ j : Fin 3, (1 : ℤ) ≤ ((Pinf j).degree : ℤ) := fun j ↦ by
      exact_mod_cast TauCeti.Place.one_le_degree_of_isFunctionField (P := Pinf j) hF
    have hsum_eq : ∑ j : Fin 3, ((Pinf j).degree : ℤ) = 3 := by
      simpa [Dsum, map_sum, TauCeti.Divisor.degree_ofPoint] using hdeg_Dsum
    have hrest : 2 ≤ ∑ j ∈ Finset.univ.erase i, ((Pinf j).degree : ℤ) := by
      calc (2 : ℤ) = ∑ _j ∈ Finset.univ.erase i, (1 : ℤ) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        _ ≤ ∑ j ∈ Finset.univ.erase i, ((Pinf j).degree : ℤ) :=
            Finset.sum_le_sum fun j _ ↦ hge1 j
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 3 ↦ ((Pinf j).degree : ℤ))
      (Finset.mem_univ i)
    have h1 := hge1 i
    omega
  have hPinf_ord_x : ∀ i, (Pinf i).ord x = -1 := by
    intro i
    have hc := congrArg (fun D ↦ D.coeff (Pinf i)) (hDsum_eq_sum.symm.trans hDsum_eq)
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sum_ofPoint] at hc
    simp only [Finset.mem_image_of_mem Pinf (Finset.mem_univ i), ↓reduceIte,
      TauCeti.Divisor.coeff_poles, hxu] at hc
    have := hPinf_ord_x_neg i
    omega
  have hPinf_ord_y : ∀ i, (Pinf i).ord y = -1 := by
    intro i
    have hc := congrArg (fun D ↦ D.coeff (Pinf i))
      (hDsum_eq_sum.symm.trans (hDsum_eq.trans hsup))
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sum_ofPoint] at hc
    simp only [Finset.mem_image_of_mem Pinf (Finset.mem_univ i), ↓reduceIte,
      TauCeti.Divisor.coeff_poles, hyu] at hc
    have := hPinf_ord_y_neg i
    omega
  have hPinf_ord_diff_ne : ∀ i j, j ≠ i →
      (Pinf j).ord (x / y - algebraMap K F (negCubeRoots ω i)) = 0 := by
    intro i j hji
    have h0_j : 0 ≤ (Pinf j).ord (x / y) := by
      rw [(Pinf j).ord_div hx0 hy0, hPinf_ord_x j, hPinf_ord_y j, sub_self]
    have hmem_sub : x / y - algebraMap K F (negCubeRoots ω i) ∈ (Pinf j).integers :=
      sub_mem ((Pinf j).mem_integers_iff_ord_nonneg.mpr h0_j) ((Pinf j).algebraMap_mem_integers _)
    have hord_le : (Pinf j).ord (x / y - algebraMap K F (negCubeRoots ω i)) ≤ 0 := by
      by_contra! hpos
      have hj_lt : (Pinf j).valuation (x / y - algebraMap K F (negCubeRoots ω j)) < 1 :=
        ((Pinf j).valuation_lt_one_iff_ord_pos (fun h0 ↦
          (ratio_sub_transcendental hθ hxy hx_tr _) (h0 ▸ isAlgebraic_zero))).mpr (hPinf_pos j)
      have hi_lt : (Pinf j).valuation (x / y - algebraMap K F (negCubeRoots ω i)) < 1 :=
        ((Pinf j).valuation_lt_one_iff_ord_pos (fun h0 ↦
          (ratio_sub_transcendental hθ hxy hx_tr _) (h0 ▸ isAlgebraic_zero))).mpr hpos
      exact hji (negCubeRoots_injective hω_ne hω3 ((Pinf j).eq_of_valuation_sub_lt_one hj_lt hi_lt))
    have hord_ge : 0 ≤ (Pinf j).ord (x / y - algebraMap K F (negCubeRoots ω i)) :=
      (Pinf j).mem_integers_iff_ord_nonneg.mp hmem_sub
    omega
  have hPinf_ord_diff_eq : ∀ i,
      (Pinf i).ord (x / y - algebraMap K F (negCubeRoots ω i)) = 3 := by
    intro i
    have hne : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        x / y - algebraMap K F (negCubeRoots ω j) ≠ 0 := fun j _ h0 ↦
      ratio_sub_transcendental hθ hxy hx_tr _ (h0 ▸ isAlgebraic_zero)
    have hprod := congrArg (Pinf i).ord (prod_ratio_sub_negCubeRoots_eq hω_ne hω3 hxy hy0)
    rw [(Pinf i).ord_prod Finset.univ hne,
      (Pinf i).ord_div ((map_ne_zero _).mpr hθ) (pow_ne_zero 3 hy0),
      (Pinf i).ord_algebraMap, (Pinf i).ord_pow, hPinf_ord_y i,
      Finset.sum_eq_single i (fun j _ hij ↦ hPinf_ord_diff_ne j i hij.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hprod
    omega
  have hrange : ∀ P : TauCeti.Place K F, x ∉ P.integers ↔ P ∈ Set.range Pinf := by
    intro P
    rw [← hxu, ← TauCeti.Divisor.coeff_poles_eq_zero_iff hF xu P, ← hDsum_eq, hDsum_eq_sum,
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff_sum_ofPoint]
    by_cases h : P ∈ Finset.univ.image Pinf
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot)]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ one_ne_zero⟩
    · rw [ite_eq_right_iff.mpr (fun hmem ↦ absurd hmem h)]
      exact ⟨fun h0 ↦ absurd rfl h0, fun ⟨i, hi⟩ _ ↦
        h (hi ▸ Finset.mem_image_of_mem Pinf (Finset.mem_univ i))⟩
  refine ⟨Pinf, hPinf_inj, hPinf_deg, hPinf_ord_x, hPinf_ord_y, hPinf_ord_diff_eq,
    hPinf_ord_diff_ne, hrange⟩

end InfinityPlaces

/-! ### 6. Main Hasse–Weil and Bombieri–Weil theorems and sharpness witness -/

section MainTheorems

private lemma finiteDegreeOnePlaceEquiv_residue {K R F : Type*} [Field K]
    [CommRing R] [IsDedekindDomain R] [Algebra K R] [Field F] [Algebra K F] [Algebra R F]
    [IsScalarTower K R F] [IsFractionRing R F] {θ : K} {x y : F}
    (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ) (hx_tr : Transcendental K x)
    (π : MvPolynomial (Fin 2) K →ₐ[K] R) (hπ_surj : Function.Surjective π)
    (hπ_ker : RingHom.ker π = Ideal.span {fermatAffPoly θ})
    (hπx : algebraMap R F (π (MvPolynomial.X 0)) = x)
    (hπy : algebraMap R F (π (MvPolynomial.X 1)) = y)
    (P : {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1}) :
    let eFin := finiteDegreeOnePlaceEquiv hxy hx_tr π hπ_surj hπ_ker hπx hπy
    let hyP : y ∈ P.1.1.integers := y_mem_integers_of_x_mem hxy P.1.1 P.1.2
    IsLocalRing.residue P.1.1.integers ⟨x, P.1.2⟩ =
        algebraMap K P.1.1.ResidueField (eFin P).1.1 ∧
      IsLocalRing.residue P.1.1.integers ⟨y, hyP⟩ =
        algebraMap K P.1.1.ResidueField (eFin P).1.2 := by
  dsimp only [finiteDegreeOnePlaceEquiv, Equiv.coe_fn_mk]
  exact ⟨((AlgEquiv.commutes (P.1.1.residueFieldEquivOfDegreeEqOne P.2) _).symm.trans
      ((P.1.1.residueFieldEquivOfDegreeEqOne P.2).apply_symm_apply _)).symm,
    ((AlgEquiv.commutes (P.1.1.residueFieldEquivOfDegreeEqOne P.2) _).symm.trans
      ((P.1.1.residueFieldEquivOfDegreeEqOne P.2).apply_symm_apply _)).symm⟩

private lemma placeFieldTraceEval_linearComb {K F : Type*} [Field K] [Field F] [Algebra K F]
    {P : TauCeti.Place K F} (hdeg : P.degree = 1) {x y : F}
    (hx : x ∈ P.integers) (hy : y ∈ P.integers) {c d : K}
    (hc : IsLocalRing.residue P.integers ⟨x, hx⟩ = algebraMap K P.ResidueField c)
    (hd : IsLocalRing.residue P.integers ⟨y, hy⟩ = algebraMap K P.ResidueField d) (u v : K) :
    ExponentialSum.placeFieldTraceEval P (algebraMap K F u * x + algebraMap K F v * y) =
      u * c + v * d := by
  have hmem : algebraMap K F u * x + algebraMap K F v * y ∈ P.integers :=
    add_mem (mul_mem (P.algebraMap_mem_integers u) hx) (mul_mem (P.algebraMap_mem_integers v) hy)
  refine ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one hdeg hmem (u * c + v * d) ?_
  have hsub : (⟨algebraMap K F u * x + algebraMap K F v * y, hmem⟩ : P.integers) =
      algebraMap K P.integers u * ⟨x, hx⟩ + algebraMap K P.integers v * ⟨y, hy⟩ :=
    Subtype.ext rfl
  rw [hsub, map_add, map_mul, map_mul, ← TauCeti.Place.algebraMap_residueField,
    ← TauCeti.Place.algebraMap_residueField, hc, hd, ← map_mul, ← map_mul, ← map_add]

private lemma rationalPlaceCard_eq_affinePointCount_add_three {K F : Type*}
    [Field K] [Fintype K] [Field F] [Algebra K F] (hF : TauCeti.IsFunctionField K F)
    {θ : K} {x : F}
    (eFin : {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1} ≃
      {p : K × K // p.1 ^ 3 + p.2 ^ 3 = θ})
    {Pinf : Fin 3 → TauCeti.Place K F} (hPinf_inj : Function.Injective Pinf)
    (hPinf_deg : ∀ i, (Pinf i).degree = 1)
    (hrange : ∀ P : TauCeti.Place K F, x ∉ P.integers ↔ P ∈ Set.range Pinf) :
    TauCeti.rationalPlaceCard hF = fermatCubicAffinePointCount K θ + 3 := by
  classical
  have hfin_rat : {P : TauCeti.Place K F | P.degree = 1}.Finite := TauCeti.finite_rationalPlaces hF
  let S_all : Finset (TauCeti.Place K F) := hfin_rat.toFinset
  let S_fin : Finset (TauCeti.Place K F) := S_all.filter (fun P ↦ x ∈ P.integers)
  let S_inf : Finset (TauCeti.Place K F) := S_all.filter (fun P ↦ x ∉ P.integers)
  have hcard_all : TauCeti.rationalPlaceCard hF = S_all.card := by
    rw [TauCeti.rationalPlaceCard_def, Set.ncard_eq_toFinset_card _ hfin_rat]
  have hpart : S_fin.card + S_inf.card = S_all.card :=
    Finset.card_filter_add_card_filter_not (fun P : TauCeti.Place K F ↦ x ∈ P.integers)
  have heq_fin : {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1} ≃ S_fin :=
    { toFun := fun P ↦ ⟨P.1.1, Finset.mem_filter.mpr ⟨(hfin_rat.mem_toFinset).mpr P.2, P.1.2⟩⟩
      invFun := fun P ↦ ⟨⟨P.1, (Finset.mem_filter.mp P.2).2⟩,
        (hfin_rat.mem_toFinset).mp (Finset.mem_filter.mp P.2).1⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  let _ : Fintype {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1} :=
    Fintype.ofEquiv _ eFin.symm
  have hfin_card : S_fin.card = fermatCubicAffinePointCount K θ := by
    rw [← Fintype.card_coe S_fin, ← Fintype.card_congr heq_fin, Fintype.card_congr eFin,
      ← fermatCubicAffinePointCount_eq_fintype_card K θ]
  have hinf_eq : S_inf = Finset.univ.image Pinf := by
    ext P
    simp only [S_inf, S_all, Finset.mem_filter, hfin_rat.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hxP⟩ ↦ (hrange P).mp hxP,
      fun ⟨i, hi⟩ ↦ ⟨hi ▸ hPinf_deg i, (hrange P).mpr ⟨i, hi⟩⟩⟩
  have hinf_card : S_inf.card = 3 := by
    rw [hinf_eq, Finset.card_image_of_injective _ hPinf_inj, Finset.card_univ, Fintype.card_fin]
  omega

private lemma sum_affine_eq_sum_finite_places {K F : Type*}
    [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Algebra K F] (hF : TauCeti.IsFunctionField K F)
    {θ : K} {x y : F} [DecidablePred fun P : TauCeti.Place K F ↦ x ∈ P.integers]
    (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ)
    (eFin : {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1} ≃
      {p : K × K // p.1 ^ 3 + p.2 ^ 3 = θ})
    (heFin_res : ∀ P : {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1},
      let hyP : y ∈ P.1.1.integers := y_mem_integers_of_x_mem hxy P.1.1 P.1.2
      IsLocalRing.residue P.1.1.integers ⟨x, P.1.2⟩ =
          algebraMap K P.1.1.ResidueField (eFin P).1.1 ∧
        IsLocalRing.residue P.1.1.integers ⟨y, hyP⟩ =
          algebraMap K P.1.1.ResidueField (eFin P).1.2)
    (ψ : AddChar K ℂ) (u v : K) :
    (∑ p ∈ Finset.univ.filter (fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ),
        (ψ (u * p.1 + v * p.2) : ℂ)) =
      ∑ P ∈ (TauCeti.finite_setOf_degree_eq_one hF).toFinset.filter
        (fun P : TauCeti.Place K F ↦ x ∈ P.integers),
        (ψ (ExponentialSum.placeFieldTraceEval P
          (algebraMap K F u * x + algebraMap K F v * y)) : ℂ) := by
  refine Finset.sum_bij (fun (p : K × K) (hp : p ∈ Finset.univ.filter
      (fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ)) ↦
      (eFin.symm ⟨p, (Finset.mem_filter.mp hp).2⟩).1.1) ?_ ?_ ?_ ?_
  · intro p hp
    let Q := eFin.symm ⟨p, (Finset.mem_filter.mp hp).2⟩
    exact Finset.mem_filter.mpr
      ⟨(TauCeti.finite_setOf_degree_eq_one hF).mem_toFinset.mpr Q.2, Q.1.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hsub : (eFin.symm ⟨p₁, (Finset.mem_filter.mp hp₁).2⟩ :
        {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1}) =
        eFin.symm ⟨p₂, (Finset.mem_filter.mp hp₂).2⟩ := Subtype.ext (Subtype.ext heq)
    exact congrArg Subtype.val (eFin.symm.injective hsub)
  · intro P hP
    obtain ⟨hPdeg, hxP⟩ := Finset.mem_filter.mp hP
    let Q : {P : {P : TauCeti.Place K F // x ∈ P.integers} // P.1.degree = 1} :=
      ⟨⟨P, hxP⟩, (TauCeti.finite_setOf_degree_eq_one hF).mem_toFinset.mp hPdeg⟩
    refine ⟨(eFin Q).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eFin Q).2⟩, ?_⟩
    exact congrArg (fun R ↦ R.1.1) (eFin.symm_apply_apply Q)
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    let Q := eFin.symm ⟨p, hp'⟩
    obtain ⟨hres_x, hres_y⟩ := heFin_res Q
    have heq_p : (eFin Q).1 = p := congrArg Subtype.val (eFin.apply_symm_apply ⟨p, hp'⟩)
    rw [heq_p] at hres_x hres_y
    rw [placeFieldTraceEval_linearComb (P := Q.1.1) Q.2 Q.1.2
      (y_mem_integers_of_x_mem hxy Q.1.1 Q.1.2) hres_x hres_y u v]

private lemma linearComb_eq_mul_ratio_sub {K F : Type*} [Field K]
    [Field F] [Algebra K F] {x y : F} (hy0 : y ≠ 0) {u v : K} (hu : u ≠ 0) :
    algebraMap K F u * x + algebraMap K F v * y =
      algebraMap K F u * y * (x / y - algebraMap K F (-(v / u))) := by
  rw [map_neg, map_div₀, sub_neg_eq_add]
  have huF : algebraMap K F u ≠ 0 := (map_ne_zero _).mpr hu
  field_simp [hy0, huF]

private lemma four_mul_sqrt_add_one_le_six_mul_sqrt {K : Type*} [Field K] [Fintype K]
    (hK : 3 ∣ Fintype.card K - 1) :
    4 * Real.sqrt (Fintype.card K) + 1 ≤ 6 * Real.sqrt (Fintype.card K) := by
  have h4 : (4 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast four_le_card_of_three_dvd_card_sub_one hK
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (Fintype.card K) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num at *; exact h4)
  linarith

private lemma norm_sum_addChar_fermatCubic_diag_aux {K F : Type*}
    [Field K] [Fintype K] (p : ℕ) [hp_prime : Fact p.Prime] [CharP K p]
    [Field F] [Algebra K F] (hF : TauCeti.IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hgenus : TauCeti.genus K F = 1)
    {ω : K} (hω_ne : ω ≠ 1) (hω3 : ω ^ 3 = 1) {θ : K} (hθ : θ ≠ 0) {x y : F}
    [DecidablePred fun P : TauCeti.Place K F ↦ x ∈ P.integers]
    (hxy : x ^ 3 + y ^ 3 = algebraMap K F θ) (hx_tr : Transcendental K x)
    {Pinf : Fin 3 → TauCeti.Place K F} (hPinf_inj : Function.Injective Pinf)
    (hPinf_deg : ∀ i, (Pinf i).degree = 1)
    (hPinf_ord_y : ∀ i, (Pinf i).ord y = -1)
    (hPinf_ord_diff_eq : ∀ i, (Pinf i).ord (x / y - algebraMap K F (negCubeRoots ω i)) = 3)
    (hPinf_ord_diff_ne : ∀ i j, j ≠ i →
      (Pinf j).ord (x / y - algebraMap K F (negCubeRoots ω i)) = 0)
    (hrange : ∀ P : TauCeti.Place K F, x ∉ P.integers ↔ P ∈ Set.range Pinf)
    {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) {u v : K} (hu : u ≠ 0) (huv3 : u ^ 3 = v ^ 3) :
    ‖∑ P ∈ (TauCeti.finite_setOf_degree_eq_one hF).toFinset.filter
        (fun P : TauCeti.Place K F ↦ x ∈ P.integers),
        (ψ (ExponentialSum.placeFieldTraceEval P
          (algebraMap K F u * x + algebraMap K F v * y)) : ℂ)‖ ≤
      4 * Real.sqrt (Fintype.card K) + 1 := by
  classical
  have hy0 : y ≠ 0 := y_ne_zero_of_fermat hxy hx_tr
  let f : F := algebraMap K F u * x + algebraMap K F v * y
  have hvu_pow : (-(v / u)) ^ 3 + 1 = 0 := by
    have hvu1 : (v / u) ^ 3 = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 hu)]; exact huv3.symm
    calc (-(v / u)) ^ 3 + 1 = -((v / u) ^ 3) + 1 := by ring
      _ = 0 := by rw [hvu1]; ring
  obtain ⟨i₀, hi₀⟩ := (pow_three_add_one_eq_zero_iff hω_ne hω3 (-(v / u))).mp hvu_pow
  have hf_fac : f = algebraMap K F u * y *
      (x / y - algebraMap K F (negCubeRoots ω i₀)) := by
    rw [hi₀]; exact linearComb_eq_mul_ratio_sub hy0 hu
  let S : Finset (TauCeti.Place K F) := (Finset.univ.erase i₀).image Pinf
  have hS_nonempty : S.Nonempty := by
    have hcard_er : (Finset.univ.erase i₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase i₀).card)
    exact ⟨Pinf j, Finset.mem_image_of_mem Pinf hj⟩
  have hS_ord : ∀ P ∈ S, P.ord f = -((fun _ : TauCeti.Place K F ↦ (1 : ℕ)) P : ℤ) := by
    intro P hP; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hP
    have hdiff0 : x / y - algebraMap K F (negCubeRoots ω i₀) ≠ 0 := fun h0 ↦
      ratio_sub_transcendental hθ hxy hx_tr _ (h0 ▸ isAlgebraic_zero)
    rw [hf_fac, (Pinf j).ord_mul (mul_ne_zero ((map_ne_zero _).mpr hu) hy0) hdiff0,
      (Pinf j).ord_mul ((map_ne_zero _).mpr hu) hy0, (Pinf j).ord_algebraMap,
      hPinf_ord_y j, hPinf_ord_diff_ne i₀ j (Finset.mem_erase.mp hj).1]
    norm_num
  have hreg_S : ∀ P : TauCeti.Place K F, P ∉ S → f ∈ P.integers := by
    intro P hPS
    by_cases hr : P ∈ Set.range Pinf
    · obtain ⟨j, rfl⟩ := hr
      have hji : j = i₀ := by_contra fun hne ↦ hPS (Finset.mem_image_of_mem Pinf
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩))
      subst hji
      have hdiff0 : x / y - algebraMap K F (negCubeRoots ω j) ≠ 0 := fun h0 ↦
        ratio_sub_transcendental hθ hxy hx_tr _ (h0 ▸ isAlgebraic_zero)
      rw [(Pinf j).mem_integers_iff_ord_nonneg, hf_fac,
        (Pinf j).ord_mul (mul_ne_zero ((map_ne_zero _).mpr hu) hy0) hdiff0,
        (Pinf j).ord_mul ((map_ne_zero _).mpr hu) hy0, (Pinf j).ord_algebraMap,
        hPinf_ord_y j, hPinf_ord_diff_eq j]
      norm_num
    · have hxP : x ∈ P.integers := by_contra fun hnot ↦ hr ((hrange P).mp hnot)
      exact add_mem (mul_mem (P.algebraMap_mem_integers u) hxP)
        (mul_mem (P.algebraMap_mem_integers v) (y_mem_integers_of_x_mem hxy P hxP))
  have hbound := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le p hF hex S
    (fun _ ↦ 1) hS_nonempty hS_ord (fun _ _ ↦ hp_prime.out.not_dvd_one) hreg_S hψ
  have hS_sum : ∑ P ∈ S, (((1 : ℕ) : ℤ) + 1) * (P.degree : ℤ) = 4 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hPinf_inj hab)]
    simp only [hPinf_deg, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hgenus, hS_sum, Nat.card_eq_fintype_card] at hbound; norm_num at hbound
  let T_fin := (TauCeti.finite_setOf_degree_eq_one hF).toFinset.filter
    (fun P : TauCeti.Place K F ↦ x ∈ P.integers)
  have hT_split : (TauCeti.finite_setOf_degree_eq_one hF).toFinset.filter (· ∉ S) =
      insert (Pinf i₀) T_fin := by
    ext P
    simp only [S, T_fin, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
      Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
    exact ⟨fun ⟨hdeg, hnotS⟩ ↦ by
        by_cases hxP : x ∈ P.integers
        · exact Or.inr ⟨hdeg, hxP⟩
        · obtain ⟨j, rfl⟩ := (hrange P).mp hxP
          by_cases hji : j = i₀
          · exact Or.inl (congrArg Pinf hji)
          · exact absurd rfl (hnotS j hji),
      fun h ↦ h.elim (fun heq ↦ heq ▸
        ⟨(TauCeti.finite_setOf_degree_eq_one hF).mem_toFinset.mpr (hPinf_deg i₀),
          fun j hji h2 ↦ hji (hPinf_inj h2)⟩)
        (fun ⟨hdeg, hxP⟩ ↦ ⟨hdeg, fun j _ h2 ↦ (hrange P).mpr ⟨j, h2⟩ hxP⟩)⟩
  have hnot_mem_Tfin : Pinf i₀ ∉ T_fin := fun hmem ↦
    (hrange (Pinf i₀)).mpr ⟨i₀, rfl⟩ (Finset.mem_filter.mp hmem).2
  change ‖∑ P ∈ T_fin, (ψ (ExponentialSum.placeFieldTraceEval P f) : ℂ)‖ ≤ _
  rw [hT_split, Finset.sum_insert hnot_mem_Tfin] at hbound
  have h1 : ‖∑ P ∈ T_fin, (ψ (ExponentialSum.placeFieldTraceEval P f) : ℂ)‖ ≤
      ‖(ψ (ExponentialSum.placeFieldTraceEval (Pinf i₀) f) : ℂ) +
        ∑ P ∈ T_fin, (ψ (ExponentialSum.placeFieldTraceEval P f) : ℂ)‖ +
      ‖(ψ (ExponentialSum.placeFieldTraceEval (Pinf i₀) f) : ℂ)‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le
      ((ψ (ExponentialSum.placeFieldTraceEval (Pinf i₀) f) : ℂ) +
        ∑ P ∈ T_fin, (ψ (ExponentialSum.placeFieldTraceEval P f) : ℂ))
      (ψ (ExponentialSum.placeFieldTraceEval (Pinf i₀) f) : ℂ)
  rw [AddChar.norm_apply] at h1; linarith

/-- **Hasse–Weil affine point count bound on the smooth Fermat cubic**:
over any finite field $K$ satisfying $3 \mid |K| - 1$ (in particular $\mathrm{char}(K) \ne 3$) and
any $\theta \in K^\times$, the number $N_{\mathrm{aff}}(K, \theta)$ of solutions
$(x, y) \in K^2$ to $x^3 + y^3 = \theta$ satisfies
$$|N_{\mathrm{aff}}(K, \theta) - (|K| - 2)| \le 2\sqrt{|K|}.$$ -/
theorem abs_fermatCubicAffinePointCount_sub_le {K : Type*} [Field K] [Fintype K]
    (hK : 3 ∣ Fintype.card K - 1) {θ : K} (hθ : θ ≠ 0) :
    |((fermatCubicAffinePointCount K θ : ℝ) - ((Fintype.card K : ℝ) - 2))| ≤
      2 * Real.sqrt (Fintype.card K) := by
  have h3 := three_ne_zero_of_dvd_card_sub_one hK
  obtain ⟨ω, hω_ne, hω3⟩ := exists_cubeRoot_ne_one hK
  obtain ⟨R, F, _, _, _, _, _, _, _, _, x, y, hxy, hhom, hx_tr, hgen, hF, hex, hgenus,
    π, hπ_surj, hπ_ker, hπx, hπy⟩ := exists_fermatCubicFunctionField_model h3 hθ
  obtain ⟨Pinf, hPinf_inj, hPinf_deg, _, _, _, _, hrange⟩ :=
    exists_infinity_places_data h3 hF hω_ne hω3 hθ hxy hx_tr hgen hhom
  let eFin := finiteDegreeOnePlaceEquiv hxy hx_tr π hπ_surj hπ_ker hπx hπy
  have hrat := rationalPlaceCard_eq_affinePointCount_add_three hF eFin hPinf_inj hPinf_deg hrange
  have hhw := TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt hF hex
  rw [hrat, hgenus, Nat.card_eq_fintype_card] at hhw
  push_cast at hhw ⊢
  have hdiff : ((fermatCubicAffinePointCount K θ : ℝ) + 3) - ((Fintype.card K : ℝ) + 1) =
      (fermatCubicAffinePointCount K θ : ℝ) - ((Fintype.card K : ℝ) - 2) := by ring
  rw [hdiff] at hhw
  simpa only [Nat.cast_one, mul_one] using hhw

/-- **Bombieri–Weil character sum bound for an arbitrary nontrivial linear form on the Fermat
cubic**: over any finite field $K$ satisfying $3 \mid |K| - 1$, for any $\theta \in K^\times$,
any nontrivial additive character $\psi : K \to \mathbb{C}^\times$, and any
$(u, v) \in K^2 \setminus \{(0, 0)\}$,
$$\left\|\sum_{x^3 + y^3 = \theta} \psi(u x + v y)\right\| \le 6\sqrt{|K|}.$$ -/
theorem norm_sum_addChar_fermatCubic_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : 3 ∣ Fintype.card K - 1) {θ : K} (hθ : θ ≠ 0) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1)
    {u v : K} (huv : u ≠ 0 ∨ v ≠ 0) :
    ‖∑ p ∈ Finset.univ.filter (fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ),
        (ψ (u * p.1 + v * p.2) : ℂ)‖ ≤
      6 * Real.sqrt (Fintype.card K) := by
  classical
  let p := ringChar K
  have hp_prime : Fact p.Prime := ⟨ringChar_prime_of_finite_field K⟩
  have h3 := three_ne_zero_of_dvd_card_sub_one hK
  obtain ⟨ω, hω_ne, hω3⟩ := exists_cubeRoot_ne_one hK
  obtain ⟨R, F, _, _, _, _, _, _, _, _, x, y, hxy, hhom, hx_tr, hgen, hF, hex, hgenus,
    π, hπ_surj, hπ_ker, hπx, hπy⟩ := exists_fermatCubicFunctionField_model h3 hθ
  obtain ⟨Pinf, hPinf_inj, hPinf_deg, hPinf_ord_x, hPinf_ord_y, hPinf_ord_diff_eq,
    hPinf_ord_diff_ne, hrange⟩ :=
    exists_infinity_places_data h3 hF hω_ne hω3 hθ hxy hx_tr hgen hhom
  let eFin := finiteDegreeOnePlaceEquiv hxy hx_tr π hπ_surj hπ_ker hπx hπy
  rw [sum_affine_eq_sum_finite_places hF hxy eFin
    (finiteDegreeOnePlaceEquiv_residue hxy hx_tr π hπ_surj hπ_ker hπx hπy) ψ u v]
  by_cases hdiag : u ≠ 0 ∧ v ≠ 0 ∧ u ^ 3 = v ^ 3
  · exact (norm_sum_addChar_fermatCubic_diag_aux p hF hex hgenus hω_ne hω3 hθ hxy hx_tr
      hPinf_inj hPinf_deg hPinf_ord_y hPinf_ord_diff_eq hPinf_ord_diff_ne hrange
      hψ hdiag.1 hdiag.2.2).trans (four_mul_sqrt_add_one_le_six_mul_sqrt hK)
  · let f : F := algebraMap K F u * x + algebraMap K F v * y
    have hx0 : x ≠ 0 := by rintro rfl; exact hx_tr isAlgebraic_zero
    have hy0 : y ≠ 0 := y_ne_zero_of_fermat hxy hx_tr
    let S : Finset (TauCeti.Place K F) := Finset.univ.image Pinf
    have hS_nonempty : S.Nonempty := ⟨Pinf 0, Finset.mem_image_of_mem Pinf (Finset.mem_univ 0)⟩
    have hS_ord : ∀ P ∈ S, P.ord f = -((fun _ : TauCeti.Place K F ↦ (1 : ℕ)) P : ℤ) := by
      intro P hP; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
      by_cases hu : u = 0
      · have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
        have hf_eq : f = algebraMap K F v * y := by simp [f, hu]
        rw [hf_eq, (Pinf i).ord_mul ((map_ne_zero _).mpr hv) hy0, (Pinf i).ord_algebraMap,
          hPinf_ord_y i, zero_add]; norm_num
      · by_cases hv : v = 0
        · have hf_eq : f = algebraMap K F u * x := by simp [f, hv]
          rw [hf_eq, (Pinf i).ord_mul ((map_ne_zero _).mpr hu) hx0, (Pinf i).ord_algebraMap,
            hPinf_ord_x i, zero_add]; norm_num
        · have huv3 : u ^ 3 ≠ v ^ 3 := fun h3eq ↦ hdiag ⟨hu, hv, h3eq⟩
          have htvu : negCubeRoots ω i - -(v / u) ≠ 0 := by
            intro h0
            have hneg_pow := negCubeRoots_pow_three_add_one hω3 i
            rw [sub_eq_zero.mp h0] at hneg_pow
            have hvu3 : (v / u) ^ 3 = 1 := by linear_combination -hneg_pow
            rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 hu)] at hvu3
            exact huv3 hvu3.symm
          have hf_fac : f = algebraMap K F u * y *
              ((x / y - algebraMap K F (negCubeRoots ω i)) +
                algebraMap K F (negCubeRoots ω i - -(v / u))) := by
            rw [show (x / y - algebraMap K F (negCubeRoots ω i)) +
                algebraMap K F (negCubeRoots ω i - -(v / u)) =
                x / y - algebraMap K F (-(v / u)) by rw [map_sub]; ring]
            exact linearComb_eq_mul_ratio_sub hy0 hu
          have hdiff0 : x / y - algebraMap K F (negCubeRoots ω i) ≠ 0 := fun h0 ↦
            ratio_sub_transcendental hθ hxy hx_tr _ (h0 ▸ isAlgebraic_zero)
          have hsum_ne0 : (x / y - algebraMap K F (negCubeRoots ω i)) +
              algebraMap K F (negCubeRoots ω i - -(v / u)) ≠ 0 := fun h0 ↦
            ratio_sub_transcendental hθ hxy hx_tr _
              ((by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h0 :
                x / y - algebraMap K F (negCubeRoots ω i) =
                  algebraMap K F (-(negCubeRoots ω i - -(v / u)))) ▸ isAlgebraic_algebraMap _)
          have hord_ne : (Pinf i).ord (x / y - algebraMap K F (negCubeRoots ω i)) ≠
              (Pinf i).ord (algebraMap K F (negCubeRoots ω i - -(v / u))) := by
            rw [hPinf_ord_diff_eq i, (Pinf i).ord_algebraMap]; decide
          rw [hf_fac, (Pinf i).ord_mul (mul_ne_zero ((map_ne_zero _).mpr hu) hy0) hsum_ne0,
            (Pinf i).ord_mul ((map_ne_zero _).mpr hu) hy0, (Pinf i).ord_algebraMap,
            hPinf_ord_y i, (Pinf i).ord_add_eq_min_of_ord_ne hdiff0 ((map_ne_zero _).mpr htvu)
              hord_ne, hPinf_ord_diff_eq i, (Pinf i).ord_algebraMap]
          norm_num
    have hreg_S : ∀ P : TauCeti.Place K F, P ∉ S → f ∈ P.integers := by
      intro P hPS
      have hxP : x ∈ P.integers := by
        by_contra hnot; obtain ⟨i, rfl⟩ := (hrange P).mp hnot
        exact hPS (Finset.mem_image_of_mem Pinf (Finset.mem_univ i))
      exact add_mem (mul_mem (P.algebraMap_mem_integers u) hxP)
        (mul_mem (P.algebraMap_mem_integers v) (y_mem_integers_of_x_mem hxy P hxP))
    have hbound := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le p hF hex S
      (fun _ ↦ 1) hS_nonempty hS_ord (fun _ _ ↦ hp_prime.out.not_dvd_one) hreg_S hψ
    have hS_sum : ∑ P ∈ S, (((1 : ℕ) : ℤ) + 1) * (P.degree : ℤ) = 6 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hPinf_inj hab)]
      simp only [hPinf_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hgenus, hS_sum, Nat.card_eq_fintype_card] at hbound; norm_num at hbound
    have hfilter_eq : (TauCeti.finite_setOf_degree_eq_one hF).toFinset.filter (· ∉ S) =
        (TauCeti.finite_setOf_degree_eq_one hF).toFinset.filter
          (fun P : TauCeti.Place K F ↦ x ∈ P.integers) := by
      ext P
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact and_congr_right fun _ ↦
        ⟨fun hnot ↦ by_contra fun hxP ↦ let ⟨i, hi⟩ := (hrange P).mp hxP; hnot i hi,
          fun hxP i hi ↦ (hrange P).mpr ⟨i, hi⟩ hxP⟩
    rwa [hfilter_eq] at hbound

/-- **Bombieri–Weil character sum bound on diagonal directions ($u^3 = v^3$)**: over any
finite field $K$ satisfying $3 \mid |K| - 1$, when $u \in K^\times$ and $v \in K$ satisfy
$u^3 = v^3$ (so $-v / u$ is a root of $T^3 + 1 = 0$), the linear form $u x + v y$ vanishes at
the rational place at infinity $P_{-v/u}$ and has only $2$ simple poles at infinity, yielding
$$\left\|\sum_{x^3 + y^3 = \theta} \psi(u x + v y)\right\| \le 4\sqrt{|K|} + 1.$$ -/
theorem norm_sum_addChar_fermatCubic_le_of_pow_three_eq {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (hK : 3 ∣ Fintype.card K - 1) {θ : K} (hθ : θ ≠ 0)
    {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) {u v : K} (hu : u ≠ 0) (huv : u ^ 3 = v ^ 3) :
    ‖∑ p ∈ Finset.univ.filter (fun p : K × K ↦ p.1 ^ 3 + p.2 ^ 3 = θ),
        (ψ (u * p.1 + v * p.2) : ℂ)‖ ≤ 4 * Real.sqrt (Fintype.card K) + 1 := by
  classical
  let p := ringChar K
  have hp_prime : Fact p.Prime := ⟨ringChar_prime_of_finite_field K⟩
  have h3 := three_ne_zero_of_dvd_card_sub_one hK
  obtain ⟨ω, hω_ne, hω3⟩ := exists_cubeRoot_ne_one hK
  obtain ⟨R, F, _, _, _, _, _, _, _, _, x, y, hxy, hhom, hx_tr, hgen, hF, hex, hgenus,
    π, hπ_surj, hπ_ker, hπx, hπy⟩ := exists_fermatCubicFunctionField_model h3 hθ
  obtain ⟨Pinf, hPinf_inj, hPinf_deg, _, hPinf_ord_y, hPinf_ord_diff_eq,
    hPinf_ord_diff_ne, hrange⟩ := exists_infinity_places_data h3 hF hω_ne hω3 hθ hxy hx_tr hgen hhom
  let eFin := finiteDegreeOnePlaceEquiv hxy hx_tr π hπ_surj hπ_ker hπx hπy
  rw [sum_affine_eq_sum_finite_places hF hxy eFin
    (finiteDegreeOnePlaceEquiv_residue hxy hx_tr π hπ_surj hπ_ker hπx hπy) ψ u v]
  exact norm_sum_addChar_fermatCubic_diag_aux p hF hex hgenus hω_ne hω3 hθ hxy hx_tr
    hPinf_inj hPinf_deg hPinf_ord_y hPinf_ord_diff_eq hPinf_ord_diff_ne hrange hψ hu huv

/-- **Exact affine point count on $x^3 + y^3 = 1$ over $\mathbb{F}_4$**: for any $4$-element
field $F_4$, the six solutions are $(0, t)$ and $(t, 0)$ for $t \in F_4^\times$. -/
theorem fermatCubicAffinePointCount_eq_six_of_card_eq_four {F₄ : Type*} [Field F₄] [Fintype F₄]
    (hF₄ : Fintype.card F₄ = 4) : fermatCubicAffinePointCount F₄ 1 = 6 := by
  classical
  have h2 : (2 : F₄) = 0 := by
    have hu : Fintype.card F₄ˣ = 3 := by rw [Fintype.card_units, hF₄]
    have hneg : (-1 : F₄ˣ) = 1 := by
      have h2' : (-1 : F₄ˣ) ^ 2 = 1 := by norm_num
      have h3' : (-1 : F₄ˣ) ^ 3 = 1 := hu ▸ pow_card_eq_one
      calc (-1 : F₄ˣ) = (-1 : F₄ˣ) ^ 3 * ((-1 : F₄ˣ) ^ 2)⁻¹ := by group
        _ = 1 := by rw [h2', h3']; norm_num
    have hneg1 : (-1 : F₄) = 1 := congrArg Units.val hneg
    calc (2 : F₄) = 1 + (-1) := by rw [hneg1]; norm_num
      _ = 0 := add_neg_cancel 1
  have hcube : ∀ a : F₄, a ^ 3 = if a = 0 then 0 else 1 := fun a ↦ by
    split_ifs with ha
    · subst ha; norm_num
    · have hpow := FiniteField.pow_card_sub_one_eq_one a ha; rwa [hF₄] at hpow
  have h11 : (1 : F₄) + 1 ≠ 1 := by rw [← two_mul, h2, zero_mul]; exact zero_ne_one
  let e : {p : F₄ × F₄ // p.1 ^ 3 + p.2 ^ 3 = 1} ≃ {a : F₄ // a ≠ 0} ⊕ {a : F₄ // a ≠ 0} :=
    { toFun := fun p ↦ if ha : p.1.1 = 0 then
        Sum.inl ⟨p.1.2, fun hb ↦ by have h := p.2; simp [ha, hb] at h⟩
      else Sum.inr ⟨p.1.1, ha⟩
      invFun := fun s ↦ s.elim
        (fun b ↦ ⟨(0, b.1), by simp [hcube, b.2]⟩)
        (fun a ↦ ⟨(a.1, 0), by simp [hcube, a.2]⟩)
      left_inv := fun p ↦ by
        rcases eq_or_ne p.1.1 0 with ha | ha
        · ext <;> simp [ha]
        · have hb : p.1.2 = 0 := by
            by_contra hb; have h := p.2; simp [hcube, ha, hb, h11] at h
          ext <;> simp [ha, hb]
      right_inv := fun s ↦ by
        rcases s with b | a
        · simp
        · simp [a.2] }
  have hnz : Fintype.card {a : F₄ // a ≠ 0} = 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hF₄]
  rw [fermatCubicAffinePointCount_eq_fintype_card, Fintype.card_congr e, Fintype.card_sum, hnz]

/-- **Sharpness of the Hasse–Weil bound on $x^3 + y^3 = 1$ over $\mathbb{F}_4$**:
$|N_{\mathrm{aff}}(\mathbb{F}_4, 1) - (|\mathbb{F}_4| - 2)| = 4 = 2\sqrt{|\mathbb{F}_4|}$. -/
theorem abs_fermatCubicAffinePointCount_sub_eq_of_card_eq_four {F₄ : Type*} [Field F₄] [Fintype F₄]
    (hF₄ : Fintype.card F₄ = 4) :
    |((fermatCubicAffinePointCount F₄ 1 : ℝ) - ((Fintype.card F₄ : ℝ) - 2))| =
      2 * Real.sqrt (Fintype.card F₄) := by
  rw [fermatCubicAffinePointCount_eq_six_of_card_eq_four hF₄, hF₄]; push_cast
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-! ### 7. Odd-characteristic non-vacuity checks -/

section OddCharacteristicExamples

example (_h7 : Fact (Nat.Prime 7)) {ψ : AddChar (ZMod 7) ℂ} (hψ : ψ ≠ 1) :
    |((fermatCubicAffinePointCount (ZMod 7) 1 : ℝ) -
        ((Fintype.card (ZMod 7) : ℝ) - 2))| ≤ 2 * Real.sqrt (Fintype.card (ZMod 7)) ∧
      ‖∑ p ∈ Finset.univ.filter (fun p : ZMod 7 × ZMod 7 ↦ p.1 ^ 3 + p.2 ^ 3 = 1),
          (ψ (1 * p.1 + 1 * p.2) : ℂ)‖ ≤ 4 * Real.sqrt (Fintype.card (ZMod 7)) + 1 ∧
      ‖∑ p ∈ Finset.univ.filter (fun p : ZMod 7 × ZMod 7 ↦ p.1 ^ 3 + p.2 ^ 3 = 1),
          (ψ (1 * p.1 + 2 * p.2) : ℂ)‖ ≤ 6 * Real.sqrt (Fintype.card (ZMod 7)) :=
  ⟨abs_fermatCubicAffinePointCount_sub_le (by rw [ZMod.card]; decide) one_ne_zero,
    norm_sum_addChar_fermatCubic_le_of_pow_three_eq
      (by rw [ZMod.card]; decide) one_ne_zero hψ one_ne_zero rfl,
    norm_sum_addChar_fermatCubic_le
      (by rw [ZMod.card]; decide) one_ne_zero hψ (Or.inl one_ne_zero)⟩

end OddCharacteristicExamples

end MainTheorems

end PaperLib.AlgebraicGeometry.FermatCubic
