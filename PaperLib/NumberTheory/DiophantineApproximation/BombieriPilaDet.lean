module

public import PaperLib.NumberTheory.DiophantineApproximation.HenselDeterminant
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Affine Plane Curve Determinant Primitives for the Bombieri--Pila Bound

This module establishes the self-contained algebraic and `p`-adic determinant primitives used in
the uniform affine Bombieri--Pila / Heath-Brown determinant-method point-counting bound:

1. **Resultant Bézout bound (`MvPolynomial.card_common_zeros_le_of_irreducible_not_dvd`)**: for an
   irreducible bivariate rational polynomial `F` of total degree `d ≥ 1` with nonzero `X_0^d`
   coefficient and any `G` of total degree `≤ D` not divisible by `F`, the number of common
   rational zeros in any finite set is at most `2 * d ^ 2 * D` (and at most `2 * d ^ 3` for
   singular zeros where `∂_0 F = 0`).
2. **X-degree non-divisibility and monic-linear irreducibility**
   (`MvPolynomial.not_dvd_of_support_X_zero_lt`, `MvPolynomial.irreducible_X_sub_poly`):
   any nonzero `G` whose monomials all have `X 0`-exponent `< d` cannot be divisible by `F` with
   nonzero `X 0 ^ d` coefficient; and `X 1 - P(X 0)` is irreducible in `ℚ[X 0, X 1]`.
3. **Coordinate shear and primitive integer normalization**
   (`MvPolynomial.exists_shear_primitive_int`): an invertible shear `(x, y) ↦ (x, y - c x)` with
   `0 ≤ c ≤ d` makes the `X_0^d` coefficient nonzero, and clearing denominators / dividing by
   coefficient gcd produces a primitive integer polynomial `Fint` with the same total degree and
   irreducible rational image.
4. **Affine 2-variable `p`-adic Hensel--Taylor determinant divisibility**
   (`MvPolynomial.prime_pow_dvd_det_of_smooth_mod`, `MvPolynomial.det_int_abs_le`): instantiating
   `NumberField.eval_det_mem_ideal_pow_of_smooth_residue` over `ℤ ⧸ (p ^ K) ℤ` gives
   `(p : ℤ) ^ (s * (s - 1) / 2) ∣ det (m_j(P_i))` for `s` integer zeros sharing a smooth
   residue modulo `p`.
5. **Large-height dichotomy and single-bucket auxiliary polynomial**
   (`MvPolynomial.exists_aux_poly_of_det_zero`, `MvPolynomial.exists_aux_poly_of_large_coeff`):
   constructing a nonzero degree-bounded auxiliary polynomial not divisible by `F` either when
   `Fint` has huge coefficients or when all `s × s` evaluation determinants vanish on a bucket.

## Main declarations

- `MvPolynomial.card_common_zeros_le_of_irreducible_not_dvd`,
  `MvPolynomial.card_singular_zeros_le_of_irreducible`,
  `MvPolynomial.not_dvd_of_support_X_zero_lt`, `MvPolynomial.irreducible_X_sub_poly`.
- `MvPolynomial.exists_shear_primitive_int`.
- `MvPolynomial.prime_pow_dvd_det_of_smooth_mod`, `MvPolynomial.det_int_abs_le`.
- `MvPolynomial.exists_aux_poly_of_det_zero`, `MvPolynomial.exists_aux_poly_of_large_coeff`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace MvPolynomial

/-! ### Part 1: Bivariate-to-Iterated-Univariate Equiv and Resultant Bézout Bound -/

section ResultantBezout

private noncomputable def bivarToPolyPoly (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 2) R ≃+* Polynomial (Polynomial R) :=
  (finSuccEquiv R 1).toRingEquiv.trans
    (Polynomial.mapEquiv (uniqueAlgEquiv R (Fin 1)).toRingEquiv)

private lemma bivarToPolyPoly_apply {R : Type*} [CommSemiring R] (F : MvPolynomial (Fin 2) R) :
    bivarToPolyPoly R F =
      Polynomial.map (uniqueAlgEquiv R (Fin 1)).toRingEquiv.toRingHom (finSuccEquiv R 1 F) := rfl

private lemma bivarToPolyPoly_X_zero {R : Type*} [CommSemiring R] :
    bivarToPolyPoly R (X 0) = Polynomial.X := by
  rw [bivarToPolyPoly_apply, finSuccEquiv_X_zero, Polynomial.map_X]

private lemma bivarToPolyPoly_X_one {R : Type*} [CommSemiring R] :
    bivarToPolyPoly R (X 1) = Polynomial.C Polynomial.X := by
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [bivarToPolyPoly_apply, h1, finSuccEquiv_X_succ, Polynomial.map_C]
  change Polynomial.C (uniqueAlgEquiv R (Fin 1) (X 0)) = Polynomial.C Polynomial.X
  simp [uniqueAlgEquiv]

private lemma bivarToPolyPoly_C {R : Type*} [CommSemiring R] (r : R) :
    bivarToPolyPoly R (C r) = Polynomial.C (Polynomial.C r) := by
  rw [bivarToPolyPoly_apply]
  have hC : finSuccEquiv R 1 (C r) = Polynomial.C (C r) := by simp [finSuccEquiv_apply]
  rw [hC, Polynomial.map_C]
  change Polynomial.C (uniqueAlgEquiv R (Fin 1) (C r)) = Polynomial.C (Polynomial.C r)
  simp [uniqueAlgEquiv]

private lemma eval_bivarToPolyPoly {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (x y : R) :
    ((bivarToPolyPoly R F).map (Polynomial.evalRingHom y)).eval x = F.eval ![x, y] := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [bivarToPolyPoly_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [bivarToPolyPoly_X_zero, bivarToPolyPoly_X_one, hp]

private lemma coeff_uniqueAlgEquiv_finOne {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin 1) R) (b : ℕ) :
    (uniqueAlgEquiv R (Fin 1) p).coeff b = p.coeff (Finsupp.single 0 b) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    have hm : m = Finsupp.single 0 (m 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
    rw [hm]
    have hmon : monomial (Finsupp.single (0 : Fin 1) (m 0)) r = C r * (X 0) ^ (m 0) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]; simp
    rw [hmon, map_mul, map_pow]
    have hC : uniqueAlgEquiv R (Fin 1) (C r) = Polynomial.C r := by simp [uniqueAlgEquiv]
    have hX : uniqueAlgEquiv R (Fin 1) (X 0) = Polynomial.X := by simp [uniqueAlgEquiv]
    rw [hC, hX, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ← hmon, coeff_monomial]
    by_cases h : b = m 0
    · subst h; simp
    · have hne : Finsupp.single (0 : Fin 1) (m 0) ≠ Finsupp.single (0 : Fin 1) b := fun heq ↦
        h (by simpa using (congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) heq).symm)
      simp [h, hne]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

private lemma coeff_coeff_bivarToPolyPoly {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 2) R) (a b : ℕ) :
    ((bivarToPolyPoly R F).coeff a).coeff b =
      F.coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
  rw [bivarToPolyPoly_apply, Polynomial.coeff_map]
  change (uniqueAlgEquiv R (Fin 1) ((finSuccEquiv R 1 F).coeff a)).coeff b = _
  rw [coeff_uniqueAlgEquiv_finOne, finSuccEquiv_coeff_coeff]
  congr 1; ext i; fin_cases i
  · simp
  · change (Finsupp.cons a (Finsupp.single (0 : Fin 1) b)) (0 : Fin 1).succ = _
    rw [Finsupp.cons_succ]; simp

private lemma add_le_totalDegree_of_coeff_ne_zero {R : Type*} [CommSemiring R]
    {F : MvPolynomial (Fin 2) R} {a b : ℕ}
    (hne : F.coeff (Finsupp.single 0 a + Finsupp.single 1 b) ≠ 0) :
    a + b ≤ F.totalDegree := by
  have hdeg := le_totalDegree (mem_support_iff.mpr hne)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at hdeg
  exact hdeg

private lemma natDegree_bivarToPolyPoly_le {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 2) R) :
    (bivarToPolyPoly R F).natDegree ≤ F.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun a ha ↦ ?_
  ext b; rw [coeff_coeff_bivarToPolyPoly, Polynomial.coeff_zero]
  by_contra hne
  have := add_le_totalDegree_of_coeff_ne_zero hne
  omega

private lemma natDegree_coeff_bivarToPolyPoly_le {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 2) R) (a : ℕ) :
    ((bivarToPolyPoly R F).coeff a).natDegree ≤ F.totalDegree := by
  by_cases h0 : (bivarToPolyPoly R F).coeff a = 0
  · simp [h0]
  · have hne : ((bivarToPolyPoly R F).coeff a).coeff
        ((bivarToPolyPoly R F).coeff a).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]; exact h0
    rw [coeff_coeff_bivarToPolyPoly] at hne
    have := add_le_totalDegree_of_coeff_ne_zero hne
    omega

private lemma coeff_top_bivarToPolyPoly {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 2) R) :
    (bivarToPolyPoly R F).coeff F.totalDegree =
      Polynomial.C (F.coeff (Finsupp.single 0 F.totalDegree)) := by
  ext b; rw [coeff_coeff_bivarToPolyPoly, Polynomial.coeff_C]
  split_ifs with hb
  · subst hb; simp
  · by_contra hne
    have := add_le_totalDegree_of_coeff_ne_zero hne
    omega

private lemma natDegree_bivarToPolyPoly_eq_of_coeff_ne_zero {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 2) R) (hlead : F.coeff (Finsupp.single 0 F.totalDegree) ≠ 0) :
    (bivarToPolyPoly R F).natDegree = F.totalDegree :=
  le_antisymm (natDegree_bivarToPolyPoly_le F)
    (Polynomial.le_natDegree_of_ne_zero (by
      rw [coeff_top_bivarToPolyPoly]; exact Polynomial.C_ne_zero.mpr hlead))

private lemma isPrimitive_bivarToPolyPoly_of_coeff_ne_zero
    {F : MvPolynomial (Fin 2) ℚ} (hlead : F.coeff (Finsupp.single 0 F.totalDegree) ≠ 0) :
    (bivarToPolyPoly ℚ F).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r ⟨q, hq⟩
  have htop := congrArg (fun p : Polynomial (Polynomial ℚ) ↦ p.coeff F.totalDegree) hq
  rw [Polynomial.coeff_C_mul, coeff_top_bivarToPolyPoly] at htop
  have hunit : IsUnit (Polynomial.C (F.coeff (Finsupp.single 0 F.totalDegree))) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlead)
  rw [htop] at hunit
  exact isUnit_of_mul_isUnit_left hunit

private lemma natDegree_sum_le_of_forall {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma natDegree_sylvester_det_le {R : Type*} [CommRing R]
    (f g : Polynomial (Polynomial R)) (m n D₁ D₂ : ℕ)
    (hf : ∀ k, (f.coeff k).natDegree ≤ D₁) (hg : ∀ k, (g.coeff k).natDegree ≤ D₂) :
    (f.resultant g m n).natDegree ≤ n * D₁ + m * D₂ := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine natDegree_sum_le_of_forall _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hmul : (((Equiv.Perm.sign σ : ℤ) : Polynomial R) *
      ∏ i : Fin (m + n), f.sylvester g m n (σ i) i).natDegree ≤
      (∏ i : Fin (m + n), f.sylvester g m n (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [Fin.sum_univ_add, add_comm (n * D₁)]
  refine Nat.add_le_add ?_ ?_
  · calc ∑ j : Fin m, (f.sylvester g m n (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree
      _ ≤ ∑ _j : Fin m, D₂ := Finset.sum_le_sum fun j _ ↦ by
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact hg _
          · simp
      _ = m * D₂ := by simp
  · calc ∑ j : Fin n, (f.sylvester g m n (σ (Fin.natAdd m j)) (Fin.natAdd m j)).natDegree
      _ ≤ ∑ _j : Fin n, D₁ := Finset.sum_le_sum fun j _ ↦ by
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact hf _
          · simp
      _ = n * D₁ := by simp

private lemma resultant_eval_eq_zero_of_common_zero
    (F G : MvPolynomial (Fin 2) ℚ) (x y : ℚ)
    (hF : F.eval ![x, y] = 0) (hG : G.eval ![x, y] = 0)
    (hdegF : 0 < (bivarToPolyPoly ℚ F).natDegree)
    (hleadF : F.coeff (Finsupp.single 0 F.totalDegree) ≠ 0) :
    ((bivarToPolyPoly ℚ F).resultant (bivarToPolyPoly ℚ G)).eval y = 0 := by
  set f := bivarToPolyPoly ℚ F
  set g := bivarToPolyPoly ℚ G
  set evy : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom y
  change evy (f.resultant g f.natDegree g.natDegree) = 0
  rw [← Polynomial.resultant_map_map f g f.natDegree g.natDegree evy]
  set fy := f.map evy
  set gy := g.map evy
  have hfx : fy.eval x = 0 := by simpa [fy, f, evy] using (eval_bivarToPolyPoly F x y).trans hF
  have hgx : gy.eval x = 0 := by simpa [gy, g, evy] using (eval_bivarToPolyPoly G x y).trans hG
  have hfy_deg : fy.natDegree = f.natDegree := by
    have hfdeg := natDegree_bivarToPolyPoly_eq_of_coeff_ne_zero F hleadF
    refine le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_map, hfdeg, coeff_top_bivarToPolyPoly]; simpa [evy] using hleadF
  have hadd := Polynomial.resultant_add_right_deg fy gy f.natDegree gy.natDegree
    (g.natDegree - gy.natDegree) le_rfl
  rw [Nat.add_sub_cancel' Polynomial.natDegree_map_le] at hadd
  rw [hadd]
  have hres0 : fy.resultant gy f.natDegree gy.natDegree = 0 := by
    rw [← hfy_deg, Polynomial.resultant_eq_zero_iff]
    refine ⟨Or.inl fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hfy_deg; omega,
      fun ⟨a, b, hab⟩ ↦ by simpa [hfx, hgx] using congrArg (Polynomial.eval x) hab⟩
  rw [hres0, mul_zero]

/-- **Resultant Bézout Lemma for Affine Plane Curves**: if `F : MvPolynomial (Fin 2) ℚ` is
irreducible with `F.totalDegree = d ≥ 1` and nonzero `X 0 ^ d` coefficient, and `G` has total
degree at most `D` with `¬ F ∣ G`, then at most `2 * d ^ 2 * D` points of any finite set
`S : Finset (ℚ × ℚ)` vanish simultaneously on `F` and `G`. -/
theorem card_common_zeros_le_of_irreducible_not_dvd
    {F G : MvPolynomial (Fin 2) ℚ} {d D : ℕ}
    (hF_irr : Irreducible F) (hF_deg : F.totalDegree = d) (hd : 1 ≤ d)
    (hlead : F.coeff (Finsupp.single 0 d) ≠ 0)
    (hG_deg : G.totalDegree ≤ D) (hndvd : ¬ F ∣ G)
    (S : Finset (ℚ × ℚ)) :
    (S.filter fun p ↦ F.eval ![p.1, p.2] = 0 ∧ G.eval ![p.1, p.2] = 0).card ≤
      2 * d ^ 2 * D := by
  classical
  have hlead' : F.coeff (Finsupp.single 0 F.totalDegree) ≠ 0 := by rwa [hF_deg]
  by_cases hG0 : G = 0
  · exact False.elim (hndvd (hG0 ▸ dvd_zero F))
  by_cases hD0 : D = 0
  · have hc : G = C (G.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hD0 ▸ hG_deg))
    have hc0 : G.coeff 0 ≠ 0 := fun h0 ↦ hG0 (by rw [hc, h0, map_zero])
    have hempty : (S.filter fun p ↦ F.eval ![p.1, p.2] = 0 ∧ G.eval ![p.1, p.2] = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ h
      have hGval : G.eval ![p.1, p.2] = G.coeff 0 := by conv_lhs => rw [hc]; rw [eval_C]
      exact hc0 (hGval.symm.trans h.2)
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  set f := bivarToPolyPoly ℚ F
  set g := bivarToPolyPoly ℚ G
  have hf_deg : f.natDegree = d := by
    rw [← hF_deg]; exact natDegree_bivarToPolyPoly_eq_of_coeff_ne_zero F hlead'
  have hg_deg : g.natDegree ≤ D := (natDegree_bivarToPolyPoly_le G).trans hG_deg
  have hf_prim : f.IsPrimitive := isPrimitive_bivarToPolyPoly_of_coeff_ne_zero hlead'
  have hf_irr : Irreducible f :=
    (MulEquiv.irreducible_iff (bivarToPolyPoly ℚ).toMulEquiv).mpr hF_irr
  have hfg_ndvd : ¬ f ∣ g := fun ⟨q, hq⟩ ↦ hndvd ⟨(bivarToPolyPoly ℚ).symm q,
    (bivarToPolyPoly ℚ).injective (by rw [map_mul, RingEquiv.apply_symm_apply]; exact hq)⟩
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hcop : IsCoprime (f.map ι) (g.map ι) :=
    ((hf_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).mp hf_irr
      ).coprime_iff_not_dvd.mpr fun h ↦
        hfg_ndvd ((hf_prim.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ)).mpr h)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  have hres_ne : f.resultant g ≠ 0 := fun h0 ↦
    Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hcop (by
      have h1 := Polynomial.resultant_map_map f g f.natDegree g.natDegree ι
      have hd1 := Polynomial.natDegree_map_eq_of_injective hι_inj f
      have hd2 := Polynomial.natDegree_map_eq_of_injective hι_inj g
      change (f.map ι).resultant (g.map ι) (f.map ι).natDegree (g.map ι).natDegree = 0
      rw [hd1, hd2, h1, h0, map_zero])
  set R : Polynomial ℚ := f.resultant g
  have hR_deg : R.natDegree ≤ 2 * d * D := by
    have hbound := natDegree_sylvester_det_le f g f.natDegree g.natDegree d D
      (fun k ↦ (natDegree_coeff_bivarToPolyPoly_le F k).trans hF_deg.le)
      (fun k ↦ (natDegree_coeff_bivarToPolyPoly_le G k).trans hG_deg)
    calc R.natDegree ≤ g.natDegree * d + f.natDegree * D := hbound
      _ ≤ D * d + d * D := Nat.add_le_add (Nat.mul_le_mul_right d hg_deg) (by rw [hf_deg])
      _ = 2 * d * D := by ring
  set Z := S.filter fun p ↦ F.eval ![p.1, p.2] = 0 ∧ G.eval ![p.1, p.2] = 0
  set Yset : Finset ℚ := Z.image Prod.snd
  have hY_card : Yset.card ≤ 2 * d * D := by
    have hsub : Yset ⊆ R.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨hpF, hpG⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hres_ne, Polynomial.IsRoot.def]
      exact resultant_eval_eq_zero_of_common_zero F G p.1 p.2 hpF hpG
        (by rw [hf_deg]; omega) hlead'
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR_deg))
  have hfiber : ∀ y ∈ Yset, (Z.filter fun p ↦ p.2 = y).card ≤ d := fun y _ ↦ by
    set fy : Polynomial ℚ := f.map (Polynomial.evalRingHom y)
    have hfy_ne : fy ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff d) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, ← hF_deg, coeff_top_bivarToPolyPoly] at hc
      exact hlead' (by simpa using hc)
    have hfy_deg : fy.natDegree ≤ d := Polynomial.natDegree_map_le.trans (by rw [hf_deg])
    have hinj : Set.InjOn Prod.fst (Z.filter fun p ↦ p.2 = y : Set (ℚ × ℚ)) := fun p₁ hp₁ p₂ hp₂ h ↦
      Prod.ext h ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    have hsub : (Z.filter fun p ↦ p.2 = y).image Prod.fst ⊆ fy.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpZ, hpy⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfy_ne, Polynomial.IsRoot.def]
      simpa [fy, f] using (eval_bivarToPolyPoly F p.1 y).trans
        (by rw [← hpy]; exact (Finset.mem_filter.mp hpZ).2.1)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fy).trans hfy_deg))
  calc Z.card
    _ = ∑ y ∈ Yset, (Z.filter fun p ↦ p.2 = y).card :=
        Finset.card_eq_sum_card_fiberwise fun p hp ↦ Finset.mem_image_of_mem Prod.snd hp
    _ ≤ ∑ _y ∈ Yset, d := Finset.sum_le_sum hfiber
    _ = Yset.card * d := by simp
    _ ≤ (2 * d * D) * d := Nat.mul_le_mul_right d hY_card
    _ = 2 * d ^ 2 * D := by ring

/-- **Singular-Point Bound**: for an irreducible `F : MvPolynomial (Fin 2) ℚ` of total degree
`d ≥ 1` with nonzero `X 0 ^ d` coefficient, the number of points in any finite set `S` where both
`F` and `pderiv 0 F` vanish is at most `2 * d ^ 3`. -/
theorem card_singular_zeros_le_of_irreducible
    {F : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hF_irr : Irreducible F) (hF_deg : F.totalDegree = d) (hd : 1 ≤ d)
    (hlead : F.coeff (Finsupp.single 0 d) ≠ 0) (S : Finset (ℚ × ℚ)) :
    (S.filter fun p ↦ F.eval ![p.1, p.2] = 0 ∧ (pderiv 0 F).eval ![p.1, p.2] = 0).card ≤
      2 * d ^ 3 := by
  have hp_lt : (pderiv 0 F).totalDegree < d := by
    rw [totalDegree]
    refine (Finset.sup_lt_iff (show ⊥ < d from Nat.pos_of_ne_zero (by omega))).mpr fun m hm ↦ ?_
    have hcoeff : (pderiv 0 F).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hcoeff
    have hmem : m + Finsupp.single 0 1 ∈ F.support :=
      mem_support_iff.mpr fun h0 ↦ hcoeff (by simp [h0])
    have hle := le_totalDegree hmem
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, hF_deg] at hle
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at hle
    omega
  have hp_ne : pderiv 0 F ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 (d - 1))) h0
    rw [AddMonoidAlgebra.coeff_zero, coeff_pderiv] at hc
    have hadd : Finsupp.single (0 : Fin 2) (d - 1) + Finsupp.single 0 1 = Finsupp.single 0 d := by
      ext i; fin_cases i
      · simp; omega
      · simp
    rw [hadd] at hc
    have hd_ne : ((Finsupp.single (0 : Fin 2) (d - 1) 0 : ℚ) + 1) ≠ 0 := by
      have : (Finsupp.single (0 : Fin 2) (d - 1) 0 : ℚ) + 1 = (d : ℚ) := by
        simp; norm_cast; omega
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    exact (mul_ne_zero hlead hd_ne) hc
  have hndvd : ¬ F ∣ pderiv 0 F := fun ⟨Q, hQ⟩ ↦ by
    have hQ0 : Q ≠ 0 := fun h0 ↦ hp_ne (by rw [hQ, h0, mul_zero])
    have hdeg_mul := totalDegree_mul_of_isDomain hF_irr.ne_zero hQ0
    rw [← hQ, hF_deg] at hdeg_mul; omega
  calc (S.filter fun p ↦ F.eval ![p.1, p.2] = 0 ∧ (pderiv 0 F).eval ![p.1, p.2] = 0).card
    _ ≤ 2 * d ^ 2 * d :=
        card_common_zeros_le_of_irreducible_not_dvd hF_irr hF_deg hd hlead hp_lt.le hndvd S
    _ = 2 * d ^ 3 := by ring

/-- **Non-divisibility by `X 0`-degree**: if `F : MvPolynomial (Fin 2) ℚ` has nonzero `X 0 ^ r`
coefficient and `G ≠ 0` only uses monomials with `m 0 < r`, then `¬ F ∣ G`. -/
theorem not_dvd_of_support_X_zero_lt {F G : MvPolynomial (Fin 2) ℚ} {r : ℕ}
    (hlead : F.coeff (Finsupp.single 0 r) ≠ 0) (hG_ne : G ≠ 0)
    (hG_supp : ∀ m ∈ G.support, m 0 < r) : ¬ F ∣ G := by
  rintro ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := fun h0 ↦ hG_ne (by rw [hQ, h0, mul_zero])
  set f := bivarToPolyPoly ℚ F
  set g := bivarToPolyPoly ℚ G
  set q := bivarToPolyPoly ℚ Q
  have hf_ne : f ≠ 0 := fun h0 ↦ hlead (by
    rw [(bivarToPolyPoly ℚ).map_eq_zero_iff.mp h0]; simp)
  have hq_ne : q ≠ 0 := fun h0 ↦ hQ0 ((bivarToPolyPoly ℚ).map_eq_zero_iff.mp h0)
  have hf_deg : r ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hlead (by
    have := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h0
    rw [Polynomial.coeff_zero, coeff_coeff_bivarToPolyPoly] at this
    simpa using this)
  have hr_pos : 0 < r := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr hG_ne
    have := hG_supp m hm; omega
  have hg_lt : g.natDegree < r := by
    refine lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun a ha ↦ ?_)
      (Nat.sub_lt hr_pos zero_lt_one)
    ext b; rw [coeff_coeff_bivarToPolyPoly, Polynomial.coeff_zero]
    by_contra hne
    have hlt := hG_supp _ (mem_support_iff.mpr hne)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at hlt
    omega
  have hmul : g.natDegree = f.natDegree + q.natDegree := by
    rw [show g = f * q by rw [← map_mul, ← hQ], Polynomial.natDegree_mul hf_ne hq_ne]
  omega

/-- **Irreducibility of graphs `X 1 - P(X 0)`**: for any univariate polynomial `P : ℚ[X]`,
`X 1 - aeval (X 0) P` is irreducible in `MvPolynomial (Fin 2) ℚ`. -/
theorem irreducible_X_sub_poly (P : Polynomial ℚ) :
    Irreducible (X (1 : Fin 2) - Polynomial.aeval (X (0 : Fin 2)) P : MvPolynomial (Fin 2) ℚ) := by
  let swap : MvPolynomial (Fin 2) ℚ ≃+* MvPolynomial (Fin 2) ℚ :=
    (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
  let e : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ) :=
    swap.trans (bivarToPolyPoly ℚ)
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  have himg : e (X (1 : Fin 2) - Polynomial.aeval (X (0 : Fin 2)) P) =
      Polynomial.X - Polynomial.C P := by
    rw [map_sub]
    have h1 : e (X (1 : Fin 2)) = Polynomial.X := by
      change bivarToPolyPoly ℚ (rename (Equiv.swap 0 1) (X 1)) = Polynomial.X
      rw [rename_X, Equiv.swap_apply_right, bivarToPolyPoly_X_zero]
    have h2 : e (Polynomial.aeval (X (0 : Fin 2)) P) = Polynomial.C P := by
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial n a =>
        simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, map_pow]
        have hC : e (C a) = Polynomial.C (Polynomial.C a) := by
          change bivarToPolyPoly ℚ (rename (Equiv.swap 0 1) (C a)) = _
          rw [rename_C, bivarToPolyPoly_C]
        have hX0 : e (X (0 : Fin 2)) = Polynomial.C Polynomial.X := by
          change bivarToPolyPoly ℚ (rename (Equiv.swap 0 1) (X 0)) = _
          rw [rename_X, Equiv.swap_apply_left, bivarToPolyPoly_X_one]
        rw [hC, hX0, ← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [h1, h2]
  change Irreducible (e (X (1 : Fin 2) - Polynomial.aeval (X (0 : Fin 2)) P))
  rw [himg]
  have hmon : (Polynomial.X - Polynomial.C P).Monic := Polynomial.monic_X_sub_C P
  have hdeg1 : (Polynomial.X - Polynomial.C P).natDegree = 1 := Polynomial.natDegree_X_sub_C P
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · rcases isUnit_iff_exists_inv.mp hu with ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h0 ↦ by simp [h0] at hq
    have hd := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hmon.ne_zero hq0, hdeg1, Polynomial.natDegree_one] at hd; omega
  · have ha0 : a ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, mul_zero])
    have hds := congrArg Polynomial.natDegree hab
    rw [Polynomial.natDegree_mul ha0 hb0, hdeg1] at hds
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
    rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha | hb
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr
        (isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, by
          have : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, ha]
          rw [this]; exact hlc⟩)
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
      exact Polynomial.isUnit_C.mpr
        (isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by
          have : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hb]
          rw [this, mul_comm]; exact hlc⟩)

end ResultantBezout

/-! ### Part 2: Coordinate Shear and Primitive Integer Normalization -/

section ShearAndNormalization

private noncomputable def shearEquiv {R : Type*} [CommRing R] (c : R) :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom
    (aeval ![X 0, X 1 + C c * X 0])
    (aeval ![X 0, X 1 - C c * X 0])
    (by ext i; fin_cases i <;> simp [map_sub, map_mul])
    (by ext i; fin_cases i <;> simp [map_add, map_mul])

private lemma eval_shearEquiv {R : Type*} [CommRing R] (c : R)
    (F : MvPolynomial (Fin 2) R) (x y : R) :
    (shearEquiv c F).eval ![x, y] = F.eval ![x, y + c * x] := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [shearEquiv]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, eval_mul, eval_mul, hp]; congr 1; fin_cases i <;> simp [shearEquiv]

private lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  change (monomial (Finsupp.single i 1) (1 : R)).totalDegree ≤ 1
  exact (totalDegree_monomial_le (Finsupp.single i 1) (1 : R)).trans (by simp)

private lemma totalDegree_shearEquiv_le {R : Type*} [CommRing R] (c : R)
    (F : MvPolynomial (Fin 2) R) :
    (shearEquiv c F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine totalDegree_sum_le F.support _ F.totalDegree fun m hm ↦ ?_
  have h1 : shearEquiv c (monomial m (F.coeff m)) =
      C (F.coeff m) * (X (0 : Fin 2)) ^ (m 0) * (X (1 : Fin 2) + C c * X (0 : Fin 2)) ^ (m 1) := by
    simp only [shearEquiv, AlgEquiv.ofAlgHom_apply, aeval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [h1]
  have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := totalDegree_X_le_one 0
  have hdeg_lin : (X (1 : Fin 2) + C c * X (0 : Fin 2)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans
      (max_le (totalDegree_X_le_one 1)
        ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hx0)))
  calc (C (F.coeff m) * (X (0 : Fin 2)) ^ m 0 *
        (X (1 : Fin 2) + C c * X (0 : Fin 2)) ^ m 1).totalDegree
    _ ≤ (C (F.coeff m) * (X (0 : Fin 2)) ^ m 0).totalDegree +
          ((X (1 : Fin 2) + C c * X (0 : Fin 2)) ^ m 1).totalDegree := totalDegree_mul _ _
    _ ≤ ((C (F.coeff m)).totalDegree + ((X (0 : Fin 2)) ^ m 0).totalDegree) +
          m 1 * (X (1 : Fin 2) + C c * X (0 : Fin 2)).totalDegree :=
        Nat.add_le_add (totalDegree_mul _ _) (totalDegree_pow _ _)
    _ ≤ (0 + m 0 * (X (0 : Fin 2) : MvPolynomial (Fin 2) R).totalDegree) + m 1 * 1 :=
        Nat.add_le_add (Nat.add_le_add (by simp) (totalDegree_pow _ _))
          (Nat.mul_le_mul_left _ hdeg_lin)
    _ ≤ m 0 + m 1 := by nlinarith
    _ = m.sum (fun _ e ↦ e) := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    _ ≤ F.totalDegree := le_totalDegree hm

private lemma totalDegree_shearEquiv {R : Type*} [CommRing R] (c : R)
    (F : MvPolynomial (Fin 2) R) : (shearEquiv c F).totalDegree = F.totalDegree := by
  refine le_antisymm (totalDegree_shearEquiv_le c F) ?_
  have hback : ∀ p : MvPolynomial (Fin 2) R, shearEquiv (-c) (shearEquiv c p) = p := fun p ↦ by
    induction p using MvPolynomial.induction_on with
    | C r => simp [shearEquiv]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]; congr 1
      fin_cases i
      · simp [shearEquiv]
      · simp [shearEquiv, map_neg]
  calc F.totalDegree = (shearEquiv (-c) (shearEquiv c F)).totalDegree := by rw [hback F]
    _ ≤ (shearEquiv c F).totalDegree := totalDegree_shearEquiv_le (-c) _

private lemma coeff_top_shearEquiv {R : Type*} [CommRing R] (c : R)
    (F : MvPolynomial (Fin 2) R) :
    (shearEquiv c F).coeff (Finsupp.single 0 F.totalDegree) =
      ∑ m ∈ F.support.filter (fun m ↦ m 0 + m 1 = F.totalDegree), F.coeff m * c ^ (m 1) := by
  classical
  set d := F.totalDegree
  let ev0 : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R := aeval ![Polynomial.X, 0]
  have hev0_coeff : ∀ G : MvPolynomial (Fin 2) R,
      (ev0 G).coeff d = G.coeff (Finsupp.single 0 d) := by
    intro G
    induction G using MvPolynomial.induction_on' with
    | monomial m r =>
      have hm : ev0 (monomial m r) =
          Polynomial.C r * Polynomial.X ^ m 0 * (0 : Polynomial R) ^ m 1 := by
        simp [ev0, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, mul_assoc]
      rw [hm, coeff_monomial]
      by_cases hm1 : m 1 = 0
      · rw [hm1, pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs with h1 h2 h2
        · simp
        · exfalso; apply h2; ext i; fin_cases i <;> simp [h1, hm1]
        · exfalso; apply h1; simpa using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h2).symm
        · simp
      · rw [zero_pow hm1, mul_zero, Polynomial.coeff_zero]
        have hne : m ≠ Finsupp.single 0 d := fun h ↦
          hm1 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
        simp [hne]
    | add p q hp hq =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  have hev0_comp : ∀ G : MvPolynomial (Fin 2) R,
      ev0 (shearEquiv c G) = aeval ![Polynomial.X, Polynomial.C c * Polynomial.X] G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C r => simp [ev0, shearEquiv]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]; congr 1
      fin_cases i <;> simp [ev0, shearEquiv]
  rw [← hev0_coeff, hev0_comp F]
  conv_lhs => rw [F.as_sum, map_sum]
  change (Polynomial.lcoeff R d) _ = _
  rw [map_sum]
  have hterm : ∀ m ∈ F.support,
      ((Polynomial.lcoeff R d)
        (aeval ![Polynomial.X, Polynomial.C c * Polynomial.X] (monomial m (F.coeff m)))) =
        if m 0 + m 1 = d then F.coeff m * c ^ (m 1) else 0 := fun m _ ↦ by
    have hm : aeval ![Polynomial.X, Polynomial.C c * Polynomial.X] (monomial m (F.coeff m)) =
        Polynomial.C (F.coeff m * c ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_pow, ← Polynomial.C_pow, map_mul, pow_add]
      ring
    rw [hm, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : m 0 + m 1 = d
    · simp [h]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

private lemma exists_primitive_int_multiple {F₁ : MvPolynomial (Fin 2) ℚ} (hF₁_ne : F₁ ≠ 0) :
    ∃ (Fint : MvPolynomial (Fin 2) ℤ) (q : ℚ), q ≠ 0 ∧
      Fint.map (Int.castRingHom ℚ) = C q * F₁ ∧
      (∀ k : ℤ, (∀ m, k ∣ Fint.coeff m) → IsUnit k) := by
  classical
  let L : ℕ := ∏ m ∈ F₁.support, (F₁.coeff m).den
  have hL_pos : 0 < L := Finset.prod_pos fun m _ ↦ Rat.den_pos _
  have hL_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hcoeff_int : ∀ m, ∃ z : ℤ, (z : ℚ) = (L : ℚ) * F₁.coeff m := fun m ↦ by
    by_cases hm : m ∈ F₁.support
    · rcases Finset.dvd_prod_of_mem (fun n ↦ (F₁.coeff n).den) hm with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (F₁.coeff m).num, ?_⟩
      have hratQ : (F₁.coeff m) * ((F₁.coeff m).den : ℚ) = ((F₁.coeff m).num : ℚ) := by
        exact_mod_cast Rat.mul_den_eq_num (F₁.coeff m)
      have hL_eq : L = (F₁.coeff m).den * k := hk
      rw [hL_eq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm ((F₁.coeff m).den : ℚ),
        mul_assoc, mul_comm ((F₁.coeff m).den : ℚ), hratQ]
    · exact ⟨0, by rw [notMem_support_iff.mp hm, mul_zero, Int.cast_zero]⟩
  let F_int : MvPolynomial (Fin 2) ℤ := ∑ m ∈ F₁.support, monomial m (hcoeff_int m).choose
  have hF_int_coeff : ∀ m, ((F_int.coeff m : ℤ) : ℚ) = (L : ℚ) * F₁.coeff m := fun m ↦ by
    rw [coeff_sum]
    by_cases hm : m ∈ F₁.support
    · rw [Finset.sum_eq_single m (fun n _ hne ↦ by
          rw [coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))])
        (fun hnot ↦ False.elim (hnot hm)), coeff_monomial,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      exact (hcoeff_int m).choose_spec
    · rw [Finset.sum_eq_zero fun n hn ↦ by
        rw [coeff_monomial]
        split_ifs with heq
        · exact False.elim (hm (heq ▸ hn))
        · rfl,
        notMem_support_iff.mp hm, mul_zero, Int.cast_zero]
  have hF_int_map : F_int.map (Int.castRingHom ℚ) = C (L : ℚ) * F₁ := by
    ext m; rw [coeff_map, coeff_C_mul]; exact hF_int_coeff m
  have hF_int_ne : F_int ≠ 0 := fun h0 ↦ by
    have h1 : C (L : ℚ) * F₁ = 0 := by
      have := congrArg (map (Int.castRingHom ℚ)) h0; rwa [map_zero, hF_int_map] at this
    rcases mul_eq_zero.mp h1 with hC | hF0
    · exact hL_ne (C_eq_zero.mp hC)
    · exact hF₁_ne hF0
  let g : ℕ := F_int.support.gcd fun m ↦ (F_int.coeff m).natAbs
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ hF_int_ne (by
    ext m; rw [AddMonoidAlgebra.coeff_zero]
    by_cases hm : m ∈ F_int.support
    · have hdvd : g ∣ (F_int.coeff m).natAbs := Finset.gcd_dvd hm
      rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd; exact hdvd
    · exact notMem_support_iff.mp hm)
  have hg_dvd : ∀ m, (g : ℤ) ∣ F_int.coeff m := fun m ↦ by
    by_cases hm : m ∈ F_int.support
    · exact Int.natCast_dvd.mpr (Finset.gcd_dvd hm)
    · rw [notMem_support_iff.mp hm]; exact dvd_zero _
  let Fint : MvPolynomial (Fin 2) ℤ := ∑ m ∈ F_int.support, monomial m (F_int.coeff m / (g : ℤ))
  have hFint_coeff : ∀ m, Fint.coeff m = F_int.coeff m / (g : ℤ) := fun m ↦ by
    rw [coeff_sum]
    by_cases hm : m ∈ F_int.support
    · rw [Finset.sum_eq_single m (fun n _ hne ↦ by
          rw [coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))])
        (fun hnot ↦ False.elim (hnot hm)), coeff_monomial,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    · rw [Finset.sum_eq_zero fun n hn ↦ by
        rw [coeff_monomial]
        split_ifs with heq
        · exact False.elim (hm (heq ▸ hn))
        · rfl,
        notMem_support_iff.mp hm, Int.zero_ediv]
  have hFint_mul : C (g : ℤ) * Fint = F_int := by
    ext m; rw [coeff_C_mul, hFint_coeff]; exact Int.mul_ediv_cancel' (hg_dvd m)
  have hg_neQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hFint_map : Fint.map (Int.castRingHom ℚ) = C ((L : ℚ) / (g : ℚ)) * F₁ := by
    have h1 : C (g : ℚ) * Fint.map (Int.castRingHom ℚ) = C (L : ℚ) * F₁ := by
      simpa [map_mul, map_C, hF_int_map] using congrArg (map (Int.castRingHom ℚ)) hFint_mul
    have hunit : C ((g : ℚ)⁻¹) * (C (g : ℚ) * Fint.map (Int.castRingHom ℚ)) =
        Fint.map (Int.castRingHom ℚ) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hg_neQ, map_one, one_mul]
    rw [← hunit, h1, ← mul_assoc, ← map_mul]; congr 2; simp [div_eq_inv_mul]
  refine ⟨Fint, (L : ℚ) / (g : ℚ), div_ne_zero hL_ne hg_neQ, hFint_map, fun k hk ↦ ?_⟩
  have hkdvd : ∀ m ∈ F_int.support, k.natAbs * g ∣ (F_int.coeff m).natAbs := fun m _ ↦ by
    rcases hk m with ⟨q, hq⟩
    have hmul : F_int.coeff m = (g : ℤ) * (k * q) := by
      have := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff m) hFint_mul
      rw [coeff_C_mul, hq] at this; exact this.symm
    refine ⟨q.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hmul
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs; rw [habs]; ring
  rcases Finset.dvd_gcd hkdvd with ⟨q, hq⟩
  exact Int.isUnit_iff_natAbs_eq.mpr
    (Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)))

/-- **Coordinate Shear & Primitive Integer Normalization**: given an irreducible
`F : MvPolynomial (Fin 2) ℚ` of total degree `d`, there exist an integer shear parameter `c ≤ d`
and a primitive integer polynomial `Fint : MvPolynomial (Fin 2) ℤ` such that:
1. `Fint.totalDegree = d` and `Fint.coeff (Finsupp.single 0 d) ≠ 0`;
2. `Fint.map (Int.castRingHom ℚ)` is irreducible;
3. `Fint` is primitive (`∀ k : ℤ, (∀ m, k ∣ Fint.coeff m) → IsUnit k`);
4. for every `x y : ℚ`,
   `F.eval ![x, y] = 0 ↔ (Fint.map (Int.castRingHom ℚ)).eval ![x, y - c * x] = 0`. -/
theorem exists_shear_primitive_int {F : MvPolynomial (Fin 2) ℚ} {d : ℕ}
    (hF_irr : Irreducible F) (hF_deg : F.totalDegree = d) :
    ∃ (c : ℕ) (Fint : MvPolynomial (Fin 2) ℤ),
      c ≤ d ∧
      Fint.totalDegree = d ∧
      Fint.coeff (Finsupp.single 0 d) ≠ 0 ∧
      Irreducible (Fint.map (Int.castRingHom ℚ)) ∧
      (∀ k : ℤ, (∀ m, k ∣ Fint.coeff m) → IsUnit k) ∧
      (∀ x y : ℚ, F.eval ![x, y] = 0 ↔
        (Fint.map (Int.castRingHom ℚ)).eval ![x, y - (c : ℚ) * x] = 0) := by
  classical
  let topSet := F.support.filter fun m ↦ m 0 + m 1 = d
  let topPoly : Polynomial ℚ := ∑ m ∈ topSet, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 1)
  have htop_ne : topPoly ≠ 0 := by
    obtain ⟨m₀, hm₀, hm₀_deg⟩ := Finset.exists_mem_eq_sup F.support
      (support_nonempty.mpr hF_irr.ne_zero) (fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e)
    have hm₀_sum : m₀ 0 + m₀ 1 = d := by
      have h1 : m₀.sum (fun _ e ↦ e) = d := by rw [← hF_deg, totalDegree]; exact hm₀_deg.symm
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h1
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff (m₀ 1)) h0
    rw [Polynomial.coeff_zero] at hc
    change (Polynomial.lcoeff ℚ (m₀ 1))
        (∑ m ∈ topSet, Polynomial.C (F.coeff m) * Polynomial.X ^ m 1) = 0 at hc
    rw [map_sum] at hc; simp only [Polynomial.lcoeff_apply] at hc
    have hsingle : ∑ m ∈ topSet,
        (Polynomial.C (F.coeff m) * Polynomial.X ^ m 1).coeff (m₀ 1) = F.coeff m₀ := by
      rw [Finset.sum_eq_single m₀]
      · simp
      · intro m hm hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hm_sum : m 0 + m 1 = d := (Finset.mem_filter.mp hm).2
        have h1ne : m₀ 1 ≠ m 1 := fun h1 ↦ hne (by
          ext i; fin_cases i
          · change m 0 = m₀ 0; omega
          · exact h1.symm)
        simp [h1ne]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hm₀, hm₀_sum⟩))
    rw [hsingle] at hc; exact (mem_support_iff.mp hm₀) hc
  have htop_deg : topPoly.natDegree ≤ d :=
    natDegree_sum_le_of_forall topSet _ d fun m hm ↦ by
      have hm_sum : m 0 + m 1 = d := (Finset.mem_filter.mp hm).2
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
  have hexists_c : ∃ c ∈ Finset.range (d + 1), topPoly.eval (c : ℚ) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : (Finset.range (d + 1)).image (Nat.cast : ℕ → ℚ) ⊆ topPoly.roots.toFinset := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨c, hc, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots htop_ne, Polynomial.IsRoot.def]
      exact hall c hc
    have hcard : d + 1 ≤ topPoly.natDegree := by
      rw [← Finset.card_range (d + 1),
        ← Finset.card_image_of_injective _ (Nat.cast_injective (R := ℚ))]
      exact (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' topPoly))
    omega
  rcases hexists_c with ⟨c, hc_mem, hc_ne⟩
  set F₁ : MvPolynomial (Fin 2) ℚ := shearEquiv (c : ℚ) F
  have hF₁_deg : F₁.totalDegree = d := (totalDegree_shearEquiv (c : ℚ) F).trans hF_deg
  have hF₁_irr : Irreducible F₁ :=
    (MulEquiv.irreducible_iff (shearEquiv (c : ℚ)).toMulEquiv).mpr hF_irr
  have hF₁_lead : F₁.coeff (Finsupp.single 0 d) ≠ 0 := by
    rw [← hF_deg, coeff_top_shearEquiv, hF_deg]
    have heval : topPoly.eval (c : ℚ) = ∑ m ∈ topSet, F.coeff m * (c : ℚ) ^ (m 1) := by
      change Polynomial.evalRingHom (c : ℚ) _ = _
      rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp
    rwa [← heval]
  obtain ⟨Fint, q, hq_ne, hFint_map, hFint_prim⟩ := exists_primitive_int_multiple hF₁_irr.ne_zero
  have hFint_irr : Irreducible (Fint.map (Int.castRingHom ℚ)) := by
    rw [hFint_map, mul_comm]
    exact (associated_mul_unit_left F₁ _ ((isUnit_iff_ne_zero.mpr hq_ne).map C)).irreducible_iff.mpr
      hF₁_irr
  have hsupp_eq : Fint.support = F₁.support := by
    ext m; simp only [mem_support_iff, ne_eq]
    have hc : ((Fint.coeff m : ℤ) : ℚ) = q * F₁.coeff m := by
      simpa [coeff_map, coeff_C_mul] using
        congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff m) hFint_map
    exact ⟨fun hne h0 ↦ hne (Int.cast_eq_zero.mp (by rw [hc, h0, mul_zero])),
      fun hne h0 ↦ hne ((mul_eq_zero.mp (by rw [← hc, h0, Int.cast_zero])).resolve_left hq_ne)⟩
  refine ⟨c, Fint, Nat.lt_succ_iff.mp (Finset.mem_range.mp hc_mem),
    by rw [totalDegree, hsupp_eq, ← totalDegree, hF₁_deg],
    by rw [← mem_support_iff, hsupp_eq, mem_support_iff]; exact hF₁_lead,
    hFint_irr, hFint_prim, fun x y ↦ ?_⟩
  rw [hFint_map, eval_mul, eval_C, mul_eq_zero]
  simp only [hq_ne, false_or]
  have hev := eval_shearEquiv (c : ℚ) F x (y - (c : ℚ) * x)
  rw [show y - (c : ℚ) * x + (c : ℚ) * x = y by ring] at hev; rw [hev]

end ShearAndNormalization

/-! ### Part 3: Affine 2-Variable `p`-Adic Hensel--Taylor Determinant Divisibility -/

section AffineHenselDet

/-- **Affine 2-Variable Hensel--Taylor Determinant Divisibility**: let `p` be a prime,
`F : MvPolynomial (Fin 2) ℤ`, `(x₀, y₀) : ℤ × ℤ` with `¬ (p : ℤ) ∣ (pderiv 0 F)(x₀, y₀)`, and
let `P : Fin s → ℤ × ℤ` be `s` integer zeros of `F` congruent to `(x₀, y₀)` modulo `p`. Then for
any `s` polynomials `m : Fin s → MvPolynomial (Fin 2) ℤ`,
`(p : ℤ) ^ (s * (s - 1) / 2) ∣ Matrix.det (Matrix.of fun i j ↦ (m j).eval ![(P i).1, (P i).2])`. -/
theorem prime_pow_dvd_det_of_smooth_mod {p s : ℕ} (hp : p.Prime)
    (F : MvPolynomial (Fin 2) ℤ) (x₀ y₀ : ℤ)
    (hsmooth : ¬ (p : ℤ) ∣ (pderiv 0 F).eval ![x₀, y₀])
    (P : Fin s → ℤ × ℤ)
    (hF : ∀ i, F.eval ![(P i).1, (P i).2] = 0)
    (hres : ∀ i, (p : ℤ) ∣ (P i).1 - x₀ ∧ (p : ℤ) ∣ (P i).2 - y₀)
    (m : Fin s → MvPolynomial (Fin 2) ℤ) :
    (p : ℤ) ^ (s * (s - 1) / 2) ∣
      (Matrix.of fun i j ↦ (m j).eval ![(P i).1, (P i).2]).det := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
  set K : ℕ := s * (s - 1) / 2
  by_cases hK0 : K = 0
  · rw [hK0, pow_zero]; exact one_dvd _
  let R := ZMod (p ^ K)
  let π : ℤ →+* R := Int.castRingHom R
  let 𝔪 : Ideal R := Ideal.span {(p : R)}
  let i₀ : Fin s := ⟨0, hs1⟩
  let a₀ : Fin 3 → R := ![π (P i₀).1, π (P i₀).2, 1]
  let a : Fin s → Fin 3 → R := fun i ↦ ![π (P i).1, π (P i).2, 1]
  let emb : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 3) R :=
    eval₂Hom (C.comp π) ![X 0, X 1]
  have hemb_eval : ∀ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ),
      eval ![π u, π v, 1] (emb G) = π (G.eval ![u, v]) := fun G u v ↦ by
    induction G using MvPolynomial.induction_on with
    | C r => simp [emb]
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | mul_X f idx hf =>
      rw [map_mul, eval_mul, eval_mul, map_mul, hf]
      congr 1; fin_cases idx <;> simp [emb]
  have hemb_pderiv0 : ∀ G : MvPolynomial (Fin 2) ℤ, pderiv 0 (emb G) = emb (pderiv 0 G) := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C r => simp [emb]
    | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
    | mul_X f idx hf =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, hf]
      fin_cases idx <;> simp [emb]
  have hunit : IsUnit (eval a₀ (pderiv 0 (emb F))) := by
    rw [hemb_pderiv0 F, hemb_eval]
    have hndvd_p : ¬ (p : ℤ) ∣ (pderiv 0 F).eval ![(P i₀).1, (P i₀).2] := fun hdvd ↦ hsmooth (by
      have hcong : (p : ℤ) ∣
          (pderiv 0 F).eval ![(P i₀).1, (P i₀).2] - (pderiv 0 F).eval ![x₀, y₀] := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
        have h1 : ((P i₀).1 : ZMod p) = (x₀ : ZMod p) := by
          rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (hres i₀).1
        have h2 : ((P i₀).2 : ZMod p) = (y₀ : ZMod p) := by
          rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (hres i₀).2
        have hmap : ∀ G : MvPolynomial (Fin 2) ℤ,
            ((G.eval ![(P i₀).1, (P i₀).2] : ℤ) : ZMod p) = ((G.eval ![x₀, y₀] : ℤ) : ZMod p) := by
          intro G
          induction G using MvPolynomial.induction_on with
          | C r => simp
          | add f g hf hg => simp [map_add, hf, hg]
          | mul_X f idx hf =>
            simp only [eval_mul, eval_X, Int.cast_mul]; rw [hf]; fin_cases idx <;> simp [h1, h2]
        exact hmap (pderiv 0 F)
      simpa using dvd_sub hdvd hcong)
    set val : ℤ := (pderiv 0 F).eval ![(P i₀).1, (P i₀).2]
    have hcop_int : IsCoprime val (p ^ K : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs]
      simpa using ((hp.coprime_iff_not_dvd.mpr fun h ↦
        hndvd_p (Int.natCast_dvd.mpr h)).symm).pow_right K
    rcases hcop_int with ⟨u, v, huv⟩
    refine isUnit_iff_exists_inv.mpr ⟨π u, ?_⟩
    have h1 := congrArg π huv
    simp only [map_add, map_mul, map_one, map_pow] at h1
    have hpK0 : (π p) ^ K = 0 := by
      change ((p : ℤ) : ZMod (p ^ K)) ^ K = 0
      rw [← Int.cast_pow, ← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self]
    rw [hpK0, mul_zero, add_zero, mul_comm] at h1; exact h1
  have hπp_mem : π (p : ℤ) ∈ 𝔪 := by
    have heq : π (p : ℤ) = (p : R) := by simp [π]
    rw [heq]; exact Ideal.subset_span rfl
  have hres_a : ∀ i (j : Fin 3), a i j - a₀ j ∈ 𝔪 := fun i j ↦ by
    fin_cases j
    · rcases (by simpa using dvd_sub (hres i).1 (hres i₀).1 : (p : ℤ) ∣ (P i).1 - (P i₀).1) with
        ⟨q, hq⟩
      change π (P i).1 - π (P i₀).1 ∈ 𝔪; rw [← map_sub, hq, map_mul]
      exact Ideal.mul_mem_right (π q) 𝔪 hπp_mem
    · rcases (by simpa using dvd_sub (hres i).2 (hres i₀).2 : (p : ℤ) ∣ (P i).2 - (P i₀).2) with
        ⟨q, hq⟩
      change π (P i).2 - π (P i₀).2 ∈ 𝔪; rw [← map_sub, hq, map_mul]
      exact Ideal.mul_mem_right (π q) 𝔪 hπp_mem
    · change (1 : R) - 1 ∈ 𝔪; simp
  have hdet_mem := NumberField.eval_det_mem_ideal_pow_of_smooth_residue (R := R)
    (n := 1) (k := s - 1) (s := s) 𝔪 (by rw [Nat.choose_one_right]; omega)
    (emb F) (x₀ := a₀) (x := a) (k₁ := (2 : Fin 3)) (by decide)
    (by rw [hemb_eval, hF i₀, map_zero]) (fun i ↦ by rw [hemb_eval, hF i, map_zero])
    rfl (fun _ ↦ rfl) hres_a hunit (fun j ↦ emb (m j))
  rw [show 1 * ((s - 1) + 1).choose 2 = K by
    rw [one_mul, Nat.sub_add_cancel hs1, Nat.choose_two_right]] at hdet_mem
  have h𝔪K : 𝔪 ^ K = ⊥ := by
    have hpK0 : (p : R) ^ K = 0 := by
      change ((p : ZMod (p ^ K))) ^ K = 0; rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [Ideal.span_singleton_pow, hpK0, Ideal.span_singleton_eq_bot]
  rw [h𝔪K, Ideal.mem_bot] at hdet_mem
  have hmap_det : π (Matrix.of fun i j ↦ (m j).eval ![(P i).1, (P i).2]).det = 0 := by
    rw [RingHom.map_det]
    convert hdet_mem using 2
    ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (hemb_eval (m j) (P i).1 (P i).2).symm
  simpa [K] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ K)).mp hmap_det

/-- Elementary Leibniz upper bound on the determinant of an `s × s` integer matrix with column
bounds `|M i j| ≤ B j`. -/
theorem det_int_abs_le {s : ℕ} (M : Matrix (Fin s) (Fin s) ℤ) (B : Fin s → ℕ)
    (hB : ∀ i j, |M i j| ≤ (B j : ℤ)) :
    |M.det| ≤ (s.factorial : ℤ) * ∏ j : Fin s, (B j : ℤ) := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin s),
      |Equiv.Perm.sign σ • ∏ j : Fin s, M (σ j) j| ≤ ∏ j : Fin s, (B j : ℤ) := fun σ ↦ by
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    change |((Equiv.Perm.sign σ : ℤ) : ℤ)| * |∏ j : Fin s, M (σ j) j| ≤ ∏ j : Fin s, (B j : ℤ)
    rw [hsign, one_mul, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hB (σ j) j)
  calc ∑ σ : Equiv.Perm (Fin s), |Equiv.Perm.sign σ • ∏ j : Fin s, M (σ j) j|
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), ∏ j : Fin s, (B j : ℤ) := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin s)) : ℤ) * ∏ j : Fin s, (B j : ℤ) := by simp
    _ = (s.factorial : ℤ) * ∏ j : Fin s, (B j : ℤ) := by rw [Fintype.card_perm, Fintype.card_fin]

end AffineHenselDet

/-! ### Part 4: Linear Algebra Helpers, Single-Bucket Auxiliary Polynomial, and Height Dichotomy -/

section LinearAlgebraAux

private lemma det_ne_zero_of_linearIndependent_rows {K : Type*} [Field K] {s : ℕ}
    {M : Matrix (Fin s) (Fin s) K} (hli : LinearIndependent K (fun i : Fin s ↦ M i)) :
    M.det ≠ 0 := by
  intro hdet0
  have hdetT : Mᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  have hnot_inj : ¬ Function.Injective (Matrix.mulVecLin Mᵀ) := fun hinj ↦ by
    have htop : LinearMap.range (Matrix.mulVecLin Mᵀ) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
        rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at h1; simp [h1])
    let e : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
      LinearEquiv.ofBijective _ ⟨hinj, fun y ↦ LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)⟩
    have hmat : LinearMap.toMatrix (Pi.basisFun K (Fin s)) (Pi.basisFun K (Fin s))
        (e : (Fin s → K) →ₗ[K] (Fin s → K)) = Mᵀ := by ext i j; simp [e]
    exact (hmat ▸ e.isUnit_det (Pi.basisFun K (Fin s)) (Pi.basisFun K (Fin s))).ne_zero hdetT
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦
    hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  have hv0 : Mᵀ.mulVec v = 0 := LinearMap.mem_ker.mp hv_mem
  have hsum : ∑ i : Fin s, v i • M i = 0 := by
    funext j
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using congrFun hv0 j
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli v hsum))

private lemma finrank_ker_dual_of_span {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    (row : ι → (Fin n → K)) :
    let W := Submodule.span K (Set.range row)
    let ev : (Fin n → K) →ₗ[K] (ι → K) :=
      { toFun := fun c p ↦ ∑ j : Fin n, c j * row p j
        map_add' := fun a b ↦ by funext p; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by funext p; simp [mul_assoc, Finset.mul_sum] }
    n - Module.finrank K W ≤ Module.finrank K (LinearMap.ker ev) := by
  intro W ev
  let bW := Module.finBasis K W
  let L : (Fin n → K) →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun c k ↦ ∑ j : Fin n, c j * (bW k : Fin n → K) j
      map_add' := fun a b ↦ by funext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by funext k; simp [mul_assoc, Finset.mul_sum] }
  have hsub : LinearMap.ker L ≤ LinearMap.ker ev := by
    intro c hc; rw [LinearMap.mem_ker]; funext p
    have hpW : row p ∈ W := Submodule.subset_span ⟨p, rfl⟩
    have hrep : row p = ∑ k : Fin (Module.finrank K W),
        (bW.repr ⟨row p, hpW⟩ k) • (bW k : Fin n → K) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (bW.sum_repr ⟨row p, hpW⟩).symm
    change ∑ j : Fin n, c j * row p j = 0
    rw [hrep]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hLk : ∑ j : Fin n, c j * (bW k : Fin n → K) j = 0 :=
      congrFun (LinearMap.mem_ker.mp hc) k
    calc ∑ j : Fin n, c j * (bW.repr ⟨row p, hpW⟩ k * (bW k : Fin n → K) j)
      _ = bW.repr ⟨row p, hpW⟩ k * ∑ j : Fin n, c j * (bW k : Fin n → K) j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hLk, mul_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrng : Module.finrank K (LinearMap.range L) ≤ Module.finrank K W :=
    (Submodule.finrank_le _).trans (by simp)
  have hdom : Module.finrank K (Fin n → K) = n := by simp
  have hmono := Submodule.finrank_mono hsub
  omega

private lemma exists_linearIndependent_subfamily {K : Type*} [Field K] {n r : ℕ} {ι : Type*}
    [Finite ι] (v : ι → (Fin n → K)) (hr : r ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ f : Fin r → ι, LinearIndependent K fun i : Fin r ↦ v (f i) := by
  classical
  obtain ⟨Rset, hRsub, hRspan, hRli⟩ := exists_linearIndependent K (Set.range v)
  have hR_fin : Rset.Finite := (Set.finite_range v).subset hRsub
  let Rfin : Finset (Fin n → K) := hR_fin.toFinset
  have hRcard : r ≤ Rfin.card := by
    let W := Submodule.span K (Set.range v)
    have hW_eq : Module.finrank K W = Rfin.card := by
      let bR : Module.Basis Rfin K W :=
        Module.Basis.mk (v := fun x : Rfin ↦ ⟨x.1, Submodule.subset_span
            (hRsub ((Set.Finite.mem_toFinset hR_fin).mp x.2))⟩)
          (LinearIndependent.of_comp W.subtype
            (hRli.comp (fun x : Rfin ↦ ⟨x.1, (Set.Finite.mem_toFinset hR_fin).mp x.2⟩)
              fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)))
          (by
            rintro ⟨w, hw⟩ _
            have hmem_sub : ∀ x ∈ Submodule.span K Rset,
                ∃ hx : x ∈ W, (⟨x, hx⟩ : W) ∈
                  Submodule.span K (Set.range fun y : Rfin ↦
                    (⟨y.1, Submodule.subset_span
                      (hRsub ((Set.Finite.mem_toFinset hR_fin).mp y.2))⟩ : W)) := fun x hx ↦
              Submodule.span_induction (fun y hy ↦ ⟨Submodule.subset_span (hRsub hy),
                  Submodule.subset_span ⟨⟨y, (Set.Finite.mem_toFinset hR_fin).mpr hy⟩, rfl⟩⟩)
                ⟨Submodule.zero_mem W, Submodule.zero_mem _⟩
                (fun _ _ _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦
                  ⟨Submodule.add_mem W hx1 hy1, Submodule.add_mem _ hx2 hy2⟩)
                (fun a _ _ ⟨hx1, hx2⟩ ↦
                  ⟨Submodule.smul_mem W a hx1, Submodule.smul_mem _ a hx2⟩) hx
            exact (hmem_sub w (by rw [hRspan]; exact hw)).2)
      simpa [Fintype.card_coe] using Module.finrank_eq_card_basis bR
    change r ≤ Module.finrank K W at hr; omega
  obtain ⟨Rsub, hRsub_fin, hRsub_card⟩ := Finset.exists_subset_card_eq hRcard
  let eR : Fin r ≃ Rsub := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRsub_card])).symm
  let f : Fin r → ι := fun i ↦
    (hRsub ((Set.Finite.mem_toFinset hR_fin).mp (hRsub_fin (eR i).2))).choose
  have hf : ∀ i, v (f i) = (eR i).1 := fun i ↦
    (hRsub ((Set.Finite.mem_toFinset hR_fin).mp (hRsub_fin (eR i).2))).choose_spec
  refine ⟨f, ?_⟩
  have hEq : (fun i : Fin r ↦ v (f i)) =
      (fun x : Rset ↦ (x : Fin n → K)) ∘ (fun i : Fin r ↦
        ⟨(eR i).1, (Set.Finite.mem_toFinset hR_fin).mp (hRsub_fin (eR i).2)⟩) := funext hf
  rw [hEq]; exact hRli.comp _ fun a b hab ↦ eR.injective (Subtype.ext (Subtype.mk.inj hab))

/-- **Single-Bucket Auxiliary Polynomial**: given a finite set `B` of monomials and an enumeration
`eB : Fin s ≃ B`, if every `s × s` evaluation matrix of `B` at points of `S : Finset (ℤ × ℤ)` has
zero determinant, then there exists a nonzero polynomial `G : MvPolynomial (Fin 2) ℚ` supported
in `B` that vanishes on every point of `S`. -/
theorem exists_aux_poly_of_det_zero {s : ℕ} {B : Finset (Fin 2 →₀ ℕ)}
    (eB : Fin s ≃ B) (S : Finset (ℤ × ℤ))
    (hdet : ∀ P : Fin s → ℤ × ℤ, (∀ i, P i ∈ S) →
      (Matrix.of fun i j ↦
        (monomial (eB j).1 (1 : ℤ)).eval ![(P i).1, (P i).2]).det = 0) :
    ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ G.support ⊆ B ∧
      ∀ p ∈ S, G.eval ![(p.1 : ℚ), (p.2 : ℚ)] = 0 := by
  classical
  let row : S → (Fin s → ℚ) := fun p j ↦
    (monomial (eB j).1 (1 : ℚ)).eval ![(p.1.1 : ℚ), (p.1.2 : ℚ)]
  let ev : (Fin s → ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun c p ↦ ∑ j : Fin s, c j * row p j
      map_add' := fun a b ↦ by funext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by funext p; simp [mul_assoc, Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker ev) := by
    have hdual : s - Module.finrank ℚ (Submodule.span ℚ (Set.range row)) ≤
        Module.finrank ℚ (LinearMap.ker ev) := finrank_ker_dual_of_span row
    by_contra h0
    have hW_ge : s ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range row)) := by omega
    obtain ⟨Psub, hli⟩ := exists_linearIndependent_subfamily row hW_ge
    have hdetQ0 : (Matrix.of fun i j ↦ row (Psub i) j).det = 0 := by
      have hcast := congrArg (Int.castRingHom ℚ) (hdet (fun i ↦ (Psub i).1) (fun i ↦ (Psub i).2))
      rw [map_zero, RingHom.map_det] at hcast
      convert hcast using 2; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, row,
        eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
        Int.coe_castRingHom, Int.cast_mul, Int.cast_pow]
    exact det_ne_zero_of_linearIndependent_rows hli hdetQ0
  obtain ⟨⟨c, hc_ker⟩, hc_ne0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  have hc_ne : c ≠ 0 := fun h0 ↦ hc_ne0 (Subtype.ext h0)
  let G : MvPolynomial (Fin 2) ℚ := ∑ j : Fin s, monomial (eB j).1 (c j)
  have hG_coeff : ∀ j : Fin s, G.coeff (eB j).1 = c j := fun j ↦ by
    rw [coeff_sum, Finset.sum_eq_single j
      (fun k _ hne ↦ by
        rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦
          False.elim (hne (eB.injective (Subtype.ext h)))])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j))),
      coeff_monomial, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  refine ⟨G, fun h0 ↦ hc_ne (funext fun j ↦ by rw [← hG_coeff j, h0]; simp),
    fun m hm ↦ ?_, fun p hp ↦ ?_⟩
  · have hne : G.coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_sum] at hne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [coeff_monomial] at hj
    split_ifs at hj with heq
    · rw [← heq]; exact (eB j).2
    · exact False.elim (hj rfl)
  · have hev0 := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨p, hp⟩
    dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hev0
    rw [map_sum]; convert hev0 using 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [row, eval_monomial]

private lemma cramer_kernel_prop {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℚ)
    (hli : LinearIndependent ℚ (fun i : Fin n ↦ A i))
    {cf : Fin (n + 1) → ℚ} (hcf_ne : cf ≠ 0) (hcf_ker : ∀ i, ∑ j, A i j * cf j = 0) :
    let c_cr : Fin (n + 1) → ℚ := fun j ↦
      (-1 : ℚ) ^ (j : ℕ) * (Matrix.of fun i k : Fin n ↦ A i (j.succAbove k)).det
    ∃ q : ℚ, q ≠ 0 ∧ cf = q • c_cr := by
  classical
  intro c_cr
  let col : Fin (n + 1) → (Fin n → ℚ) := fun j i ↦ A i j
  have hcol_rank : n ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range col)) := by
    have hdual_col := finrank_ker_dual_of_span col
    have hker0 : Module.finrank ℚ (LinearMap.ker
        ({ toFun := fun u j ↦ ∑ i : Fin n, u i * col j i
           map_add' := fun a b ↦ by funext j; simp [add_mul, Finset.sum_add_distrib]
           map_smul' := fun r a ↦ by funext j; simp [mul_assoc, Finset.mul_sum] } :
          (Fin n → ℚ) →ₗ[ℚ] (Fin (n + 1) → ℚ))) = 0 := by
      rw [Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
      intro u₁ u₂ heq
      have hdiff : ∑ i : Fin n, (u₁ i - u₂ i) • A i = 0 := by
        funext j
        have hj := congrFun heq j; simp only [LinearMap.coe_mk, AddHom.coe_mk] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have : ∑ i : Fin n, (u₁ i - u₂ i) * A i j =
            (∑ i : Fin n, u₁ i * col j i) - ∑ i : Fin n, u₂ i * col j i := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by simp [col, sub_mul]
        rw [this, hj, sub_self]
      funext i; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff i)
    omega
  obtain ⟨g, hgli⟩ := exists_linearIndependent_subfamily col hcol_rank
  have hg_inj : Function.Injective g := fun a b hab ↦
    hgli.injective (show col (g a) = col (g b) by rw [hab])
  obtain ⟨j₀, hj₀_not⟩ : ∃ j₀ : Fin (n + 1), j₀ ∉ Finset.univ.image g := by
    by_contra hno; push Not at hno
    have hle := Finset.card_le_card (show Finset.univ ⊆ Finset.univ.image g from fun j _ ↦ hno j)
    rw [Finset.card_fin, Finset.card_image_of_injective _ hg_inj, Finset.card_fin] at hle; omega
  have hmem_succ : ∀ k : Fin n, j₀.succAbove k ∈ Finset.univ.image g := by
    have hEq : Finset.univ.image g = Finset.univ.erase j₀ :=
      Finset.eq_of_subset_of_card_le
        (fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hj₀_not (h ▸ hj), Finset.mem_univ j⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_image_of_injective _ hg_inj, Finset.card_fin, Finset.card_fin]; omega)
    intro k; rw [hEq, Finset.mem_erase]; exact ⟨Fin.succAbove_ne j₀ k, Finset.mem_univ _⟩
  let perm : Fin n → Fin n := fun k ↦ (Finset.mem_image.mp (hmem_succ k)).choose
  have hperm_eq : ∀ k, g (perm k) = j₀.succAbove k := fun k ↦
    (Finset.mem_image.mp (hmem_succ k)).choose_spec.2
  have hli_cols : LinearIndependent ℚ fun k : Fin n ↦ col (j₀.succAbove k) := by
    rw [show (fun k : Fin n ↦ col (j₀.succAbove k)) = (fun k ↦ col (g k)) ∘ perm from
      funext fun k ↦ by simp [hperm_eq]]
    exact hgli.comp perm fun a b hab ↦
      Fin.succAbove_right_injective (by rw [← hperm_eq a, ← hperm_eq b, hab])
  have hdet_j0 : (Matrix.of fun i k : Fin n ↦ A i (j₀.succAbove k)).det ≠ 0 := by
    rw [← Matrix.det_transpose]; exact det_ne_zero_of_linearIndependent_rows hli_cols
  have hc_ne : c_cr ≠ 0 := fun hc0 ↦ by
    rcases mul_eq_zero.mp (congrFun hc0 j₀) with hsign | hdet0
    · exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hsign
    · exact hdet_j0 hdet0
  let T : (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin A
  have hkerT_le1 : Module.finrank ℚ (LinearMap.ker T) ≤ 1 := by
    have hrnT := LinearMap.finrank_range_add_finrank_ker T
    have hdomT : Module.finrank ℚ (Fin (n + 1) → ℚ) = n + 1 := by simp
    have hcol_mem : ∀ k : Fin n, (fun i ↦ A i (j₀.succAbove k)) ∈ LinearMap.range T := fun k ↦
      ⟨Pi.single (j₀.succAbove k) 1, by
        funext i; simp [T, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    have hli_rng : LinearIndependent ℚ
        (fun k : Fin n ↦ (⟨fun i ↦ A i (j₀.succAbove k), hcol_mem k⟩ : LinearMap.range T)) :=
      LinearIndependent.of_comp (LinearMap.range T).subtype
        (Matrix.linearIndependent_cols_of_det_ne_zero hdet_j0)
    have hrng_ge : n ≤ Module.finrank ℚ (LinearMap.range T) := by
      simpa only [Fintype.card_fin] using hli_rng.fintype_card_le_finrank
    omega
  have hc_memT : c_cr ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]; funext i₀
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
      Matrix.of fun r j ↦ Fin.cases (A i₀ j) (fun i ↦ A i j) r
    have hdet0 : B.det = 0 :=
      Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i₀).symm (by funext j; simp [B])
    rw [Matrix.det_succ_row_zero] at hdet0
    change ∑ j : Fin (n + 1), A i₀ j * c_cr j = 0
    rw [← hdet0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : B.submatrix Fin.succ j.succAbove =
        Matrix.of fun i k : Fin n ↦ A i (j.succAbove k) := Matrix.ext fun i k ↦ by simp [B]
    have hB0 : B 0 j = A i₀ j := by simp [B]
    rw [hsub, hB0]; dsimp only [c_cr]; ring
  have hcf_memT : cf ∈ LinearMap.ker T := by rw [LinearMap.mem_ker]; funext i; exact hcf_ker i
  have hnot_li :
      ¬ LinearIndependent ℚ ![((⟨c_cr, hc_memT⟩ : LinearMap.ker T)), ⟨cf, hcf_memT⟩] := by
    intro hli'
    have hle := hli'.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
  obtain ⟨u, husum, k₀, hk₀⟩ := hnot_li
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at husum
  have hval := congrArg Subtype.val husum
  simp only [Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero] at hval
  have hu1 : u 1 ≠ 0 := fun h1 ↦ by
    rw [h1, zero_smul, add_zero] at hval
    have hu0 : u 0 = 0 := (smul_eq_zero.mp hval).resolve_right hc_ne
    fin_cases k₀
    · exact hk₀ hu0
    · exact hk₀ h1
  refine ⟨-(u 1)⁻¹ * u 0, fun h0 ↦ ?_, ?_⟩
  · have hu0 : u 0 = 0 := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (inv_ne_zero hu1))
    rw [hu0, zero_smul, zero_add] at hval
    exact hcf_ne ((smul_eq_zero.mp hval).resolve_left hu1)
  · have h2 := congrArg (fun v : Fin (n + 1) → ℚ ↦ (u 1)⁻¹ • v) (eq_neg_of_add_eq_zero_right hval)
    rw [inv_smul_smul₀ hu1, smul_neg, smul_smul] at h2; simpa [neg_mul] using h2

/-- **Large-Height Dichotomy**: let `Fint : MvPolynomial (Fin 2) ℤ` be primitive of total degree
`d ≥ 1` with `F = Fint.map (Int.castRingHom ℚ)` irreducible, let `S : Finset (ℤ × ℤ)` consist of
zeros of `Fint` with `|x|, |y| ≤ B` (`B ≥ 1`), and let `M_d := (NumberField.monomialBox 2 d).card`.
If some coefficient of `Fint` has absolute value strictly greater than
`(M_d - 1)! * B ^ (d * (M_d - 1))`, then there exists `G : MvPolynomial (Fin 2) ℚ` with
`G.totalDegree ≤ d`, `¬ F ∣ G`, vanishing on every point of `S`. -/
theorem exists_aux_poly_of_large_coeff
    {Fint : MvPolynomial (Fin 2) ℤ} {d B : ℕ}
    (hFint_deg : Fint.totalDegree = d) (hd : 1 ≤ d) (hB : 1 ≤ B)
    (hFint_prim : ∀ k : ℤ, (∀ m, k ∣ Fint.coeff m) → IsUnit k)
    (hF_irr : Irreducible (Fint.map (Int.castRingHom ℚ)))
    (S : Finset (ℤ × ℤ))
    (hS_zero : ∀ p ∈ S, Fint.eval ![p.1, p.2] = 0)
    (hS_box : ∀ p ∈ S, |p.1| ≤ (B : ℤ) ∧ |p.2| ≤ (B : ℤ))
    (hbig : ∃ m, (((NumberField.monomialBox 2 d).card - 1).factorial : ℤ) *
        (B : ℤ) ^ (d * ((NumberField.monomialBox 2 d).card - 1)) < |Fint.coeff m|) :
    ∃ G : MvPolynomial (Fin 2) ℚ, G.totalDegree ≤ d ∧
      ¬ Fint.map (Int.castRingHom ℚ) ∣ G ∧
      ∀ p ∈ S, G.eval ![(p.1 : ℚ), (p.2 : ℚ)] = 0 := by
  classical
  set M_set := NumberField.monomialBox 2 d
  set M := M_set.card
  have hM_ge2 : 2 ≤ M := by
    have hcard : M = (d + 2).choose 2 := NumberField.card_monomialBox 2 d
    rw [Nat.choose_two_right, show d + 2 - 1 = d + 1 by omega] at hcard
    have : 6 ≤ (d + 2) * (d + 1) := by nlinarith
    omega
  set N' := M - 1
  let eM : Fin (N' + 1) ≃ M_set :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; omega)).symm
  let row : S → (Fin (N' + 1) → ℚ) := fun p j ↦
    (monomial (eM j).1 (1 : ℚ)).eval ![(p.1.1 : ℚ), (p.1.2 : ℚ)]
  let ev : (Fin (N' + 1) → ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun c p ↦ ∑ j : Fin (N' + 1), c j * row p j
      map_add' := fun a b ↦ by funext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by funext p; simp [mul_assoc, Finset.mul_sum] }
  let cf : Fin (N' + 1) → ℚ := fun j ↦ (Fint.coeff (eM j).1 : ℚ)
  have hsupp_Fint : Fint.support ⊆ M_set := fun m hm ↦ by
    rw [NumberField.mem_monomialBox, Finsupp.degree_eq_sum, Fin.sum_univ_two]
    have hle := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle; omega
  have hcf_ker : cf ∈ LinearMap.ker ev := by
    rw [LinearMap.mem_ker]; funext p
    have hF0 : (Fint.map (Int.castRingHom ℚ)).eval ![(p.1.1 : ℚ), (p.1.2 : ℚ)] = 0 := by
      have h1 : ∀ G : MvPolynomial (Fin 2) ℤ,
          (G.map (Int.castRingHom ℚ)).eval ![(p.1.1 : ℚ), (p.1.2 : ℚ)] =
            (Int.castRingHom ℚ) (G.eval ![p.1.1, p.1.2]) := fun G ↦ by
        induction G using MvPolynomial.induction_on with
        | C r => simp
        | add f g hf hg => simp [map_add, hf, hg]
        | mul_X f idx hf => simp only [map_mul, eval_X, map_X, hf]; congr 1; fin_cases idx <;> simp
      rw [h1 Fint, hS_zero p.1 p.2, map_zero]
    change ∑ j : Fin (N' + 1), (Fint.coeff (eM j).1 : ℚ) * row p j = 0
    rw [← hF0, (Fint.map (Int.castRingHom ℚ)).as_sum, map_sum]
    have hsub_map : (Fint.map (Int.castRingHom ℚ)).support ⊆ M_set := fun m hm ↦
      hsupp_Fint (mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hm) (by simp [coeff_map, h0]))
    have hsum1 : ∑ j : Fin (N' + 1), (Fint.coeff (eM j).1 : ℚ) * row p j =
        ∑ m ∈ M_set, (monomial m ((Fint.map (Int.castRingHom ℚ)).coeff m)).eval
          ![(p.1.1 : ℚ), (p.1.2 : ℚ)] := by
      rw [← Finset.sum_coe_sort M_set, ← Equiv.sum_comp eM]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [row, eval_monomial, coeff_map]
    rw [hsum1]
    exact (Finset.sum_subset hsub_map fun m _ hm ↦ by
      rw [notMem_support_iff.mp hm, map_zero, map_zero]).symm
  have hcf_ne : cf ≠ 0 := fun h0 ↦ hF_irr.ne_zero (by
    ext m; rw [coeff_map]
    by_cases hm : m ∈ M_set
    · simpa [cf] using congrFun h0 (eM.symm ⟨m, hm⟩)
    · simp [notMem_support_iff.mp (fun h ↦ hm (hsupp_Fint h))])
  have hker_ge2 : 2 ≤ Module.finrank ℚ (LinearMap.ker ev) := by
    by_contra hlt
    have hdual : (N' + 1) - Module.finrank ℚ (Submodule.span ℚ (Set.range row)) ≤
        Module.finrank ℚ (LinearMap.ker ev) := finrank_ker_dual_of_span row
    have hW_ge : N' ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range row)) := by omega
    obtain ⟨z, hli_z⟩ := exists_linearIndependent_subfamily row hW_ge
    let A_Z : Matrix (Fin N') (Fin (N' + 1)) ℤ :=
      Matrix.of fun i j ↦ (monomial (eM j).1 (1 : ℤ)).eval ![(z i).1.1, (z i).1.2]
    let A_Q : Matrix (Fin N') (Fin (N' + 1)) ℚ := Matrix.of fun i j ↦ row (z i) j
    have hAQ_eq : ∀ i j, A_Q i j = (A_Z i j : ℚ) := fun i j ↦ by
      simp [A_Q, A_Z, row, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
    let c_Z : Fin (N' + 1) → ℤ := fun j ↦
      (-1 : ℤ) ^ (j : ℕ) * (Matrix.of fun i k : Fin N' ↦ A_Z i (j.succAbove k)).det
    have hc_eq : ∀ j, (c_Z j : ℚ) =
        (-1 : ℚ) ^ (j : ℕ) * (Matrix.of fun i k : Fin N' ↦ A_Q i (j.succAbove k)).det := fun j ↦ by
      dsimp only [c_Z]; rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1; change (Int.castRingHom ℚ) _ = _; rw [RingHom.map_det]
      congr 1; ext i k; simp [hAQ_eq]
    obtain ⟨q, _, hcf_eq⟩ := cramer_kernel_prop A_Q hli_z hcf_ne fun i ↦ by
      have h1 := congrFun (LinearMap.mem_ker.mp hcf_ker) (z i)
      dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hrel_Z : ∀ j : Fin (N' + 1), (q.den : ℤ) * Fint.coeff (eM j).1 = q.num * c_Z j := by
      intro j
      have hj := congrFun hcf_eq j
      simp only [Pi.smul_apply, smul_eq_mul, cf, ← hc_eq] at hj
      have hmul : (q.den : ℚ) * (Fint.coeff (eM j).1 : ℚ) = (q.num : ℚ) * (c_Z j : ℚ) := by
        rw [hj, ← mul_assoc, show (q.den : ℚ) * q = (q.num : ℚ) by
          rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q]
      exact_mod_cast hmul
    have hnum_abs : |q.num| = 1 := by
      have hdvd : ∀ m, q.num ∣ Fint.coeff m := fun m ↦ by
        by_cases hm : m ∈ M_set
        · let j := eM.symm ⟨m, hm⟩
          have hrel := hrel_Z j; simp only [j, Equiv.apply_symm_apply] at hrel
          have hcop : IsCoprime q.num (q.den : ℤ) := by
            rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs]; simpa using q.reduced
          exact hcop.dvd_of_dvd_mul_left ⟨c_Z j, hrel⟩
        · rw [notMem_support_iff.mp (fun h ↦ hm (hsupp_Fint h))]; exact dvd_zero _
      rcases Int.isUnit_iff.mp (hFint_prim q.num hdvd) with h | h <;> simp [h]
    have hcZ_le : ∀ j : Fin (N' + 1), |c_Z j| ≤ (N'.factorial : ℤ) * (B : ℤ) ^ (d * N') := by
      intro j
      dsimp only [c_Z]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hentry : ∀ i k : Fin N', |A_Z i (j.succAbove k)| ≤ ((B ^ d : ℕ) : ℤ) := fun i k ↦ by
        dsimp only [A_Z]
        rw [Matrix.of_apply, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, abs_mul, abs_pow, abs_pow, Nat.cast_pow]
        have hbox := hS_box (z i).1 (z i).2
        have hdeg := NumberField.mem_monomialBox.mp (eM (j.succAbove k)).2
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
        calc |(z i).1.1| ^ (eM (j.succAbove k)).1 0 * |(z i).1.2| ^ (eM (j.succAbove k)).1 1
          _ ≤ (B : ℤ) ^ (eM (j.succAbove k)).1 0 * (B : ℤ) ^ (eM (j.succAbove k)).1 1 :=
              mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hbox.1 _)
                (pow_le_pow_left₀ (abs_nonneg _) hbox.2 _) (pow_nonneg (abs_nonneg _) _)
                (pow_nonneg (Nat.cast_nonneg B) _)
          _ = (B : ℤ) ^ ((eM (j.succAbove k)).1 0 + (eM (j.succAbove k)).1 1) :=
              (pow_add _ _ _).symm
          _ ≤ (B : ℤ) ^ d := pow_le_pow_right₀ (by exact_mod_cast hB) hdeg
      simpa [Finset.prod_const, Finset.card_fin, Nat.cast_pow, ← pow_mul] using
        det_int_abs_le (Matrix.of fun i k : Fin N' ↦ A_Z i (j.succAbove k)) (fun _ ↦ B ^ d) hentry
    rcases hbig with ⟨m₀, hm₀_big⟩
    have hm₀_mem : m₀ ∈ M_set := hsupp_Fint (mem_support_iff.mpr fun h0 ↦ by
      rw [h0, abs_zero] at hm₀_big
      have : (0 : ℤ) ≤ (N'.factorial : ℤ) * (B : ℤ) ^ (d * N') := by positivity
      linarith)
    let j₀ := eM.symm ⟨m₀, hm₀_mem⟩
    have hrel0 := hrel_Z j₀; simp only [j₀, Equiv.apply_symm_apply] at hrel0
    have habs0 := congrArg abs hrel0
    rw [abs_mul, abs_mul, hnum_abs, one_mul,
      abs_of_pos (Int.natCast_pos.mpr q.den_pos)] at habs0
    have hle1 : |Fint.coeff m₀| ≤ (q.den : ℤ) * |Fint.coeff m₀| :=
      le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast q.den_pos)
    linarith [hle1.trans (habs0.le.trans (hcZ_le j₀))]
  have hnot_le : ¬ LinearMap.ker ev ≤ Submodule.span ℚ {cf} := fun hle ↦ by
    have hfr := Submodule.finrank_mono hle
    have hsp : Module.finrank ℚ (Submodule.span ℚ ({cf} : Set (Fin (N' + 1) → ℚ))) = 1 :=
      finrank_span_singleton hcf_ne
    omega
  rcases IsConcreteLE.not_le_iff_exists.mp hnot_le with ⟨c, hc_ker, hc_not_span⟩
  let G : MvPolynomial (Fin 2) ℚ := ∑ j : Fin (N' + 1), monomial (eM j).1 (c j)
  have hG_coeff : ∀ j : Fin (N' + 1), G.coeff (eM j).1 = c j := fun j ↦ by
    rw [coeff_sum, Finset.sum_eq_single j
      (fun k _ hne ↦ by
        rw [coeff_monomial, ite_eq_right_iff.mpr fun h ↦
          False.elim (hne (eM.injective (Subtype.ext h)))])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ j))),
      coeff_monomial, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  have hG_deg : G.totalDegree ≤ d := totalDegree_sum_le Finset.univ _ d fun j _ ↦
    (totalDegree_monomial_le (eM j).1 (c j)).trans (by
      have hle := NumberField.mem_monomialBox.mp (eM j).2
      rw [Finsupp.degree_eq_sum] at hle; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)])
  have hG_ndvd : ¬ Fint.map (Int.castRingHom ℚ) ∣ G := by
    rintro ⟨Q, hQ⟩
    by_cases hQ0 : Q = 0
    · apply hc_not_span
      rw [show c = 0 by funext j; rw [← hG_coeff j, hQ, hQ0, mul_zero]; simp]
      exact Submodule.zero_mem _
    · have hFint_map_deg : (Fint.map (Int.castRingHom ℚ)).totalDegree = d := by
        have hsupp : (Fint.map (Int.castRingHom ℚ)).support = Fint.support := by
          ext m; simp [mem_support_iff, coeff_map]
        rw [totalDegree, hsupp, ← totalDegree, hFint_deg]
      have hdeg_mul := totalDegree_mul_of_isDomain hF_irr.ne_zero hQ0
      rw [← hQ, hFint_map_deg] at hdeg_mul
      have hQ_C : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      apply hc_not_span; rw [Submodule.mem_span_singleton]
      refine ⟨Q.coeff 0, funext fun j ↦ ?_⟩
      rw [← hG_coeff j, hQ, hQ_C, mul_comm, coeff_C_mul, coeff_map]; simp [cf]
  refine ⟨G, hG_deg, hG_ndvd, fun p hp ↦ ?_⟩
  have hev0 := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨p, hp⟩
  dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hev0
  rw [map_sum]; convert hev0 using 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp [row, eval_monomial]

end LinearAlgebraAux

end MvPolynomial
