/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.K3BertiniShear
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Algebraic Bertini Irreducibility: Generic Affine Slice

This module completes the algebraic Bertini irreducibility theorem:
- `exists_poly_irreducible_slice`: for an algebraically closed field `k` of characteristic zero
  and any monic irreducible `P(X, Y, Z) ∈ k[X, Y][Z]`, there exists a nonzero polynomial
  `G(a, b) ∈ k[a, b]` such that `P(X, a X + b, Z) ∈ k[X][Z]` is irreducible whenever `G(a, b) ≠ 0`.
-/

public section

open Polynomial MvPolynomial CategoryTheory
open TauCeti

namespace AlgebraicGeometry.K3Projective

noncomputable section

section GenericSliceIrreducibility

/-- Weighted homogenization map `E[X][Z] →+* (E[X][Z])[W]` sending `X ↦ X · W` and `Z ↦ Z · W^M`,
which separates distinct `(j, i)`-monomials with weight `j + M * i`. -/
private def wHom {E : Type*} [CommRing E] (M : ℕ) : E[X][X] →+* (E[X][X])[X] :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
      (Polynomial.C (Polynomial.C Polynomial.X) * Polynomial.X))
    (Polynomial.C Polynomial.X * Polynomial.X ^ M)

private lemma wHom_C_monomial {E : Type*} [CommRing E] (M j : ℕ) (c : E) :
    wHom M (Polynomial.C (Polynomial.monomial j c)) =
      Polynomial.monomial j (Polynomial.C (Polynomial.monomial j c)) := by
  unfold wHom
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_monomial, RingHom.comp_apply, RingHom.comp_apply, mul_pow,
    ← Polynomial.C_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]

private lemma wHom_monomial_monomial {E : Type*} [CommRing E] (M i j : ℕ) (c : E) :
    wHom M (Polynomial.monomial i (Polynomial.monomial j c)) =
      Polynomial.monomial (j + M * i) (Polynomial.monomial i (Polynomial.monomial j c)) := by
  have h1 : Polynomial.monomial i (Polynomial.monomial j c) =
      Polynomial.C (Polynomial.monomial j c) * Polynomial.X ^ i :=
    (Polynomial.C_mul_X_pow_eq_monomial).symm
  rw [h1, map_mul, map_pow, wHom_C_monomial]
  have hX : wHom M (Polynomial.X : E[X][X]) = Polynomial.C Polynomial.X * Polynomial.X ^ M := by
    unfold wHom
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rw [hX, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
    mul_assoc, ← mul_assoc (Polynomial.X ^ j), mul_comm (Polynomial.X ^ j) (Polynomial.C _),
    mul_assoc, ← pow_add, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma wHom_coeff_coeff_coeff {E : Type*} [CommRing E] (M : ℕ) (Q : E[X][X])
    (n i j : ℕ) :
    (((wHom M Q).coeff n).coeff i).coeff j =
      if j + M * i = n then (Q.coeff i).coeff j else 0 := by
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [map_add, Polynomial.coeff_add, ih₁, ih₂]
    split_ifs <;> simp
  | monomial a p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add (Polynomial.monomial a), map_add, Polynomial.coeff_add, ih₁, ih₂]
      split_ifs <;> simp
    | monomial b c =>
      rw [wHom_monomial_monomial]
      simp only [Polynomial.coeff_monomial_apply]
      by_cases h1 : b + M * a = n
      · subst h1
        simp only [↓reduceIte, Polynomial.coeff_monomial_apply]
        by_cases ha : a = i
        · subst ha
          simp only [↓reduceIte, Polynomial.coeff_monomial_apply]
          by_cases hb : b = j
          · subst hb; simp
          · simp [hb]
        · simp only [ha, ↓reduceIte, Polynomial.coeff_zero]
          by_cases heq : j + M * i = b + M * a
          · simp [heq]
          · simp [heq]
      · simp only [h1, ↓reduceIte, Polynomial.coeff_zero]
        by_cases h2 : j + M * i = n
        · simp only [h2, ↓reduceIte]
          by_cases ha : a = i
          · subst ha
            simp only [↓reduceIte, Polynomial.coeff_monomial_apply]
            by_cases hb : b = j
            · subst hb; exact absurd h2 h1
            · simp [hb]
          · simp [ha]
        · simp [h2]

private lemma wHom_ne_zero {E : Type*} [CommRing E] {M : ℕ} {Q : E[X][X]} (hQ : Q ≠ 0) :
    wHom M Q ≠ 0 := by
  intro h0
  apply hQ
  ext i j
  have h := wHom_coeff_coeff_coeff M Q (j + M * i) i j
  rw [h0] at h
  simpa using h.symm

private lemma weight_le_natDegree_wHom {E : Type*} [CommRing E] (M : ℕ) {Q : E[X][X]}
    {i j : ℕ} (hc : (Q.coeff i).coeff j ≠ 0) :
    j + M * i ≤ (wHom M Q).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hc ?_
  have h := wHom_coeff_coeff_coeff M Q (j + M * i) i j
  rw [h0] at h
  simpa using h.symm

private lemma natDegree_wHom_le {E : Type*} [CommRing E] (M N : ℕ) {Q : E[X][X]}
    (hQ : ∀ i j, (Q.coeff i).coeff j ≠ 0 → j + M * i ≤ N) :
    (wHom M Q).natDegree ≤ N := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  ext i j
  rw [wHom_coeff_coeff_coeff, Polynomial.coeff_zero, Polynomial.coeff_zero]
  split_ifs with hji
  · by_contra hc
    have := hQ i j hc
    omega
  · rfl

/-- Weighted degree bound for monic factorizations in `E[X][Z]`. -/
private lemma weighted_deg_bound {E : Type*} [Field E] {P A B : E[X][X]}
    (_hP : P.Monic) (hA : A.Monic) (hB : B.Monic) (hfac : P = A * B)
    {M : ℕ} (hPM : ∀ i ≤ P.natDegree, (P.coeff i).natDegree ≤ M * (P.natDegree - i)) :
    (∀ i, (A.coeff i).natDegree ≤ M * A.natDegree) ∧
      (∀ i, (B.coeff i).natDegree ≤ M * B.natDegree) := by
  have hP_le : (wHom M P).natDegree ≤ M * P.natDegree := by
    refine natDegree_wHom_le M (M * P.natDegree) fun i j hc ↦ ?_
    have hi : i ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero fun h0 ↦ by
      rw [h0, Polynomial.coeff_zero] at hc; exact hc rfl
    have hj : j ≤ (P.coeff i).natDegree := Polynomial.le_natDegree_of_ne_zero hc
    have hmi := hPM i hi
    have : M * (P.natDegree - i) + M * i = M * P.natDegree := by
      rw [← mul_add, Nat.sub_add_cancel hi]
    omega
  have hA_ge : M * A.natDegree ≤ (wHom M A).natDegree := by
    have hc : (A.coeff A.natDegree).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_natDegree, hA.leadingCoeff, AddMonoidAlgebra.coeff_one_zero]
      exact one_ne_zero
    simpa using weight_le_natDegree_wHom M hc
  have hB_ge : M * B.natDegree ≤ (wHom M B).natDegree := by
    have hc : (B.coeff B.natDegree).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_natDegree, hB.leadingCoeff, AddMonoidAlgebra.coeff_one_zero]
      exact one_ne_zero
    simpa using weight_le_natDegree_wHom M hc
  have hmul_deg : (wHom M P).natDegree = (wHom M A).natDegree + (wHom M B).natDegree := by
    rw [hfac, map_mul, Polynomial.natDegree_mul (wHom_ne_zero hA.ne_zero) (wHom_ne_zero hB.ne_zero)]
  have hdeg_add : P.natDegree = A.natDegree + B.natDegree := by
    rw [hfac, Polynomial.natDegree_mul hA.ne_zero hB.ne_zero]
  have hA_eq : (wHom M A).natDegree = M * A.natDegree := by
    rw [hdeg_add, mul_add] at hP_le
    omega
  have hB_eq : (wHom M B).natDegree = M * B.natDegree := by
    rw [hdeg_add, mul_add] at hP_le
    omega
  refine ⟨fun i ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_,
    fun i ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_⟩
  · by_contra hc
    have := weight_le_natDegree_wHom M hc
    omega
  · by_contra hc
    have := weight_le_natDegree_wHom M hc
    omega

/-- Substituting `(X, a X + b)` into a bivariate polynomial `f ∈ k[X, Y]` yields a univariate
polynomial of degree at most `f.totalDegree`. -/
private lemma mvPoly_fin2_slice_natDegree_le {k E : Type*} [CommRing k] [CommRing E] [Algebra k E]
    (a b : E) (f : MvPolynomial (Fin 2) k) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k E))
      ![Polynomial.X, Polynomial.C a * Polynomial.X + Polynomial.C b] f).natDegree ≤
      f.totalDegree := by
  let φ := MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap k E))
    ![Polynomial.X, Polynomial.C a * Polynomial.X + Polynomial.C b]
  change (φ f).natDegree ≤ f.totalDegree
  conv_lhs => rw [f.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le f.support _).trans (Finset.sup_le fun m hm ↦ ?_)
  have hm_le : m 0 + m 1 ≤ f.totalDegree := by
    have hsup : m.sum (fun _ e ↦ e) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e) hm
    have hsum : (m.sum fun _ e ↦ e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  have hmon : φ (MvPolynomial.monomial m (f.coeff m)) =
      Polynomial.C (algebraMap k E (f.coeff m)) *
        Polynomial.X ^ (m 0) * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (m 1) := by
    simp only [φ, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc]
  dsimp only [Function.comp_apply]
  rw [hmon]
  have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (Polynomial.natDegree_C b ▸ Nat.zero_le 1))
    exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le
  have h1 : (Polynomial.C (algebraMap k E (f.coeff m)) *
      Polynomial.X ^ (m 0)).natDegree ≤ m 0 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le (m 0))
  have h2 : ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (m 1)).natDegree ≤ m 1 := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    simpa using Nat.mul_le_mul_left (m 1) hlin
  exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma range_ιX_eq {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra (FractionRing (MvPolynomial (Fin 2) k)) K]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin 2) k)) K] :
    let R₂ := MvPolynomial (Fin 2) k
    let K₀ := FractionRing R₂
    let F₁ := RatFunc (RatFunc k)
    let ι_X : RatFunc F₁ →+* RatFunc K :=
      IsFractionRing.lift (transcendental_C_x_over_shearHom k K)
    Set.range ι_X = Set.range (ratFuncMapHom K₀ K) := by
  intro R₂ K₀ F₁ ι_X
  let kT := RatFunc k
  let KT := RatFunc K
  let x : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 0))
  let y : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 1))
  let x_KT : KT := RatFunc.C x
  let y_KT : KT := RatFunc.C y
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective F₁[X] u
    have hsub : ∀ r : F₁[X], ι_X (algebraMap F₁[X] (RatFunc F₁) r) ∈
        Set.range (ratFuncMapHom K₀ K) := by
      intro r
      dsimp only [ι_X]
      rw [IsFractionRing.lift_algebraMap]
      change r.eval₂ (shearHom k K) x_KT ∈ Set.range (ratFuncMapHom K₀ K)
      have hS : ∀ a : F₁, shearHom k K a ∈ Set.range (ratFuncMapHom K₀ K) := by
        intro a
        obtain ⟨p₁, q₁, hq₁, rfl⟩ := IsFractionRing.div_surjective kT[X] a
        have hsh : ∀ s : kT[X], shearHom k K (algebraMap kT[X] F₁ s) ∈
            Set.range (ratFuncMapHom K₀ K) := by
          intro s
          rw [shearHom_algebraMap]
          have hkT_mem : ∀ b : kT, ratFuncMapHom k K b ∈ Set.range (ratFuncMapHom K₀ K) := by
            intro b
            refine ⟨ratFuncMapHom k K₀ b, ?_⟩
            have hcomp : (ratFuncMapHom K₀ K).comp (ratFuncMapHom k K₀) = ratFuncMapHom k K := by
              apply IsFractionRing.ringHom_ext (A := k[X])
              intro f
              simp only [RingHom.comp_apply, ratFuncMapHom_algebraMap, Polynomial.map_map]
              congr 2
              ext c
              exact (IsScalarTower.algebraMap_apply k K₀ K c).symm
            exact RingHom.congr_fun hcomp b
          have hy_sub : y_KT - RatFunc.X * x_KT ∈ Set.range (ratFuncMapHom K₀ K) := by
            refine ⟨RatFunc.C (algebraMap R₂ K₀ (MvPolynomial.X 1)) -
              RatFunc.X * RatFunc.C (algebraMap R₂ K₀ (MvPolynomial.X 0)), ?_⟩
            simp [y_KT, x_KT]; rfl
          induction s using Polynomial.induction_on' with
          | add s₁ s₂ ih₁ ih₂ =>
            rw [map_add]; obtain ⟨a₁, ha₁⟩ := ih₁; obtain ⟨a₂, ha₂⟩ := ih₂
            exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
          | monomial n b =>
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
            obtain ⟨b₀, hb₀⟩ := hkT_mem b
            obtain ⟨u₀, hu₀⟩ := hy_sub
            exact ⟨b₀ * u₀ ^ n, by rw [map_mul, map_pow, hb₀, hu₀]⟩
        obtain ⟨a₁, ha₁⟩ := hsh p₁
        obtain ⟨a₂, ha₂⟩ := hsh q₁
        exact ⟨a₁ / a₂, by rw [map_div₀, map_div₀, ha₁, ha₂]⟩
      have hx_mem : x_KT ∈ Set.range (ratFuncMapHom K₀ K) :=
        ⟨RatFunc.C (algebraMap R₂ K₀ (MvPolynomial.X 0)), by simp [x_KT, x]⟩
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ =>
        rw [Polynomial.eval₂_add]; obtain ⟨a₁, ha₁⟩ := ih₁; obtain ⟨a₂, ha₂⟩ := ih₂
        exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
      | monomial n a =>
        rw [Polynomial.eval₂_monomial]
        obtain ⟨a₀, ha₀⟩ := hS a
        obtain ⟨x₀, hx₀⟩ := hx_mem
        exact ⟨a₀ * x₀ ^ n, by rw [map_mul, map_pow, ha₀, hx₀]⟩
    obtain ⟨a₁, ha₁⟩ := hsub p
    obtain ⟨a₂, ha₂⟩ := hsub q
    exact ⟨a₁ / a₂, by rw [map_div₀, map_div₀, ha₁, ha₂]⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective K₀[X] u
    have hιC : ∀ a : F₁, ι_X (RatFunc.C a) = shearHom k K a := fun a ↦ by
      change IsFractionRing.lift _ (algebraMap F₁[X] (RatFunc F₁) (Polynomial.C a)) = _
      rw [IsFractionRing.lift_algebraMap]
      exact Polynomial.eval₂_C _ _
    have hιX : ι_X RatFunc.X = x_KT := by
      change IsFractionRing.lift _ (algebraMap F₁[X] (RatFunc F₁) Polynomial.X) = _
      rw [IsFractionRing.lift_algebraMap]
      exact Polynomial.eval₂_X _ _
    have hT_mem : (RatFunc.X : KT) ∈ Set.range ι_X :=
      ⟨RatFunc.C (RatFunc.C RatFunc.X), by rw [hιC, shearHom_C, ratFuncMapHom_X]⟩
    have hx_mem : x_KT ∈ Set.range ι_X := ⟨RatFunc.X, hιX⟩
    have hy_mem : y_KT ∈ Set.range ι_X := by
      refine ⟨(RatFunc.C (RatFunc.X : F₁) +
        RatFunc.C (RatFunc.C (RatFunc.X : kT)) * RatFunc.X : RatFunc F₁), ?_⟩
      rw [map_add, map_mul, hιC, hιC, hιX, shearHom_X, shearHom_C, ratFuncMapHom_X]
      ring
    have hK₀_mem : ∀ c : K₀, RatFunc.C (algebraMap K₀ K c) ∈ Set.range ι_X := by
      intro c
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R₂ c
      have hR₂_mem : ∀ f : R₂,
          RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ f)) ∈ Set.range ι_X := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C r =>
          refine ⟨RatFunc.C (RatFunc.C (RatFunc.C r)), ?_⟩
          rw [hιC, shearHom_C, ratFuncMapHom_C]
          congr 1
          exact IsScalarTower.algebraMap_apply k K₀ K r
        | add f₁ f₂ ih₁ ih₂ =>
          obtain ⟨u₁, hu₁⟩ := ih₁; obtain ⟨u₂, hu₂⟩ := ih₂
          exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, ← map_add, ← map_add, ← map_add]⟩
        | mul_X f i ih =>
          obtain ⟨u₁, hu₁⟩ := ih
          fin_cases i
          · obtain ⟨u₂, hu₂⟩ := hx_mem
            exact ⟨u₁ * u₂, by rw [map_mul, hu₁, hu₂, ← map_mul, ← map_mul, ← map_mul]; rfl⟩
          · obtain ⟨u₂, hu₂⟩ := hy_mem
            exact ⟨u₁ * u₂, by rw [map_mul, hu₁, hu₂, ← map_mul, ← map_mul, ← map_mul]; rfl⟩
      obtain ⟨u₁, hu₁⟩ := hR₂_mem a
      obtain ⟨u₂, hu₂⟩ := hR₂_mem b
      exact ⟨u₁ / u₂, by rw [map_div₀, hu₁, hu₂, ← map_div₀, ← map_div₀]⟩
    have hpoly_mem : ∀ r : K₀[X],
        ratFuncMapHom K₀ K (algebraMap K₀[X] (RatFunc K₀) r) ∈ Set.range ι_X := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ =>
        obtain ⟨u₁, hu₁⟩ := ih₁; obtain ⟨u₂, hu₂⟩ := ih₂
        exact ⟨u₁ + u₂, by rw [map_add, hu₁, hu₂, ← map_add, ← map_add]⟩
      | monomial n c =>
        obtain ⟨uc, huc⟩ := hK₀_mem c
        obtain ⟨uT, huT⟩ := hT_mem
        refine ⟨uc * uT ^ n, ?_⟩
        rw [map_mul, map_pow, huc, huT, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          ratFuncMapHom_C, ratFuncMapHom_X]
    obtain ⟨u₁, hu₁⟩ := hpoly_mem p
    obtain ⟨u₂, hu₂⟩ := hpoly_mem q
    exact ⟨u₁ / u₂, by rw [map_div₀, map_div₀, hu₁, hu₂]⟩

private lemma finrank_ratFunc_le_of_powerBasis {F₁ E : Type*} [Field F₁] [Field E] [Algebra F₁ E]
    [Algebra (RatFunc F₁) (RatFunc E)]
    (hmap : algebraMap (RatFunc F₁) (RatFunc E) = ratFuncMapHom F₁ E) (pbE : PowerBasis F₁ E) :
    Module.finrank (RatFunc F₁) (RatFunc E) ≤ (minpoly F₁ pbE.gen).natDegree := by
  let m : F₁[X] := minpoly F₁ pbE.gen
  have hm_mon : m.Monic := minpoly.monic pbE.isIntegral_gen
  let θ_rat : RatFunc E := RatFunc.C pbE.gen
  have hmev : Polynomial.aeval θ_rat (m.map RatFunc.C) = 0 := by
    rw [Polynomial.aeval_def, hmap, Polynomial.eval₂_map]
    have hcomp : (ratFuncMapHom F₁ E).comp RatFunc.C = (RatFunc.C : E →+* RatFunc E).comp
        (algebraMap F₁ E) := by ext a; simp [ratFuncMapHom_C]
    rw [hcomp, ← Polynomial.hom_eval₂ m (algebraMap F₁ E) (RatFunc.C : E →+* RatFunc E) pbE.gen,
      show m.eval₂ (algebraMap F₁ E) pbE.gen = 0 from minpoly.aeval F₁ pbE.gen, map_zero]
  have hθ_int : IsIntegral (RatFunc F₁) θ_rat :=
    isAlgebraic_iff_isIntegral.mp ⟨m.map RatFunc.C, (hm_mon.map _).ne_zero, hmev⟩
  let A_θ : IntermediateField (RatFunc F₁) (RatFunc E) :=
    IntermediateField.adjoin (RatFunc F₁) {θ_rat}
  have hA_top : A_θ = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective E[X] w
    have hE_mem : ∀ e : E, RatFunc.C e ∈ A_θ := by
      intro e
      rw [← pbE.basis.sum_repr e, map_sum]
      refine A_θ.sum_mem fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, PowerBasis.coe_basis, map_pow]
      have hc : RatFunc.C (algebraMap F₁ E (pbE.basis.repr e j)) ∈ A_θ := by
        have heq : RatFunc.C (algebraMap F₁ E (pbE.basis.repr e j)) =
            algebraMap (RatFunc F₁) (RatFunc E) (RatFunc.C (pbE.basis.repr e j)) := by
          rw [hmap, ratFuncMapHom_C]
        rw [heq]
        exact A_θ.algebraMap_mem _
      have hθ_pow : RatFunc.C pbE.gen ^ j.1 ∈ A_θ :=
        A_θ.pow_mem (IntermediateField.mem_adjoin_simple_self (RatFunc F₁) θ_rat) j.1
      exact A_θ.mul_mem hc hθ_pow
    have hX_mem : (RatFunc.X : RatFunc E) ∈ A_θ := by
      have heq : (RatFunc.X : RatFunc E) = algebraMap (RatFunc F₁) (RatFunc E) RatFunc.X := by
        rw [hmap, ratFuncMapHom_X]
      rw [heq]; exact A_θ.algebraMap_mem _
    have hpoly_mem : ∀ f : E[X], algebraMap E[X] (RatFunc E) f ∈ A_θ := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact A_θ.add_mem ih₁ ih₂
      | monomial n e =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        exact A_θ.mul_mem (hE_mem e) (A_θ.pow_mem hX_mem n)
    rw [div_eq_mul_inv]
    exact A_θ.mul_mem (hpoly_mem p) (A_θ.inv_mem (hpoly_mem q))
  have hfin_eq : Module.finrank (RatFunc F₁) (RatFunc E) =
      (minpoly (RatFunc F₁) θ_rat).natDegree := by
    have h1 : Module.finrank (RatFunc F₁) A_θ = (minpoly (RatFunc F₁) θ_rat).natDegree :=
      IntermediateField.adjoin.finrank hθ_int
    rw [← h1]
    exact (IntermediateField.topEquiv.symm.trans
      (IntermediateField.equivOfEq hA_top.symm)).toLinearEquiv.finrank_eq
  rw [hfin_eq]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hmev) (hm_mon.map _).ne_zero).trans
    (by rw [hm_mon.natDegree_map])

private lemma minpoly_natDegree_ge_of_tower {F₁ KT E L : Type*} [Field F₁] [Field KT] [Field E]
    [Field L] [Algebra F₁ KT] [Algebra KT L] [Algebra F₁ E] [Algebra E L] [Algebra F₁ L]
    [IsScalarTower F₁ KT L] [IsScalarTower F₁ E L] [FiniteDimensional F₁ KT]
    [FiniteDimensional KT L] {d r : ℕ} (hr : 0 < r)
    (hfinKT : Module.finrank F₁ KT = d) (hfinL : Module.finrank KT L = r)
    (hfinE : Module.finrank F₁ E ≤ r) {z : KT}
    (hAz : IntermediateField.adjoin F₁ ({z} : Set KT) = ⊤)
    (pbL : PowerBasis KT L)
    (hθ : pbL.gen ∈ IntermediateField.adjoin E ({algebraMap KT L z} : Set L)) :
    d ≤ (minpoly E (algebraMap KT L z)).natDegree := by
  have _ : FiniteDimensional F₁ L := Module.Finite.trans KT L
  have hfin_big : Module.finrank F₁ L = d * r := by
    rw [← Module.finrank_mul_finrank F₁ KT L, hfinKT, hfinL]
  have _ : FiniteDimensional F₁ E :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom F₁ E L).toLinearMap (RingHom.injective _)
  have _ : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite F₁ E L
  have hmul_fin : Module.finrank F₁ E * Module.finrank E L = d * r := by
    rw [Module.finrank_mul_finrank F₁ E L, hfin_big]
  have hfin_ge : d ≤ Module.finrank E L := by nlinarith
  let z_big : L := algebraMap KT L z
  have hz_big_int : IsIntegral E z_big := (Algebra.IsIntegral.of_finite E L).isIntegral z_big
  let B_z : IntermediateField E L := IntermediateField.adjoin E {z_big}
  have hB_top : B_z = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rw [← pbL.basis.sum_repr w]
    refine B_z.sum_mem fun j _ ↦ ?_
    rw [Algebra.smul_def, PowerBasis.coe_basis]
    have hKT_mem : ∀ u : KT, algebraMap KT L u ∈ B_z := by
      let C_KT : IntermediateField F₁ KT :=
        { carrier := {u : KT | algebraMap KT L u ∈ B_z}
          mul_mem' := fun {a b} ha hb ↦ by
            change algebraMap KT L (a * b) ∈ B_z; rw [map_mul]; exact B_z.mul_mem ha hb
          add_mem' := fun {a b} ha hb ↦ by
            change algebraMap KT L (a + b) ∈ B_z; rw [map_add]; exact B_z.add_mem ha hb
          inv_mem' := fun {a} ha ↦ by
            change algebraMap KT L a⁻¹ ∈ B_z; rw [map_inv₀]; exact B_z.inv_mem ha
          algebraMap_mem' := fun a ↦ by
            change algebraMap KT L (algebraMap F₁ KT a) ∈ B_z
            have heq : algebraMap KT L (algebraMap F₁ KT a) =
                algebraMap E L (algebraMap F₁ E a) := by
              rw [← IsScalarTower.algebraMap_apply F₁ KT L,
                ← IsScalarTower.algebraMap_apply F₁ E L]
            rw [heq]; exact B_z.algebraMap_mem _ }
      have hle : IntermediateField.adjoin F₁ ({z} : Set KT) ≤ C_KT :=
        IntermediateField.adjoin_le_iff.mpr (by
          rintro _ rfl; exact IntermediateField.mem_adjoin_simple_self E z_big)
      intro u
      exact hle (hAz.symm ▸ trivial)
    change algebraMap KT L (pbL.basis.repr w j) * pbL.gen ^ (j : ℕ) ∈ B_z
    exact B_z.mul_mem (hKT_mem (pbL.basis.repr w j)) (pow_mem hθ _)
  have h1 : Module.finrank E B_z = (minpoly E z_big).natDegree :=
    IntermediateField.adjoin.finrank hz_big_int
  have h2 : Module.finrank E L = Module.finrank E B_z :=
    (IntermediateField.topEquiv.symm.trans
      (IntermediateField.equivOfEq hB_top.symm)).toLinearEquiv.finrank_eq
  exact hfin_ge.trans (by rw [h2, h1])

private lemma finrank_ratFunc_adjoinRoot_of_ιX {k : Type*} [Field k]
    (P : (MvPolynomial (Fin 2) k)[X]) (hP_monic : P.Monic)
    [Fact (Irreducible (P.map (algebraMap (MvPolynomial (Fin 2) k)
      (FractionRing (MvPolynomial (Fin 2) k)))))]
    [Algebra (RatFunc (RatFunc (RatFunc k)))
      (RatFunc (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin 2) k)
        (FractionRing (MvPolynomial (Fin 2) k))))))]
    (hι : algebraMap (RatFunc (RatFunc (RatFunc k)))
        (RatFunc (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin 2) k)
          (FractionRing (MvPolynomial (Fin 2) k)))))) =
      IsFractionRing.lift (transcendental_C_x_over_shearHom k
        (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin 2) k)
          (FractionRing (MvPolynomial (Fin 2) k))))))) :
    let R₂ := MvPolynomial (Fin 2) k
    let K₀ := FractionRing R₂
    let K := AdjoinRoot (P.map (algebraMap R₂ K₀))
    let F₁ := RatFunc (RatFunc k)
    let z_KT : RatFunc K := RatFunc.C (AdjoinRoot.root (P.map (algebraMap R₂ K₀)))
    FiniteDimensional (RatFunc F₁) (RatFunc K) ∧
      Module.finrank (RatFunc F₁) (RatFunc K) = P.natDegree ∧
      IntermediateField.adjoin (RatFunc F₁) ({z_KT} : Set (RatFunc K)) = ⊤ := by
  intro R₂ K₀ K F₁ z_KT
  let kT := RatFunc k
  let KT := RatFunc K
  let x : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 0))
  let y : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 1))
  let z : K := AdjoinRoot.root (P.map (algebraMap R₂ K₀))
  let x_KT : KT := RatFunc.C x
  let y_KT : KT := RatFunc.C y
  let ι_X : RatFunc F₁ →+* KT := IsFractionRing.lift (transcendental_C_x_over_shearHom k K)
  have hP₀_mon : (P.map (algebraMap R₂ K₀)).Monic := hP_monic.map _
  let pbK : PowerBasis K₀ K := AdjoinRoot.powerBasis hP₀_mon.ne_zero
  have _ : FiniteDimensional K₀ K := pbK.finite
  have hfinK : Module.finrank K₀ K = P.natDegree := by
    rw [pbK.finrank]
    change (P.map (algebraMap R₂ K₀)).natDegree = P.natDegree
    exact hP_monic.natDegree_map _
  have hιX_range_eq : Set.range ι_X = Set.range (ratFuncMapHom K₀ K) :=
    range_ιX_eq (k := k) (K := K)
  have hz_li : LinearIndependent (RatFunc F₁) (fun i : Fin P.natDegree ↦ z_KT ^ i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoeff : ∀ j : Fin P.natDegree, ∃ c : RatFunc K₀, ratFuncMapHom K₀ K c = ι_X (g j) := by
      intro j
      have hm : ι_X (g j) ∈ Set.range (ratFuncMapHom K₀ K) :=
        hιX_range_eq ▸ Set.mem_range_self (g j)
      exact hm
    let c : Fin P.natDegree → RatFunc K₀ := fun j ↦ Classical.choose (hcoeff j)
    have hc : ∀ j, ratFuncMapHom K₀ K (c j) = ι_X (g j) := fun j ↦ Classical.choose_spec (hcoeff j)
    have hdiv : ∀ j, ∃ p q : K₀[X], q ≠ 0 ∧ algebraMap K₀[X] (RatFunc K₀) q * c j =
        algebraMap K₀[X] (RatFunc K₀) p := by
      intro j
      obtain ⟨p, q, hq, hcj⟩ := IsFractionRing.div_surjective K₀[X] (c j)
      refine ⟨p, q, nonZeroDivisors.ne_zero hq, ?_⟩
      have hqne : algebraMap K₀[X] (RatFunc K₀) q ≠ 0 :=
        fun h ↦ nonZeroDivisors.ne_zero hq
          (IsFractionRing.injective K₀[X] (RatFunc K₀) (h.trans (map_zero _).symm))
      rw [← hcj, mul_div_cancel₀ _ hqne]
    let p : Fin P.natDegree → K₀[X] := fun j ↦ Classical.choose (hdiv j)
    let q : Fin P.natDegree → K₀[X] := fun j ↦ Classical.choose (Classical.choose_spec (hdiv j))
    have hq0 : ∀ j, q j ≠ 0 := fun j ↦ (Classical.choose_spec (Classical.choose_spec (hdiv j))).1
    have hqc : ∀ j, algebraMap K₀[X] (RatFunc K₀) (q j) * c j =
        algebraMap K₀[X] (RatFunc K₀) (p j) :=
      fun j ↦ (Classical.choose_spec (Classical.choose_spec (hdiv j))).2
    let Q : K₀[X] := ∏ j : Fin P.natDegree, q j
    have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hq0 j
    let r : Fin P.natDegree → K₀[X] := fun j ↦ (∏ k ∈ Finset.univ.erase j, q k) * p j
    have hQr : ∀ j, algebraMap K₀[X] (RatFunc K₀) Q * c j =
        algebraMap K₀[X] (RatFunc K₀) (r j) := by
      intro j
      have hQsplit : Q = (∏ k ∈ Finset.univ.erase j, q k) * q j :=
        (Finset.prod_erase_mul Finset.univ q (Finset.mem_univ j)).symm
      rw [hQsplit, map_mul, mul_assoc, hqc j, ← map_mul]
    have hsum_poly :
        ∑ j : Fin P.natDegree, (r j).map (algebraMap K₀ K) * Polynomial.C (z ^ j.1) = 0 := by
      apply IsFractionRing.injective K[X] KT
      rw [map_zero, map_sum]
      have h0 : ratFuncMapHom K₀ K (algebraMap K₀[X] (RatFunc K₀) Q) *
          (∑ j : Fin P.natDegree, g j • z_KT ^ j.1) = 0 := by rw [hg, mul_zero]
      rw [Finset.mul_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, hι]
      change algebraMap K[X] KT ((r j).map (algebraMap K₀ K) * Polynomial.C (z ^ j.1)) =
        ratFuncMapHom K₀ K (algebraMap K₀[X] (RatFunc K₀) Q) * (ι_X (g j) * z_KT ^ j.1)
      rw [map_mul, ← ratFuncMapHom_algebraMap K₀ K (r j), ← hQr j, map_mul, hc j, mul_assoc]
      congr 2
      rw [RatFunc.algebraMap_C, map_pow]
    have hr0 : ∀ j, r j = 0 := by
      intro j
      ext n
      have hn := congrArg (fun f : K[X] ↦ f.coeff n) hsum_poly
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hn
      have hn' : ∑ j' : Fin P.natDegree, ((r j').coeff n) • (z ^ j'.1) = 0 := by
        rw [← hn]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, Algebra.smul_def]
      have hliK := pbK.basis.linearIndependent
      rw [Fintype.linearIndependent_iff] at hliK
      have hd_eq : pbK.dim = P.natDegree := by rw [← pbK.finrank, hfinK]
      have hfin : (Finset.univ.sum fun j' : Fin pbK.dim ↦
          ((r ⟨j'.1, hd_eq ▸ j'.2⟩).coeff n) • pbK.basis j') = 0 := by
        rw [← hn']
        refine Finset.sum_equiv (finCongr hd_eq) (fun _ ↦ by simp) (fun j' _ ↦ ?_)
        simp only [PowerBasis.coe_basis]
        rfl
      exact hliK _ hfin ⟨j.1, hd_eq.symm ▸ j.2⟩
    have hc0 : c i = 0 := by
      have hQci := hQr i
      rw [hr0 i, map_zero] at hQci
      have hQne : algebraMap K₀[X] (RatFunc K₀) Q ≠ 0 :=
        fun h ↦ hQ0 (IsFractionRing.injective K₀[X] (RatFunc K₀) (h.trans (map_zero _).symm))
      exact (mul_eq_zero.mp hQci).resolve_left hQne
    have hgi : ι_X (g i) = 0 := by rw [← hc i, hc0, map_zero]
    exact ι_X.injective (hgi.trans (map_zero _).symm)
  let A_z : IntermediateField (RatFunc F₁) KT := IntermediateField.adjoin (RatFunc F₁) {z_KT}
  let φ_F₁ : R₂ →+* F₁[X] := MvPolynomial.eval₂Hom
    (Polynomial.C.comp (RatFunc.C.comp RatFunc.C))
    ![Polynomial.X,
      Polynomial.C (RatFunc.C (RatFunc.X : kT)) * Polynomial.X + Polynomial.C (RatFunc.X : F₁)]
  let P_rat : (RatFunc F₁)[X] := (P.map φ_F₁).map (algebraMap F₁[X] (RatFunc F₁))
  have hP_rat_mon : P_rat.Monic := (hP_monic.map _).map _
  have hP_rat_eval : Polynomial.aeval z_KT P_rat = 0 := by
    rw [Polynomial.aeval_def, hι]
    change ((P.map φ_F₁).map (algebraMap F₁[X] (RatFunc F₁))).eval₂ ι_X z_KT = 0
    rw [Polynomial.eval₂_map, Polynomial.eval₂_map]
    have hcomp : (ι_X.comp (algebraMap F₁[X] (RatFunc F₁))).comp φ_F₁ =
        (RatFunc.C : K →+* KT).comp ((algebraMap K₀ K).comp (algebraMap R₂ K₀)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, φ_F₁, MvPolynomial.eval₂Hom_C]
        dsimp only [ι_X]
        rw [IsFractionRing.lift_algebraMap]
        change (Polynomial.C (RatFunc.C (RatFunc.C c))).eval₂ (shearHom k K) x_KT = _
        rw [Polynomial.eval₂_C, shearHom_C, ratFuncMapHom_C]
        congr 1
      · intro idx
        fin_cases idx
        · simp only [RingHom.comp_apply, φ_F₁, MvPolynomial.eval₂Hom_X']
          change ι_X (algebraMap F₁[X] (RatFunc F₁) Polynomial.X) =
            RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 0)))
          dsimp only [ι_X]
          rw [IsFractionRing.lift_algebraMap]
          change Polynomial.X.eval₂ (shearHom k K) x_KT = _
          rw [Polynomial.eval₂_X]
        · simp only [RingHom.comp_apply, φ_F₁, MvPolynomial.eval₂Hom_X']
          change ι_X (algebraMap F₁[X] (RatFunc F₁)
              (Polynomial.C (RatFunc.C (RatFunc.X : kT)) * Polynomial.X +
                Polynomial.C (RatFunc.X : F₁))) =
            RatFunc.C (algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 1)))
          dsimp only [ι_X]
          rw [IsFractionRing.lift_algebraMap]
          change (Polynomial.C (RatFunc.C (RatFunc.X : kT)) * Polynomial.X +
              Polynomial.C (RatFunc.X : F₁)).eval₂ (shearHom k K) x_KT = _
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, Polynomial.eval₂_C, shearHom_C, shearHom_X, ratFuncMapHom_X]
          change RatFunc.X * x_KT + (y_KT - RatFunc.X * x_KT) = y_KT
          ring
    rw [hcomp, ← Polynomial.hom_eval₂ P ((algebraMap K₀ K).comp (algebraMap R₂ K₀))
      (RatFunc.C : K →+* KT) z, ← Polynomial.eval₂_map]
    have hroot : (P.map (algebraMap R₂ K₀)).eval₂ (algebraMap K₀ K) z = 0 :=
      AdjoinRoot.eval₂_root (P.map (algebraMap R₂ K₀))
    rw [hroot, map_zero]
  have hz_alg : IsIntegral (RatFunc F₁) z_KT :=
    isAlgebraic_iff_isIntegral.mp ⟨P_rat, hP_rat_mon.ne_zero, hP_rat_eval⟩
  have hA_z_top : A_z = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hK_sub : ∀ a : K, RatFunc.C a ∈ A_z := by
      intro a
      have ha_eq := pbK.basis.sum_repr a
      rw [← ha_eq, map_sum]
      refine A_z.sum_mem fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen, map_pow]
      have hbase : RatFunc.C (algebraMap K₀ K (pbK.basis.repr a j)) ∈ A_z := by
        have hmem : RatFunc.C (algebraMap K₀ K (pbK.basis.repr a j)) ∈ Set.range ι_X := by
          rw [hιX_range_eq]
          exact ⟨RatFunc.C (pbK.basis.repr a j), ratFuncMapHom_C K₀ K (pbK.basis.repr a j)⟩
        obtain ⟨u, hu⟩ := hmem
        rw [← hu]
        exact (RingHom.congr_fun hι u) ▸ A_z.algebraMap_mem u
      have hz_pow : RatFunc.C (AdjoinRoot.root (P.map (algebraMap R₂ K₀))) ^ j.1 ∈ A_z :=
        A_z.pow_mem (IntermediateField.mem_adjoin_simple_self (RatFunc F₁) z_KT) j.1
      exact A_z.mul_mem hbase hz_pow
    have hT_sub : (RatFunc.X : KT) ∈ A_z := by
      have hmem : (RatFunc.X : KT) ∈ Set.range ι_X := by
        rw [hιX_range_eq]; exact ⟨RatFunc.X, ratFuncMapHom_X K₀ K⟩
      obtain ⟨u, hu⟩ := hmem
      rw [← hu]
      exact (RingHom.congr_fun hι u) ▸ A_z.algebraMap_mem u
    have hpoly_sub : ∀ f : K[X], algebraMap K[X] KT f ∈ A_z := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact A_z.add_mem ih₁ ih₂
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        exact A_z.mul_mem (hK_sub a) (A_z.pow_mem hT_sub n)
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective K[X] w
    rw [div_eq_mul_inv]
    exact A_z.mul_mem (hpoly_sub p) (A_z.inv_mem (hpoly_sub q))
  have _ : FiniteDimensional (RatFunc F₁) A_z := IntermediateField.adjoin.finiteDimensional hz_alg
  have hEquivAz : A_z ≃ₗ[RatFunc F₁] KT :=
    ((IntermediateField.equivOfEq hA_z_top).trans IntermediateField.topEquiv).toLinearEquiv
  have hfin_inst : FiniteDimensional (RatFunc F₁) KT := Module.Finite.equiv hEquivAz
  have hfinKT_le : Module.finrank (RatFunc F₁) KT ≤ P.natDegree := by
    rw [← hEquivAz.finrank_eq, IntermediateField.adjoin.finrank hz_alg]
    have hPdeg : P_rat.natDegree = P.natDegree := by
      dsimp only [P_rat]
      rw [(hP_monic.map _).natDegree_map, hP_monic.natDegree_map]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hP_rat_eval)
      hP_rat_mon.ne_zero).trans_eq hPdeg
  have hfinKT_ge : P.natDegree ≤ Module.finrank (RatFunc F₁) KT := by
    simpa using hz_li.fintype_card_le_finrank
  exact ⟨hfin_inst, le_antisymm hfinKT_le hfinKT_ge, hA_z_top⟩

/-- Over any finite field extension `E / k(T, U)`, the generic slice `P(X, T X + U, Z) ∈ E[X][Z]`
admits no nontrivial monic factorization. -/
private lemma generic_slice_no_monic_factorization {k : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] (P : (MvPolynomial (Fin 2) k)[X]) (hP_monic : P.Monic)
    (hP_irred : Irreducible P)
    {E : Type*} [Field E] [Algebra (RatFunc (RatFunc k)) E]
    [FiniteDimensional (RatFunc (RatFunc k)) E]
    {A B : E[X][X]} (hA_mon : A.Monic) (hB_mon : B.Monic)
    (hA_pos : 0 < A.natDegree) (hA_lt : A.natDegree < P.natDegree) :
    let F₁ := RatFunc (RatFunc k)
    let φ_E : MvPolynomial (Fin 2) k →+* E[X] :=
      MvPolynomial.eval₂Hom
        (Polynomial.C.comp ((algebraMap F₁ E).comp (RatFunc.C.comp RatFunc.C)))
        ![Polynomial.X,
          Polynomial.C (algebraMap F₁ E (RatFunc.C RatFunc.X)) * Polynomial.X +
            Polynomial.C (algebraMap F₁ E RatFunc.X)]
    P.map φ_E ≠ A * B := by
  intro F₁ φ_E hfac
  let R₂ := MvPolynomial (Fin 2) k
  let K₀ := FractionRing R₂
  let kT := RatFunc k
  have hP₀_irred : Irreducible (P.map (algebraMap R₂ K₀)) :=
    (hP_monic.irreducible_iff_irreducible_map_fraction_map).mp hP_irred
  have _ : Fact (Irreducible (P.map (algebraMap R₂ K₀))) := ⟨hP₀_irred⟩
  let K := AdjoinRoot (P.map (algebraMap R₂ K₀))
  have _ : FiniteDimensional K₀ K := (AdjoinRoot.powerBasis (hP_monic.map _).ne_zero).finite
  let KT := RatFunc K
  let x : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 0))
  let y : K := algebraMap K₀ K (algebraMap R₂ K₀ (MvPolynomial.X 1))
  let z : K := AdjoinRoot.root (P.map (algebraMap R₂ K₀))
  let x_KT : KT := RatFunc.C x
  let y_KT : KT := RatFunc.C y
  let z_KT : KT := RatFunc.C z
  have _ : CharZero kT := charZero_of_injective_algebraMap (algebraMap k kT).injective
  have _ : CharZero F₁ := charZero_of_injective_algebraMap (algebraMap kT F₁).injective
  have _ : Algebra.IsIntegral F₁ E := Algebra.IsIntegral.of_finite F₁ E
  let pbE : PowerBasis F₁ E := Field.powerBasisOfFiniteOfSeparable F₁ E
  let m : F₁[X] := minpoly F₁ pbE.gen
  have hm_mon : m.Monic := minpoly.monic pbE.isIntegral_gen
  have hm_irred : Irreducible m := minpoly.irreducible pbE.isIntegral_gen
  have hm_KT_irred : Irreducible (m.map (shearHom k K)) :=
    irreducible_map_shearHom hm_mon hm_irred
  have _ : Fact (Irreducible (m.map (shearHom k K))) := ⟨hm_KT_irred⟩
  let L_big := AdjoinRoot (m.map (shearHom k K))
  let pbL : PowerBasis KT L_big := AdjoinRoot.powerBasis (hm_mon.map _).ne_zero
  have _ : FiniteDimensional KT L_big := pbL.finite
  have hfinL_KT : Module.finrank KT L_big = m.natDegree := by
    rw [pbL.finrank]
    change (m.map (shearHom k K)).natDegree = m.natDegree
    exact hm_mon.natDegree_map _
  have hr_pos : 0 < m.natDegree := by
    have : m.natDegree = pbE.dim := (pbE.natDegree_minpoly).symm
    rw [this, ← pbE.finrank]
    exact Module.finrank_pos
  let _ : Algebra F₁ KT := (shearHom k K).toAlgebra
  have _ : IsScalarTower F₁ KT L_big := inferInstance
  let θ_big : L_big := AdjoinRoot.root (m.map (shearHom k K))
  have hθ_eval : Polynomial.aeval θ_big m = 0 := by
    rw [Polynomial.aeval_def]
    have hcomp : m.eval₂ (algebraMap F₁ L_big) θ_big =
        (m.map (shearHom k K)).eval₂ (algebraMap KT L_big) θ_big := by
      rw [Polynomial.eval₂_map]; congr 1
    rw [hcomp]
    exact AdjoinRoot.eval₂_root (m.map (shearHom k K))
  let j_E : E →ₐ[F₁] L_big := pbE.lift θ_big hθ_eval
  let x_big : L_big := algebraMap KT L_big x_KT
  let z_big : L_big := algebraMap KT L_big z_KT
  have hjEX_inj : Function.Injective (Polynomial.eval₂RingHom j_E.toRingHom x_big) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra hq0
    let _ : Algebra E L_big := j_E.toRingHom.toAlgebra
    have _ : IsScalarTower F₁ E L_big :=
      IsScalarTower.of_algebraMap_eq (fun a ↦ (j_E.commutes a).symm)
    have hx_intE : IsIntegral E x_big := by
      rw [← isAlgebraic_iff_isIntegral]
      exact ⟨q, hq0, by rw [Polynomial.aeval_def]; exact hq⟩
    have hx_intF : IsIntegral F₁ x_big := isIntegral_trans _ hx_intE
    rw [← isAlgebraic_iff_isIntegral] at hx_intF
    obtain ⟨Q, hQ0, hQx⟩ := hx_intF
    have hQx_KT : Polynomial.eval₂RingHom (shearHom k K) x_KT Q = 0 := by
      apply (algebraMap KT L_big).injective
      rw [map_zero, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
      rw [Polynomial.aeval_def] at hQx
      convert hQx using 1
      congr 1
    exact hQ0 (transcendental_C_x_over_shearHom k K (hQx_KT.trans (map_zero _).symm))
  let j_EX : RatFunc E →+* L_big := IsFractionRing.lift hjEX_inj
  have hιX_inj : Function.Injective (Polynomial.eval₂RingHom (shearHom k K) x_KT) :=
    transcendental_C_x_over_shearHom k K
  let ι_X : RatFunc F₁ →+* KT := IsFractionRing.lift hιX_inj
  have hcompat_EX : j_EX.comp (ratFuncMapHom F₁ E) = (algebraMap KT L_big).comp ι_X := by
    apply IsFractionRing.ringHom_ext (A := F₁[X])
    intro p
    simp only [RingHom.comp_apply, ratFuncMapHom_algebraMap]
    change j_EX (algebraMap E[X] (RatFunc E) (p.map (algebraMap F₁ E))) =
      algebraMap KT L_big (ι_X (algebraMap F₁[X] (RatFunc F₁) p))
    dsimp only [j_EX, ι_X]
    rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    change (p.map (algebraMap F₁ E)).eval₂ j_E.toRingHom x_big =
      algebraMap KT L_big (p.eval₂ (shearHom k K) x_KT)
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    ext a
    exact j_E.commutes a
  let _ : Algebra (RatFunc F₁) KT := ι_X.toAlgebra
  let _ : Algebra (RatFunc F₁) (RatFunc E) := (ratFuncMapHom F₁ E).toAlgebra
  let _ : Algebra (RatFunc E) L_big := j_EX.toAlgebra
  have _ : IsScalarTower (RatFunc F₁) KT L_big := inferInstance
  have _ : IsScalarTower (RatFunc F₁) (RatFunc E) L_big :=
    IsScalarTower.of_algebraMap_eq (fun u ↦ (RingHom.congr_fun hcompat_EX u).symm)
  obtain ⟨_, hfinKT, hAz⟩ := finrank_ratFunc_adjoinRoot_of_ιX P hP_monic rfl
  have hfin_EX_le : Module.finrank (RatFunc F₁) (RatFunc E) ≤ m.natDegree :=
    finrank_ratFunc_le_of_powerBasis rfl pbE
  have hθ_mem : pbL.gen ∈ IntermediateField.adjoin (RatFunc E) ({z_big} : Set L_big) := by
    have heq : pbL.gen = algebraMap (RatFunc E) L_big (RatFunc.C pbE.gen) := by
      change θ_big = j_EX (RatFunc.C pbE.gen)
      dsimp only [j_EX]
      rw [← RatFunc.algebraMap_C, IsFractionRing.lift_algebraMap]
      change θ_big = (Polynomial.C pbE.gen).eval₂ j_E.toRingHom x_big
      rw [Polynomial.eval₂_C]
      exact (pbE.lift_gen θ_big hθ_eval).symm
    rw [heq]
    exact IntermediateField.algebraMap_mem _ _
  have hmin_ge : P.natDegree ≤ (minpoly (RatFunc E) z_big).natDegree :=
    minpoly_natDegree_ge_of_tower hr_pos hfinKT hfinL_KT hfin_EX_le hAz pbL hθ_mem
  have hP_eval : Polynomial.aeval z_big ((P.map φ_E).map (algebraMap E[X] (RatFunc E))) = 0 := by
    rw [Polynomial.aeval_def]
    change ((P.map φ_E).map (algebraMap E[X] (RatFunc E))).eval₂ j_EX z_big = 0
    rw [Polynomial.eval₂_map, Polynomial.eval₂_map]
    have hcomp : (j_EX.comp (algebraMap E[X] (RatFunc E))).comp φ_E =
        ((algebraMap KT L_big).comp RatFunc.C).comp
          ((algebraMap K₀ K).comp (algebraMap R₂ K₀)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, φ_E, MvPolynomial.eval₂Hom_C, j_EX,
          IsFractionRing.lift_algebraMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        have hjc := j_E.commutes (RatFunc.C (RatFunc.C c))
        change j_E (algebraMap F₁ E (RatFunc.C (RatFunc.C c))) = _
        rw [hjc]
        change algebraMap KT L_big (shearHom k K (RatFunc.C (RatFunc.C c))) = _
        rw [shearHom_C, ratFuncMapHom_C]
        congr 2
      · intro idx
        fin_cases idx
        · simp only [RingHom.comp_apply, φ_E, MvPolynomial.eval₂Hom_X',
            j_EX, IsFractionRing.lift_algebraMap, Polynomial.coe_eval₂RingHom]
          change Polynomial.eval₂ j_E.toRingHom x_big Polynomial.X = _
          rw [Polynomial.eval₂_X]
          rfl
        · simp only [RingHom.comp_apply, φ_E, MvPolynomial.eval₂Hom_X',
            j_EX, IsFractionRing.lift_algebraMap, Polynomial.coe_eval₂RingHom]
          change Polynomial.eval₂ j_E.toRingHom x_big
            (Polynomial.C (algebraMap F₁ E (RatFunc.C RatFunc.X)) * Polynomial.X +
              Polynomial.C (algebraMap F₁ E RatFunc.X)) = _
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X, Polynomial.eval₂_C]
          have hjT := j_E.commutes (RatFunc.C RatFunc.X)
          have hjU := j_E.commutes RatFunc.X
          change j_E (algebraMap F₁ E (RatFunc.C RatFunc.X)) * x_big +
              j_E (algebraMap F₁ E RatFunc.X) = _
          rw [hjT, hjU]
          change algebraMap KT L_big (shearHom k K (RatFunc.C RatFunc.X)) *
              algebraMap KT L_big x_KT + algebraMap KT L_big (shearHom k K RatFunc.X) = _
          rw [← map_mul, ← map_add, shearHom_C, ratFuncMapHom_X, shearHom_X]
          congr 1
          change RatFunc.X * x_KT + (y_KT - RatFunc.X * x_KT) = y_KT
          ring
    rw [hcomp]
    change Polynomial.eval₂ (((algebraMap KT L_big).comp RatFunc.C).comp
        ((algebraMap K₀ K).comp (algebraMap R₂ K₀)))
      (((algebraMap KT L_big).comp RatFunc.C) z) P = 0
    rw [← Polynomial.hom_eval₂ P ((algebraMap K₀ K).comp (algebraMap R₂ K₀))
      ((algebraMap KT L_big).comp RatFunc.C) z, ← Polynomial.eval₂_map]
    have hroot : (P.map (algebraMap R₂ K₀)).eval₂ (algebraMap K₀ K) z = 0 :=
      AdjoinRoot.eval₂_root (P.map (algebraMap R₂ K₀))
    rw [hroot, map_zero]
  rw [hfac, Polynomial.map_mul, map_mul] at hP_eval
  have hAB_deg : A.natDegree + B.natDegree = P.natDegree := by
    have h1 := congrArg Polynomial.natDegree hfac
    rw [hP_monic.natDegree_map, Polynomial.natDegree_mul hA_mon.ne_zero hB_mon.ne_zero] at h1
    exact h1.symm
  rcases mul_eq_zero.mp hP_eval with hAz | hBz
  · have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc E) z_big hAz)
      (hA_mon.map _).ne_zero
    rw [hA_mon.natDegree_map] at hle
    omega
  · have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd (RatFunc E) z_big hBz)
      (hB_mon.map _).ne_zero
    rw [hB_mon.natDegree_map] at hle
    omega

/-- Embedding `k[a, b] →+* k(T, U)` sending `a ↦ T`, `b ↦ U` is injective and generates `k(T, U)`
as a field of fractions. -/
private lemma ratFunc_ratFunc_of_mvPoly_fin2 {k : Type*} [Field k] :
    let φ : MvPolynomial (Fin 2) k →+* RatFunc (RatFunc k) :=
      MvPolynomial.eval₂Hom (RatFunc.C.comp RatFunc.C) ![RatFunc.C RatFunc.X, RatFunc.X]
    Function.Injective φ ∧
      ∀ z : RatFunc (RatFunc k), ∃ p q : MvPolynomial (Fin 2) k, q ≠ 0 ∧ φ q * z = φ p := by
  intro φ
  let kT := RatFunc k
  let F₁ := RatFunc kT
  let fwd : MvPolynomial (Fin 2) k →+* k[X][X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      ![Polynomial.C Polynomial.X, Polynomial.X]
  let bwd : k[X][X] →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (MvPolynomial.X 1)
  have hbf : bwd.comp fwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [fwd, bwd]
    · intro i; fin_cases i <;> simp [fwd, bwd]
  have hfb : fwd.comp bwd = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext c; simp [fwd, bwd]
      · simp [fwd, bwd]
    · simp [fwd, bwd]
  have hfwd_inj : Function.Injective fwd :=
    Function.LeftInverse.injective (fun x ↦ RingHom.congr_fun hbf x)
  have hφ_eq :
      φ = (algebraMap kT[X] F₁).comp ((Polynomial.mapRingHom (algebraMap k[X] kT)).comp fwd) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ, fwd, kT, F₁, RatFunc.algebraMap_C]
    · intro i
      fin_cases i
      · simp [φ, fwd, kT, F₁, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      · simp [φ, fwd, kT, F₁, RatFunc.algebraMap_X]
  have hφ_inj : Function.Injective φ := by
    rw [hφ_eq]
    exact (IsFractionRing.injective kT[X] F₁).comp
      ((Polynomial.map_injective _ (IsFractionRing.injective k[X] kT)).comp hfwd_inj)
  refine ⟨hφ_inj, fun z ↦ ?_⟩
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective kT[X] z
  have hclear : ∀ f : kT[X], ∃ d : k[X], d ≠ 0 ∧ ∃ g : k[X][X],
      Polynomial.C (algebraMap k[X] kT d) * f = g.map (algebraMap k[X] kT) := by
    intro f
    have hcoeff : ∀ i ∈ f.support, ∃ p q : k[X], q ≠ 0 ∧
        algebraMap k[X] kT q * f.coeff i = algebraMap k[X] kT p := by
      intro i _
      obtain ⟨p, q, hq, hf⟩ := IsFractionRing.div_surjective k[X] (f.coeff i)
      refine ⟨p, q, nonZeroDivisors.ne_zero hq, ?_⟩
      rw [← hf, mul_div_cancel₀ _ (fun h ↦ nonZeroDivisors.ne_zero hq
        (IsFractionRing.injective k[X] kT (h.trans (map_zero _).symm)))]
    let p : ℕ → k[X] := fun i ↦ if h : i ∈ f.support then Classical.choose (hcoeff i h) else 0
    let q : ℕ → k[X] := fun i ↦
      if h : i ∈ f.support then Classical.choose (Classical.choose_spec (hcoeff i h)) else 1
    have hq0 : ∀ i, q i ≠ 0 := by
      intro i; dsimp only [q]; split_ifs with h
      · exact (Classical.choose_spec (Classical.choose_spec (hcoeff i h))).1
      · exact one_ne_zero
    let d : k[X] := ∏ i ∈ f.support, q i
    have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq0 i
    let g : k[X][X] := ∑ i ∈ f.support,
      Polynomial.monomial i ((∏ j ∈ f.support.erase i, q j) * p i)
    refine ⟨d, hd0, g, ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    dsimp only [g]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    by_cases hn : n ∈ f.support
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte, map_mul]
        have hdsplit : d = (∏ j ∈ f.support.erase n, q j) * q n :=
          (Finset.prod_erase_mul f.support q hn).symm
        rw [hdsplit, map_mul, mul_assoc]
        congr 1
        simp only [p, q, hn, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec (hcoeff n hn))).2
      · intro i _ hin; simp [hin]
      · intro hnot; exact absurd hn hnot
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hn, mul_zero, map_zero]
      · intro i hi; have : i ≠ n := fun h ↦ hn (h ▸ hi); simp [this]
  obtain ⟨d₁, hd₁0, g₁, hg₁⟩ := hclear P
  obtain ⟨d₂, hd₂0, g₂, hg₂⟩ := hclear Q
  let numPoly : k[X][X] := Polynomial.C d₂ * g₁
  let denPoly : k[X][X] := Polynomial.C d₁ * g₂
  have hden0 : denPoly ≠ 0 := by
    intro h0
    have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
    have h1 := congrArg (Polynomial.map (algebraMap k[X] kT)) h0
    rw [Polynomial.map_zero, Polynomial.map_mul, Polynomial.map_C, ← hg₂, ← mul_assoc,
      ← Polynomial.C_mul, ← map_mul] at h1
    have hd12 : Polynomial.C (algebraMap k[X] kT (d₁ * d₂)) ≠ 0 := by
      intro hc
      have := Polynomial.C_eq_zero.mp hc
      exact mul_ne_zero hd₁0 hd₂0 (IsFractionRing.injective k[X] kT (this.trans (map_zero _).symm))
    exact hQ0 ((mul_eq_zero.mp h1).resolve_left hd12)
  have hfb' : ∀ x : k[X][X], fwd (bwd x) = x := fun x ↦ RingHom.congr_fun hfb x
  refine ⟨bwd numPoly, bwd denPoly, fun h0 ↦ hden0 (by
    have h1 := congrArg fwd h0; rw [hfb', map_zero] at h1; exact h1), ?_⟩
  rw [hφ_eq]
  simp only [RingHom.comp_apply, hfb']
  have hQne : algebraMap kT[X] F₁ Q ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hQ
    (IsFractionRing.injective kT[X] F₁ (h.trans (map_zero _).symm))
  rw [mul_div_assoc', div_eq_iff hQne, ← map_mul, ← map_mul]
  congr 1
  change (Polynomial.C d₁ * g₂).map (algebraMap k[X] kT) * P =
    (Polynomial.C d₂ * g₁).map (algebraMap k[X] kT) * Q
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C, ← hg₁, ← hg₂]
  ring

/-- **Algebraic Bertini Irreducibility Theorem:** for an algebraically closed field `k` of
characteristic zero and a monic irreducible polynomial `P(X, Y, Z) ∈ k[X, Y][Z]`, there exists a
nonzero polynomial `G ∈ k[a, b]` such that whenever `G(a, b) ≠ 0`, the affine slice
`P(X, a X + b, Z) ∈ k[X][Z]` is irreducible. -/
theorem exists_poly_irreducible_slice {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    (P : (MvPolynomial (Fin 2) k)[X]) (hP_monic : P.Monic) (hP_irred : Irreducible P) :
    ∃ G : MvPolynomial (Fin 2) k, G ≠ 0 ∧
      ∀ a b : k, MvPolynomial.eval ![a, b] G ≠ 0 →
        Irreducible (P.map (MvPolynomial.eval₂Hom Polynomial.C
          ![Polynomial.X, Polynomial.C a * Polynomial.X + Polynomial.C b])) := by
  classical
  let R_ab := MvPolynomial (Fin 2) k
  let F₁ := RatFunc (RatFunc k)
  let d := P.natDegree
  have hd_pos : 1 ≤ d := by
    by_contra hlt
    have h0 : d = 0 := by omega
    have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic h0
    exact hP_irred.not_isUnit (h1 ▸ isUnit_one)
  let M : ℕ := max 1 ((Finset.range d).sup fun i ↦ (P.coeff i).totalDegree)
  let B : ℕ := M * d
  let φ_F₁ : R_ab →+* F₁ :=
    MvPolynomial.eval₂Hom (RatFunc.C.comp RatFunc.C) ![RatFunc.C RatFunc.X, RatFunc.X]
  have hφ_inj : Function.Injective φ_F₁ := (ratFunc_ratFunc_of_mvPoly_fin2 (k := k)).1
  have hφ_frac : ∀ z : F₁, ∃ p q : R_ab, q ≠ 0 ∧ φ_F₁ q * z = φ_F₁ p :=
    (ratFunc_ratFunc_of_mvPoly_fin2 (k := k)).2
  have hex_G : ∀ d₁ : ℕ, 0 < d₁ → d₁ < d → ∃ Gd : R_ab, Gd ≠ 0 ∧
      ∀ a b : k, MvPolynomial.eval ![a, b] Gd ≠ 0 →
        ∀ A B_p : k[X][X], A.Monic → B_p.Monic → A.natDegree = d₁ →
          (∀ i, (A.coeff i).natDegree ≤ B) → (∀ i, (B_p.coeff i).natDegree ≤ B) →
          P.map (MvPolynomial.eval₂Hom Polynomial.C
            ![Polynomial.X, Polynomial.C a * Polynomial.X + Polynomial.C b]) ≠ A * B_p := by
    intro d₁ hd₁_pos hd₁_lt
    let d₂ := d - d₁
    let σ := (Fin d₁ × Fin (B + 1)) ⊕ (Fin d₂ × Fin (B + 1))
    let S_ring := MvPolynomial σ R_ab
    let P_univ : S_ring[X][X] := P.map (MvPolynomial.eval₂Hom
      (Polynomial.C.comp (MvPolynomial.C.comp MvPolynomial.C))
      ![Polynomial.X,
        Polynomial.C (MvPolynomial.C (MvPolynomial.X 0)) * Polynomial.X +
          Polynomial.C (MvPolynomial.C (MvPolynomial.X 1))])
    let A_univ : S_ring[X][X] := Polynomial.X ^ d₁ +
      ∑ i : Fin d₁, Polynomial.monomial i.1
        (∑ j : Fin (B + 1), Polynomial.monomial j.1 (MvPolynomial.X (Sum.inl (i, j))))
    let B_univ : S_ring[X][X] := Polynomial.X ^ d₂ +
      ∑ i : Fin d₂, Polynomial.monomial i.1
        (∑ j : Fin (B + 1), Polynomial.monomial j.1 (MvPolynomial.X (Sum.inr (i, j))))
    let Δ_univ : S_ring[X][X] := P_univ - A_univ * B_univ
    let I_d : Ideal S_ring :=
      Ideal.span (Set.range fun p : ℕ × ℕ ↦ (Δ_univ.coeff p.1).coeff p.2)
    let Φ_F₁ : S_ring →+* MvPolynomial σ F₁ := MvPolynomial.map φ_F₁
    let J : Ideal (MvPolynomial σ F₁) := Ideal.map Φ_F₁ I_d
    have hJ_top : J = ⊤ := by
      by_contra hne
      obtain ⟨𝔪, h𝔪_max, hJ𝔪⟩ := Ideal.exists_le_maximal J hne
      let E := MvPolynomial σ F₁ ⧸ 𝔪
      let _ : Field E := Ideal.Quotient.field 𝔪
      have _ : Algebra.IsIntegral F₁ E :=
        Algebra.isIntegral_def.mpr
          (MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
            (Ideal.Quotient.mk 𝔪) Ideal.Quotient.mk_surjective)
      have _ : Algebra.FiniteType F₁ (MvPolynomial σ F₁) := inferInstance
      have _ : Algebra.FiniteType F₁ E :=
        Algebra.FiniteType.of_surjective
          (Ideal.Quotient.mkₐ F₁ 𝔪) Ideal.Quotient.mk_surjective
      have _ : FiniteDimensional F₁ E := Algebra.IsIntegral.finite
      let q : S_ring →+* E := (Ideal.Quotient.mk 𝔪).comp Φ_F₁
      have hq_kill : ∀ f ∈ I_d, q f = 0 := fun f hf ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact hJ𝔪 (Ideal.mem_map_of_mem Φ_F₁ hf)
      let map2 : S_ring[X][X] →+* E[X][X] := Polynomial.mapRingHom (Polynomial.mapRingHom q)
      have hΔ0 : map2 Δ_univ = 0 := by
        ext i j
        simp only [map2, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
        exact hq_kill _ (Ideal.subset_span ⟨(i, j), rfl⟩)
      have hfacE : map2 P_univ = map2 A_univ * map2 B_univ :=
        sub_eq_zero.mp (by simpa [Δ_univ] using hΔ0)
      have hdeg_sumA : (∑ i : Fin d₁, Polynomial.monomial i.1
          (∑ j : Fin (B + 1), Polynomial.monomial j.1
            (q (MvPolynomial.X (Sum.inl (i, j)))))).degree < (d₁ : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d₁)).mpr fun i _ ↦
          (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
      have hAE_eq : map2 A_univ = Polynomial.X ^ d₁ +
          ∑ i : Fin d₁, Polynomial.monomial i.1
            (∑ j : Fin (B + 1), Polynomial.monomial j.1
              (q (MvPolynomial.X (Sum.inl (i, j))))) := by
        simp [map2, A_univ, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.map_pow]
      have hAE_mon : (map2 A_univ).Monic := by
        rw [hAE_eq]
        exact (Polynomial.monic_X_pow d₁).add_of_left
          (by rwa [Polynomial.degree_X_pow])
      have hAE_deg : (map2 A_univ).natDegree = d₁ := by
        have hdeg : (map2 A_univ).degree = (d₁ : WithBot ℕ) := by
          rw [hAE_eq, Polynomial.degree_add_eq_left_of_degree_lt
            (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]
        exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
      have hBE_mon : (map2 B_univ).Monic := by
        have hdeg_sum : (∑ i : Fin d₂, Polynomial.monomial i.1
            (∑ j : Fin (B + 1), Polynomial.monomial j.1
              (q (MvPolynomial.X (Sum.inr (i, j)))))).degree < (d₂ : WithBot ℕ) := by
          refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d₂)).mpr fun i _ ↦
            (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
        have hBE_eq : map2 B_univ = Polynomial.X ^ d₂ +
            ∑ i : Fin d₂, Polynomial.monomial i.1
              (∑ j : Fin (B + 1), Polynomial.monomial j.1
                (q (MvPolynomial.X (Sum.inr (i, j))))) := by
          simp [map2, B_univ, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.map_pow]
        rw [hBE_eq]
        exact (Polynomial.monic_X_pow d₂).add_of_left
          (by rwa [Polynomial.degree_X_pow])
      have hPE_eq : map2 P_univ = P.map (MvPolynomial.eval₂Hom
          (Polynomial.C.comp ((algebraMap F₁ E).comp (RatFunc.C.comp RatFunc.C)))
          ![Polynomial.X,
            Polynomial.C (algebraMap F₁ E (RatFunc.C RatFunc.X)) * Polynomial.X +
              Polynomial.C (algebraMap F₁ E RatFunc.X)]) := by
        dsimp only [map2, P_univ]
        rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_C,
            Polynomial.map_C]
          dsimp only [q, Φ_F₁]
          rw [RingHom.comp_apply, MvPolynomial.map_C]
          dsimp only [φ_F₁]
          rw [MvPolynomial.eval₂Hom_C]
          rfl
        · intro idx
          fin_cases idx
          · simp [Polynomial.map_X]
          · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_X']
            change Polynomial.map q
                (Polynomial.C (MvPolynomial.C (MvPolynomial.X 0)) * Polynomial.X +
                  Polynomial.C (MvPolynomial.C (MvPolynomial.X 1))) =
              Polynomial.C (algebraMap F₁ E (RatFunc.C RatFunc.X)) * Polynomial.X +
                Polynomial.C (algebraMap F₁ E RatFunc.X)
            rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
              Polynomial.map_X]
            dsimp only [q, Φ_F₁]
            rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.map_C]
            dsimp only [φ_F₁]
            rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
            rfl
      rw [hPE_eq] at hfacE
      exact generic_slice_no_monic_factorization P hP_monic hP_irred hAE_mon hBE_mon
        (hAE_deg.symm ▸ hd₁_pos) (hAE_deg.symm ▸ hd₁_lt) hfacE
    have h1J : (1 : MvPolynomial σ F₁) ∈ Ideal.span (Φ_F₁ '' (I_d : Set S_ring)) := by
      have h : (1 : MvPolynomial σ F₁) ∈ J := hJ_top.symm ▸ Submodule.mem_top
      exact h
    rw [Submodule.mem_span_set] at h1J
    obtain ⟨c, hc_supp, hc_sum⟩ := h1J
    have hclear_mv : ∀ f : MvPolynomial σ F₁, ∃ q : R_ab, q ≠ 0 ∧
        ∃ g : S_ring, MvPolynomial.C (φ_F₁ q) * f = Φ_F₁ g := by
      intro f
      have hterm : ∀ m ∈ f.support, ∃ p q : R_ab, q ≠ 0 ∧
          φ_F₁ q * f.coeff m = φ_F₁ p := fun m _ ↦ hφ_frac (f.coeff m)
      let p : (σ →₀ ℕ) → R_ab := fun m ↦
        if h : m ∈ f.support then Classical.choose (hterm m h) else 0
      let q : (σ →₀ ℕ) → R_ab := fun m ↦
        if h : m ∈ f.support then Classical.choose (Classical.choose_spec (hterm m h)) else 1
      have hq0 : ∀ m, q m ≠ 0 := by
        intro m; dsimp only [q]; split_ifs with h
        · exact (Classical.choose_spec (Classical.choose_spec (hterm m h))).1
        · exact one_ne_zero
      let D : R_ab := ∏ m ∈ f.support, q m
      have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hq0 m
      let g : S_ring := ∑ m ∈ f.support,
        MvPolynomial.monomial m ((∏ m' ∈ f.support.erase m, q m') * p m)
      refine ⟨D, hD0, g, ?_⟩
      ext m
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      dsimp only [g]
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      by_cases hm : m ∈ f.support
      · rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte, map_mul]
          have hDsplit : D = (∏ m' ∈ f.support.erase m, q m') * q m :=
            (Finset.prod_erase_mul f.support q hm).symm
          rw [hDsplit, map_mul, mul_assoc]
          congr 1
          simp only [p, q, hm, ↓reduceDIte]
          exact (Classical.choose_spec (Classical.choose_spec (hterm m hm))).2
        · intro m' _ hne; simp [hne]
        · intro hnot; exact absurd hm hnot
      · rw [Finset.sum_eq_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, map_zero]
        · intro m' hm'; have : m' ≠ m := fun h ↦ hm (h ▸ hm'); simp [this]
    let q_t : MvPolynomial σ F₁ → R_ab := fun t ↦ Classical.choose (hclear_mv (c t))
    have hq_t0 : ∀ t, q_t t ≠ 0 := fun t ↦ (Classical.choose_spec (hclear_mv (c t))).1
    let g_t : MvPolynomial σ F₁ → S_ring := fun t ↦
      Classical.choose (Classical.choose_spec (hclear_mv (c t))).2
    have hqg_t : ∀ t, MvPolynomial.C (φ_F₁ (q_t t)) * c t = Φ_F₁ (g_t t) :=
      fun t ↦ Classical.choose_spec (Classical.choose_spec (hclear_mv (c t))).2
    let Gd : R_ab := ∏ t ∈ c.support, q_t t
    have hGd0 : Gd ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦ hq_t0 t
    have hGd_mem : MvPolynomial.C Gd ∈ I_d := by
      let pre : MvPolynomial σ F₁ → S_ring := fun t ↦
        if h : t ∈ Φ_F₁ '' (I_d : Set S_ring) then Classical.choose h else 0
      have hpre_mem : ∀ t ∈ c.support, pre t ∈ I_d := fun t ht ↦ by
        simp only [pre, hc_supp ht, ↓reduceDIte]
        exact (Classical.choose_spec (hc_supp ht)).1
      have hpre_eq : ∀ t ∈ c.support, Φ_F₁ (pre t) = t := fun t ht ↦ by
        simp only [pre, hc_supp ht, ↓reduceDIte]
        exact (Classical.choose_spec (hc_supp ht)).2
      let s_elt : S_ring := ∑ t ∈ c.support,
        MvPolynomial.C (∏ u ∈ c.support.erase t, q_t u) * g_t t * pre t
      have hs_mem : s_elt ∈ I_d :=
        I_d.sum_mem fun t ht ↦ I_d.mul_mem_left _ (hpre_mem t ht)
      have hΦ_eq : Φ_F₁ (MvPolynomial.C Gd) = Φ_F₁ s_elt := by
        have hGdC : Φ_F₁ (MvPolynomial.C Gd) = MvPolynomial.C (φ_F₁ Gd) * 1 := by
          dsimp only [Φ_F₁]
          rw [MvPolynomial.map_C, mul_one]
        rw [hGdC, ← hc_sum, Finsupp.sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hGsplit : Gd = (∏ u ∈ c.support.erase t, q_t u) * q_t t :=
          (Finset.prod_erase_mul c.support q_t ht).symm
        calc MvPolynomial.C (φ_F₁ Gd) * (c t • t)
            = MvPolynomial.C (φ_F₁ (∏ u ∈ c.support.erase t, q_t u)) *
                (MvPolynomial.C (φ_F₁ (q_t t)) * c t) * t := by
              rw [smul_eq_mul, hGsplit, map_mul, map_mul]; ring
          _ = Φ_F₁ (MvPolynomial.C (∏ u ∈ c.support.erase t, q_t u)) *
                Φ_F₁ (g_t t) * Φ_F₁ (pre t) := by
              rw [hqg_t t, hpre_eq t ht]; dsimp only [Φ_F₁]; rw [MvPolynomial.map_C]
          _ = Φ_F₁ (MvPolynomial.C (∏ u ∈ c.support.erase t, q_t u) * g_t t * pre t) := by
              rw [map_mul, map_mul]
      have hΦ_inj : Function.Injective Φ_F₁ := MvPolynomial.map_injective φ_F₁ hφ_inj
      exact hΦ_inj hΦ_eq ▸ hs_mem
    refine ⟨Gd, hGd0, fun a b hab A B_p hA_mon hB_mon hA_deg hA_bd hB_bd hfac ↦ ?_⟩
    have hB_deg : B_p.natDegree = d₂ := by
      have h1 := congrArg Polynomial.natDegree hfac
      rw [hP_monic.natDegree_map, Polynomial.natDegree_mul hA_mon.ne_zero hB_mon.ne_zero, hA_deg]
        at h1
      omega
    let ev : S_ring →+* k := MvPolynomial.eval₂Hom (MvPolynomial.eval ![a, b]) fun s ↦
      match s with
      | Sum.inl (i, j) => (A.coeff i.1).coeff j.1
      | Sum.inr (i, j) => (B_p.coeff i.1).coeff j.1
    let mapk : S_ring[X][X] →+* k[X][X] := Polynomial.mapRingHom (Polynomial.mapRingHom ev)
    have hAk : mapk A_univ = A := by
      refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun i ↦ ?_)
      simp only [mapk, A_univ, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      by_cases hi : i < d₁
      · have hne : i ≠ d₁ := by omega
        simp only [hne, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp only [↓reduceIte]
          refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun j ↦ ?_)
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
          by_cases hj : j ≤ B
          · rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
            · simp only [↓reduceIte]
              dsimp only [ev]
              rw [MvPolynomial.eval₂Hom_X']
            · intro j' _ hjj'; simp [Fin.ext_iff.not.mp hjj']
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hA_bd i) (by omega))]
            intro j' _; have : j'.1 ≠ j := by omega
            simp [this]
        · intro i' _ hii'; simp [Fin.ext_iff.not.mp hii']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero, add_zero]
        · by_cases heq : i = d₁
          · subst heq
            simp only [↓reduceIte, ← hA_deg, Polynomial.coeff_natDegree, hA_mon.leadingCoeff]
          · simp only [heq, ↓reduceIte,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i)]
        · intro i' _; have : i'.1 ≠ i := by omega
          simp [this]
    have hBk : mapk B_univ = B_p := by
      refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun i ↦ ?_)
      simp only [mapk, B_univ, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      by_cases hi : i < d₂
      · have hne : i ≠ d₂ := by omega
        simp only [hne, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp only [↓reduceIte]
          refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun j ↦ ?_)
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
          by_cases hj : j ≤ B
          · rw [Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
            · simp only [↓reduceIte]
              dsimp only [ev]
              rw [MvPolynomial.eval₂Hom_X']
            · intro j' _ hjj'; simp [Fin.ext_iff.not.mp hjj']
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hB_bd i) (by omega))]
            intro j' _; have : j'.1 ≠ j := by omega
            simp [this]
        · intro i' _ hii'; simp [Fin.ext_iff.not.mp hii']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_eq_zero, add_zero]
        · by_cases heq : i = d₂
          · subst heq
            simp only [↓reduceIte, ← hB_deg, Polynomial.coeff_natDegree, hB_mon.leadingCoeff]
          · simp only [heq, ↓reduceIte,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B_p.natDegree < i)]
        · intro i' _; have : i'.1 ≠ i := by omega
          simp [this]
    have hPk : mapk P_univ = P.map (MvPolynomial.eval₂Hom Polynomial.C
        ![Polynomial.X, Polynomial.C a * Polynomial.X + Polynomial.C b]) := by
      dsimp only [mapk, P_univ]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_C,
          Polynomial.map_C]
        dsimp only [ev]
        rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C]
      · intro idx
        fin_cases idx
        · simp [Polynomial.map_X]
        · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_X']
          change Polynomial.map ev
              (Polynomial.C (MvPolynomial.C (MvPolynomial.X 0)) * Polynomial.X +
                Polynomial.C (MvPolynomial.C (MvPolynomial.X 1))) =
            Polynomial.C a * Polynomial.X + Polynomial.C b
          rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
            Polynomial.map_X]
          dsimp only [ev]
          rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_X,
            MvPolynomial.eval_X]
          rfl
    have hΔk : mapk Δ_univ = 0 := by
      rw [show Δ_univ = P_univ - A_univ * B_univ from rfl, map_sub, map_mul, hPk, hAk, hBk, hfac,
        sub_self]
    have hev_kill : ∀ f ∈ I_d, ev f = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ (map_zero ev) (fun x y _ _ hx hy ↦ by simp [hx, hy])
        (fun r x _ hx ↦ by simp [hx]) hf
      rintro _ ⟨⟨i, j⟩, rfl⟩
      have := congrArg (fun Q : k[X][X] ↦ (Q.coeff i).coeff j) hΔk
      simpa [mapk] using this
    have hGd_ev : MvPolynomial.eval ![a, b] Gd = 0 := by
      have h := hev_kill (MvPolynomial.C Gd) hGd_mem
      dsimp only [ev] at h
      rwa [MvPolynomial.eval₂Hom_C] at h
    exact hab hGd_ev
  -- Multiply the finitely many `G_{d₁}` for `0 < d₁ < d`.
  let Gfun : ℕ → R_ab := fun d₁ ↦
    if h : 0 < d₁ ∧ d₁ < d then Classical.choose (hex_G d₁ h.1 h.2) else 1
  have hGfun0 : ∀ d₁, Gfun d₁ ≠ 0 := by
    intro d₁; dsimp only [Gfun]; split_ifs with h
    · exact (Classical.choose_spec (hex_G d₁ h.1 h.2)).1
    · exact one_ne_zero
  let G : R_ab := ∏ d₁ ∈ Finset.Ioo 0 d, Gfun d₁
  refine ⟨G, Finset.prod_ne_zero_iff.mpr (fun d₁ _ ↦ hGfun0 d₁), fun a b hab ↦ ?_⟩
  let φ_ab : R_ab →+* k[X] := MvPolynomial.eval₂Hom Polynomial.C
    ![Polynomial.X, Polynomial.C a * Polynomial.X + Polynomial.C b]
  let P_ab : k[X][X] := P.map φ_ab
  have hP_ab_mon : P_ab.Monic := hP_monic.map φ_ab
  have hP_ab_deg : P_ab.natDegree = d := hP_monic.natDegree_map φ_ab
  refine ⟨fun hu ↦ ?_, fun A₀ B₀ hfac₀ ↦ ?_⟩
  · have h0 : P_ab.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hA₀_nu, hB₀_nu⟩
    have hlc : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
      have h := congrArg Polynomial.leadingCoeff hfac₀
      rw [hP_ab_mon.leadingCoeff, Polynomial.leadingCoeff_mul] at h
      exact h.symm
    have hA₀_unit : IsUnit A₀.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨B₀.leadingCoeff, hlc⟩
    obtain ⟨u, hu⟩ := hA₀_unit
    have hA₀_pos : 0 < A₀.natDegree := by
      by_contra h0
      have hz : A₀.natDegree = 0 := by omega
      have hA₀C : A₀ = Polynomial.C A₀.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hz]; exact Polynomial.eq_C_of_natDegree_eq_zero hz
      exact hA₀_nu (hA₀C ▸ Polynomial.isUnit_C.mpr ⟨u, hu⟩)
    have hB₀_pos : 0 < B₀.natDegree := by
      by_contra h0
      have hz : B₀.natDegree = 0 := by omega
      have hB₀_unit : IsUnit B₀.leadingCoeff :=
        isUnit_iff_exists_inv'.mpr ⟨A₀.leadingCoeff, hlc⟩
      have hB₀C : B₀ = Polynomial.C B₀.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hz]; exact Polynomial.eq_C_of_natDegree_eq_zero hz
      exact hB₀_nu (hB₀C ▸ Polynomial.isUnit_C.mpr hB₀_unit)
    let A : k[X][X] := Polynomial.C (↑u⁻¹ : k[X]) * A₀
    let B_p : k[X][X] := Polynomial.C (↑u : k[X]) * B₀
    have hA_mon : A.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
      exact Units.inv_mul u
    have hfac : P_ab = A * B_p := by
      calc P_ab = A₀ * B₀ := hfac₀
        _ = (Polynomial.C (↑u⁻¹ : k[X]) * Polynomial.C (↑u : k[X])) * (A₀ * B₀) := by
          rw [← Polynomial.C_mul, Units.inv_mul, Polynomial.C_1, one_mul]
        _ = A * B_p := by dsimp only [A, B_p]; ring
    have hB_mon : B_p.Monic := by
      have h := congrArg Polynomial.leadingCoeff hfac
      rw [hP_ab_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hA_mon.leadingCoeff, one_mul] at h
      exact h.symm
    have hA_deg : A.natDegree = A₀.natDegree :=
      Polynomial.natDegree_C_mul (Units.ne_zero u⁻¹)
    have hB_deg : B_p.natDegree = B₀.natDegree :=
      Polynomial.natDegree_C_mul (Units.ne_zero u)
    have hAB_sum : A.natDegree + B_p.natDegree = d := by
      have h := congrArg Polynomial.natDegree hfac
      rw [hP_ab_deg, Polynomial.natDegree_mul hA_mon.ne_zero hB_mon.ne_zero] at h
      exact h.symm
    have hd₁_pos : 0 < A.natDegree := by omega
    have hd₁_lt : A.natDegree < d := by omega
    have hPM : ∀ i ≤ P_ab.natDegree, (P_ab.coeff i).natDegree ≤ M * (P_ab.natDegree - i) := by
      intro i hi
      rw [hP_ab_deg] at hi ⊢
      by_cases hid : i = d
      · subst hid
        rw [← hP_ab_deg, Polynomial.coeff_natDegree, hP_ab_mon.leadingCoeff]
        simp
      · have hilt : i < d := by omega
        have h1 : (P_ab.coeff i).natDegree ≤ (P.coeff i).totalDegree := by
          rw [Polynomial.coeff_map]
          exact mvPoly_fin2_slice_natDegree_le a b (P.coeff i)
        have h2 : (P.coeff i).totalDegree ≤ M :=
          (Finset.le_sup (f := fun j ↦ (P.coeff j).totalDegree) (Finset.mem_range.mpr hilt)).trans
            (le_max_right 1 _)
        have h3 : 1 ≤ d - i := by omega
        calc (P_ab.coeff i).natDegree ≤ M := h1.trans h2
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * (d - i) := Nat.mul_le_mul_left M h3
    have ⟨hA_bd, hB_bd⟩ := weighted_deg_bound hP_ab_mon hA_mon hB_mon hfac hPM
    have hA_bd' : ∀ i, (A.coeff i).natDegree ≤ B := fun i ↦
      (hA_bd i).trans (Nat.mul_le_mul_left M (by omega))
    have hB_bd' : ∀ i, (B_p.coeff i).natDegree ≤ B := fun i ↦
      (hB_bd i).trans (Nat.mul_le_mul_left M (by omega))
    have hGd_ne : MvPolynomial.eval ![a, b] (Gfun A.natDegree) ≠ 0 := by
      intro hz
      apply hab
      dsimp only [G]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_Ioo.mpr ⟨hd₁_pos, hd₁_lt⟩) hz
    have hspec := (Classical.choose_spec (hex_G A.natDegree hd₁_pos hd₁_lt)).2
    have hGd_ne' : MvPolynomial.eval ![a, b]
        (Classical.choose (hex_G A.natDegree hd₁_pos hd₁_lt)) ≠ 0 := by
      simpa [Gfun, hd₁_pos, hd₁_lt] using hGd_ne
    exact hspec a b hGd_ne' A B_p hA_mon hB_mon rfl hA_bd' hB_bd' hfac

end GenericSliceIrreducibility

end
end AlgebraicGeometry.K3Projective
