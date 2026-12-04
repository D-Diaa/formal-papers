module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.FiniteChart
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure

/-!
# Curve Model Basis, Primitive Polynomial, and Monic Specialization Homomorphism

This file develops the characteristic-free algebraic model constructions for a one-variable
function field `F / Ω` over a field `Ω`:

* `AlgebraicGeometry.aeval_mem_adjoin_simple`: polynomial evaluations at `x` lie in `k⟮x⟯`.
* `AlgebraicGeometry.exists_poly_lift_subring`: lifts a univariate polynomial with coefficients
  in a subring `A ⊆ Ω` to `Polynomial A`.
* `AlgebraicGeometry.holomorphy_basis_is_kx_basis`: any `k[X]`-basis of the affine holomorphy
  ring `R = holomorphyRing {P | x ∈ P.integers}` is a `k⟮x⟯`-basis of `F`.
* `AlgebraicGeometry.exists_free_basis_and_trace_det_ne_zero`: for any separating transcendental
  element `x ∈ F`, `R` is a free `Ω[X]`-module of rank `m = [F : Ω(x)]` with nonzero trace
  discriminant.
* `AlgebraicGeometry.exists_primitive_integral_poly`: constructs an integral primitive element
  `y ∈ R` and its monic irreducible defining polynomial `P_def ∈ Ω[X][Y]` of `Y`-degree `m`.
* `AlgebraicGeometry.exists_specRingHom_of_monic` and `AlgebraicGeometry.specRingHom_aeval_mem`:
  construct a localization subring `S_A ⊆ F` and specialization ring homomorphism `Φ : S_A →+* F_k`
  using monic Euclidean division modulo `P_def`.
-/

@[expose] public section

universe u

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField Matrix
open IntermediateField.algebraAdjoinAdjoin

namespace AlgebraicGeometry

section CurveModelSpec

/-- Polynomial evaluations at `x` lie in the simple field extension `k⟮x⟯`. -/
theorem aeval_mem_adjoin_simple {k F : Type*} [Field k] [Field F] [Algebra k F]
    (x : F) (p : Polynomial k) : Polynomial.aeval x p ∈ k⟮x⟯ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (IntermediateField.algebraMap_mem _ a)
      (pow_mem (IntermediateField.mem_adjoin_simple_self k x) n)

/-- Lift a univariate polynomial over `Ω` whose coefficients lie in a subring `A ⊆ Ω` to
`Polynomial A`. -/
theorem exists_poly_lift_subring {Ω : Type u} [CommRing Ω] (A : Subring Ω)
    (p : Polynomial Ω) (hp : ∀ n : ℕ, p.coeff n ∈ A) :
    ∃ pA : Polynomial A, pA.map A.subtype = p := by
  classical
  let pA : Polynomial A :=
    ∑ n ∈ Finset.range (p.natDegree + 1), Polynomial.monomial n ⟨p.coeff n, hp n⟩
  refine ⟨pA, ?_⟩
  ext n
  rw [Polynomial.coeff_map]
  change A.subtype ((Polynomial.lcoeff A n) pA) = p.coeff n
  dsimp only [pA]
  rw [map_sum]
  by_cases hn : n < p.natDegree + 1
  · rw [Finset.sum_eq_single n
      (fun j _ hne ↦ by
        change (Polynomial.monomial j _).coeff n = 0
        rw [Polynomial.coeff_monomial]; simp [hne])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hn) hnot)]
    change A.subtype ((Polynomial.monomial n ⟨p.coeff n, hp n⟩).coeff n) = p.coeff n
    simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have hne : j ≠ n := by have := Finset.mem_range.mp hj; omega
      change (Polynomial.monomial j _).coeff n = 0
      rw [Polynomial.coeff_monomial]; simp [hne], map_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Private helper: the `RatFunc k ≃ₐ[k] k⟮x⟯` equivalence evaluates polynomials at `x`. -/
private theorem ratFunc_algEquiv_poly {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx_tr : Transcendental k x) (p : Polynomial k) :
    ((RatFunc.algEquivOfTranscendental x hx_tr)
      (algebraMap (Polynomial k) (RatFunc k) p) : F) = Polynomial.aeval x p := by
  let eRF : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx_tr
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add]
    change (eRF (algebraMap (Polynomial k) (RatFunc k) p₁) : F) +
      (eRF (algebraMap (Polynomial k) (RatFunc k) p₂) : F) = _
    rw [ih₁, ih₂]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    have hC : eRF (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a)) =
        algebraMap k k⟮x⟯ a := by
      have h1 : algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a) =
          algebraMap k (RatFunc k) a := rfl
      rw [h1, AlgEquiv.commutes]
    have hX : (eRF (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) : F) = x := by
      rw [RatFunc.algebraMap_X]
      exact RatFunc.algEquivOfTranscendental_X x hx_tr
    change (eRF (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a)) : F) *
        (eRF (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) : F) ^ n = _
    rw [hC, hX, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rfl

/-- Private helper: clearing denominators of `minpoly k⟮x⟯ z` produces a nonzero polynomial
`d ∈ k[X]` such that `d(x) * z` is integral over `k[x]`, together with a monic annihilating
polynomial over `k[X]` of the same degree. -/
private theorem exists_monic_annihilator_mul {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx_tr : Transcendental k x) {z : F} (hz : _root_.IsIntegral k⟮x⟯ z) :
    let m := (minpoly k⟮x⟯ z).natDegree
    ∃ (d : Polynomial k) (Pz : (Polynomial k)[X]),
      d ≠ 0 ∧ Pz.Monic ∧ Pz.natDegree = m ∧
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom (Polynomial.aeval x d * z) Pz = 0 ∧
      _root_.IsIntegral (Algebra.adjoin k ({x} : Set F)) (Polynomial.aeval x d * z) := by
  classical
  let qz : (k⟮x⟯)[X] := minpoly k⟮x⟯ z
  let m := qz.natDegree
  have hqz_mon : qz.Monic := minpoly.monic hz
  let eRF : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx_tr
  let cRF : Fin m → RatFunc k := fun j ↦ eRF.symm (qz.coeff j.1)
  let num : Fin m → Polynomial k := fun j ↦ (cRF j).num
  let den : Fin m → Polynomial k := fun j ↦ (cRF j).denom
  have hden_ne : ∀ j : Fin m, den j ≠ 0 := fun j ↦ RatFunc.denom_ne_zero (cRF j)
  let d : Polynomial k := ∏ j : Fin m, den j
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne j
  choose qj hqj using fun j : Fin m ↦ Finset.dvd_prod_of_mem den (Finset.mem_univ j)
  let coeffP : Fin m → Polynomial k := fun j ↦ d ^ (m - 1 - j.1) * qj j * num j
  let Pz : (Polynomial k)[X] :=
    Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (coeffP j) * Polynomial.X ^ j.1
  have hsum_lt : (∑ j : Fin m, Polynomial.C (coeffP j) * Polynomial.X ^ j.1).degree <
      (Polynomial.X ^ m : (Polynomial k)[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun j _ ↦ ?_
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j.1 (coeffP j)) ?_
    exact WithBot.coe_lt_coe.mpr j.2
  have hPz_mon : Pz.Monic := by
    dsimp only [Pz]; rw [add_comm]; exact (Polynomial.monic_X_pow m).add_of_right hsum_lt
  have hPz_deg : Pz.natDegree = m := by
    dsimp only [Pz]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsum_lt, Polynomial.natDegree_X_pow]
  have hcoeff_eq : ∀ j : Fin m,
      Polynomial.aeval x (coeffP j) = Polynomial.aeval x d ^ (m - j.1) * (qz.coeff j.1 : F) := by
    intro j
    have hcRF_eq : (qz.coeff j.1 : F) * Polynomial.aeval x (den j) =
        Polynomial.aeval x (num j) := by
      have h1 := RatFunc.num_div_denom (cRF j)
      have h2 : cRF j * algebraMap (Polynomial k) (RatFunc k) (den j) =
          algebraMap (Polynomial k) (RatFunc k) (num j) := by
        nth_rw 1 [← h1]
        exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hden_ne j))
      have h3 := congrArg (fun w ↦ (eRF w : F)) h2
      rw [map_mul, Subalgebra.coe_mul, AlgEquiv.apply_symm_apply, ratFunc_algEquiv_poly hx_tr,
        ratFunc_algEquiv_poly hx_tr] at h3
      exact h3
    apply mul_right_cancel₀ (fun h0 ↦ hx_tr ⟨den j, hden_ne j, h0⟩)
    have hsub : m - 1 - j.1 + 1 = m - j.1 := by omega
    calc Polynomial.aeval x (coeffP j) * Polynomial.aeval x (den j)
        = Polynomial.aeval x d ^ (m - 1 - j.1) *
            (Polynomial.aeval x (den j) * Polynomial.aeval x (qj j)) *
            Polynomial.aeval x (num j) := by
          simp only [coeffP, map_mul, map_pow]; ring
      _ = Polynomial.aeval x d ^ (m - 1 - j.1) * Polynomial.aeval x d *
            Polynomial.aeval x (num j) := by
          rw [← map_mul, ← hqj j]
      _ = Polynomial.aeval x d ^ (m - j.1) * Polynomial.aeval x (num j) := by
          rw [← pow_succ, hsub]
      _ = Polynomial.aeval x d ^ (m - j.1) * (qz.coeff j.1 : F) *
            Polynomial.aeval x (den j) := by
          rw [← hcRF_eq]; ring
  have hPz_eval :
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom (Polynomial.aeval x d * z) Pz = 0 := by
    change (Polynomial.eval₂RingHom (Polynomial.aeval x).toRingHom
      (Polynomial.aeval x d * z)) Pz = 0
    dsimp only [Pz]
    rw [map_add, map_pow, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hqz_exp : z ^ m + ∑ j : Fin m, (qz.coeff j.1 : F) * z ^ j.1 = 0 := by
      have h1 := Polynomial.as_sum_range_C_mul_X_pow qz
      rw [Finset.sum_range_succ, hqz_mon.coeff_natDegree, map_one, one_mul] at h1
      have h2 := congrArg (Polynomial.aeval z) h1
      rw [minpoly.aeval k⟮x⟯ z, map_add, map_sum, Polynomial.aeval_X_pow] at h2
      have h3 : ∑ j : Fin m, (qz.coeff j.1 : F) * z ^ j.1 =
          ∑ t ∈ Finset.range m, (Polynomial.aeval z) (Polynomial.C (qz.coeff t) *
            Polynomial.X ^ t) := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ (qz.coeff t : F) * z ^ t) m]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]; rfl
      rw [h3, add_comm]; exact h2.symm
    calc (Polynomial.aeval x d * z) ^ m + ∑ j : Fin m,
          (Polynomial.eval₂RingHom (Polynomial.aeval x).toRingHom (Polynomial.aeval x d * z))
            (Polynomial.C (coeffP j) * Polynomial.X ^ j.1)
        = Polynomial.aeval x d ^ m * (z ^ m + ∑ j : Fin m, (qz.coeff j.1 : F) * z ^ j.1) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
          change Polynomial.aeval x (coeffP j) * (Polynomial.aeval x d * z) ^ j.1 = _
          rw [hcoeff_eq j, mul_pow]
          have hpow : Polynomial.aeval x d ^ (m - j.1) * Polynomial.aeval x d ^ j.1 =
              Polynomial.aeval x d ^ m := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt j.2)]
          calc Polynomial.aeval x d ^ (m - j.1) * (qz.coeff j.1 : F) *
                (Polynomial.aeval x d ^ j.1 * z ^ j.1)
              = (Polynomial.aeval x d ^ (m - j.1) * Polynomial.aeval x d ^ j.1) *
                  ((qz.coeff j.1 : F) * z ^ j.1) := by ring
            _ = Polynomial.aeval x d ^ m * ((qz.coeff j.1 : F) * z ^ j.1) := by rw [hpow]
      _ = 0 := by rw [hqz_exp, mul_zero]
  have hdz_int : _root_.IsIntegral (Algebra.adjoin k ({x} : Set F)) (Polynomial.aeval x d * z) := by
    let e_poly : Polynomial k ≃ₐ[k] Algebra.adjoin k ({x} : Set F) :=
      Polynomial.algEquivOfTranscendental k x hx_tr
    have he_poly_val : ∀ p : Polynomial k,
        ((e_poly p : Algebra.adjoin k ({x} : Set F)) : F) = Polynomial.aeval x p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, Subalgebra.coe_add, ih₁, ih₂, map_add]
      | monomial n a =>
        have hC : ((e_poly (Polynomial.C a) : Algebra.adjoin k ({x} : Set F)) : F) =
            algebraMap k F a := by
          have h1 : e_poly (Polynomial.C a) = algebraMap k _ a := AlgEquiv.commutes e_poly a
          rw [h1]; rfl
        have hX : ((e_poly Polynomial.X : Algebra.adjoin k ({x} : Set F)) : F) = x := by
          simp [e_poly, Polynomial.algEquivOfTranscendental]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Subalgebra.coe_mul,
          Subalgebra.coe_pow, hC, hX, Polynomial.aeval_mul, Polynomial.aeval_C,
          Polynomial.aeval_X_pow]
    refine ⟨Pz.map e_poly.toRingHom, hPz_mon.map e_poly.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (Algebra.adjoin k ({x} : Set F)) F).comp e_poly.toRingHom =
        (Polynomial.aeval x).toRingHom := RingHom.ext fun p ↦ he_poly_val p
    rw [hcomp]
    exact hPz_eval
  exact ⟨d, Pz, hd_ne, hPz_mon, hPz_deg, hPz_eval, hdz_int⟩

/-- A `k[X]`-basis of `holomorphyRing {P | x ∈ P.integers}` is a `k⟮x⟯`-basis of `F`, and its
cardinality equals `Module.finrank k⟮x⟯ F`. -/
theorem holomorphy_basis_is_kx_basis {k F : Type u} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {x : F} (hx_tr : Transcendental k x)
    {R : Subalgebra k F} (hR_eq : R = holomorphyRing {P : Place k F | x ∈ P.integers})
    [Algebra (Polynomial k) R]
    (hXR : ∀ (p : Polynomial k) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    {m : ℕ} (e : Module.Basis (Fin m) (Polynomial k) R) :
    LinearIndependent k⟮x⟯ (fun i : Fin m ↦ (e i : F)) ∧
    Submodule.span k⟮x⟯ (Set.range fun i : Fin m ↦ (e i : F)) = ⊤ ∧
    Module.finrank k⟮x⟯ F = m := by
  classical
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx_tr
  let eRF : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx_tr
  have hli : LinearIndependent k⟮x⟯ (fun i : Fin m ↦ (e i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let den : Fin m → Polynomial k := fun i ↦ (eRF.symm (c i)).denom
    let num : Fin m → Polynomial k := fun i ↦ (eRF.symm (c i)).num
    let Dp : Polynomial k := ∏ i : Fin m, den i
    have hDp_ne : Dp ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero _
    choose qi hqi using fun i : Fin m ↦ Finset.dvd_prod_of_mem den (Finset.mem_univ i)
    have hsumR : ∑ i : Fin m, (qi i * num i) • e i = 0 := by
      apply Subtype.ext
      change R.val (∑ i : Fin m, (qi i * num i) • e i) = 0
      rw [map_sum]
      have hmul : Polynomial.aeval x Dp * (∑ i : Fin m, c i • (e i : F)) = 0 := by
        rw [hc, mul_zero]
      rw [Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (((qi i * num i) • e i : R) : F) = _
      rw [hXR]
      have hci : (c i : F) * Polynomial.aeval x (den i) = Polynomial.aeval x (num i) := by
        have h1 := RatFunc.num_div_denom (eRF.symm (c i))
        have h2 : eRF.symm (c i) * algebraMap (Polynomial k) (RatFunc k) (den i) =
            algebraMap (Polynomial k) (RatFunc k) (num i) := by
          nth_rw 1 [← h1]
          exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
            (RatFunc.denom_ne_zero _))
        have h3 := congrArg (fun w ↦ (eRF w : F)) h2
        rw [map_mul, Subalgebra.coe_mul, AlgEquiv.apply_symm_apply, ratFunc_algEquiv_poly hx_tr,
          ratFunc_algEquiv_poly hx_tr] at h3
        exact h3
      change Polynomial.aeval x (qi i * num i) * (e i : F) =
        Polynomial.aeval x Dp * ((c i : F) * (e i : F))
      dsimp only [Dp]
      rw [hqi i, map_mul, map_mul]
      calc Polynomial.aeval x (qi i) * Polynomial.aeval x (num i) * (e i : F)
          = Polynomial.aeval x (qi i) * ((c i : F) * Polynomial.aeval x (den i)) * (e i : F) := by
            rw [hci]
        _ = Polynomial.aeval x (den i) * Polynomial.aeval x (qi i) * ((c i : F) * (e i : F)) := by
            ring
    have hall := Fintype.linearIndependent_iff.mp e.linearIndependent _ hsumR
    intro i
    have hqi_ne : qi i ≠ 0 := fun h0 ↦ hDp_ne (by dsimp only [Dp]; rw [hqi i, h0, mul_zero])
    have hnum0 : num i = 0 := (mul_eq_zero.mp (hall i)).resolve_left hqi_ne
    have hRF0 : eRF.symm (c i) = 0 := by
      rw [← RatFunc.num_div_denom (eRF.symm (c i))]
      change algebraMap (Polynomial k) (RatFunc k) (num i) / _ = 0
      rw [hnum0, map_zero, zero_div]
    exact eRF.symm.injective (hRF0.trans (map_zero _).symm)
  have hspan : Submodule.span k⟮x⟯ (Set.range fun i : Fin m ↦ (e i : F)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hR_mem_ic : ∀ w : F, w ∈ R ↔ w ∈ integralClosure (Algebra.adjoin k ({x} : Set F)) F := by
      intro w
      rw [hR_eq, ← restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF x]; rfl
    obtain ⟨d, _, hd_ne, _, _, _, hdz_int⟩ :=
      exists_monic_annihilator_mul hx_tr (Algebra.IsIntegral.isIntegral (R := k⟮x⟯) z)
    have hdx_ne : Polynomial.aeval x d ≠ 0 := fun h0 ↦ hx_tr ⟨d, hd_ne, h0⟩
    let wR : R := ⟨Polynomial.aeval x d * z, (hR_mem_ic _).mpr hdz_int⟩
    have hw_eq : z = ∑ i : Fin m,
        ((⟨Polynomial.aeval x d, aeval_mem_adjoin_simple x d⟩ : k⟮x⟯)⁻¹ *
          ⟨Polynomial.aeval x (e.repr wR i), aeval_mem_adjoin_simple x _⟩) • (e i : F) := by
      have h1 := congrArg R.val (e.sum_repr wR).symm
      rw [map_sum] at h1
      change Polynomial.aeval x d * z = _ at h1
      apply mul_left_cancel₀ hdx_ne
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (((e.repr wR i) • e i : R) : F) = _
      rw [hXR]
      change Polynomial.aeval x (e.repr wR i) * (e i : F) =
        Polynomial.aeval x d * (((Polynomial.aeval x d)⁻¹ *
          Polynomial.aeval x (e.repr wR i)) * (e i : F))
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hdx_ne, one_mul]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfr : Module.finrank k⟮x⟯ F = m := by
    have h1 := finrank_span_eq_card hli
    rw [hspan, finrank_top, Fintype.card_fin] at h1
    exact h1
  exact ⟨hli, hspan, hfr⟩

/-- **Free `Ω[X]`-basis and nonzero trace discriminant of a separable holomorphy ring**: if
`x ∈ F` is transcendental and `F / Ω(x)` is separable, then `R = holomorphyRing {P | x ∈ 𝒪_P}`
has a `Polynomial Ω`-basis of cardinality `m = [F : Ω(x)]` whose trace Gram matrix has nonzero
determinant. -/
theorem exists_free_basis_and_trace_det_ne_zero {Ω F : Type u} [Field Ω] [Field F] [Algebra Ω F]
    (hF : IsFunctionField Ω F) {x : F} (hx_tr : Transcendental Ω x)
    [Algebra.IsSeparable Ω⟮x⟯ F]
    {R : Subalgebra Ω F} (hR_eq : R = holomorphyRing {P : Place Ω F | x ∈ P.integers})
    [Algebra (Polynomial Ω) R]
    (hXR : ∀ (p : Polynomial Ω) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F)) :
    let m := Module.finrank Ω⟮x⟯ F
    1 ≤ m ∧ ∃ e : Module.Basis (Fin m) (Polynomial Ω) R,
      (Matrix.of fun i j : Fin m ↦ Algebra.trace (Polynomial Ω) R (e i * e j)).det ≠ 0 := by
  classical
  have _ : FiniteDimensional Ω⟮x⟯ F := hF.finiteDimensional_adjoin hx_tr
  let m := Module.finrank Ω⟮x⟯ F
  have hm : 1 ≤ m := Module.finrank_pos
  have hfin_R : Module.Finite (Polynomial Ω) R := by
    let R0 := holomorphyRing {P : Place Ω F | x ∈ P.integers}
    have hfin0 : (twoChartModel.polynomialChartMap (k := Ω) x).toRingHom.Finite :=
      twoChartModel.polynomialChartMap_finite hF hx_tr
    let eR : R0 ≃+* R := (Subalgebra.equivOfEq R0 R hR_eq.symm).toRingEquiv
    have hcomp : algebraMap (Polynomial Ω) R =
        eR.toRingHom.comp (twoChartModel.polynomialChartMap (k := Ω) x).toRingHom := by
      refine RingHom.ext fun p ↦ Subtype.ext ?_
      have h1 := hXR p 1
      rw [Algebra.smul_def, mul_one, Subalgebra.coe_one, mul_one] at h1
      rw [h1]
      exact (twoChartModel.coe_polynomialChartMap x p).symm
    have hfin_map : (algebraMap (Polynomial Ω) R).Finite := by
      rw [hcomp]; exact eR.finite.comp hfin0
    exact RingHom.finite_algebraMap.mp hfin_map
  have htf_R : Module.IsTorsionFree (Polynomial Ω) R := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro p r hpr
    have hval := congrArg Subtype.val hpr
    rw [hXR, ZeroMemClass.coe_zero] at hval
    rcases mul_eq_zero.mp hval with hp0 | hr0
    · left
      by_contra hpne
      exact hx_tr ⟨p, hpne, hp0⟩
    · exact Or.inr (Subtype.ext hr0)
  have _ : Module.Free (Polynomial Ω) R := Module.free_of_finite_type_torsion_free'
  let b0 := Module.Free.chooseBasis (Polynomial Ω) R
  let _ : Fintype (Module.Free.ChooseBasisIndex (Polynomial Ω) R) :=
    Module.Free.ChooseBasisIndex.fintype (Polynomial Ω) R
  let r0 := Fintype.card (Module.Free.ChooseBasisIndex (Polynomial Ω) R)
  let e0 : Module.Basis (Fin r0) (Polynomial Ω) R :=
    b0.reindex (Fintype.equivFin (Module.Free.ChooseBasisIndex (Polynomial Ω) R))
  obtain ⟨_, _, hfr_eq⟩ := holomorphy_basis_is_kx_basis hF hx_tr hR_eq hXR e0
  let e : Module.Basis (Fin m) (Polynomial Ω) R := e0.reindex (finCongr hfr_eq.symm)
  obtain ⟨he_li, he_span, _⟩ := holomorphy_basis_is_kx_basis hF hx_tr hR_eq hXR e
  let eF : Module.Basis (Fin m) Ω⟮x⟯ F := Module.Basis.mk he_li (le_of_eq he_span.symm)
  have heF_apply : ∀ i : Fin m, eF i = (e i : F) := fun i ↦ by simp [eF]
  let ι : Polynomial Ω →+* Ω⟮x⟯ :=
    { toFun := fun p ↦ ⟨Polynomial.aeval x p, aeval_mem_adjoin_simple x p⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have htr_eq : ∀ r : R, ι (Algebra.trace (Polynomial Ω) R r) = Algebra.trace Ω⟮x⟯ F (r : F) := by
    intro r
    rw [Algebra.trace_eq_matrix_trace e, Algebra.trace_eq_matrix_trace eF, Matrix.trace,
      Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.leftMulMatrix_eq_repr_mul]
    have h1 : (r : F) * (e i : F) = ∑ l : Fin m, (ι (e.repr (r * e i) l)) • eF l := by
      have hrepr := congrArg R.val (e.sum_repr (r * e i)).symm
      rw [map_sum] at hrepr
      change R.val (r * e i) = _
      rw [hrepr]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change (((e.repr (r * e i) l) • e l : R) : F) = _
      rw [hXR, heF_apply]
      rfl
    have h2 := congrArg (fun z : F ↦ (Finsupp.applyAddHom i) (eF.repr z)) h1
    rw [← heF_apply i, map_sum, map_sum] at h2
    simp only [LinearEquiv.map_smul, eF.repr_self, Finsupp.applyAddHom_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h2
    exact h2.symm
  let G_R : Matrix (Fin m) (Fin m) (Polynomial Ω) :=
    Matrix.of fun i j ↦ Algebra.trace (Polynomial Ω) R (e i * e j)
  let G_F : Matrix (Fin m) (Fin m) Ω⟮x⟯ :=
    Matrix.of fun i j ↦ Algebra.trace Ω⟮x⟯ F (eF i * eF j)
  have hGF_eq : G_F = ι.mapMatrix G_R := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [G_F, G_R, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, heF_apply]
    exact (htr_eq (e i * e j)).symm
  have hGF_det : G_F.det ≠ 0 := by
    have h := det_traceForm_ne_zero eF
    convert h using 2
    refine Matrix.ext fun i j ↦ ?_
    simp [G_F, LinearMap.BilinForm.toMatrix_apply, Algebra.traceForm_apply]
  refine ⟨hm, e, fun h0 ↦ hGF_det ?_⟩
  rw [hGF_eq, ← RingHom.map_det, h0, map_zero]

/-- **Integral primitive element and monic irreducible defining polynomial**: for any separating
transcendental element `x ∈ F`, there exist `y ∈ holomorphyRing {P | x ∈ 𝒪_P}` and a monic
polynomial `P_def ∈ Ω[X][Y]` of `Y`-degree `m = [F : Ω(x)]` that is irreducible over `RatFunc Ω`,
vanishes at `(x, y)`, and has power basis `1, y, ..., y^(m-1)` over `Ω(x)`. -/
theorem exists_primitive_integral_poly {Ω F : Type u} [Field Ω] [Field F] [Algebra Ω F]
    (hF : IsFunctionField Ω F) {x : F} (hx_tr : Transcendental Ω x)
    [Algebra.IsSeparable Ω⟮x⟯ F] :
    let m := Module.finrank Ω⟮x⟯ F
    ∃ (y : F) (P_def : (Polynomial Ω)[X]),
      y ∈ holomorphyRing {P : Place Ω F | x ∈ P.integers} ∧
      P_def.Monic ∧
      P_def.natDegree = m ∧
      Irreducible (P_def.map (algebraMap (Polynomial Ω) (RatFunc Ω))) ∧
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P_def = 0 ∧
      LinearIndependent Ω⟮x⟯ (fun j : Fin m ↦ y ^ j.1) ∧
      Submodule.span Ω⟮x⟯ (Set.range fun j : Fin m ↦ y ^ j.1) = ⊤ := by
  classical
  have _ : FiniteDimensional Ω⟮x⟯ F := hF.finiteDimensional_adjoin hx_tr
  let m := Module.finrank Ω⟮x⟯ F
  obtain ⟨y₀, hy₀_top⟩ := Field.exists_primitive_element Ω⟮x⟯ F
  have hq₀_deg : (minpoly Ω⟮x⟯ y₀).natDegree = m := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := Ω⟮x⟯) y₀)
    rw [hy₀_top, IntermediateField.finrank_top'] at h1
    exact h1.symm
  obtain ⟨d, P_def, hd_ne, hP_monic, hP_deg0, hP_eval, hy_int⟩ :=
    exists_monic_annihilator_mul hx_tr (Algebra.IsIntegral.isIntegral (R := Ω⟮x⟯) y₀)
  have hP_deg : P_def.natDegree = m := hP_deg0.trans hq₀_deg
  have hdx_ne : Polynomial.aeval x d ≠ 0 := fun h0 ↦ hx_tr ⟨d, hd_ne, h0⟩
  let y : F := Polynomial.aeval x d * y₀
  have hyR : y ∈ holomorphyRing {P : Place Ω F | x ∈ P.integers} := by
    rw [← restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF x]
    exact hy_int
  have hy_top : Ω⟮x⟯⟮y⟯ = ⊤ := by
    rw [eq_top_iff, ← hy₀_top, IntermediateField.adjoin_simple_le_iff]
    have hdx_mem : Polynomial.aeval x d ∈ Ω⟮x⟯ := aeval_mem_adjoin_simple x d
    have h1 : y₀ = algebraMap Ω⟮x⟯ F ((⟨Polynomial.aeval x d, hdx_mem⟩ : Ω⟮x⟯)⁻¹) * y := by
      change y₀ = (Polynomial.aeval x d)⁻¹ * (Polynomial.aeval x d * y₀)
      rw [inv_mul_cancel_left₀ hdx_ne]
    rw [h1]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self Ω⟮x⟯ y)
  have hmin_y_deg : (minpoly Ω⟮x⟯ y).natDegree = m := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := Ω⟮x⟯) y)
    rw [hy_top, IntermediateField.finrank_top'] at h1
    exact h1.symm
  let eRF : RatFunc Ω ≃ₐ[Ω] Ω⟮x⟯ := RatFunc.algEquivOfTranscendental x hx_tr
  let P_RF : (RatFunc Ω)[X] := P_def.map (algebraMap (Polynomial Ω) (RatFunc Ω))
  let P_kx : (Ω⟮x⟯)[X] := P_RF.map eRF.toRingHom
  have hP_kx_eq : P_kx = minpoly Ω⟮x⟯ y := by
    have hP_kx_mon : P_kx.Monic := (hP_monic.map _).map _
    have hP_kx_deg : P_kx.natDegree = m := by
      dsimp only [P_kx, P_RF]
      rw [(hP_monic.map _).natDegree_map, hP_monic.natDegree_map, hP_deg]
    have hP_kx_eval : Polynomial.aeval y P_kx = 0 := by
      rw [Polynomial.aeval_def]
      dsimp only [P_kx, P_RF]
      rw [Polynomial.eval₂_map, Polynomial.eval₂_map]
      have hcomp : ((algebraMap Ω⟮x⟯ F).comp eRF.toRingHom).comp
          (algebraMap (Polynomial Ω) (RatFunc Ω)) = (Polynomial.aeval x).toRingHom :=
        RingHom.ext fun p ↦ ratFunc_algEquiv_poly hx_tr p
      rw [hcomp]
      exact hP_eval
    obtain ⟨q, hq⟩ := minpoly.dvd Ω⟮x⟯ y hP_kx_eval
    have hq_ne : q ≠ 0 := fun h0 ↦ hP_kx_mon.ne_zero (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hsum := Polynomial.natDegree_mul
        (minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)) hq_ne
      rw [← hq, hP_kx_deg, hmin_y_deg] at hsum
      omega
    have hq_mon : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hP_kx_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
        (minpoly.monic (Algebra.IsIntegral.isIntegral y)).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg, mul_one]
  have hP_irr : Irreducible P_RF := by
    have hirr_kx : Irreducible P_kx :=
      hP_kx_eq ▸ minpoly.irreducible (Algebra.IsIntegral.isIntegral y)
    have hmap_equiv : P_kx = Polynomial.mapEquiv eRF.toRingEquiv P_RF := rfl
    rw [hmap_equiv] at hirr_kx
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eRF.toRingEquiv).toMulEquiv).mp hirr_kx
  let pb := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := Ω⟮x⟯) y)
  have hpb_dim : pb.dim = m := hmin_y_deg
  have hy_li : LinearIndependent Ω⟮x⟯ (fun j : Fin m ↦ y ^ j.1) := by
    have h1 := pb.basis.linearIndependent.map' (Ω⟮x⟯⟮y⟯).toSubmodule.subtype
      (Submodule.ker_subtype _)
    have h2 := h1.comp (finCongr hpb_dim.symm) (finCongr hpb_dim.symm).injective
    convert h2 using 1
    ext j
    simp only [Function.comp_apply, pb.basis_eq_pow, finCongr_apply, Fin.val_cast]
    rfl
  have hy_span : Submodule.span Ω⟮x⟯ (Set.range fun j : Fin m ↦ y ^ j.1) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hy_li, Fintype.card_fin]
  exact ⟨y, P_def, hyR, hP_monic, hP_deg, hP_irr, hP_eval, hy_li, hy_span⟩

/-- **Monic ideal specialization homomorphism**: given a monic polynomial `PA ∈ A[X][Y]` of
`Y`-degree `m` annihilating `(x, y)` in `F` (with `1, y, ..., y^(m-1)` linearly independent over
`Ω(x)`) and `(x_k, y_k)` in `F_k`, and a polynomial `Δ ∈ A[X]` with `Δ.map σ ≠ 0`, there exist a
subring `S_A ⊆ F` and a ring homomorphism `Φ : S_A →+* F_k` sending `a ∈ A ↦ σ a`, `x ↦ x_k`,
`y ↦ y_k`, and `Δ(x)⁻¹ ↦ Δ_k(x_k)⁻¹`. -/
theorem exists_specRingHom_of_monic {Ω F k F_k : Type u} [Field Ω] [Field F] [Algebra Ω F]
    [Field k] [Field F_k] [Algebra k F_k]
    {A : Subring Ω} (σ : A →+* k)
    {x y : F} (hx_tr : Transcendental Ω x) {x_k y_k : F_k} (hxk_tr : Transcendental k x_k)
    {m : ℕ}
    (PA : (Polynomial A)[X]) (hPA_monic : PA.Monic) (hPA_deg : PA.natDegree = m)
    (hPA_eval_Ω :
      Polynomial.eval₂ (Polynomial.eval₂RingHom ((algebraMap Ω F).comp A.subtype) x) y PA = 0)
    (hPA_eval_k :
      Polynomial.eval₂ (Polynomial.eval₂RingHom ((algebraMap k F_k).comp σ) x_k) y_k PA = 0)
    (hy_li : LinearIndependent Ω⟮x⟯ (fun j : Fin m ↦ y ^ j.1))
    (Δ : Polynomial A) (hΔ_ne : Δ.map σ ≠ 0) :
    ∃ (S_A : Subring F) (Φ : S_A →+* F_k),
      (∀ a : A, ∃ ha : algebraMap Ω F a.1 ∈ S_A,
        Φ ⟨algebraMap Ω F a.1, ha⟩ = algebraMap k F_k (σ a)) ∧
      (∃ hx : x ∈ S_A, Φ ⟨x, hx⟩ = x_k) ∧
      (∃ hy : y ∈ S_A, Φ ⟨y, hy⟩ = y_k) ∧
      (∃ hΔ : (Polynomial.aeval x (Δ.map A.subtype))⁻¹ ∈ S_A,
        Φ ⟨(Polynomial.aeval x (Δ.map A.subtype))⁻¹, hΔ⟩ =
          (Polynomial.aeval x_k (Δ.map σ))⁻¹) := by
  classical
  let ψX_Ω : Polynomial A →+* F :=
    Polynomial.eval₂RingHom ((algebraMap Ω F).comp A.subtype) x
  let ψX_k : Polynomial A →+* F_k :=
    Polynomial.eval₂RingHom ((algebraMap k F_k).comp σ) x_k
  let ψ_Ω : (Polynomial A)[X] →+* F := Polynomial.eval₂RingHom ψX_Ω y
  let ψ_k : (Polynomial A)[X] →+* F_k := Polynomial.eval₂RingHom ψX_k y_k
  have hψX_Ω_eq : ∀ p : Polynomial A, ψX_Ω p = Polynomial.aeval x (p.map A.subtype) := fun p ↦ by
    simp only [ψX_Ω, Polynomial.coe_eval₂RingHom, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hψX_k_eq : ∀ p : Polynomial A, ψX_k p = Polynomial.aeval x_k (p.map σ) := fun p ↦ by
    simp only [ψX_k, Polynomial.coe_eval₂RingHom, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hΔ_Ω_ne : ψX_Ω Δ ≠ 0 := by
    rw [hψX_Ω_eq]
    intro h0
    have hΔA : Δ.map A.subtype = 0 := by
      by_contra hne; exact hx_tr ⟨Δ.map A.subtype, hne, h0⟩
    have hΔ0 : Δ = 0 :=
      Polynomial.map_injective A.subtype Subtype.val_injective (by simpa using hΔA)
    exact hΔ_ne (by rw [hΔ0, Polynomial.map_zero])
  have hΔ_k_ne : ψX_k Δ ≠ 0 := by
    rw [hψX_k_eq]
    intro h0; exact hxk_tr ⟨Δ.map σ, hΔ_ne, h0⟩
  have hψ_Ω_Cpow : ∀ n : ℕ, ψ_Ω (Polynomial.C (Δ ^ n)) = (ψX_Ω Δ) ^ n := fun n ↦ by
    change Polynomial.eval₂ ψX_Ω y (Polynomial.C (Δ ^ n)) = (ψX_Ω Δ) ^ n
    rw [Polynomial.eval₂_C, map_pow]
  have hψ_k_Cpow : ∀ n : ℕ, ψ_k (Polynomial.C (Δ ^ n)) = (ψX_k Δ) ^ n := fun n ↦ by
    change Polynomial.eval₂ ψX_k y_k (Polynomial.C (Δ ^ n)) = (ψX_k Δ) ^ n
    rw [Polynomial.eval₂_C, map_pow]
  have hker : ∀ f : (Polynomial A)[X], ψ_Ω f = 0 → ψ_k f = 0 := by
    intro f hf
    let q := f /ₘ PA
    let r := f %ₘ PA
    have hdiv : r + PA * q = f := Polynomial.modByMonic_add_div f PA
    have hr_deg : r.degree < (m : WithBot ℕ) := by
      have hlt := Polynomial.degree_modByMonic_lt f hPA_monic
      rwa [Polynomial.degree_eq_natDegree hPA_monic.ne_zero, hPA_deg] at hlt
    have hr_eval : ψ_Ω r = 0 := by
      have h := congrArg ψ_Ω hdiv
      rw [map_add, map_mul, hf] at h
      have hPA0 : ψ_Ω PA = 0 := hPA_eval_Ω
      rw [hPA0, zero_mul, add_zero] at h
      exact h
    have hr_sum : r = ∑ j : Fin m, Polynomial.C (r.coeff j.1) * Polynomial.X ^ j.1 := by
      refine AddMonoidAlgebra.ext <| Finsupp.ext fun j ↦ ?_
      change r.coeff j = (Polynomial.lcoeff (Polynomial A) j) _
      rw [map_sum]
      by_cases hj : j < m
      · rw [Finset.sum_eq_single ⟨j, hj⟩
          (fun l _ hne ↦ by
            change (Polynomial.C (r.coeff l.1) * Polynomial.X ^ l.1).coeff j = 0
            rw [Polynomial.coeff_C_mul_X_pow]
            have : j ≠ l.1 := fun h ↦ hne (Fin.ext h.symm)
            simp [this])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        change r.coeff j = (Polynomial.C (r.coeff j) * Polynomial.X ^ j).coeff j
        simp
      · rw [Finset.sum_eq_zero fun l _ ↦ by
          change (Polynomial.C (r.coeff l.1) * Polynomial.X ^ l.1).coeff j = 0
          rw [Polynomial.coeff_C_mul_X_pow]
          have : j ≠ l.1 := by omega
          simp [this]]
        by_cases hr0 : r = 0
        · simp [hr0]
        · exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hr_deg (by exact_mod_cast Nat.le_of_not_lt hj))
    have hr_coeff_zero : ∀ j : Fin m, r.coeff j.1 = 0 := by
      have hlin : ∑ j : Fin m,
          (⟨ψX_Ω (r.coeff j.1), by
            rw [hψX_Ω_eq]; exact aeval_mem_adjoin_simple x _⟩ : Ω⟮x⟯) • y ^ j.1 = 0 := by
        rw [← hr_eval]
        conv_rhs => rw [hr_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_pow]
        change ψX_Ω (r.coeff j.1) * y ^ j.1 = _
        simp [ψ_Ω]
      have hall := Fintype.linearIndependent_iff.mp hy_li _ hlin
      intro j
      have hj0 : Polynomial.aeval x ((r.coeff j.1).map A.subtype) = 0 := by
        rw [← hψX_Ω_eq]; exact congrArg Subtype.val (hall j)
      have hmap0 : (r.coeff j.1).map A.subtype = 0 := by
        by_contra hne; exact hx_tr ⟨_, hne, hj0⟩
      exact Polynomial.map_injective A.subtype Subtype.val_injective (by simpa using hmap0)
    have hr0 : r = 0 := by
      rw [hr_sum]; exact Finset.sum_eq_zero fun j _ ↦ by rw [hr_coeff_zero j]; simp
    rw [hr0, zero_add] at hdiv
    rw [← hdiv, map_mul]
    have hPAk : ψ_k PA = 0 := hPA_eval_k
    rw [hPAk, zero_mul]
  let S_A : Subring F :=
    { carrier := {z : F | ∃ (f : (Polynomial A)[X]) (n : ℕ), z = ψ_Ω f / (ψX_Ω Δ) ^ n}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨f₁, n₁, rfl⟩ ⟨f₂, n₂, rfl⟩
        refine ⟨Polynomial.C (Δ ^ n₂) * f₁ + Polynomial.C (Δ ^ n₁) * f₂, n₁ + n₂, ?_⟩
        rw [map_add, map_mul, map_mul, hψ_Ω_Cpow, hψ_Ω_Cpow, pow_add]
        field_simp [hΔ_Ω_ne]
      neg_mem' := by
        rintro _ ⟨f, n, rfl⟩
        exact ⟨-f, n, by simp [neg_div]⟩
      mul_mem' := by
        rintro _ _ ⟨f₁, n₁, rfl⟩ ⟨f₂, n₂, rfl⟩
        refine ⟨f₁ * f₂, n₁ + n₂, ?_⟩
        rw [map_mul, pow_add, div_mul_div_comm] }
  have hwd : ∀ {f₁ f₂ : (Polynomial A)[X]} {n₁ n₂ : ℕ},
      ψ_Ω f₁ / (ψX_Ω Δ) ^ n₁ = ψ_Ω f₂ / (ψX_Ω Δ) ^ n₂ →
      ψ_k f₁ / (ψX_k Δ) ^ n₁ = ψ_k f₂ / (ψX_k Δ) ^ n₂ := by
    intro f₁ f₂ n₁ n₂ heq
    have h0 : ψ_Ω (Polynomial.C (Δ ^ n₂) * f₁ - Polynomial.C (Δ ^ n₁) * f₂) = 0 := by
      rw [map_sub, map_mul, map_mul, hψ_Ω_Cpow, hψ_Ω_Cpow, sub_eq_zero]
      have hmul := (div_eq_div_iff (pow_ne_zero n₁ hΔ_Ω_ne) (pow_ne_zero n₂ hΔ_Ω_ne)).mp heq
      rw [mul_comm, hmul, mul_comm]
    have hk0 := hker _ h0
    rw [map_sub, map_mul, map_mul, hψ_k_Cpow, hψ_k_Cpow, sub_eq_zero] at hk0
    exact (div_eq_div_iff (pow_ne_zero n₁ hΔ_k_ne) (pow_ne_zero n₂ hΔ_k_ne)).mpr
      (by rw [mul_comm, hk0, mul_comm])
  let Φfun : S_A → F_k := fun z ↦
    let f := Classical.choose z.2
    let n := Classical.choose (Classical.choose_spec z.2)
    ψ_k f / (ψX_k Δ) ^ n
  have hΦ_eq : ∀ (z : S_A) (f : (Polynomial A)[X]) (n : ℕ),
      (z : F) = ψ_Ω f / (ψX_Ω Δ) ^ n → Φfun z = ψ_k f / (ψX_k Δ) ^ n := by
    intro z f n hz
    dsimp only [Φfun]
    exact hwd ((Classical.choose_spec (Classical.choose_spec z.2)).symm.trans hz)
  let Φ : S_A →+* F_k :=
    { toFun := Φfun
      map_one' := by rw [hΦ_eq 1 1 0 (by simp)]; simp
      map_mul' := fun z₁ z₂ ↦ by
        obtain ⟨f₁, n₁, h₁⟩ := z₁.2
        obtain ⟨f₂, n₂, h₂⟩ := z₂.2
        rw [hΦ_eq z₁ f₁ n₁ h₁, hΦ_eq z₂ f₂ n₂ h₂,
          hΦ_eq (z₁ * z₂) (f₁ * f₂) (n₁ + n₂) (by
            change (z₁ : F) * (z₂ : F) = _
            rw [h₁, h₂, map_mul, pow_add, div_mul_div_comm]),
          map_mul, pow_add, div_mul_div_comm]
      map_zero' := by rw [hΦ_eq 0 0 0 (by simp)]; simp
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨f₁, n₁, h₁⟩ := z₁.2
        obtain ⟨f₂, n₂, h₂⟩ := z₂.2
        rw [hΦ_eq z₁ f₁ n₁ h₁, hΦ_eq z₂ f₂ n₂ h₂,
          hΦ_eq (z₁ + z₂) (Polynomial.C (Δ ^ n₂) * f₁ + Polynomial.C (Δ ^ n₁) * f₂) (n₁ + n₂) (by
            change (z₁ : F) + (z₂ : F) = _
            rw [h₁, h₂, map_add, map_mul, map_mul, hψ_Ω_Cpow, hψ_Ω_Cpow, pow_add]
            field_simp [hΔ_Ω_ne])]
        rw [map_add, map_mul, map_mul, hψ_k_Cpow, hψ_k_Cpow, pow_add]
        field_simp [hΔ_k_ne] }
  refine ⟨S_A, Φ, ?_, ?_, ?_, ?_⟩
  · intro a
    have ha : algebraMap Ω F a.1 ∈ S_A := ⟨Polynomial.C (Polynomial.C a), 0, by simp [ψ_Ω, ψX_Ω]⟩
    refine ⟨ha, ?_⟩
    change Φfun ⟨algebraMap Ω F a.1, ha⟩ = _
    rw [hΦ_eq ⟨algebraMap Ω F a.1, ha⟩ (Polynomial.C (Polynomial.C a)) 0 (by simp [ψ_Ω, ψX_Ω])]
    simp [ψ_k, ψX_k]
  · have hx : x ∈ S_A := ⟨Polynomial.C Polynomial.X, 0, by simp [ψ_Ω, ψX_Ω]⟩
    refine ⟨hx, ?_⟩
    change Φfun ⟨x, hx⟩ = x_k
    rw [hΦ_eq ⟨x, hx⟩ (Polynomial.C Polynomial.X) 0 (by simp [ψ_Ω, ψX_Ω])]
    simp [ψ_k, ψX_k]
  · have hy : y ∈ S_A := ⟨Polynomial.X, 0, by simp [ψ_Ω]⟩
    refine ⟨hy, ?_⟩
    change Φfun ⟨y, hy⟩ = y_k
    rw [hΦ_eq ⟨y, hy⟩ Polynomial.X 0 (by simp [ψ_Ω])]
    simp [ψ_k]
  · have hΔ : (Polynomial.aeval x (Δ.map A.subtype))⁻¹ ∈ S_A :=
      ⟨1, 1, by rw [← hψX_Ω_eq]; simp⟩
    refine ⟨hΔ, ?_⟩
    change Φfun ⟨_, hΔ⟩ = _
    rw [hΦ_eq ⟨_, hΔ⟩ 1 1 (by
      change (Polynomial.aeval x (Δ.map A.subtype))⁻¹ = ψ_Ω 1 / (ψX_Ω Δ) ^ 1
      rw [← hψX_Ω_eq]; simp), ← hψX_k_eq]
    simp

/-- Evaluating a polynomial over `A` at `x` stays in `S_A` and specializes to evaluation at `x_k`
via `σ`. -/
theorem specRingHom_aeval_mem {Ω F k F_k : Type u} [Field Ω] [Field F] [Algebra Ω F]
    [Field k] [Field F_k] [Algebra k F_k]
    {A : Subring Ω} {σ : A →+* k} {S_A : Subring F} (Φ : S_A →+* F_k)
    (hΦ_A : ∀ a : A, ∃ ha : algebraMap Ω F a.1 ∈ S_A,
      Φ ⟨algebraMap Ω F a.1, ha⟩ = algebraMap k F_k (σ a))
    {x : F} {x_k : F_k} (hx : x ∈ S_A) (hΦx : Φ ⟨x, hx⟩ = x_k) (p : Polynomial A) :
    ∃ hp : Polynomial.aeval x (p.map A.subtype) ∈ S_A,
      Φ ⟨Polynomial.aeval x (p.map A.subtype), hp⟩ = Polynomial.aeval x_k (p.map σ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨h₁, heq₁⟩ := ih₁
    obtain ⟨h₂, heq₂⟩ := ih₂
    have h12 : Polynomial.aeval x ((p₁ + p₂).map A.subtype) ∈ S_A := by
      rw [Polynomial.map_add, map_add]; exact S_A.add_mem h₁ h₂
    refine ⟨h12, ?_⟩
    have hsub : (⟨Polynomial.aeval x ((p₁ + p₂).map A.subtype), h12⟩ : S_A) =
        ⟨Polynomial.aeval x (p₁.map A.subtype), h₁⟩ +
          ⟨Polynomial.aeval x (p₂.map A.subtype), h₂⟩ :=
      Subtype.ext (by
        change Polynomial.aeval x ((p₁ + p₂).map A.subtype) =
          Polynomial.aeval x (p₁.map A.subtype) + Polynomial.aeval x (p₂.map A.subtype)
        rw [Polynomial.map_add, map_add])
    rw [hsub, map_add, heq₁, heq₂, Polynomial.map_add, map_add]
  | monomial n a =>
    obtain ⟨ha, hΦa⟩ := hΦ_A a
    have hm : Polynomial.aeval x ((Polynomial.monomial n a).map A.subtype) ∈ S_A := by
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
      exact S_A.mul_mem ha (S_A.pow_mem hx n)
    refine ⟨hm, ?_⟩
    have hsub : (⟨Polynomial.aeval x ((Polynomial.monomial n a).map A.subtype), hm⟩ : S_A) =
        ⟨algebraMap Ω F a.1, ha⟩ * ⟨x, hx⟩ ^ n :=
      Subtype.ext (by
        change Polynomial.aeval x ((Polynomial.monomial n a).map A.subtype) =
          algebraMap Ω F a.1 * x ^ n
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial]; rfl)
    rw [hsub, map_mul, map_pow, hΦa, hΦx, Polynomial.map_monomial, Polynomial.aeval_monomial]

end CurveModelSpec

end AlgebraicGeometry
