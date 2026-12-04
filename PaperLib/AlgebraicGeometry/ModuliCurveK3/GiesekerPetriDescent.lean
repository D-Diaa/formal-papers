module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CanonicalDivisorSpec
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainPetriClosure
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LowGenusPetri
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwoChartGenus

/-!
# Gieseker--Petri Generality via Specialization Descent

This file proves the full Gieseker--Petri generality theorem under standard Lean axioms over every
algebraically
closed field `k` of arbitrary characteristic and every genus `g : ℕ`:

* `AlgebraicGeometry.giesekerPetri_generality`: for every algebraically closed field `k : Type u`
  and every genus `g : ℕ`, there exists a one-variable function field `F / k` of genus `g` whose
  Petri map `TauCeti.Divisor.petriMap D K` is injective for every Riemann--Roch canonical divisor
  `K` and every divisor `D`.

## Proof strategy

* For `g ≤ 2`, apply `AlgebraicGeometry.giesekerPetri_generality_of_le_two`.
* For `g ≥ 1` (in particular `g ≥ 3`), start from a genus-`g` Gieseker--Petri function field
  `F / Ω` over an algebraically closed extension `Ω / k` (`exists_giesekerPetri_algClosed_over`),
  choose a separating uniformizer `x` (`exists_separating_uniformizer`), extract free integral
  bases `e, e'` of the two affine holomorphy charts `R` and `Rinf`, a primitive monic defining
  polynomial `P_def`, basis transition certificates, two-chart genus transition matrices `U, V`,
  Dedekind chart certificates for both charts, canonical divisor + Petri tensor certificates, and
  weak Nullstellensatz certificates for irreducibility and Petri tensor nondegeneracy.
* Specialize along a Zariski-lemma `k`-algebra homomorphism `σ : A →ₐ[k] k`
  (`exists_algHom_of_fg_subalgebra`) to obtain a specialized genus-`g` function field `F_k / k`
  whose canonical Petri map is injective for every divisor `D` and every canonical divisor `K`.
-/

@[expose] public section

universe u

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField Matrix

namespace AlgebraicGeometry

section GiesekerPetriDescent

/-- Private helper: `x⁻¹` is transcendental over `k` whenever `x` is transcendental over `k`. -/
private theorem transcendental_inv {k F : Type u} [Field k] [Field F] [Algebra k F]
    {x : F} (hx_tr : Transcendental k x) : Transcendental k x⁻¹ := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx_tr ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  intro ⟨p, hp_ne, hp_eval⟩
  let d : ℕ := p.natDegree
  let q : Polynomial k :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hcoeff0 := congrArg (fun r : Polynomial k ↦ r.coeff 0) hq0
    rw [Polynomial.coeff_zero] at hcoeff0
    dsimp only [q] at hcoeff0
    change (Polynomial.lcoeff k 0) _ = 0 at hcoeff0
    rw [map_sum] at hcoeff0
    change ∑ i ∈ Finset.range (d + 1),
        (Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)).coeff 0 = 0 at hcoeff0
    rw [Finset.sum_eq_single d] at hcoeff0
    · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero] at hcoeff0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne hcoeff0
    · intro i hi hne
      have hlt : i < d := by
        have := Finset.mem_range.mp hi; omega
      have hpos : 0 < d - i := by omega
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne0 : (0 : ℕ) ≠ d - i := by omega
      simp [hne0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  have hq_eval : Polynomial.aeval x q = 0 := by
    have hmul : x ^ d * Polynomial.aeval x⁻¹ p = Polynomial.aeval x q := by
      dsimp only [q]
      rw [map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
      have hpow : x ^ d * (x⁻¹) ^ i = x ^ (d - i) := by
        have hd_split : d = (d - i) + i := (Nat.sub_add_cancel hle).symm
        conv_lhs => rw [hd_split, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow,
          mul_one]
      calc x ^ d * (algebraMap k F (p.coeff i) * (x⁻¹) ^ i)
          = algebraMap k F (p.coeff i) * (x ^ d * (x⁻¹) ^ i) := by ring
        _ = algebraMap k F (p.coeff i) * x ^ (d - i) := by rw [hpow]
    rw [← hmul, hp_eval, mul_zero]
  exact hx_tr ⟨q, hq_ne, hq_eval⟩

/-- Private helper: `k⟮x⁻¹⟯ = k⟮x⟯` as intermediate fields of `F / k`. -/
private theorem adjoin_inv_eq_adjoin {k F : Type u} [Field k] [Field F] [Algebra k F] (x : F) :
    k⟮x⁻¹⟯ = k⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h : (x⁻¹)⁻¹ ∈ k⟮x⁻¹⟯ := inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)
    rwa [inv_inv] at h

/-- Private helper: given `m`-element bases `e` of `R = holomorphyRing {P | x ∈ 𝒪_P}` and `e'` of
`Rinf = holomorphyRing {P | x⁻¹ ∈ 𝒪_P}`, construct a degree bound `D` and transition polynomials
`U, V : Fin m → Fin m → Polynomial Ω` of degree `≤ 2 * D` relating `x^D * e i` and `x^D * e' j`. -/
private theorem exists_twoChart_transition_polys {Ω F : Type u} [Field Ω] [Field F] [Algebra Ω F]
    (hF : IsFunctionField Ω F) {x : F} (hx0 : x ≠ 0)
    {R Rinf : Subalgebra Ω F}
    (hR_eq : R = holomorphyRing {P : Place Ω F | x ∈ P.integers})
    (hRinf_eq : Rinf = holomorphyRing {P : Place Ω F | x⁻¹ ∈ P.integers})
    [Algebra (Polynomial Ω) R]
    (hXR : ∀ (p : Polynomial Ω) (r : R), ((p • r : R) : F) = Polynomial.aeval x p * (r : F))
    [Algebra (Polynomial Ω) Rinf]
    (hXRinf : ∀ (p : Polynomial Ω) (r : Rinf),
      ((p • r : Rinf) : F) = Polynomial.aeval x⁻¹ p * (r : F))
    {m : ℕ} (e : Module.Basis (Fin m) (Polynomial Ω) R)
    (e' : Module.Basis (Fin m) (Polynomial Ω) Rinf) :
    ∃ (D : ℕ) (U V : Fin m → Fin m → Polynomial Ω),
      (∀ i j : Fin m, (U i j).natDegree ≤ 2 * D) ∧
      (∀ j i : Fin m, (V j i).natDegree ≤ 2 * D) ∧
      (∀ i : Fin m, x ^ D * (e i : F) = ∑ j : Fin m, Polynomial.aeval x (U i j) * (e' j : F)) ∧
      (∀ j : Fin m, x ^ D * (e' j : F) = ∑ i : Fin m, Polynomial.aeval x (V j i) * (e i : F)) := by
  classical
  have hmul_inf : ∀ i : Fin m, ∃ d : ℕ, x⁻¹ ^ d * (e i : F) ∈ Rinf := by
    intro i
    by_cases hei0 : (e i : F) = 0
    · exact ⟨0, by rw [hei0, mul_zero]; exact Rinf.zero_mem⟩
    · let S_p : Finset (Place Ω F) := (Divisor.principal hF (Units.mk0 (e i : F) hei0)).support
      let d : ℕ := S_p.sup fun P ↦ (-P.ord (e i : F)).toNat
      refine ⟨d, ?_⟩
      rw [hRinf_eq, mem_holomorphyRing_iff]
      intro P hxinvP
      by_cases hxP : x ∈ P.integers
      · let v : F := (e i).1
        have hv : v ∈ R := (e i).2
        rw [hR_eq, mem_holomorphyRing_iff] at hv
        exact mul_mem (pow_mem hxinvP d) (hv P hxP)
      · have hord_x : P.ord x < 0 :=
          not_le.mp fun h ↦ hxP (P.mem_integers_iff_ord_nonneg.mpr h)
        have hord_xinv : 1 ≤ P.ord x⁻¹ := by rw [P.ord_inv]; omega
        apply P.mem_integers_iff_ord_nonneg.mpr
        rw [P.ord_mul (pow_ne_zero d (inv_ne_zero hx0)) hei0, P.ord_pow]
        by_cases hneg : P.ord (e i : F) < 0
        · have hPin : P ∈ S_p := by
            rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]
            change P.ord (e i : F) ≠ 0; omega
          have hle : (-P.ord (e i : F)).toNat ≤ d :=
            Finset.le_sup (f := fun Q : Place Ω F ↦ (-Q.ord (e i : F)).toNat) hPin
          have h1 : -P.ord (e i : F) ≤ (d : ℤ) := by omega
          nlinarith
        · have h1 : 0 ≤ (d : ℤ) * P.ord x⁻¹ := mul_nonneg (Nat.cast_nonneg d) (by omega)
          omega
  have hmul_fin : ∀ j : Fin m, ∃ d : ℕ, x ^ d * (e' j : F) ∈ R := by
    intro j
    by_cases he'j0 : (e' j : F) = 0
    · exact ⟨0, by rw [he'j0, mul_zero]; exact R.zero_mem⟩
    · let S_p : Finset (Place Ω F) := (Divisor.principal hF (Units.mk0 (e' j : F) he'j0)).support
      let d : ℕ := S_p.sup fun P ↦ (-P.ord (e' j : F)).toNat
      refine ⟨d, ?_⟩
      rw [hR_eq, mem_holomorphyRing_iff]
      intro P hxP
      by_cases hxinvP : x⁻¹ ∈ P.integers
      · let v : F := (e' j).1
        have hv : v ∈ Rinf := (e' j).2
        rw [hRinf_eq, mem_holomorphyRing_iff] at hv
        exact mul_mem (pow_mem hxP d) (hv P hxinvP)
      · have hord_xinv : P.ord x⁻¹ < 0 :=
          not_le.mp fun h ↦ hxinvP (P.mem_integers_iff_ord_nonneg.mpr h)
        have hord_x : 1 ≤ P.ord x := by rw [P.ord_inv] at hord_xinv; omega
        apply P.mem_integers_iff_ord_nonneg.mpr
        rw [P.ord_mul (pow_ne_zero d hx0) he'j0, P.ord_pow]
        by_cases hneg : P.ord (e' j : F) < 0
        · have hPin : P ∈ S_p := by
            rw [WeilDivisor.mem_support_iff, Divisor.coeff_principal]
            change P.ord (e' j : F) ≠ 0; omega
          have hle : (-P.ord (e' j : F)).toNat ≤ d :=
            Finset.le_sup (f := fun Q : Place Ω F ↦ (-Q.ord (e' j : F)).toNat) hPin
          have h1 : -P.ord (e' j : F) ≤ (d : ℤ) := by omega
          nlinarith
        · have h1 : 0 ≤ (d : ℤ) * P.ord x := mul_nonneg (Nat.cast_nonneg d) (by omega)
          omega
  have hxinv_in_Rinf : x⁻¹ ∈ Rinf := by
    rw [hRinf_eq, mem_holomorphyRing_iff]; intro P hP; exact hP
  have hx_in_R : x ∈ R := by
    rw [hR_eq, mem_holomorphyRing_iff]; intro P hP; exact hP
  have hd1_ex : ∃ d1 : ℕ, ∀ i : Fin m, x⁻¹ ^ d1 * (e i : F) ∈ Rinf := by
    choose d1_i hd1_i using hmul_inf
    refine ⟨Finset.univ.sup d1_i, fun i ↦ ?_⟩
    have hle : d1_i i ≤ Finset.univ.sup d1_i := Finset.le_sup (Finset.mem_univ i)
    have hsplit : x⁻¹ ^ (Finset.univ.sup d1_i) * (e i : F) =
        x⁻¹ ^ (Finset.univ.sup d1_i - d1_i i) * (x⁻¹ ^ d1_i i * (e i : F)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    exact Rinf.mul_mem (Rinf.pow_mem hxinv_in_Rinf _) (hd1_i i)
  have hd2_ex : ∃ d2 : ℕ, ∀ j : Fin m, x ^ d2 * (e' j : F) ∈ R := by
    choose d2_j hd2_j using hmul_fin
    refine ⟨Finset.univ.sup d2_j, fun j ↦ ?_⟩
    have hle : d2_j j ≤ Finset.univ.sup d2_j := Finset.le_sup (Finset.mem_univ j)
    have hsplit : x ^ (Finset.univ.sup d2_j) * (e' j : F) =
        x ^ (Finset.univ.sup d2_j - d2_j j) * (x ^ d2_j j * (e' j : F)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    exact R.mul_mem (R.pow_mem hx_in_R _) (hd2_j j)
  obtain ⟨d1, hd1_all⟩ := hd1_ex
  obtain ⟨d2, hd2_all⟩ := hd2_ex
  have hp_ex : ∃ p_mat : Fin m → Fin m → Polynomial Ω,
      ∀ i : Fin m, x⁻¹ ^ d1 * (e i : F) =
        ∑ j : Fin m, Polynomial.aeval x⁻¹ (p_mat i j) * (e' j : F) := by
    refine ⟨fun i j ↦ e'.repr ⟨x⁻¹ ^ d1 * (e i : F), hd1_all i⟩ j, fun i ↦ ?_⟩
    have h1 := congrArg Rinf.val (e'.sum_repr ⟨x⁻¹ ^ d1 * (e i : F), hd1_all i⟩).symm
    rw [map_sum] at h1
    change Rinf.val ⟨x⁻¹ ^ d1 * (e i : F), hd1_all i⟩ = _
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact hXRinf _ (e' j)
  have hq_ex : ∃ q_mat : Fin m → Fin m → Polynomial Ω,
      ∀ j : Fin m, x ^ d2 * (e' j : F) =
        ∑ i : Fin m, Polynomial.aeval x (q_mat j i) * (e i : F) := by
    refine ⟨fun j i ↦ e.repr ⟨x ^ d2 * (e' j : F), hd2_all j⟩ i, fun j ↦ ?_⟩
    have h1 := congrArg R.val (e.sum_repr ⟨x ^ d2 * (e' j : F), hd2_all j⟩).symm
    rw [map_sum] at h1
    change R.val ⟨x ^ d2 * (e' j : F), hd2_all j⟩ = _
    rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hXR _ (e i)
  obtain ⟨p_mat, hp_repr⟩ := hp_ex
  obtain ⟨q_mat, hq_repr⟩ := hq_ex
  let deg_p : Fin m × Fin m → ℕ := fun ij ↦ (p_mat ij.1 ij.2).natDegree
  let deg_q : Fin m × Fin m → ℕ := fun ji ↦ (q_mat ji.1 ji.2).natDegree
  let Mp : ℕ := Finset.univ.sup deg_p
  let Mq : ℕ := Finset.univ.sup deg_q
  let D : ℕ := max (d1 + Mp) (d2 + Mq)
  let U : Fin m → Fin m → Polynomial Ω := fun i j ↦
    ∑ k ∈ Finset.range (Mp + 1), Polynomial.C ((p_mat i j).coeff k) * Polynomial.X ^ (D + d1 - k)
  let V : Fin m → Fin m → Polynomial Ω := fun j i ↦ Polynomial.X ^ (D - d2) * q_mat j i
  refine ⟨D, U, V, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
    have hd1D : d1 ≤ D := le_trans (Nat.le_add_right d1 Mp) (le_max_left _ _)
    omega
  · intro j i
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    have hq_le : deg_q (j, i) ≤ Mq := Finset.le_sup (Finset.mem_univ (j, i))
    have hd2D : d2 + Mq ≤ D := le_max_right _ _
    dsimp only [deg_q] at hq_le; omega
  · intro i
    have hmul := congrArg (x ^ (D + d1) * ·) (hp_repr i)
    have hlhs : x ^ (D + d1) * (x⁻¹ ^ d1 * (e i : F)) = x ^ D * (e i : F) := by
      rw [pow_add, mul_assoc, ← mul_assoc (x ^ d1), ← mul_pow, mul_inv_cancel₀ hx0, one_pow,
        one_mul]
    rw [hlhs, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc]
    congr 1
    have hp_deg : (p_mat i j).natDegree ≤ Mp :=
      Finset.le_sup (f := deg_p) (Finset.mem_univ (i, j))
    dsimp only [U]
    rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp_deg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ Mp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_le2 : k ≤ D + d1 := by
      have : d1 + Mp ≤ D := le_max_left _ _
      omega
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
    have hpow : x ^ (D + d1) * (x⁻¹) ^ k = x ^ (D + d1 - k) := by
      have hsp : D + d1 = (D + d1 - k) + k := (Nat.sub_add_cancel hk_le2).symm
      conv_lhs => rw [hsp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
    calc x ^ (D + d1) * (algebraMap Ω F ((p_mat i j).coeff k) * (x⁻¹) ^ k)
        = algebraMap Ω F ((p_mat i j).coeff k) * (x ^ (D + d1) * (x⁻¹) ^ k) := by ring
      _ = algebraMap Ω F ((p_mat i j).coeff k) * x ^ (D + d1 - k) := by rw [hpow]
  · intro j
    have hd2_le : d2 ≤ D := le_trans (Nat.le_add_right d2 Mq) (le_max_right _ _)
    have hmul := congrArg (x ^ (D - d2) * ·) (hq_repr j)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd2_le, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [V]
    rw [map_mul, map_pow, Polynomial.aeval_X, mul_assoc]

/-- Private helper: express any `Ω(x)`-linearly independent family `v : Fin m → F` in terms of the
power basis `1, y, ..., y^(m-1)` of `F / Ω(x)` with a nonzero common denominator `D_v ∈ Ω[X]` and
numerator matrix `N_v ∈ M_m(Ω[X])` of nonzero determinant. -/
private theorem exists_basis_in_power_basis_cert {Ω F : Type u} [Field Ω] [Field F] [Algebra Ω F]
    {x y : F} (hx_tr : Transcendental Ω x) {m : ℕ}
    (hy_li : LinearIndependent Ω⟮x⟯ (fun j : Fin m ↦ y ^ j.1))
    (hy_span : Submodule.span Ω⟮x⟯ (Set.range fun j : Fin m ↦ y ^ j.1) = ⊤)
    (v : Fin m → F) (hv_li : LinearIndependent Ω⟮x⟯ v) :
    ∃ (D_v : Polynomial Ω) (N_v : Matrix (Fin m) (Fin m) (Polynomial Ω)),
      D_v ≠ 0 ∧ N_v.det ≠ 0 ∧
      ∀ i : Fin m, Polynomial.aeval x D_v * v i =
        ∑ j : Fin m, Polynomial.aeval x (N_v i j) * y ^ j.1 := by
  classical
  let bY : Module.Basis (Fin m) Ω⟮x⟯ F := Module.Basis.mk hy_li (le_of_eq hy_span.symm)
  let eRF : RatFunc Ω ≃ₐ[Ω] Ω⟮x⟯ := RatFunc.algEquivOfTranscendental x hx_tr
  have hpoly : ∀ p : Polynomial Ω,
      (eRF (algebraMap (Polynomial Ω) (RatFunc Ω) p) : F) = Polynomial.aeval x p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add]
      change (eRF (algebraMap (Polynomial Ω) (RatFunc Ω) p₁) : F) +
        (eRF (algebraMap (Polynomial Ω) (RatFunc Ω) p₂) : F) = _
      rw [ih₁, ih₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
      have hC : eRF (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C a)) =
          algebraMap Ω Ω⟮x⟯ a := by
        have h1 : algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C a) =
            algebraMap Ω (RatFunc Ω) a := rfl
        rw [h1, AlgEquiv.commutes]
      have hX : (eRF (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) : F) = x := by
        rw [RatFunc.algebraMap_X]; exact RatFunc.algEquivOfTranscendental_X x hx_tr
      change (eRF (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.C a)) : F) *
          (eRF (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) : F) ^ n = _
      rw [hC, hX, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]; rfl
  let c_ij : Fin m → Fin m → Ω⟮x⟯ := fun i j ↦ bY.repr (v i) j
  let den : Fin m × Fin m → Polynomial Ω := fun p ↦ (eRF.symm (c_ij p.1 p.2)).denom
  let num : Fin m × Fin m → Polynomial Ω := fun p ↦ (eRF.symm (c_ij p.1 p.2)).num
  let D_v : Polynomial Ω := ∏ p : Fin m × Fin m, den p
  have hDv_ne : D_v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ RatFunc.denom_ne_zero _
  choose q_p hq_p using fun p : Fin m × Fin m ↦ Finset.dvd_prod_of_mem den (Finset.mem_univ p)
  let N_v : Matrix (Fin m) (Fin m) (Polynomial Ω) := Matrix.of fun i j ↦ q_p (i, j) * num (i, j)
  have heq_v : ∀ i : Fin m, Polynomial.aeval x D_v * v i =
      ∑ j : Fin m, Polynomial.aeval x (N_v i j) * y ^ j.1 := by
    intro i
    have hv_sum : v i = ∑ j : Fin m, (c_ij i j : F) * y ^ j.1 := by
      have h1 := (bY.sum_repr (v i)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (bY.repr (v i) j : F) * bY j = _
      simp [bY, c_ij]
    conv_lhs => rw [hv_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcij : (c_ij i j : F) * Polynomial.aeval x (den (i, j)) =
        Polynomial.aeval x (num (i, j)) := by
      have h1 := RatFunc.num_div_denom (eRF.symm (c_ij i j))
      have h2 : eRF.symm (c_ij i j) * algebraMap (Polynomial Ω) (RatFunc Ω) (den (i, j)) =
          algebraMap (Polynomial Ω) (RatFunc Ω) (num (i, j)) := by
        nth_rw 1 [← h1]
        exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          (RatFunc.denom_ne_zero _))
      have h3 := congrArg (fun w ↦ (eRF w : F)) h2
      rw [map_mul, Subalgebra.coe_mul, AlgEquiv.apply_symm_apply, hpoly, hpoly] at h3
      exact h3
    change Polynomial.aeval x D_v * ((c_ij i j : F) * y ^ j.1) =
      Polynomial.aeval x (q_p (i, j) * num (i, j)) * y ^ j.1
    dsimp only [D_v]; rw [hq_p (i, j), map_mul, map_mul]
    calc Polynomial.aeval x (den (i, j)) * Polynomial.aeval x (q_p (i, j)) *
          ((c_ij i j : F) * y ^ j.1)
        = Polynomial.aeval x (q_p (i, j)) * ((c_ij i j : F) * Polynomial.aeval x (den (i, j))) *
            y ^ j.1 := by ring
      _ = Polynomial.aeval x (q_p (i, j)) * Polynomial.aeval x (num (i, j)) * y ^ j.1 := by
          rw [hcij]
  have hNv_det_ne : N_v.det ≠ 0 := by
    intro hdet0
    let ι : Polynomial Ω →+* Ω⟮x⟯ :=
      { toFun := fun p ↦ ⟨Polynomial.aeval x p, aeval_mem_adjoin_simple x p⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    let M_F : Matrix (Fin m) (Fin m) Ω⟮x⟯ := ι.mapMatrix N_v
    have hMF_det : M_F.det = 0 := by rw [← RingHom.map_det, hdet0, map_zero]
    have htr_det : M_Fᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hMF_det
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr_det
    have hlin : ∑ i : Fin m, w i • v i = 0 := by
      have hDv_x_ne : Polynomial.aeval x D_v ≠ 0 := fun h0 ↦ hx_tr ⟨D_v, hDv_ne, h0⟩
      have hmul : Polynomial.aeval x D_v * (∑ i : Fin m, w i • v i) = 0 := by
        rw [Finset.mul_sum]
        have hstep : ∑ i : Fin m, Polynomial.aeval x D_v * (w i • v i) =
            ∑ i : Fin m, ∑ j : Fin m, ((w i : F) * Polynomial.aeval x (N_v i j)) * y ^ j.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change Polynomial.aeval x D_v * ((w i : F) * v i) = _
          rw [mul_left_comm, heq_v i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← Finset.sum_mul]
        have hcoeff : ∑ i : Fin m, (w i : F) * Polynomial.aeval x (N_v i j) = 0 := by
          have hj := congrFun hw_ker j
          have hval : (M_Fᵀ.mulVec w j : F) = 0 := congrArg Subtype.val hj
          rw [← hval]
          change _ = Ω⟮x⟯.val (∑ i : Fin m, M_F i j * w i)
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (w i : F) * Polynomial.aeval x (N_v i j) = Polynomial.aeval x (N_v i j) * (w i : F)
          ring
        rw [hcoeff, zero_mul]
      exact (mul_eq_zero.mp hmul).resolve_left hDv_x_ne
    exact hw_ne (funext (Fintype.linearIndependent_iff.mp hv_li w hlin))
  exact ⟨D_v, N_v, hDv_ne, hNv_det_ne, heq_v⟩

/-- Private helper: build the specialized function field `F_k = AdjoinRoot P_RF` over `k` from a
monic polynomial `PA ∈ A[X][Y]` whose `σ`-specialization `P_k` is monic of degree `m ≥ 1` and
irreducible over `RatFunc k`. -/
private theorem build_specialized_functionField {Ω k : Type u} [Field Ω] [Field k]
    {A : Subring Ω} (σ : A →+* k) {m : ℕ}
    (PA : (Polynomial A)[X])
    (hPk_deg : (PA.map (Polynomial.mapRingHom σ)).natDegree = m)
    (hPk_irr : Irreducible ((PA.map (Polynomial.mapRingHom σ)).map
      (algebraMap (Polynomial k) (RatFunc k)))) :
    ∃ (F_k : Type u) (_ : Field F_k) (_ : Algebra k F_k) (x_k y_k : F_k),
      IsFunctionField k F_k ∧
      Transcendental k x_k ∧ x_k ≠ 0 ∧
      Transcendental k x_k⁻¹ ∧
      Module.finrank k⟮x_k⟯ F_k = m ∧
      Module.finrank k⟮x_k⁻¹⟯ F_k = m ∧
      Polynomial.eval₂ (Polynomial.eval₂RingHom ((algebraMap k F_k).comp σ) x_k) y_k PA = 0 ∧
      LinearIndependent k⟮x_k⟯ (fun j : Fin m ↦ y_k ^ j.1) ∧
      Submodule.span k⟮x_k⟯ (Set.range fun j : Fin m ↦ y_k ^ j.1) = ⊤ := by
  classical
  let P_k : (Polynomial k)[X] := PA.map (Polynomial.mapRingHom σ)
  let P_RF : (RatFunc k)[X] := P_k.map (algebraMap (Polynomial k) (RatFunc k))
  have _ : Fact (Irreducible P_RF) := ⟨hPk_irr⟩
  let F_k : Type u := AdjoinRoot P_RF
  let _ : Field F_k := inferInstance
  let _ : Algebra (RatFunc k) F_k := inferInstance
  let _ : Algebra k F_k := inferInstance
  let pb : PowerBasis (RatFunc k) F_k := AdjoinRoot.powerBasis hPk_irr.ne_zero
  have _ : FiniteDimensional (RatFunc k) F_k := pb.finite
  have hFk : IsFunctionField k F_k := isFunctionField_iff_functionField.mpr inferInstance
  let x_k : F_k := algebraMap (RatFunc k) F_k RatFunc.X
  let y_k : F_k := AdjoinRoot.root P_RF
  have hxk_tr : Transcendental k x_k := by
    intro ⟨p, hp_ne, hp_eval⟩
    have h1 : Polynomial.aeval RatFunc.X p = (0 : RatFunc k) := by
      apply (algebraMap (RatFunc k) F_k).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
      exact hp_eval
    have h2 : algebraMap (Polynomial k) (RatFunc k) p = 0 := by
      have haev : ∀ q : Polynomial k,
          Polynomial.aeval RatFunc.X q = algebraMap (Polynomial k) (RatFunc k) q := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_X]
          rfl
      rw [← haev p]; exact h1
    exact hp_ne (IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa using h2))
  have hxk0 : x_k ≠ 0 := fun h0 ↦ hxk_tr ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  have hxk_inv_tr : Transcendental k x_k⁻¹ := transcendental_inv hxk_tr
  have hPRF_deg : P_RF.natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective (Polynomial k) (RatFunc k))]
    exact hPk_deg
  have hpb_dim : pb.dim = m := by
    rw [AdjoinRoot.powerBasis_dim, hPRF_deg]
  let fRF : RatFunc k →ₐ[k] F_k := IsScalarTower.toAlgHom k (RatFunc k) F_k
  have hkxk_eq : k⟮x_k⟯ = fRF.fieldRange := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨RatFunc.X, rfl⟩
    · intro z hz
      obtain ⟨r, rfl⟩ := hz
      have hr : r = algebraMap (Polynomial k) (RatFunc k) r.num /
          algebraMap (Polynomial k) (RatFunc k) r.denom := (RatFunc.num_div_denom r).symm
      change algebraMap (RatFunc k) F_k r ∈ k⟮x_k⟯
      rw [hr, map_div₀]
      have hpoly_mem : ∀ p : Polynomial k,
          algebraMap (RatFunc k) F_k (algebraMap (Polynomial k) (RatFunc k) p) ∈ k⟮x_k⟯ := by
        intro p
        have heq : algebraMap (RatFunc k) F_k (algebraMap (Polynomial k) (RatFunc k) p) =
            Polynomial.aeval x_k p := by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
          | monomial n a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
              map_pow, Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_X]
            rfl
        rw [heq]; exact aeval_mem_adjoin_simple x_k p
      exact div_mem (hpoly_mem r.num) (hpoly_mem r.denom)
  let eRF : RatFunc k ≃ₐ[k] k⟮x_k⟯ :=
    (AlgEquiv.ofInjectiveField fRF).trans (IntermediateField.equivOfEq hkxk_eq.symm)
  have heRF_val : ∀ r : RatFunc k, (eRF r : F_k) = algebraMap (RatFunc k) F_k r := fun _ ↦ rfl
  have hy_li : LinearIndependent k⟮x_k⟯ (fun j : Fin m ↦ y_k ^ j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ j : Fin pb.dim, (eRF.symm (c (finCongr hpb_dim j))) • pb.basis j = 0 := by
      rw [← hc]
      rw [← Equiv.sum_comp (finCongr hpb_dim.symm)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
      rw [Algebra.smul_def, Algebra.smul_def, ← heRF_val, AlgEquiv.apply_symm_apply,
        pb.basis_eq_pow]
      rfl
    have hall := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent _ h0
    intro j
    have hj := hall (finCongr hpb_dim.symm j)
    have h1 := congrArg eRF hj
    rw [map_zero, AlgEquiv.apply_symm_apply] at h1
    simpa using h1
  have hy_span : Submodule.span k⟮x_k⟯ (Set.range fun j : Fin m ↦ y_k ^ j.1) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h1 : z = ∑ j : Fin pb.dim, (pb.basis.repr z j) • pb.basis j := (pb.basis.sum_repr z).symm
    rw [h1]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hsm : (pb.basis.repr z j) • pb.basis j =
        (eRF (pb.basis.repr z j)) • (y_k ^ (finCongr hpb_dim j).1) := by
      rw [Algebra.smul_def, pb.basis_eq_pow]; rfl
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨finCongr hpb_dim j, rfl⟩)
  have hfin_xk : Module.finrank k⟮x_k⟯ F_k = m := by
    let b : Module.Basis (Fin m) k⟮x_k⟯ F_k := Module.Basis.mk hy_li (le_of_eq hy_span.symm)
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hfin_xkinv : Module.finrank k⟮x_k⁻¹⟯ F_k = m := by
    have hadj : k⟮x_k⁻¹⟯ = k⟮x_k⟯ := adjoin_inv_eq_adjoin x_k
    have hy_li_inv : LinearIndependent k⟮x_k⁻¹⟯ (fun j : Fin m ↦ y_k ^ j.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ j : Fin m, (⟨(c j : F_k), hadj ▸ (c j).2⟩ : k⟮x_k⟯) • y_k ^ j.1 = 0 := hc
      have h0 := Fintype.linearIndependent_iff.mp hy_li _ hc'
      intro j; exact Subtype.ext (show (c j : F_k) = 0 from congrArg Subtype.val (h0 j))
    have hy_span_inv : Submodule.span k⟮x_k⁻¹⟯ (Set.range fun j : Fin m ↦ y_k ^ j.1) = ⊤ := by
      rw [eq_top_iff]; intro z hz_top; clear hz_top
      have hz : z ∈ Submodule.span k⟮x_k⟯ (Set.range fun j : Fin m ↦ y_k ^ j.1) :=
        hy_span.symm ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact zero_mem _
      | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
      | smul a y _ ih =>
        exact Submodule.smul_mem _ (⟨(a : F_k), hadj.symm ▸ a.2⟩ : k⟮x_k⁻¹⟯) ih
    let b' : Module.Basis (Fin m) k⟮x_k⁻¹⟯ F_k :=
      Module.Basis.mk hy_li_inv (le_of_eq hy_span_inv.symm)
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  have hPA_eval :
      Polynomial.eval₂ (Polynomial.eval₂RingHom ((algebraMap k F_k).comp σ) x_k) y_k PA = 0 := by
    have hroot : Polynomial.aeval y_k P_RF = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hcomp : Polynomial.eval₂RingHom ((algebraMap k F_k).comp σ) x_k =
        ((algebraMap (RatFunc k) F_k).comp (algebraMap (Polynomial k) (RatFunc k))).comp
          (Polynomial.mapRingHom σ) := by
      apply Polynomial.ringHom_ext'
      · ext c
        simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C]
        exact IsScalarTower.algebraMap_apply k (RatFunc k) F_k (σ c)
      · simp [x_k, RatFunc.algebraMap_X]
    rw [hcomp, ← Polynomial.eval₂_map]
    change Polynomial.eval₂ ((algebraMap (RatFunc k) F_k).comp
      (algebraMap (Polynomial k) (RatFunc k))) y_k P_k = 0
    rw [← Polynomial.eval₂_map]
    exact hroot
  exact ⟨F_k, inferInstance, inferInstance, x_k, y_k, hFk, hxk_tr, hxk0, hxk_inv_tr, hfin_xk,
    hfin_xkinv, hPA_eval, hy_li, hy_span⟩

/-- Private helper: transfer a linear-independence + denominator certificate `(D_v, N_v)` along
`Φ` to prove `v i ∈ S_A` and `Submodule.span k⟮x_k⟯ (range (Φ ∘ v)) = ⊤`. -/
private theorem spec_basis_mem_and_span {Ω F k F_k : Type u} [Field Ω] [Field F] [Algebra Ω F]
    [Field k] [Field F_k] [Algebra k F_k]
    {A : Subring Ω} (σ : A →+* k) {S_A : Subring F} (Φ : S_A →+* F_k)
    (hΦ_A : ∀ c : A, ∃ hc : algebraMap Ω F c.1 ∈ S_A,
      Φ ⟨algebraMap Ω F c.1, hc⟩ = algebraMap k F_k (σ c))
    {x y : F} {x_k y_k : F_k} (hxk_tr : Transcendental k x_k)
    (hx_mem : x ∈ S_A) (hΦx : Φ ⟨x, hx_mem⟩ = x_k)
    (hy_mem : y ∈ S_A) (hΦy : Φ ⟨y, hy_mem⟩ = y_k)
    {m : ℕ} [FiniteDimensional k⟮x_k⟯ F_k]
    (hyk_li : LinearIndependent k⟮x_k⟯ (fun j : Fin m ↦ y_k ^ j.1))
    (hfin_xk : Module.finrank k⟮x_k⟯ F_k = m)
    (v : Fin m → F) (DvA : Polynomial A) (NvA : Matrix (Fin m) (Fin m) (Polynomial A))
    (hDv_inv_mem : (Polynomial.aeval x (DvA.map A.subtype))⁻¹ ∈ S_A)
    (hΦ_Dv_inv : Φ ⟨(Polynomial.aeval x (DvA.map A.subtype))⁻¹, hDv_inv_mem⟩ =
      (Polynomial.aeval x_k (DvA.map σ))⁻¹)
    (hDv_k_ne : DvA.map σ ≠ 0)
    (hdet_k_ne : (NvA.det).map σ ≠ 0)
    (hv_eq : ∀ i : Fin m, Polynomial.aeval x (DvA.map A.subtype) * v i =
      ∑ j : Fin m, Polynomial.aeval x ((NvA i j).map A.subtype) * y ^ j.1) :
    ∃ hv_mem : ∀ i : Fin m, v i ∈ S_A,
      Submodule.span k⟮x_k⟯ (Set.range fun i : Fin m ↦ Φ ⟨v i, hv_mem i⟩) = ⊤ := by
  classical
  have hDv_x_ne : Polynomial.aeval x (DvA.map A.subtype) ≠ 0 := by
    intro h0
    have hinv0 : (Polynomial.aeval x (DvA.map A.subtype))⁻¹ = 0 := by rw [h0, inv_zero]
    have h2 : Φ ⟨(Polynomial.aeval x (DvA.map A.subtype))⁻¹, hDv_inv_mem⟩ = 0 := by
      have hsub0 : (⟨(Polynomial.aeval x (DvA.map A.subtype))⁻¹, hDv_inv_mem⟩ : S_A) = 0 :=
        Subtype.ext hinv0
      rw [hsub0, map_zero]
    rw [hΦ_Dv_inv] at h2
    exact inv_ne_zero (fun h3 ↦ hxk_tr ⟨DvA.map σ, hDv_k_ne, h3⟩) h2
  choose hN_mem hΦN using fun i j : Fin m ↦ specRingHom_aeval_mem Φ hΦ_A hx_mem hΦx (NvA i j)
  have hv_mem : ∀ i : Fin m, v i ∈ S_A := fun i ↦ by
    have hrew : v i = (Polynomial.aeval x (DvA.map A.subtype))⁻¹ *
        ∑ j : Fin m, Polynomial.aeval x ((NvA i j).map A.subtype) * y ^ j.1 := by
      rw [← hv_eq i, inv_mul_cancel_left₀ hDv_x_ne]
    rw [hrew]
    exact S_A.mul_mem hDv_inv_mem (S_A.sum_mem fun j _ ↦
      S_A.mul_mem (hN_mem i j) (S_A.pow_mem hy_mem j.1))
  refine ⟨hv_mem, ?_⟩
  let vk : Fin m → F_k := fun i ↦ Φ ⟨v i, hv_mem i⟩
  have hvk_eq : ∀ i : Fin m, Polynomial.aeval x_k (DvA.map σ) * vk i =
      ∑ j : Fin m, Polynomial.aeval x_k ((NvA i j).map σ) * y_k ^ j.1 := by
    intro i
    have hD_k_x_ne : Polynomial.aeval x_k (DvA.map σ) ≠ 0 :=
      fun h0 ↦ hxk_tr ⟨DvA.map σ, hDv_k_ne, h0⟩
    have hrew : (⟨v i, hv_mem i⟩ : S_A) =
        ⟨(Polynomial.aeval x (DvA.map A.subtype))⁻¹, hDv_inv_mem⟩ *
          ∑ j : Fin m, ⟨Polynomial.aeval x ((NvA i j).map A.subtype), hN_mem i j⟩ *
            ⟨y, hy_mem⟩ ^ j.1 := by
      apply Subtype.ext
      change v i = (Polynomial.aeval x (DvA.map A.subtype))⁻¹ * S_A.subtype _
      rw [map_sum]
      simp only [map_mul, map_pow, Subring.coe_subtype]
      rw [← hv_eq i, inv_mul_cancel_left₀ hDv_x_ne]
    have hΦv : vk i = (Polynomial.aeval x_k (DvA.map σ))⁻¹ *
        ∑ j : Fin m, Polynomial.aeval x_k ((NvA i j).map σ) * y_k ^ j.1 := by
      dsimp only [vk]
      rw [hrew, map_mul, hΦ_Dv_inv, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, hΦN i j, map_pow, hΦy]
    rw [hΦv, mul_inv_cancel_left₀ hD_k_x_ne]
  have hvk_li : LinearIndependent k⟮x_k⟯ vk := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum0 : ∑ j : Fin m,
        (⟨∑ i : Fin m, (c i : F_k) * Polynomial.aeval x_k ((NvA i j).map σ),
          sum_mem fun i _ ↦ mul_mem (c i).2 (aeval_mem_adjoin_simple x_k _)⟩ : k⟮x_k⟯) •
          y_k ^ j.1 = 0 := by
      have hmul := congrArg (Polynomial.aeval x_k (DvA.map σ) * ·) hc
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      have hstep : ∑ i : Fin m, Polynomial.aeval x_k (DvA.map σ) * (c i • vk i) =
          ∑ i : Fin m, ∑ j : Fin m,
            ((c i : F_k) * Polynomial.aeval x_k ((NvA i j).map σ)) * y_k ^ j.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change Polynomial.aeval x_k (DvA.map σ) * ((c i : F_k) * vk i) = _
        rw [mul_left_comm, hvk_eq i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]; rfl
    have hall := Fintype.linearIndependent_iff.mp hyk_li _ hsum0
    let ιk : Polynomial k →+* k⟮x_k⟯ :=
      { toFun := fun p ↦ ⟨Polynomial.aeval x_k p, aeval_mem_adjoin_simple x_k p⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    let Mk : Matrix (Fin m) (Fin m) k⟮x_k⟯ :=
      ιk.mapMatrix ((Polynomial.mapRingHom σ).mapMatrix NvA)
    have hMk_det : Mk.det ≠ 0 := by
      intro h0
      have h1 : Polynomial.aeval x_k ((NvA.det).map σ) = 0 := by
        have h2 := congrArg Subtype.val h0
        rw [← RingHom.map_det, ← RingHom.map_det] at h2
        exact h2
      exact hxk_tr ⟨(NvA.det).map σ, hdet_k_ne, h1⟩
    have hmulVec : Mkᵀ.mulVec c = 0 := by
      ext j
      have hj : (∑ i : Fin m, (c i : F_k) * Polynomial.aeval x_k ((NvA i j).map σ)) = 0 :=
        congrArg Subtype.val (hall j)
      change k⟮x_k⟯.val (∑ i : Fin m, Mk i j * c i) = 0
      rw [← hj, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change Polynomial.aeval x_k ((NvA i j).map σ) * (c i : F_k) =
        (c i : F_k) * Polynomial.aeval x_k ((NvA i j).map σ)
      ring
    have htr_det : Mkᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hMk_det
    have h0 := congrArg (Mkᵀ⁻¹.mulVec) hmulVec
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr htr_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    exact congrFun h0
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hvk_li, Fintype.card_fin, hfin_xk]

/-- Private helper: reindexing rows and columns of a matrix by equivalences preserves the kernel
dimension of `Matrix.mulVecLin`. -/
private theorem finrank_ker_submatrix_equiv {K : Type u} [Field K] {α β α' β' : Type}
    [Fintype β] [Fintype β']
    (eR : α' ≃ α) (eC : β' ≃ β) (M : Matrix α β K) :
    Module.finrank K (LinearMap.ker (M.submatrix eR eC).mulVecLin) =
      Module.finrank K (LinearMap.ker M.mulVecLin) := by
  let φ : LinearMap.ker (M.submatrix eR eC).mulVecLin ≃ₗ[K] LinearMap.ker M.mulVecLin :=
    { toFun := fun v ↦ ⟨v.1 ∘ eC.symm, by
        rw [LinearMap.mem_ker]
        ext i
        have hi := congrFun (LinearMap.mem_ker.mp v.2) (eR.symm i)
        change ∑ b : β, M i b * v.1 (eC.symm b) = 0
        rw [← Equiv.sum_comp eC]
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          Equiv.apply_symm_apply, Equiv.symm_apply_apply, Pi.zero_apply] using hi⟩
      invFun := fun w ↦ ⟨w.1 ∘ eC, by
        rw [LinearMap.mem_ker]
        ext i'
        have hi := congrFun (LinearMap.mem_ker.mp w.2) (eR i')
        change ∑ b' : β', M (eR i') (eC b') * w.1 (eC b') = 0
        rw [Equiv.sum_comp eC (fun b ↦ M (eR i') b * w.1 b)]
        simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] using hi⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ Subtype.ext (by ext b'; simp)
      right_inv := fun w ↦ Subtype.ext (by ext b; simp) }
  exact φ.finrank_eq

/-- **Gieseker--Petri generality**: over any algebraically closed field `k : Type u` of arbitrary
characteristic and for every genus `g : ℕ`, there exists a one-variable function field `F / k` of
genus `g` whose Petri map `TauCeti.Divisor.petriMap D K` is injective for every Riemann--Roch
canonical divisor `K` and every divisor `D`. -/
theorem giesekerPetri_generality (k : Type u) [Field k] [IsAlgClosed k] (g : ℕ) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
      IsFunctionField k F ∧
      genus k F = g ∧
      ∀ (K : Divisor k F), K.IsRiemannRochDivisor g →
        ∀ (D : Divisor k F), Function.Injective (Divisor.petriMap D K) := by
  classical
  by_cases hg2 : g ≤ 2
  · exact giesekerPetri_generality_of_le_two k hg2
  · have hg1 : 1 ≤ g := by omega
    obtain ⟨Ω, _, _, _, F, _, _, hF, hg_Ω, hPetri_Ω⟩ :=
      exists_giesekerPetri_algClosed_over k hg1
    have hex_Ω : IsIntegrallyClosedIn Ω F := isIntegrallyClosedIn_of_isAlgClosed
    obtain ⟨_, x, hx_ord, hx_tr, hx_sep, hxinv_tr, hxinv_sep⟩ :=
      exists_separating_uniformizer hF
    have hx0 : x ≠ 0 := fun h0 ↦ hx_tr ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
    let R : Subalgebra Ω F := holomorphyRing {P : Place Ω F | x ∈ P.integers}
    let Rinf : Subalgebra Ω F := holomorphyRing {P : Place Ω F | x⁻¹ ∈ P.integers}
    have hx_in_R : x ∈ R := by rw [mem_holomorphyRing_iff]; intro P hP; exact hP
    have hxinv_in_Rinf : x⁻¹ ∈ Rinf := by rw [mem_holomorphyRing_iff]; intro P hP; exact hP
    let _ : Algebra (Polynomial Ω) R := (Polynomial.aeval (⟨x, hx_in_R⟩ : R)).toRingHom.toAlgebra
    have _ : IsScalarTower Ω (Polynomial Ω) R :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by
        change algebraMap Ω R c = Polynomial.aeval (⟨x, hx_in_R⟩ : R) (Polynomial.C c)
        rw [Polynomial.aeval_C]
    have hXR : ∀ (p : Polynomial Ω) (r : R),
        ((p • r : R) : F) = Polynomial.aeval x p * (r : F) := by
      intro p r
      change (((Polynomial.aeval (⟨x, hx_in_R⟩ : R) p) * r : R) : F) = _
      rw [Subalgebra.coe_mul]
      have haev : ((Polynomial.aeval (⟨x, hx_in_R⟩ : R) p : R) : F) = Polynomial.aeval x p := by
        change R.val (Polynomial.aeval (⟨x, hx_in_R⟩ : R) p) = _
        rw [← Polynomial.aeval_algHom_apply]; rfl
      rw [haev]
    let _ : Algebra (Polynomial Ω) Rinf :=
      (Polynomial.aeval (⟨x⁻¹, hxinv_in_Rinf⟩ : Rinf)).toRingHom.toAlgebra
    have _ : IsScalarTower Ω (Polynomial Ω) Rinf :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by
        change algebraMap Ω Rinf c = Polynomial.aeval (⟨x⁻¹, hxinv_in_Rinf⟩ : Rinf) (Polynomial.C c)
        rw [Polynomial.aeval_C]
    have hXRinf : ∀ (p : Polynomial Ω) (r : Rinf),
        ((p • r : Rinf) : F) = Polynomial.aeval x⁻¹ p * (r : F) := by
      intro p r
      change (((Polynomial.aeval (⟨x⁻¹, hxinv_in_Rinf⟩ : Rinf) p) * r : Rinf) : F) = _
      rw [Subalgebra.coe_mul]
      have haev : ((Polynomial.aeval (⟨x⁻¹, hxinv_in_Rinf⟩ : Rinf) p : Rinf) : F) =
          Polynomial.aeval x⁻¹ p := by
        change Rinf.val (Polynomial.aeval (⟨x⁻¹, hxinv_in_Rinf⟩ : Rinf) p) = _
        rw [← Polynomial.aeval_algHom_apply]; rfl
      rw [haev]
    obtain ⟨hm1, e, hD_ne⟩ := exists_free_basis_and_trace_det_ne_zero hF hx_tr rfl hXR
    let m : ℕ := Module.finrank Ω⟮x⟯ F
    have hfin_inv_eq : Module.finrank Ω⟮x⁻¹⟯ F = m := by
      have hadj : Ω⟮x⁻¹⟯ = Ω⟮x⟯ := adjoin_inv_eq_adjoin x
      obtain ⟨he_li, he_span, _⟩ := holomorphy_basis_is_kx_basis hF hx_tr rfl hXR e
      have hli' : LinearIndependent Ω⟮x⁻¹⟯ (fun i : Fin m ↦ (e i : F)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc' : ∑ i : Fin m, (⟨(c i : F), hadj ▸ (c i).2⟩ : Ω⟮x⟯) • (e i : F) = 0 := hc
        have h0 := Fintype.linearIndependent_iff.mp he_li _ hc'
        intro i; exact Subtype.ext (show (c i : F) = 0 from congrArg Subtype.val (h0 i))
      have hspan' : Submodule.span Ω⟮x⁻¹⟯ (Set.range fun i : Fin m ↦ (e i : F)) = ⊤ := by
        rw [eq_top_iff]; intro z hz_top; clear hz_top
        have hz : z ∈ Submodule.span Ω⟮x⟯ (Set.range fun i : Fin m ↦ (e i : F)) :=
          he_span.symm ▸ Submodule.mem_top
        induction hz using Submodule.span_induction with
        | mem y hy => exact Submodule.subset_span hy
        | zero => exact zero_mem _
        | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
        | smul a y _ ih =>
          exact Submodule.smul_mem _ (⟨(a : F), hadj.symm ▸ a.2⟩ : Ω⟮x⁻¹⟯) ih
      let b' : Module.Basis (Fin m) Ω⟮x⁻¹⟯ F := Module.Basis.mk hli' (le_of_eq hspan'.symm)
      rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
    obtain ⟨_, e'_raw, hD'_ne_raw⟩ := exists_free_basis_and_trace_det_ne_zero hF hxinv_tr rfl hXRinf
    let e' : Module.Basis (Fin m) (Polynomial Ω) Rinf := e'_raw.reindex (finCongr hfin_inv_eq)
    have hD'_ne :
        (Matrix.of fun i j : Fin m ↦ Algebra.trace (Polynomial Ω) Rinf (e' i * e' j)).det ≠ 0 := by
      have hreindex :
          (Matrix.of fun i j : Fin m ↦ Algebra.trace (Polynomial Ω) Rinf (e' i * e' j)) =
          (Matrix.of fun i j : Fin (Module.finrank Ω⟮x⁻¹⟯ F) ↦
            Algebra.trace (Polynomial Ω) Rinf (e'_raw i * e'_raw j)).submatrix
              (finCongr hfin_inv_eq.symm) (finCongr hfin_inv_eq.symm) := by
        ext i j; simp [e', Matrix.submatrix_apply]
      rw [hreindex, Matrix.det_submatrix_equiv_self]
      exact hD'_ne_raw
    -- Primitive integral element and defining polynomial
    obtain ⟨y, P_def, _, hP_monic, hP_deg, hP_irr, hP_eval, hy_li, hy_span⟩ :=
      exists_primitive_integral_poly hF hx_tr
    -- Basis transition certificates in power basis `1, y, ..., y^(m-1)`
    obtain ⟨he_li, _, _⟩ := holomorphy_basis_is_kx_basis hF hx_tr rfl hXR e
    obtain ⟨he'_li_inv, _, _⟩ := holomorphy_basis_is_kx_basis hF hxinv_tr rfl hXRinf e'
    have he'_li : LinearIndependent Ω⟮x⟯ (fun i : Fin m ↦ (e' i : F)) := by
      have hadj : Ω⟮x⁻¹⟯ = Ω⟮x⟯ := adjoin_inv_eq_adjoin x
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : ∑ i : Fin m, (⟨(c i : F), hadj.symm ▸ (c i).2⟩ : Ω⟮x⁻¹⟯) • (e' i : F) = 0 := hc
      have h0 := Fintype.linearIndependent_iff.mp he'_li_inv _ hc'
      intro i; exact Subtype.ext (show (c i : F) = 0 from congrArg Subtype.val (h0 i))
    obtain ⟨D_e, N_e, hDe_ne, hNe_det_ne, hNe_eq⟩ :=
      exists_basis_in_power_basis_cert hx_tr hy_li hy_span (fun i ↦ (e i : F)) he_li
    obtain ⟨D_e', N_e', hDe'_ne, hNe'_det_ne, hNe'_eq⟩ :=
      exists_basis_in_power_basis_cert hx_tr hy_li hy_span (fun i ↦ (e' i : F)) he'_li
    -- Two-chart transition polynomials and exact genus matrix rank/kernel certificates
    obtain ⟨D_ch, U, V, hU_deg, hV_deg, hU_eq, hV_eq⟩ :=
      exists_twoChart_transition_polys hF hx0 rfl rfl hXR hXRinf e e'
    obtain ⟨_, hgenus_Ω⟩ := genus_eq_of_twoChart_transition hF hex_Ω hx_tr hx0 hm1 rfl rfl
      hXR hXRinf e e' U V hU_deg hV_deg hU_eq hV_eq
    let eRow : Fin (m * (2 * D_ch)) ≃ Fin m × Fin (2 * D_ch) := finProdFinEquiv.symm
    let eCol : Fin (m * (2 * D_ch + 1)) ≃ Fin m × Fin (2 * D_ch + 1) := finProdFinEquiv.symm
    let M_gen : Matrix (Fin (m * (2 * D_ch))) (Fin (m * (2 * D_ch + 1))) Ω :=
      (twoChartGenusMatrix m D_ch U).submatrix eRow eCol
    let r_gen : ℕ := Module.finrank Ω (LinearMap.range M_gen.mulVecLin)
    obtain ⟨hr_le, rowsR, colsR, V_ker, colsK, hdetR_ne, hVker, hdetK_ne⟩ :=
      exists_rank_and_kernel_submatrices M_gen
    have hker_dim_Ω : Module.finrank Ω (LinearMap.ker (twoChartGenusMatrix m D_ch U).mulVecLin) =
        m * (2 * D_ch + 1) - r_gen := by
      have hsub :
          Module.finrank Ω (LinearMap.ker M_gen.mulVecLin) = m * (2 * D_ch + 1) - r_gen := by
        have hrn := LinearMap.finrank_range_add_finrank_ker M_gen.mulVecLin
        rw [Module.finrank_fin_fun] at hrn
        have hr_eq : r_gen = Module.finrank Ω (LinearMap.range M_gen.mulVecLin) := rfl
        omega
      rw [← finrank_ker_submatrix_equiv eRow eCol]
      exact hsub
    -- Irreducibility certificate for `P_def`
    obtain ⟨S_irr, hIrr_spec⟩ :=
      exists_irreducible_spec_cert P_def hP_monic (hP_deg.symm ▸ hm1) hP_irr
    -- Dedekind chart certificates for BOTH charts `R` and `Rinf`
    obtain ⟨c₀, s, a, d, S_chart, hc₀_in, ha_in, hc₀_ne, _, _, hunram_Ω, hChart_spec⟩ :=
      exists_dedekind_chart_spec_cert hF hx_tr rfl hXR e hD_ne
    obtain ⟨_, _, _, _, S_chart', _, _, _, _, _, _, hChart'_spec⟩ :=
      exists_dedekind_chart_spec_cert hF hxinv_tr rfl hXRinf e' hD'_ne
    -- Canonical divisor + Petri tensor specialization certificate
    obtain ⟨K_Ω, hK_Ω, ω_Ω, M_petri, T, S_can, hT_in, hT_Ω, hCan_spec⟩ :=
      exists_canonical_divisor_spec_cert hF hg_Ω hg1 hx_tr hx0 rfl rfl hXR hXRinf e e'
        c₀ hc₀_ne s a d hunram_Ω
    -- Weak Nullstellensatz certificate for Petri tensor nondegeneracy
    have hno_Ω := (petri_forall_iff_tensor_coords hF hex_Ω hK_Ω ω_Ω T hT_Ω).mp (hPetri_Ω K_Ω hK_Ω)
    obtain ⟨S_petri, hPetri_spec⟩ := exists_petriTensor_nullstellensatz_certs T hno_Ω
    -- Collect ALL certificate elements into one finite subset `S_all ⊆ Ω`
    let polyCoeffs : Polynomial Ω → Finset Ω := fun p ↦ p.support.image p.coeff
    let S_Pdef : Finset Ω :=
      (Finset.range (P_def.natDegree + 1)).biUnion fun i ↦ polyCoeffs (P_def.coeff i)
    let S_trans : Finset Ω :=
      polyCoeffs D_e ∪ {D_e.leadingCoeff⁻¹} ∪
      polyCoeffs D_e' ∪ {D_e'.leadingCoeff⁻¹} ∪
      {N_e.det.leadingCoeff⁻¹, N_e'.det.leadingCoeff⁻¹} ∪
      (Finset.univ.biUnion fun i : Fin m ↦ Finset.univ.biUnion fun j : Fin m ↦
        polyCoeffs (N_e i j) ∪ polyCoeffs (N_e' i j) ∪ polyCoeffs (U i j) ∪ polyCoeffs (V i j))
    let detR : Ω := (M_gen.submatrix rowsR colsR).det
    let detK : Ω := (Matrix.of fun j i : Fin (m * (2 * D_ch + 1) - r_gen) ↦ V_ker j (colsK i)).det
    let S_gen : Finset Ω :=
      {detR, detR⁻¹, detK, detK⁻¹} ∪
      (Finset.univ.biUnion fun j : Fin (m * (2 * D_ch + 1) - r_gen) ↦
        Finset.univ.image fun i : Fin (m * (2 * D_ch + 1)) ↦ V_ker j i)
    let S_all : Finset Ω :=
      S_irr ∪ S_chart ∪ S_chart' ∪ S_can ∪ S_petri ∪ S_Pdef ∪ S_trans ∪ S_gen
    -- Apply Zariski's Lemma to get a `k`-algebra specialization `σ : A →ₐ[k] k`
    let A_alg : Subalgebra k Ω := Algebra.adjoin k (S_all : Set Ω)
    let A : Subring Ω := A_alg.toSubring
    obtain ⟨σ_alg⟩ := exists_algHom_of_fg_subalgebra (k := k) S_all
    let σ : A →+* k := σ_alg.toRingHom
    have hS_all : ∀ c ∈ S_all, c ∈ A := fun c hc ↦ Algebra.subset_adjoin hc
    have hunit_σ : ∀ (z : Ω) (hz : z ∈ A) (hz_ne : z ≠ 0) (hzinv : z⁻¹ ∈ A), σ ⟨z, hz⟩ ≠ 0 := by
      intro z hz hz_ne hzinv
      have h1 : σ (⟨z, hz⟩ * ⟨z⁻¹, hzinv⟩) = 1 := by
        have : (⟨z, hz⟩ : A) * ⟨z⁻¹, hzinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hz_ne)
        rw [this, map_one]
      rw [map_mul] at h1
      exact left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    have hpoly_lift : ∀ (p : Polynomial Ω), (∀ c ∈ polyCoeffs p, c ∈ A) →
        ∃ pA : Polynomial A, pA.map A.subtype = p := fun p hp ↦
      exists_poly_lift_subring A p fun n ↦ by
        by_cases hn : n ∈ p.support
        · exact hp _ (Finset.mem_image_of_mem _ hn)
        · rw [Polynomial.notMem_support_iff.mp hn]; exact A.zero_mem
    have hpoly_map_ne : ∀ (p : Polynomial Ω) (pA : Polynomial A),
        pA.map A.subtype = p → p ≠ 0 → p.leadingCoeff ∈ A → p.leadingCoeff⁻¹ ∈ A →
        pA.map σ ≠ 0 := by
      intro p pA hpA hp_ne hlc_A hlcinv_A h0
      have hcoeff := congrArg (fun r : Polynomial k ↦ r.coeff p.natDegree) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hcoeff
      have hval : (pA.coeff p.natDegree : Ω) = p.leadingCoeff := by
        change A.subtype (pA.coeff p.natDegree) = p.coeff p.natDegree
        rw [← Polynomial.coeff_map, hpA]
      have heq : pA.coeff p.natDegree = ⟨p.leadingCoeff, hlc_A⟩ := Subtype.ext hval
      rw [heq] at hcoeff
      exact hunit_σ p.leadingCoeff hlc_A (Polynomial.leadingCoeff_ne_zero.mpr hp_ne) hlcinv_A hcoeff
    -- Lift `P_def` to `PA : (Polynomial A)[X]` and apply irreducibility certificate
    have hP_mem : ∀ i j, (P_def.coeff i).coeff j ∈ A := by
      intro i j
      by_cases hi : i < P_def.natDegree + 1
      · by_cases hj : j ∈ (P_def.coeff i).support
        · exact hS_all _ (by
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
              Finset.mem_image_of_mem _ hj⟩)
        · rw [Polynomial.notMem_support_iff.mp hj]; exact A.zero_mem
      · have h0 : P_def.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, Polynomial.coeff_zero]
        exact A.zero_mem
    let PA : (Polynomial A)[X] :=
      ∑ i ∈ Finset.range (P_def.natDegree + 1),
        Polynomial.C (∑ j ∈ Finset.range ((P_def.coeff i).natDegree + 1),
          Polynomial.C (⟨(P_def.coeff i).coeff j, hP_mem i j⟩ : A) * Polynomial.X ^ j) *
        Polynomial.X ^ i
    have hPA_map_Ω : PA.map (Polynomial.mapRingHom A.subtype) = P_def := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro i
      rw [Polynomial.coeff_map]
      have hcoeff_sum_PA : ∀ (s : Finset ℕ) (f : ℕ → (Polynomial A)[X]),
          (∑ l ∈ s, f l).coeff i = ∑ l ∈ s, (f l).coeff i :=
        fun s f ↦ map_sum (Polynomial.lcoeff (Polynomial A) i) f s
      dsimp only [PA]
      rw [hcoeff_sum_PA]
      by_cases hi : i < P_def.natDegree + 1
      · rw [Finset.sum_eq_single i]
        · rw [Polynomial.coeff_C_mul_X_pow]
          simp only [ite_true]
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro j
          rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
          have hcoeff_sum_A : ∀ (s : Finset ℕ) (f : ℕ → Polynomial A),
              (∑ l ∈ s, f l).coeff j = ∑ l ∈ s, (f l).coeff j :=
            fun s f ↦ map_sum (Polynomial.lcoeff A j) f s
          rw [hcoeff_sum_A, map_sum]
          by_cases hj : j < (P_def.coeff i).natDegree + 1
          · rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hne
              rw [Polynomial.coeff_C_mul_X_pow]; simp only [hne.symm, ite_false, map_zero]
            · intro h; exact absurd (Finset.mem_range.mpr hj) h
          · rw [Finset.sum_eq_zero fun l hl ↦ by
              have hne : j ≠ l := by have := Finset.mem_range.mp hl; omega
              rw [Polynomial.coeff_C_mul_X_pow]; simp only [hne, ite_false, map_zero],
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        · intro l _ hne
          rw [Polynomial.coeff_C_mul_X_pow]; simp only [hne.symm, ite_false]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [Finset.sum_eq_zero fun l hl ↦ by
          have hne : i ≠ l := by have := Finset.mem_range.mp hl; omega
          rw [Polynomial.coeff_C_mul_X_pow]; simp only [hne, ite_false], map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hPA_monic : PA.Monic := by
      have hdeg_PA : PA.natDegree = P_def.natDegree := by
        rw [← hPA_map_Ω, Polynomial.natDegree_map_eq_of_injective
          (Polynomial.map_injective A.subtype Subtype.val_injective)]
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_PA]
      apply Polynomial.map_injective A.subtype Subtype.val_injective
      change Polynomial.mapRingHom A.subtype (PA.coeff P_def.natDegree) = _
      rw [← Polynomial.coeff_map, hPA_map_Ω, Polynomial.map_one]
      exact hP_monic
    have hPA_deg : PA.natDegree = m := by
      have hdeg_PA : PA.natDegree = P_def.natDegree := by
        rw [← hPA_map_Ω, Polynomial.natDegree_map_eq_of_injective
          (Polynomial.map_injective A.subtype Subtype.val_injective)]
      exact hdeg_PA.trans hP_deg
    have hS_irr : ∀ c ∈ S_irr, c ∈ A := fun c hc ↦
      hS_all c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hc)))))))
    obtain ⟨_, hPk_deg0, hPk_irr⟩ := hIrr_spec hS_irr hP_mem σ
    have hPk_deg : (PA.map (Polynomial.mapRingHom σ)).natDegree = m := hPk_deg0.trans hP_deg
    -- Build the specialized function field `F_k / k`
    obtain ⟨F_k, _, _, x_k, y_k, hFk, hxk_tr, hxk0, hxk_inv_tr, hfin_xk, hfin_xkinv,
      hPA_eval_k, hyk_li, _⟩ := build_specialized_functionField σ PA hPk_deg hPk_irr
    have hex_k : IsIntegrallyClosedIn k F_k := isIntegrallyClosedIn_of_isAlgClosed
    -- Lift `D_e, D_e', N_e, N_e', U, V` to `A[X]`
    have htrans_in : ∀ c ∈ S_trans, c ∈ A := fun c hc ↦
      hS_all c (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
    obtain ⟨DeA, hDeA⟩ := hpoly_lift D_e (fun c hc ↦ htrans_in c
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hc))))))
    obtain ⟨De'A, hDe'A⟩ := hpoly_lift D_e' (fun c hc ↦ htrans_in c
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hc)))))
    choose NeA hNeA using fun i j : Fin m ↦
      hpoly_lift (N_e i j) (fun c hc ↦ htrans_in c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j,
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hc))⟩⟩)))
    choose Ne'A hNe'A using fun i j : Fin m ↦
      hpoly_lift (N_e' i j) (fun c hc ↦ htrans_in c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j,
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc))⟩⟩)))
    choose UA hUA using fun i j : Fin m ↦
      hpoly_lift (U i j) (fun c hc ↦ htrans_in c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, Finset.mem_union_left _ (Finset.mem_union_right _ hc)⟩⟩)))
    choose VA hVA using fun j i : Fin m ↦
      hpoly_lift (V j i) (fun c hc ↦ htrans_in c (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hc⟩⟩)))
    let NeA_mat : Matrix (Fin m) (Fin m) (Polynomial A) := Matrix.of NeA
    let Ne'A_mat : Matrix (Fin m) (Fin m) (Polynomial A) := Matrix.of Ne'A
    have hNeA_det : NeA_mat.det.map A.subtype = N_e.det := by
      change (Polynomial.mapRingHom A.subtype) NeA_mat.det = N_e.det
      rw [RingHom.map_det]
      congr 1; apply Matrix.ext; intro i j; exact hNeA i j
    have hNe'A_det : Ne'A_mat.det.map A.subtype = N_e'.det := by
      change (Polynomial.mapRingHom A.subtype) Ne'A_mat.det = N_e'.det
      rw [RingHom.map_det]
      congr 1; apply Matrix.ext; intro i j; exact hNe'A i j
    have hDe_k_ne : DeA.map σ ≠ 0 := hpoly_map_ne D_e DeA hDeA hDe_ne
      (htrans_in _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr
            (Polynomial.leadingCoeff_ne_zero.mpr hDe_ne)))))))))
      (htrans_in _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))))
    have hDe'_k_ne : De'A.map σ ≠ 0 := hpoly_map_ne D_e' De'A hDe'A hDe'_ne
      (htrans_in _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr
            (Polynomial.leadingCoeff_ne_zero.mpr hDe'_ne))))))))
      (htrans_in _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_singleton_self _)))))
    have hNe_det_k_ne : NeA_mat.det.map σ ≠ 0 :=
      hpoly_map_ne N_e.det NeA_mat.det hNeA_det hNe_det_ne
        (by
          have h1 : (NeA_mat.det.coeff N_e.det.natDegree : Ω) = N_e.det.leadingCoeff := by
            change A.subtype (NeA_mat.det.coeff N_e.det.natDegree) =
              N_e.det.coeff N_e.det.natDegree
            rw [← Polynomial.coeff_map, hNeA_det]
          rw [← h1]; exact (NeA_mat.det.coeff N_e.det.natDegree).2)
        (htrans_in _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_self _ _))))
    have hNe'_det_k_ne : Ne'A_mat.det.map σ ≠ 0 :=
      hpoly_map_ne N_e'.det Ne'A_mat.det hNe'A_det hNe'_det_ne
        (by
          have h1 : (Ne'A_mat.det.coeff N_e'.det.natDegree : Ω) = N_e'.det.leadingCoeff := by
            change A.subtype (Ne'A_mat.det.coeff N_e'.det.natDegree) =
              N_e'.det.coeff N_e'.det.natDegree
            rw [← Polynomial.coeff_map, hNe'A_det]
          rw [← h1]; exact (Ne'A_mat.det.coeff N_e'.det.natDegree).2)
        (htrans_in _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    -- Build the ring specialization homomorphism `Φ : S_A →+* F_k`
    let Δ : Polynomial A := Polynomial.X * DeA * De'A
    have hΔ_k_ne : Δ.map σ ≠ 0 := by
      dsimp only [Δ]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X]
      exact mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hDe_k_ne) hDe'_k_ne
    have hPA_eval_Ω : Polynomial.eval₂
        (Polynomial.eval₂RingHom ((algebraMap Ω F).comp A.subtype) x) y PA = 0 := by
      have hcomp : Polynomial.eval₂RingHom ((algebraMap Ω F).comp A.subtype) x =
          (Polynomial.aeval x).toRingHom.comp (Polynomial.mapRingHom A.subtype) := by
        ext <;> simp
      rw [hcomp, ← Polynomial.eval₂_map, hPA_map_Ω]
      exact hP_eval
    obtain ⟨S_A, Φ, hΦ_A, ⟨hx_mem, hΦx⟩, ⟨hy_mem, hΦy⟩, ⟨hΔ_inv_mem, hΦ_Δ_inv⟩⟩ :=
      exists_specRingHom_of_monic σ hx_tr hxk_tr PA hPA_monic hPA_deg hPA_eval_Ω hPA_eval_k hy_li
        Δ hΔ_k_ne
    -- Derive `x⁻¹ ∈ S_A`, `De(x)⁻¹ ∈ S_A`, `De'(x)⁻¹ ∈ S_A` from `Δ(x)⁻¹ ∈ S_A`
    obtain ⟨hDe_mem, hΦDe⟩ := specRingHom_aeval_mem Φ hΦ_A hx_mem hΦx DeA
    obtain ⟨hDe'_mem, hΦDe'⟩ := specRingHom_aeval_mem Φ hΦ_A hx_mem hΦx De'A
    have hDe_x_ne : Polynomial.aeval x (DeA.map A.subtype) ≠ 0 :=
      fun h0 ↦ hx_tr ⟨D_e, hDe_ne, hDeA ▸ h0⟩
    have hDe'_x_ne : Polynomial.aeval x (De'A.map A.subtype) ≠ 0 :=
      fun h0 ↦ hx_tr ⟨D_e', hDe'_ne, hDe'A ▸ h0⟩
    have hDe_xk_ne : Polynomial.aeval x_k (DeA.map σ) ≠ 0 :=
      fun h0 ↦ hxk_tr ⟨DeA.map σ, hDe_k_ne, h0⟩
    have hDe'_xk_ne : Polynomial.aeval x_k (De'A.map σ) ≠ 0 :=
      fun h0 ↦ hxk_tr ⟨De'A.map σ, hDe'_k_ne, h0⟩
    have hΔ_val_Ω : Polynomial.aeval x (Δ.map A.subtype) =
        x * Polynomial.aeval x (DeA.map A.subtype) * Polynomial.aeval x (De'A.map A.subtype) := by
      dsimp only [Δ]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, map_mul, map_mul,
        Polynomial.aeval_X]
    have hΔ_val_k : Polynomial.aeval x_k (Δ.map σ) =
        x_k * Polynomial.aeval x_k (DeA.map σ) * Polynomial.aeval x_k (De'A.map σ) := by
      dsimp only [Δ]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, map_mul, map_mul,
        Polynomial.aeval_X]
    have hxinv_mem : x⁻¹ ∈ S_A := by
      have hrew : x⁻¹ = (Polynomial.aeval x (DeA.map A.subtype) *
          Polynomial.aeval x (De'A.map A.subtype)) * (Polynomial.aeval x (Δ.map A.subtype))⁻¹ := by
        rw [hΔ_val_Ω]; field_simp [hx0, hDe_x_ne, hDe'_x_ne]
      rw [hrew]; exact S_A.mul_mem (S_A.mul_mem hDe_mem hDe'_mem) hΔ_inv_mem
    have hΦxinv : Φ ⟨x⁻¹, hxinv_mem⟩ = x_k⁻¹ := by
      have hrew : (⟨x⁻¹, hxinv_mem⟩ : S_A) =
          (⟨_, hDe_mem⟩ * ⟨_, hDe'_mem⟩) * ⟨_, hΔ_inv_mem⟩ := Subtype.ext (by
        change x⁻¹ = (Polynomial.aeval x (DeA.map A.subtype) *
          Polynomial.aeval x (De'A.map A.subtype)) * (Polynomial.aeval x (Δ.map A.subtype))⁻¹
        rw [hΔ_val_Ω]; field_simp [hx0, hDe_x_ne, hDe'_x_ne])
      rw [hrew, map_mul, map_mul, hΦDe, hΦDe', hΦ_Δ_inv, hΔ_val_k]
      field_simp [hxk0, hDe_xk_ne, hDe'_xk_ne]
    have hDe_inv_mem : (Polynomial.aeval x (DeA.map A.subtype))⁻¹ ∈ S_A := by
      have hrew : (Polynomial.aeval x (DeA.map A.subtype))⁻¹ =
          (x * Polynomial.aeval x (De'A.map A.subtype)) *
            (Polynomial.aeval x (Δ.map A.subtype))⁻¹ := by
        rw [hΔ_val_Ω]; field_simp [hx0, hDe_x_ne, hDe'_x_ne]
      rw [hrew]; exact S_A.mul_mem (S_A.mul_mem hx_mem hDe'_mem) hΔ_inv_mem
    have hΦDe_inv : Φ ⟨(Polynomial.aeval x (DeA.map A.subtype))⁻¹, hDe_inv_mem⟩ =
        (Polynomial.aeval x_k (DeA.map σ))⁻¹ := by
      have hrew : (⟨(Polynomial.aeval x (DeA.map A.subtype))⁻¹, hDe_inv_mem⟩ : S_A) =
          (⟨x, hx_mem⟩ * ⟨_, hDe'_mem⟩) * ⟨_, hΔ_inv_mem⟩ := Subtype.ext (by
        change (Polynomial.aeval x (DeA.map A.subtype))⁻¹ =
          (x * Polynomial.aeval x (De'A.map A.subtype)) * (Polynomial.aeval x (Δ.map A.subtype))⁻¹
        rw [hΔ_val_Ω]; field_simp [hx0, hDe_x_ne, hDe'_x_ne])
      rw [hrew, map_mul, map_mul, hΦx, hΦDe', hΦ_Δ_inv, hΔ_val_k]
      field_simp [hxk0, hDe_xk_ne, hDe'_xk_ne]
    have hDe'_inv_mem : (Polynomial.aeval x (De'A.map A.subtype))⁻¹ ∈ S_A := by
      have hrew : (Polynomial.aeval x (De'A.map A.subtype))⁻¹ =
          (x * Polynomial.aeval x (DeA.map A.subtype)) *
            (Polynomial.aeval x (Δ.map A.subtype))⁻¹ := by
        rw [hΔ_val_Ω]; field_simp [hx0, hDe_x_ne, hDe'_x_ne]
      rw [hrew]; exact S_A.mul_mem (S_A.mul_mem hx_mem hDe_mem) hΔ_inv_mem
    have hΦDe'_inv : Φ ⟨(Polynomial.aeval x (De'A.map A.subtype))⁻¹, hDe'_inv_mem⟩ =
        (Polynomial.aeval x_k (De'A.map σ))⁻¹ := by
      have hrew : (⟨(Polynomial.aeval x (De'A.map A.subtype))⁻¹, hDe'_inv_mem⟩ : S_A) =
          (⟨x, hx_mem⟩ * ⟨_, hDe_mem⟩) * ⟨_, hΔ_inv_mem⟩ := Subtype.ext (by
        change (Polynomial.aeval x (De'A.map A.subtype))⁻¹ =
          (x * Polynomial.aeval x (DeA.map A.subtype)) * (Polynomial.aeval x (Δ.map A.subtype))⁻¹
        rw [hΔ_val_Ω]; field_simp [hx0, hDe_x_ne, hDe'_x_ne])
      rw [hrew, map_mul, map_mul, hΦx, hΦDe, hΦ_Δ_inv, hΔ_val_k]
      field_simp [hxk0, hDe_xk_ne, hDe'_xk_ne]
    -- Show `e i ∈ S_A`, `e' i ∈ S_A`, and both span `F_k`
    have _ : FiniteDimensional k⟮x_k⟯ F_k := hFk.finiteDimensional_adjoin hxk_tr
    obtain ⟨he_mem, he_span_k⟩ := spec_basis_mem_and_span σ Φ hΦ_A hxk_tr hx_mem hΦx hy_mem hΦy
      hyk_li hfin_xk (fun i ↦ (e i : F)) DeA NeA_mat hDe_inv_mem hΦDe_inv hDe_k_ne hNe_det_k_ne
      (fun i ↦ by rw [hDeA]; simp_rw [NeA_mat, Matrix.of_apply, hNeA]; exact hNe_eq i)
    obtain ⟨he'_mem, he'_span_k_x⟩ := spec_basis_mem_and_span σ Φ hΦ_A hxk_tr hx_mem hΦx hy_mem hΦy
      hyk_li hfin_xk (fun i ↦ (e' i : F)) De'A Ne'A_mat hDe'_inv_mem hΦDe'_inv hDe'_k_ne
      hNe'_det_k_ne
      (fun i ↦ by rw [hDe'A]; simp_rw [Ne'A_mat, Matrix.of_apply, hNe'A]; exact hNe'_eq i)
    have he'_span_k :
        Submodule.span k⟮x_k⁻¹⟯ (Set.range fun i : Fin m ↦ Φ ⟨(e' i : F), he'_mem i⟩) = ⊤ := by
      have hadj : k⟮x_k⁻¹⟯ = k⟮x_k⟯ := adjoin_inv_eq_adjoin x_k
      rw [eq_top_iff]; intro z hz_top; clear hz_top
      have hz : z ∈ Submodule.span k⟮x_k⟯ (Set.range fun i : Fin m ↦ Φ ⟨(e' i : F), he'_mem i⟩) :=
        he'_span_k_x.symm ▸ Submodule.mem_top
      induction hz using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact zero_mem _
      | add _ _ _ _ ih₁ ih₂ => exact add_mem ih₁ ih₂
      | smul a y _ ih =>
        exact Submodule.smul_mem _ (⟨(a : F_k), hadj.symm ▸ a.2⟩ : k⟮x_k⁻¹⟯) ih
    -- Equip `R_k` and `Rinf_k` with `Polynomial k`-algebra structures and specialize BOTH charts
    let R_k : Subalgebra k F_k := holomorphyRing {Q : Place k F_k | x_k ∈ Q.integers}
    let Rinf_k : Subalgebra k F_k := holomorphyRing {Q : Place k F_k | x_k⁻¹ ∈ Q.integers}
    have hxk_in_Rk : x_k ∈ R_k := by rw [mem_holomorphyRing_iff]; intro Q hQ; exact hQ
    have hxkinv_in_Rinfk : x_k⁻¹ ∈ Rinf_k := by rw [mem_holomorphyRing_iff]; intro Q hQ; exact hQ
    let _ : Algebra (Polynomial k) R_k :=
      (Polynomial.aeval (⟨x_k, hxk_in_Rk⟩ : R_k)).toRingHom.toAlgebra
    have _ : IsScalarTower k (Polynomial k) R_k :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by
        change algebraMap k R_k c = Polynomial.aeval (⟨x_k, hxk_in_Rk⟩ : R_k) (Polynomial.C c)
        rw [Polynomial.aeval_C]
    have hXRk : ∀ (p : Polynomial k) (r : R_k),
        ((p • r : R_k) : F_k) = Polynomial.aeval x_k p * (r : F_k) := by
      intro p r
      change (((Polynomial.aeval (⟨x_k, hxk_in_Rk⟩ : R_k) p) * r : R_k) : F_k) = _
      rw [Subalgebra.coe_mul]
      have haev : ((Polynomial.aeval (⟨x_k, hxk_in_Rk⟩ : R_k) p : R_k) : F_k) =
          Polynomial.aeval x_k p := by
        change R_k.val (Polynomial.aeval (⟨x_k, hxk_in_Rk⟩ : R_k) p) = _
        rw [← Polynomial.aeval_algHom_apply]; rfl
      rw [haev]
    let _ : Algebra (Polynomial k) Rinf_k :=
      (Polynomial.aeval (⟨x_k⁻¹, hxkinv_in_Rinfk⟩ : Rinf_k)).toRingHom.toAlgebra
    have _ : IsScalarTower k (Polynomial k) Rinf_k :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by
        change algebraMap k Rinf_k c =
          Polynomial.aeval (⟨x_k⁻¹, hxkinv_in_Rinfk⟩ : Rinf_k) (Polynomial.C c)
        rw [Polynomial.aeval_C]
    have hXRinfk : ∀ (p : Polynomial k) (r : Rinf_k),
        ((p • r : Rinf_k) : F_k) = Polynomial.aeval x_k⁻¹ p * (r : F_k) := by
      intro p r
      change (((Polynomial.aeval (⟨x_k⁻¹, hxkinv_in_Rinfk⟩ : Rinf_k) p) * r : Rinf_k) : F_k) = _
      rw [Subalgebra.coe_mul]
      have haev : ((Polynomial.aeval (⟨x_k⁻¹, hxkinv_in_Rinfk⟩ : Rinf_k) p : Rinf_k) : F_k) =
          Polynomial.aeval x_k⁻¹ p := by
        change Rinf_k.val (Polynomial.aeval (⟨x_k⁻¹, hxkinv_in_Rinfk⟩ : Rinf_k) p) = _
        rw [← Polynomial.aeval_algHom_apply]; rfl
      rw [haev]
    have hS_chart : ∀ c ∈ S_chart, c ∈ A := fun c hc ↦
      hS_all c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hc)))))))
    have hS_chart' : ∀ c ∈ S_chart', c ∈ A := fun c hc ↦
      hS_all c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc))))))
    obtain ⟨e_k, hek_val, hunram_k⟩ :=
      hChart_spec hFk hS_chart σ Φ hΦ_A hxk_tr hfin_xk hx_mem hΦx he_mem he_span_k hXRk
    obtain ⟨e'_k, he'k_val, _⟩ :=
      hChart'_spec hFk hS_chart' σ Φ hΦ_A hxk_inv_tr hfin_xkinv hxinv_mem hΦxinv he'_mem he'_span_k
        hXRinfk
    -- Prove `genus k F_k = g` via `TwoChartGenus` + `matrix_kernel_finrank_eq_of_spec`
    let Uk : Fin m → Fin m → Polynomial k := fun i j ↦ (UA i j).map σ
    let Vk : Fin m → Fin m → Polynomial k := fun j i ↦ (VA j i).map σ
    have hUk_deg : ∀ i j : Fin m, (Uk i j).natDegree ≤ 2 * D_ch := fun i j ↦ by
      have hdegA : (UA i j).natDegree = (U i j).natDegree := by
        rw [← hUA i j, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
      exact le_trans Polynomial.natDegree_map_le (hdegA.symm ▸ hU_deg i j)
    have hVk_deg : ∀ j i : Fin m, (Vk j i).natDegree ≤ 2 * D_ch := fun j i ↦ by
      have hdegA : (VA j i).natDegree = (V j i).natDegree := by
        rw [← hVA j i, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
      exact le_trans Polynomial.natDegree_map_le (hdegA.symm ▸ hV_deg j i)
    have hUk_eq : ∀ i : Fin m, x_k ^ D_ch * (e_k i : F_k) =
        ∑ j : Fin m, Polynomial.aeval x_k (Uk i j) * (e'_k j : F_k) := by
      intro i
      choose hUm hΦU using fun j : Fin m ↦ specRingHom_aeval_mem Φ hΦ_A hx_mem hΦx (UA i j)
      conv_lhs => rw [hek_val i, ← hΦx, ← map_pow Φ, ← map_mul Φ]
      have hsub : (⟨x, hx_mem⟩ ^ D_ch * ⟨(e i : F), he_mem i⟩ : S_A) =
          ∑ j : Fin m, ⟨Polynomial.aeval x ((UA i j).map A.subtype), hUm j⟩ *
            ⟨(e' j : F), he'_mem j⟩ := by
        apply Subtype.ext
        change x ^ D_ch * (e i : F) = S_A.subtype _
        rw [map_sum]
        simp only [map_mul, Subring.coe_subtype, hUA]
        exact hU_eq i
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, hΦU j, he'k_val j]
    have hVk_eq : ∀ j : Fin m, x_k ^ D_ch * (e'_k j : F_k) =
        ∑ i : Fin m, Polynomial.aeval x_k (Vk j i) * (e_k i : F_k) := by
      intro j
      choose hVm hΦV using fun i : Fin m ↦ specRingHom_aeval_mem Φ hΦ_A hx_mem hΦx (VA j i)
      conv_lhs => rw [he'k_val j, ← hΦx, ← map_pow Φ, ← map_mul Φ]
      have hsub : (⟨x, hx_mem⟩ ^ D_ch * ⟨(e' j : F), he'_mem j⟩ : S_A) =
          ∑ i : Fin m, ⟨Polynomial.aeval x ((VA j i).map A.subtype), hVm i⟩ *
            ⟨(e i : F), he_mem i⟩ := by
        apply Subtype.ext
        change x ^ D_ch * (e' j : F) = S_A.subtype _
        rw [map_sum]
        simp only [map_mul, Subring.coe_subtype, hVA]
        exact hV_eq j
      rw [hsub, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hΦV i, hek_val i]
    obtain ⟨_, hgenus_k⟩ := genus_eq_of_twoChart_transition hFk hex_k hxk_tr hxk0 hm1 rfl rfl hXRk
      hXRinfk e_k e'_k Uk Vk hUk_deg hVk_deg hUk_eq hVk_eq
    have hgen_in : ∀ c ∈ S_gen, c ∈ A := fun c hc ↦ hS_all c (Finset.mem_union_right _ hc)
    let M_genA : Matrix (Fin (m * (2 * D_ch))) (Fin (m * (2 * D_ch + 1))) A :=
      (twoChartGenusMatrix m D_ch UA).submatrix eRow eCol
    have hMgen_Ω : M_genA.map A.subtype = M_gen := by
      ext row col
      simp only [Matrix.map_apply, Matrix.submatrix_apply, M_genA, M_gen, twoChartGenusMatrix_apply]
      change A.subtype ((UA _ _).coeff _) = (U _ _).coeff _
      rw [← Polynomial.coeff_map, hUA]
    have hMgen_k : M_genA.map σ = (twoChartGenusMatrix m D_ch Uk).submatrix eRow eCol := by
      ext row col
      simp only [Matrix.map_apply, Matrix.submatrix_apply, M_genA, Uk, twoChartGenusMatrix_apply]
      exact (Polynomial.coeff_map σ _).symm
    let V_kerA : Fin (m * (2 * D_ch + 1) - r_gen) → Fin (m * (2 * D_ch + 1)) → A := fun j i ↦
      ⟨V_ker j i, hgen_in _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))⟩
    have hVkerA : ∀ j, M_genA.mulVec (V_kerA j) = 0 := fun j ↦ by
      ext row
      change A.subtype (∑ i, M_genA row i * V_kerA j i) = 0
      rw [map_sum]
      have h0 : ∑ i, M_gen row i * V_ker j i = 0 := congrFun (hVker j) row
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      have h1 : A.subtype (M_genA row i) = M_gen row i := by
        have := congrFun (congrFun hMgen_Ω row) i
        simpa [Matrix.map_apply] using this
      rw [h1]; rfl
    have hdetR_σ : σ (M_genA.submatrix rowsR colsR).det ≠ 0 := by
      have hdet_eq : ((M_genA.submatrix rowsR colsR).det : Ω) = detR := by
        change A.subtype (M_genA.submatrix rowsR colsR).det = detR
        rw [RingHom.map_det]
        congr 1; ext a b
        have := congrFun (congrFun hMgen_Ω (rowsR a)) (colsR b)
        simpa [Matrix.map_apply] using this
      have hdetR_A : detR ∈ A := hgen_in _ (by simp [S_gen])
      have hdetRinv_A : detR⁻¹ ∈ A := hgen_in _ (by simp [S_gen])
      have hEq : (M_genA.submatrix rowsR colsR).det = ⟨detR, hdetR_A⟩ := Subtype.ext hdet_eq
      rw [hEq]
      exact hunit_σ detR hdetR_A hdetR_ne hdetRinv_A
    have hdetK_σ : σ (Matrix.of fun j i ↦ V_kerA j (colsK i)).det ≠ 0 := by
      have hdet_eq : ((Matrix.of fun j i ↦ V_kerA j (colsK i)).det : Ω) = detK := by
        change A.subtype (Matrix.of fun j i ↦ V_kerA j (colsK i)).det = detK
        rw [RingHom.map_det]; rfl
      have hdetK_A : detK ∈ A := hgen_in _ (by simp [S_gen])
      have hdetKinv_A : detK⁻¹ ∈ A := hgen_in _ (by simp [S_gen])
      have hEq : (Matrix.of fun j i ↦ V_kerA j (colsK i)).det = ⟨detK, hdetK_A⟩ :=
        Subtype.ext hdet_eq
      rw [hEq]
      exact hunit_σ detK hdetK_A hdetK_ne hdetKinv_A
    have hker_dim_k : Module.finrank k (LinearMap.ker (twoChartGenusMatrix m D_ch Uk).mulVecLin) =
        m * (2 * D_ch + 1) - r_gen := by
      rw [← finrank_ker_submatrix_equiv eRow eCol, ← hMgen_k]
      exact matrix_kernel_finrank_eq_of_spec σ hr_le M_genA rowsR colsR hdetR_σ V_kerA hVkerA
        colsK hdetK_σ
    have hg_k : genus k F_k = g := by
      rw [hgenus_k, hker_dim_k, ← hker_dim_Ω, ← hgenus_Ω, hg_Ω]
    -- Transfer canonical divisor `K_k`, basis `ω_k`, and Petri tensor `σ ∘ T`
    have hS_can : ∀ c ∈ S_can, c ∈ A := fun c hc ↦
      hS_all c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hc)))))
    have hS_petri : ∀ c ∈ S_petri, c ∈ A := fun c hc ↦
      hS_all c (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hc))))
    obtain ⟨K_k, hK_k, ω_k, hT_k⟩ := hCan_spec hFk hg_k hS_can (hS_chart c₀ hc₀_in)
      (fun r ↦ hS_chart (a r) (ha_in r)) σ Φ hΦ_A hxk_tr hxk0 hx_mem hΦx hxinv_mem hΦxinv
      he_mem he'_mem hXRk hXRinfk e_k hek_val e'_k he'k_val hunram_k
    have hno_k := hPetri_spec hS_petri (fun a b idx ↦ hS_can _ (hT_in a b idx)) σ
    have hPetri_Kk : ∀ D : Divisor k F_k, Function.Injective (Divisor.petriMap D K_k) :=
      (petri_forall_iff_tensor_coords hFk hex_k hK_k ω_k
        (fun a b idx ↦ σ ⟨T a b idx, hS_can _ (hT_in a b idx)⟩) hT_k).mpr hno_k
    refine ⟨F_k, inferInstance, inferInstance, hFk, hg_k, ?_⟩
    intro K hK D
    have hlin : (Place.orderSystem hFk).LinearlyEquivalent K_k K :=
      hK_k.linearlyEquivalent hFk hex_k (hg_k ▸ hK)
    exact (injective_petriMap_of_linearlyEquivalent_right hFk D hlin).mp (hPetri_Kk D)

end GiesekerPetriDescent

end AlgebraicGeometry
