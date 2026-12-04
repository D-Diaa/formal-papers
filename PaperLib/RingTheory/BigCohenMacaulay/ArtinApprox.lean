module

public import PaperLib.RingTheory.BigCohenMacaulay.ArtinDiv
public import PaperLib.RingTheory.BigCohenMacaulay.ArtinJacobian

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Artin Approximation for Algebraic Power Series

This file proves the Artin approximation theorem for `AlgPowSer k d` when `CharZero k`:
any formal power series solution `y : Fin n → MvPowerSeries (Fin d) k` to a finite system of
polynomial equations `F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k)` can be
approximated arbitrarily closely in the `maximalIdeal`-adic topology by an algebraic power series
solution `a : Fin n → AlgPowSer k d`.

The proof proceeds by induction on the dimension `d`:
* After Jacobian reduction (`ArtinJacobian`), Weierstrass preparation/division in
  `MvPowerSeries (Fin (d + 1)) k` after a generic coordinate shear (`shearPS`) reduces the
  system to `d`-variable equations via polynomial remaindering modulo `Q^2` and `Q` (`ArtinDiv`),
  and quantitative Cramer–Bourbaki multivariable Hensel lifting lifts the approximated solution
  to an exact algebraic power series solution.
-/

public section

namespace BigCohenMacaulay

open MvPowerSeries IsLocalRing
open scoped nonZeroDivisors Polynomial PowerSeries

section ShearTransport

variable (k : Type*) [Field k] (d : ℕ)

/-- Coordinate shear `k`-algebra endomorphism on `(d + 1)`-variable polynomials. -/
@[expose]
noncomputable def shearPolyAlg (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
    (fun i ↦ MvPolynomial.X i.succ + MvPolynomial.C (c i) * MvPolynomial.X 0))

/-- Coordinate shear `k`-algebra automorphism on `(d + 1)`-variable polynomials matching
`shearPS` and `algShear`. -/
@[expose]
noncomputable def shearPolyHom (c : Fin d → k) :
    MvPolynomial (Fin (d + 1)) k ≃ₐ[k] MvPolynomial (Fin (d + 1)) k :=
  AlgEquiv.ofAlgHom (shearPolyAlg k d c) (shearPolyAlg k d (-c))
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPolyAlg]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPolyAlg,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)
    (MvPolynomial.algHom_ext fun j ↦ by
      cases j using Fin.cases with
      | zero => simp [shearPolyAlg]
      | succ i =>
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, shearPolyAlg,
          MvPolynomial.aeval_X, Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, Pi.neg_apply, map_neg, Fin.cases_zero]
        ring)

@[simp]
theorem shearPolyHom_symm (c : Fin d → k) :
    (shearPolyHom k d c).symm = shearPolyHom k d (-c) :=
  AlgEquiv.ext fun _ ↦ rfl

private lemma coe_algShear_symm (c : Fin d → k) (f : AlgPowSer k (d + 1)) :
    (((algShear k d c).symm f : AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (shearPS k d c).symm (f : MvPowerSeries (Fin (d + 1)) k) := by
  apply (shearPS k d c).injective
  rw [← coe_algShear, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem shearPS_coe_mvPolynomial (c : Fin d → k) (p : MvPolynomial (Fin (d + 1)) k) :
    shearPS k d c (p : MvPowerSeries (Fin (d + 1)) k) =
      ((shearPolyHom k d c p : MvPolynomial (Fin (d + 1)) k) :
        MvPowerSeries (Fin (d + 1)) k) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, (shearPolyHom k d c).commutes, MvPolynomial.algebraMap_eq]
    simp only [MvPolynomial.coe_C]
    change (shearPS k d c) (algebraMap k (MvPowerSeries (Fin (d + 1)) k) a) =
      algebraMap k (MvPowerSeries (Fin (d + 1)) k) a
    exact (shearPS k d c).commutes a
  | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j hp =>
    simp only [MvPolynomial.coe_mul, map_mul, hp]
    congr 1
    rw [MvPolynomial.coe_X, shearPS_apply, MvPowerSeries.subst_X (hasSubst_shearFamily k d c)]
    have hj : (shearPolyHom k d c (MvPolynomial.X j) : MvPolynomial (Fin (d + 1)) k) =
        shearPolyAlg k d c (MvPolynomial.X j) := rfl
    have hsf : shearFamily k d c j = Fin.cases (MvPowerSeries.X 0)
        (fun i ↦ MvPowerSeries.X i.succ + MvPowerSeries.C (c i) * MvPowerSeries.X 0) j := rfl
    rw [hj, shearPolyAlg, MvPolynomial.aeval_X, hsf]
    cases j using Fin.cases with
    | zero => simp only [Fin.cases_zero, MvPolynomial.coe_X]
    | succ i =>
      simp only [Fin.cases_succ, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_C,
        MvPolynomial.coe_X]

theorem algShear_symm_algebraMap (c : Fin d → k) (p : MvPolynomial (Fin (d + 1)) k) :
    (algShear k d c).symm (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) p) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))
        ((shearPolyHom k d c).symm p) := by
  apply Subtype.ext
  have hcoe : ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) p :
      AlgPowSer k (d + 1)) : MvPowerSeries (Fin (d + 1)) k) =
      (p : MvPowerSeries (Fin (d + 1)) k) := rfl
  rw [coe_algShear_symm, shearPolyHom_symm, shearPS_symm_apply, hcoe, ← shearPS_apply]
  exact shearPS_coe_mvPolynomial k d (-c) p

theorem shearPS_symm_mem_maximalIdeal_pow (c : Fin d → k) (M : ℕ)
    {g : MvPowerSeries (Fin (d + 1)) k}
    (hg : g ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ M) :
    (shearPS k d c).symm g ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ M := by
  have hle : Ideal.map (shearPS k d c).symm.toRingHom
      (maximalIdeal (MvPowerSeries (Fin (d + 1)) k)) ≤
      maximalIdeal (MvPowerSeries (Fin (d + 1)) k) := by
    conv_lhs =>
      rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin (d + 1))]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    change (shearPS k d c).symm (X j) ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
    rw [shearPS_symm_apply, MvPowerSeries.subst_X (hasSubst_shearFamily k d (-c))]
    cases j using Fin.cases with
    | zero =>
      change X 0 ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
      exact MvPowerSeries.X_mem_maximalIdeal k (0 : Fin (d + 1))
    | succ i =>
      change X i.succ + C (-c i) * X 0 ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k)
      exact Ideal.add_mem _ (MvPowerSeries.X_mem_maximalIdeal k i.succ)
        (Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal k (0 : Fin (d + 1))))
  have hpow := Ideal.pow_right_mono hle M
  rw [← Ideal.map_pow] at hpow
  exact hpow (Ideal.mem_map_of_mem _ hg)

theorem eval₂_shearPS {n : ℕ} (c : Fin d → k)
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom (fun j ↦ shearPS k d c (y j))
        (MvPolynomial.map (shearPolyHom k d c).toRingHom p) =
      shearPS k d c (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y p) := by
  rw [MvPolynomial.eval₂_map]
  have hcomp : MvPolynomial.coeToMvPowerSeries.ringHom.comp (shearPolyHom k d c).toRingHom =
      (shearPS k d c).toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply RingHom.ext
    intro r
    exact (shearPS_coe_mvPolynomial k d c r).symm
  rw [hcomp]
  exact (MvPolynomial.hom_eval₂ p MvPolynomial.coeToMvPowerSeries.ringHom
    (shearPS k d c).toRingHom y).symm

theorem eval₂_algShear_symm {n : ℕ} (c : Fin d → k)
    (a' : Fin n → AlgPowSer k (d + 1))
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
        (fun j ↦ (algShear k d c).symm (a' j)) p =
      (algShear k d c).symm
        (MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a'
          (MvPolynomial.map (shearPolyHom k d c).toRingHom p)) := by
  rw [MvPolynomial.eval₂_map]
  have h1 : (algShear k d c).symm.toRingHom.comp
      ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))).comp
        (shearPolyHom k d c).toRingHom) =
      algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) := by
    apply RingHom.ext
    intro r
    change (algShear k d c).symm
      (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))
        ((shearPolyHom k d c) r)) = _
    rw [algShear_symm_algebraMap, AlgEquiv.symm_apply_apply]
  have hhom := MvPolynomial.hom_eval₂ p
    ((algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))).comp
      (shearPolyHom k d c).toRingHom)
    (algShear k d c).symm.toRingHom a'
  rw [h1] at hhom
  exact hhom.symm

end ShearTransport

section ApproxSteps

/-- Unit-Jacobian step (`e = 0`): if `constantCoeff (eval₂ y δ₀) ≠ 0`, square multivariable
Hensel lifting yields an algebraic solution congruent to `y` modulo `𝔪 ^ c`. -/
private lemma approx_step_unit {k : Type*} [Field k] {d m n r : ℕ}
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (s : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hδ_unit : MvPowerSeries.constantCoeff
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) ≠ 0)
    (hs_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y s ≠ 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (c : ℕ) :
    ∃ a : Fin n → AlgPowSer k (d + 1),
      (∀ i : Fin m, MvPolynomial.eval₂
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a (F i) = 0) ∧
      (∀ j : Fin n,
        (a j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
          maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ c) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let valA : A →+* B := A.val.toRingHom
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  obtain ⟨M_s, hs_notMem⟩ := exists_notMem_maximalIdeal_pow_of_ne_zero hs_ne
  let K : ℕ := max (max c M_s) 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hc_le : c ≤ K := le_trans (le_max_left c M_s) (le_max_left _ 1)
  have hMs_le : M_s ≤ K := le_trans (le_max_right c M_s) (le_max_left _ 1)
  let a₀ : Fin n → A := fun j ↦ algHom ((y j).truncTotal K)
  have ha₀_sub : ∀ j : Fin n, (a₀ j : B) - y j ∈ maximalIdeal B ^ K := fun j ↦ by
    have hsub := Submodule.neg_mem _ (sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries (y j) K)
    rw [neg_sub] at hsub
    exact hsub
  let hA : Fin r → MvPolynomial (Fin n) A := fun j ↦ MvPolynomial.map algHom (h j)
  let hR : Fin r → MvPolynomial (Fin r) A := fun j ↦ restrictVarsHom μ a₀ (hA j)
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  have hval_eval : ∀ p : MvPolynomial (Fin n) R₀,
      valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom p)) =
        MvPolynomial.eval₂ coeHom (fun j ↦ (a₀ j : B)) p := by
    intro p
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
      RingHom.id_comp]
    have hhom := MvPolynomial.hom_eval₂ p algHom valA a₀
    rw [show valA.comp algHom = coeHom from rfl] at hhom
    exact hhom
  have hA_tri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (hA j) = 0 := by
    intro j j' hlt
    rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
  have hdet_eq : (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det =
      MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) := by
    rw [det_jacobiMatrixAt_restrictVarsHom μ a₀ hA hA_tri]
    rw [map_prod, MvPolynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_map]
  have hdet_sub : valA (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
      MvPolynomial.eval₂ coeHom y δ₀ ∈ maximalIdeal B ^ K := by
    rw [hdet_eq, hval_eval]
    exact eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha₀_sub δ₀
  have hdet_mem_m : valA (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
      MvPolynomial.eval₂ coeHom y δ₀ ∈ maximalIdeal B :=
    Ideal.pow_le_self hK_pos.ne' hdet_sub
  have hdet_const : MvPowerSeries.constantCoeff
      (valA (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det) ≠ 0 := by
    have hc0 : MvPowerSeries.constantCoeff
        (valA (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det -
          MvPolynomial.eval₂ coeHom y δ₀) = 0 := by
      simpa using MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hdet_mem_m
    rw [map_sub, sub_eq_zero] at hc0
    rw [hc0]
    exact hδ_unit
  have hdet_unit : IsUnit (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det :=
    (isUnit_algPowSer_iff _).mpr hdet_const
  let J : Ideal A := maximalIdeal A ^ K
  have hJ_le : J ≤ maximalIdeal A := Ideal.pow_le_self hK_pos.ne'
  have hh_mem : ∀ k' : Fin r, MvPolynomial.eval (fun j ↦ a₀ (μ j)) (hR k') ∈ J :=
    fun k' ↦ by
      have heq : (fun i : Fin n ↦
          if h' : ∃ j : Fin r, μ j = i then a₀ (μ (Classical.choose h'))
          else a₀ i) = a₀ := by
        funext i
        split_ifs with h'
        · rw [Classical.choose_spec h']
        · rfl
      rw [eval_restrictVarsHom, heq, mem_maximalIdeal_pow_iff_mvPowerSeries]
      change valA (MvPolynomial.eval a₀ (hA k')) ∈ maximalIdeal B ^ K
      rw [hval_eval (h k')]
      have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha₀_sub (h k')
      rwa [hh_zero k', sub_zero] at hdiff
  obtain ⟨_, ⟨b, ⟨hb_sol, hb_mem⟩, _⟩⟩ :=
    TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_le
      (J := J) hJ_le hh_mem hdet_unit
  let a : Fin n → A := fun i ↦
    if h' : ∃ j : Fin r, μ j = i then b (Classical.choose h') else a₀ i
  have ha_sub_a₀ : ∀ i : Fin n, a i - a₀ i ∈ J := fun i ↦ by
    dsimp only [a]
    split_ifs with h'
    · have hj := hb_mem (Classical.choose h')
      rwa [Classical.choose_spec h'] at hj
    · rw [sub_self]; exact J.zero_mem
  have ha_sub_y : ∀ i : Fin n, (a i : B) - y i ∈ maximalIdeal B ^ K := fun i ↦ by
    have h1 : (a i : B) - (a₀ i : B) ∈ maximalIdeal B ^ K :=
      (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub_a₀ i)
    have hsum := Ideal.add_mem _ h1 (ha₀_sub i)
    have hadd : (a i : B) - (a₀ i : B) + ((a₀ i : B) - y i) = (a i : B) - y i := by ring
    rwa [hadd] at hsum
  refine ⟨a, ?_, fun j ↦ Ideal.pow_le_pow_right hc_le (ha_sub_y j)⟩
  have ha_h : ∀ k' : Fin r, MvPolynomial.eval₂ algHom a (h k') = 0 := fun k' ↦ by
    have h1 : MvPolynomial.eval₂ algHom a (h k') = MvPolynomial.eval a (hA k') := by
      simp [hA, MvPolynomial.eval]
    rw [h1, ← eval_restrictVarsHom μ a₀ b (hA k')]
    exact hb_sol k'
  have has_ne : MvPolynomial.eval₂ algHom a s ≠ 0 := by
    intro h0
    have hval0 : MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s = 0 := by
      have h1 := congrArg valA h0
      rw [map_zero] at h1
      have heq : valA (MvPolynomial.eval₂ algHom a s) =
          MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s :=
        MvPolynomial.hom_eval₂ s algHom valA a
      exact heq.symm.trans h1
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha_sub_y s
    rw [hval0, zero_sub, neg_mem_iff] at hdiff
    exact hs_notMem (Ideal.pow_le_pow_right hMs_le hdiff)
  intro i
  have hmul0 : MvPolynomial.eval₂ algHom a (s * F i) = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun p q _ _ hp hq ↦ by simp [hp, hq])
      (fun c' p _ hp ↦ by simp [smul_eq_mul, hp]) (hspan i)
    rintro _ ⟨k', rfl⟩
    exact ha_h k'
  rw [MvPolynomial.eval₂_mul] at hmul0
  exact (mul_eq_zero.mp hmul0).resolve_left has_ne

section DistinguishedPolySetup

/-- Variables for the `(d + 1) → d` Weierstrass reduction: `e` monic polynomial coefficients
`C_l` and `n * (2 * e)` remainder coefficients `Z_{j, t}`. -/
private abbrev RedVar (e n : ℕ) := Fin e ⊕ (Fin n × Fin (2 * e))

/-- Coefficient polynomial ring over `MvPolynomial (Fin d) k` in the reduction variables
`RedVar e n`. -/
private abbrev RedRing (k : Type*) [Field k] (d e n : ℕ) :=
  MvPolynomial (RedVar e n) (MvPolynomial (Fin d) k)

/-- Lifting `(d + 1)`-variable polynomials into `(RedRing k d e n)[X]` via
`MvPolynomial.finSuccEquiv k d`. -/
private noncomputable def liftToRedPoly (k : Type*) [Field k] (d e n : ℕ) :
    MvPolynomial (Fin (d + 1)) k →+* (RedRing k d e n)[X] :=
  (Polynomial.mapRingHom MvPolynomial.C).comp (MvPolynomial.finSuccEquiv k d).toRingHom

/-- Universal monic degree-`e` polynomial `X ^ e + ∑_{l < e} C_l * X ^ l` in
`(RedRing k d e n)[X]`. -/
private noncomputable def redQ (k : Type*) [Field k] (d e n : ℕ) : (RedRing k d e n)[X] :=
  Polynomial.X ^ e +
    ∑ l : Fin e, Polynomial.C (MvPolynomial.X (Sum.inl l : RedVar e n)) * Polynomial.X ^ l.1

private lemma redQ_tail_degree_lt (k : Type*) [Field k] (d e n : ℕ) (_he : 0 < e) :
    (∑ l : Fin e, Polynomial.C (MvPolynomial.X (Sum.inl l : RedVar e n)) *
        Polynomial.X ^ l.1 : (RedRing k d e n)[X]).degree <
      (Polynomial.X ^ e : (RedRing k d e n)[X]).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun l _ ↦ ?_
  exact (Polynomial.degree_C_mul_X_pow_le l.1 _).trans_lt (WithBot.coe_lt_coe.mpr l.isLt)

private lemma redQ_degree (k : Type*) [Field k] (d e n : ℕ) (he : 0 < e) :
    (redQ k d e n).degree = e := by
  rw [redQ, Polynomial.degree_add_eq_left_of_degree_lt (redQ_tail_degree_lt k d e n he),
    Polynomial.degree_X_pow]

private lemma redQ_monic (k : Type*) [Field k] (d e n : ℕ) (he : 0 < e) :
    (redQ k d e n).Monic :=
  (Polynomial.monic_X_pow e).add_of_left (redQ_tail_degree_lt k d e n he)

/-- Universal remainder polynomial `∑_{t < 2 * e} Z_{j, t} * X ^ t` in `(RedRing k d e n)[X]`. -/
private noncomputable def redR (k : Type*) [Field k] (d e n : ℕ) (j : Fin n) :
    (RedRing k d e n)[X] :=
  ∑ t : Fin (2 * e),
    Polynomial.C (MvPolynomial.X (Sum.inr (j, t) : RedVar e n)) * Polynomial.X ^ t.1

/-- Universal polynomial substitution `X_j ↦ Q ^ 2 * q_j + R_j` in `(RedRing k d e n)[X]`. -/
private noncomputable def redSub (k : Type*) [Field k] (d e n : ℕ)
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    (RedRing k d e n)[X] :=
  MvPolynomial.eval₂ (liftToRedPoly k d e n)
    (fun j ↦ redQ k d e n ^ 2 * liftToRedPoly k d e n (q j) + redR k d e n j) p

private lemma map_liftToRedPoly {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (φ : RedRing k d e n →+* A) (r : MvPolynomial (Fin (d + 1)) k) :
    (liftToRedPoly k d e n r).map φ =
      (MvPolynomial.finSuccEquiv k d r).map (φ.comp MvPolynomial.C) := by
  rw [liftToRedPoly, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
  rfl

private lemma map_redQ {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (u : RedVar e n → A) (f : MvPolynomial (Fin d) k →+* A) :
    (redQ k d e n).map (MvPolynomial.eval₂Hom f u) =
      Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (u (Sum.inl l)) * Polynomial.X ^ l.1 := by
  simp only [redQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

private lemma map_redR {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (u : RedVar e n → A) (f : MvPolynomial (Fin d) k →+* A) (j : Fin n) :
    (redR k d e n j).map (MvPolynomial.eval₂Hom f u) =
      ∑ t : Fin (2 * e), Polynomial.C (u (Sum.inr (j, t))) * Polynomial.X ^ t.1 := by
  simp only [redR, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

private lemma map_redSub {k : Type*} [Field k] {d e n : ℕ} {A : Type*} [CommRing A]
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (φ : RedRing k d e n →+* A) :
    (redSub k d e n q p).map φ =
      MvPolynomial.eval₂ ((Polynomial.mapRingHom (φ.comp MvPolynomial.C)).comp
          (MvPolynomial.finSuccEquiv k d).toRingHom)
        (fun j ↦ ((redQ k d e n).map φ) ^ 2 *
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ.comp MvPolynomial.C)) +
          ((redR k d e n j).map φ)) p := by
  rw [redSub, ← Polynomial.coe_mapRingHom,
    MvPolynomial.hom_eval₂ p (liftToRedPoly k d e n) (Polynomial.mapRingHom φ)]
  congr 1
  · apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
    exact map_liftToRedPoly φ r
  · funext j
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow]
    rw [map_liftToRedPoly]

private lemma eval_distinguished_sum {A : Type*} [CommRing A] (e : ℕ) (Q : A[X])
    (hQ_deg : Q.natDegree = e) (hQ_monic : Q.Monic) :
    Q = Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (Q.coeff l.1) * Polynomial.X ^ l.1 := by
  ext m
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  by_cases hm : m < e
  · have hne : m ≠ e := Nat.ne_of_lt hm
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), zero_add,
      Finset.sum_eq_single (⟨m, hm⟩ : Fin e)]
    · simp
    · intro l _ hl
      have hlm : m ≠ l.1 := fun h ↦ hl (Fin.ext h.symm)
      simp [hlm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [not_lt] at hm
    have hsum0 : (∑ l : Fin e, (Polynomial.C (Q.coeff l.1) * Polynomial.X ^ l.1).coeff m) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hlm : m ≠ l.1 := by omega
        simp [hlm]
    rw [hsum0, add_zero]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ← hQ_deg, ← Polynomial.leadingCoeff, hQ_monic.leadingCoeff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.ne_of_gt hgt h).elim)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt)

private lemma eval_lt_sum {A : Type*} [CommRing A] (m : ℕ) (r : A[X]) (hr : r.degree < m) :
    r = ∑ t : Fin m, Polynomial.C (r.coeff t.1) * Polynomial.X ^ t.1 := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < m
  · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin m)]
    · simp
    · intro t _ ht
      have htn : n ≠ t.1 := fun h ↦ ht (Fin.ext h.symm)
      simp [htn]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [not_lt] at hn
    have hzero : r.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt <|
      hr.trans_le (WithBot.coe_le_coe.mpr hn)
    rw [hzero]
    exact (Finset.sum_eq_zero fun t _ ↦ by
      have htn : n ≠ t.1 := by omega
      simp [htn]).symm

private lemma evalX0Alg_eval_redSub {k : Type*} [Field k] {d e n : ℕ}
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (u : RedVar e n → AlgPowSer k d)
    (p : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k)) :
    evalX0Alg k d ((redSub k d e n q p).map
        (MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u)) =
      MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
        (fun j ↦ (evalX0Alg k d ((redQ k d e n).map
            (MvPolynomial.eval₂Hom
              (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u))) ^ 2 *
          algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)) (q j) +
          evalX0Alg k d ((redR k d e n j).map
            (MvPolynomial.eval₂Hom
              (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u))) p := by
  let φ : RedRing k d e n →+* AlgPowSer k d :=
    MvPolynomial.eval₂Hom (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u
  have hcomp : φ.comp MvPolynomial.C =
      algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d) := by
    apply RingHom.ext
    intro c
    simp [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  rw [map_redSub q p φ,
    MvPolynomial.hom_eval₂ p
      ((Polynomial.mapRingHom (φ.comp MvPolynomial.C)).comp
        (MvPolynomial.finSuccEquiv k d).toRingHom)
      (evalX0Alg k d)]
  congr 1
  · apply RingHom.ext
    intro r
    change evalX0Alg k d ((MvPolynomial.finSuccEquiv k d r).map (φ.comp MvPolynomial.C)) = _
    rw [hcomp]
    exact evalX0Alg_map_finSuccEquiv d r
  · funext j
    simp only [map_add, map_mul, map_pow, hcomp, evalX0Alg_map_finSuccEquiv]
    rfl

private lemma mvPowerSeries_isAdicComplete' (k : Type*) [Field k] (d : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) k)) (MvPowerSeries (Fin d) k) := by
  rw [MvPowerSeries.maximalIdeal_eq_span_range_X k (Fin d)]
  infer_instance

end DistinguishedPolySetup

private lemma approx_distinguished_red_ih {k : Type*} [Field k] {d n r e : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (Q_PS : (MvPowerSeries (Fin d) k)[X])
    (u_PS : PowerSeries (MvPowerSeries (Fin d) k))
    (he_pos : 0 < e) (hQ_deg : Q_PS.natDegree = e)
    (hQ_dist : Q_PS.IsDistinguishedAt (maximalIdeal (MvPowerSeries (Fin d) k)))
    (hΔ_eq : MvPowerSeries.finSuccEquiv k d
        (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
          (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) =
      (Q_PS : PowerSeries (MvPowerSeries (Fin d) k)) * u_PS)
    (q : Fin n → MvPolynomial (Fin (d + 1)) k)
    (q_PS : Fin n → PowerSeries (MvPowerSeries (Fin d) k))
    (r_PS : Fin n → (MvPowerSeries (Fin d) k)[X])
    (hy_div : ∀ j : Fin n, MvPowerSeries.finSuccEquiv k d (y j) =
      ((Q_PS ^ 2 : (MvPowerSeries (Fin d) k)[X]) : PowerSeries (MvPowerSeries (Fin d) k)) *
        q_PS j +
      (r_PS j : PowerSeries (MvPowerSeries (Fin d) k)))
    (hr_deg : ∀ j : Fin n, (r_PS j).degree < (2 * e : ℕ))
    (N : ℕ) :
    ∃ u_alg : RedVar e n → AlgPowSer k d,
      let φ_alg := MvPolynomial.eval₂Hom
        (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) u_alg
      (∀ v : RedVar e n, (u_alg v : MvPowerSeries (Fin d) k) -
          Sum.elim (fun l ↦ Q_PS.coeff l.1) (fun p ↦ (r_PS p.1).coeff p.2.1) v ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N) ∧
      (∀ k' : Fin r, (redQ k d e n).map φ_alg ^ 2 ∣ (redSub k d e n q (h k')).map φ_alg) ∧
      ((redQ k d e n).map φ_alg ∣
        (redSub k d e n q (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))).map φ_alg) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let Rd := MvPolynomial (Fin d) k
  let Ad := AlgPowSer k d
  let Bd := MvPowerSeries (Fin d) k
  let B := MvPowerSeries (Fin (d + 1)) k
  let _ : IsAdicComplete (maximalIdeal Bd) Bd := mvPowerSeries_isAdicComplete' k d
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let Q2_red : (RedRing k d e n)[X] := redQ k d e n ^ 2
  have hQ2_monic : Q2_red.Monic := (redQ_monic k d e n he_pos).pow 2
  have hQ2_dist : (Q_PS ^ 2).IsDistinguishedAt (maximalIdeal Bd) := by
    rw [sq]; exact hQ_dist.mul hQ_dist
  let eqH : Fin r → Fin (2 * e) → RedRing k d e n :=
    fun k' t ↦ ((redSub k d e n q (h k')) %ₘ Q2_red).coeff t.1
  let eqD : Fin e → RedRing k d e n :=
    fun l ↦ ((redSub k d e n q δ₀) %ₘ (redQ k d e n)).coeff l.1
  let u₀ : RedVar e n → Bd :=
    Sum.elim (fun l ↦ Q_PS.coeff l.1) (fun p ↦ (r_PS p.1).coeff p.2.1)
  let φ₀ : RedRing k d e n →+* Bd :=
    MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom u₀
  have hφ₀_C : φ₀.comp MvPolynomial.C = MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply RingHom.ext; intro a
    simp [φ₀, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
  have hQ_φ₀ : (redQ k d e n).map φ₀ = Q_PS := by
    rw [map_redQ u₀ MvPolynomial.coeToMvPowerSeries.ringHom]
    exact (eval_distinguished_sum e Q_PS hQ_deg hQ_dist.monic).symm
  have hQ2_φ₀ : Q2_red.map φ₀ = Q_PS ^ 2 := by
    simp [Q2_red, Polynomial.map_pow, hQ_φ₀]
  have hR_φ₀ : ∀ j : Fin n, (redR k d e n j).map φ₀ = r_PS j := fun j ↦ by
    rw [map_redR u₀ MvPolynomial.coeToMvPowerSeries.ringHom j]
    exact (eval_lt_sum (2 * e) (r_PS j) (hr_deg j)).symm
  let coeSub : Fin n → PowerSeries Bd := fun j ↦
    ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) * MvPowerSeries.finSuccEquiv k d (q j : B) +
      (r_PS j : PowerSeries Bd)
  have hcoeSub_diff : ∀ j : Fin n,
      ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        coeSub j - MvPowerSeries.finSuccEquiv k d (y j) := fun j ↦ by
    refine ⟨MvPowerSeries.finSuccEquiv k d (q j : B) - q_PS j, ?_⟩
    rw [hy_div j]; dsimp only [coeSub]; ring
  have heval_redSub_φ₀ : ∀ p : MvPolynomial (Fin n) R₀,
      (((redSub k d e n q p).map φ₀ : Bd[X]) : PowerSeries Bd) =
        MvPolynomial.eval₂
          ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
            MvPolynomial.coeToMvPowerSeries.ringHom)
          coeSub p := by
    intro p
    rw [map_redSub q p φ₀]
    have h1 := MvPolynomial.hom_eval₂ p
      ((Polynomial.mapRingHom (φ₀.comp MvPolynomial.C)).comp
        (MvPolynomial.finSuccEquiv k d).toRingHom)
      Polynomial.coeToPowerSeries.ringHom
      (fun j ↦ (redQ k d e n).map φ₀ ^ 2 *
        ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) +
        (redR k d e n j).map φ₀)
    have hcoef : Polynomial.coeToPowerSeries.ringHom.comp
        ((Polynomial.mapRingHom (φ₀.comp MvPolynomial.C)).comp
          (MvPolynomial.finSuccEquiv k d).toRingHom) =
        (MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom := by
      apply RingHom.ext; intro r₀
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.coeToPowerSeries.ringHom_apply]
      rw [hφ₀_C]
      change ((MvPolynomial.finSuccEquiv k d r₀ : Rd[X]).map
          MvPolynomial.coeToMvPowerSeries.ringHom : PowerSeries Bd) =
        MvPowerSeries.finSuccEquiv k d (r₀ : B)
      clear h1 p
      induction r₀ using MvPolynomial.induction_on with
      | C a =>
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply k Rd Rd[X], Polynomial.algebraMap_eq,
          Polynomial.map_C, Polynomial.coe_C, MvPolynomial.algebraMap_eq]
        change PowerSeries.C ((MvPolynomial.C a : Rd) : Bd) =
          MvPowerSeries.finSuccEquiv k d ((MvPolynomial.C a : R₀) : B)
        rw [MvPolynomial.coe_C, MvPolynomial.coe_C]
        exact (MvPowerSeries.finSuccEquiv_C a).symm
      | add r₁ r₂ hr₁ hr₂ =>
        simp only [map_add, Polynomial.map_add, Polynomial.coe_add, MvPolynomial.coe_add,
          hr₁, hr₂]
      | mul_X r₁ i hr₁ =>
        simp only [map_mul, Polynomial.map_mul, Polynomial.coe_mul, MvPolynomial.coe_mul, hr₁]
        congr 1
        cases i using Fin.cases with
        | zero => simp [MvPolynomial.finSuccEquiv_X_zero, MvPowerSeries.finSuccEquiv_X_zero]
        | succ i' =>
          simp only [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.coe_C,
            MvPolynomial.coe_X, MvPowerSeries.finSuccEquiv_X_succ]
          change PowerSeries.C ((MvPolynomial.X i' : Rd) : Bd) =
            PowerSeries.C (MvPowerSeries.X i')
          rw [MvPolynomial.coe_X]
    have hvars : (fun j ↦ Polynomial.coeToPowerSeries.ringHom
        ((redQ k d e n).map φ₀ ^ 2 *
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) +
          (redR k d e n j).map φ₀)) = coeSub := by
      funext j
      have hqj : Polynomial.coeToPowerSeries.ringHom
          ((MvPolynomial.finSuccEquiv k d (q j)).map (φ₀.comp MvPolynomial.C)) =
          MvPowerSeries.finSuccEquiv k d (q j : B) := by
        have h := congrArg (fun f : R₀ →+* PowerSeries Bd ↦ f (q j)) hcoef
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom] at h
        exact h.trans rfl
      simp only [map_add, map_mul, map_pow, hQ_φ₀, hR_φ₀, hqj,
        Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coe_pow]
      rfl
    change Polynomial.coeToPowerSeries.ringHom _ = _
    rw [h1, hcoef, hvars]
  have heval_eqH_zero : ∀ k' : Fin r, ∀ t : Fin (2 * e), φ₀ (eqH k' t) = 0 := by
    intro k' t
    have hrem : (redSub k d e n q (h k') %ₘ Q2_red).map φ₀ =
        (redSub k d e n q (h k')).map φ₀ %ₘ (Q_PS ^ 2) := by
      rw [Polynomial.map_modByMonic φ₀ hQ2_monic, hQ2_φ₀]
    have hdvd_diff : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        (((redSub k d e n q (h k')).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [heval_redSub_φ₀ (h k')]
      have hy_ps : MvPolynomial.eval₂
          ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
            MvPolynomial.coeToMvPowerSeries.ringHom)
          (fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)) (h k') = 0 := by
        have hhom := MvPolynomial.hom_eval₂ (h k') MvPolynomial.coeToMvPowerSeries.ringHom
          (MvPowerSeries.finSuccEquiv k d).toRingHom y
        have hfun : (fun i ↦ (MvPowerSeries.finSuccEquiv k d).toRingHom (y i)) =
            fun j ↦ MvPowerSeries.finSuccEquiv k d (y j) := rfl
        rw [hfun] at hhom
        rw [← hhom, hh_zero k', map_zero]
      have hdiff := eval₂_sub_eval₂_mem_of_sub_mem
        ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom)
        (Ideal.span {((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)})
        (fun j ↦ Ideal.mem_span_singleton.mpr (hcoeSub_diff j)) (h k')
      rw [hy_ps, sub_zero] at hdiff
      exact Ideal.mem_span_singleton.mp hdiff
    have hdvd_rem : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) ∣
        (((redSub k d e n q (h k') %ₘ Q2_red).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [hrem]
      have hmod_eq : ((redSub k d e n q (h k')).map φ₀ %ₘ (Q_PS ^ 2) : Bd[X]) =
          (redSub k d e n q (h k')).map φ₀ -
            (Q_PS ^ 2) * ((redSub k d e n q (h k')).map φ₀ /ₘ (Q_PS ^ 2)) :=
        eq_sub_of_add_eq (Polynomial.modByMonic_add_div _ (Q_PS ^ 2))
      rw [hmod_eq, Polynomial.coe_sub, Polynomial.coe_mul]
      exact dvd_sub hdvd_diff (dvd_mul_right _ _)
    have hdeg_lt : ((redSub k d e n q (h k') %ₘ Q2_red).map φ₀).degree <
        (Q_PS ^ 2).natDegree := by
      have hnat : (Q_PS ^ 2).natDegree = 2 * e := by
        rw [hQ_dist.monic.natDegree_pow, hQ_deg, mul_comm]
      rw [hnat, hrem]
      refine (Polynomial.degree_modByMonic_lt _ (hQ_dist.monic.pow 2)).trans_eq ?_
      rw [Polynomial.degree_eq_natDegree (hQ_dist.monic.pow 2).ne_zero, hnat]
    have hrem0 := eq_zero_of_degree_lt_of_distinguished_dvd hQ2_dist hdeg_lt hdvd_rem
    have := congrArg (fun p : Bd[X] ↦ p.coeff t.1) hrem0
    simpa [eqH, Polynomial.coeff_map] using this
  have heval_eqD_zero : ∀ l : Fin e, φ₀ (eqD l) = 0 := by
    intro l
    have hrem : (redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀ =
        (redSub k d e n q δ₀).map φ₀ %ₘ Q_PS := by
      rw [Polynomial.map_modByMonic φ₀ (redQ_monic k d e n he_pos), hQ_φ₀]
    have hQ_dvd_Q2 : (Q_PS : PowerSeries Bd) ∣ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) := by
      rw [sq, Polynomial.coe_mul]; exact dvd_mul_right _ _
    have hdvd_diff : (Q_PS : PowerSeries Bd) ∣
        (((redSub k d e n q δ₀).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [heval_redSub_φ₀ δ₀]
      have hsub := eval₂_sub_eval₂_mem_of_sub_mem
        ((MvPowerSeries.finSuccEquiv k d).toRingHom.comp
          MvPolynomial.coeToMvPowerSeries.ringHom)
        (Ideal.span {(Q_PS : PowerSeries Bd)})
        (fun j ↦ Ideal.mem_span_singleton.mpr (hQ_dvd_Q2.trans (hcoeSub_diff j))) δ₀
      have hhom := (MvPolynomial.hom_eval₂ δ₀ MvPolynomial.coeToMvPowerSeries.ringHom
        (MvPowerSeries.finSuccEquiv k d).toRingHom y).symm
      have hfun : (fun i ↦ (MvPowerSeries.finSuccEquiv k d).toRingHom (y i)) =
          fun j ↦ MvPowerSeries.finSuccEquiv k d (y j) := rfl
      rw [hfun] at hhom
      change MvPolynomial.eval₂ _ (fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)) δ₀ =
        MvPowerSeries.finSuccEquiv k d
          (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y δ₀) at hhom
      rw [hhom, hΔ_eq] at hsub
      have hmem := Ideal.add_mem _ hsub (Ideal.mem_span_singleton.mpr ⟨u_PS, rfl⟩)
      rw [sub_add_cancel] at hmem
      exact Ideal.mem_span_singleton.mp hmem
    have hdvd_rem : (Q_PS : PowerSeries Bd) ∣
        (((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀ : Bd[X]) : PowerSeries Bd) := by
      rw [hrem]
      have hmod_eq : ((redSub k d e n q δ₀).map φ₀ %ₘ Q_PS : Bd[X]) =
          (redSub k d e n q δ₀).map φ₀ -
            Q_PS * ((redSub k d e n q δ₀).map φ₀ /ₘ Q_PS) :=
        eq_sub_of_add_eq (Polynomial.modByMonic_add_div _ Q_PS)
      rw [hmod_eq, Polynomial.coe_sub, Polynomial.coe_mul]
      exact dvd_sub hdvd_diff (dvd_mul_right _ _)
    have hdeg_lt : ((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ₀).degree <
        Q_PS.natDegree := by
      rw [hrem]
      refine (Polynomial.degree_modByMonic_lt _ hQ_dist.monic).trans_eq ?_
      exact Polynomial.degree_eq_natDegree hQ_dist.monic.ne_zero
    have hrem0 := eq_zero_of_degree_lt_of_distinguished_dvd hQ_dist hdeg_lt hdvd_rem
    have := congrArg (fun p : Bd[X] ↦ p.coeff l.1) hrem0
    simpa [eqD, Polynomial.coeff_map] using this
  let varEq := Fintype.equivFin (RedVar e n)
  let eqType := (Fin r × Fin (2 * e)) ⊕ Fin e
  let sysEq := Fintype.equivFin eqType
  let sysFin : Fin (Fintype.card eqType) →
      MvPolynomial (Fin (Fintype.card (RedVar e n))) Rd :=
    fun i ↦ MvPolynomial.rename varEq (Sum.elim (fun p ↦ eqH p.1 p.2) eqD (sysEq.symm i))
  let yFin : Fin (Fintype.card (RedVar e n)) → Bd := fun i ↦ u₀ (varEq.symm i)
  have hsysFin_zero : ∀ i : Fin (Fintype.card eqType),
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom yFin (sysFin i) = 0 := by
    intro i
    dsimp only [sysFin]
    rw [MvPolynomial.eval₂_rename]
    have hcomp : yFin ∘ varEq = u₀ := by funext v; simp [yFin]
    rw [hcomp]
    rcases sysEq.symm i with ⟨k', t⟩ | l
    · exact heval_eqH_zero k' t
    · exact heval_eqD_zero l
  obtain ⟨aFin, haFin_sol, haFin_sub⟩ := ih sysFin yFin hsysFin_zero N
  let u_alg : RedVar e n → Ad := fun v ↦ aFin (varEq v)
  let φ_alg : RedRing k d e n →+* Ad := MvPolynomial.eval₂Hom (algebraMap Rd Ad) u_alg
  have hQ_alg_monic : ((redQ k d e n).map φ_alg).Monic :=
    (redQ_monic k d e n he_pos).map φ_alg
  have hQ_alg_deg : ((redQ k d e n).map φ_alg).natDegree = e := by
    rw [(redQ_monic k d e n he_pos).natDegree_map φ_alg,
      Polynomial.natDegree_eq_of_degree_eq_some (redQ_degree k d e n he_pos)]
  have hQ2_alg_monic : (((redQ k d e n).map φ_alg) ^ 2).Monic := hQ_alg_monic.pow 2
  have hQ2_alg_deg : (((redQ k d e n).map φ_alg) ^ 2).natDegree = 2 * e := by
    rw [hQ_alg_monic.natDegree_pow, hQ_alg_deg, mul_comm]
  refine ⟨u_alg, fun v ↦ by simpa [u_alg, yFin] using haFin_sub (varEq v), ?_, ?_⟩
  · intro k'
    have hrem_zero :
        (redSub k d e n q (h k')).map φ_alg %ₘ ((redQ k d e n).map φ_alg ^ 2) = 0 := by
      rw [← Polynomial.map_pow, ← show Q2_red = redQ k d e n ^ 2 from rfl,
        ← Polynomial.map_modByMonic φ_alg hQ2_monic]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun t ↦ ?_)
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases ht : t < 2 * e
      · have hi := haFin_sol (sysEq (Sum.inl (k', ⟨t, ht⟩)))
        dsimp only [sysFin] at hi
        rw [Equiv.symm_apply_apply, MvPolynomial.eval₂_rename] at hi
        exact hi
      · rw [not_lt] at ht
        have hlt : ((redSub k d e n q (h k') %ₘ Q2_red).map φ_alg).degree < (2 * e : ℕ) := by
          rw [Polynomial.map_modByMonic φ_alg hQ2_monic,
            show Q2_red.map φ_alg = (redQ k d e n).map φ_alg ^ 2 by simp [Q2_red]]
          refine (Polynomial.degree_modByMonic_lt _ hQ2_alg_monic).trans_eq ?_
          rw [Polynomial.degree_eq_natDegree hQ2_alg_monic.ne_zero, hQ2_alg_deg]
        have := Polynomial.coeff_eq_zero_of_degree_lt
          (hlt.trans_le (WithBot.coe_le_coe.mpr ht))
        simpa [Polynomial.coeff_map] using this
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ2_alg_monic).mp hrem_zero
  · have hrem_zero : (redSub k d e n q δ₀).map φ_alg %ₘ (redQ k d e n).map φ_alg = 0 := by
      rw [← Polynomial.map_modByMonic φ_alg (redQ_monic k d e n he_pos)]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun l ↦ ?_)
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hl : l < e
      · have hi := haFin_sol (sysEq (Sum.inr ⟨l, hl⟩))
        dsimp only [sysFin] at hi
        rw [Equiv.symm_apply_apply, MvPolynomial.eval₂_rename] at hi
        exact hi
      · rw [not_lt] at hl
        have hlt : ((redSub k d e n q δ₀ %ₘ redQ k d e n).map φ_alg).degree < (e : ℕ) := by
          rw [Polynomial.map_modByMonic φ_alg (redQ_monic k d e n he_pos)]
          refine (Polynomial.degree_modByMonic_lt _ hQ_alg_monic).trans_eq ?_
          rw [Polynomial.degree_eq_natDegree hQ_alg_monic.ne_zero, hQ_alg_deg]
        have := Polynomial.coeff_eq_zero_of_degree_lt
          (hlt.trans_le (WithBot.coe_le_coe.mpr hl))
        simpa [Polynomial.coeff_map] using this
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ_alg_monic).mp hrem_zero

private lemma approx_distinguished_approx_sol {k : Type*} [Field k] {d n r : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (hΔ_reg : (MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k)) ≠ 0)
    (he_pos : 0 < ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat)
    (K : ℕ) :
    let e := ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat
    ∃ (a₀ : Fin n → AlgPowSer k (d + 1)) (q_elem v : AlgPowSer k (d + 1)),
      (∀ j : Fin n, (a₀ j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (K + 2 * e)) ∧
      ((q_elem : MvPowerSeries (Fin (d + 1)) k) ∉
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (e + 1)) ∧
      ((q_elem : MvPowerSeries (Fin (d + 1)) k) ^ 2 ∉
        maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ (2 * e + 1)) ∧
      IsUnit v ∧
      MvPolynomial.eval a₀
        (MvPolynomial.map (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
          (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) = q_elem * v ∧
      (∀ k' : Fin r, ∃ w : AlgPowSer k (d + 1),
        (w : MvPowerSeries (Fin (d + 1)) k) ∈ maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ K ∧
        MvPolynomial.eval a₀
          (MvPolynomial.map (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1)))
            (h k')) = q_elem ^ 2 * w) := by
  classical
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let Rd := MvPolynomial (Fin d) k
  let Ad := AlgPowSer k d
  let Bd := MvPowerSeries (Fin d) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let _ : IsAdicComplete (maximalIdeal Bd) Bd := mvPowerSeries_isAdicComplete' k d
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let Δ_y : B := MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y δ₀
  let Δ_PS : PowerSeries Bd := MvPowerSeries.finSuccEquiv k d Δ_y
  set e : ℕ := (Δ_PS.map (residue Bd)).order.toNat
  obtain ⟨Q_PS, u_PS, hWP⟩ := PowerSeries.exists_isWeierstrassFactorization hΔ_reg
  have hQ_deg : Q_PS.natDegree = e := hWP.natDegree_eq_toNat_order_map
  have hQ_dist : Q_PS.IsDistinguishedAt (maximalIdeal Bd) := hWP.isDistinguishedAt
  have hQ2_dist : (Q_PS ^ 2).IsDistinguishedAt (maximalIdeal Bd) := by
    rw [sq]; exact hQ_dist.mul hQ_dist
  have hQ2_reg : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) ≠ 0 := by
    have hmap : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) =
        (((Q_PS ^ 2).map (residue Bd) : (ResidueField Bd)[X]) :
          PowerSeries (ResidueField Bd)) := by
      rw [Polynomial.polynomial_map_coe]
    rw [hmap]
    exact mod_cast Polynomial.map_monic_ne_zero (f := residue Bd) hQ2_dist.monic
  have hQ2_ord : (((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd)).order.toNat =
      2 * e := by
    have h1 : ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd).map (residue Bd) =
        PowerSeries.X ^ (2 * e) := by
      erw [Polynomial.coe_pow, map_pow, ← Polynomial.polynomial_map_coe, hQ_dist.map_eq_X_pow,
        hQ_deg, Polynomial.coe_pow, Polynomial.coe_X, ← pow_mul, mul_comm e 2]
    rw [h1, PowerSeries.order_X_pow]
    simp
  let y_PS : Fin n → PowerSeries Bd := fun j ↦ MvPowerSeries.finSuccEquiv k d (y j)
  let q_PS : Fin n → PowerSeries Bd :=
    fun j ↦ y_PS j /ʷ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
  let r_PS : Fin n → Bd[X] :=
    fun j ↦ y_PS j %ʷ ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
  have hy_div : ∀ j : Fin n,
      y_PS j = ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd) * q_PS j + (r_PS j : PowerSeries Bd) :=
    fun j ↦ PowerSeries.eq_mul_weierstrassDiv_add_weierstrassMod (y_PS j) hQ2_reg
  have hr_deg : ∀ j : Fin n, (r_PS j).degree < (2 * e : ℕ) := fun j ↦ by
    have hlt :=
      PowerSeries.degree_weierstrassMod_lt (y_PS j) ((Q_PS ^ 2 : Bd[X]) : PowerSeries Bd)
    rwa [hQ2_ord] at hlt
  let N : ℕ := K + 2 * e
  let q : Fin n → R₀ := fun j ↦ ((MvPowerSeries.finSuccEquiv k d).symm (q_PS j)).truncTotal N
  obtain ⟨u_alg, hu_sub, hQ2_dvd_H, hQ_dvd_D⟩ :=
    approx_distinguished_red_ih ih μ h y hh_zero Q_PS u_PS he_pos hQ_deg hQ_dist hWP.eq_mul
      q q_PS r_PS hy_div hr_deg N
  let φ_alg : RedRing k d e n →+* Ad := MvPolynomial.eval₂Hom (algebraMap Rd Ad) u_alg
  let Q_alg : Ad[X] := (redQ k d e n).map φ_alg
  have hQ_alg_monic : Q_alg.Monic := (redQ_monic k d e n he_pos).map φ_alg
  have hQ_alg_deg : Q_alg.natDegree = e := by
    rw [(redQ_monic k d e n he_pos).natDegree_map φ_alg,
      Polynomial.natDegree_eq_of_degree_eq_some (redQ_degree k d e n he_pos)]
  let Q2_alg : Ad[X] := Q_alg ^ 2
  have hQ2_alg_monic : Q2_alg.Monic := hQ_alg_monic.pow 2
  have hQ2_alg_deg : Q2_alg.natDegree = 2 * e := by
    rw [hQ_alg_monic.natDegree_pow, hQ_alg_deg, mul_comm]
  let q_elem : A := evalX0Alg k d Q_alg
  have heq_alg : Ad.val.toRingHom.comp φ_alg =
      MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom
        (fun v ↦ (u_alg v : Bd)) := by
    apply RingHom.ext; intro x
    exact MvPolynomial.hom_eval₂ x (algebraMap Rd Ad) Ad.val.toRingHom u_alg
  have hQ_diff : (q_elem : B) -
      (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) ∈ maximalIdeal B ^ N := by
    have hdiff_ps : (Q_alg.map Ad.val.toRingHom - Q_PS : Bd[X]) =
        ∑ l : Fin e, Polynomial.C ((u_alg (Sum.inl l) : Bd) - Q_PS.coeff l.1) *
          Polynomial.X ^ l.1 := by
      have hQ_algB : Q_alg.map Ad.val.toRingHom =
          Polynomial.X ^ e + ∑ l : Fin e, Polynomial.C (u_alg (Sum.inl l) : Bd) *
            Polynomial.X ^ l.1 := by
        dsimp only [Q_alg]
        rw [Polynomial.map_map, heq_alg, map_redQ]
      rw [hQ_algB]
      conv_lhs => rhs; rw [eval_distinguished_sum e Q_PS hQ_deg hQ_dist.monic]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← sub_mul, ← map_sub]
    have hdiff_coe : ((q_elem : B) -
        (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) =
        ∑ l : Fin e, shiftPS k d ((u_alg (Sum.inl l) : Bd) - Q_PS.coeff l.1) * X 0 ^ l.1 := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change MvPowerSeries.finSuccEquiv k d ((evalX0Alg k d Q_alg : B) - _) = _
      rw [map_sub, coe_evalX0Alg, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        ← Polynomial.coe_sub, hdiff_ps, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
        map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow,
        finSuccEquiv_shiftPS, finSuccEquiv_X_zero, Polynomial.coe_C, Polynomial.coe_X]
    rw [hdiff_coe]
    refine Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_right _ _ ?_
    exact shiftPS_mem_maximalIdeal_pow (hu_sub (Sum.inl l))
  let a₀ : Fin n → A := fun j ↦
    q_elem ^ 2 * algebraMap R₀ A (q j) + evalX0Alg k d ((redR k d e n j).map φ_alg)
  have ha₀_sub : ∀ j : Fin n, (a₀ j : B) - y j ∈ maximalIdeal B ^ N := fun j ↦ by
    have h2 : (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
        (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd) ∈
        maximalIdeal B ^ N := by
      have hdiff_ps : (((redR k d e n j).map φ_alg).map Ad.val.toRingHom - r_PS j : Bd[X]) =
          ∑ t : Fin (2 * e),
            Polynomial.C ((u_alg (Sum.inr (j, t)) : Bd) - (r_PS j).coeff t.1) *
              Polynomial.X ^ t.1 := by
        have hR_algB : ((redR k d e n j).map φ_alg).map Ad.val.toRingHom =
            ∑ t : Fin (2 * e), Polynomial.C (u_alg (Sum.inr (j, t)) : Bd) *
              Polynomial.X ^ t.1 := by
          rw [Polynomial.map_map, heq_alg, map_redR]
        rw [hR_algB]
        conv_lhs => rhs; rw [eval_lt_sum (2 * e) (r_PS j) (hr_deg j)]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← sub_mul, ← map_sub]
      have hdiff_coe : ((evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
          (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)) =
          ∑ t : Fin (2 * e),
            shiftPS k d ((u_alg (Sum.inr (j, t)) : Bd) - (r_PS j).coeff t.1) * X 0 ^ t.1 := by
        apply (MvPowerSeries.finSuccEquiv k d).injective
        rw [map_sub, coe_evalX0Alg, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
          ← Polynomial.coe_sub, hdiff_ps, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
          map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow,
          finSuccEquiv_shiftPS, finSuccEquiv_X_zero, Polynomial.coe_C, Polynomial.coe_X]
      rw [hdiff_coe]
      refine Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_right _ _ ?_
      exact shiftPS_mem_maximalIdeal_pow (hu_sub (Sum.inr (j, t)))
    have h3 : ((q j : R₀) : B) - (MvPowerSeries.finSuccEquiv k d).symm (q_PS j) ∈
        maximalIdeal B ^ N := by
      have hsub := Submodule.neg_mem _
        (sub_truncTotal_mem_maximalIdeal_pow_mvPowerSeries
          ((MvPowerSeries.finSuccEquiv k d).symm (q_PS j)) N)
      rw [neg_sub] at hsub; exact hsub
    have hQ2_diff : (q_elem : B) ^ 2 -
        ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 ∈
        maximalIdeal B ^ N := by
      have heq : (q_elem : B) ^ 2 -
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 =
          ((q_elem : B) - (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) *
            ((q_elem : B) + (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) := by
        ring
      rw [heq]; exact Ideal.mul_mem_right _ _ hQ_diff
    have hy_orig : y j =
        ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 *
          (MvPowerSeries.finSuccEquiv k d).symm (q_PS j) +
          (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd) := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change y_PS j = _
      rw [map_add, map_mul, map_pow, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply, ← Polynomial.coe_pow]
      exact hy_div j
    have ha₀_val : (a₀ j : B) = (q_elem : B) ^ 2 * ((q j : R₀) : B) +
        (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) := rfl
    have hcomb : (a₀ j : B) - y j =
        ((q_elem : B) ^ 2 -
            ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2) *
          ((q j : R₀) : B) +
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)) ^ 2 *
            (((q j : R₀) : B) - (MvPowerSeries.finSuccEquiv k d).symm (q_PS j)) +
          ((evalX0Alg k d ((redR k d e n j).map φ_alg) : B) -
            (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)) := by
      have ha₀_val' : (a₀ j : B) = (q_elem : B) ^ 2 * ((q j : R₀) : B) +
          (evalX0Alg k d ((redR k d e n j).map φ_alg) : B) := rfl
      rw [ha₀_val', hy_orig]
      set xq : B := (q_elem : B)
      set xQ : B := (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd)
      set xqj : B := ((q j : R₀) : B)
      set xqp : B := (MvPowerSeries.finSuccEquiv k d).symm (q_PS j)
      set xr : B := (evalX0Alg k d ((redR k d e n j).map φ_alg) : B)
      set xrp : B := (MvPowerSeries.finSuccEquiv k d).symm (r_PS j : PowerSeries Bd)
      ring
    rw [hcomb]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hQ2_diff)
      (Ideal.mul_mem_left _ _ h3)) h2
  have hq_elem_notMem : (q_elem : B) ∉ maximalIdeal B ^ (e + 1) := by
    intro hmem
    have hce := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff (q_elem : B) (e + 1)).mp hmem
      (Finsupp.single 0 e) (by simp)
    have hcons : Finsupp.cons e (0 : Fin d →₀ ℕ) = Finsupp.single 0 e := by
      ext j; cases j using Fin.cases <;> simp
    have hc1 : MvPowerSeries.coeff (Finsupp.single 0 e) (q_elem : B) =
        MvPowerSeries.constantCoeff
          (PowerSeries.coeff e (MvPowerSeries.finSuccEquiv k d (q_elem : B))) := by
      rw [← hcons, ← MvPowerSeries.coeff_coeff_finSuccEquiv, coeff_zero_eq_constantCoeff_apply]
    rw [hc1, coe_evalX0Alg, Polynomial.coeff_coe, Polynomial.coeff_map,
      ← hQ_alg_deg, ← Polynomial.leadingCoeff, hQ_alg_monic.leadingCoeff, map_one] at hce
    simp at hce
  have hq_elem2_notMem : ((q_elem : B) ^ 2) ∉ maximalIdeal B ^ (2 * e + 1) := by
    intro hmem
    have hce := (mem_maximalIdeal_pow_mvPowerSeries_iff_coeff ((q_elem : B) ^ 2) (2 * e + 1)).mp
      hmem (Finsupp.single 0 (2 * e)) (by simp)
    have hcons : Finsupp.cons (2 * e) (0 : Fin d →₀ ℕ) = Finsupp.single 0 (2 * e) := by
      ext j; cases j using Fin.cases <;> simp
    have hq2_eq : (q_elem : B) ^ 2 = (evalX0Alg k d Q2_alg : B) := by
      simp [q_elem, Q2_alg]
    have hc1 : MvPowerSeries.coeff (Finsupp.single 0 (2 * e)) ((q_elem : B) ^ 2) =
        MvPowerSeries.constantCoeff
          (PowerSeries.coeff (2 * e)
            (MvPowerSeries.finSuccEquiv k d (evalX0Alg k d Q2_alg : B))) := by
      rw [hq2_eq, ← hcons, ← MvPowerSeries.coeff_coeff_finSuccEquiv,
        coeff_zero_eq_constantCoeff_apply]
    rw [hc1, coe_evalX0Alg, Polynomial.coeff_coe, Polynomial.coeff_map,
      ← hQ2_alg_deg, ← Polynomial.leadingCoeff, hQ2_alg_monic.leadingCoeff, map_one] at hce
    simp at hce
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  let valA : A →+* B := A.val.toRingHom
  have hval_eval : ∀ p : MvPolynomial (Fin n) R₀,
      valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom p)) =
        MvPolynomial.eval₂ coeHom (fun j ↦ (a₀ j : B)) p := by
    intro p
    simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
      RingHom.id_comp]
    have hhom := MvPolynomial.hom_eval₂ p algHom valA a₀
    rw [show valA.comp algHom = coeHom from rfl] at hhom
    exact hhom
  obtain ⟨gD, hgD⟩ := hQ_dvd_D
  let v : A := evalX0Alg k d gD
  have hδ₀_fac : MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) = q_elem * v := by
    have h1 := congrArg (evalX0Alg k d) hgD
    rw [map_mul, evalX0Alg_eval_redSub] at h1
    simpa [MvPolynomial.eval, MvPolynomial.eval₂_map, a₀, q_elem, v, algHom, δ₀] using h1
  have hv_unit : IsUnit v := by
    have hdiff_δ : valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y ∈
        maximalIdeal B ^ N := by
      rw [hval_eval δ₀]
      exact eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ N) ha₀_sub δ₀
    let u_y : B := (MvPowerSeries.finSuccEquiv k d).symm u_PS
    have hΔ_eq : Δ_y = (MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) * u_y := by
      apply (MvPowerSeries.finSuccEquiv k d).injective
      change Δ_PS = _
      rw [map_mul, (MvPowerSeries.finSuccEquiv k d).apply_symm_apply,
        (MvPowerSeries.finSuccEquiv k d).apply_symm_apply]
      exact hWP.eq_mul
    have hmul_mem : (q_elem : B) * ((v : B) - u_y) ∈ maximalIdeal B ^ (K + e + e) := by
      have hval_fac : valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) =
          (q_elem : B) * (v : B) := by
        rw [hδ₀_fac]; rfl
      have hcomb : (q_elem : B) * ((v : B) - u_y) =
          (valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y) +
            ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) - (q_elem : B)) *
              u_y := by
        rw [hval_fac, hΔ_eq]; ring
      rw [hcomb]
      have hmemN : (valA (MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀)) - Δ_y) +
          ((MvPowerSeries.finSuccEquiv k d).symm (Q_PS : PowerSeries Bd) - (q_elem : B)) * u_y ∈
          maximalIdeal B ^ N :=
        Ideal.add_mem _ hdiff_δ (Ideal.mul_mem_right _ _ (neg_mem_iff.mp (by rwa [neg_sub])))
      exact Ideal.pow_le_pow_right (by omega : K + e + e ≤ N) hmemN
    have hv_sub : (v : B) - u_y ∈ maximalIdeal B ^ (K + e) :=
      mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries hq_elem_notMem hmul_mem
    have hv_sub1 : (v : B) - u_y ∈ maximalIdeal B :=
      Ideal.pow_le_self (by omega : K + e ≠ 0) hv_sub
    have hu_unit : IsUnit u_y :=
      hWP.isUnit.map (MvPowerSeries.finSuccEquiv k d).symm.toRingEquiv.toRingHom
    have hu_const : MvPowerSeries.constantCoeff u_y ≠ 0 :=
      (MvPowerSeries.isUnit_iff_constantCoeff.mp hu_unit).ne_zero
    have hv_const : MvPowerSeries.constantCoeff (v : B) ≠ 0 := by
      have hc0 : MvPowerSeries.constantCoeff ((v : B) - u_y) = 0 := by
        simpa using MvPowerSeries.mem_maximalIdeal_iff_constantCoeff.mp hv_sub1
      rw [map_sub, sub_eq_zero] at hc0
      rw [hc0]; exact hu_const
    exact (isUnit_algPowSer_iff v).mpr hv_const
  refine ⟨a₀, q_elem, v, ha₀_sub, hq_elem_notMem, hq_elem2_notMem, hv_unit, hδ₀_fac, ?_⟩
  intro k'
  obtain ⟨gH, hgH⟩ := hQ2_dvd_H k'
  let w : A := evalX0Alg k d gH
  have hh_fac : MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w := by
    have h1 := congrArg (evalX0Alg k d) hgH
    rw [map_mul, evalX0Alg_eval_redSub, map_pow] at h1
    simpa [MvPolynomial.eval, MvPolynomial.eval₂_map, a₀, algHom] using h1
  have hw_memB : (w : B) ∈ maximalIdeal B ^ K := by
    refine mem_maximalIdeal_pow_of_mul_mem_mvPowerSeries hq_elem2_notMem ?_
    change valA (q_elem ^ 2 * w) ∈ maximalIdeal B ^ (K + 2 * e)
    rw [← hh_fac, hval_eval (h k')]
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ N) ha₀_sub (h k')
    rwa [hh_zero k', sub_zero] at hdiff
  exact ⟨w, hw_memB, hh_fac⟩

/-- Abstract Hensel lifting step over an arbitrary Henselian local domain `A`.
Keeping `A` abstract avoids `whnf` unfolding `AlgPowSer` during Henselian lifting. -/
private lemma approx_hensel_abstract {R₀ A : Type*} [CommRing R₀] [CommRing A] [IsDomain A]
    [HenselianLocalRing A] {m n r : ℕ} (algHom : R₀ →+* A)
    (F : Fin m → MvPolynomial (Fin n) R₀) (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) R₀) (s : MvPolynomial (Fin n) R₀)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (a₀ : Fin n → A) (q_elem v : A) (hq_ne : q_elem ≠ 0) (hv_unit : IsUnit v)
    (hδ₀_fac : MvPolynomial.eval a₀
      (MvPolynomial.map algHom (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j))) = q_elem * v)
    {K : ℕ} (hK_pos : 0 < K)
    (hw_mem : ∀ k' : Fin r, ∃ w ∈ maximalIdeal A ^ K,
      MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w)
    (hs_ne_J : ∀ a : Fin n → A, (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal A ^ K) →
      MvPolynomial.eval₂ algHom a s ≠ 0) :
    ∃ a : Fin n → A,
      (∀ i : Fin m, MvPolynomial.eval₂ algHom a (F i) = 0) ∧
      (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal A ^ K) := by
  classical
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  let hA : Fin r → MvPolynomial (Fin n) A := fun k' ↦ MvPolynomial.map algHom (h k')
  let hR : Fin r → MvPolynomial (Fin r) A := fun k' ↦ restrictVarsHom μ a₀ (hA k')
  have hA_tri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (hA j) = 0 := by
    intro j j' hlt
    rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
  have hdet_eq : (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det =
      MvPolynomial.eval a₀ (MvPolynomial.map algHom δ₀) := by
    rw [det_jacobiMatrixAt_restrictVarsHom μ a₀ hA hA_tri, map_prod, MvPolynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_map]
  have hdet_nzd :
      (TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ∈ nonZeroDivisors A := by
    rw [hdet_eq, hδ₀_fac]
    exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hq_ne hv_unit.ne_zero)
  let J : Ideal A := maximalIdeal A ^ K
  have hJ_le : J ≤ maximalIdeal A := Ideal.pow_le_self hK_pos.ne'
  have hh_mem : ∀ k' : Fin r, MvPolynomial.eval (fun j ↦ a₀ (μ j)) (hR k') ∈
      Ideal.span {(TauCeti.jacobiMatrixAt hR (fun j ↦ a₀ (μ j))).det ^ 2} * J := by
    intro k'
    have heq : (fun i : Fin n ↦
        if h' : ∃ j : Fin r, μ j = i then a₀ (μ (Classical.choose h'))
        else a₀ i) = a₀ := by
      funext i
      split_ifs with h'
      · rw [Classical.choose_spec h']
      · rfl
    rw [eval_restrictVarsHom, heq, hdet_eq, hδ₀_fac]
    obtain ⟨w, hw_memA, hh_fac⟩ := hw_mem k'
    let uinv : A := (hv_unit.unit⁻¹ : Aˣ)
    have hh_eq : MvPolynomial.eval a₀ (hA k') = (q_elem * v) ^ 2 * (uinv ^ 2 * w) := by
      dsimp only [hA]
      rw [hh_fac]
      calc q_elem ^ 2 * w = q_elem ^ 2 * ((v * uinv) ^ 2 * w) := by simp [uinv]
        _ = (q_elem * v) ^ 2 * (uinv ^ 2 * w) := by ring
    rw [hh_eq]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.mul_mem_left J _ hw_memA)
  obtain ⟨_, ⟨b, ⟨hb_sol, hb_mem⟩, _⟩⟩ :=
    TauCeti.HenselianLocalRing.existsUnique_mvPolynomial_eval_eq_zero_of_det_nonZeroDivisors_of_le
      (J := J) hJ_le hdet_nzd hh_mem
  have hb_in_J : ∀ j : Fin r, b j - a₀ (μ j) ∈ J := fun j ↦
    Ideal.mul_le_right (hb_mem j)
  let a : Fin n → A := fun i ↦
    if h' : ∃ j : Fin r, μ j = i then b (Classical.choose h') else a₀ i
  have ha_sub_a₀ : ∀ i : Fin n, a i - a₀ i ∈ J := fun i ↦ by
    dsimp only [a]
    split_ifs with h'
    · have hj := hb_in_J (Classical.choose h')
      rwa [Classical.choose_spec h'] at hj
    · rw [sub_self]; exact J.zero_mem
  refine ⟨a, ?_, ha_sub_a₀⟩
  have ha_h : ∀ k' : Fin r, MvPolynomial.eval₂ algHom a (h k') = 0 := fun k' ↦ by
    have h1 : MvPolynomial.eval₂ algHom a (h k') = MvPolynomial.eval a (hA k') := by
      simp [hA, MvPolynomial.eval]
    rw [h1, ← eval_restrictVarsHom μ a₀ b (hA k')]
    exact hb_sol k'
  have has_ne : MvPolynomial.eval₂ algHom a s ≠ 0 := hs_ne_J a ha_sub_a₀
  intro i
  have hmul0 : MvPolynomial.eval₂ algHom a (s * F i) = 0 := by
    refine Submodule.span_induction ?_ (by simp)
      (fun p q _ _ hp hq ↦ by simp [hp, hq])
      (fun c' p _ hp ↦ by simp [smul_eq_mul, hp]) (hspan i)
    rintro _ ⟨k', rfl⟩
    exact ha_h k'
  rw [MvPolynomial.eval₂_mul] at hmul0
  exact (mul_eq_zero.mp hmul0).resolve_left has_ne

/-- Distinguished-Weierstrass step (`0 < e`): reduces `(d + 1)`-variable triangular equations
modulo `Q^2` and `Q` to `d` variables, applies the induction hypothesis at `d`, lifts via
Cramer–Bourbaki multivariable Hensel lifting, and cancels the non-unit factor by order
cancellation. -/
private lemma approx_step_distinguished {k : Type*} [Field k] {d m n r : ℕ}
    (ih : ∀ {m' n' : ℕ} (F' : Fin m' → MvPolynomial (Fin n') (MvPolynomial (Fin d) k))
      (y' : Fin n' → MvPowerSeries (Fin d) k),
      (∀ i : Fin m',
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (F' i) = 0) →
      ∀ N' : ℕ, ∃ a' : Fin n' → AlgPowSer k d,
        (∀ i : Fin m', MvPolynomial.eval₂
          (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d)) a' (F' i) = 0) ∧
        (∀ j : Fin n', (a' j : MvPowerSeries (Fin d) k) - y' j ∈
          maximalIdeal (MvPowerSeries (Fin d) k) ^ N'))
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (y : Fin n → MvPowerSeries (Fin (d + 1)) k)
    (μ : Fin r ↪ Fin n)
    (h : Fin r → MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (s : MvPolynomial (Fin n) (MvPolynomial (Fin (d + 1)) k))
    (hh_zero : ∀ j : Fin r,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0)
    (htri : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h j) = 0)
    (hΔ_reg : (MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k)) ≠ 0)
    (he_pos : 0 < ((MvPowerSeries.finSuccEquiv k d
      (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y
        (∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)))).map
          (residue (MvPowerSeries (Fin d) k))).order.toNat)
    (hs_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y s ≠ 0)
    (hspan : ∀ i : Fin m, s * F i ∈ Ideal.span (Set.range h))
    (c : ℕ) :
    ∃ a : Fin n → AlgPowSer k (d + 1),
      (∀ i : Fin m, MvPolynomial.eval₂
        (algebraMap (MvPolynomial (Fin (d + 1)) k) (AlgPowSer k (d + 1))) a (F i) = 0) ∧
      (∀ j : Fin n,
        (a j : MvPowerSeries (Fin (d + 1)) k) - y j ∈
          maximalIdeal (MvPowerSeries (Fin (d + 1)) k) ^ c) := by
  let R₀ := MvPolynomial (Fin (d + 1)) k
  let A := AlgPowSer k (d + 1)
  let B := MvPowerSeries (Fin (d + 1)) k
  let algHom : R₀ →+* A := algebraMap R₀ A
  let coeHom : R₀ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  let valA : A →+* B := A.val.toRingHom
  let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
  set e : ℕ := ((MvPowerSeries.finSuccEquiv k d
    (MvPolynomial.eval₂ coeHom y δ₀)).map (residue (MvPowerSeries (Fin d) k))).order.toNat
  obtain ⟨M_s, hs_notMem⟩ := exists_notMem_maximalIdeal_pow_of_ne_zero hs_ne
  let K : ℕ := max (max c M_s) 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hc_le : c ≤ K := le_trans (le_max_left c M_s) (le_max_left _ 1)
  have hMs_le : M_s ≤ K := le_trans (le_max_right c M_s) (le_max_left _ 1)
  have hKN : K ≤ K + 2 * e := Nat.le_add_right K (2 * e)
  obtain ⟨a₀, q_elem, v, ha₀_sub, hq_elem_notMem, _, hv_unit, hδ₀_fac, hq2_h⟩ :=
    approx_distinguished_approx_sol ih y μ h hh_zero hΔ_reg he_pos K
  have hq_elem_ne : q_elem ≠ 0 := fun h0 ↦
    hq_elem_notMem (by rw [h0, ZeroMemClass.coe_zero]; exact Ideal.zero_mem _)
  have hw_mem : ∀ k' : Fin r, ∃ w ∈ maximalIdeal A ^ K,
      MvPolynomial.eval a₀ (MvPolynomial.map algHom (h k')) = q_elem ^ 2 * w := by
    intro k'
    obtain ⟨w, hw_memB, hh_fac⟩ := hq2_h k'
    exact ⟨w, (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K w).mpr hw_memB, hh_fac⟩
  have hs_ne_J : ∀ a : Fin n → A, (∀ i : Fin n, a i - a₀ i ∈ maximalIdeal A ^ K) →
      MvPolynomial.eval₂ algHom a s ≠ 0 := by
    intro a ha_sub_a₀ h0
    have ha_sub_y : ∀ i : Fin n, (a i : B) - y i ∈ maximalIdeal B ^ K := fun i ↦ by
      have h1 : (a i : B) - (a₀ i : B) ∈ maximalIdeal B ^ K :=
        (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub_a₀ i)
      have h2 : (a₀ i : B) - y i ∈ maximalIdeal B ^ K :=
        Ideal.pow_le_pow_right hKN (ha₀_sub i)
      have hsum := Ideal.add_mem _ h1 h2
      have hadd : (a i : B) - (a₀ i : B) + ((a₀ i : B) - y i) = (a i : B) - y i := by ring
      rwa [hadd] at hsum
    have hval0 : MvPolynomial.eval₂ coeHom (fun j ↦ (a j : B)) s = 0 := by
      have h1 := congrArg valA h0
      rw [map_zero] at h1
      have heq := MvPolynomial.hom_eval₂ s algHom valA a
      rw [show valA.comp algHom = coeHom from rfl] at heq
      exact heq.symm.trans h1
    have hdiff := eval₂_sub_eval₂_mem_of_sub_mem coeHom (maximalIdeal B ^ K) ha_sub_y s
    rw [hval0, zero_sub, neg_mem_iff] at hdiff
    exact hs_notMem (Ideal.pow_le_pow_right hMs_le hdiff)
  obtain ⟨a, ha_sol, ha_sub⟩ := approx_hensel_abstract algHom F μ h s htri hspan a₀ q_elem v
    hq_elem_ne hv_unit hδ₀_fac hK_pos hw_mem hs_ne_J
  refine ⟨a, ha_sol, fun j ↦ ?_⟩
  have h1 : (a j : B) - (a₀ j : B) ∈ maximalIdeal B ^ K :=
    (mem_maximalIdeal_pow_iff_mvPowerSeries k (d + 1) K _).mp (ha_sub j)
  have h0 : (a₀ j : B) - y j ∈ maximalIdeal B ^ K :=
    Ideal.pow_le_pow_right hKN (ha₀_sub j)
  have hsum := Ideal.add_mem _ h1 h0
  have hadd : (a j : B) - (a₀ j : B) + ((a₀ j : B) - y j) = (a j : B) - y j := by ring
  rw [hadd] at hsum
  exact Ideal.pow_le_pow_right hc_le hsum

end ApproxSteps

section MainTheorem

/-- **Artin Approximation for `AlgPowSer`**:
Given a field `k` of characteristic `0`, a dimension `d : ℕ`, a finite system of polynomial
equations `F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k)`, a formal power series
solution `y : Fin n → MvPowerSeries (Fin d) k`, and a precision `c : ℕ`, there exists an
algebraic power series solution `a : Fin n → AlgPowSer k d` agreeing with `y` modulo
`maximalIdeal (MvPowerSeries (Fin d) k) ^ c`. -/
theorem exists_algPowSer_eval_eq_zero_of_mvPowerSeries
    (k : Type*) [Field k] [CharZero k] :
    ∀ (d : ℕ) {m n : ℕ}
      (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k))
      (y : Fin n → MvPowerSeries (Fin d) k),
      (∀ i : Fin m,
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (F i) = 0) →
      ∀ c : ℕ, ∃ a : Fin n → AlgPowSer k d,
        (∀ i : Fin m,
          MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin d) k) (AlgPowSer k d))
            a (F i) = 0) ∧
        (∀ j : Fin n,
          (a j : MvPowerSeries (Fin d) k) - y j ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ c)
  | 0, m, n, F, y, hy, c => by
    let a : Fin n → AlgPowSer k 0 := fun j ↦
      algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)
        (MvPolynomial.C (MvPowerSeries.constantCoeff (y j)))
    have ha_eq : ∀ j : Fin n, (a j : MvPowerSeries (Fin 0) k) = y j := fun j ↦ by
      ext α
      have hα : α = 0 := Subsingleton.elim α 0
      subst hα
      change MvPowerSeries.constantCoeff
          ((MvPolynomial.C (MvPowerSeries.constantCoeff (y j)) : MvPolynomial (Fin 0) k) :
            MvPowerSeries (Fin 0) k) =
        MvPowerSeries.constantCoeff (y j)
      simp [MvPolynomial.coe_C]
    refine ⟨a, fun i ↦ ?_, fun j ↦ by rw [ha_eq j, sub_self]; exact Ideal.zero_mem _⟩
    apply Subtype.ext
    change ((MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) a (F i) :
        AlgPowSer k 0) : MvPowerSeries (Fin 0) k) = 0
    have hhom := MvPolynomial.hom_eval₂ (F i)
      (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) (AlgPowSer k 0).val.toRingHom a
    rw [show (AlgPowSer k 0).val.toRingHom.comp
        (algebraMap (MvPolynomial (Fin 0) k) (AlgPowSer k 0)) =
        MvPolynomial.coeToMvPowerSeries.ringHom from rfl] at hhom
    change (AlgPowSer k 0).val.toRingHom _ = 0
    rw [hhom]
    have hfun : (fun j ↦ (AlgPowSer k 0).val.toRingHom (a j)) = y := funext ha_eq
    rw [hfun]
    exact hy i
  | d + 1, m, n, F, y, hy, c => by
    let R₀ := MvPolynomial (Fin (d + 1)) k
    let B := MvPowerSeries (Fin (d + 1)) k
    let Bd := MvPowerSeries (Fin d) k
    let evY : MvPolynomial (Fin n) R₀ →+* B :=
      MvPolynomial.eval₂Hom MvPolynomial.coeToMvPowerSeries.ringHom y
    let P : Ideal (MvPolynomial (Fin n) R₀) := RingHom.ker evY
    have hP_prime : P.IsPrime := RingHom.ker_isPrime evY
    have hmemP : ∀ i : Fin m, F i ∈ P := fun i ↦ RingHom.mem_ker.mpr (hy i)
    obtain ⟨r, μ, h, s, hh_mem, htri, hdiag, hs_notMem, hspanP⟩ :=
      exists_triangular_jacobian_of_prime
        MvPolynomial.coeToMvPowerSeries.ringHom
        (MvPolynomial.coe_injective (R := k) (σ := Fin (d + 1))) y
    let δ₀ : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h j)
    have hδ₀_notMem : δ₀ ∉ P := fun hmem ↦ by
      obtain ⟨j, _, hj⟩ := (hP_prime.prod_mem_iff).mp hmem
      exact hdiag j hj
    have hδ₀_ne : evY δ₀ ≠ 0 := fun h0 ↦ hδ₀_notMem (RingHom.mem_ker.mpr h0)
    have hs_ne : evY s ≠ 0 := fun h0 ↦ hs_notMem (RingHom.mem_ker.mpr h0)
    have hδ_ne : evY (s * δ₀) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hs_ne hδ₀_ne
    obtain ⟨csh, m_ord, hm_ord⟩ :=
      exists_shear_constantCoeff_finSuccEquiv_ne_zero k d hδ_ne
    let shPoly := (shearPolyHom k d csh).toRingHom
    let F' : Fin m → MvPolynomial (Fin n) R₀ := fun i ↦ MvPolynomial.map shPoly (F i)
    let h' : Fin r → MvPolynomial (Fin n) R₀ := fun j ↦ MvPolynomial.map shPoly (h j)
    let s' : MvPolynomial (Fin n) R₀ := MvPolynomial.map shPoly s
    let y' : Fin n → B := fun j ↦ shearPS k d csh (y j)
    have hh'_zero : ∀ j : Fin r,
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' (h' j) = 0 := fun j ↦ by
      have hj : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (h j) = 0 :=
        RingHom.mem_ker.mp (hh_mem j)
      rw [eval₂_shearPS, hj, map_zero]
    have htri' : ∀ j j' : Fin r, j.1 < j'.1 → MvPolynomial.pderiv (μ j') (h' j) = 0 :=
      fun j j' hlt ↦ by rw [MvPolynomial.pderiv_map, htri j j' hlt, map_zero]
    let δ₀' : MvPolynomial (Fin n) R₀ := ∏ j : Fin r, MvPolynomial.pderiv (μ j) (h' j)
    have hδ₀'_eq : δ₀' = MvPolynomial.map shPoly δ₀ := by
      simp only [δ₀', δ₀, map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ MvPolynomial.pderiv_map
    have hs'_ne : MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s' ≠ 0 := by
      rw [eval₂_shearPS]
      exact fun h0 ↦ hs_ne ((shearPS k d csh).injective (h0.trans (map_zero _).symm))
    have hspan' : ∀ i : Fin m, s' * F' i ∈ Ideal.span (Set.range h') := fun i ↦ by
      have hmap : MvPolynomial.map shPoly (s * F i) ∈ Ideal.span (Set.range h') := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspanP (F i) (hmemP i))
        · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨j, rfl⟩
        · rw [map_zero]; exact Ideal.zero_mem _
        · intro p₁ p₂ _ _ hp₁ hp₂; rw [map_add]; exact Ideal.add_mem _ hp₁ hp₂
        · intro c' p _ hp; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hp
      rwa [map_mul] at hmap
    let Δ_y' : B := MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' δ₀'
    let Δ_PS' : PowerSeries Bd := MvPowerSeries.finSuccEquiv k d Δ_y'
    have hΔ_reg : Δ_PS'.map (residue Bd) ≠ 0 := by
      have hprod_ne : (MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀)))).map
          (residue Bd) ≠ 0 := by
        intro h0
        have hm := congrArg (PowerSeries.coeff m_ord) h0
        rw [PowerSeries.coeff_map, map_zero] at hm
        have hconst : MvPowerSeries.constantCoeff
            (PowerSeries.coeff m_ord
              (MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀))))) = 0 := by
          have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hm
          rwa [MvPowerSeries.mem_maximalIdeal_iff_constantCoeff, maximalIdeal_eq_bot,
            Ideal.mem_bot] at hmem
        exact hm_ord hconst
      have hfac : MvPowerSeries.finSuccEquiv k d (shearPS k d csh (evY (s * δ₀))) =
          MvPowerSeries.finSuccEquiv k d
            (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s') * Δ_PS' := by
        have h1 : shearPS k d csh (evY (s * δ₀)) =
            MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y' s' * Δ_y' := by
          change shearPS k d csh
              (MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (s * δ₀)) = _
          rw [MvPolynomial.eval₂_mul, map_mul, ← eval₂_shearPS, ← eval₂_shearPS,
            ← hδ₀'_eq]
        rw [h1, map_mul]
      rw [hfac, map_mul] at hprod_ne
      exact right_ne_zero_of_mul hprod_ne
    have hstep' : ∃ a' : Fin n → AlgPowSer k (d + 1),
        (∀ i : Fin m,
          MvPolynomial.eval₂ (algebraMap R₀ (AlgPowSer k (d + 1))) a' (F' i) = 0) ∧
        (∀ j : Fin n, (a' j : B) - y' j ∈ maximalIdeal B ^ c) := by
      rcases Nat.eq_zero_or_pos (Δ_PS'.map (residue Bd)).order.toNat with he0 | he_pos
      · have hunit : MvPowerSeries.constantCoeff Δ_y' ≠ 0 := by
          have hcoeff0 : PowerSeries.coeff 0 (Δ_PS'.map (residue Bd)) ≠ 0 :=
            he0 ▸ PowerSeries.coeff_order hΔ_reg
          rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at hcoeff0
          intro hconst
          apply hcoeff0
          rw [IsLocalRing.residue_eq_zero_iff, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff]
          have heq : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff Δ_PS') =
              MvPowerSeries.constantCoeff Δ_y' := by
            rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
              MvPowerSeries.coeff_coeff_finSuccEquiv,
              Finsupp.cons_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
          rw [heq, hconst]
          exact Ideal.zero_mem _
        exact approx_step_unit F' y' μ h' s' hh'_zero htri' hunit hs'_ne hspan' c
      · exact approx_step_distinguished
          (exists_algPowSer_eval_eq_zero_of_mvPowerSeries k d)
          F' y' μ h' s' hh'_zero htri' hΔ_reg he_pos hs'_ne hspan' c
    obtain ⟨a', ha'_sol, ha'_sub⟩ := hstep'
    refine ⟨fun j ↦ (algShear k d csh).symm (a' j), fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [eval₂_algShear_symm, ha'_sol i, map_zero]
    · have hsub : ((algShear k d csh).symm (a' j) : B) - y j =
          (shearPS k d csh).symm ((a' j : B) - y' j) := by
        rw [map_sub, coe_algShear_symm,
          show (shearPS k d csh).symm (y' j) = y j from (shearPS k d csh).symm_apply_apply (y j)]
      rw [hsub]
      exact shearPS_symm_mem_maximalIdeal_pow k (d := d) csh c (ha'_sub j)
end MainTheorem
end BigCohenMacaulay
