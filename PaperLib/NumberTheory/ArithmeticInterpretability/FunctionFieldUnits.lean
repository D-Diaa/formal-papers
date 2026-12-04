module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FunctionFieldSplit

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Norm-One Units of Rank One in Function-Field Quadratic Orders

Given a quadratic extension $L = K(\theta)$ of a function field $K / \mathbb{F}_p(t)$ ($p$ prime)
with involution $\sigma(\theta) = -a - \theta$ ($a, b \in \mathcal{O}_K$) splitting a single
infinity place $v_1$ into $w_1 \neq w_1'$ (with equal ramification indices and inertia degrees over
$\mathbb{F}_p[t^{-1}]$) and fixing all other infinity places of $L$, this module proves that the
norm-one unit group
$$U_1 = \{ u \in \mathcal{O}_K[\theta]^\times : u \cdot \sigma(u) = 1 \}$$
has rank $1$:
- the valuation homomorphism $u \mapsto w_1(u)$ has finite kernel $K_{\mathrm{tors}}$;
- by an elementary pigeonhole argument on bounded-degree $\mathbb{F}_p[t]$-combinations of a basis
  of $\mathcal{O}_K[\theta]$, there exists $u \in U_1$ with $w_1(u) > 1$;
- hence there exist $\varepsilon_1 \in U_1$ with $w_1(\varepsilon_1) > 1$ and
  $q_{\mathrm{tors}} > 0$ such that for every multiple $M$ of $q_{\mathrm{tors}}$, the set of
  $M$-th powers of norm-one elements of $\mathcal{O}_K[\theta]$ equals
  $\langle \varepsilon_1^M \rangle$.

## Main declarations

- `FirstOrder.Ring.exists_fundamental_normOne_unit`
-/

@[expose] public section

namespace FirstOrder.Ring

open Polynomial IsDedekindDomain

/-! ### Basic arithmetic of `infPolySubring p` and finite quotients of `𝔽_p[X]`-orders -/

private lemma isPrincipalIdealRing_infPolySubring (p : ℕ) [Fact p.Prime] :
    IsPrincipalIdealRing (infPolySubring p) := by
  let e := infPolyEquiv p
  refine ⟨fun I ↦ ?_⟩
  obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal (Ideal.comap e.toRingHom I)).principal
  refine ⟨⟨e r, le_antisymm ?_ ?_⟩⟩
  · intro x hx
    have hmem : e.symm x ∈ Ideal.comap e.toRingHom I := by
      change e (e.symm x) ∈ I; simpa using hx
    rw [hr, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [Submodule.mem_span_singleton]
    exact ⟨e c, by simpa [smul_eq_mul, map_mul] using congrArg e hc⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    have hr' : r ∈ Ideal.comap e.toRingHom I := hr.symm ▸ Ideal.subset_span (Set.mem_singleton r)
    exact hr'

private lemma cardQuot_span_infPolyUInf (p : ℕ) [Fact p.Prime] :
    (Ideal.span {infPolyUInf p} : Ideal (infPolySubring p)).cardQuot = p :=
  cardQuot_span_infPolyUInf_eq p

private lemma intValuation_infPolyUInf_eq (p : ℕ) [Fact p.Prime]
    [IsDedekindDomain (infPolySubring p)] :
    let pInf : HeightOneSpectrum (infPolySubring p) :=
      { asIdeal := Ideal.span {infPolyUInf p}
        isPrime := prime_span_infPolyUInf p
        ne_bot := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact infPolyUInf_ne_zero p }
    pInf.intValuation (infPolyUInf p) = WithZero.exp (-1 : ℤ) := by
  intro pInf
  have hle : pInf.intValuation (infPolyUInf p) ≤ WithZero.exp (-(1 : ℕ) : ℤ) :=
    (pInf.intValuation_le_pow_iff_mem _ 1).mpr (by simp [pInf])
  have hge : ¬ pInf.intValuation (infPolyUInf p) ≤ WithZero.exp (-(2 : ℕ) : ℤ) := by
    rw [pInf.intValuation_le_pow_iff_mem]
    intro hmem
    rw [show pInf.asIdeal ^ 2 = Ideal.span {(infPolyUInf p) ^ 2} by
      simp [pInf, Ideal.span_singleton_pow]] at hmem
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    have h1u : 1 = infPolyUInf p * c := by
      apply mul_left_cancel₀ (infPolyUInf_ne_zero p)
      linear_combination hc
    have hu_unit : IsUnit (infPolyUInf p) := isUnit_iff_exists_inv.mpr ⟨c, h1u.symm⟩
    exact (prime_span_infPolyUInf p).ne_top ((Ideal.span_singleton_eq_top).mpr hu_unit)
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp
    (pInf.intValuation_ne_zero (infPolyUInf p) (infPolyUInf_ne_zero p))
  rw [← hm] at hle hge ⊢
  have hm1 : Multiplicative.toAdd m ≤ -1 := WithZero.exp_le_exp.mp hle
  have hm2 : ¬ Multiplicative.toAdd m ≤ -2 := fun h ↦ hge (WithZero.exp_le_exp.mpr h)
  have hmeq : Multiplicative.toAdd m = -1 := by omega
  exact congrArg WithZero.exp hmeq

private lemma mul_infPolyUInf_pow_mem_infPolySubring (p : ℕ) [Fact p.Prime] (n : ℕ)
    (P : Polynomial (ZMod p)) (hdeg : ∀ k, n ≤ k → P.coeff k = 0) :
    (infPolyUInf p : FractionRing (Polynomial (ZMod p))) ^ n *
        algebraMap (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) P ∈
      infPolySubring p := by
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  have hP_sum : P = ∑ k ∈ Finset.range n, Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    ext j
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < n
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hne
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    · rw [Finset.sum_eq_zero]
      · exact hdeg j (by omega)
      · intro k hk
        have hne : j ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  rw [hP_sum, map_sum, Finset.mul_sum]
  refine Subring.sum_mem (infPolySubring p) fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hterm : (infPolyUInf p : F) ^ n *
      algebraMap A F (Polynomial.C (P.coeff k) * Polynomial.X ^ k) =
      infPolyHom p (Polynomial.C (P.coeff k)) * (infPolyUInf p : F) ^ (n - k) := by
    rw [map_mul, map_pow, infPolyHom_C, infPolyUInf_val]
    change (polyVar p)⁻¹ ^ n * (algebraMap A F (Polynomial.C (P.coeff k)) * (polyVar p) ^ k) =
      algebraMap A F (Polynomial.C (P.coeff k)) * (polyVar p)⁻¹ ^ (n - k)
    have hsplit : n = (n - k) + k := by omega
    conv_lhs => rw [hsplit, pow_add]
    have hinv : (polyVar p)⁻¹ ^ k * (polyVar p) ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (polyVar_ne_zero p), one_pow]
    calc (polyVar p)⁻¹ ^ (n - k) * (polyVar p)⁻¹ ^ k *
            (algebraMap A F (Polynomial.C (P.coeff k)) * (polyVar p) ^ k)
        = algebraMap A F (Polynomial.C (P.coeff k)) * (polyVar p)⁻¹ ^ (n - k) *
            ((polyVar p)⁻¹ ^ k * (polyVar p) ^ k) := by ring
      _ = algebraMap A F (Polynomial.C (P.coeff k)) * (polyVar p)⁻¹ ^ (n - k) := by
          rw [hinv, mul_one]
  rw [hterm]
  exact Subring.mul_mem _ ⟨Polynomial.C (P.coeff k), rfl⟩
    (Subring.pow_mem _ (infPolyUInf p).2 (n - k))

private lemma finite_polyZMod_quotient_span (p : ℕ) [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : g ≠ 0) :
    Finite (Polynomial (ZMod p) ⧸ Ideal.span {g}) := by
  let d := g.natDegree
  let toQuot : (Fin (d + 1) → ZMod p) → Polynomial (ZMod p) ⧸ Ideal.span {g} := fun c ↦
    Ideal.Quotient.mk (Ideal.span {g}) (∑ i : Fin (d + 1), Polynomial.monomial i.1 (c i))
  refine Finite.of_surjective toQuot fun y ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  let r := f % g
  have hr_eq : Ideal.Quotient.mk (Ideal.span {g}) r = Ideal.Quotient.mk (Ideal.span {g}) f := by
    rw [Ideal.Quotient.eq]
    have hdiv : f - r = g * (f / g) := by
      have h := EuclideanDomain.div_add_mod f g
      dsimp only [r]; linear_combination -h
    rw [show r - f = -(f - r) by ring, hdiv]
    exact (Ideal.span {g}).neg_mem (Ideal.mem_span_singleton.mpr ⟨f / g, rfl⟩)
  refine ⟨fun i ↦ r.coeff i.1, ?_⟩
  have hr_sum : ∑ i : Fin (d + 1), Polynomial.monomial i.1 (r.coeff i.1) = r := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < d + 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hne
        have hne' : j.1 ≠ k := fun h ↦ hne (Fin.ext h)
        simp [Polynomial.coeff_monomial, hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · symm
        by_cases hr0 : r = 0
        · simp [hr0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hlt : r.natDegree < g.natDegree := Polynomial.natDegree_mod_lt f (by
            intro hdeg
            have hunit : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr
              (by rw [Polynomial.degree_eq_natDegree hg, hdeg]; rfl)
            have h0 : r = 0 := by
              rw [show r = f % g from rfl]
              exact EuclideanDomain.mod_eq_zero.mpr hunit.dvd
            exact hr0 h0)
          omega
      · intro j _
        have hne' : j.1 ≠ k := by omega
        simp [Polynomial.coeff_monomial, hne']
  dsimp only [toQuot]
  rw [hr_sum, hr_eq]

private lemma finite_quotient_span_of_finite_over_poly (p : ℕ) [Fact p.Prime]
    {B : Type*} [CommRing B] [IsDomain B] [Algebra (Polynomial (ZMod p)) B]
    (hinj : Function.Injective (algebraMap (Polynomial (ZMod p)) B))
    [Module.Finite (Polynomial (ZMod p)) B] {g : B} (hg : g ≠ 0) :
    Finite (B ⧸ Ideal.span {g}) := by
  classical
  let A := Polynomial (ZMod p)
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hg_int : IsIntegral A g := Algebra.IsIntegral.isIntegral g
  have : Module.IsTorsionFree A B := Module.IsTorsionFree.of_smul_eq_zero fun r x h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr ↦ hinj (hr.trans (map_zero _).symm)) id
  let P : Polynomial A := minpoly A g
  have hP_eval : Polynomial.aeval g P = 0 := minpoly.aeval A g
  have hP_ne0 : P ≠ 0 := minpoly.ne_zero hg_int
  have hP_c0_ne : P.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hQ_eval : g * Polynomial.aeval g Q = 0 := by
      have h := congrArg (Polynomial.aeval g) hQ
      simp only [hP_eval, map_mul, Polynomial.aeval_X] at h
      exact h.symm
    have hQg : Polynomial.aeval g Q = 0 := (mul_eq_zero.mp hQ_eval).resolve_left hg
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hQ, h0, mul_zero])
    have hle : P.degree ≤ Q.degree := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hQ_ne0 hQg
    have hdeg_lt : Q.degree < P.degree := by
      rw [hQ, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hQ_ne0]
      exact_mod_cast (show Q.natDegree < 1 + Q.natDegree by omega)
    exact not_lt_of_ge hle hdeg_lt
  have hc0_mem : algebraMap A B (P.coeff 0) ∈ Ideal.span {g} := by
    have hsplit : P = Polynomial.C (P.coeff 0) + Polynomial.X * P.divX := by
      ext n
      cases n with
      | zero => simp
      | succ n => simp [Polynomial.coeff_X_mul, Polynomial.coeff_divX]
    have hev := congrArg (Polynomial.aeval g) hsplit
    rw [hP_eval, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
    have heq : algebraMap A B (P.coeff 0) = g * (-(Polynomial.aeval g P.divX)) := by
      linear_combination -hev
    rw [heq]
    exact Ideal.mem_span_singleton.mpr ⟨-(Polynomial.aeval g P.divX), rfl⟩
  have hfin_A : Finite (A ⧸ Ideal.span {P.coeff 0}) :=
    finite_polyZMod_quotient_span p hP_c0_ne
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := B)
  let toQuot : (S → A ⧸ Ideal.span {P.coeff 0}) → B ⧸ Ideal.span {g} := fun f ↦
    Ideal.Quotient.mk (Ideal.span {g}) (∑ s : S, (Quotient.out (f s)) • s.1)
  refine Finite.of_surjective toQuot fun y ↦ ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hb_span : b ∈ Submodule.span A (S : Set B) := hS.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_finset] at hb_span
  obtain ⟨c, hc_supp, hc_sum⟩ := hb_span
  refine ⟨fun s ↦ Ideal.Quotient.mk (Ideal.span {P.coeff 0}) (c s.1), ?_⟩
  dsimp only [toQuot]
  rw [← hc_sum, Ideal.Quotient.eq]
  have hsum_eq : ∑ x ∈ S, c x • x = ∑ s : S, c s.1 • s.1 := (Finset.sum_coe_sort S _).symm
  rw [hsum_eq, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun s _ ↦ ?_
  rw [← sub_smul]
  have hdiff : Quotient.out (Ideal.Quotient.mk (Ideal.span {P.coeff 0}) (c s.1)) - c s.1 ∈
      Ideal.span {P.coeff 0} := Ideal.Quotient.eq.mp (Quotient.out_eq _)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hdiff
  rw [hq, Algebra.smul_def, map_mul, mul_assoc]
  exact Ideal.mul_mem_right _ _ hc0_mem

private lemma exists_basis_of_finite_quad_ring {A F D B L : Type*}
    [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [CommRing D] [Algebra A D] [Module.Finite A D]
    [CommRing B] [IsDomain B] [Algebra D B]
    [Field L] [Algebra F L] [Algebra A L] [IsScalarTower A F L]
    [Algebra B L] [IsFractionRing B L]
    [Algebra A B]
    (hAB_eq : ∀ r : A, algebraMap A B r = algebraMap D B (algebraMap A D r))
    (hBL_eq : ∀ r : A, algebraMap B L (algebraMap A B r) = algebraMap A L r)
    (θB : B)
    (hsurj : Function.Surjective fun q : D × D ↦ algebraMap D B q.1 + algebraMap D B q.2 * θB) :
    ∃ m : ℕ, Nonempty (Module.Basis (Fin m) A B) ∧ m = Module.finrank F L ∧
      Module.Finite A B ∧ Function.Injective (algebraMap A B) := by
  classical
  have : IsScalarTower A D B := IsScalarTower.of_algebraMap_eq hAB_eq
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun r ↦ (hBL_eq r).symm
  have : Module.Finite D B := by
    refine Module.Finite.of_fg_top ⟨({1, θB} : Finset B), top_unique fun x _ ↦ ?_⟩
    obtain ⟨⟨u, v⟩, huv⟩ := hsurj x
    rw [← huv]
    refine Submodule.add_mem _ ?_ ?_
    · rw [show algebraMap D B u = u • (1 : B) by simp [Algebra.smul_def]]
      exact Submodule.smul_mem _ u (Submodule.subset_span (by simp))
    · rw [show algebraMap D B v * θB = v • θB by simp [Algebra.smul_def]]
      exact Submodule.smul_mem _ v (Submodule.subset_span (by simp))
  have hfinAB : Module.Finite A B := Module.Finite.trans D B
  have hAB_inj : Function.Injective (algebraMap A B) := by
    intro r₁ r₂ h
    have hL : algebraMap A L r₁ = algebraMap A L r₂ := by
      rw [← hBL_eq, ← hBL_eq, h]
    rw [IsScalarTower.algebraMap_apply A F L, IsScalarTower.algebraMap_apply A F L] at hL
    exact IsFractionRing.injective A F ((algebraMap F L).injective hL)
  have : Module.IsTorsionFree A B := Module.IsTorsionFree.of_smul_eq_zero fun r x h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr ↦ hAB_inj (hr.trans (map_zero _).symm)) id
  obtain ⟨m, bB⟩ : Σ m, Module.Basis (Fin m) A B := Module.basisOfFiniteTypeTorsionFree'
  have hm_eq : m = Module.finrank F L := by
    rw [IsFractionRing.finrank_eq A F B L, Module.finrank_eq_card_basis bB, Fintype.card_fin]
  exact ⟨m, ⟨bB⟩, hm_eq, hfinAB, hAB_inj⟩

/-! ### Abstract helpers for basis injectivity, infinity places, and unit extraction -/

private lemma polyBasis_eval_injective {p m : ℕ} {B : Type*} [CommRing B]
    [Algebra (Polynomial (ZMod p)) B] (bB : Module.Basis (Fin m) (Polynomial (ZMod p)) B)
    (n : ℕ) :
    Function.Injective fun c : Fin m → Fin n → ZMod p ↦
      ∑ j : Fin m, (∑ k : Fin n, Polynomial.monomial k.1 (c j k)) • bB j := by
  intro c₁ c₂ h
  ext j k
  have hsum : ∑ i : Fin m, ((∑ r : Fin n, Polynomial.monomial r.1 (c₁ i r)) -
      (∑ r : Fin n, Polynomial.monomial r.1 (c₂ i r))) • bB i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have hj : (∑ r : Fin n, Polynomial.monomial r.1 (c₁ j r)) =
      ∑ r : Fin n, Polynomial.monomial r.1 (c₂ j r) :=
    sub_eq_zero.mp (linearIndependent_iff'.mp bB.linearIndependent Finset.univ _ hsum j
      (Finset.mem_univ j))
  have hk := congrArg (fun P : Polynomial (ZMod p) ↦ P.coeff k.1) hj
  have hcoeff : ∀ c : Fin n → ZMod p,
      (∑ r : Fin n, Polynomial.monomial r.1 (c r)).coeff k.1 = c k := fun c ↦ by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro i _ hne
      have hne' : i.1 ≠ k.1 := fun he ↦ hne (Fin.ext he)
      simp [Polynomial.coeff_monomial, hne']
    · intro hm; exact absurd (Finset.mem_univ k) hm
  rwa [hcoeff (c₁ j), hcoeff (c₂ j)] at hk

private lemma inf_places_ramification_data (p : ℕ)
    {Ainf F Oinf L : Type*}
    [CommRing Ainf] [IsDedekindDomain Ainf]
    [Field F] [Algebra Ainf F] [IsFractionRing Ainf F]
    [CommRing Oinf] [IsDedekindDomain Oinf]
    [Field L] [Algebra F L]
    [Algebra Ainf Oinf] [Algebra Oinf L] [Algebra Ainf L]
    [IsFractionRing Oinf L]
    [IsScalarTower Ainf F L] [IsScalarTower Ainf Oinf L]
    [Module.Finite Ainf Oinf]
    (uInf : Ainf) (hu_ne : uInf ≠ 0)
    (hp_prime : (Ideal.span {uInf} : Ideal Ainf).IsPrime)
    (hp_card : (Ideal.span {uInf} : Ideal Ainf).cardQuot = p)
    (hp_val : (HeightOneSpectrum.mk (Ideal.span {uInf}) hp_prime
      (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hu_ne)).intValuation uInf =
      WithZero.exp (-1 : ℤ)) :
    ∃ SinfL : Finset (HeightOneSpectrum Oinf),
      (∀ w : HeightOneSpectrum Oinf, w ∈ SinfL ↔ algebraMap Ainf Oinf uInf ∈ w.asIdeal) ∧
      (∑ w ∈ SinfL, w.asIdeal.ramificationIdx Ainf * w.asIdeal.inertiaDeg Ainf =
        Module.finrank F L) ∧
      (∀ w ∈ SinfL, 0 < w.asIdeal.ramificationIdx Ainf) ∧
      (∀ w ∈ SinfL, 0 < w.asIdeal.inertiaDeg Ainf) ∧
      (∀ w ∈ SinfL, w.valuation L (algebraMap Ainf L uInf) =
        WithZero.exp (-(w.asIdeal.ramificationIdx Ainf : ℤ))) ∧
      (∀ w ∈ SinfL, ∀ k : ℕ,
        Nat.card (Oinf ⧸ w.asIdeal ^ k) = p ^ (k * w.asIdeal.inertiaDeg Ainf)) := by
  classical
  have hAO_inj : Function.Injective (algebraMap Ainf Oinf) := by
    intro r₁ r₂ h
    have hL : algebraMap Ainf L r₁ = algebraMap Ainf L r₂ := by
      rw [IsScalarTower.algebraMap_apply Ainf Oinf L, IsScalarTower.algebraMap_apply Ainf Oinf L, h]
    rw [IsScalarTower.algebraMap_apply Ainf F L, IsScalarTower.algebraMap_apply Ainf F L] at hL
    exact IsFractionRing.injective Ainf F ((algebraMap F L).injective hL)
  let uInfO : Oinf := algebraMap Ainf Oinf uInf
  have huInfO_ne : uInfO ≠ 0 := fun h0 ↦ hu_ne (hAO_inj (h0.trans (map_zero _).symm))
  have hSfin : {w : HeightOneSpectrum Oinf | uInfO ∈ w.asIdeal}.Finite :=
    finite_heightOneSpectrum_containing huInfO_ne
  let SinfL : Finset (HeightOneSpectrum Oinf) := hSfin.toFinset
  have hmemS : ∀ w : HeightOneSpectrum Oinf, w ∈ SinfL ↔ uInfO ∈ w.asIdeal := fun w ↦ by
    simp [SinfL]
  let pInf : HeightOneSpectrum Ainf :=
    { asIdeal := Ideal.span {uInf}
      isPrime := hp_prime
      ne_bot := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hu_ne }
  have hpInf_max : pInf.asIdeal.IsMaximal := pInf.isMaximal
  have hw_over : ∀ w ∈ SinfL, w.asIdeal.LiesOver pInf.asIdeal := fun w hw ↦ by
    refine ⟨le_antisymm ?_ ?_⟩
    · rw [show pInf.asIdeal = Ideal.span {uInf} from rfl, Ideal.span_singleton_le_iff_mem]
      exact (hmemS w).mp hw
    · have hcp : (Ideal.comap (algebraMap Ainf Oinf) w.asIdeal).IsPrime := Ideal.comap_isPrime _ _
      exact (hpInf_max.eq_of_le hcp.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr ((hmemS w).mp hw))).ge
  have : Module.IsTorsionFree Ainf Oinf := Module.IsTorsionFree.of_smul_eq_zero fun r x h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr ↦ hAO_inj (hr.trans (map_zero _).symm)) id
  let eOver : SinfL ≃ pInf.asIdeal.primesOver Oinf :=
    { toFun := fun w ↦ ⟨w.1.asIdeal, w.1.isPrime, hw_over w.1 w.2⟩
      invFun := fun q ↦ ⟨⟨q.1, q.2.1, fun hbot ↦ by
        have hmem : uInf ∈ Ideal.comap (algebraMap Ainf Oinf) q.1 := by
          have ho := q.2.2.over
          change uInf ∈ Ideal.under Ainf q.1
          rw [← ho]
          exact Ideal.subset_span (Set.mem_singleton _)
        rw [hbot, Ideal.mem_comap, Ideal.mem_bot] at hmem
        exact huInfO_ne hmem⟩, (hmemS _).mpr (by
          have ho := q.2.2.over
          have hmem : uInf ∈ Ideal.comap (algebraMap Ainf Oinf) q.1 := by
            change uInf ∈ Ideal.under Ainf q.1
            rw [← ho]
            exact Ideal.subset_span (Set.mem_singleton _)
          exact hmem)⟩
      left_inv := fun w ↦ Subtype.ext (HeightOneSpectrum.ext rfl)
      right_inv := fun q ↦ Subtype.ext rfl }
  let _ : Fintype (pInf.asIdeal.primesOver Oinf) := Fintype.ofEquiv SinfL eOver
  have hsum_ef : ∑ w ∈ SinfL, w.asIdeal.ramificationIdx Ainf * w.asIdeal.inertiaDeg Ainf =
      Module.finrank F L := by
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := Ainf) (S := Oinf)
      (p := pInf.asIdeal)
    rw [← IsFractionRing.finrank_eq Ainf F Oinf L] at hsum
    rw [← hsum, ← Finset.sum_coe_sort SinfL]
    exact Fintype.sum_equiv eOver _ _ (fun _ ↦ rfl)
  have he_pos : ∀ w ∈ SinfL, 0 < w.asIdeal.ramificationIdx Ainf := fun w hw ↦ by
    have : w.asIdeal.LiesOver pInf.asIdeal := hw_over w hw
    exact Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal pInf.ne_bot
  have hf_pos : ∀ w ∈ SinfL, 0 < w.asIdeal.inertiaDeg Ainf := fun w hw ↦ by
    have : w.asIdeal.LiesOver pInf.asIdeal := hw_over w hw
    exact Ideal.inertiaDeg_pos w.asIdeal Ainf
  have hval_uInf : ∀ w ∈ SinfL,
      w.valuation L (algebraMap Ainf L uInf) =
        WithZero.exp (-(w.asIdeal.ramificationIdx Ainf : ℤ)) := fun w hw ↦ by
    have : w.asIdeal.LiesOver pInf.asIdeal := hw_over w hw
    have h1 := HeightOneSpectrum.intValuation_liesOver pInf w uInf
    rw [IsScalarTower.algebraMap_apply Ainf Oinf L, w.valuation_of_algebraMap, ← h1, hp_val,
      ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; ring
  have hcard_pow : ∀ w ∈ SinfL, ∀ k : ℕ,
      Nat.card (Oinf ⧸ w.asIdeal ^ k) = p ^ (k * w.asIdeal.inertiaDeg Ainf) := fun w hw k ↦ by
    have : w.asIdeal.LiesOver pInf.asIdeal := hw_over w hw
    have : w.asIdeal.IsMaximal := w.isMaximal
    change (w.asIdeal ^ k).cardQuot = p ^ (k * w.asIdeal.inertiaDeg Ainf)
    rw [cardQuot_pow_of_prime w.ne_bot,
      ← Ideal.cardQuot_pow_inertiaDeg pInf.asIdeal w.asIdeal,
      show pInf.asIdeal.cardQuot = p from hp_card, ← pow_mul, mul_comm _ k]
  exact ⟨SinfL, hmemS, hsum_ef, he_pos, hf_pos, hval_uInf, hcard_pow⟩

private lemma exists_normOne_unit_from_pigeonhole_core (p : ℕ) [Fact p.Prime]
    {Oinf B L : Type*}
    [CommRing Oinf] [IsDedekindDomain Oinf]
    [CommRing B] [IsDomain B]
    [Field L] [Algebra Oinf L] [IsFractionRing Oinf L]
    (embB : B →+* L) (hB_inj : Function.Injective embB)
    (σB : B →+* B) (σ : L ≃+* L) (hσ : ∀ x : B, embB (σB x) = σ (embB x))
    (uInfL : L)
    (SinfL : Finset (HeightOneSpectrum Oinf))
    (w₁ w₁' : HeightOneSpectrum Oinf)
    (hw₁S : w₁ ∈ SinfL) (hw₁'S : w₁' ∈ SinfL)
    (hw₁'_val : ∀ x : L, w₁'.valuation L x = w₁.valuation L (σ x))
    (eW fW : HeightOneSpectrum Oinf → ℕ)
    (he_pos : ∀ w ∈ SinfL, 0 < eW w)
    (hval_uInf : ∀ w ∈ SinfL, w.valuation L uInfL = WithZero.exp (-(eW w : ℤ)))
    (hcard_pow : ∀ w ∈ SinfL, ∀ k : ℕ, Nat.card (Oinf ⧸ w.asIdeal ^ k) = p ^ (k * fW w))
    (hval_out : ∀ x : B, ∀ w : HeightOneSpectrum Oinf, w ∉ SinfL → w.valuation L (embB x) ≤ 1)
    (hzero_inter : ∀ x : B, (∀ w : HeightOneSpectrum Oinf, w.valuation L (embB x) ≤ 1) →
      w₁.valuation L (embB x) < 1 → x = 0)
    (hfin_quot : ∀ g : B, g ≠ 0 → Finite (B ⧸ Ideal.span {g}))
    (C₀ C_big : ℕ)
    (hpigeon : ∀ n : ℕ, C_big ≤ n →
      ∃ x : B, x ≠ 0 ∧
        (∃ y : Oinf, algebraMap Oinf L y = uInfL ^ (C₀ + C_big) * embB (x * σB x)) ∧
        w₁'.valuation L (embB x) ≤ WithZero.exp (-((eW w₁' * (n - C_big) : ℕ) : ℤ))) :
    ∃ u : Bˣ, 1 < w₁.valuation L (embB (u : B)) ∧ embB (u : B) * σ (embB (u : B)) = 1 := by
  classical
  let E_norm : Set B :=
    {z : B | ∃ y : Oinf, algebraMap Oinf L y = uInfL ^ (C₀ + C_big) * embB z}
  have hE_fin : E_norm.Finite := by
    let T_E := ∀ w : SinfL, Oinf ⧸ w.1.asIdeal ^ (eW w.1 * (C₀ + C_big) + 1)
    have hfin_TE : Finite T_E := by
      have : ∀ w : SinfL, Finite (Oinf ⧸ w.1.asIdeal ^ (eW w.1 * (C₀ + C_big) + 1)) := fun w ↦ by
        have hpos : 0 < Nat.card (Oinf ⧸ w.1.asIdeal ^ (eW w.1 * (C₀ + C_big) + 1)) := by
          rw [hcard_pow w.1 w.2]
          exact pow_pos (Fact.out : p.Prime).pos _
        exact Nat.finite_of_card_ne_zero hpos.ne'
      infer_instance
    let ψ : E_norm → T_E := fun z w ↦ Ideal.Quotient.mk _ (Classical.choose z.2)
    have hψ_inj : Function.Injective ψ := by
      intro z₁ z₂ h
      apply Subtype.ext
      rw [← sub_eq_zero]
      let dB : B := z₁.1 - z₂.1
      let y₁ : Oinf := Classical.choose z₁.2
      let y₂ : Oinf := Classical.choose z₂.2
      have hy₁ : algebraMap Oinf L y₁ = uInfL ^ (C₀ + C_big) * embB z₁.1 :=
        Classical.choose_spec z₁.2
      have hy₂ : algebraMap Oinf L y₂ = uInfL ^ (C₀ + C_big) * embB z₂.1 :=
        Classical.choose_spec z₂.2
      have hd_eq : algebraMap Oinf L (y₁ - y₂) = uInfL ^ (C₀ + C_big) * embB dB := by
        rw [map_sub, hy₁, hy₂, map_sub]; ring
      have hd_lt : ∀ w ∈ SinfL, w.valuation L (embB dB) < 1 := by
        intro w hw
        have hmem : y₁ - y₂ ∈ w.asIdeal ^ (eW w * (C₀ + C_big) + 1) :=
          Ideal.Quotient.eq.mp (congrFun h ⟨w, hw⟩)
        have hv1 : w.valuation L (uInfL ^ (C₀ + C_big) * embB dB) ≤
            WithZero.exp (-((eW w * (C₀ + C_big) + 1 : ℕ) : ℤ)) := by
          rw [← hd_eq, w.valuation_of_algebraMap]
          exact (w.intValuation_le_pow_iff_mem _ _).mpr hmem
        rw [Valuation.map_mul, map_pow, hval_uInf w hw, ← WithZero.exp_nsmul, nsmul_eq_mul] at hv1
        have hmul := mul_le_mul_right hv1 (WithZero.exp ((eW w * (C₀ + C_big) : ℕ) : ℤ))
        have hcancel : WithZero.exp ((eW w * (C₀ + C_big) : ℕ) : ℤ) *
            WithZero.exp (((C₀ + C_big : ℕ) : ℤ) * -(eW w : ℤ)) = 1 := by
          rw [← WithZero.exp_add]
          change WithZero.exp _ = WithZero.exp (0 : ℤ)
          congr 1; push_cast; ring
        rw [← mul_assoc, hcancel, one_mul, ← WithZero.exp_add] at hmul
        refine lt_of_le_of_lt hmul ?_
        change WithZero.exp _ < WithZero.exp (0 : ℤ)
        exact WithZero.exp_lt_exp.mpr (by push_cast; linarith)
      have hall : ∀ w : HeightOneSpectrum Oinf, w.valuation L (embB dB) ≤ 1 := fun w ↦ by
        by_cases hw : w ∈ SinfL
        · exact (hd_lt w hw).le
        · exact hval_out dB w hw
      exact hzero_inter dB hall (hd_lt w₁ hw₁S)
    exact Set.finite_coe_iff.mp (Finite.of_injective ψ hψ_inj)
  have hnext : ∀ x : B, x ≠ 0 →
      ∃ x' : B, x' ≠ 0 ∧ x' * σB x' ∈ E_norm ∧
        w₁'.valuation L (embB x') < w₁'.valuation L (embB x) := by
    intro x hx
    have hxL : embB x ≠ 0 := fun h ↦ hx (hB_inj (h.trans (map_zero embB).symm))
    have hval_ne : w₁'.valuation L (embB x) ≠ 0 := (Valuation.ne_zero_iff _).mpr hxL
    obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp hval_ne
    let n : ℕ := C_big + (-Multiplicative.toAdd z).toNat + 1
    obtain ⟨x', hx'_ne, hx'_norm, hx'_bd⟩ := hpigeon n (by dsimp only [n]; omega)
    refine ⟨x', hx'_ne, hx'_norm, lt_of_le_of_lt hx'_bd ?_⟩
    rw [← hz]
    change WithZero.exp _ < WithZero.exp (Multiplicative.toAdd z)
    refine WithZero.exp_lt_exp.mpr ?_
    have he1 : 1 ≤ eW w₁' := he_pos w₁' hw₁'S
    have hsub : n - C_big = (-Multiplicative.toAdd z).toNat + 1 := by dsimp only [n]; omega
    rw [hsub]
    have hle1 : (-Multiplicative.toAdd z).toNat + 1 ≤
        eW w₁' * ((-Multiplicative.toAdd z).toNat + 1) := Nat.le_mul_of_pos_left _ he1
    have hle1Z : (((-Multiplicative.toAdd z).toNat + 1 : ℕ) : ℤ) ≤
        ((eW w₁' * ((-Multiplicative.toAdd z).toNat + 1) : ℕ) : ℤ) := by exact_mod_cast hle1
    have hle0 : -Multiplicative.toAdd z ≤ ((-Multiplicative.toAdd z).toNat : ℤ) := by omega
    push_cast at hle1Z ⊢
    linarith
  obtain ⟨x₀, hx₀_ne, hx₀_norm, _⟩ := hpigeon C_big le_rfl
  let seqRec : ℕ → {x : B // x ≠ 0 ∧ x * σB x ∈ E_norm} :=
    Nat.rec ⟨x₀, hx₀_ne, hx₀_norm⟩ fun _ prev ↦
      ⟨Classical.choose (hnext prev.1 prev.2.1),
        (Classical.choose_spec (hnext prev.1 prev.2.1)).1,
        (Classical.choose_spec (hnext prev.1 prev.2.1)).2.1⟩
  have hseq_step : ∀ k : ℕ,
      w₁'.valuation L (embB (seqRec (k + 1)).1) < w₁'.valuation L (embB (seqRec k).1) := fun k ↦
    (Classical.choose_spec (hnext (seqRec k).1 (seqRec k).2.1)).2.2
  have hseq_anti : StrictAnti (fun k : ℕ ↦ w₁'.valuation L (embB (seqRec k).1)) :=
    strictAnti_nat_of_succ_lt hseq_step
  let _ : Finite E_norm := Set.finite_coe_iff.mpr hE_fin
  obtain ⟨⟨g, hg_mem⟩, hinf_g⟩ := Finite.exists_infinite_fiber
    (fun k : ℕ ↦ (⟨(seqRec k).1 * σB (seqRec k).1, (seqRec k).2.2⟩ : E_norm))
  have hg_ne : g ≠ 0 := by
    obtain ⟨k, hk⟩ := hinf_g.nonempty
    have hgk : (seqRec k).1 * σB (seqRec k).1 = g := congrArg Subtype.val hk
    rw [← hgk]
    refine mul_ne_zero (seqRec k).2.1 ?_
    intro h0
    have hL0 : σ (embB (seqRec k).1) = 0 := by rw [← hσ, h0, map_zero]
    have hL1 : embB (seqRec k).1 = 0 := σ.injective (hL0.trans (map_zero σ).symm)
    exact (seqRec k).2.1 (hB_inj (hL1.trans (map_zero embB).symm))
  have _ : Finite (B ⧸ Ideal.span {g}) := hfin_quot g hg_ne
  let fib := {k : ℕ | (⟨(seqRec k).1 * σB (seqRec k).1, (seqRec k).2.2⟩ : E_norm) = ⟨g, hg_mem⟩}
  have _ : Infinite fib := hinf_g
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hne_k, hmod⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : fib ↦ Ideal.Quotient.mk (Ideal.span {g}) (seqRec k.1).1)
  have hne_nat : k₁ ≠ k₂ := fun h ↦ hne_k (Subtype.ext h)
  have hpair : ∃ i j : ℕ, i < j ∧
      (seqRec i).1 * σB (seqRec i).1 = g ∧ (seqRec j).1 * σB (seqRec j).1 = g ∧
      (seqRec j).1 - (seqRec i).1 ∈ Ideal.span {g} := by
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · exact ⟨k₁, k₂, hlt, congrArg Subtype.val hk₁, congrArg Subtype.val hk₂,
        Ideal.Quotient.eq.mp hmod.symm⟩
    · exact ⟨k₂, k₁, hgt, congrArg Subtype.val hk₂, congrArg Subtype.val hk₁,
        Ideal.Quotient.eq.mp hmod⟩
  obtain ⟨i, j, hij, hgi, hgj, hdiv⟩ := hpair
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hdiv
  let x₁ : B := (seqRec i).1
  let x₂ : B := (seqRec j).1
  have hx₁_ne : x₁ ≠ 0 := (seqRec i).2.1
  let uB : B := 1 + σB x₁ * z
  let uB' : B := 1 - σB x₂ * z
  have hx₁u : x₁ * uB = x₂ := by
    dsimp only [uB]
    have h1 : x₁ * (1 + σB x₁ * z) = x₁ + (x₁ * σB x₁) * z := by ring
    rw [h1, hgi, ← hz]
    ring
  have hx₂u' : x₂ * uB' = x₁ := by
    dsimp only [uB']
    have h1 : x₂ * (1 - σB x₂ * z) = x₂ - (x₂ * σB x₂) * z := by ring
    rw [h1, hgj, ← hz]
    ring
  have hu_inv : uB * uB' = 1 := by
    apply mul_left_cancel₀ hx₁_ne
    rw [← mul_assoc, hx₁u, hx₂u', mul_one]
  let u : Bˣ := ⟨uB, uB', hu_inv, mul_comm uB uB' ▸ hu_inv⟩
  have hu_normB : uB * σB uB = 1 := by
    apply mul_left_cancel₀ hg_ne
    calc g * (uB * σB uB) = (x₁ * σB x₁) * (uB * σB uB) := by rw [hgi]
      _ = (x₁ * uB) * σB (x₁ * uB) := by rw [map_mul]; ring
      _ = x₂ * σB x₂ := by rw [hx₁u]
      _ = g * 1 := by rw [hgj, mul_one]
  have hu_normL : embB (u : B) * σ (embB (u : B)) = 1 := by
    change embB uB * σ (embB uB) = 1
    rw [← hσ, ← map_mul, hu_normB, map_one]
  have hu_val_lt : w₁'.valuation L (embB (u : B)) < 1 := by
    have hmul : w₁'.valuation L (embB x₁) * w₁'.valuation L (embB (u : B)) =
        w₁'.valuation L (embB x₂) := by
      rw [← Valuation.map_mul, ← map_mul]
      exact congrArg (fun b : B ↦ w₁'.valuation L (embB b)) hx₁u
    have hlt : w₁'.valuation L (embB x₂) < w₁'.valuation L (embB x₁) := hseq_anti hij
    rw [← hmul] at hlt
    by_contra hge
    push Not at hge
    have hge' : w₁'.valuation L (embB x₁) ≤
        w₁'.valuation L (embB x₁) * w₁'.valuation L (embB (u : B)) := by
      simpa using mul_le_mul_right hge (w₁'.valuation L (embB x₁))
    exact not_lt_of_ge hge' hlt
  have hu_val_gt : 1 < w₁.valuation L (embB (u : B)) := by
    have hprod : w₁.valuation L (embB (u : B)) * w₁'.valuation L (embB (u : B)) = 1 := by
      rw [hw₁'_val, ← Valuation.map_mul, hu_normL, map_one]
    by_contra hle
    push Not at hle
    have hpos : (0 : WithZero (Multiplicative ℤ)) < w₁.valuation L (embB (u : B)) := by
      have huL : embB (u : B) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hu_normL; exact zero_ne_one hu_normL
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr huL)
    have hlt1 : w₁.valuation L (embB (u : B)) * w₁'.valuation L (embB (u : B)) < 1 := by
      calc w₁.valuation L (embB (u : B)) * w₁'.valuation L (embB (u : B))
          < w₁.valuation L (embB (u : B)) * 1 := mul_lt_mul_of_pos_left hu_val_lt hpos
        _ = w₁.valuation L (embB (u : B)) := mul_one _
        _ ≤ 1 := hle
    rw [hprod] at hlt1
    exact lt_irrefl 1 hlt1
  exact ⟨u, hu_val_gt, hu_normL⟩

private lemma exists_cyclic_generator_of_fin_ker {U : Type*} [CommGroup U]
    (φ : U →* Multiplicative ℤ) (hfin : Finite φ.ker)
    (u₀ : U) (hpos : 0 < Multiplicative.toAdd (φ u₀)) :
    ∃ (ε₁ : U) (q : ℕ), 0 < q ∧ 0 < Multiplicative.toAdd (φ ε₁) ∧
      ∀ (M : ℕ), q ∣ M → ∀ (x : U), ∃ k : ℤ, x ^ M = (ε₁ ^ M) ^ k := by
  classical
  have hex_pos : ∃ d : ℕ, 0 < d ∧ ∃ u : U, Multiplicative.toAdd (φ u) = (d : ℤ) :=
    ⟨(Multiplicative.toAdd (φ u₀)).toNat, by omega, u₀, by omega⟩
  let d : ℕ := Nat.find hex_pos
  have hd_spec := Nat.find_spec hex_pos
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨ε₁, hε₁_exp⟩ := hd_spec.2
  have hdecomp : ∀ u : U, ∃ (k : ℤ) (t : φ.ker), u = ε₁ ^ k * t.1 := by
    intro u
    let z : ℤ := Multiplicative.toAdd (φ u)
    let k : ℤ := z / (d : ℤ)
    let r : ℤ := z % (d : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg z (by omega)
    have hrd : r < (d : ℤ) := Int.emod_lt_of_pos z (by omega)
    let tU : U := u * ε₁ ^ (-k)
    have hφ_t : Multiplicative.toAdd (φ tU) = r := by
      have hmul : φ tU = φ u * (φ ε₁) ^ (-k) := by simp [tU, map_mul, map_zpow]
      rw [hmul, toAdd_mul, toAdd_zpow, zsmul_eq_mul, Int.cast_id, hε₁_exp]
      have hdiv := Int.mul_ediv_add_emod z (d : ℤ)
      dsimp only [z, k, r, d] at hdiv ⊢
      linarith
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r.toNat := by omega
      have hr_lt : r.toNat < d := by omega
      exact Nat.find_min hex_pos hr_lt ⟨hr_pos, tU, by rw [hφ_t]; omega⟩
    have ht_mem : tU ∈ φ.ker := by
      change φ tU = 1
      apply Multiplicative.toAdd.injective
      rw [hφ_t, hr_zero, toAdd_one]
    refine ⟨k, ⟨tU, ht_mem⟩, ?_⟩
    dsimp only [tU]
    rw [mul_comm (ε₁ ^ k), mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨ε₁, Nat.card φ.ker, Nat.card_pos, by rw [hε₁_exp]; omega, ?_⟩
  rintro M ⟨r, rfl⟩ x
  obtain ⟨k, t, hk⟩ := hdecomp x
  have ht_q : t ^ Nat.card φ.ker = 1 := pow_card_eq_one'
  have ht_pow : t ^ (Nat.card φ.ker * r) = 1 := by rw [pow_mul, ht_q, one_pow]
  have ht1 : t.1 ^ (Nat.card φ.ker * r) = 1 := by
    simpa using congrArg (fun g : φ.ker ↦ g.1) ht_pow
  refine ⟨k, ?_⟩
  rw [hk, mul_pow, ht1, mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

private lemma exists_pigeonhole_element_core (p : ℕ) [Fact p.Prime]
    {Oinf B L : Type*}
    [CommRing Oinf] [IsDedekindDomain Oinf]
    [CommRing B]
    [Field L] [Algebra Oinf L] [IsFractionRing Oinf L]
    (embB : B →+* L)
    (σB : B →+* B) (σ : L ≃+* L) (hσ : ∀ x : B, embB (σB x) = σ (embB x))
    (hσ_invol : ∀ x : L, σ (σ x) = x)
    (uInfL : L) (hu_val_out : ∀ w : HeightOneSpectrum Oinf, w.valuation L uInfL ≤ 1)
    (SinfL : Finset (HeightOneSpectrum Oinf))
    (w₁ w₁' : HeightOneSpectrum Oinf)
    (hw₁_ne : w₁ ≠ w₁') (hw₁S : w₁ ∈ SinfL) (hw₁'S : w₁' ∈ SinfL)
    (hw₁'_val : ∀ x : L, w₁'.valuation L x = w₁.valuation L (σ x))
    (hfix : ∀ w ∈ SinfL, w ≠ w₁ → w ≠ w₁' → ∀ x : L, w.valuation L (σ x) = w.valuation L x)
    (eW fW : HeightOneSpectrum Oinf → ℕ)
    (hram_eq : eW w₁' = eW w₁) (hinert_eq : fW w₁' = fW w₁)
    (m C₀ : ℕ)
    (hsum_ef : ∑ w ∈ SinfL, eW w * fW w = m)
    (he_pos : ∀ w ∈ SinfL, 0 < eW w) (hf_pos : ∀ w ∈ SinfL, 0 < fW w)
    (hval_uInf : ∀ w ∈ SinfL, w.valuation L uInfL = WithZero.exp (-(eW w : ℤ)))
    (hcard_pow : ∀ w ∈ SinfL, ∀ k : ℕ, Nat.card (Oinf ⧸ w.asIdeal ^ k) = p ^ (k * fW w))
    (hval_out : ∀ x : B, ∀ w : HeightOneSpectrum Oinf, w ∉ SinfL → w.valuation L (embB x) ≤ 1)
    (evalV : ∀ n : ℕ, (Fin m → Fin n → ZMod p) → B)
    (hevalV_inj : ∀ n : ℕ, Function.Injective (evalV n))
    (hevalV_mem : ∀ (n : ℕ) (c : Fin m → Fin n → ZMod p),
      ∃ y : Oinf, algebraMap Oinf L y = uInfL ^ (n + C₀) * embB (evalV n c))
    (n : ℕ) (hn : m * C₀ + 1 ≤ n) :
    ∃ x : B, x ≠ 0 ∧
      (∃ y : Oinf, algebraMap Oinf L y = uInfL ^ (C₀ + (m * C₀ + 1)) * embB (x * σB x)) ∧
      w₁'.valuation L (embB x) ≤ WithZero.exp (-((eW w₁' * (n - (m * C₀ + 1)) : ℕ) : ℤ)) := by
  classical
  let C_big : ℕ := m * C₀ + 1
  let S' : Finset (HeightOneSpectrum Oinf) := SinfL.erase w₁
  have hw₁'_S' : w₁' ∈ S' := Finset.mem_erase.mpr ⟨hw₁_ne.symm, hw₁'S⟩
  let M : HeightOneSpectrum Oinf → ℕ := fun w ↦
    if w = w₁' then eW w₁' * (n + C₀) + eW w₁' * (n - C_big) else eW w * (n + C₀)
  let T := ∀ w : S', Oinf ⧸ w.1.asIdeal ^ M w.1
  have hfin_fac : ∀ w : S', Finite (Oinf ⧸ w.1.asIdeal ^ M w.1) := fun w ↦ by
    have hpos : 0 < Nat.card (Oinf ⧸ w.1.asIdeal ^ M w.1) := by
      rw [hcard_pow w.1 (Finset.mem_of_mem_erase w.2)]
      exact pow_pos (Fact.out : p.Prime).pos _
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hcard_T : Nat.card T = p ^ (∑ w ∈ S', M w * fW w) := by
    rw [Nat.card_pi, Finset.prod_coe_sort S' (fun w ↦ Nat.card (Oinf ⧸ w.asIdeal ^ M w))]
    calc ∏ w ∈ S', Nat.card (Oinf ⧸ w.asIdeal ^ M w)
        = ∏ w ∈ S', p ^ (M w * fW w) :=
          Finset.prod_congr rfl fun w hw ↦ hcard_pow w (Finset.mem_of_mem_erase hw) (M w)
      _ = p ^ (∑ w ∈ S', M w * fW w) := Finset.prod_pow_eq_pow_sum _ _ _
  have hexp_lt : ∑ w ∈ S', M w * fW w < m * n := by
    have hsum_S' : (∑ w ∈ S', eW w * fW w) + eW w₁ * fW w₁ = m := by
      rw [← hsum_ef, Finset.sum_erase_add _ _ hw₁S]
    have hsplit : ∑ w ∈ S', M w * fW w =
        (∑ w ∈ S', eW w * fW w) * (n + C₀) + eW w₁' * fW w₁' * (n - C_big) := by
      have h1 : ∑ w ∈ S', M w * fW w =
          ∑ w ∈ S', (eW w * fW w * (n + C₀) +
            if w = w₁' then eW w₁' * fW w₁' * (n - C_big) else 0) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        dsimp only [M]
        split_ifs with h
        · subst h; ring
        · ring
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' S' w₁']
      simp only [hw₁'_S', ↓reduceIte]
    have he1f1_eq : eW w₁' * fW w₁' = eW w₁ * fW w₁ := by rw [hram_eq, hinert_eq]
    have he1f1_pos : 1 ≤ eW w₁ * fW w₁ := Nat.mul_pos (he_pos w₁ hw₁S) (hf_pos w₁ hw₁S)
    rw [hsplit, he1f1_eq]
    have hadd : (∑ w ∈ S', eW w * fW w) * (n + C₀) + eW w₁ * fW w₁ * (n - C_big) +
        eW w₁ * fW w₁ * C_big = m * n + (∑ w ∈ S', eW w * fW w) * C₀ := by
      have hsub : eW w₁ * fW w₁ * (n - C_big) + eW w₁ * fW w₁ * C_big = eW w₁ * fW w₁ * n := by
        rw [← mul_add, Nat.sub_add_cancel hn]
      calc (∑ w ∈ S', eW w * fW w) * (n + C₀) + eW w₁ * fW w₁ * (n - C_big) +
            eW w₁ * fW w₁ * C_big
          = (∑ w ∈ S', eW w * fW w) * n + (∑ w ∈ S', eW w * fW w) * C₀ +
              (eW w₁ * fW w₁ * (n - C_big) + eW w₁ * fW w₁ * C_big) := by ring
        _ = ((∑ w ∈ S', eW w * fW w) + eW w₁ * fW w₁) * n +
              (∑ w ∈ S', eW w * fW w) * C₀ := by rw [hsub]; ring
        _ = m * n + (∑ w ∈ S', eW w * fW w) * C₀ := by rw [hsum_S']
    have hlt_C : (∑ w ∈ S', eW w * fW w) * C₀ < eW w₁ * fW w₁ * C_big := by
      have hle_m : ∑ w ∈ S', eW w * fW w ≤ m := by omega
      have h1 : (∑ w ∈ S', eW w * fW w) * C₀ ≤ m * C₀ := Nat.mul_le_mul_right C₀ hle_m
      have h2 : m * C₀ < C_big := by dsimp only [C_big]; omega
      have h3 : C_big ≤ eW w₁ * fW w₁ * C_big := Nat.le_mul_of_pos_left C_big he1f1_pos
      omega
    omega
  have hcard_V : Nat.card (Fin m → Fin n → ZMod p) = p ^ (m * n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card p,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm n m]
  have hcard_lt : Nat.card T < Nat.card (Fin m → Fin n → ZMod p) := by
    rw [hcard_T, hcard_V]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hexp_lt
  let Φ : (Fin m → Fin n → ZMod p) → T := fun c w ↦
    Ideal.Quotient.mk (w.1.asIdeal ^ M w.1) (Classical.choose (hevalV_mem n c))
  let _ : Fintype T := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_lt
  obtain ⟨c₁, c₂, hne_c, hΦeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  let x : B := evalV n c₁ - evalV n c₂
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne_c (hevalV_inj n h))
  let y₁ : Oinf := Classical.choose (hevalV_mem n c₁)
  let y₂ : Oinf := Classical.choose (hevalV_mem n c₂)
  have hy₁ : algebraMap Oinf L y₁ = uInfL ^ (n + C₀) * embB (evalV n c₁) :=
    Classical.choose_spec (hevalV_mem n c₁)
  have hy₂ : algebraMap Oinf L y₂ = uInfL ^ (n + C₀) * embB (evalV n c₂) :=
    Classical.choose_spec (hevalV_mem n c₂)
  let xO : Oinf := y₁ - y₂
  have hxO_eq : algebraMap Oinf L xO = uInfL ^ (n + C₀) * embB x := by
    dsimp only [xO, x]; rw [map_sub, hy₁, hy₂, map_sub]; ring
  have hxO_mem : ∀ w ∈ S', xO ∈ w.asIdeal ^ M w := fun w hw ↦
    Ideal.Quotient.eq.mp (congrFun hΦeq ⟨w, hw⟩)
  have hx_val_S' : ∀ w ∈ S',
      w.valuation L (embB x) ≤
        WithZero.exp ((eW w * (n + C₀) : ℕ) : ℤ) * WithZero.exp (-(M w : ℤ)) := by
    intro w hw
    have hwS : w ∈ SinfL := Finset.mem_of_mem_erase hw
    have h1 : w.valuation L (algebraMap Oinf L xO) ≤ WithZero.exp (-(M w : ℤ)) := by
      rw [w.valuation_of_algebraMap]
      exact (w.intValuation_le_pow_iff_mem xO (M w)).mpr (hxO_mem w hw)
    have h2 : w.valuation L (algebraMap Oinf L xO) =
        WithZero.exp (-((eW w * (n + C₀) : ℕ) : ℤ)) * w.valuation L (embB x) := by
      rw [hxO_eq, Valuation.map_mul, map_pow, hval_uInf w hwS, ← WithZero.exp_nsmul, nsmul_eq_mul]
      congr 2; push_cast; ring
    rw [h2] at h1
    have hmul := mul_le_mul_right h1 (WithZero.exp ((eW w * (n + C₀) : ℕ) : ℤ))
    rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul] at hmul
    exact hmul
  have hxw₁ : w₁.valuation L (embB x) ≤ WithZero.exp ((eW w₁ * (n + C₀) : ℕ) : ℤ) := by
    have h1 : w₁.valuation L (algebraMap Oinf L xO) ≤ 1 := by
      rw [w₁.valuation_of_algebraMap]
      exact w₁.intValuation_le_one xO
    have h2 : w₁.valuation L (algebraMap Oinf L xO) =
        WithZero.exp (-((eW w₁ * (n + C₀) : ℕ) : ℤ)) * w₁.valuation L (embB x) := by
      rw [hxO_eq, Valuation.map_mul, map_pow, hval_uInf w₁ hw₁S, ← WithZero.exp_nsmul, nsmul_eq_mul]
      congr 2; push_cast; ring
    rw [h2] at h1
    have hmul := mul_le_mul_right h1 (WithZero.exp ((eW w₁ * (n + C₀) : ℕ) : ℤ))
    rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
      mul_one] at hmul
    exact hmul
  have hxw₁' : w₁'.valuation L (embB x) ≤ WithZero.exp (-((eW w₁' * (n - C_big) : ℕ) : ℤ)) := by
    refine (hx_val_S' w₁' hw₁'_S').trans ?_
    rw [← WithZero.exp_add]
    refine WithZero.exp_le_exp.mpr ?_
    dsimp only [M]
    simp only [↓reduceIte]
    push_cast; linarith
  have hx_other : ∀ w ∈ S', w ≠ w₁' → w.valuation L (embB x) ≤ 1 := by
    intro w hw hne
    refine (hx_val_S' w hw).trans ?_
    rw [← WithZero.exp_add]
    change WithZero.exp _ ≤ WithZero.exp (0 : ℤ)
    refine WithZero.exp_le_exp.mpr ?_
    dsimp only [M]
    simp only [hne, ↓reduceIte]
    push_cast; linarith
  have hnorm_mem : ∃ y : Oinf, algebraMap Oinf L y =
      uInfL ^ (C₀ + C_big) * embB (x * σB x) := by
    have hall : ∀ w : HeightOneSpectrum Oinf,
        w.valuation L (uInfL ^ (C₀ + C_big) * embB (x * σB x)) ≤ 1 := by
      intro w
      by_cases hw : w ∈ SinfL
      · rw [Valuation.map_mul, map_pow, hval_uInf w hw, ← WithZero.exp_nsmul, nsmul_eq_mul]
        have hnorm_bd : w.valuation L (embB (x * σB x)) ≤
            WithZero.exp ((eW w * (C₀ + C_big) : ℕ) : ℤ) := by
          rw [map_mul, hσ, Valuation.map_mul]
          by_cases h1 : w = w₁
          · rw [h1, ← hw₁'_val (embB x)]
            refine (mul_le_mul' hxw₁ hxw₁').trans ?_
            rw [← WithZero.exp_add]
            refine WithZero.exp_le_exp.mpr ?_
            rw [hram_eq]
            have hsubZ : ((n - C_big : ℕ) : ℤ) + (C_big : ℤ) = (n : ℤ) := by
              exact_mod_cast Nat.sub_add_cancel hn
            push_cast
            linear_combination -(eW w₁ : ℤ) * hsubZ
          · by_cases h1' : w = w₁'
            · rw [h1']
              have hσ_eq : w₁'.valuation L (σ (embB x)) = w₁.valuation L (embB x) := by
                rw [hw₁'_val, hσ_invol]
              rw [hσ_eq]
              refine (mul_le_mul' hxw₁' hxw₁).trans ?_
              rw [← WithZero.exp_add]
              refine WithZero.exp_le_exp.mpr ?_
              rw [hram_eq]
              have hsubZ : ((n - C_big : ℕ) : ℤ) + (C_big : ℤ) = (n : ℤ) := by
                exact_mod_cast Nat.sub_add_cancel hn
              push_cast
              linear_combination -(eW w₁ : ℤ) * hsubZ
            · have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨h1, hw⟩
              rw [hfix w hw h1 h1' (embB x)]
              have hle1 : w.valuation L (embB x) ≤ 1 := hx_other w hwS' h1'
              refine (mul_le_mul' hle1 hle1).trans ?_
              rw [mul_one]
              change WithZero.exp (0 : ℤ) ≤ WithZero.exp _
              exact WithZero.exp_le_exp.mpr (by positivity)
        refine (mul_le_mul_right hnorm_bd _).trans ?_
        rw [← WithZero.exp_add]
        change WithZero.exp _ ≤ WithZero.exp (0 : ℤ)
        exact WithZero.exp_le_exp.mpr (by push_cast; linarith)
      · have hle := hval_out (x * σB x) w hw
        rw [Valuation.map_mul, map_pow]
        simpa using mul_le_mul' (pow_le_one₀ zero_le (hu_val_out w)) hle
    exact HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Oinf) (K := L) _ hall
  exact ⟨x, hx_ne, hnorm_mem, hxw₁'⟩

/-! ### Existence of a norm-one unit with `w₁(u) > 1` by pigeonhole -/

private lemma exists_normOne_unit_val_gt_one (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    (a b : integralClosure (Polynomial (ZMod p)) K)
    [Fact (Irreducible (quadPoly (a : K) (b : K)))]
    [IsDedekindDomain
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))]
    [IsFractionRing
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
      (AdjoinRoot (quadPoly (a : K) (b : K)))]
    (w₁ w₁' : HeightOneSpectrum
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K)))))
    (hw₁_ne : w₁ ≠ w₁')
    (hw₁_u : algebraMap (infPolySubring p)
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
      (infPolyUInf p) ∈ w₁.asIdeal)
    (hw₁'_u : algebraMap (infPolySubring p)
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
      (infPolyUInf p) ∈ w₁'.asIdeal)
    (hw₁'_val : ∀ x : AdjoinRoot (quadPoly (a : K) (b : K)),
      w₁'.valuation (AdjoinRoot (quadPoly (a : K) (b : K))) x =
        w₁.valuation (AdjoinRoot (quadPoly (a : K) (b : K))) (quadInvolution (a : K) (b : K) x))
    (hram_eq : w₁'.asIdeal.ramificationIdx (infPolySubring p) =
      w₁.asIdeal.ramificationIdx (infPolySubring p))
    (hinert_eq : w₁'.asIdeal.inertiaDeg (infPolySubring p) =
      w₁.asIdeal.inertiaDeg (infPolySubring p))
    (hfix : ∀ w : HeightOneSpectrum
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K)))),
      algebraMap (infPolySubring p)
        (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
        (infPolyUInf p) ∈ w.asIdeal →
      w ≠ w₁ → w ≠ w₁' →
      ∀ x : AdjoinRoot (quadPoly (a : K) (b : K)),
        w.valuation (AdjoinRoot (quadPoly (a : K) (b : K))) (quadInvolution (a : K) (b : K) x) =
          w.valuation (AdjoinRoot (quadPoly (a : K) (b : K))) x) :
    let D := integralClosure (Polynomial (ZMod p)) K
    let L := AdjoinRoot (quadPoly (a : K) (b : K))
    let B : Subalgebra D L := quadSubring (K := K) a b
    let σ := quadInvolution (a : K) (b : K)
    ∃ u : Bˣ, 1 < w₁.valuation L ((u : B) : L) ∧ ((u : B) : L) * σ ((u : B) : L) = 1 := by
  classical
  intro D L B σ
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Ainf := infPolySubring p
  let Oinf := integralClosure Ainf L
  let θB : B := ⟨AdjoinRoot.root (quadPoly (a : K) (b : K)), quadSubring_root_mem a b⟩
  have : IsFractionRing Ainf F := infPolySubring_isFractionRing p
  have : IsPrincipalIdealRing Ainf := isPrincipalIdealRing_infPolySubring p
  have : IsDedekindDomain Ainf := inferInstance
  have : FiniteDimensional K L := quadExt_finiteDimensional (a : K) (b : K)
  have : FiniteDimensional F L := Module.Finite.trans K L
  have : IsFractionRing D K :=
    isFractionRing_integralClosure_of_ringEquiv_polyZMod p F (RingEquiv.refl A)
  have : Fact (Irreducible (quadPoly (algebraMap D K a) (algebraMap D K b))) :=
    ⟨‹Fact (Irreducible (quadPoly (a : K) (b : K)))›.out⟩
  have : IsFractionRing B L := quadSubring_isFractionRing a b
  have : Module.Finite A D :=
    moduleFinite_integralClosure_of_ringEquiv_polyZMod p F (RingEquiv.refl A)
  have : Module.Finite Ainf Oinf :=
    moduleFinite_integralClosure_of_ringEquiv_polyZMod p F (infPolyEquiv p)
  -- Algebra `A →+* B` and finite-free `A`-basis of `B`
  let _ : Algebra A B := ((algebraMap D B).comp (algebraMap A D)).toAlgebra
  have hBL_eq : ∀ r : A, algebraMap B L (algebraMap A B r) = algebraMap A L r := fun r ↦ by
    change algebraMap K L (algebraMap A K r) = algebraMap A L r
    exact (IsScalarTower.algebraMap_apply A K L r).symm
  have hDK_inj : Function.Injective (algebraMap D K) := Subtype.val_injective
  obtain ⟨m, ⟨bB⟩, hm_eq, hfinAB, hAB_inj⟩ :=
    exists_basis_of_finite_quad_ring (A := A) (F := F) (D := D) (B := B) (L := L)
      (fun _ ↦ rfl) hBL_eq θB (quadSubring_basis_bijective hDK_inj a b).2
  have : Module.Finite A B := hfinAB
  -- Ramification-inertia data over infinity places of `L`
  obtain ⟨SinfL, hmemS, hsum_ef_raw, he_pos, hf_pos, hval_uInf, hcard_pow⟩ :=
    inf_places_ramification_data p (Ainf := Ainf) (F := F) (Oinf := Oinf) (L := L)
      (infPolyUInf p) (infPolyUInf_ne_zero p) (prime_span_infPolyUInf p)
      (cardQuot_span_infPolyUInf p) (intValuation_infPolyUInf_eq p)
  let eW : HeightOneSpectrum Oinf → ℕ := fun w ↦ w.asIdeal.ramificationIdx Ainf
  let fW : HeightOneSpectrum Oinf → ℕ := fun w ↦ w.asIdeal.inertiaDeg Ainf
  have hsum_ef : ∑ w ∈ SinfL, eW w * fW w = m := hsum_ef_raw.trans hm_eq.symm
  have hw₁S : w₁ ∈ SinfL := (hmemS w₁).mpr hw₁_u
  have hw₁'S : w₁' ∈ SinfL := (hmemS w₁').mpr hw₁'_u
  -- Choose `C₀ : ℕ` so that `uInf ^ C₀ * bB j ∈ Oinf` for all `j : Fin m`
  have hclear_j : ∀ j : Fin m, ∃ c : ℕ,
      (algebraMap Ainf L (infPolyUInf p)) ^ c * ((bB j : B) : L) ∈ Oinf := by
    intro j
    have hbound : ∀ w ∈ SinfL, ∃ c : ℕ,
        w.valuation L ((bB j : B) : L) ≤ WithZero.exp ((eW w * c : ℕ) : ℤ) := by
      intro w hw
      by_cases h0 : w.valuation L ((bB j : B) : L) = 0
      · exact ⟨0, by rw [h0]; exact zero_le⟩
      · obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
        refine ⟨(Multiplicative.toAdd z).toNat, ?_⟩
        rw [← hz]
        have he1 : 1 ≤ eW w := he_pos w hw
        have hle : Multiplicative.toAdd z ≤ ((eW w * (Multiplicative.toAdd z).toNat : ℕ) : ℤ) := by
          push_cast
          have h1 : Multiplicative.toAdd z ≤ ((Multiplicative.toAdd z).toNat : ℤ) := by omega
          have h2 : (1 : ℤ) ≤ (eW w : ℤ) := by exact_mod_cast he1
          nlinarith
        exact WithZero.exp_le_exp.mpr hle
    let cOf : HeightOneSpectrum Oinf → ℕ := fun w ↦
      if hw : w ∈ SinfL then Classical.choose (hbound w hw) else 0
    refine ⟨SinfL.sup cOf, ?_⟩
    have hall : ∀ w : HeightOneSpectrum Oinf,
        w.valuation L ((algebraMap Ainf L (infPolyUInf p)) ^ (SinfL.sup cOf) *
          ((bB j : B) : L)) ≤ 1 := by
      intro w
      by_cases hw : w ∈ SinfL
      · have hle_c : cOf w ≤ SinfL.sup cOf := Finset.le_sup hw
        have hspec : w.valuation L ((bB j : B) : L) ≤
            WithZero.exp ((eW w * cOf w : ℕ) : ℤ) := by
          simpa [cOf, hw] using Classical.choose_spec (hbound w hw)
        rw [Valuation.map_mul, map_pow, hval_uInf w hw, ← WithZero.exp_nsmul, nsmul_eq_mul]
        refine (mul_le_mul_right hspec _).trans ?_
        rw [← WithZero.exp_add]
        change WithZero.exp _ ≤ WithZero.exp (0 : ℤ)
        refine WithZero.exp_le_exp.mpr ?_
        have hmul : eW w * cOf w ≤ eW w * SinfL.sup cOf := Nat.mul_le_mul_left _ hle_c
        push_cast
        have : (eW w : ℤ) * (cOf w : ℤ) ≤ (eW w : ℤ) * ((SinfL.sup cOf : ℕ) : ℤ) := by
          exact_mod_cast hmul
        linarith
      · have hnot : algebraMap Ainf Oinf (infPolyUInf p) ∉ w.asIdeal :=
          fun hm ↦ hw ((hmemS w).mpr hm)
        have hbj_OL := quadSubring_le_integralClosure p a b (bB j)
        have hbj_le := valuation_le_one_of_mem_polyClosure_of_notMem_uInf p inferInstance
          inferInstance w hnot hbj_OL
        have hu_le : w.valuation L (algebraMap Ainf L (infPolyUInf p)) ≤ 1 := by
          rw [IsScalarTower.algebraMap_apply Ainf Oinf L, w.valuation_of_algebraMap]
          exact w.intValuation_le_one _
        rw [Valuation.map_mul, map_pow]
        simpa using mul_le_mul' (pow_le_one₀ zero_le hu_le) hbj_le
    obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Oinf) (K := L) _ hall
    exact hy ▸ y.2
  let C₀ : ℕ := Finset.univ.sup (fun j : Fin m ↦ Classical.choose (hclear_j j))
  have hC₀_mem : ∀ j : Fin m,
      (algebraMap Ainf L (infPolyUInf p)) ^ C₀ * ((bB j : B) : L) ∈ Oinf := by
    intro j
    let cj := Classical.choose (hclear_j j)
    have hcj : (algebraMap Ainf L (infPolyUInf p)) ^ cj * ((bB j : B) : L) ∈ Oinf :=
      Classical.choose_spec (hclear_j j)
    have hle : cj ≤ C₀ :=
      Finset.le_sup (f := fun j : Fin m ↦ Classical.choose (hclear_j j)) (Finset.mem_univ j)
    have hsplit : (algebraMap Ainf L (infPolyUInf p)) ^ C₀ * ((bB j : B) : L) =
        (algebraMap Ainf L (infPolyUInf p)) ^ (C₀ - cj) *
          ((algebraMap Ainf L (infPolyUInf p)) ^ cj * ((bB j : B) : L)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem Oinf _) _) hcj
  -- Restriction of `σ` to `B`
  let σB : B →+* B :=
    { toFun := fun x ↦ ⟨σ x.1, quadInvolution_mem_quadSubring a b x.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ x.1 y.1)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y ↦ Subtype.ext (map_add σ x.1 y.1) }
  -- Bounded-degree evaluation `evalV n : (Fin m → Fin n → ZMod p) → B`
  let evalV (n : ℕ) (c : Fin m → Fin n → ZMod p) : B :=
    ∑ j : Fin m, (∑ k : Fin n, Polynomial.monomial k.1 (c j k)) • bB j
  have hevalV_inj : ∀ n : ℕ, Function.Injective (evalV n) := polyBasis_eval_injective bB
  have hevalV_mem : ∀ (n : ℕ) (c : Fin m → Fin n → ZMod p),
      (algebraMap Ainf L (infPolyUInf p)) ^ (n + C₀) * ((evalV n c : B) : L) ∈ Oinf := by
    intro n c
    have hsumL : ((evalV n c : B) : L) =
        ∑ j : Fin m, algebraMap A L (∑ k : Fin n, Polynomial.monomial k.1 (c j k)) *
          ((bB j : B) : L) := by
      change B.val (∑ j : Fin m, (∑ k : Fin n, Polynomial.monomial k.1 (c j k)) • bB j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((algebraMap A B _ * bB j : B) : L) = _
      rw [Subalgebra.coe_mul]
      exact congrArg (· * ((bB j : B) : L)) (hBL_eq _)
    rw [hsumL, Finset.mul_sum]
    refine Subalgebra.sum_mem Oinf fun j _ ↦ ?_
    let Pj : A := ∑ k : Fin n, Polynomial.monomial k.1 (c j k)
    have hdeg : ∀ k, n ≤ k → Pj.coeff k = 0 := fun k hk ↦ by
      dsimp only [Pj]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
      intro i _
      have hne : i.1 ≠ k := by omega
      simp [Polynomial.coeff_monomial, hne]
    have hmemAinf := mul_infPolyUInf_pow_mem_infPolySubring p n Pj hdeg
    let qAinf : Ainf := ⟨(infPolyUInf p : F) ^ n * algebraMap A F Pj, hmemAinf⟩
    have hqAinf : algebraMap Ainf L qAinf =
        algebraMap F L ((infPolyUInf p : F) ^ n * algebraMap A F Pj) :=
      IsScalarTower.algebraMap_apply Ainf F L qAinf
    have huAinf : algebraMap Ainf L (infPolyUInf p) = algebraMap F L (infPolyUInf p : F) :=
      IsScalarTower.algebraMap_apply Ainf F L (infPolyUInf p)
    have hAL : algebraMap A L Pj = algebraMap F L (algebraMap A F Pj) :=
      IsScalarTower.algebraMap_apply A F L Pj
    have hrew : (algebraMap Ainf L (infPolyUInf p)) ^ (n + C₀) *
        (algebraMap A L Pj * ((bB j : B) : L)) =
        algebraMap Ainf L qAinf *
          ((algebraMap Ainf L (infPolyUInf p)) ^ C₀ * ((bB j : B) : L)) := by
      rw [pow_add, hqAinf, huAinf, hAL, map_mul, map_pow]
      ring
    rw [hrew]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem Oinf _) (hC₀_mem j)
  -- Pigeonhole step via abstract core lemma
  let C_big : ℕ := m * C₀ + 1
  have hval_out : ∀ x : B, ∀ w : HeightOneSpectrum Oinf, w ∉ SinfL →
      w.valuation L (x : L) ≤ 1 := fun x w hw ↦
    valuation_le_one_of_mem_polyClosure_of_notMem_uInf p inferInstance inferInstance
      w (fun hm ↦ hw ((hmemS w).mpr hm)) (quadSubring_le_integralClosure p a b x)
  have hu_val_out : ∀ w : HeightOneSpectrum Oinf,
      w.valuation L (algebraMap Ainf L (infPolyUInf p)) ≤ 1 := fun w ↦ by
    rw [IsScalarTower.algebraMap_apply Ainf Oinf L, w.valuation_of_algebraMap]
    exact w.intValuation_le_one _
  have hpigeon : ∀ n : ℕ, C_big ≤ n →
      ∃ x : B, x ≠ 0 ∧
        (∃ y : Oinf, algebraMap Oinf L y =
          (algebraMap Ainf L (infPolyUInf p)) ^ (C₀ + C_big) * ((x * σB x : B) : L)) ∧
        w₁'.valuation L (x : L) ≤ WithZero.exp (-((eW w₁' * (n - C_big) : ℕ) : ℤ)) :=
    fun n hn ↦ exists_pigeonhole_element_core p (Oinf := Oinf) (B := B) (L := L)
      B.val.toRingHom σB σ.toRingEquiv (fun _ ↦ rfl) (quadInvolution_invol (a : K) (b : K))
      (algebraMap Ainf L (infPolyUInf p)) hu_val_out SinfL w₁ w₁' hw₁_ne hw₁S hw₁'S hw₁'_val
      (fun w hw h1 h1' x ↦ hfix w ((hmemS w).mp hw) h1 h1' x)
      eW fW hram_eq hinert_eq m C₀ hsum_ef he_pos hf_pos hval_uInf hcard_pow hval_out
      evalV hevalV_inj (fun n c ↦ ⟨⟨_, hevalV_mem n c⟩, rfl⟩) n hn
  exact exists_normOne_unit_from_pigeonhole_core p (Oinf := Oinf) (B := B) (L := L)
    B.val.toRingHom Subtype.val_injective σB σ.toRingEquiv (fun _ ↦ rfl)
    (algebraMap Ainf L (infPolyUInf p)) SinfL w₁ w₁' hw₁S hw₁'S hw₁'_val eW fW
    he_pos hval_uInf hcard_pow hval_out
    (fun x hall hlt ↦ by
      obtain ⟨y, hy⟩ :=
        HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Oinf) (K := L) (x : L) hall
      exact Subtype.ext (eq_zero_of_mem_both_closures_of_valuation_lt_one p inferInstance
        inferInstance w₁ (quadSubring_le_integralClosure p a b x) (hy ▸ y.2) hlt))
    (fun g hg ↦ finite_quotient_span_of_finite_over_poly p hAB_inj hg)
    C₀ C_big hpigeon

/-! ### Rank-one theorem for the norm-one unit group -/

/-- The norm-one unit group `U₁ = {u ∈ quadSubring a b | u * σ(u) = 1}` has rank 1:
there exist a fundamental unit `ε₁ ∈ (quadSubring a b)ˣ` with `w₁(ε₁) > 1` and `ε₁ * σ(ε₁) = 1`
and a positive torsion order `q_tors > 0` such that for every multiple `M` of `q_tors`, the
`M`-th powers of norm-one elements of `quadSubring a b` coincide with the cyclic subgroup
`{(ε₁ ^ M) ^ n | n : ℤ}`. -/
theorem exists_fundamental_normOne_unit (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [IsScalarTower (Polynomial (ZMod p)) (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    (a b : integralClosure (Polynomial (ZMod p)) K)
    [Fact (Irreducible (quadPoly (a : K) (b : K)))]
    [IsDedekindDomain
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))]
    [IsFractionRing
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
      (AdjoinRoot (quadPoly (a : K) (b : K)))]
    (w₁ w₁' : HeightOneSpectrum
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K)))))
    (hw₁_ne : w₁ ≠ w₁')
    (hw₁_u : algebraMap (infPolySubring p)
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
      (infPolyUInf p) ∈ w₁.asIdeal)
    (hw₁'_u : algebraMap (infPolySubring p)
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
      (infPolyUInf p) ∈ w₁'.asIdeal)
    (hw₁'_val : ∀ x : AdjoinRoot (quadPoly (a : K) (b : K)),
      w₁'.valuation (AdjoinRoot (quadPoly (a : K) (b : K))) x =
        w₁.valuation (AdjoinRoot (quadPoly (a : K) (b : K))) (quadInvolution (a : K) (b : K) x))
    (hram_eq : w₁'.asIdeal.ramificationIdx (infPolySubring p) =
      w₁.asIdeal.ramificationIdx (infPolySubring p))
    (hinert_eq : w₁'.asIdeal.inertiaDeg (infPolySubring p) =
      w₁.asIdeal.inertiaDeg (infPolySubring p))
    (hfix : ∀ w : HeightOneSpectrum
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K)))),
      algebraMap (infPolySubring p)
        (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
        (infPolyUInf p) ∈ w.asIdeal →
      w ≠ w₁ → w ≠ w₁' →
      ∀ x : AdjoinRoot (quadPoly (a : K) (b : K)),
        w.valuation (AdjoinRoot (quadPoly (a : K) (b : K))) (quadInvolution (a : K) (b : K) x) =
          w.valuation (AdjoinRoot (quadPoly (a : K) (b : K))) x) :
    let D := integralClosure (Polynomial (ZMod p)) K
    let L := AdjoinRoot (quadPoly (a : K) (b : K))
    let B : Subalgebra D L := quadSubring (K := K) a b
    let θB : B := ⟨AdjoinRoot.root (quadPoly (a : K) (b : K)), quadSubring_root_mem a b⟩
    let σ := quadInvolution (a : K) (b : K)
    ∃ (ε₁ : Bˣ) (q_tors : ℕ),
      0 < q_tors ∧
      1 < w₁.valuation L ((ε₁ : B) : L) ∧
      ((ε₁ : B) : L) * σ ((ε₁ : B) : L) = 1 ∧
      ∀ M : ℕ, q_tors ∣ M →
        ∀ u v : D,
          (∃ u₀ v₀ : D, u₀ * u₀ - a * (u₀ * v₀) + b * (v₀ * v₀) = 1 ∧
            (algebraMap D B u₀ + algebraMap D B v₀ * θB) ^ M =
              algebraMap D B u + algebraMap D B v * θB) ↔
          ∃ n : ℤ, (((ε₁ ^ M : Bˣ) ^ n : Bˣ) : B) = algebraMap D B u + algebraMap D B v * θB := by
  classical
  intro D L B θB σ
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Ainf := infPolySubring p
  let Oinf := integralClosure Ainf L
  have : FiniteDimensional K L := quadExt_finiteDimensional (a : K) (b : K)
  have : FiniteDimensional F L := Module.Finite.trans K L
  -- Norm-one subgroup `U₁ ≤ Bˣ`
  let U₁ : Subgroup Bˣ :=
    { carrier := {u : Bˣ | ((u : B) : L) * σ ((u : B) : L) = 1}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        change ((x : B) : L) * σ ((x : B) : L) = 1 at hx
        change ((y : B) : L) * σ ((y : B) : L) = 1 at hy
        change (((x * y : Bˣ) : B) : L) * σ (((x * y : Bˣ) : B) : L) = 1
        simp only [Units.val_mul, Subalgebra.coe_mul, map_mul]
        calc ((x : B) : L) * ((y : B) : L) * (σ ((x : B) : L) * σ ((y : B) : L))
            = (((x : B) : L) * σ ((x : B) : L)) * (((y : B) : L) * σ ((y : B) : L)) := by ring
          _ = 1 := by rw [hx, hy, mul_one]
      inv_mem' := fun {x} hx ↦ by
        have hxL : ((x : B) : L) * (((x⁻¹ : Bˣ) : B) : L) = 1 := by
          rw [← Subalgebra.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            OneMemClass.coe_one]
        have hσx : σ ((x : B) : L) * σ (((x⁻¹ : Bˣ) : B) : L) = 1 := by
          rw [← map_mul, hxL, map_one]
        have hxne : ((x : B) : L) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hxL; exact zero_ne_one hxL
        have hσne : σ ((x : B) : L) ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at hσx; exact zero_ne_one hσx
        apply mul_left_cancel₀ (mul_ne_zero hxne hσne)
        calc ((x : B) : L) * σ ((x : B) : L) *
              ((((x⁻¹ : Bˣ) : B) : L) * σ (((x⁻¹ : Bˣ) : B) : L))
            = (((x : B) : L) * (((x⁻¹ : Bˣ) : B) : L)) *
                (σ ((x : B) : L) * σ (((x⁻¹ : Bˣ) : B) : L)) := by ring
          _ = 1 * 1 := by rw [hxL, hσx]
          _ = ((x : B) : L) * σ ((x : B) : L) * 1 := by rw [hx, mul_one] }
  -- Valuation homomorphism `φ : U₁ →* Multiplicative ℤ`
  have hu_val_ne : ∀ u : Bˣ, w₁.valuation L ((u : B) : L) ≠ 0 := fun u ↦ by
    refine (Valuation.ne_zero_iff _).mpr fun h0 ↦ ?_
    have h1 := congrArg (fun b : B ↦ (b : L)) (Units.mul_inv u)
    simp only [Subalgebra.coe_mul, OneMemClass.coe_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  let φ : U₁ →* Multiplicative ℤ :=
    { toFun := fun u ↦ WithZero.unzero (hu_val_ne u.1)
      map_one' := by
        apply WithZero.coe_injective
        rw [WithZero.coe_unzero, Subgroup.coe_one, Units.val_one, OneMemClass.coe_one, map_one]
        rfl
      map_mul' := fun x y ↦ by
        apply WithZero.coe_injective
        rw [WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero, WithZero.coe_unzero]
        change w₁.valuation L (((x.1 : B) : L) * ((y.1 : B) : L)) = _
        exact Valuation.map_mul _ _ _ }
  have hφ_val : ∀ u : U₁, w₁.valuation L ((u.1 : B) : L) =
      WithZero.exp (Multiplicative.toAdd (φ u)) := fun u ↦
    (WithZero.coe_unzero (hu_val_ne u.1)).symm
  -- Kernel of `φ` is finite (embeds into `O_L ∩ Oinf`)
  have hK_fin : Finite φ.ker := by
    have hfin_inter := finite_inter_poly_inf_closures p (K := L) inferInstance inferInstance w₁
    let _ : Finite ↑((integralClosure A L : Set L) ∩ (Oinf : Set L)) :=
      Set.finite_coe_iff.mpr hfin_inter
    let toInter : φ.ker → ↑((integralClosure A L : Set L) ∩ (Oinf : Set L)) := fun t ↦
      ⟨((t.1.1 : B) : L), quadSubring_le_integralClosure p a b (t.1.1 : B), by
        have hw₁_1 : w₁.valuation L ((t.1.1 : B) : L) = 1 := by
          have ht : φ t.1 = 1 := t.2
          rw [hφ_val t.1, ht]; rfl
        have hall : ∀ w : HeightOneSpectrum Oinf, w.valuation L ((t.1.1 : B) : L) ≤ 1 := by
          intro w
          by_cases hw : algebraMap Ainf Oinf (infPolyUInf p) ∈ w.asIdeal
          · by_cases h1 : w = w₁
            · rw [h1, hw₁_1]
            · by_cases h1' : w = w₁'
              · rw [h1', hw₁'_val]
                have hprod : w₁.valuation L ((t.1.1 : B) : L) *
                    w₁.valuation L (σ ((t.1.1 : B) : L)) = 1 := by
                  rw [← Valuation.map_mul, t.1.2, map_one]
                rw [hw₁_1, one_mul] at hprod
                rw [hprod]
              · have hsq : w.valuation L ((t.1.1 : B) : L) ^ 2 = 1 := by
                  have hfix_t := hfix w hw h1 h1' ((t.1.1 : B) : L)
                  rw [sq]
                  calc w.valuation L ((t.1.1 : B) : L) * w.valuation L ((t.1.1 : B) : L)
                      = w.valuation L ((t.1.1 : B) : L) * w.valuation L (σ ((t.1.1 : B) : L)) := by
                        rw [hfix_t]
                    _ = w.valuation L (((t.1.1 : B) : L) * σ ((t.1.1 : B) : L)) :=
                        (Valuation.map_mul _ _ _).symm
                    _ = 1 := by rw [t.1.2, map_one]
                by_contra hgt
                push Not at hgt
                have hsq_gt : (1 : WithZero (Multiplicative ℤ)) <
                    w.valuation L ((t.1.1 : B) : L) ^ 2 := by
                  rw [sq]; exact lt_of_lt_of_le hgt (by simpa using mul_le_mul_right hgt.le _)
                rw [hsq] at hsq_gt
                exact lt_irrefl 1 hsq_gt
          · exact valuation_le_one_of_mem_polyClosure_of_notMem_uInf p inferInstance inferInstance
              w hw (quadSubring_le_integralClosure p a b (t.1.1 : B))
        obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Oinf) (K := L)
          ((t.1.1 : B) : L) hall
        exact hy ▸ y.2⟩
    have hinj : Function.Injective toInter := fun t₁ t₂ h ↦ by
      have hL : ((t₁.1.1 : B) : L) = ((t₂.1.1 : B) : L) :=
        congrArg (fun x : ↑((integralClosure A L : Set L) ∩ (Oinf : Set L)) ↦ x.1) h
      exact Subtype.ext (Subtype.ext (Units.ext (Subtype.ext hL)))
    exact Finite.of_injective toInter hinj
  -- Existence of a unit in `U₁` with positive valuation exponent and cyclic generator
  obtain ⟨u₀, hu₀_gt, hu₀_norm⟩ := exists_normOne_unit_val_gt_one p a b w₁ w₁' hw₁_ne hw₁_u hw₁'_u
    hw₁'_val hram_eq hinert_eq hfix
  have hgt0 : (0 : ℤ) < Multiplicative.toAdd (φ ⟨u₀, hu₀_norm⟩) := by
    have h1 : WithZero.exp (0 : ℤ) < WithZero.exp (Multiplicative.toAdd (φ ⟨u₀, hu₀_norm⟩)) := by
      rw [← hφ_val ⟨u₀, hu₀_norm⟩]; exact hu₀_gt
    exact WithZero.exp_lt_exp.mp h1
  obtain ⟨ε₁U, q_tors, hq_pos, hε₁_pos, hpow_cyc⟩ :=
    exists_cyclic_generator_of_fin_ker φ hK_fin ⟨u₀, hu₀_norm⟩ hgt0
  have hε₁_gt : 1 < w₁.valuation L ((ε₁U.1 : B) : L) := by
    rw [hφ_val ε₁U]
    change WithZero.exp (0 : ℤ) < WithZero.exp (Multiplicative.toAdd (φ ε₁U))
    exact WithZero.exp_lt_exp.mpr hε₁_pos
  refine ⟨ε₁U.1, q_tors, hq_pos, hε₁_gt, ε₁U.2, fun M hM u v ↦ ?_⟩
  let σB_fn : B → B := fun x ↦ ⟨σ x.1, quadInvolution_mem_quadSubring a b x.2⟩
  have hnorm_iff : ∀ u₀ v₀ : D,
      u₀ * u₀ - a * (u₀ * v₀) + b * (v₀ * v₀) = 1 ↔
        (((algebraMap D B u₀ + algebraMap D B v₀ * θB : B) : L) *
          σ ((algebraMap D B u₀ + algebraMap D B v₀ * θB : B) : L) = 1) := by
    intro u₀ v₀
    have hnorm :
        (algebraMap D L u₀ + algebraMap D L v₀ * AdjoinRoot.root (quadPoly (a : K) (b : K))) *
        σ (algebraMap D L u₀ + algebraMap D L v₀ * AdjoinRoot.root (quadPoly (a : K) (b : K))) =
        algebraMap D L (u₀ * u₀ - a * (u₀ * v₀) + b * (v₀ * v₀)) :=
      quadSubring_norm_eq (K := K) a b u₀ v₀
    change _ ↔ (algebraMap D L u₀ + algebraMap D L v₀ * AdjoinRoot.root _) *
      σ (algebraMap D L u₀ + algebraMap D L v₀ * AdjoinRoot.root _) = 1
    rw [hnorm]
    constructor
    · intro h; rw [h, map_one]
    · intro h
      have hK : algebraMap D K (u₀ * u₀ - a * (u₀ * v₀) + b * (v₀ * v₀)) = algebraMap D K 1 := by
        apply (algebraMap K L).injective
        rw [← IsScalarTower.algebraMap_apply D K L, ← IsScalarTower.algebraMap_apply D K L, h,
          map_one]
      exact Subtype.ext hK
  constructor
  · rintro ⟨u₀, v₀, hnorm, hpow⟩
    let x₀ : B := algebraMap D B u₀ + algebraMap D B v₀ * θB
    have hx₀_normL : (x₀ : L) * σ (x₀ : L) = 1 := (hnorm_iff u₀ v₀).mp hnorm
    have hx₀_inv : x₀ * σB_fn x₀ = 1 := Subtype.ext hx₀_normL
    let x₀U : Bˣ := ⟨x₀, σB_fn x₀, hx₀_inv, mul_comm x₀ (σB_fn x₀) ▸ hx₀_inv⟩
    let x₀1 : U₁ := ⟨x₀U, hx₀_normL⟩
    obtain ⟨k, hx₀_pow⟩ := hpow_cyc M hM x₀1
    refine ⟨k, ?_⟩
    have hval : ((x₀1 ^ M : U₁).1 : B) = (((ε₁U.1 ^ M : Bˣ) ^ k : Bˣ) : B) := by
      have h1 := congrArg (fun g : U₁ ↦ (g.1 : B)) hx₀_pow
      simpa using h1
    rw [← hval, ← hpow, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
  · rintro ⟨n, hn⟩
    let y : Bˣ := ε₁U.1 ^ n
    have hy_norm : ((y : B) : L) * σ ((y : B) : L) = 1 := (U₁.zpow_mem ε₁U.2 n)
    have hDK_inj : Function.Injective (algebraMap D K) := Subtype.val_injective
    obtain ⟨⟨u₀, v₀⟩, huv₀⟩ := (quadSubring_basis_bijective hDK_inj a b).2 (y : B)
    have huv₀' : algebraMap D B u₀ + algebraMap D B v₀ * θB = (y : B) := huv₀
    refine ⟨u₀, v₀, (hnorm_iff u₀ v₀).mpr (by rw [huv₀']; exact hy_norm), ?_⟩
    rw [huv₀', ← hn]
    have hcomm : (ε₁U.1 ^ n) ^ M = (ε₁U.1 ^ M) ^ n := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    simpa [y] using congrArg (fun g : Bˣ ↦ (g : B)) hcomm

end FirstOrder.Ring
