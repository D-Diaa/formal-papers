module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FunctionFieldQuad
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification

import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Splitting and Ramification of Infinity Places in Function-Field Quadratic Extensions

Given a finite extension $K / \mathbb{F}_p(t)$ ($p$ prime) and quadratic coefficients
$a, b \in \mathcal{O}_K = \mathrm{integralClosure}(\mathbb{F}_p[t], K)$ produced by
`FirstOrder.Ring.exists_quad_coeffs`, this module proves that in the quadratic extension
$L = K(\theta)$ ($\theta^2 + a\theta + b = 0$) with involution $\sigma(\theta) = -a - \theta$:
- the distinguished infinity place $v_1$ of $K$ splits into two distinct infinity places
  $w_1 \neq w_1'$ of $L$ swapped by $\sigma$ (with equal ramification indices and inertia degrees
  over $\mathbb{F}_p[t^{-1}]$);
- every other infinity place $w$ of $L$ is fixed by $\sigma$, i.e., $w(\sigma(x)) = w(x)$ for all
  $x \in L$.

## Main declarations

- `FirstOrder.Ring.prime_span_infPolyUInf`
- `FirstOrder.Ring.cardQuot_span_infPolyUInf_eq`
- `FirstOrder.Ring.exists_split_inf_places_of_quad_coeffs`
-/

@[expose] public section

namespace FirstOrder.Ring

open Polynomial IsDedekindDomain

/-! ### Action of a ring automorphism on height-one primes and valuations -/

private noncomputable def comapHeightOne {R : Type*} [CommRing R]
    (e : R ≃+* R) (w : HeightOneSpectrum R) : HeightOneSpectrum R where
  asIdeal := Ideal.comap e.toRingHom w.asIdeal
  isPrime := Ideal.comap_isPrime e.toRingHom w.asIdeal
  ne_bot := by
    intro hbot
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have hmem : e.symm x ∈ Ideal.comap e.toRingHom w.asIdeal := by
      change e (e.symm x) ∈ w.asIdeal
      simpa using hx
    rw [hbot, Ideal.mem_bot] at hmem
    exact hx0 (e.symm.injective (hmem.trans (map_zero _).symm))

private lemma comapHeightOne_intValuation {R : Type*} [CommRing R] [IsDedekindDomain R]
    (e : R ≃+* R) (w : HeightOneSpectrum R) (x : R) :
    (comapHeightOne e w).intValuation x = w.intValuation (e x) := by
  by_cases hx : x = 0
  · subst hx; simp
  have hex : e x ≠ 0 := fun h ↦ hx (e.injective (h.trans (map_zero _).symm))
  have hmap_ideal : ∀ I : Ideal R,
      Ideal.comap e.toRingHom I = Ideal.map e.symm.toRingHom I := fun I ↦ by
    ext r
    simp only [Ideal.mem_comap]
    constructor
    · intro hr
      rw [show r = e.symm (e r) by simp]
      exact Ideal.mem_map_of_mem e.symm.toRingHom hr
    · intro hr
      rw [Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective] at hr
      rcases hr with ⟨y, hy, rfl⟩
      simpa using hy
  have hpow : ∀ n : ℕ, (comapHeightOne e w).asIdeal ^ n =
      Ideal.comap e.toRingHom (w.asIdeal ^ n) := fun n ↦ by
    change (Ideal.comap e.toRingHom w.asIdeal) ^ n = _
    rw [hmap_ideal w.asIdeal, hmap_ideal (w.asIdeal ^ n), Ideal.map_pow]
  have hiff : ∀ n : ℕ, (comapHeightOne e w).intValuation x ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e x) ≤ WithZero.exp (-(n : ℤ)) := fun n ↦ by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
      HeightOneSpectrum.intValuation_le_pow_iff_mem, hpow n, Ideal.mem_comap]
    rfl
  obtain ⟨m₁, hm₁⟩ := WithZero.ne_zero_iff_exists.mp
    ((comapHeightOne e w).intValuation_ne_zero x hx)
  obtain ⟨m₂, hm₂⟩ := WithZero.ne_zero_iff_exists.mp (w.intValuation_ne_zero (e x) hex)
  have hm1_eq : (comapHeightOne e w).intValuation x = WithZero.exp (Multiplicative.toAdd m₁) :=
    hm₁.symm
  have hm2_eq : w.intValuation (e x) = WithZero.exp (Multiplicative.toAdd m₂) := hm₂.symm
  have hle1 : Multiplicative.toAdd m₁ ≤ 0 := by
    have h1 : WithZero.exp (Multiplicative.toAdd m₁) ≤ WithZero.exp (0 : ℤ) := by
      rw [← hm1_eq]; exact (comapHeightOne e w).intValuation_le_one x
    exact WithZero.exp_le_exp.mp h1
  have hle2 : Multiplicative.toAdd m₂ ≤ 0 := by
    have h2 : WithZero.exp (Multiplicative.toAdd m₂) ≤ WithZero.exp (0 : ℤ) := by
      rw [← hm2_eq]; exact w.intValuation_le_one (e x)
    exact WithZero.exp_le_exp.mp h2
  let n₁ : ℕ := (-Multiplicative.toAdd m₁).toNat
  let n₂ : ℕ := (-Multiplicative.toAdd m₂).toNat
  have hn₁ : -(n₁ : ℤ) = Multiplicative.toAdd m₁ := by omega
  have hn₂ : -(n₂ : ℤ) = Multiplicative.toAdd m₂ := by omega
  have h12 : n₁ ≤ n₂ := by
    have h1 : (comapHeightOne e w).intValuation x ≤ WithZero.exp (-(n₁ : ℤ)) := by
      rw [hm1_eq, hn₁]
    have h2 := (hiff n₁).mp h1
    rw [hm2_eq, WithZero.exp_le_exp] at h2
    omega
  have h21 : n₂ ≤ n₁ := by
    have h2 : w.intValuation (e x) ≤ WithZero.exp (-(n₂ : ℤ)) := by
      rw [hm2_eq, hn₂]
    have h1 := (hiff n₂).mpr h2
    rw [hm1_eq, WithZero.exp_le_exp] at h1
    omega
  rw [hm1_eq, hm2_eq]
  have hm_eq : Multiplicative.toAdd m₁ = Multiplicative.toAdd m₂ := by omega
  exact congrArg WithZero.exp hm_eq

private lemma comapHeightOne_valuation {R L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    (eL : L ≃+* L) (eR : R ≃+* R)
    (hcompat : ∀ r : R, algebraMap R L (eR r) = eL (algebraMap R L r))
    (w : HeightOneSpectrum R) (x : L) :
    (comapHeightOne eR w).valuation L x = w.valuation L (eL x) := by
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hes0 : eR s ≠ 0 := fun h ↦ hs0 (eR.injective (h.trans (map_zero _).symm))
  rw [map_div₀, map_div₀, map_div₀, ← hcompat r, ← hcompat s,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    comapHeightOne_intValuation, comapHeightOne_intValuation]

/-! ### Structural properties of `infPolySubring p` -/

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
    have hmem : r ∈ Ideal.comap e.toRingHom I :=
      hr.symm ▸ Submodule.subset_span (Set.mem_singleton r)
    exact hmem

/-- The ideal `(u_∞) = (t⁻¹)` of `infPolySubring p` is prime. -/
theorem prime_span_infPolyUInf (p : ℕ) [Fact p.Prime] :
    (Ideal.span {infPolyUInf p} : Ideal (infPolySubring p)).IsPrime := by
  rw [Ideal.span_singleton_prime (infPolyUInf_ne_zero p)]
  let e := infPolyEquiv p
  have hX : Prime (Polynomial.X : Polynomial (ZMod p)) := Polynomial.prime_X
  have hu : e Polynomial.X = infPolyUInf p := rfl
  refine ⟨infPolyUInf_ne_zero p, fun hun ↦ hX.not_isUnit ?_, fun a b hdvd ↦ ?_⟩
  · have h := hun.map e.symm.toRingHom
    change IsUnit (e.symm (infPolyUInf p)) at h
    rw [← hu, RingEquiv.symm_apply_apply] at h
    exact h
  · rcases hdvd with ⟨c, hc⟩
    have hc' : e.symm a * e.symm b = Polynomial.X * e.symm c := by
      have h := congrArg e.symm hc
      rw [map_mul, map_mul, ← hu, RingEquiv.symm_apply_apply] at h
      exact h
    rcases hX.dvd_or_dvd ⟨e.symm c, hc'⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      refine ⟨e q, ?_⟩
      have h := congrArg e hq
      rw [RingEquiv.apply_symm_apply, map_mul, hu] at h
      exact h
    · right
      refine ⟨e q, ?_⟩
      have h := congrArg e hq
      rw [RingEquiv.apply_symm_apply, map_mul, hu] at h
      exact h

/-- The residue field of `infPolySubring p` at `(u_∞)` has cardinality `p`. -/
theorem cardQuot_span_infPolyUInf_eq (p : ℕ) [Fact p.Prime] :
    (Ideal.span {infPolyUInf p} : Ideal (infPolySubring p)).cardQuot = p := by
  let Ainf := infPolySubring p
  let φ : Ainf →+* ZMod p := (Polynomial.evalRingHom 0).comp (infPolyEquiv p).symm.toRingHom
  have hker : RingHom.ker φ = Ideal.span {infPolyUInf p} := by
    ext x
    rw [RingHom.mem_ker]
    change Polynomial.eval 0 ((infPolyEquiv p).symm x) = 0 ↔ x ∈ Ideal.span {infPolyUInf p}
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff, Ideal.mem_span_singleton]
    have hu : infPolyEquiv p Polynomial.X = infPolyUInf p := rfl
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨infPolyEquiv p q, ?_⟩
      have h1 := congrArg (infPolyEquiv p) hq
      rw [RingEquiv.apply_symm_apply, map_mul, hu] at h1
      exact h1
    · rintro ⟨c, rfl⟩
      refine ⟨(infPolyEquiv p).symm c, ?_⟩
      rw [← hu, map_mul, RingEquiv.symm_apply_apply]
  have hquot_equiv : (Ainf ⧸ (Ideal.span {infPolyUInf p} : Ideal Ainf)) ≃+* ZMod p :=
    (Ideal.quotientEquivAlgOfEq Ainf hker.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective fun c ↦
        ⟨infPolyEquiv p (Polynomial.C c), by simp [φ]⟩)
  change Nat.card (Ainf ⧸ (Ideal.span {infPolyUInf p} : Ideal Ainf)) = p
  rw [Nat.card_congr hquot_equiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card p]

/-! ### Ramification and inertia equality under an `Ainf`-automorphism -/

private lemma ramification_inertia_eq_of_comapHeightOne (p : ℕ) [Fact p.Prime]
    {L : Type*} [Field L]
    [Algebra (FractionRing (Polynomial (ZMod p))) L]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) L]
    [Algebra (infPolySubring p) L]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) L]
    [IsDedekindDomain (integralClosure (infPolySubring p) L)]
    (σO : integralClosure (infPolySubring p) L ≃+* integralClosure (infPolySubring p) L)
    (hσO_fix_A : ∀ r : infPolySubring p,
      σO (algebraMap (infPolySubring p) (integralClosure (infPolySubring p) L) r) =
        algebraMap (infPolySubring p) (integralClosure (infPolySubring p) L) r)
    (w₁ : HeightOneSpectrum (integralClosure (infPolySubring p) L))
    (hw₁_uInf : algebraMap (infPolySubring p) (integralClosure (infPolySubring p) L)
      (infPolyUInf p) ∈ w₁.asIdeal) :
    let w₁' := comapHeightOne σO w₁
    Ideal.ramificationIdx w₁'.asIdeal (infPolySubring p) =
        Ideal.ramificationIdx w₁.asIdeal (infPolySubring p) ∧
      Ideal.inertiaDeg w₁'.asIdeal (infPolySubring p) =
        Ideal.inertiaDeg w₁.asIdeal (infPolySubring p) := by
  intro w₁'
  let Ainf := infPolySubring p
  let F := FractionRing (Polynomial (ZMod p))
  let Oinf := integralClosure Ainf L
  have : IsFractionRing Ainf F := infPolySubring_isFractionRing p
  have : IsPrincipalIdealRing Ainf := isPrincipalIdealRing_infPolySubring p
  have : IsDedekindDomain Ainf := inferInstance
  have : Module.Finite Ainf Oinf :=
    moduleFinite_integralClosure_of_ringEquiv_polyZMod p F (infPolyEquiv p)
  have hp_prime : (Ideal.span {infPolyUInf p} : Ideal Ainf).IsPrime := prime_span_infPolyUInf p
  have hp_ne_bot : (Ideal.span {infPolyUInf p} : Ideal Ainf) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact infPolyUInf_ne_zero p
  have hp_max : (Ideal.span {infPolyUInf p} : Ideal Ainf).IsMaximal :=
    hp_prime.isMaximal hp_ne_bot
  let pInf : HeightOneSpectrum Ainf := ⟨Ideal.span {infPolyUInf p}, hp_prime, hp_ne_bot⟩
  have hw₁'_uInf : algebraMap Ainf Oinf (infPolyUInf p) ∈ w₁'.asIdeal := by
    change σO (algebraMap Ainf Oinf (infPolyUInf p)) ∈ w₁.asIdeal
    rw [hσO_fix_A]
    exact hw₁_uInf
  have hover1 : w₁.asIdeal.LiesOver pInf.asIdeal := by
    refine ⟨le_antisymm ?_ ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem]; exact hw₁_uInf
    · have hcp : (Ideal.comap (algebraMap Ainf Oinf) w₁.asIdeal).IsPrime :=
        Ideal.comap_isPrime _ _
      exact (hp_max.eq_of_le hcp.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hw₁_uInf)).ge
  have hover1' : w₁'.asIdeal.LiesOver pInf.asIdeal := by
    refine ⟨le_antisymm ?_ ?_⟩
    · rw [Ideal.span_singleton_le_iff_mem]; exact hw₁'_uInf
    · have hcp : (Ideal.comap (algebraMap Ainf Oinf) w₁'.asIdeal).IsPrime :=
        Ideal.comap_isPrime _ _
      exact (hp_max.eq_of_le hcp.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hw₁'_uInf)).ge
  have : Module.IsTorsionFree Ainf Oinf := Module.IsTorsionFree.of_smul_eq_zero fun r x h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    refine h.imp (fun hr ↦ ?_) id
    have h1 : algebraMap Ainf L r = 0 := congrArg Subtype.val hr
    rw [IsScalarTower.algebraMap_apply Ainf F L] at h1
    exact IsFractionRing.injective Ainf F
      ((algebraMap F L).injective (h1.trans (map_zero _).symm))
  constructor
  · have h1 := HeightOneSpectrum.intValuation_liesOver pInf w₁ (infPolyUInf p)
    have h2 := HeightOneSpectrum.intValuation_liesOver pInf w₁' (infPolyUInf p)
    have hval_eq : w₁'.intValuation (algebraMap Ainf Oinf (infPolyUInf p)) =
        w₁.intValuation (algebraMap Ainf Oinf (infPolyUInf p)) := by
      rw [comapHeightOne_intValuation, hσO_fix_A]
    have hp_val : pInf.intValuation (infPolyUInf p) = WithZero.exp (-1 : ℤ) := by
      have hle : pInf.intValuation (infPolyUInf p) ≤ WithZero.exp (-(1 : ℕ) : ℤ) :=
        (pInf.intValuation_le_pow_iff_mem _ 1).mpr (by simp [pInf])
      have hge : ¬ pInf.intValuation (infPolyUInf p) ≤ WithZero.exp (-(2 : ℕ) : ℤ) := by
        rw [pInf.intValuation_le_pow_iff_mem]
        intro hmem
        have hsq_id : pInf.asIdeal ^ 2 = Ideal.span {(infPolyUInf p) ^ 2} :=
          Ideal.span_singleton_pow (infPolyUInf p) 2
        rw [hsq_id] at hmem
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
        have h1u : 1 = infPolyUInf p * c := by
          apply mul_left_cancel₀ (infPolyUInf_ne_zero p)
          linear_combination hc
        have hu_unit : IsUnit (infPolyUInf p) := isUnit_iff_exists_inv.mpr ⟨c, h1u.symm⟩
        exact hp_prime.ne_top ((Ideal.span_singleton_eq_top).mpr hu_unit)
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp
        (pInf.intValuation_ne_zero (infPolyUInf p) (infPolyUInf_ne_zero p))
      have hm_eq : pInf.intValuation (infPolyUInf p) = WithZero.exp (Multiplicative.toAdd m) :=
        hm.symm
      rw [hm_eq] at hle hge ⊢
      have hm1 : Multiplicative.toAdd m ≤ -1 := WithZero.exp_le_exp.mp hle
      have hm2 : ¬ Multiplicative.toAdd m ≤ -2 := fun h ↦ hge (WithZero.exp_le_exp.mpr h)
      have hmeq : Multiplicative.toAdd m = -1 := by omega
      exact congrArg WithZero.exp hmeq
    have hpow_eq : pInf.intValuation (infPolyUInf p) ^ Ideal.ramificationIdx w₁'.asIdeal Ainf =
        pInf.intValuation (infPolyUInf p) ^ Ideal.ramificationIdx w₁.asIdeal Ainf := by
      rw [h2, h1, hval_eq]
    rw [hp_val, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hpow_eq
    have hinj := WithZero.exp_injective hpow_eq
    dsimp only [Ainf] at hinj
    omega
  · have hw₁_max : w₁.asIdeal.IsMaximal := w₁.isMaximal
    have hw₁'_max : w₁'.asIdeal.IsMaximal := w₁'.isMaximal
    have hq1 := Ideal.cardQuot_pow_inertiaDeg (Ideal.span {infPolyUInf p} : Ideal Ainf) w₁.asIdeal
    have hq1' := Ideal.cardQuot_pow_inertiaDeg (Ideal.span {infPolyUInf p} : Ideal Ainf) w₁'.asIdeal
    have hmap_eq : Ideal.map σO.toRingHom w₁'.asIdeal = w₁.asIdeal := by
      ext r
      rw [Ideal.mem_map_iff_of_surjective σO.toRingHom σO.surjective]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hr
        refine ⟨σO.symm r, ?_, by simp⟩
        change σO (σO.symm r) ∈ w₁.asIdeal; simpa using hr
    let eqQ : (Oinf ⧸ w₁'.asIdeal) ≃+* (Oinf ⧸ w₁.asIdeal) :=
      Ideal.quotientEquiv w₁'.asIdeal w₁.asIdeal σO hmap_eq.symm
    have hcard_eq : w₁'.asIdeal.cardQuot = w₁.asIdeal.cardQuot :=
      Nat.card_congr eqQ.toEquiv
    have hbase_gt1 : 1 < (Ideal.span {infPolyUInf p} : Ideal Ainf).cardQuot := by
      rw [cardQuot_span_infPolyUInf_eq p]
      exact (Fact.out : p.Prime).one_lt
    have hpow : (Ideal.span {infPolyUInf p} : Ideal Ainf).cardQuot ^
          Ideal.inertiaDeg w₁'.asIdeal Ainf =
        (Ideal.span {infPolyUInf p} : Ideal Ainf).cardQuot ^
          Ideal.inertiaDeg w₁.asIdeal Ainf := by
      rw [hq1', hq1, hcard_eq]
    exact Nat.pow_right_injective hbase_gt1 hpow

/-! ### Fixing other infinity places via ramification -/

private lemma not_three_primesOver_of_finrank_two {Dinf Oinf : Type*}
    [CommRing Dinf] [IsDedekindDomain Dinf] [CommRing Oinf] [IsDedekindDomain Oinf]
    [Algebra Dinf Oinf] [FaithfulSMul Dinf Oinf] [Module.Finite Dinf Oinf]
    [Module.IsTorsionFree Dinf Oinf]
    (hfinrank_DO : Module.finrank Dinf Oinf = 2)
    (v₁ : HeightOneSpectrum Dinf) (hfin : (v₁.asIdeal.primesOver Oinf).Finite)
    (w₁ w₁' w : HeightOneSpectrum Oinf)
    (hw₁ : w₁.asIdeal.LiesOver v₁.asIdeal)
    (hw₁' : w₁'.asIdeal.LiesOver v₁.asIdeal)
    (hw : w.asIdeal.LiesOver v₁.asIdeal)
    (h1 : w₁ ≠ w₁') (h2 : w ≠ w₁) (h3 : w ≠ w₁') : False := by
  classical
  let _ : Fintype (v₁.asIdeal.primesOver Oinf) := hfin.fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := Dinf) (S := Oinf) (p := v₁.asIdeal)
  rw [hfinrank_DO] at hsum
  let p1 : v₁.asIdeal.primesOver Oinf := ⟨w₁.asIdeal, w₁.isPrime, hw₁⟩
  let p1' : v₁.asIdeal.primesOver Oinf := ⟨w₁'.asIdeal, w₁'.isPrime, hw₁'⟩
  let pw : v₁.asIdeal.primesOver Oinf := ⟨w.asIdeal, w.isPrime, hw⟩
  have hp1_ne : p1 ≠ p1' := fun h ↦ h1 (HeightOneSpectrum.ext (congrArg Subtype.val h))
  have hpw_ne1 : pw ≠ p1 := fun h ↦ h2 (HeightOneSpectrum.ext (congrArg Subtype.val h))
  have hpw_ne1' : pw ≠ p1' := fun h ↦ h3 (HeightOneSpectrum.ext (congrArg Subtype.val h))
  have hpos : ∀ q : v₁.asIdeal.primesOver Oinf,
      1 ≤ Ideal.ramificationIdx q.1 Dinf * Ideal.inertiaDeg q.1 Dinf := fun q ↦ by
    have : q.1.IsPrime := q.2.1
    have : q.1.LiesOver v₁.asIdeal := q.2.2
    exact Nat.mul_pos (Ideal.ramificationIdx_pos_of_isDedekindDomain' (R := Dinf) q.1 v₁.ne_bot)
      (Ideal.inertiaDeg_pos q.1 Dinf)
  have hge3 : 3 ≤ ∑ q : v₁.asIdeal.primesOver Oinf,
      Ideal.ramificationIdx q.1 Dinf * Ideal.inertiaDeg q.1 Dinf := by
    calc 3 = ∑ _q ∈ ({p1, p1', pw} : Finset (v₁.asIdeal.primesOver Oinf)), 1 := by
          rw [Finset.sum_const, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · simp
          · simp [hpw_ne1'.symm]
          · simp [hp1_ne, hpw_ne1.symm]
      _ ≤ ∑ q ∈ ({p1, p1', pw} : Finset (v₁.asIdeal.primesOver Oinf)),
            Ideal.ramificationIdx q.1 Dinf * Ideal.inertiaDeg q.1 Dinf :=
          Finset.sum_le_sum fun q _ ↦ hpos q
      _ ≤ ∑ q : v₁.asIdeal.primesOver Oinf,
            Ideal.ramificationIdx q.1 Dinf * Ideal.inertiaDeg q.1 Dinf :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

private lemma valuation_liesOver_aux {A B K : Type*} (L : Type*)
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [IsFractionRing B L] [Algebra K L]
    [Algebra A B] [Module.IsTorsionFree A B]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
    (hw : w.asIdeal.LiesOver v.asIdeal) (x : K)
    (hcompat : ∀ r : A, algebraMap B L (algebraMap A B r) = algebraMap K L (algebraMap A K r)) :
    v.valuation K x ^ Ideal.ramificationIdx w.asIdeal A = w.valuation L (algebraMap K L x) := by
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun r ↦ (hcompat r).symm
  exact HeightOneSpectrum.valuation_liesOver L v w x

private lemma comapHeightOne_eq_self_of_ramified {Dinf Oinf K L : Type*}
    [CommRing Dinf] [IsDedekindDomain Dinf] [CommRing Oinf] [IsDedekindDomain Oinf]
    [Field K] [Field L] [Algebra Dinf K] [IsFractionRing Dinf K]
    [Algebra Oinf L] [IsFractionRing Oinf L] [Algebra K L]
    [Algebra Dinf Oinf] [FaithfulSMul Dinf Oinf]
    [Module.Finite Dinf Oinf] [Module.IsTorsionFree Dinf Oinf]
    (hfinrank_DO : Module.finrank Dinf Oinf = 2)
    (σO : Oinf ≃+* Oinf)
    (hσ_over : ∀ (v : HeightOneSpectrum Dinf) (w : HeightOneSpectrum Oinf),
      w.asIdeal.LiesOver v.asIdeal → (comapHeightOne σO w).asIdeal.LiesOver v.asIdeal)
    (hfin_over : ∀ v : HeightOneSpectrum Dinf, (v.asIdeal.primesOver Oinf).Finite)
    {a b : K} (hb : b ≠ 0) {θ : L}
    (hθ : θ ^ 2 + algebraMap K L a * θ + algebraMap K L b = 0)
    (v : HeightOneSpectrum Dinf) (w : HeightOneSpectrum Oinf)
    (hw_over : w.asIdeal.LiesOver v.asIdeal)
    (hval_a : w.valuation L (algebraMap K L a) =
      v.valuation K a ^ Ideal.ramificationIdx w.asIdeal Dinf)
    (hval_b : w.valuation L (algebraMap K L b) =
      v.valuation K b ^ Ideal.ramificationIdx w.asIdeal Dinf)
    (hlt_v : v.valuation K a ^ 2 < v.valuation K b)
    (k : ℤ) (hodd_v : v.valuation K b = WithZero.exp (2 * k + 1)) :
    comapHeightOne σO w = w := by
  classical
  let e : ℕ := Ideal.ramificationIdx w.asIdeal Dinf
  have he_pos : 0 < e := Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  have hwa_lt_wb : w.valuation L (algebraMap K L a) ^ 2 < w.valuation L (algebraMap K L b) := by
    rw [hval_a, hval_b, ← pow_mul, mul_comm e 2, pow_mul]
    exact pow_lt_pow_left₀ hlt_v zero_le he_pos.ne'
  have hθ_gt : w.valuation L (algebraMap K L a) < w.valuation L θ := by
    by_contra hle
    push Not at hle
    have h1 : w.valuation L (θ ^ 2) ≤ w.valuation L (algebraMap K L a) ^ 2 := by
      rw [map_pow, sq, sq]; exact mul_le_mul' hle hle
    have h2 : w.valuation L (algebraMap K L a * θ) ≤ w.valuation L (algebraMap K L a) ^ 2 := by
      rw [map_mul, sq]; exact mul_le_mul' le_rfl hle
    have hb_eq : -(algebraMap K L b) = θ ^ 2 + algebraMap K L a * θ := by linear_combination -hθ
    have h3 : w.valuation L (algebraMap K L b) ≤ w.valuation L (algebraMap K L a) ^ 2 := by
      rw [← Valuation.map_neg, hb_eq]
      exact ((w.valuation L).map_add_le_max' _ _).trans (max_le h1 h2)
    exact not_lt_of_ge h3 hwa_lt_wb
  have hterm : w.valuation L (algebraMap K L a * θ) < w.valuation L (θ ^ 2) := by
    rw [map_mul, map_pow, sq]
    exact mul_lt_mul_of_pos_right hθ_gt (lt_of_le_of_lt zero_le hθ_gt)
  have hwb_eq : w.valuation L (algebraMap K L b) = w.valuation L θ ^ 2 := by
    have hb_eq : -(algebraMap K L b) = θ ^ 2 + algebraMap K L a * θ := by linear_combination -hθ
    rw [← Valuation.map_neg, hb_eq, add_comm, (w.valuation L).map_add_eq_of_lt_right hterm, map_pow]
  have hθ_ne : w.valuation L θ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hwb_eq
    have hbL : algebraMap K L b ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr hb
    exact ((Valuation.ne_zero_iff _).mpr hbL) hwb_eq
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hθ_ne
  have hwb_lhs : w.valuation L (algebraMap K L b) = WithZero.exp ((e : ℤ) * (2 * k + 1)) := by
    rw [hval_b, hodd_v, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have hwb_rhs : w.valuation L (algebraMap K L b) = WithZero.exp (2 * Multiplicative.toAdd m) := by
    rw [hwb_eq, ← hm]
    change WithZero.exp (Multiplicative.toAdd m) ^ 2 = _
    rw [← WithZero.exp_nsmul, nsmul_eq_mul]
    rfl
  have he_even : (e : ℤ) * (2 * k + 1) = 2 * Multiplicative.toAdd m :=
    WithZero.exp_injective (hwb_lhs.symm.trans hwb_rhs)
  have he_ge2 : 2 ≤ e := by
    by_contra hlt2
    have he1 : e = 1 := by omega
    rw [he1] at he_even
    omega
  by_contra hne_σ
  let _ : Fintype (v.asIdeal.primesOver Oinf) := (hfin_over v).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := Dinf) (S := Oinf) (p := v.asIdeal)
  rw [hfinrank_DO] at hsum
  let pw : v.asIdeal.primesOver Oinf := ⟨w.asIdeal, w.isPrime, hw_over⟩
  let pw' : v.asIdeal.primesOver Oinf :=
    ⟨(comapHeightOne σO w).asIdeal, (comapHeightOne σO w).isPrime, hσ_over v w hw_over⟩
  have hne_p : pw ≠ pw' := fun h ↦
    hne_σ (HeightOneSpectrum.ext (congrArg Subtype.val h).symm)
  have hf_w : 1 ≤ Ideal.inertiaDeg w.asIdeal Dinf := Ideal.inertiaDeg_pos w.asIdeal Dinf
  have hterm1 : 2 ≤ Ideal.ramificationIdx pw.1 Dinf * Ideal.inertiaDeg pw.1 Dinf := by
    change 2 ≤ e * Ideal.inertiaDeg w.asIdeal Dinf; nlinarith
  have hterm2 : 1 ≤ Ideal.ramificationIdx pw'.1 Dinf * Ideal.inertiaDeg pw'.1 Dinf := by
    have : pw'.1.IsPrime := pw'.2.1
    have : pw'.1.LiesOver v.asIdeal := pw'.2.2
    exact Nat.mul_pos (Ideal.ramificationIdx_pos_of_isDedekindDomain' pw'.1 v.ne_bot)
      (Ideal.inertiaDeg_pos pw'.1 Dinf)
  have hge3 : 3 ≤ ∑ q : v.asIdeal.primesOver Oinf,
      Ideal.ramificationIdx q.1 Dinf * Ideal.inertiaDeg q.1 Dinf := by
    calc 3 ≤ Ideal.ramificationIdx pw.1 Dinf * Ideal.inertiaDeg pw.1 Dinf +
            Ideal.ramificationIdx pw'.1 Dinf * Ideal.inertiaDeg pw'.1 Dinf := by omega
      _ = ∑ q ∈ ({pw, pw'} : Finset (v.asIdeal.primesOver Oinf)),
            Ideal.ramificationIdx q.1 Dinf * Ideal.inertiaDeg q.1 Dinf := by
          rw [Finset.sum_pair hne_p]
      _ ≤ ∑ q : v.asIdeal.primesOver Oinf,
            Ideal.ramificationIdx q.1 Dinf * Ideal.inertiaDeg q.1 Dinf :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

private lemma ne_of_val_prod_lt_one_add_eq_neg_one {Oinf L : Type*}
    [CommRing Oinf] [IsDedekindDomain Oinf] [Field L] [Algebra Oinf L] [IsFractionRing Oinf L]
    (w₁ w₁' : HeightOneSpectrum Oinf) (σ : L ≃+* L)
    (hw₁'_val : ∀ x : L, w₁'.valuation L x = w₁.valuation L (σ x))
    {y : L} (hy' : σ y = -1 - y) (hprod : w₁.valuation L (y * σ y) < 1) :
    w₁ ≠ w₁' := by
  intro heq
  have hval_eq : w₁.valuation L (σ y) = w₁.valuation L y := by
    rw [← hw₁'_val y, ← heq]
  have hy_lt : w₁.valuation L y < 1 := by
    rw [map_mul, hval_eq, ← sq] at hprod
    by_contra hge
    push Not at hge
    have hsq : (1 : WithZero (Multiplicative ℤ)) ≤ w₁.valuation L y ^ 2 := by
      rw [sq]; simpa using mul_le_mul' hge hge
    exact not_lt_of_ge hsq hprod
  have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ max (w₁.valuation L y) (w₁.valuation L (σ y)) := by
    have hsum : (-1 : L) = y + σ y := by rw [hy']; ring
    have hle : w₁.valuation L (y + σ y) ≤ max (w₁.valuation L y) (w₁.valuation L (σ y)) :=
      (w₁.valuation L).map_add_le_max' y (σ y)
    rw [← hsum, Valuation.map_neg, map_one] at hle
    exact hle
  rw [hval_eq, max_self] at h1
  exact not_lt_of_ge h1 hy_lt

private lemma exists_split_inf_places_core {Ainf Dinf Oinf K L : Type*}
    [CommRing Ainf] [CommRing Dinf] [IsDedekindDomain Dinf] [CommRing Oinf] [IsDedekindDomain Oinf]
    [Field K] [Field L] [Algebra Dinf K] [IsFractionRing Dinf K]
    [Algebra Oinf L] [IsFractionRing Oinf L] [Algebra K L]
    [Algebra Ainf Dinf] [Algebra Ainf Oinf] [Algebra Dinf Oinf]
    [IsScalarTower Ainf Dinf Oinf] [FaithfulSMul Dinf Oinf] [Module.Finite Dinf Oinf]
    [Algebra.IsIntegral Dinf Oinf] [Module.IsTorsionFree Dinf Oinf]
    (hDO_inj : Function.Injective (algebraMap Dinf Oinf))
    (hcompat_DO : ∀ r : Dinf,
      algebraMap Oinf L (algebraMap Dinf Oinf r) = algebraMap K L (algebraMap Dinf K r))
    (hfinrank_DO : Module.finrank Dinf Oinf = 2)
    (σ : L ≃+* L) (σO : Oinf ≃+* Oinf)
    (hσ_fix_K : ∀ x : K, σ (algebraMap K L x) = algebraMap K L x)
    (hσO_compat : ∀ r : Oinf, algebraMap Oinf L (σO r) = σ (algebraMap Oinf L r))
    (hσO_fix_D : ∀ r : Dinf, σO (algebraMap Dinf Oinf r) = algebraMap Dinf Oinf r)
    (hσO_fix_A : ∀ r : Ainf, σO (algebraMap Ainf Oinf r) = algebraMap Ainf Oinf r)
    (uInf : Ainf) (huInf_D : algebraMap Ainf Dinf uInf ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {θ : L}
    (hθ : θ ^ 2 + algebraMap K L a * θ + algebraMap K L b = 0)
    (hσθ : σ θ = -algebraMap K L a - θ) (hθ_mul : θ * σ θ = algebraMap K L b)
    (v₁ : HeightOneSpectrum Dinf) (hv₁ : algebraMap Ainf Dinf uInf ∈ v₁.asIdeal)
    (hlt : v₁.valuation K (b / a ^ 2) < 1)
    (hram : ∀ v : HeightOneSpectrum Dinf, algebraMap Ainf Dinf uInf ∈ v.asIdeal → v ≠ v₁ →
      v.valuation K a ^ 2 < v.valuation K b ∧
        ∃ k : ℤ, v.valuation K b = WithZero.exp (2 * k + 1)) :
    ∃ w₁ : HeightOneSpectrum Oinf,
      let w₁' := comapHeightOne σO w₁
      w₁ ≠ w₁' ∧
      algebraMap Ainf Oinf uInf ∈ w₁.asIdeal ∧
      algebraMap Ainf Oinf uInf ∈ w₁'.asIdeal ∧
      (∀ x : L, w₁'.valuation L x = w₁.valuation L (σ x)) ∧
      (∀ w : HeightOneSpectrum Oinf,
        algebraMap Ainf Oinf uInf ∈ w.asIdeal → w ≠ w₁ → w ≠ w₁' →
        ∀ x : L, w.valuation L (σ x) = w.valuation L x) := by
  classical
  have hfin_over : ∀ v : HeightOneSpectrum Dinf, (v.asIdeal.primesOver Oinf).Finite := by
    intro v
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hxO : algebraMap Dinf Oinf x ≠ 0 :=
      fun h ↦ hx0 (hDO_inj (h.trans (map_zero _).symm))
    have hfin := finite_heightOneSpectrum_containing hxO
    let _ : Finite ↑{w : HeightOneSpectrum Oinf | algebraMap Dinf Oinf x ∈ w.asIdeal} :=
      Set.finite_coe_iff.mpr hfin
    let toH : v.asIdeal.primesOver Oinf → HeightOneSpectrum Oinf := fun q ↦
      { asIdeal := q.1
        isPrime := q.2.1
        ne_bot := by
          intro hbot
          have hmem : x ∈ Ideal.comap (algebraMap Dinf Oinf) q.1 := by
            have hov := q.2.2.over
            rwa [hov] at hx
          rw [hbot, Ideal.mem_comap, Ideal.mem_bot] at hmem
          exact hxO hmem }
    have htoH_inj : Function.Injective toH := fun q₁ q₂ h ↦
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)
    have hrange : Set.range toH ⊆
        {w : HeightOneSpectrum Oinf | algebraMap Dinf Oinf x ∈ w.asIdeal} := by
      rintro _ ⟨q, rfl⟩
      have hov := q.2.2.over
      have hmem : x ∈ Ideal.comap (algebraMap Dinf Oinf) q.1 := by rwa [hov] at hx
      exact hmem
    exact Set.finite_coe_iff.mp (Finite.of_injective
      (Set.codRestrict toH _ (fun q ↦ hrange ⟨q, rfl⟩))
      (fun _ _ h ↦ htoH_inj (congrArg Subtype.val h)))
  have hσ_over : ∀ (v : HeightOneSpectrum Dinf) (w : HeightOneSpectrum Oinf),
      w.asIdeal.LiesOver v.asIdeal → (comapHeightOne σO w).asIdeal.LiesOver v.asIdeal := by
    intro v w hw
    refine ⟨Ideal.ext fun r ↦ ?_⟩
    change r ∈ v.asIdeal ↔ σO (algebraMap Dinf Oinf r) ∈ w.asIdeal
    rw [hσO_fix_D r]
    exact Ideal.ext_iff.mp hw.over r
  obtain ⟨q₁⟩ := Ideal.nonempty_primesOver (S := Oinf) v₁.asIdeal
  let w₁ : HeightOneSpectrum Oinf :=
    { asIdeal := q₁.1
      isPrime := q₁.2.1
      ne_bot := by
        intro hbot
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v₁.ne_bot
        have hov := q₁.2.2.over
        have hmem : x ∈ Ideal.comap (algebraMap Dinf Oinf) q₁.1 := by rwa [hov] at hx
        rw [hbot, Ideal.mem_comap, Ideal.mem_bot] at hmem
        exact hx0 (hDO_inj (hmem.trans (map_zero _).symm)) }
  have hw₁_over : w₁.asIdeal.LiesOver v₁.asIdeal := q₁.2.2
  let w₁' : HeightOneSpectrum Oinf := comapHeightOne σO w₁
  have hw₁'_over : w₁'.asIdeal.LiesOver v₁.asIdeal := hσ_over v₁ w₁ hw₁_over
  have hw₁_uInf : algebraMap Ainf Oinf uInf ∈ w₁.asIdeal := by
    rw [IsScalarTower.algebraMap_apply Ainf Dinf Oinf]
    exact (Ideal.ext_iff.mp hw₁_over.over _).mp hv₁
  have hw₁'_uInf : algebraMap Ainf Oinf uInf ∈ w₁'.asIdeal := by
    change σO (algebraMap Ainf Oinf uInf) ∈ w₁.asIdeal
    rw [hσO_fix_A]
    exact hw₁_uInf
  have hw₁'_val : ∀ x : L, w₁'.valuation L x = w₁.valuation L (σ x) :=
    comapHeightOne_valuation σ σO hσO_compat w₁
  have hw₁_ne : w₁ ≠ w₁' := by
    have haL : algebraMap K L a ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha
    let y : L := θ / algebraMap K L a
    have hy'_eq : σ y = -1 - y := by
      dsimp only [y]
      rw [map_div₀, hσθ, hσ_fix_K]
      field_simp [haL]
    have hy_prod : y * σ y = algebraMap K L (b / a ^ 2) := by
      dsimp only [y]
      rw [map_div₀, hσ_fix_K, div_mul_div_comm, hθ_mul, map_div₀, map_pow, sq]
    have he_pos : 0 < Ideal.ramificationIdx w₁.asIdeal Dinf :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain' w₁.asIdeal v₁.ne_bot
    have hprod_lt : w₁.valuation L (y * σ y) < 1 := by
      rw [hy_prod, ← valuation_liesOver_aux L v₁ w₁ hw₁_over _ hcompat_DO]
      exact pow_lt_one₀ zero_le hlt he_pos.ne'
    exact ne_of_val_prod_lt_one_add_eq_neg_one w₁ w₁' σ hw₁'_val hy'_eq hprod_lt
  have hfix : ∀ w : HeightOneSpectrum Oinf,
      algebraMap Ainf Oinf uInf ∈ w.asIdeal → w ≠ w₁ → w ≠ w₁' →
      ∀ x : L, w.valuation L (σ x) = w.valuation L x := by
    intro w hw hne1 hne1' x
    let v_id : Ideal Dinf := Ideal.comap (algebraMap Dinf Oinf) w.asIdeal
    have hv_prime : v_id.IsPrime := Ideal.comap_isPrime _ _
    have hu_in_v : algebraMap Ainf Dinf uInf ∈ v_id := by
      change algebraMap Dinf Oinf (algebraMap Ainf Dinf uInf) ∈ w.asIdeal
      rwa [← IsScalarTower.algebraMap_apply Ainf Dinf Oinf]
    have hv_ne_bot : v_id ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hu_in_v
      exact huInf_D hu_in_v
    let v : HeightOneSpectrum Dinf := ⟨v_id, hv_prime, hv_ne_bot⟩
    have hw_over : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have hv_ne_v₁ : v ≠ v₁ := fun hvv₁ ↦
      not_three_primesOver_of_finrank_two hfinrank_DO v₁ (hfin_over v₁) w₁ w₁' w
        hw₁_over hw₁'_over (hvv₁ ▸ hw_over) hw₁_ne hne1 hne1'
    obtain ⟨hlt_v, k, hodd_v⟩ := hram v hu_in_v hv_ne_v₁
    have hval_a := (valuation_liesOver_aux L v w hw_over a hcompat_DO).symm
    have hval_b := (valuation_liesOver_aux L v w hw_over b hcompat_DO).symm
    have hw_fix : comapHeightOne σO w = w :=
      comapHeightOne_eq_self_of_ramified hfinrank_DO σO hσ_over hfin_over hb hθ
        v w hw_over hval_a hval_b hlt_v k hodd_v
    rw [← comapHeightOne_valuation σ σO hσO_compat w x, hw_fix]
  exact ⟨w₁, hw₁_ne, hw₁_uInf, hw₁'_uInf, hw₁'_val, hfix⟩

/-! ### Main splitting and ramification theorem -/

/-- Under the hypotheses of `exists_quad_coeffs`, in `L = AdjoinRoot (quadPoly (a : K) (b : K))`
the infinity place `v₁` splits into two distinct infinity places `w₁ ≠ w₁'` swapped by `σ` (with
equal ramification indices and inertia degrees over `infPolySubring p`), and every other infinity
place of `L` is fixed by `σ`. -/
theorem exists_split_inf_places_of_quad_coeffs (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [Algebra (FractionRing (Polynomial (ZMod p))) K]
    [FiniteDimensional (FractionRing (Polynomial (ZMod p))) K]
    [Algebra (Polynomial (ZMod p)) K]
    [Algebra (infPolySubring p) K]
    [IsScalarTower (infPolySubring p) (FractionRing (Polynomial (ZMod p))) K]
    [IsDedekindDomain (integralClosure (infPolySubring p) K)]
    [IsFractionRing (integralClosure (infPolySubring p) K) K]
    (a b : integralClosure (Polynomial (ZMod p)) K) (ha : a ≠ 0) (hb : b ≠ 0)
    [Fact (Irreducible (quadPoly (a : K) (b : K)))]
    [IsDedekindDomain
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))]
    [IsFractionRing
      (integralClosure (infPolySubring p) (AdjoinRoot (quadPoly (a : K) (b : K))))
      (AdjoinRoot (quadPoly (a : K) (b : K)))]
    (v₁ : HeightOneSpectrum (integralClosure (infPolySubring p) K))
    (hv₁ : algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K)
      (infPolyUInf p) ∈ v₁.asIdeal)
    (hlt : v₁.valuation K ((b : K) / (a : K) ^ 2) < 1)
    (hram : ∀ v : HeightOneSpectrum (integralClosure (infPolySubring p) K),
      algebraMap (infPolySubring p) (integralClosure (infPolySubring p) K)
        (infPolyUInf p) ∈ v.asIdeal →
      v ≠ v₁ →
      v.valuation K (a : K) ^ 2 < v.valuation K (b : K) ∧
        ∃ k : ℤ, v.valuation K (b : K) = WithZero.exp (2 * k + 1)) :
    let Ainf := infPolySubring p
    let L := AdjoinRoot (quadPoly (a : K) (b : K))
    let Oinf := integralClosure Ainf L
    let σ := quadInvolution (a : K) (b : K)
    ∃ w₁ w₁' : HeightOneSpectrum Oinf,
      w₁ ≠ w₁' ∧
      algebraMap Ainf Oinf (infPolyUInf p) ∈ w₁.asIdeal ∧
      algebraMap Ainf Oinf (infPolyUInf p) ∈ w₁'.asIdeal ∧
      (∀ x : L, w₁'.valuation L x = w₁.valuation L (σ x)) ∧
      Ideal.ramificationIdx w₁'.asIdeal Ainf = Ideal.ramificationIdx w₁.asIdeal Ainf ∧
      Ideal.inertiaDeg w₁'.asIdeal Ainf = Ideal.inertiaDeg w₁.asIdeal Ainf ∧
      (∀ w : HeightOneSpectrum Oinf,
        algebraMap Ainf Oinf (infPolyUInf p) ∈ w.asIdeal → w ≠ w₁ → w ≠ w₁' →
        ∀ x : L, w.valuation L (σ x) = w.valuation L x) := by
  classical
  intro Ainf L Oinf σ
  let A := Polynomial (ZMod p)
  let F := FractionRing A
  let Dinf := integralClosure Ainf K
  have : IsFractionRing Ainf F := infPolySubring_isFractionRing p
  have : FiniteDimensional K L := quadExt_finiteDimensional (a : K) (b : K)
  have : FiniteDimensional F L := Module.Finite.trans K L
  have : Module.Finite Ainf Oinf :=
    moduleFinite_integralClosure_of_ringEquiv_polyZMod p F (infPolyEquiv p)
  let ιDO : Dinf →+* Oinf :=
    { toFun := fun x ↦ ⟨algebraMap K L x.1, x.2.map (IsScalarTower.toAlgHom Ainf K L)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
  let _ : Algebra Dinf Oinf := ιDO.toAlgebra
  have hDO_inj : Function.Injective (algebraMap Dinf Oinf) := fun x y h ↦
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
  have : FaithfulSMul Dinf Oinf := (faithfulSMul_iff_algebraMap_injective Dinf Oinf).mpr hDO_inj
  have : IsScalarTower Ainf Dinf Oinf := IsScalarTower.of_algebraMap_eq fun r ↦ by
    apply Subtype.ext
    change algebraMap Ainf L r = algebraMap K L (algebraMap Ainf K r)
    exact IsScalarTower.algebraMap_apply Ainf K L r
  have : Module.Finite Dinf Oinf := Module.Finite.of_restrictScalars_finite Ainf Dinf Oinf
  have : Algebra.IsIntegral Dinf Oinf := Algebra.IsIntegral.of_finite Dinf Oinf
  have : Module.IsTorsionFree Dinf Oinf := Module.IsTorsionFree.of_smul_eq_zero fun r x h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr ↦ hDO_inj (hr.trans (map_zero _).symm)) id
  have hfinrank_DO : Module.finrank Dinf Oinf = 2 := by
    have : IsScalarTower Dinf Oinf L := ⟨fun r x y ↦ by
      change (algebraMap K L r.1 * x.1) * y = r.1 • (x.1 * y)
      rw [Algebra.smul_def, mul_assoc]⟩
    rw [← IsFractionRing.finrank_eq Dinf K Oinf L, quadExt_finrank]
  have hσ_mem : ∀ x : Oinf, σ x.1 ∈ Oinf := fun x ↦
    x.2.map ((σ.toAlgHom).restrictScalars Ainf)
  let σO_hom : Oinf →+* Oinf :=
    { toFun := fun x ↦ ⟨σ x.1, hσ_mem x⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ x.1 y.1)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y ↦ Subtype.ext (map_add σ x.1 y.1) }
  have hσO_invol : ∀ x : Oinf, σO_hom (σO_hom x) = x := fun x ↦
    Subtype.ext (quadInvolution_invol (a : K) (b : K) x.1)
  let σO : Oinf ≃+* Oinf :=
    { σO_hom with
      invFun := σO_hom
      left_inv := hσO_invol
      right_inv := hσO_invol }
  have hσO_fix_D : ∀ r : Dinf, σO (algebraMap Dinf Oinf r) = algebraMap Dinf Oinf r := fun r ↦ by
    apply Subtype.ext
    change σ (algebraMap K L r.1) = algebraMap K L r.1
    exact AlgEquiv.commutes σ r.1
  have hσO_fix_A : ∀ r : Ainf, σO (algebraMap Ainf Oinf r) = algebraMap Ainf Oinf r := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply Ainf Dinf Oinf, hσO_fix_D]
  have huInf_D : algebraMap Ainf Dinf (infPolyUInf p) ≠ 0 := by
    intro h0
    have h1 : algebraMap Ainf K (infPolyUInf p) = 0 := congrArg Subtype.val h0
    rw [IsScalarTower.algebraMap_apply Ainf F K] at h1
    exact infPolyUInf_ne_zero p (Subtype.ext ((algebraMap F K).injective
      (h1.trans (map_zero _).symm)))
  have haK : (a : K) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  have hbK : (b : K) ≠ 0 := fun h ↦ hb (Subtype.ext h)
  obtain ⟨w₁, hw₁_ne, hw₁_uInf, hw₁'_uInf, hw₁'_val, hfix⟩ :=
    exists_split_inf_places_core hDO_inj (fun _ ↦ rfl) hfinrank_DO σ.toRingEquiv σO
      (fun x ↦ AlgEquiv.commutes σ x) (fun _ ↦ rfl) hσO_fix_D hσO_fix_A
      (infPolyUInf p) huInf_D haK hbK (root_sq_eq (a : K) (b : K))
      (quadInvolution_root (a : K) (b : K)) (root_mul_quadInvolution_root (a : K) (b : K))
      v₁ hv₁ hlt hram
  obtain ⟨hram_eq, hinert_eq⟩ :=
    ramification_inertia_eq_of_comapHeightOne p σO hσO_fix_A w₁ hw₁_uInf
  exact ⟨w₁, comapHeightOne σO w₁, hw₁_ne, hw₁_uInf, hw₁'_uInf, hw₁'_val, hram_eq, hinert_eq, hfix⟩

end FirstOrder.Ring
