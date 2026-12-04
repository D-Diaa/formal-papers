/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SmoothFinDiv
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SmoothInfDiv
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.NodeLocalDiv
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.NodeDivision
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LimitAspect
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Local Order Bounds on Twisted Elliptic Chains

For `D : TwistedChainSpec K E`, this module sets up the evaluation map `D.eval`, the pole/zero
divisors of `D.xF`, the Riemann–Roch spanning lemmas on `D.finChart` and `D.infChart`, and the
three local specialization upper bounds:
- `ord_lead_smooth_fin_le` at smooth finite points `(i, P)` (`P ≠ D.O`),
- `ord_lead_smooth_inf_le` at smooth infinity points `(i, D.O)`,
- `ord_lead_node_le` at nodes `(i, i + 1)`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

namespace TwistedChainSpec

universe u

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (D : TwistedChainSpec K E)

/-- Nonnegativity of the `HahnSeries.order` of an embedded formal power series. -/
theorem order_ofPowerSeries_nonneg {R : Type*} [CommRing R] (p : PowerSeries R) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ R p).order := by
  by_cases hp : p = 0
  · simp [hp]
  · have hne : HahnSeries.ofPowerSeries ℤ R p ≠ 0 :=
      fun h0 ↦ hp (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
    by_contra hlt
    push Not at hlt
    exact HahnSeries.coeff_order_eq_zero.not.mpr hne (ofPowerSeries_coeff_of_neg p hlt)

/-- Leading coefficient of an inverse Laurent series. -/
theorem leadingCoeff_inv_eq {R : Type*} [Field R] (x : LaurentSeries R) :
    (x⁻¹).leadingCoeff = x.leadingCoeff⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 := HahnSeries.leadingCoeff_mul x⁻¹ x
    rw [inv_mul_cancel₀ hx, HahnSeries.leadingCoeff_one] at h1
    exact eq_inv_of_mul_eq_one_left h1.symm

/-- Leading coefficient of a power of a Laurent series. -/
theorem leadingCoeff_pow_eq {R : Type*} [Field R] (x : LaurentSeries R) (m : ℕ) :
    (x ^ m).leadingCoeff = x.leadingCoeff ^ m := by
  induction m with
  | zero => simp [HahnSeries.leadingCoeff_one]
  | succ m ih => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ih]

/-- Coefficient of a finite sum of divisors at a place. -/
theorem coeff_sum_divisor {α k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset α) (f : α → Divisor k F) (Q : Place k F) :
    (∑ a ∈ S, f a) Q = ∑ a ∈ S, f a Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change WeilDivisor.coeff (f a + ∑ x ∈ s, f x) Q = _
    rw [WeilDivisor.coeff_add]
    exact congrArg (f a Q + ·) ih

/-- Component evaluation homomorphism `D.F →+* LaurentSeries E` on component `i : Fin D.g`. -/
noncomputable def eval (i : Fin D.g) : D.F →+* LaurentSeries E :=
  twistedChainEval D.hE D.O D.hup D.huq D.he D.u₀ i

/-- `D.eval i` acts on `LaurentSeries K` scalars by coefficientwise `algebraMap K E`. -/
@[simp]
theorem eval_scalar (i : Fin D.g) (c : LaurentSeries K) :
    D.eval i (algebraMap (LaurentSeries K) D.F c) = laurentMap (algebraMap K E) c :=
  twistedChainEval_scalar D.hE D.O D.hup D.huq D.he D.u₀ i c

/-- `D.eval i` on an element `D.toF s` of the twisted chain ring is `ofPowerSeries (s.1 i)`. -/
@[simp]
theorem eval_toF (i : Fin D.g)
    (s : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) :
    D.eval i (D.toF s) = HahnSeries.ofPowerSeries ℤ E (s.1 i) :=
  twistedChainEval_twistedChainRingToField D.hE D.O D.hup D.huq D.he D.u₀ i s

/-- `D.eval i` sends nonzero elements to nonzero Laurent series. -/
theorem eval_ne_zero (i : Fin D.g) {f : D.F} (hf : f ≠ 0) : D.eval i f ≠ 0 :=
  fun h0 ↦ hf ((D.eval i).injective (h0.trans (map_zero _).symm))

/-- `LaurentSeries K` is integrally closed in `D.F`. -/
theorem isIntegrallyClosedIn : IsIntegrallyClosedIn (LaurentSeries K) D.F :=
  isIntegrallyClosedIn_twistedChainField D.hE D.O D.hup D.huq D.he D.u₀

/-- The pole divisor `poles(D.xF)` on `D.F`. -/
noncomputable def polesDivisor : Divisor (LaurentSeries K) D.F :=
  PaperLib.AlgebraicGeometry.twistedChainPolesDivisor D.hE D.O D.hup D.huq D.he D.u₀
    D.isFunctionField D.hx_mem₁ D.xF_ne_zero

/-- The zero divisor `zeros(D.xF) = div(D.xF) + poles(D.xF)` on `D.F`. -/
noncomputable def zerosDivisor : Divisor (LaurentSeries K) D.F :=
  Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero) + D.polesDivisor

/-- Exact degree of `D.polesDivisor` and genus of `D.F`. -/
theorem degree_polesDivisor_and_genus :
    Divisor.degree D.polesDivisor = ((ellipticPoleDegree K * D.g : ℕ) : ℤ) ∧
      genus (LaurentSeries K) D.F = D.g :=
  PaperLib.AlgebraicGeometry.degree_poles_and_genus_twistedChainField
    D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
    D.hfE_mem D.hfE_ord D.hfE_p D.hfE_q D.hx_mem₁ D.hx_const₁

/-- Exact degree of `D.zerosDivisor`: equal to `ellipticPoleDegree K * D.g`. -/
theorem degree_zerosDivisor :
    Divisor.degree D.zerosDivisor = ((ellipticPoleDegree K * D.g : ℕ) : ℤ) := by
  rw [zerosDivisor, map_add, Divisor.degree_principal, zero_add]
  exact D.degree_polesDivisor_and_genus.1

/-- Explicit formula for `D.polesDivisor Q`: `max (-Q.ord D.xF) 0`. -/
theorem polesDivisor_apply (Q : Place (LaurentSeries K) D.F) :
    D.polesDivisor Q = max (-Q.ord D.xF) 0 := by
  change WeilDivisor.coeff (Divisor.poles D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero)) Q = _
  rw [Divisor.coeff_poles, Units.val_mk0]

/-- Explicit formula for `D.zerosDivisor Q`: `max (Q.ord D.xF) 0`. -/
theorem zerosDivisor_apply (Q : Place (LaurentSeries K) D.F) :
    D.zerosDivisor Q = max (Q.ord D.xF) 0 := by
  change WeilDivisor.coeff (Divisor.principal D.isFunctionField (Units.mk0 D.xF D.xF_ne_zero) +
      D.polesDivisor) Q = _
  rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
  change Q.ord D.xF + D.polesDivisor Q = max (Q.ord D.xF) 0
  rw [D.polesDivisor_apply]; omega

/-- Every `Q` with `D.xF ∈ placeSpecSubring Q` has `D.polesDivisor Q = 0`. -/
theorem polesDivisor_eq_zero_of_xF_mem {Q : Place (LaurentSeries K) D.F}
    (hx : D.xF ∈ placeSpecSubring D.isFunctionField Q) : D.polesDivisor Q = 0 := by
  rw [D.polesDivisor_apply]
  have hnn : 0 ≤ Q.ord D.xF := Q.mem_integers_iff_ord_nonneg.mp hx.1
  omega

/-- Every `Q` with `D.xF ∉ placeSpecSubring Q` has `Q.ord D.xF ≤ 0` and `D.zerosDivisor Q = 0`. -/
theorem zerosDivisor_eq_zero_of_xF_notMem {Q : Place (LaurentSeries K) D.F}
    (hx : D.xF ∉ placeSpecSubring D.isFunctionField Q) : D.zerosDivisor Q = 0 := by
  have hxinv : D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q :=
    ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left hx
  have hnn : 0 ≤ Q.ord D.xF⁻¹ := Q.mem_integers_iff_ord_nonneg.mp hxinv.1
  rw [Q.ord_inv] at hnn
  rw [D.zerosDivisor_apply]
  omega

/-- For `m ≥ 1`, every `y ∈ riemannRochSpace (m • D.polesDivisor)` admits `k : ℕ` and
`s ∈ twistedChainSectionSpace ... m` such that `T^k * y = D.toF ⟨s, ⟨m, hs⟩⟩`. -/
theorem exists_pow_T_smul_eq_toF_section {m : ℕ} (hm : 1 ≤ m) {y : D.F}
    (hy : y ∈ riemannRochSpace (m • D.polesDivisor)) :
    ∃ (k : ℕ) (s : Fin D.g → PowerSeries E)
      (hs : s ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m),
      algebraMap (LaurentSeries K) D.F (HahnSeries.single (k : ℤ) (1 : K)) * y =
        D.toF ⟨s, ⟨m, hs⟩⟩ := by
  have hmem : y ∈ twistedChainSectionSubspace D.hE D.O D.hup D.huq D.he D.u₀ (g := D.g) m := by
    rwa [← PaperLib.AlgebraicGeometry.riemannRochSpace_nsmul_poles_eq_twistedChainSectionSubspace
      D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀ hm D.hfE_mem D.hfE_ord
      D.hfE_p D.hfE_q D.hx_mem₁ D.hx_const₁]
  have hsmul_sec : ∀ (p : PowerSeries K) (s : Fin D.g → PowerSeries E)
      (hs : s ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m),
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K p) * D.toF ⟨s, ⟨m, hs⟩⟩ =
        D.toF ⟨p • s, ⟨m, (twistedChainSectionSpace _ _ _ _ _ _ _ m).smul_mem p hs⟩⟩ := by
    intro p s hs
    rw [← twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ p, ← RingHom.map_mul]
    congr 1
  have hpow_ps : ∀ n : ℕ, HahnSeries.single (n : ℤ) (1 : K) =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ n) := fun n ↦ by
    rw [map_pow, HahnSeries.ofPowerSeries_X]
    induction n with
    | zero => simp [HahnSeries.single_zero_one]
    | succ n ih => rw [pow_succ, ← ih, HahnSeries.single_mul_single, one_mul, Nat.cast_succ]
  refine Submodule.span_induction (p := fun z _ ↦
      ∃ (k : ℕ) (s : Fin D.g → PowerSeries E)
        (hs : s ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m),
        algebraMap (LaurentSeries K) D.F (HahnSeries.single (k : ℤ) (1 : K)) * z =
          D.toF ⟨s, ⟨m, hs⟩⟩) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨0, s, hs, by simp [HahnSeries.single_zero_one]; rfl⟩
  · exact ⟨0, 0, (twistedChainSectionSpace _ _ _ _ _ _ _ m).zero_mem, by
      rw [mul_zero]; exact (map_zero D.toF).symm⟩
  · rintro a b _ _ ⟨ka, sa, hsa, ha⟩ ⟨kb, sb, hsb, hb⟩
    let Kmax := max ka kb
    have hshift : ∀ (c : D.F) (kc : ℕ) (sc : Fin D.g → PowerSeries E)
        (hsc : sc ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m),
        kc ≤ Kmax →
        algebraMap (LaurentSeries K) D.F (HahnSeries.single (kc : ℤ) (1 : K)) * c =
          D.toF ⟨sc, ⟨m, hsc⟩⟩ →
        ∃ (s' : Fin D.g → PowerSeries E)
          (hs' : s' ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m),
          algebraMap (LaurentSeries K) D.F (HahnSeries.single (Kmax : ℤ) (1 : K)) * c =
            D.toF ⟨s', ⟨m, hs'⟩⟩ := by
      intro c kc sc hsc hle hc
      refine ⟨(PowerSeries.X ^ (Kmax - kc)) • sc,
        (twistedChainSectionSpace _ _ _ _ _ _ _ m).smul_mem _ hsc, ?_⟩
      rw [← hsmul_sec _ _ hsc, ← hpow_ps, ← hc, ← mul_assoc, ← map_mul,
        HahnSeries.single_mul_single, one_mul]
      have hexp : (((Kmax - kc : ℕ) : ℤ) + (kc : ℤ)) = (Kmax : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel hle
      rw [hexp]
    obtain ⟨sa', hsa', ha'⟩ := hshift a ka sa hsa (le_max_left _ _) ha
    obtain ⟨sb', hsb', hb'⟩ := hshift b kb sb hsb (le_max_right _ _) hb
    refine ⟨Kmax, sa' + sb',
      (twistedChainSectionSpace _ _ _ _ _ _ _ m).add_mem hsa' hsb', ?_⟩
    rw [mul_add, ha', hb', ← RingHom.map_add]; congr 1
  · rintro c a _ ⟨ka, sa, hsa, ha⟩
    by_cases hc0 : c = 0
    · exact ⟨0, 0, (twistedChainSectionSpace _ _ _ _ _ _ _ m).zero_mem, by
        rw [hc0, zero_smul, mul_zero]; exact (map_zero D.toF).symm⟩
    · let k0 : ℕ := (-c.order).toNat
      have hord : 0 ≤ (HahnSeries.single (k0 : ℤ) (1 : K) * c).order := by
        rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hc0,
          HahnSeries.order_single one_ne_zero]
        have : -c.order ≤ (k0 : ℤ) := Int.self_le_toNat (-c.order)
        omega
      let ps : PowerSeries K := PowerSeries.mk fun n ↦
        (HahnSeries.single (k0 : ℤ) (1 : K) * c).coeff (n : ℤ)
      have hps_eq : HahnSeries.ofPowerSeries ℤ K ps =
          HahnSeries.single (k0 : ℤ) (1 : K) * c := by
        ext t
        cases t with
        | ofNat n => simp [ps]
        | negSucc n =>
          rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n)]
          symm
          exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (Int.negSucc_lt_zero n) hord)
      refine ⟨k0 + ka, ps • sa,
        (twistedChainSectionSpace _ _ _ _ _ _ _ m).smul_mem ps hsa, ?_⟩
      rw [← hsmul_sec _ _ hsa, hps_eq, ← ha, Algebra.smul_def]
      have hsing : HahnSeries.single ((k0 + ka : ℕ) : ℤ) (1 : K) =
          HahnSeries.single (k0 : ℤ) (1 : K) * HahnSeries.single (ka : ℤ) (1 : K) := by
        rw [HahnSeries.single_mul_single, one_mul, Nat.cast_add]
      rw [hsing, map_mul, map_mul]; ring

/-- For `m ≥ 1`, every `y ∈ riemannRochSpace (m • D.polesDivisor)` admits `k : ℕ` such that
`T^k * y ∈ D.finChart`. -/
theorem exists_pow_T_smul_mem_finChart {m : ℕ} (hm : 1 ≤ m) {y : D.F}
    (hy : y ∈ riemannRochSpace (m • D.polesDivisor)) :
    ∃ k : ℕ,
      algebraMap (LaurentSeries K) D.F (HahnSeries.single (k : ℤ) (1 : K)) * y ∈ D.finChart := by
  obtain ⟨k, s, hs, heq⟩ := D.exists_pow_T_smul_eq_toF_section hm hy
  exact ⟨k, ⟨s, ⟨m, hs⟩⟩, heq.symm⟩

/-- For `m ≥ 1`, every `y ∈ riemannRochSpace (m • D.zerosDivisor)` admits `k : ℕ` such that
`T^k * y ∈ D.infChart`. -/
theorem exists_pow_T_smul_mem_infChart {m : ℕ} (hm : 1 ≤ m) {y : D.F}
    (hy : y ∈ riemannRochSpace (m • D.zerosDivisor)) :
    ∃ k : ℕ,
      algebraMap (LaurentSeries K) D.F (HahnSeries.single (k : ℤ) (1 : K)) * y ∈ D.infChart := by
  have hmul_mem : y * D.xF ^ m ∈ riemannRochSpace (m • D.polesDivisor) := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hprod_ne : y * D.xF ^ m ≠ 0 := mul_ne_zero hy0 (pow_ne_zero m D.xF_ne_zero)
      rw [mem_riemannRochSpace_iff_neg_le_ord hprod_ne]
      intro Q
      have hyQ := (mem_riemannRochSpace_iff_neg_le_ord hy0).mp hy Q
      rw [Q.ord_mul hy0 (pow_ne_zero m D.xF_ne_zero), Q.ord_pow]
      change -((m : ℕ) • D.polesDivisor Q) ≤ _
      change -((m : ℕ) • D.zerosDivisor Q) ≤ Q.ord y at hyQ
      rw [nsmul_eq_mul] at hyQ ⊢
      rw [D.zerosDivisor_apply] at hyQ
      rw [D.polesDivisor_apply]
      have hident : max (Q.ord D.xF) 0 - max (-Q.ord D.xF) 0 = Q.ord D.xF := by omega
      nlinarith
  obtain ⟨k, s, hs, hs_eq⟩ := D.exists_pow_T_smul_eq_toF_section hm hmul_mem
  refine ⟨k, m, s, hs, ?_⟩
  change algebraMap (LaurentSeries K) D.F (HahnSeries.single (k : ℤ) (1 : K)) * y * D.xF ^ m =
    D.toF ⟨s, ⟨m, hs⟩⟩
  rw [mul_assoc, hs_eq]

/-- Unified Riemann–Roch spanning lemma for any chart subring `R` supported away from a base
divisor `B` of degree `ellipticPoleDegree K * D.g`. -/
private theorem exists_chart_linIndep_mod
    (B : Divisor (LaurentSeries K) D.F)
    (hdegB : Divisor.degree B = ((ellipticPoleDegree K * D.g : ℕ) : ℤ))
    (R : Subring D.F)
    (hscale : ∀ (m : ℕ), 1 ≤ m → ∀ y ∈ riemannRochSpace (m • B),
      ∃ k : ℕ, algebraMap (LaurentSeries K) D.F (HahnSeries.single (k : ℤ) (1 : K)) * y ∈ R)
    (S : Finset (Place (LaurentSeries K) D.F))
    (hSB : ∀ Q ∈ S, B Q = 0)
    (n : Place (LaurentSeries K) D.F → ℕ) :
    ∃ y : Fin (∑ Q ∈ S, n Q * Q.degree) → R,
      ∀ c : Fin (∑ Q ∈ S, n Q * Q.degree) → PowerSeries K,
        (∃ r, c r ≠ 0) →
        let z : D.F := ∑ r,
          algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1
        z ≠ 0 ∧ ∃ Q ∈ S, Q.ord z < (n Q : ℤ) := by
  classical
  let M : ℕ := ∑ Q ∈ S, n Q * Q.degree
  let Ediv : Divisor (LaurentSeries K) D.F :=
    ∑ Q ∈ S, (n Q : ℤ) • WeilDivisor.ofPoint Q
  have hdegE : Divisor.degree Ediv = (M : ℤ) := by
    simp only [Ediv, M, map_sum, map_zsmul, Divisor.degree_ofPoint, smul_eq_mul,
      Nat.cast_sum, Nat.cast_mul]
  let m : ℕ := M + 2 * D.g + 1
  have hm1 : 1 ≤ m := by omega
  have hgen : genus (LaurentSeries K) D.F = D.g := D.degree_polesDivisor_and_genus.2
  have hd0 : 4 ≤ ellipticPoleDegree K := four_le_ellipticPoleDegree K
  have hg1 : 1 ≤ D.g := Nat.pos_of_ne_zero (NeZero.ne D.g)
  have hdeg_mB : Divisor.degree (m • B) =
      (m : ℤ) * ((ellipticPoleDegree K * D.g : ℕ) : ℤ) := by
    rw [map_nsmul, hdegB, nsmul_eq_mul]
  have hhigh1 : 2 * (genus (LaurentSeries K) D.F : ℤ) - 1 ≤ Divisor.degree (m • B - Ediv) := by
    rw [map_sub, hdeg_mB, hdegE, hgen]
    have h4 : (4 : ℤ) ≤ ((ellipticPoleDegree K * D.g : ℕ) : ℤ) := by
      have : 4 ≤ ellipticPoleDegree K * D.g := by nlinarith
      exact_mod_cast this
    have hm_ge : (M : ℤ) + 2 * (D.g : ℤ) + 1 ≤ (m : ℤ) := by omega
    nlinarith
  have hhigh2 : 2 * (genus (LaurentSeries K) D.F : ℤ) - 1 ≤ Divisor.degree (m • B) := by
    rw [map_sub, hdegE] at hhigh1; omega
  have hdim1 := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    D.isFunctionField D.isIntegrallyClosedIn hhigh2
  have hdim2 := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    D.isFunctionField D.isIntegrallyClosedIn hhigh1
  have hsub_le : riemannRochSpace (m • B - Ediv) ≤ riemannRochSpace (m • B) := by
    refine riemannRochSpace_mono (WeilDivisor.le_iff.mpr fun Q ↦ ?_)
    rw [WeilDivisor.coeff_sub]
    have hEnn : 0 ≤ Ediv Q := by
      rw [coeff_sum_divisor]
      refine Finset.sum_nonneg fun Q' _ ↦ ?_
      change 0 ≤ ((n Q' : ℤ) • WeilDivisor.ofPoint Q').coeff Q
      rw [coeff_zsmul_divisor]
      by_cases hQQ' : Q = Q'
      · subst hQQ'; rw [WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQQ']; simp
    change (m • B) Q - Ediv Q ≤ (m • B) Q; omega
  let W : Submodule (LaurentSeries K) (riemannRochSpace (m • B)) :=
    (riemannRochSpace (m • B - Ediv)).comap (riemannRochSpace (m • B)).subtype
  have hfin : FiniteDimensional (LaurentSeries K) (riemannRochSpace (m • B)) :=
    finiteDimensional_riemannRochSpace D.isFunctionField _
  have hrank_W : Module.finrank (LaurentSeries K) W = Divisor.dim (m • B - Ediv) := by
    have hmap : W.map (riemannRochSpace (m • B)).subtype = riemannRochSpace (m • B - Ediv) :=
      Submodule.map_comap_eq_of_le (by simpa using hsub_le)
    have hdim_eq : Divisor.dim (m • B - Ediv) =
        Module.finrank (LaurentSeries K) (riemannRochSpace (m • B - Ediv)) :=
      Divisor.dim_def _
    rw [hdim_eq, ← hmap, Submodule.finrank_map_subtype_eq]
  have hrank_Q : Module.finrank (LaurentSeries K) (riemannRochSpace (m • B) ⧸ W) = M := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [hrank_W] at hadd
    have hdiff : (Module.finrank (LaurentSeries K) (riemannRochSpace (m • B)) : ℤ) -
        (Divisor.dim (m • B - Ediv) : ℤ) = (M : ℤ) := by
      rw [← Divisor.dim_def (m • B)]
      rw [hdim1, hdim2, map_sub, hdegE]; ring
    omega
  let bQ : Module.Basis (Fin M) (LaurentSeries K) (riemannRochSpace (m • B) ⧸ W) :=
    (Module.finBasis (LaurentSeries K) (riemannRochSpace (m • B) ⧸ W)).reindex (finCongr hrank_Q)
  have hlift : ∀ r : Fin M, ∃ v : riemannRochSpace (m • B),
      Submodule.Quotient.mk v = bQ r := fun r ↦ Submodule.Quotient.mk_surjective W (bQ r)
  choose v hv using hlift
  have hsc : ∀ r : Fin M, ∃ k : ℕ,
      algebraMap (LaurentSeries K) D.F (HahnSeries.single (k : ℤ) (1 : K)) * (v r).1 ∈ R :=
    fun r ↦ hscale m hm1 (v r).1 (v r).2
  choose k hk using hsc
  refine ⟨fun r ↦ ⟨algebraMap (LaurentSeries K) D.F (HahnSeries.single (k r : ℤ) (1 : K)) *
      (v r).1, hk r⟩, fun c ⟨r0, hr0⟩ ↦ ?_⟩
  let zL : riemannRochSpace (m • B) :=
    ∑ r : Fin M, (HahnSeries.ofPowerSeries ℤ K (c r) *
      HahnSeries.single (k r : ℤ) (1 : K)) • v r
  have hzL_val : zL.1 = ∑ r : Fin M,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) *
        (algebraMap (LaurentSeries K) D.F (HahnSeries.single (k r : ℤ) (1 : K)) * (v r).1) := by
    simp only [zL, Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def, map_mul, mul_assoc]
  have hz_notW : zL ∉ W := by
    intro hmem
    have hq0 : W.mkQ zL = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    have hlin : ∑ r : Fin M, (HahnSeries.ofPowerSeries ℤ K (c r) *
        HahnSeries.single (k r : ℤ) (1 : K)) • bQ r = 0 := by
      simpa only [zL, map_sum, map_smul, Submodule.mkQ_apply, hv] using hq0
    have hcoef0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hlin r0
    have hps_ne : HahnSeries.ofPowerSeries ℤ K (c r0) ≠ 0 :=
      fun h0 ↦ hr0 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
    exact mul_ne_zero hps_ne (HahnSeries.single_ne_zero one_ne_zero) hcoef0
  have hz_ne : zL.1 ≠ 0 := fun h0 ↦ hz_notW (by
    have : zL = 0 := Subtype.ext h0; rw [this]; exact W.zero_mem)
  rw [← hzL_val]
  refine ⟨hz_ne, ?_⟩
  by_contra hAll
  push Not at hAll
  apply hz_notW
  change zL.1 ∈ riemannRochSpace (m • B - Ediv)
  rw [mem_riemannRochSpace_iff_neg_le_ord hz_ne]
  intro Q
  by_cases hQS : Q ∈ S
  · have hEQ : Ediv.coeff Q = (n Q : ℤ) := by
      change Ediv Q = _
      rw [coeff_sum_divisor, Finset.sum_eq_single Q]
      · change ((n Q : ℤ) • WeilDivisor.ofPoint Q).coeff Q = _
        rw [coeff_zsmul_divisor, WeilDivisor.coeff_ofPoint_self, mul_one]
      · intro Q' _ hne
        change ((n Q' : ℤ) • WeilDivisor.ofPoint Q').coeff Q = _
        rw [coeff_zsmul_divisor, WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]
      · intro hnot; exact absurd hQS hnot
    have hmB0 : (m • B).coeff Q = 0 := by
      change (m : ℕ) • B Q = 0; rw [hSB Q hQS, smul_zero]
    rw [WeilDivisor.coeff_sub, hmB0, hEQ, zero_sub, neg_neg]
    exact hAll Q hQS
  · have hEQ : Ediv.coeff Q = 0 := by
      change Ediv Q = 0
      rw [coeff_sum_divisor]
      refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
      change ((n Q' : ℤ) • WeilDivisor.ofPoint Q').coeff Q = 0
      rw [coeff_zsmul_divisor, WeilDivisor.coeff_ofPoint_of_ne (by rintro rfl; exact hQS hQ'),
        mul_zero]
    rw [WeilDivisor.coeff_sub, hEQ, sub_zero]
    exact (mem_riemannRochSpace_iff_neg_le_ord hz_ne).mp zL.2 Q

/-- **Finite-chart Riemann–Roch spanning lemma**. -/
theorem exists_finChart_linIndep_mod
    (S : Finset (Place (LaurentSeries K) D.F))
    (hS : ∀ Q ∈ S, D.xF ∈ placeSpecSubring D.isFunctionField Q)
    (n : Place (LaurentSeries K) D.F → ℕ) :
    ∃ y : Fin (∑ Q ∈ S, n Q * Q.degree) → D.finChart,
      ∀ c : Fin (∑ Q ∈ S, n Q * Q.degree) → PowerSeries K,
        (∃ r, c r ≠ 0) →
        let z : D.F := ∑ r,
          algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1
        z ≠ 0 ∧ ∃ Q ∈ S, Q.ord z < (n Q : ℤ) :=
  D.exists_chart_linIndep_mod D.polesDivisor D.degree_polesDivisor_and_genus.1 D.finChart
    (fun _ hm _ hy ↦ D.exists_pow_T_smul_mem_finChart hm hy) S
    (fun Q hQ ↦ D.polesDivisor_eq_zero_of_xF_mem (hS Q hQ)) n

/-- **Infinity-chart Riemann–Roch spanning lemma**. -/
theorem exists_infChart_linIndep_mod
    (S : Finset (Place (LaurentSeries K) D.F))
    (hS : ∀ Q ∈ S, D.xF ∉ placeSpecSubring D.isFunctionField Q)
    (n : Place (LaurentSeries K) D.F → ℕ) :
    ∃ y : Fin (∑ Q ∈ S, n Q * Q.degree) → D.infChart,
      ∀ c : Fin (∑ Q ∈ S, n Q * Q.degree) → PowerSeries K,
        (∃ r, c r ≠ 0) →
        let z : D.F := ∑ r,
          algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1
        z ≠ 0 ∧ ∃ Q ∈ S, Q.ord z < (n Q : ℤ) :=
  D.exists_chart_linIndep_mod D.zerosDivisor D.degree_zerosDivisor D.infChart
    (fun _ hm _ hy ↦ D.exists_pow_T_smul_mem_infChart hm hy) S
    (fun Q hQ ↦ D.zerosDivisor_eq_zero_of_xF_notMem (hS Q hQ)) n

/-- If `x ∈ placeSpecSubring Q` and `placeSpecRes Q ⟨x, hx⟩ ≠ 0`, then `Q.ord x = 0`. -/
theorem ord_eq_zero_of_placeSpecRes_ne_zero {Q : Place (LaurentSeries K) D.F}
    {x : D.F} (hx : x ∈ placeSpecSubring D.isFunctionField Q)
    (hres : placeSpecRes D.isFunctionField Q ⟨x, hx⟩ ≠ 0) : Q.ord x = 0 := by
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField D.isFunctionField
  have hx_ne : x ≠ 0 := fun h0 ↦ hres (by
    have : (⟨x, hx⟩ : placeSpecSubring D.isFunctionField Q) = 0 := Subtype.ext h0
    rw [this, map_zero])
  have hnn : 0 ≤ Q.ord x := Q.mem_integers_iff_ord_nonneg.mp hx.1
  by_contra hne0
  have hpos : 0 < Q.ord x := lt_of_le_of_ne hnn (Ne.symm hne0)
  have hmax : (⟨x, hx.1⟩ : Q.integers) ∈ IsLocalRing.maximalIdeal Q.integers := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro ⟨u, hu_eq⟩
    have hinv_mem : x⁻¹ ∈ Q.integers := by
      have h1 := congrArg (fun z : Q.integers ↦ z.1) (Units.mul_inv u)
      change u.1.1 * (u⁻¹ : Q.integersˣ).1.1 = 1 at h1
      rw [hu_eq] at h1
      have h2 := congrArg (fun z : D.F ↦ x⁻¹ * z) h1
      simp only [mul_one, ← mul_assoc, inv_mul_cancel₀ hx_ne, one_mul] at h2
      exact h2 ▸ (u⁻¹ : Q.integersˣ).1.2
    have hinv_nn : 0 ≤ Q.ord x⁻¹ := Q.mem_integers_iff_ord_nonneg.mp hinv_mem
    rw [Q.ord_inv] at hinv_nn; omega
  have hpr0 : placeResidue Q hx.1 = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmax
  have hker : placeSpecRes D.isFunctionField Q ⟨x, hx⟩ = 0 := by
    change laurentExtResidue K Q.ResidueField ⟨placeResidue Q hx.1, hx.2⟩ = 0
    have h0 : (⟨placeResidue Q hx.1, hx.2⟩ : laurentExtValSubring K Q.ResidueField) = 0 :=
      Subtype.ext hpr0
    rw [h0, map_zero]
  exact hres hker

omit [IsAlgClosed K] in
/-- Factorization of a bivariate power series with leading `T`-power `v` and `u`-order `m`. -/
private theorem powerSeries_bivar_factor_T_pow (f : PowerSeries (PowerSeries K)) (v m : ℕ)
    (hv_lt : ∀ k < v, PowerSeries.coeff k f = 0)
    (hm_lt : ∀ j < m, PowerSeries.coeff j (PowerSeries.coeff v f) = 0)
    (hm_ne : PowerSeries.coeff m (PowerSeries.coeff v f) ≠ 0) :
    ∃ (Φ : PowerSeries (PowerSeries K)) (u : (PowerSeries K)ˣ),
      f = PowerSeries.X ^ v * Φ ∧ PowerSeries.constantCoeff Φ = PowerSeries.X ^ m * u.1 := by
  let Φ : PowerSeries (PowerSeries K) := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + v) f
  have hf_eq : f = PowerSeries.X ^ v * Φ := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hge
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hge]
    · exact hv_lt n (not_le.mp hge)
  let u0 : PowerSeries K := PowerSeries.mk fun j ↦ PowerSeries.coeff (j + m) (PowerSeries.coeff v f)
  have hu0_unit : IsUnit u0 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [u0, PowerSeries.coeff_mk, zero_add]
    exact isUnit_iff_ne_zero.mpr hm_ne
  refine ⟨Φ, hu0_unit.unit, hf_eq, ?_⟩
  ext j
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, zero_add,
    IsUnit.unit_spec, PowerSeries.coeff_X_pow_mul']
  split_ifs with hge
  · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hge]
  · exact hm_lt j (not_le.mp hge)

/-- **Local smooth-finite upper bound**: for every nonzero `a ∈ D.finChart` and every smooth
finite special point `(i, P)` (`P ≠ D.O`), the specialization multiplicity sum is bounded above
by `P.ord (D.eval i a.1).leadingCoeff`. -/
theorem ord_lead_smooth_fin_le {a : D.finChart} (ha : a ≠ 0) (i : Fin D.g) (P : Place K E)
    (hPO : P ≠ D.O) (hp : i.1 = 0 ∨ P ≠ D.p) (hq : i.1 + 1 = D.g ∨ P ≠ D.q) :
    sumWhere (Divisor.principal D.isFunctionField
          (Units.mk0 a.1 (Subtype.coe_ne_coe.mpr ha))).support
        (fun Q ↦ D.spec Q = .smooth i P) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) ≤
      P.ord (D.eval i a.1).leadingCoeff := by
  classical
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  let S : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support.filter
      (fun Q ↦ D.spec Q = .smooth i P)
  have hS_xF : ∀ Q ∈ S, D.xF ∈ placeSpecSubring D.isFunctionField Q := fun Q hQ ↦
    (D.placeSpecRes_fin_of_spec_smooth hPO (Finset.mem_filter.mp hQ).2).1
  have hS_ord_nn : ∀ Q ∈ S, 0 ≤ Q.ord a.1 := fun Q hQ ↦
    Q.mem_integers_iff_ord_nonneg.mp (D.finChart_le_placeSpecSubring (hS_xF Q hQ) a.2).1
  let n : Place (LaurentSeries K) D.F → ℕ := fun Q ↦ (Q.ord a.1).toNat
  let M : ℕ := ∑ Q ∈ S, n Q * Q.degree
  have hsum_eq : sumWhere
      (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support
      (fun Q ↦ D.spec Q = .smooth i P) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) = (M : ℤ) := by
    simp only [sumWhere_eq_sum_filter, M, n, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [Int.toNat_of_nonneg (hS_ord_nn Q hQ)]
  rw [hsum_eq]
  have hord_nn : 0 ≤ (D.eval i a.1).order := by
    rw [← D.toF_finPre a, D.eval_toF i (D.finPre a)]
    exact order_ofPowerSeries_nonneg _
  let v : ℕ := (D.eval i a.1).order.toNat
  have hv_cast : (v : ℤ) = (D.eval i a.1).order := Int.toNat_of_nonneg hord_nn
  have hlead_eq : (D.eval i a.1).leadingCoeff = PowerSeries.coeff v ((D.finPre a).1 i) := by
    rw [HahnSeries.leadingCoeff_eq, ← hv_cast, ← D.toF_finPre a, D.eval_toF i (D.finPre a),
      HahnSeries.ofPowerSeries_apply_coeff]
  have hlead_ne : PowerSeries.coeff v ((D.finPre a).1 i) ≠ 0 := by
    rw [← hlead_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)
  have hord_P_nn : 0 ≤ P.ord (D.eval i a.1).leadingCoeff := by
    rw [hlead_eq]
    obtain ⟨m_a, hm_a⟩ := (D.finPre a).2
    exact (hm_a.1 i v P hlead_ne).2 hPO hp hq
  let m : ℕ := (P.ord (D.eval i a.1).leadingCoeff).toNat
  have hm_cast : (m : ℤ) = P.ord (D.eval i a.1).leadingCoeff := Int.toNat_of_nonneg hord_P_nn
  rw [← hm_cast]
  by_contra hlt
  have hmM : m < M := by omega
  obtain ⟨uP, huP_u⟩ := P.exists_isUniformizer
  have huP : P.ord uP = 1 := P.isUniformizer_iff_ord_eq_one.mp huP_u
  have hloc_coeff : ∀ k : ℕ, PowerSeries.coeff k (D.smoothFinLocHom i P hPO hp hq huP a) =
      PowerSeries.mk fun j ↦
        (placeLaurentHom D.hE P huP (PowerSeries.coeff k ((D.finPre a).1 i))).coeff (j : ℤ) := by
    intro k; ext j
    rw [D.coeff_smoothFinLocHom, coeff_placeIntToPowerSeries, PowerSeries.coeff_mk]
  have hv_lt : ∀ k < v, PowerSeries.coeff k (D.smoothFinLocHom i P hPO hp hq huP a) = 0 := by
    intro k hk
    have hc0 : PowerSeries.coeff k ((D.finPre a).1 i) = 0 := by
      have h := HahnSeries.coeff_eq_zero_of_lt_order (x := D.eval i a.1) (by omega : (k : ℤ) < _)
      rw [← D.toF_finPre a, D.eval_toF i (D.finPre a),
        HahnSeries.ofPowerSeries_apply_coeff] at h
      exact h
    rw [hloc_coeff k]; ext j; simp [hc0]
  have hm_lt : ∀ j < m,
      PowerSeries.coeff j (PowerSeries.coeff v (D.smoothFinLocHom i P hPO hp hq huP a)) = 0 := by
    intro j hj
    rw [hloc_coeff v, PowerSeries.coeff_mk]
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE P huP hlead_ne
      (by rw [← hlead_eq, ← hm_cast]; omega)
  have hm_ne :
      PowerSeries.coeff m (PowerSeries.coeff v (D.smoothFinLocHom i P hPO hp hq huP a)) ≠ 0 := by
    rw [hloc_coeff v, PowerSeries.coeff_mk]
    have hordL : (placeLaurentHom D.hE P huP (PowerSeries.coeff v ((D.finPre a).1 i))).order =
        (m : ℤ) := by
      rw [order_placeLaurentHom D.hE P huP hlead_ne, ← hlead_eq, ← hm_cast]
    have hLne : placeLaurentHom D.hE P huP (PowerSeries.coeff v ((D.finPre a).1 i)) ≠ 0 :=
      fun h0 ↦ hlead_ne ((placeLaurentHom D.hE P huP).injective (h0.trans (map_zero _).symm))
    intro h0; exact HahnSeries.coeff_order_eq_zero.not.mpr hLne (by rw [hordL]; exact h0)
  obtain ⟨Φ, uU, hΦ_eq, hΦ_const⟩ :=
    powerSeries_bivar_factor_T_pow (D.smoothFinLocHom i P hPO hp hq huP a) v m hv_lt hm_lt hm_ne
  obtain ⟨y, hy⟩ := D.exists_finChart_linIndep_mod S hS_xF n
  obtain ⟨c, qhat, hc_ne, hdep⟩ := powerSeries_bivar_exists_dep hmM hΦ_const
    (fun r ↦ D.smoothFinLocHom i P hPO hp hq huP (y r))
  let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
    ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  let cA : Fin M → D.finChart := fun r ↦
    ⟨D.toF (algebraMap (PowerSeries K) _ (c r)), ⟨algebraMap (PowerSeries K) _ (c r), rfl⟩⟩
  let zA : D.finChart := ∑ r : Fin M, cA r * y r
  have hdiv : D.smoothFinLocHom i P hPO hp hq huP (tA ^ v * zA) =
      qhat * D.smoothFinLocHom i P hPO hp hq huP a := by
    rw [map_mul, map_pow, map_sum]
    have ht : D.smoothFinLocHom i P hPO hp hq huP tA = PowerSeries.X := by
      simpa [tA] using D.smoothFinLocHom_powerSeries i P hPO hp hq huP PowerSeries.X
    have hsum : ∑ r : Fin M, D.smoothFinLocHom i P hPO hp hq huP (cA r * y r) =
        qhat * Φ := by
      rw [← hdep]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, D.smoothFinLocHom_powerSeries i P hPO hp hq huP (c r)]
    rw [ht, hsum, hΦ_eq]; ring
  obtain ⟨b, d, hd_ev, hcd_eq⟩ := D.smooth_fin_krull_div i P hPO hp hq huP hdiv
  obtain ⟨hz_ne, Q, hQS, hQ_lt⟩ := hy c hc_ne
  have hzA_val : zA.1 = ∑ r : Fin M,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1 := by
    simp [zA, cA, twistedChainRingToField_algebraMap]
  have hQspec : D.spec Q = .smooth i P := (Finset.mem_filter.mp hQS).2
  obtain ⟨hxQ, hresQ⟩ := D.placeSpecRes_fin_of_spec_smooth hPO hQspec
  have hd_ord0 : Q.ord d.1 = 0 := by
    apply D.ord_eq_zero_of_placeSpecRes_ne_zero (D.finChart_le_placeSpecSubring hxQ d.2)
    have h1 := hresQ (D.finPre d)
    have heq : (⟨D.toF (D.finPre d), D.finChart_le_placeSpecSubring hxQ ⟨D.finPre d, rfl⟩⟩ :
        placeSpecSubring D.isFunctionField Q) = ⟨d.1, D.finChart_le_placeSpecSubring hxQ d.2⟩ :=
      Subtype.ext (D.toF_finPre d)
    rw [← heq, h1]; exact hd_ev
  have hd_ne : d.1 ≠ 0 := fun h0 ↦ hd_ev (by
    have : d = 0 := Subtype.ext h0; rw [this, map_zero])
  have htA_val : tA.1 =
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K PowerSeries.X) :=
    twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ PowerSeries.X
  have htA_ne : tA.1 ≠ 0 := by
    rw [htA_val]; intro h0
    have hX : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X : PowerSeries K)) = 0 :=
      (algebraMap (LaurentSeries K) D.F).injective (h0.trans (map_zero _).symm)
    have h1 := congrArg (fun x : LaurentSeries K ↦ x.coeff 1) hX
    simp [HahnSeries.ofPowerSeries_X] at h1
  have htA_ord0 : Q.ord tA.1 = 0 := by
    rw [htA_val]; exact Q.ord_algebraMap _
  have hval_eq : d.1 * (tA.1 ^ v * zA.1) = b.1 * a.1 := by
    have := congrArg Subtype.val hcd_eq; simpa using this
  have hb_ne : b.1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hval_eq
    exact mul_ne_zero hd_ne (mul_ne_zero (pow_ne_zero v htA_ne) (hzA_val ▸ hz_ne)) hval_eq
  have hb_nn : 0 ≤ Q.ord b.1 :=
    Q.mem_integers_iff_ord_nonneg.mp (D.finChart_le_placeSpecSubring hxQ b.2).1
  have hord_eq := congrArg Q.ord hval_eq
  rw [Q.ord_mul hd_ne (mul_ne_zero (pow_ne_zero v htA_ne) (hzA_val ▸ hz_ne)),
    Q.ord_mul (pow_ne_zero v htA_ne) (hzA_val ▸ hz_ne), Q.ord_pow,
    Q.ord_mul hb_ne ha1, hd_ord0, htA_ord0, mul_zero, zero_add, zero_add] at hord_eq
  rw [hzA_val] at hord_eq
  have hQ_lt' : Q.ord (∑ r : Fin M,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1) <
      (n Q : ℤ) := hQ_lt
  have hnQ : (n Q : ℤ) = Q.ord a.1 := Int.toNat_of_nonneg (hS_ord_nn Q hQS)
  omega

/-- Helper extracting the `PowerSeries E` representation of `D.eval i a.1` for `a ∈ D.infChart`
and matching `D.smoothInfLocHom i huO a` with `PowerSeries.map (placeLaurentHom D.hE D.O huO)`. -/
private theorem smoothInf_eval_series (i : Fin D.g) {uO : E} (huO : D.O.ord uO = 1)
    {a : D.infChart} (ha : a ≠ 0) :
    ∃ pa : PowerSeries E,
      D.eval i a.1 = HahnSeries.ofPowerSeries ℤ E pa ∧
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (D.smoothInfLocHom i huO a) =
        PowerSeries.map (placeLaurentHom D.hE D.O huO) pa := by
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  obtain ⟨ma, sa, hsa, hra⟩ := a.2
  have hx_ev : D.eval i D.xF = HahnSeries.ofPowerSeries ℤ E (D.xChain i) :=
    D.eval_toF i ⟨D.xChain, ⟨1, D.xChain_mem⟩⟩
  have hfE_ne : D.fE ≠ 0 := fun h0 ↦ by
    have := D.hfE_ord; rw [h0, Place.ord_zero] at this
    have := four_le_ellipticPoleDegree K; omega
  have hx_ord0 : (D.eval i D.xF).order = 0 := by
    rw [hx_ev]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (order_ofPowerSeries_nonneg _)
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff, D.xChain_const i]
    exact hfE_ne
  have heval_mul : D.eval i a.1 * (D.eval i D.xF) ^ ma =
      HahnSeries.ofPowerSeries ℤ E (sa i) := by
    have h := congrArg (D.eval i) hra
    rw [map_mul, map_pow, D.eval_toF i ⟨sa, ⟨ma, hsa⟩⟩] at h
    exact h
  have hord_nn : 0 ≤ (D.eval i a.1).order := by
    have h1 := congrArg HahnSeries.order heval_mul
    rw [HahnSeries.order_mul (D.eval_ne_zero i ha1)
        (pow_ne_zero ma (D.eval_ne_zero i D.xF_ne_zero)),
      HahnSeries.order_pow, hx_ord0, smul_zero, add_zero] at h1
    rw [h1]; exact order_ofPowerSeries_nonneg _
  let pa : PowerSeries E := PowerSeries.mk fun n ↦ (D.eval i a.1).coeff (n : ℤ)
  have hpa_eq : D.eval i a.1 = HahnSeries.ofPowerSeries ℤ E pa := by
    ext t
    cases t with
    | ofNat n => simp [pa]
    | negSucc n =>
      rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n)]
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (Int.negSucc_lt_zero n) hord_nn)
  have hpa_mul : pa * (D.xChain i) ^ ma = sa i := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul, map_pow, ← hpa_eq, ← hx_ev, heval_mul]
  have hrel_map := congrArg (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K))
    (D.smoothInfLocHom_eq_of_mul_xF_pow i huO a hsa hra)
  rw [map_mul, map_pow, D.map_ofPowerSeries_secInfNorm i huO hsa,
    D.map_ofPowerSeries_xInfNorm i huO, mul_pow, ← RingHom.map_pow PowerSeries.C] at hrel_map
  have hpow_sing : ∀ k : ℕ, (HahnSeries.single (ellipticPoleDegree K : ℤ) (1 : K)) ^ k =
      HahnSeries.single ((ellipticPoleDegree K * k : ℕ) : ℤ) (1 : K) := fun k ↦ by
    induction k with
    | zero => simp [HahnSeries.single_zero_one]
    | succ k ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
      have : ((ellipticPoleDegree K * (k + 1) : ℕ) : ℤ) =
          ((ellipticPoleDegree K * k : ℕ) : ℤ) + (ellipticPoleDegree K : ℤ) := by
        push_cast; ring
      rw [this]
  rw [hpow_sing ma] at hrel_map
  let Cs : PowerSeries (LaurentSeries K) :=
    PowerSeries.C (HahnSeries.single ((ellipticPoleDegree K * ma : ℕ) : ℤ) (1 : K))
  let As : PowerSeries (LaurentSeries K) :=
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (D.smoothInfLocHom i huO a)
  let Xs : PowerSeries (LaurentSeries K) :=
    PowerSeries.map (placeLaurentHom D.hE D.O huO) (D.xChain i)
  have hsing_ne : Cs ≠ 0 := by
    intro h0
    have h1 := congrArg PowerSeries.constantCoeff h0
    simp only [Cs, PowerSeries.constantCoeff_C, map_zero] at h1
    exact HahnSeries.single_ne_zero one_ne_zero h1
  have hrel' : As * (Cs * Xs ^ ma) = Cs * PowerSeries.map (placeLaurentHom D.hE D.O huO) (sa i) :=
    hrel_map
  have hcancel_sing : As * Xs ^ ma = PowerSeries.map (placeLaurentHom D.hE D.O huO) (sa i) :=
    mul_left_cancel₀ hsing_ne (by rw [← hrel']; ring)
  have hxL_ne : Xs ^ ma ≠ 0 := by
    refine pow_ne_zero ma fun h0 ↦ hfE_ne ?_
    have h1 := congrArg (PowerSeries.coeff 0) h0
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, D.xChain_const i,
      map_zero] at h1
    exact (placeLaurentHom D.hE D.O huO).injective (h1.trans (map_zero _).symm)
  refine ⟨pa, hpa_eq, mul_right_cancel₀ hxL_ne ?_⟩
  rw [hcancel_sing]; dsimp only [Xs]; rw [← map_pow, ← map_mul, hpa_mul]

/-- **Local smooth-infinity upper bound**: for every nonzero `a ∈ D.infChart` and every
`i : Fin D.g`, the specialization multiplicity sum over `(i, D.O)` is bounded above by
`D.O.ord (D.eval i a.1).leadingCoeff`. -/
theorem ord_lead_smooth_inf_le {a : D.infChart} (ha : a ≠ 0) (i : Fin D.g) :
    sumWhere (Divisor.principal D.isFunctionField
          (Units.mk0 a.1 (Subtype.coe_ne_coe.mpr ha))).support
        (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) ≤
      D.O.ord (D.eval i a.1).leadingCoeff := by
  classical
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  let S : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support.filter
      (fun Q ↦ D.spec Q = .smooth i D.O)
  have hS_xF : ∀ Q ∈ S, D.xF ∉ placeSpecSubring D.isFunctionField Q := fun Q hQ ↦
    (D.spec_smooth_O_iff.mp (Finset.mem_filter.mp hQ).2).1
  have hS_hxinv : ∀ Q ∈ S, D.xF⁻¹ ∈ placeSpecSubring D.isFunctionField Q := fun Q hQ ↦
    ((placeSpecSubring D.isFunctionField Q).mem_or_inv_mem D.xF).resolve_left (hS_xF Q hQ)
  have hS_ord_nn : ∀ Q ∈ S, 0 ≤ Q.ord a.1 := fun Q hQ ↦
    Q.mem_integers_iff_ord_nonneg.mp (D.infChart_le_placeSpecSubring (hS_hxinv Q hQ) a.2).1
  let n : Place (LaurentSeries K) D.F → ℕ := fun Q ↦ (Q.ord a.1).toNat
  let M : ℕ := ∑ Q ∈ S, n Q * Q.degree
  have hsum_eq : sumWhere
      (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support
      (fun Q ↦ D.spec Q = .smooth i D.O) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) = (M : ℤ) := by
    simp only [sumWhere_eq_sum_filter, M, n, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [Int.toNat_of_nonneg (hS_ord_nn Q hQ)]
  rw [hsum_eq]
  obtain ⟨uO, huO_u⟩ := D.O.exists_isUniformizer
  have huO : D.O.ord uO = 1 := D.O.isUniformizer_iff_ord_eq_one.mp huO_u
  obtain ⟨pa, hpa_eq, hloc_eq_pa⟩ := D.smoothInf_eval_series i huO ha
  have hord_nn : 0 ≤ (D.eval i a.1).order := by rw [hpa_eq]; exact order_ofPowerSeries_nonneg pa
  let v : ℕ := (D.eval i a.1).order.toNat
  have hv_cast : (v : ℤ) = (D.eval i a.1).order := Int.toNat_of_nonneg hord_nn
  have hlead_eq : (D.eval i a.1).leadingCoeff = PowerSeries.coeff v pa := by
    rw [HahnSeries.leadingCoeff_eq, ← hv_cast, hpa_eq, HahnSeries.ofPowerSeries_apply_coeff]
  have hlead_ne : PowerSeries.coeff v pa ≠ 0 := by
    rw [← hlead_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero i ha1)
  have hv_lt : ∀ k < v, PowerSeries.coeff k (D.smoothInfLocHom i huO a) = 0 := by
    intro k hk
    have h1 := congrArg (PowerSeries.coeff k) hloc_eq_pa
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1
    have hpk : PowerSeries.coeff k pa = 0 := by
      have h := HahnSeries.coeff_eq_zero_of_lt_order (x := D.eval i a.1) (by omega : (k : ℤ) < _)
      rwa [hpa_eq, HahnSeries.ofPowerSeries_apply_coeff] at h
    rw [hpk, map_zero] at h1
    exact HahnSeries.ofPowerSeries_injective (h1.trans (map_zero _).symm)
  have hv_map : HahnSeries.ofPowerSeries ℤ K (PowerSeries.coeff v (D.smoothInfLocHom i huO a)) =
      placeLaurentHom D.hE D.O huO (PowerSeries.coeff v pa) := by
    have h1 := congrArg (PowerSeries.coeff v) hloc_eq_pa
    rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1
  have hord_O_nn : 0 ≤ D.O.ord (D.eval i a.1).leadingCoeff := by
    rw [hlead_eq, ← order_placeLaurentHom D.hE D.O huO hlead_ne, ← hv_map]
    exact order_ofPowerSeries_nonneg _
  let m : ℕ := (D.O.ord (D.eval i a.1).leadingCoeff).toNat
  have hm_cast : (m : ℤ) = D.O.ord (D.eval i a.1).leadingCoeff := Int.toNat_of_nonneg hord_O_nn
  rw [← hm_cast]
  by_contra hlt
  have hmM : m < M := by omega
  have hm_lt : ∀ j < m,
      PowerSeries.coeff j (PowerSeries.coeff v (D.smoothInfLocHom i huO a)) = 0 := by
    intro j hj
    have := congrArg (fun x : LaurentSeries K ↦ x.coeff (j : ℤ)) hv_map
    rw [HahnSeries.ofPowerSeries_apply_coeff] at this
    rw [this]
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE D.O huO hlead_ne
      (by rw [← hlead_eq, ← hm_cast]; omega)
  have hm_ne : PowerSeries.coeff m (PowerSeries.coeff v (D.smoothInfLocHom i huO a)) ≠ 0 := by
    have hcm := congrArg (fun x : LaurentSeries K ↦ x.coeff (m : ℤ)) hv_map
    rw [HahnSeries.ofPowerSeries_apply_coeff] at hcm
    rw [hcm]
    have hordL : (placeLaurentHom D.hE D.O huO (PowerSeries.coeff v pa)).order = (m : ℤ) := by
      rw [order_placeLaurentHom D.hE D.O huO hlead_ne, ← hlead_eq, ← hm_cast]
    have hLne : placeLaurentHom D.hE D.O huO (PowerSeries.coeff v pa) ≠ 0 :=
      fun h0 ↦ hlead_ne ((placeLaurentHom D.hE D.O huO).injective (h0.trans (map_zero _).symm))
    intro h0; exact HahnSeries.coeff_order_eq_zero.not.mpr hLne (by rw [hordL]; exact h0)
  obtain ⟨Φ, uU, hΦ_eq, hΦ_const⟩ :=
    powerSeries_bivar_factor_T_pow (D.smoothInfLocHom i huO a) v m hv_lt hm_lt hm_ne
  obtain ⟨y, hy⟩ := D.exists_infChart_linIndep_mod S hS_xF n
  obtain ⟨c, qhat, hc_ne, hdep⟩ := powerSeries_bivar_exists_dep hmM hΦ_const
    (fun r ↦ D.smoothInfLocHom i huO (y r))
  have hps_mem : ∀ p : PowerSeries K,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K p) ∈ D.infChart := fun p ↦
    ⟨0, (algebraMap (PowerSeries K) (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) p).1,
      D.algebraMap_mem_twistedChainSectionSpace_zero p,
      by rw [pow_zero, mul_one]
         exact (twistedChainRingToField_algebraMap D.hE D.O D.hup D.huq D.he D.u₀ p).symm⟩
  let tA : D.infChart := ⟨algebraMap (LaurentSeries K) D.F
    (HahnSeries.ofPowerSeries ℤ K PowerSeries.X), hps_mem PowerSeries.X⟩
  let cA : Fin M → D.infChart := fun r ↦
    ⟨algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)), hps_mem (c r)⟩
  let zA : D.infChart := ∑ r : Fin M, cA r * y r
  have hdiv : D.smoothInfLocHom i huO (tA ^ v * zA) = qhat * D.smoothInfLocHom i huO a := by
    rw [map_mul, map_pow, map_sum]
    have ht : D.smoothInfLocHom i huO tA = PowerSeries.X := by
      simpa [tA] using D.smoothInfLocHom_powerSeries i huO PowerSeries.X
    have hsum : ∑ r : Fin M, D.smoothInfLocHom i huO (cA r * y r) = qhat * Φ := by
      rw [← hdep]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, D.smoothInfLocHom_powerSeries i huO (c r)]
    rw [ht, hsum, hΦ_eq]; ring
  obtain ⟨b, d, hd_ev, hcd_eq⟩ := D.smooth_inf_krull_div i huO hdiv
  obtain ⟨hz_ne, Q, hQS, hQ_lt⟩ := hy c hc_ne
  have hzA_val : zA.1 = ∑ r : Fin M,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1 := by
    simp [zA, cA]
  have hQspec : D.spec Q = .smooth i D.O := (Finset.mem_filter.mp hQS).2
  obtain ⟨hxinvQ, hresQ⟩ := D.placeSpecRes_inf_of_spec_inf hQspec
  have hd_ord0 : Q.ord d.1 = 0 := by
    apply D.ord_eq_zero_of_placeSpecRes_ne_zero (D.infChart_le_placeSpecSubring hxinvQ d.2)
    rw [hresQ d]; exact hd_ev
  have hd_ne : d.1 ≠ 0 := fun h0 ↦ hd_ev (by
    have : d = 0 := Subtype.ext h0; rw [this, map_zero])
  have htA_ne : tA.1 ≠ 0 := by
    intro h0
    have hX : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.X : PowerSeries K)) = 0 :=
      (algebraMap (LaurentSeries K) D.F).injective (h0.trans (map_zero _).symm)
    have h1 := congrArg (fun x : LaurentSeries K ↦ x.coeff 1) hX
    simp [HahnSeries.ofPowerSeries_X] at h1
  have htA_ord0 : Q.ord tA.1 = 0 := Q.ord_algebraMap _
  have hval_eq : d.1 * (tA.1 ^ v * zA.1) = b.1 * a.1 := by
    have := congrArg Subtype.val hcd_eq; simpa using this
  have hb_ne : b.1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hval_eq
    exact mul_ne_zero hd_ne (mul_ne_zero (pow_ne_zero v htA_ne) (hzA_val ▸ hz_ne)) hval_eq
  have hb_nn : 0 ≤ Q.ord b.1 :=
    Q.mem_integers_iff_ord_nonneg.mp (D.infChart_le_placeSpecSubring hxinvQ b.2).1
  have hord_eq := congrArg Q.ord hval_eq
  rw [Q.ord_mul hd_ne (mul_ne_zero (pow_ne_zero v htA_ne) (hzA_val ▸ hz_ne)),
    Q.ord_mul (pow_ne_zero v htA_ne) (hzA_val ▸ hz_ne), Q.ord_pow,
    Q.ord_mul hb_ne ha1, hd_ord0, htA_ord0, mul_zero, zero_add, zero_add] at hord_eq
  rw [hzA_val] at hord_eq
  have hQ_lt' : Q.ord (∑ r : Fin M,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1) <
      (n Q : ℤ) := hQ_lt
  have hnQ : (n Q : ℤ) = Q.ord a.1 := Int.toNat_of_nonneg (hS_ord_nn Q hQS)
  omega

/-- Extract `vL, vR, mL, mR` boundary data for `h = D.nodeLocHom i hi a` from `D.eval`. -/
theorem nodeLocHom_boundary_orders (i : ℕ) (hi : i + 1 < D.g) {a : D.finChart} (ha : a ≠ 0) :
    let h := D.nodeLocHom i hi a
    let vL := (D.eval ⟨i, by omega⟩ a.1).order.toNat
    let vR := (D.eval ⟨i + 1, hi⟩ a.1).order.toNat
    h ≠ 0 ∧
    (vL : ℤ) = (D.eval ⟨i, by omega⟩ a.1).order ∧
    (vR : ℤ) = (D.eval ⟨i + 1, hi⟩ a.1).order ∧
    (PowerSeries.coeff vL (nodeToLeft K D.he h) ≠ 0 ∧
      ∀ j < vL, PowerSeries.coeff j (nodeToLeft K D.he h) = 0) ∧
    (PowerSeries.coeff vR (nodeToRight K D.he h) ≠ 0 ∧
      ∀ j < vR, PowerSeries.coeff j (nodeToRight K D.he h) = 0) ∧
    (PowerSeries.coeff vL (nodeToLeft K D.he h)).order =
      D.q.ord (D.eval ⟨i, by omega⟩ a.1).leadingCoeff ∧
    (PowerSeries.coeff vR (nodeToRight K D.he h)).order =
      D.p.ord (D.eval ⟨i + 1, hi⟩ a.1).leadingCoeff ∧
    0 ≤ (PowerSeries.coeff vL (nodeToLeft K D.he h)).order +
      (PowerSeries.coeff vR (nodeToRight K D.he h)).order := by
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  let iL : Fin D.g := ⟨i, by omega⟩
  let iR : Fin D.g := ⟨i + 1, hi⟩
  have hordL_nn : 0 ≤ (D.eval iL a.1).order := by
    rw [← D.toF_finPre a, D.eval_toF iL (D.finPre a)]; exact order_ofPowerSeries_nonneg _
  have hordR_nn : 0 ≤ (D.eval iR a.1).order := by
    rw [← D.toF_finPre a, D.eval_toF iR (D.finPre a)]; exact order_ofPowerSeries_nonneg _
  let vL : ℕ := (D.eval iL a.1).order.toNat
  let vR : ℕ := (D.eval iR a.1).order.toNat
  have hvL_cast : (vL : ℤ) = (D.eval iL a.1).order := Int.toNat_of_nonneg hordL_nn
  have hvR_cast : (vR : ℤ) = (D.eval iR a.1).order := Int.toNat_of_nonneg hordR_nn
  have hleadL_eq : (D.eval iL a.1).leadingCoeff = PowerSeries.coeff vL ((D.finPre a).1 iL) := by
    rw [HahnSeries.leadingCoeff_eq, ← hvL_cast, ← D.toF_finPre a, D.eval_toF iL (D.finPre a),
      HahnSeries.ofPowerSeries_apply_coeff]
  have hleadR_eq : (D.eval iR a.1).leadingCoeff = PowerSeries.coeff vR ((D.finPre a).1 iR) := by
    rw [HahnSeries.leadingCoeff_eq, ← hvR_cast, ← D.toF_finPre a, D.eval_toF iR (D.finPre a),
      HahnSeries.ofPowerSeries_apply_coeff]
  have hleadL_ne : PowerSeries.coeff vL ((D.finPre a).1 iL) ≠ 0 := by
    rw [← hleadL_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero iL ha1)
  have hleadR_ne : PowerSeries.coeff vR ((D.finPre a).1 iR) ≠ 0 := by
    rw [← hleadR_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr (D.eval_ne_zero iR ha1)
  let h := D.nodeLocHom i hi a
  have hTL_eq := D.twistedNodeToLeft_nodeLocHom i hi a
  have hTR_eq := D.twistedNodeToRight_nodeLocHom i hi a
  have hvTL : PowerSeries.coeff vL (twistedNodeToLeft K D.he D.u₀ h) ≠ 0 ∧
      ∀ j < vL, PowerSeries.coeff j (twistedNodeToLeft K D.he D.u₀ h) = 0 := by
    rw [hTL_eq]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [PowerSeries.coeff_map]
      exact fun h0 ↦ hleadL_ne ((placeLaurentHom D.hE D.q D.huq).injective
        (h0.trans (map_zero _).symm))
    · rw [PowerSeries.coeff_map]
      have hj0 : PowerSeries.coeff j ((D.finPre a).1 ⟨i, by omega⟩) = 0 := by
        have h1 := HahnSeries.coeff_eq_zero_of_lt_order (x := D.eval iL a.1)
          (by omega : (j : ℤ) < _)
        rwa [← D.toF_finPre a, D.eval_toF iL (D.finPre a),
          HahnSeries.ofPowerSeries_apply_coeff] at h1
      rw [hj0, map_zero]
  have hvTR : PowerSeries.coeff vR (twistedNodeToRight K D.he D.u₀ h) ≠ 0 ∧
      ∀ j < vR, PowerSeries.coeff j (twistedNodeToRight K D.he D.u₀ h) = 0 := by
    rw [hTR_eq]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [PowerSeries.coeff_map]
      exact fun h0 ↦ hleadR_ne ((placeLaurentHom D.hE D.p D.hup).injective
        (h0.trans (map_zero _).symm))
    · rw [PowerSeries.coeff_map]
      have hj0 : PowerSeries.coeff j ((D.finPre a).1 ⟨i + 1, hi⟩) = 0 := by
        have h1 := HahnSeries.coeff_eq_zero_of_lt_order (x := D.eval iR a.1)
          (by omega : (j : ℤ) < _)
        rwa [← D.toF_finPre a, D.eval_toF iR (D.finPre a),
          HahnSeries.ofPowerSeries_apply_coeff] at h1
      rw [hj0, map_zero]
  have hTL_ord : (twistedNodeToLeft K D.he D.u₀ h).order = (vL : ENat) :=
    PowerSeries.order_eq_nat.mpr hvTL
  have hTR_ord : (twistedNodeToRight K D.he D.u₀ h).order = (vR : ENat) :=
    PowerSeries.order_eq_nat.mpr hvTR
  have hL_ord : (nodeToLeft K D.he h).order = (vL : ENat) := hTL_ord
  have hR_ord : (nodeToRight K D.he h).order = (vR : ENat) := by
    rw [← twistSeries_order D.u₀ (nodeToRight K D.he h)]; exact hTR_ord
  have hvL_spec : PowerSeries.coeff vL (nodeToLeft K D.he h) ≠ 0 ∧
      ∀ j < vL, PowerSeries.coeff j (nodeToLeft K D.he h) = 0 :=
    PowerSeries.order_eq_nat.mp hL_ord
  have hvR_spec : PowerSeries.coeff vR (nodeToRight K D.he h) ≠ 0 ∧
      ∀ j < vR, PowerSeries.coeff j (nodeToRight K D.he h) = 0 :=
    PowerSeries.order_eq_nat.mp hR_ord
  have hh_ne : h ≠ 0 := fun h0 ↦ hvL_spec.1 (by rw [h0, map_zero, map_zero])
  have hR_ne : nodeToRight K D.he h ≠ 0 := fun h0 ↦ hvR_spec.1 (by rw [h0, map_zero])
  have hleadL_tw : (PowerSeries.coeff vL (twistedNodeToLeft K D.he D.u₀ h)).order =
      (PowerSeries.coeff vL (nodeToLeft K D.he h)).order := rfl
  have hleadR_tw : (PowerSeries.coeff vR (twistedNodeToRight K D.he D.u₀ h)).order =
      (PowerSeries.coeff vR (nodeToRight K D.he h)).order := by
    have h1 := twistSeries_leading_order D.u₀ hR_ne
    change (PowerSeries.coeff (twistedNodeToRight K D.he D.u₀ h).order.toNat
        (twistedNodeToRight K D.he D.u₀ h)).order = _ at h1
    rw [hTR_ord, hR_ord] at h1; simpa using h1
  have hmL_eq : (PowerSeries.coeff vL (nodeToLeft K D.he h)).order =
      D.q.ord (D.eval iL a.1).leadingCoeff := by
    rw [← hleadL_tw, hTL_eq, PowerSeries.coeff_map, hleadL_eq]
    exact order_placeLaurentHom D.hE D.q D.huq hleadL_ne
  have hmR_eq : (PowerSeries.coeff vR (nodeToRight K D.he h)).order =
      D.p.ord (D.eval iR a.1).leadingCoeff := by
    rw [← hleadR_tw, hTR_eq, PowerSeries.coeff_map, hleadR_eq]
    exact order_placeLaurentHom D.hE D.p D.hup hleadR_ne
  have hmLR_nn : 0 ≤ (PowerSeries.coeff vL (nodeToLeft K D.he h)).order +
      (PowerSeries.coeff vR (nodeToRight K D.he h)).order := by
    have h1 := twistedNode_left_slope_bound D.he D.u₀ hh_ne
    have h2 := twistedNode_right_slope_bound D.he D.u₀ hh_ne
    dsimp only at h1 h2
    rw [hTL_ord, hTR_ord, ENat.toNat_natCast, ENat.toNat_natCast, hleadL_tw] at h1
    rw [hTL_ord, hTR_ord, ENat.toNat_natCast, ENat.toNat_natCast, hleadR_tw] at h2
    have he1 : (1 : ℤ) ≤ (D.e : ℤ) := by exact_mod_cast D.he
    nlinarith
  exact ⟨hh_ne, hvL_cast, hvR_cast, hvL_spec, hvR_spec, hmL_eq, hmR_eq, hmLR_nn⟩

/-- **Local nodal upper bound**: for every nonzero `a ∈ D.finChart` and every node `(i, i+1)`,
the specialization multiplicity sum over `.node i hi` is bounded above by
`D.q.ord (D.eval ⟨i, _⟩ a.1).leadingCoeff + D.p.ord (D.eval ⟨i + 1, hi⟩ a.1).leadingCoeff`. -/
theorem ord_lead_node_le {a : D.finChart} (ha : a ≠ 0) (i : ℕ) (hi : i + 1 < D.g) :
    sumWhere (Divisor.principal D.isFunctionField
          (Units.mk0 a.1 (Subtype.coe_ne_coe.mpr ha))).support
        (fun Q ↦ D.spec Q = .node i hi) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) ≤
      D.q.ord (D.eval ⟨i, by omega⟩ a.1).leadingCoeff +
        D.p.ord (D.eval ⟨i + 1, hi⟩ a.1).leadingCoeff := by
  classical
  have ha1 : a.1 ≠ 0 := Subtype.coe_ne_coe.mpr ha
  let S : Finset (Place (LaurentSeries K) D.F) :=
    (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support.filter
      (fun Q ↦ D.spec Q = .node i hi)
  have hS_xF : ∀ Q ∈ S, D.xF ∈ placeSpecSubring D.isFunctionField Q := fun Q hQ ↦
    (D.placeSpecRes_fin_of_spec_node (Finset.mem_filter.mp hQ).2).1
  have hS_ord_nn : ∀ Q ∈ S, 0 ≤ Q.ord a.1 := fun Q hQ ↦
    Q.mem_integers_iff_ord_nonneg.mp (D.finChart_le_placeSpecSubring (hS_xF Q hQ) a.2).1
  let n : Place (LaurentSeries K) D.F → ℕ := fun Q ↦ (Q.ord a.1).toNat
  let M : ℕ := ∑ Q ∈ S, n Q * Q.degree
  have hsum_eq : sumWhere
      (Divisor.principal D.isFunctionField (Units.mk0 a.1 ha1)).support
      (fun Q ↦ D.spec Q = .node i hi) (fun Q ↦ Q.ord a.1 * (Q.degree : ℤ)) = (M : ℤ) := by
    simp only [sumWhere_eq_sum_filter, M, n, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [Int.toNat_of_nonneg (hS_ord_nn Q hQ)]
  rw [hsum_eq]
  obtain ⟨hh_ne, _, _, hvL_spec, hvR_spec, hmL_eq, hmR_eq, hmLR_nn⟩ :=
    D.nodeLocHom_boundary_orders i hi ha
  let h := D.nodeLocHom i hi a
  let mL : ℤ := (PowerSeries.coeff (D.eval ⟨i, by omega⟩ a.1).order.toNat
    (nodeToLeft K D.he h)).order
  let mR : ℤ := (PowerSeries.coeff (D.eval ⟨i + 1, hi⟩ a.1).order.toNat
    (nodeToRight K D.he h)).order
  rw [← hmL_eq, ← hmR_eq]
  by_contra hlt
  have hNM : (mL + mR).toNat < M := by
    have h1 : ((mL + mR).toNat : ℤ) = mL + mR := Int.toNat_of_nonneg hmLR_nn
    have h2 : mL + mR < (M : ℤ) := not_le.mp hlt
    omega
  obtain ⟨y, hy⟩ := D.exists_finChart_linIndep_mod S hS_xF n
  obtain ⟨c, qhat, hc_ne, hdep⟩ := nodeSubring_exists_dep D.he hh_ne hvL_spec hvR_spec rfl rfl
    hNM (fun r ↦ D.nodeLocHom i hi (y r))
  let cA : Fin M → D.finChart := fun r ↦
    ⟨D.toF (algebraMap (PowerSeries K) _ (c r)), ⟨algebraMap (PowerSeries K) _ (c r), rfl⟩⟩
  let zA : D.finChart := ∑ r : Fin M, cA r * y r
  have hdiv : D.nodeLocHom i hi zA = qhat * D.nodeLocHom i hi a := by
    apply injective_nodeToLeft K D.he
    rw [map_mul, map_sum, map_sum, ← hdep]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_mul, D.nodeLocHom_powerSeries i hi (c r)]
    refine congrArg (· * nodeToLeft K D.he (D.nodeLocHom i hi (y r))) ?_
    refine (twistedNodeToLeft_nodeScalar D.he D.u₀ (c r)).trans ?_
    ext j m
    simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
  obtain ⟨b, d, hd_ev, hcd_eq⟩ := D.node_krull_div i hi hdiv
  obtain ⟨hz_ne, Q, hQS, hQ_lt⟩ := hy c hc_ne
  have hzA_val : zA.1 = ∑ r : Fin M,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1 := by
    simp [zA, cA, twistedChainRingToField_algebraMap]
  have hQspec : D.spec Q = .node i hi := (Finset.mem_filter.mp hQS).2
  obtain ⟨hxQ, hresQ⟩ := D.placeSpecRes_fin_of_spec_node hQspec
  have hd_ord0 : Q.ord d.1 = 0 := by
    apply D.ord_eq_zero_of_placeSpecRes_ne_zero (D.finChart_le_placeSpecSubring hxQ d.2)
    have h1 := hresQ (D.finPre d)
    have heq : (⟨D.toF (D.finPre d), D.finChart_le_placeSpecSubring hxQ ⟨D.finPre d, rfl⟩⟩ :
        placeSpecSubring D.isFunctionField Q) = ⟨d.1, D.finChart_le_placeSpecSubring hxQ d.2⟩ :=
      Subtype.ext (D.toF_finPre d)
    rw [← heq, h1]; exact hd_ev
  have hd_ne : d.1 ≠ 0 := fun h0 ↦ hd_ev (by
    have : d = 0 := Subtype.ext h0; rw [this, map_zero])
  have hval_eq : d.1 * zA.1 = b.1 * a.1 := by
    have := congrArg Subtype.val hcd_eq; simpa using this
  have hb_ne : b.1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hval_eq
    exact mul_ne_zero hd_ne (hzA_val ▸ hz_ne) hval_eq
  have hb_nn : 0 ≤ Q.ord b.1 :=
    Q.mem_integers_iff_ord_nonneg.mp (D.finChart_le_placeSpecSubring hxQ b.2).1
  have hord_eq := congrArg Q.ord hval_eq
  rw [Q.ord_mul hd_ne (hzA_val ▸ hz_ne), Q.ord_mul hb_ne ha1, hd_ord0, zero_add, hzA_val] at hord_eq
  have hQ_lt' : Q.ord (∑ r : Fin M,
      algebraMap (LaurentSeries K) D.F (HahnSeries.ofPowerSeries ℤ K (c r)) * (y r).1) <
      (n Q : ℤ) := hQ_lt
  have hnQ : (n Q : ℤ) = Q.ord a.1 := Int.toNat_of_nonneg (hS_ord_nn Q hQS)
  omega

end TwistedChainSpec

end AlgebraicGeometry
