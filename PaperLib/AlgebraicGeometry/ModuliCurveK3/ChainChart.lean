/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedGenus

/-!
# Two Noetherian Affine Charts on Twisted Elliptic Chains

For the twisted elliptic chain function field `F = twistedChainField hE O hup huq he u₀ g` over
`LaurentSeries K`, this module proves the formal division-with-remainder decomposition of
`twistedChainSectionSpace m` (`3 ≤ m`) by the base section `xChain`, defines the two affine charts
`twistedFinChart` (finite chart over `K⟦T⟧[xF]`) and `twistedInfChart` (infinite chart over
`K⟦T⟧[xF⁻¹]`), proves both charts are Noetherian rings, and proves that every valuation subring of
`F` containing `K⟦T⟧` contains `twistedFinChart` whenever it contains `xF` and contains
`twistedInfChart` whenever it contains `xF⁻¹`.

## Main declarations

* `AlgebraicGeometry.exists_twistedChainSection_lift`: lifting special-fiber sections to
  `twistedChainSectionSpace`.
* `AlgebraicGeometry.twistedChainSectionSpace_decomp` and
  `AlgebraicGeometry.twistedChainSectionSpace_span_two`: formal division with remainder by `xChain`
  and finite generation of `twistedChainSectionSpace m` from level `2`.
* `AlgebraicGeometry.twistedChainRingToField`, `AlgebraicGeometry.twistedFinChart`,
  `AlgebraicGeometry.twistedInfChart`, and
  `AlgebraicGeometry.charts_noetherian_and_valuation_cover`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section TwistedDecomp

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E) (O : Place K E) {p q : Place K E} {up uq : E}
variable (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- Lifting any special-fiber section `s0 ∈ chainSpecialSpace g m` (`1 ≤ m`) to
`twistedChainSectionSpace e u₀ g m` by pulling back an untwisted `e = 1` lift via
`substUnitPow he u₀`. -/
theorem exists_twistedChainSection_lift (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g m : ℕ} (hm : 1 ≤ m)
    {s0 : Fin g → E} (hs0 : s0 ∈ chainSpecialSpace hE O hup huq g m) :
    ∃ s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m,
      ∀ i : Fin g, PowerSeries.constantCoeff (s i) = s0 i := by
  obtain ⟨s1, hs1_mem, hs1_c⟩ :=
    exists_chainSection_lift hE O hup huq hgE hOp hOq hpq le_rfl hm hs0
  refine ⟨fun i ↦ substUnitPow he u₀ (s1 i),
    pullback_mem_twistedChainSectionSpace hE O hup huq he u₀ hs1_mem, fun i ↦ ?_⟩
  rw [constantCoeff_substUnitPow, hs1_c i]

/-- Finite `K⟦T⟧`-basis lifting for `twistedChainSectionSpace e u₀ g m` (`1 ≤ m`). -/
theorem exists_fin_basis_twistedChainSectionSpace (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g m : ℕ} (hm : 1 ≤ m) :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) K (chainSpecialSpace hE O hup huq g m))
      (B : Fin N → Fin g → PowerSeries E),
      (∀ j : Fin N, B j ∈ twistedChainSectionSpace hE O hup huq he u₀ g m) ∧
      (∀ (j : Fin N) (i : Fin g), PowerSeries.constantCoeff (B j i) = (b j).1 i) := by
  have _ : FiniteDimensional K (chainSpecialSpace hE O hup huq g m) := by
    let D : Divisor K E := (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint O)
    have _ : FiniteDimensional K (riemannRochSpace D) := finiteDimensional_riemannRochSpace hE D
    let ι : chainSpecialSpace hE O hup huq g m →ₗ[K] (Fin g → riemannRochSpace D) :=
      { toFun := fun s i ↦ ⟨s.1 i, s.2.1 i⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hι : Function.Injective ι := fun a b hab ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hab i))
    exact FiniteDimensional.of_injective ι hι
  let N := Module.finrank K (chainSpecialSpace hE O hup huq g m)
  let b : Module.Basis (Fin N) K (chainSpecialSpace hE O hup huq g m) :=
    Module.finBasis K (chainSpecialSpace hE O hup huq g m)
  have hlift : ∀ j : Fin N, ∃ s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m,
      ∀ i : Fin g, PowerSeries.constantCoeff (s i) = (b j).1 i := fun j ↦
    exists_twistedChainSection_lift hE O hup huq hgE hOp hOq hpq he u₀ hm (b j).2
  choose B hB_mem hB_c using hlift
  exact ⟨N, b, B, hB_mem, hB_c⟩

/-- **Twisted `m ≥ 3` decomposition**: if `xChain ∈ twistedChainSectionSpace e u₀ g 1` lifts
`fun _ ↦ fE`, then every `s ∈ twistedChainSectionSpace e u₀ g m` (`3 ≤ m`) decomposes as
`s = xChain * q + r` with `q ∈ twistedChainSectionSpace e u₀ g (m - 1)` and
`r ∈ twistedChainSectionSpace e u₀ g 2`. -/
theorem twistedChainSectionSpace_decomp (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace ((ellipticPoleDegree K : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g m : ℕ} (hm : 3 ≤ m)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE)
    {s : Fin g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m) :
    ∃ q ∈ twistedChainSectionSpace hE O hup huq he u₀ g (m - 1),
    ∃ r ∈ twistedChainSectionSpace hE O hup huq he u₀ g 2,
      s = xChain * q + r := by
  obtain ⟨Nq, bq, Bq, hBq_mem, hBq_c⟩ :=
    exists_fin_basis_twistedChainSectionSpace hE O hup huq hgE hOp hOq hpq he u₀ (g := g)
      (by omega : 1 ≤ m - 1)
  obtain ⟨Nr, br, Br, hBr_mem, hBr_c⟩ :=
    exists_fin_basis_twistedChainSectionSpace hE O hup huq hgE hOp hOq hpq he u₀ (g := g)
      (by omega : 1 ≤ 2)
  have hstep : ∀ u ∈ twistedChainSectionSpace hE O hup huq he u₀ g m,
      ∃ (aq : Fin Nq → K) (ar : Fin Nr → K) (uNext : Fin g → PowerSeries E),
        uNext ∈ twistedChainSectionSpace hE O hup huq he u₀ g m ∧
        u = xChain * (∑ j : Fin Nq, PowerSeries.C (aq j) • Bq j) +
            (∑ j : Fin Nr, PowerSeries.C (ar j) • Br j) +
            (PowerSeries.X : PowerSeries K) • uNext := by
    intro u hu
    have hu0 := constantCoeff_mem_chainSpecialSpace_of_twisted hE O hup huq he u₀ hu
    obtain ⟨q0, hq0, r0, hr0, hdecomp0⟩ :=
      chainSpecialSpace_decomp hE O hup huq hgE hfE_mem hfE_ord hfE_p hfE_q hm hu0
    let aq : Fin Nq → K := fun j ↦ bq.repr ⟨q0, hq0⟩ j
    let ar : Fin Nr → K := fun j ↦ br.repr ⟨r0, hr0⟩ j
    let qU : Fin g → PowerSeries E := ∑ j : Fin Nq, PowerSeries.C (aq j) • Bq j
    let rU : Fin g → PowerSeries E := ∑ j : Fin Nr, PowerSeries.C (ar j) • Br j
    have hqU_mem : qU ∈ twistedChainSectionSpace hE O hup huq he u₀ g (m - 1) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hBq_mem j)
    have hrU_mem : rU ∈ twistedChainSectionSpace hE O hup huq he u₀ g 2 :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hBr_mem j)
    have hxq_mem : xChain * qU ∈ twistedChainSectionSpace hE O hup huq he u₀ g m := by
      have h1 := mul_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem hqU_mem
      have hm_eq : 1 + (m - 1) = m := by omega
      rwa [hm_eq] at h1
    have hrU_big : rU ∈ twistedChainSectionSpace hE O hup huq he u₀ g m :=
      twistedChainSectionSpace_mono hE O hup huq he u₀ (by omega : 2 ≤ m) hrU_mem
    let diff := u - (xChain * qU + rU)
    have hdiff_mem : diff ∈ twistedChainSectionSpace hE O hup huq he u₀ g m :=
      Submodule.sub_mem _ hu (Submodule.add_mem _ hxq_mem hrU_big)
    have hqU_c : ∀ i : Fin g, PowerSeries.constantCoeff (qU i) = q0 i := fun i ↦ by
      have hsum : ∑ j : Fin Nq, aq j • (bq j).1 i = q0 i := by
        have h := congrFun (congrArg Subtype.val (bq.sum_repr ⟨q0, hq0⟩)) i
        simpa only [aq, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply] using h
      simp only [qU, Finset.sum_apply, map_sum, ← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change PowerSeries.constantCoeff
          (PowerSeries.map (algebraMap K E) (PowerSeries.C (aq j)) * Bq j i) = _
      rw [PowerSeries.map_C, map_mul, PowerSeries.constantCoeff_C, hBq_c j i, Algebra.smul_def]
    have hrU_c : ∀ i : Fin g, PowerSeries.constantCoeff (rU i) = r0 i := fun i ↦ by
      have hsum : ∑ j : Fin Nr, ar j • (br j).1 i = r0 i := by
        have h := congrFun (congrArg Subtype.val (br.sum_repr ⟨r0, hr0⟩)) i
        simpa only [ar, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply] using h
      simp only [rU, Finset.sum_apply, map_sum, ← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change PowerSeries.constantCoeff
          (PowerSeries.map (algebraMap K E) (PowerSeries.C (ar j)) * Br j i) = _
      rw [PowerSeries.map_C, map_mul, PowerSeries.constantCoeff_C, hBr_c j i, Algebra.smul_def]
    have hdiff0 : ∀ i : Fin g, PowerSeries.constantCoeff (diff i) = 0 := fun i ↦ by
      simp only [diff, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, map_sub, map_add, map_mul,
        hx_const i, hqU_c i, hrU_c i, hdecomp0 i, sub_self]
    obtain ⟨uNext, huNext_mem, hdiff_eq⟩ :=
      exists_shift_of_constantCoeff_eq_zero_twisted hE O hup huq he u₀ hdiff_mem hdiff0
    exact ⟨aq, ar, uNext, huNext_mem, by
      calc u = xChain * qU + rU + diff := by dsimp [diff]; abel
        _ = xChain * qU + rU + (PowerSeries.X : PowerSeries K) • uNext := by rw [hdiff_eq]⟩
  let iter : ℕ → { u : Fin g → PowerSeries E //
      u ∈ twistedChainSectionSpace hE O hup huq he u₀ g m } :=
    Nat.rec ⟨s, hs⟩ fun _ cur ↦
      ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep cur.1 cur.2))),
       (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hstep cur.1 cur.2)))).1⟩
  let aqSeq : ℕ → Fin Nq → K := fun n ↦ Classical.choose (hstep (iter n).1 (iter n).2)
  let arSeq : ℕ → Fin Nr → K := fun n ↦
    Classical.choose (Classical.choose_spec (hstep (iter n).1 (iter n).2))
  have hiter_eq : ∀ n, (iter n).1 =
      xChain * (∑ j : Fin Nq, PowerSeries.C (aqSeq n j) • Bq j) +
      (∑ j : Fin Nr, PowerSeries.C (arSeq n j) • Br j) +
      (PowerSeries.X : PowerSeries K) • (iter (n + 1)).1 := fun n ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hstep (iter n).1 (iter n).2)))).2
  let cq : Fin Nq → PowerSeries K := fun j ↦ PowerSeries.mk fun n ↦ aqSeq n j
  let cr : Fin Nr → PowerSeries K := fun j ↦ PowerSeries.mk fun n ↦ arSeq n j
  let qTot : Fin g → PowerSeries E := ∑ j : Fin Nq, cq j • Bq j
  let rTot : Fin g → PowerSeries E := ∑ j : Fin Nr, cr j • Br j
  have hqTot_mem : qTot ∈ twistedChainSectionSpace hE O hup huq he u₀ g (m - 1) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hBq_mem j)
  have hrTot_mem : rTot ∈ twistedChainSectionSpace hE O hup huq he u₀ g 2 :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hBr_mem j)
  have hpref : ∀ n : ℕ, s =
      xChain * (∑ j : Fin Nq,
        (∑ k ∈ Finset.range n, PowerSeries.C (aqSeq k j) * PowerSeries.X ^ k) • Bq j) +
      (∑ j : Fin Nr,
        (∑ k ∈ Finset.range n, PowerSeries.C (arSeq k j) * PowerSeries.X ^ k) • Br j) +
      ((PowerSeries.X : PowerSeries K) ^ n) • (iter n).1 := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have hstep_n := hiter_eq n
      have hsmul_mul : ∀ (p : PowerSeries K) (w : Fin g → PowerSeries E),
          p • (xChain * w) = xChain * (p • w) := fun p w ↦ by
        ext i k
        change PowerSeries.coeff k (PowerSeries.map (algebraMap K E) p * (xChain i * w i)) =
          PowerSeries.coeff k (xChain i * (PowerSeries.map (algebraMap K E) p * w i))
        ring_nf
      rw [ih, hstep_n, smul_add, smul_add, hsmul_mul, Finset.smul_sum, Finset.smul_sum, smul_smul,
        ← pow_succ]
      simp only [smul_smul, mul_comm (PowerSeries.X ^ n)]
      simp only [Finset.sum_range_succ, add_smul, Finset.sum_add_distrib, mul_add]
      abel
  have hcoeff_trunc : ∀ {N : ℕ} (B : Fin N → Fin g → PowerSeries E) (a : ℕ → Fin N → K)
      (n : ℕ) (j : Fin N) (i : Fin g) (l : ℕ), l ≤ n →
      PowerSeries.coeff l (((∑ k ∈ Finset.range (n + 1),
          PowerSeries.C (a k j) * PowerSeries.X ^ k) • B j) i) =
        PowerSeries.coeff l (((PowerSeries.mk fun k ↦ a k j) • B j) i) := by
    intro N B a n j i l hl
    change PowerSeries.coeff l (PowerSeries.map (algebraMap K E)
        (∑ k ∈ Finset.range (n + 1), PowerSeries.C (a k j) * PowerSeries.X ^ k) * B j i) =
      PowerSeries.coeff l (PowerSeries.map (algebraMap K E) (PowerSeries.mk fun k ↦ a k j) * B j i)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun jj hjj ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    congr 1; rw [PowerSeries.coeff_map, PowerSeries.coeff_map]; congr 1
    rw [map_sum, PowerSeries.coeff_mk]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.coeff jj.1 (PowerSeries.C (a k j) * PowerSeries.X ^ k) =
          if k = jj.1 then a k j else 0 := fun k _ ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h1 : jj.1 = k
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (by omega : jj.1 < n + 1)]
  refine ⟨qTot, hqTot_mem, rTot, hrTot_mem, ?_⟩
  ext i n
  have h1 := congrArg (PowerSeries.coeff n) (congrFun (hpref (n + 1)) i)
  have htail0 : PowerSeries.coeff n
      ((((PowerSeries.X : PowerSeries K) ^ (n + 1)) • (iter (n + 1)).1) i) = 0 := by
    change PowerSeries.coeff n
      (PowerSeries.map (algebraMap K E) (PowerSeries.X ^ (n + 1)) * (iter (n + 1)).1 i) = 0
    rw [map_pow, PowerSeries.map_X, PowerSeries.coeff_X_pow_mul']
    simp [show ¬ (n + 1 ≤ n) by omega]
  rw [Pi.add_apply, Pi.add_apply, Pi.mul_apply, map_add, map_add, htail0, add_zero] at h1
  rw [h1]; change _ = PowerSeries.coeff n (xChain i * qTot i + rTot i)
  rw [map_add]; congr 1
  · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun jj hjj ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    congr 1
    simp only [qTot, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hcoeff_trunc Bq aqSeq n j i jj.2 (by omega)
  · simp only [rTot, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hcoeff_trunc Br arSeq n j i n le_rfl

/-- Iterated decomposition: every `s ∈ twistedChainSectionSpace e u₀ g m` (`2 ≤ m`) is a
polynomial in `xChain` of degree `≤ m - 2` with coefficients in
`twistedChainSectionSpace e u₀ g 2`. -/
theorem twistedChainSectionSpace_span_two (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace ((ellipticPoleDegree K : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ}
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE) :
    ∀ {m : ℕ}, 2 ≤ m →
    ∀ {s : Fin g → PowerSeries E},
      s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m →
      ∃ r : Fin (m - 1) → Fin g → PowerSeries E,
        (∀ k : Fin (m - 1), r k ∈ twistedChainSectionSpace hE O hup huq he u₀ g 2) ∧
        s = ∑ k : Fin (m - 1), xChain ^ k.1 * r k := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro s hs
    by_cases hm2 : m + 1 = 2
    · have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨fun _ ↦ s, fun _ ↦ hs, ?_⟩
      simp
    · have hm3 : 3 ≤ m + 1 := by omega
      obtain ⟨q, hq, r0, hr0, hs_eq⟩ :=
        twistedChainSectionSpace_decomp hE O hup huq hgE hOp hOq hpq hfE_mem hfE_ord hfE_p hfE_q
          he u₀ hm3 hx_mem hx_const hs
      have hq' : q ∈ twistedChainSectionSpace hE O hup huq he u₀ g m := by simpa using hq
      obtain ⟨rq, hrq_mem, hq_eq⟩ := ih (by omega) hq'
      let r : Fin m → Fin g → PowerSeries E := fun k ↦
        if hk : k.1 = 0 then r0 else rq ⟨k.1 - 1, by omega⟩
      have hr_mem : ∀ k : Fin m, r k ∈ twistedChainSectionSpace hE O hup huq he u₀ g 2 := fun k ↦ by
        dsimp only [r]; split_ifs with hk
        · exact hr0
        · exact hrq_mem _
      refine ⟨r, hr_mem, ?_⟩
      change s = ∑ k : Fin m, xChain ^ k.1 * r k
      have hmpos : 0 < m := by omega
      have hsplit : ∑ k : Fin m, xChain ^ k.1 * r k =
          xChain ^ 0 * r ⟨0, hmpos⟩ +
            ∑ k : Fin (m - 1), xChain ^ (k.1 + 1) * r ⟨k.1 + 1, by omega⟩ := by
        have h1 : (∑ k : Fin m, xChain ^ k.1 * r k) =
            ∑ k : Fin ((m - 1) + 1), xChain ^ k.1 * r ⟨k.1, by omega⟩ := by
          refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun k ↦ rfl
        rw [h1, Fin.sum_univ_succ]; rfl
      have hr0_val : r ⟨0, hmpos⟩ = r0 := by simp [r]
      have hr_succ : ∀ k : Fin (m - 1),
          xChain ^ (k.1 + 1) * r ⟨k.1 + 1, by omega⟩ = xChain * (xChain ^ k.1 * rq k) := fun k ↦ by
        simp only [r, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
          pow_succ', mul_assoc]
      rw [hsplit, hr0_val, pow_zero, one_mul, Finset.sum_congr rfl (fun k _ ↦ hr_succ k), add_comm,
        ← Finset.mul_sum, ← hq_eq, hs_eq]

end TwistedDecomp

section AffineCharts

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E) (O : Place K E) {p q : Place K E} {up uq : E}
variable (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- The canonical injective ring homomorphism
`twistedChainRing e u₀ g →+* twistedChainField e u₀ g`. -/
noncomputable def twistedChainRingToField {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] :
    twistedChainRing hE O hup huq he u₀ g →+* twistedChainField hE O hup huq he u₀ g :=
  (algebraMap (twistedChainAlg hE O hup huq he u₀ g)
    (twistedChainField hE O hup huq he u₀ g)).comp
      (twistedChainRingToAlg hE O hup huq he u₀ g)

/-- `twistedChainRingToField` is injective. -/
theorem injective_twistedChainRingToField {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] :
    Function.Injective (twistedChainRingToField hE O hup huq he u₀ (g := g)) := by
  intro a b hab
  have h1 : twistedChainRingToAlg hE O hup huq he u₀ g a =
      twistedChainRingToAlg hE O hup huq he u₀ g b :=
    IsFractionRing.injective _ _ hab
  apply Subtype.ext; funext i
  have h2 := congrFun (congrArg Subtype.val h1) i
  exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) h2

@[simp]
theorem twistedChainEval_twistedChainRingToField {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] (i : Fin g) (s : twistedChainRing hE O hup huq he u₀ g) :
    twistedChainEval hE O hup huq he u₀ i (twistedChainRingToField hE O hup huq he u₀ s) =
      HahnSeries.ofPowerSeries ℤ E (s.1 i) := by
  simp [twistedChainRingToField]

/-- `twistedChainRingToField` sends `PowerSeries K`-scalars to the corresponding
`LaurentSeries K`-scalars in `twistedChainField`. -/
@[simp]
theorem twistedChainRingToField_algebraMap {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] (c : PowerSeries K) :
    twistedChainRingToField hE O hup huq he u₀
        (algebraMap (PowerSeries K) (twistedChainRing hE O hup huq he u₀ g) c) =
      algebraMap (LaurentSeries K) (twistedChainField hE O hup huq he u₀ g)
        (HahnSeries.ofPowerSeries ℤ K c) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  apply (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩).injective
  rw [twistedChainEval_twistedChainRingToField, twistedChainEval_scalar]
  ext t
  cases t with
  | ofNat n =>
    change (HahnSeries.ofPowerSeries ℤ E (PowerSeries.map (algebraMap K E) c)).coeff (n : ℤ) =
      (laurentMap (algebraMap K E) (HahnSeries.ofPowerSeries ℤ K c)).coeff (n : ℤ)
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
    change algebraMap K E (PowerSeries.coeff n c) =
      algebraMap K E ((HahnSeries.ofPowerSeries ℤ K c).coeff (n : ℤ))
    rw [HahnSeries.ofPowerSeries_apply_coeff]
  | negSucc n =>
    change (HahnSeries.ofPowerSeries ℤ E _).coeff (Int.negSucc n) =
      algebraMap K E ((HahnSeries.ofPowerSeries ℤ K c).coeff (Int.negSucc n))
    rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n),
      ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n), map_zero]

/-- The finite affine chart `twistedFinChart ⊆ twistedChainField`: the image of
`twistedChainRing` inside `twistedChainField`. -/
noncomputable def twistedFinChart {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (g : ℕ) [NeZero g] : Subring (twistedChainField hE O hup huq he u₀ g) :=
  (twistedChainRingToField hE O hup huq he u₀ (g := g)).range

@[simp]
theorem mem_twistedFinChart_iff {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] (z : twistedChainField hE O hup huq he u₀ g) :
    z ∈ twistedFinChart hE O hup huq he u₀ g ↔
      ∃ s : twistedChainRing hE O hup huq he u₀ g,
        twistedChainRingToField hE O hup huq he u₀ s = z :=
  Iff.rfl

/-- The constant tuple `1` lies in `twistedChainSectionSpace e u₀ g 0`. -/
theorem one_mem_twistedChainSectionSpace_zero {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (g : ℕ) : (1 : Fin g → PowerSeries E) ∈ twistedChainSectionSpace hE O hup huq he u₀ g 0 := by
  refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ⟨1, by simp, by simp⟩⟩
  change PowerSeries.coeff n (1 : PowerSeries E) ≠ 0 at hne
  rw [PowerSeries.coeff_one] at hne
  have hn0 : n = 0 := by by_contra h; simp [h] at hne
  subst hn0; simp [PowerSeries.coeff_one]

/-- The infinite affine chart `twistedInfChart ⊆ twistedChainField` relative to a section
`xChain ∈ twistedChainSectionSpace 1`: elements `z` such that `z * xF ^ m` lies in the image of
`twistedChainSectionSpace m` for some `m : ℕ`. -/
noncomputable def twistedInfChart {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1) :
    Subring (twistedChainField hE O hup huq he u₀ g) :=
  let φ := twistedChainRingToField hE O hup huq he u₀ (g := g)
  let xR : twistedChainRing hE O hup huq he u₀ g := ⟨xChain, ⟨1, hx_mem⟩⟩
  let xF := φ xR
  { carrier := { z | ∃ (m : ℕ) (s : Fin g → PowerSeries E)
      (hs : s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m),
      z * xF ^ m = φ ⟨s, ⟨m, hs⟩⟩ }
    mul_mem' := by
      rintro a b ⟨ma, sa, hsa, ha⟩ ⟨mb, sb, hsb, hb⟩
      refine ⟨ma + mb, sa * sb, mul_mem_twistedChainSectionSpace hE O hup huq he u₀ hsa hsb, ?_⟩
      calc (a * b) * xF ^ (ma + mb) = (a * xF ^ ma) * (b * xF ^ mb) := by rw [pow_add]; ring
        _ = φ ⟨sa, ⟨ma, hsa⟩⟩ * φ ⟨sb, ⟨mb, hsb⟩⟩ := by rw [ha, hb]
        _ = φ (⟨sa, ⟨ma, hsa⟩⟩ * ⟨sb, ⟨mb, hsb⟩⟩) := (map_mul φ _ _).symm
        _ = _ := rfl
    one_mem' := ⟨0, 1, one_mem_twistedChainSectionSpace_zero hE O hup huq he u₀ g, by
      rw [pow_zero, mul_one]; exact (map_one φ).symm⟩
    add_mem' := by
      rintro a b ⟨ma, sa, hsa, ha⟩ ⟨mb, sb, hsb, hb⟩
      let M := max ma mb
      have hpow : ∀ k : ℕ, xChain ^ k ∈ twistedChainSectionSpace hE O hup huq he u₀ g k := by
        intro k; induction k with
        | zero => exact one_mem_twistedChainSectionSpace_zero hE O hup huq he u₀ g
        | succ k ih =>
          rw [pow_succ']
          have h1 := mul_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem ih
          have hk : 1 + k = k + 1 := by omega
          rwa [hk] at h1
      have hpowR : ∀ k : ℕ,
          (⟨xChain ^ k, ⟨k, hpow k⟩⟩ : twistedChainRing hE O hup huq he u₀ g) = xR ^ k :=
        fun k ↦ Subtype.ext (by simp [xR])
      have hpowF : ∀ k : ℕ, φ ⟨xChain ^ k, ⟨k, hpow k⟩⟩ = xF ^ k := fun k ↦ by
        rw [hpowR k, map_pow]
      have hA : sa * xChain ^ (M - ma) ∈ twistedChainSectionSpace hE O hup huq he u₀ g M := by
        have h1 := mul_mem_twistedChainSectionSpace hE O hup huq he u₀ hsa (hpow (M - ma))
        have heq : ma + (M - ma) = M := Nat.add_sub_of_le (le_max_left ma mb)
        rwa [heq] at h1
      have hB : sb * xChain ^ (M - mb) ∈ twistedChainSectionSpace hE O hup huq he u₀ g M := by
        have h1 := mul_mem_twistedChainSectionSpace hE O hup huq he u₀ hsb (hpow (M - mb))
        have heq : mb + (M - mb) = M := Nat.add_sub_of_le (le_max_right ma mb)
        rwa [heq] at h1
      refine ⟨M, sa * xChain ^ (M - ma) + sb * xChain ^ (M - mb), Submodule.add_mem _ hA hB, ?_⟩
      let tA : twistedChainRing hE O hup huq he u₀ g :=
        ⟨sa, ⟨ma, hsa⟩⟩ * ⟨xChain ^ (M - ma), ⟨M - ma, hpow (M - ma)⟩⟩
      let tB : twistedChainRing hE O hup huq he u₀ g :=
        ⟨sb, ⟨mb, hsb⟩⟩ * ⟨xChain ^ (M - mb), ⟨M - mb, hpow (M - mb)⟩⟩
      calc (a + b) * xF ^ M
          = (a * xF ^ ma) * xF ^ (M - ma) + (b * xF ^ mb) * xF ^ (M - mb) := by
            rw [add_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_left ma mb),
              mul_assoc, ← pow_add, Nat.add_sub_of_le (le_max_right ma mb)]
        _ = φ ⟨sa, ⟨ma, hsa⟩⟩ * φ ⟨xChain ^ (M - ma), ⟨M - ma, hpow (M - ma)⟩⟩ +
            φ ⟨sb, ⟨mb, hsb⟩⟩ * φ ⟨xChain ^ (M - mb), ⟨M - mb, hpow (M - mb)⟩⟩ := by
            rw [ha, hb, hpowF, hpowF]
        _ = φ tA + φ tB := by rw [← map_mul φ, ← map_mul φ]
        _ = φ (tA + tB) := (map_add φ tA tB).symm
        _ = _ := rfl
    zero_mem' := ⟨0, 0, Submodule.zero_mem _, by rw [zero_mul]; exact (map_zero φ).symm⟩
    neg_mem' := by
      rintro a ⟨m, s, hs, ha⟩
      refine ⟨m, -s, Submodule.neg_mem _ hs, ?_⟩
      rw [neg_mul, ha, ← map_neg φ]; rfl }

omit [IsAlgClosed K] in
/-- Helper: if a subring `R ⊆ F` contains `PowerSeries K` and an element `t ∈ F` and is spanned
as a `K⟦T⟧[t]`-module by finitely many elements `v : Fin N → R`, then `R` is Noetherian and
integral over `K⟦T⟧[t]`, hence contained in every valuation subring of `F` containing `K⟦T⟧` and
`t`. -/
private theorem isNoetherian_and_le_valuationSubring_of_fin_gen {F : Type u} [Field F]
    [Algebra (LaurentSeries K) F] {R : Subring F} {t : F}
    (hPS : ∀ p : PowerSeries K, algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p) ∈ R)
    (ht : t ∈ R) {N : ℕ} (v : Fin N → R)
    (hspan : ∀ z : R, ∃ c : Fin N → Polynomial (PowerSeries K),
      z.1 = ∑ j : Fin N,
        Polynomial.eval₂
          ((algebraMap (LaurentSeries K) F).comp (HahnSeries.ofPowerSeries ℤ K)) t (c j) *
          (v j).1) :
    IsNoetherianRing R ∧
    ∀ (V : ValuationSubring F),
      (∀ p : PowerSeries K, algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p) ∈ V) →
      t ∈ V → R ≤ V.toSubring := by
  classical
  let φ0 : PowerSeries K →+* R :=
    { toFun := fun p ↦ ⟨algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p), hPS p⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp) }
  let φ : Polynomial (PowerSeries K) →+* R := Polynomial.eval₂RingHom φ0 ⟨t, ht⟩
  let _ : Algebra (Polynomial (PowerSeries K)) R := φ.toAlgebra
  have hfin : Module.Finite (Polynomial (PowerSeries K)) R := by
    rw [Module.finite_def]
    refine ⟨Finset.univ.image v, ?_⟩
    rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨c, hc⟩ := hspan z
    have hz_eq : z = ∑ j : Fin N, c j • v j := by
      apply Subtype.ext; rw [hc]
      change _ = R.subtype (∑ j : Fin N, c j • v j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Polynomial.eval₂ _ t (c j) * (v j).1 = (φ (c j)).1 * (v j).1
      congr 1
      exact (Polynomial.hom_eval₂ (c j) φ0 R.subtype ⟨t, ht⟩).symm
    rw [hz_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (c j)
        (Submodule.subset_span (Finset.mem_image_of_mem v (Finset.mem_univ j)))
  have hNoeth : IsNoetherianRing R :=
    IsNoetherianRing.of_finite (Polynomial (PowerSeries K)) R
  refine ⟨hNoeth, fun V hVPS htV ↦ ?_⟩
  intro z hz
  have hz_int : IsIntegral (Polynomial (PowerSeries K)) (⟨z, hz⟩ : R) :=
    Algebra.IsIntegral.isIntegral (R := Polynomial (PowerSeries K)) (⟨z, hz⟩ : R)
  obtain ⟨P, hPmon, hPeval⟩ := hz_int
  let ψ0 : PowerSeries K →+* V :=
    { toFun := fun p ↦ ⟨algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p), hVPS p⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp) }
  let ψ : Polynomial (PowerSeries K) →+* V := Polynomial.eval₂RingHom ψ0 ⟨t, htV⟩
  have hcompat : ∀ q : Polynomial (PowerSeries K), (ψ q).1 = (φ q).1 := fun q ↦ by
    have h1 := Polynomial.hom_eval₂ q ψ0 V.toSubring.subtype ⟨t, htV⟩
    have h2 := Polynomial.hom_eval₂ q φ0 R.subtype ⟨t, ht⟩
    change (V.toSubring.subtype (ψ q)) = (R.subtype (φ q))
    rw [show ψ q = Polynomial.eval₂ ψ0 ⟨t, htV⟩ q from rfl, h1,
      show φ q = Polynomial.eval₂ φ0 ⟨t, ht⟩ q from rfl, h2]; rfl
  have hP_V : IsIntegral V z := by
    refine ⟨P.map ψ, hPmon.map ψ, ?_⟩
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ φ ⟨z, hz⟩ P = 0 at hPeval
    have hval := congrArg R.subtype hPeval
    rw [map_zero, Polynomial.hom_eval₂] at hval
    have hcomp : V.toSubring.subtype.comp ψ = R.subtype.comp φ :=
      RingHom.ext fun q ↦ hcompat q
    change Polynomial.eval₂ (V.toSubring.subtype.comp ψ) z P = 0
    rwa [hcomp]
  obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed V) hP_V
  exact hw ▸ w.2

/-- Both `twistedFinChart` and `twistedInfChart` are Noetherian subrings of `twistedChainField`,
and every valuation subring `V ⊆ twistedChainField` containing `K⟦T⟧` contains `twistedFinChart`
whenever `xF ∈ V`, and contains `twistedInfChart` whenever `xF⁻¹ ∈ V`. -/
theorem charts_noetherian_and_valuation_cover (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace ((ellipticPoleDegree K : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE) :
    let F := twistedChainField hE O hup huq he u₀ g
    let xF : F := twistedChainRingToField hE O hup huq he u₀ ⟨xChain, ⟨1, hx_mem⟩⟩
    IsNoetherianRing (twistedFinChart hE O hup huq he u₀ g) ∧
    IsNoetherianRing (twistedInfChart hE O hup huq he u₀ hx_mem) ∧
    (∀ V : ValuationSubring F,
      (∀ p : PowerSeries K, algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p) ∈ V) →
      xF ∈ V → twistedFinChart hE O hup huq he u₀ g ≤ V.toSubring) ∧
    (∀ V : ValuationSubring F,
      (∀ p : PowerSeries K, algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p) ∈ V) →
      xF⁻¹ ∈ V → twistedInfChart hE O hup huq he u₀ hx_mem ≤ V.toSubring) := by
  dsimp only
  let F := twistedChainField hE O hup huq he u₀ g
  let φF := twistedChainRingToField hE O hup huq he u₀ (g := g)
  let xR : twistedChainRing hE O hup huq he u₀ g := ⟨xChain, ⟨1, hx_mem⟩⟩
  let xF : F := φF xR
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hxF_ne : xF ≠ 0 := by
    intro h0
    have h1 := congrArg (twistedChainEval hE O hup huq he u₀ ⟨0, hg⟩) h0
    rw [show xF = φF xR from rfl, twistedChainEval_twistedChainRingToField, map_zero] at h1
    have h2 := congrArg PowerSeries.constantCoeff
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h1.trans (map_zero _).symm))
    rw [hx_const ⟨0, hg⟩, map_zero] at h2
    have hord := hfE_ord; rw [h2, Place.ord_zero] at hord
    have := four_le_ellipticPoleDegree K; omega
  obtain ⟨N2, b2, B2, hB2_mem, hB2_c⟩ :=
    exists_fin_basis_twistedChainSectionSpace hE O hup huq hgE hOp hOq hpq he u₀ (g := g)
      (by omega : 1 ≤ 2)
  have hPS_fin : ∀ c : PowerSeries K,
      algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K c) ∈
        twistedFinChart hE O hup huq he u₀ g := fun c ↦
    ⟨algebraMap (PowerSeries K) _ c, twistedChainRingToField_algebraMap hE O hup huq he u₀ c⟩
  have hx_fin : xF ∈ twistedFinChart hE O hup huq he u₀ g := ⟨xR, rfl⟩
  let vFin : Fin N2 → twistedFinChart hE O hup huq he u₀ g := fun j ↦
    ⟨φF ⟨B2 j, ⟨2, hB2_mem j⟩⟩, ⟨_, rfl⟩⟩
  have hfin_span : ∀ z : twistedFinChart hE O hup huq he u₀ g,
      ∃ c : Fin N2 → Polynomial (PowerSeries K),
        z.1 = ∑ j : Fin N2,
          Polynomial.eval₂
            ((algebraMap (LaurentSeries K) F).comp (HahnSeries.ofPowerSeries ℤ K)) xF (c j) *
            (vFin j).1 := by
    rintro ⟨z, ⟨s, rfl⟩⟩
    obtain ⟨m, hm⟩ := s.2
    let m' := max m 2
    have hm' : s.1 ∈ twistedChainSectionSpace hE O hup huq he u₀ g m' :=
      twistedChainSectionSpace_mono hE O hup huq he u₀ (le_max_left m 2) hm
    obtain ⟨r, hr_mem, hs_eq⟩ :=
      twistedChainSectionSpace_span_two hE O hup huq hgE hOp hOq hpq hfE_mem hfE_ord hfE_p hfE_q
        he u₀ hx_mem hx_const (le_max_right m 2) hm'
    have hcoords : ∀ k : Fin (m' - 1), ∃ a : Fin N2 → PowerSeries K,
        r k = ∑ j : Fin N2, a j • B2 j := fun k ↦
      (existsUnique_coords_of_basis_lift_twisted hE O hup huq he u₀ b2 hB2_mem hB2_c
        (hr_mem k)).exists
    choose a ha using hcoords
    let c : Fin N2 → Polynomial (PowerSeries K) := fun j ↦
      ∑ k : Fin (m' - 1), Polynomial.C (a k j) * Polynomial.X ^ k.1
    refine ⟨c, ?_⟩
    have hs_ring : s = ∑ k : Fin (m' - 1),
        xR ^ k.1 * ∑ j : Fin N2,
          algebraMap (PowerSeries K) _ (a k j) * ⟨B2 j, ⟨2, hB2_mem j⟩⟩ := by
      apply Subtype.ext
      let valHom := (twistedChainRing hE O hup huq he u₀ g).val
      change s.1 = valHom (∑ k : Fin (m' - 1), _)
      rw [hs_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ha k, map_mul, map_pow, map_sum]
      congr 1
    have hmap := congrArg φF hs_ring
    rw [map_sum] at hmap
    change φF s = _
    rw [hmap]
    let evX := Polynomial.eval₂RingHom
      ((algebraMap (LaurentSeries K) F).comp (HahnSeries.ofPowerSeries ℤ K)) xF
    have hev_c : ∀ j : Fin N2,
        Polynomial.eval₂ ((algebraMap (LaurentSeries K) F).comp (HahnSeries.ofPowerSeries ℤ K))
          xF (c j) = ∑ k : Fin (m' - 1),
            algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K (a k j)) * xF ^ k.1 :=
      fun j ↦ by
        change evX (∑ k : Fin (m' - 1), Polynomial.C (a k j) * Polynomial.X ^ k.1) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [evX]
    simp only [map_mul, map_pow, map_sum, φF, twistedChainRingToField_algebraMap, hev_c,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change xF ^ k.1 * (algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K (a k j)) *
        (vFin j).1) = _
    ring
  have hFinRes := isNoetherian_and_le_valuationSubring_of_fin_gen hPS_fin hx_fin vFin hfin_span
  have hPS_inf : ∀ c : PowerSeries K,
      algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K c) ∈
        twistedInfChart hE O hup huq he u₀ hx_mem := fun c ↦ by
    refine ⟨0, (algebraMap (PowerSeries K) (twistedChainRing hE O hup huq he u₀ g) c).1, ?_, ?_⟩
    · have h1 := one_mem_twistedChainSectionSpace_zero hE O hup huq he u₀ g
      simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ c h1
    · rw [pow_zero, mul_one, ← twistedChainRingToField_algebraMap hE O hup huq he u₀ c]
  have hxinv_inf : xF⁻¹ ∈ twistedInfChart hE O hup huq he u₀ hx_mem := by
    refine ⟨1, 1,
      twistedChainSectionSpace_mono hE O hup huq he u₀ (by omega : 0 ≤ 1)
        (one_mem_twistedChainSectionSpace_zero hE O hup huq he u₀ g), ?_⟩
    rw [pow_one, inv_mul_cancel₀ hxF_ne]; exact (map_one φF).symm
  let vInf : Fin N2 → twistedInfChart hE O hup huq he u₀ hx_mem := fun j ↦
    ⟨φF ⟨B2 j, ⟨2, hB2_mem j⟩⟩ * (xF ^ 2)⁻¹,
      ⟨2, B2 j, hB2_mem j, by rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hxF_ne), mul_one]⟩⟩
  have hinf_span : ∀ z : twistedInfChart hE O hup huq he u₀ hx_mem,
      ∃ c : Fin N2 → Polynomial (PowerSeries K),
        z.1 = ∑ j : Fin N2,
          Polynomial.eval₂
            ((algebraMap (LaurentSeries K) F).comp (HahnSeries.ofPowerSeries ℤ K)) xF⁻¹ (c j) *
            (vInf j).1 := by
    rintro ⟨z, ⟨m, s, hs, hz_eq⟩⟩
    have hx2 : xChain * xChain ∈ twistedChainSectionSpace hE O hup huq he u₀ g 2 :=
      mul_mem_twistedChainSectionSpace hE O hup huq he u₀ hx_mem hx_mem
    have hs2 : s * (xChain * xChain) ∈ twistedChainSectionSpace hE O hup huq he u₀ g (m + 2) :=
      mul_mem_twistedChainSectionSpace hE O hup huq he u₀ hs hx2
    obtain ⟨r, hr_mem, hs2_eq⟩ :=
      twistedChainSectionSpace_span_two hE O hup huq hgE hOp hOq hpq hfE_mem hfE_ord hfE_p hfE_q
        he u₀ hx_mem hx_const (by omega : 2 ≤ m + 2) hs2
    have hcoords : ∀ k : Fin (m + 1), ∃ a : Fin N2 → PowerSeries K,
        r k = ∑ j : Fin N2, a j • B2 j := fun k ↦
      (existsUnique_coords_of_basis_lift_twisted hE O hup huq he u₀ b2 hB2_mem hB2_c
        (hr_mem k)).exists
    choose a ha using hcoords
    let c : Fin N2 → Polynomial (PowerSeries K) := fun j ↦
      ∑ k : Fin (m + 1), Polynomial.C (a k j) * Polynomial.X ^ (m - k.1)
    refine ⟨c, ?_⟩
    let s2R : twistedChainRing hE O hup huq he u₀ g := ⟨s * (xChain * xChain), ⟨m + 2, hs2⟩⟩
    have hs2_ring : s2R = ∑ k : Fin (m + 1),
        xR ^ k.1 * ∑ j : Fin N2,
          algebraMap (PowerSeries K) _ (a k j) * ⟨B2 j, ⟨2, hB2_mem j⟩⟩ := by
      apply Subtype.ext
      let valHom := (twistedChainRing hE O hup huq he u₀ g).val
      change s * (xChain * xChain) = valHom (∑ k : Fin (m + 1), _)
      rw [hs2_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ha k, map_mul, map_pow, map_sum]
      congr 1
    have hz_mul : z * xF ^ (m + 2) = φF s2R := by
      calc z * xF ^ (m + 2) = (z * xF ^ m) * (xF * xF) := by rw [pow_add, pow_two]; ring
        _ = φF ⟨s, ⟨m, hs⟩⟩ * (φF xR * φF xR) := by rw [hz_eq]
        _ = φF (⟨s, ⟨m, hs⟩⟩ * (xR * xR)) := by rw [map_mul φF, map_mul φF]
        _ = φF s2R := rfl
    have hz_sol : z = φF s2R * (xF ^ (m + 2))⁻¹ := by
      rw [← hz_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hxF_ne), mul_one]
    have hmap := congrArg φF hs2_ring
    rw [map_sum] at hmap
    let evXinv := Polynomial.eval₂RingHom
      ((algebraMap (LaurentSeries K) F).comp (HahnSeries.ofPowerSeries ℤ K)) xF⁻¹
    have hev_c : ∀ j : Fin N2,
        Polynomial.eval₂ ((algebraMap (LaurentSeries K) F).comp (HahnSeries.ofPowerSeries ℤ K))
          xF⁻¹ (c j) = ∑ k : Fin (m + 1),
            algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K (a k j)) *
              (xF⁻¹) ^ (m - k.1) := fun j ↦ by
        change evXinv (∑ k : Fin (m + 1), Polynomial.C (a k j) * Polynomial.X ^ (m - k.1)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [evXinv]
    change z = _
    rw [hz_sol, hmap, Finset.sum_mul]
    simp only [map_mul, map_pow, map_sum, φF, twistedChainRingToField_algebraMap, hev_c,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change xF ^ k.1 *
        (algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K (a k j)) *
          φF ⟨B2 j, ⟨2, hB2_mem j⟩⟩) * (xF ^ (m + 2))⁻¹ =
      algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K (a k j)) * (xF⁻¹) ^ (m - k.1) *
        (φF ⟨B2 j, ⟨2, hB2_mem j⟩⟩ * (xF ^ 2)⁻¹)
    have hexp : xF ^ k.1 * (xF ^ (m + 2))⁻¹ = (xF⁻¹) ^ (m - k.1) * (xF ^ 2)⁻¹ := by
      have hk : k.1 ≤ m := by omega
      have h1 : xF ^ (m + 2) = xF ^ k.1 * xF ^ (m - k.1) * xF ^ 2 := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le hk]
      rw [h1, mul_inv, mul_inv, inv_pow]
      have hk0 : xF ^ k.1 ≠ 0 := pow_ne_zero _ hxF_ne
      field_simp [hk0]
    calc xF ^ k.1 * (algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K (a k j)) *
            φF ⟨B2 j, ⟨2, hB2_mem j⟩⟩) * (xF ^ (m + 2))⁻¹
        = algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K (a k j)) *
          φF ⟨B2 j, ⟨2, hB2_mem j⟩⟩ * (xF ^ k.1 * (xF ^ (m + 2))⁻¹) := by ring
      _ = _ := by rw [hexp]; ring
  have hInfRes := isNoetherian_and_le_valuationSubring_of_fin_gen hPS_inf hxinv_inf vInf hinf_span
  exact ⟨hFinRes.1, hInfRes.1, hFinRes.2, hInfRes.2⟩

end AffineCharts

end AlgebraicGeometry
