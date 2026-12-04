/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.TwistedChain

/-!
# Formal Global Sections and Coordinate Ring of Twisted Plumbings

This module defines the `PowerSeries K`-module `twistedChainSectionSpace` of formal global
sections on a twisted `A_{e-1}`-smoothed chain of `g` elliptic curves (`u v = u₀(T) * T ^ e`),
its pullback from the untwisted `A_0`-chain via `substUnitPow` and `nodePullback`, special-fiber
restriction, `T`-division, free `K⟦T⟧`-basis lifting, and the integral domain coordinate ring
`twistedChainRing`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section TwistedChainField

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E) (O : Place K E)
variable {p q : Place K E} {up uq : E} (hup : p.ord up = 1) (huq : q.ord uq = 1)

omit [IsAlgClosed K] in
/-- Helper: `cNode c` embeds `PowerSeries K` into `nodeSubring K e` and maps to
`PowerSeries.map (algebraMap K (LaurentSeries K)) c` under both `twistedNodeToLeft` and
`twistedNodeToRight`. -/
private theorem exists_twistedNode_scalar {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (c : PowerSeries K) :
    ∃ h : nodeSubring K e,
      twistedNodeToLeft K he u₀ h = PowerSeries.map (algebraMap K (LaurentSeries K)) c ∧
      twistedNodeToRight K he u₀ h = PowerSeries.map (algebraMap K (LaurentSeries K)) c := by
  let cNode : nodeSubring K e :=
    ⟨PowerSeries.mk fun j ↦ PowerSeries.C (PowerSeries.coeff j c) * PowerSeries.X ^ j,
      fun a b hne ↦ by
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] at hne
        by_cases hab : a = b
        · subst hab; simp
        · exfalso; simp [hab] at hne⟩
  have hmap_eq : PowerSeries.map (algebraMap K (LaurentSeries K)) c =
      PowerSeries.map HahnSeries.C c := by
    ext j m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
  have hcL : nodeToLeft K he cNode = PowerSeries.map (algebraMap K (LaurentSeries K)) c := by
    ext j m
    rw [coeff_coeff_nodeToLeft, hmap_eq, PowerSeries.coeff_map]
    by_cases hm : m = 0
    · subst hm; simp [cNode, PowerSeries.coeff_C_mul, HahnSeries.C_apply]
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hm]
      split_ifs with hnn
      · simp only [cNode, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        have hne_j : ((e : ℤ) * m + (j : ℤ)).toNat ≠ j := by
          intro heq
          have hmul : (e : ℤ) * m = 0 := by omega
          exact hm ((mul_eq_zero.mp hmul).resolve_left (by omega))
        simp [hne_j]
      · rfl
  have hcR : nodeToRight K he cNode = PowerSeries.map (algebraMap K (LaurentSeries K)) c := by
    have hswap : nodeSwap K e cNode = cNode := by
      apply Subtype.ext; ext j i
      simp only [coeff_coeff_nodeSwap, cNode, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    change nodeToLeft K he (nodeSwap K e cNode) = _
    rw [hswap, hcL]
  refine ⟨cNode, hcL, ?_⟩
  change twistSeries u₀ (nodeToRight K he cNode) = _
  rw [hcR, hmap_eq, twistSeries_map_C]

omit [IsAlgClosed K] in
/-- Valuation bound for a finite `K`-linear combination of elements with order `≥ B`. -/
private theorem place_ord_sum_algebraMap_mul_ge (P : Place K E) {ι : Type*} (s : Finset ι)
    (c : ι → K) (f : ι → E) (B : ℤ)
    (hB : ∀ j ∈ s, f j ≠ 0 → B ≤ P.ord (f j))
    (hne : ∑ j ∈ s, algebraMap K E (c j) * f j ≠ 0) :
    B ≤ P.ord (∑ j ∈ s, algebraMap K E (c j) * f j) := by
  have hval : P.valuation (∑ j ∈ s, algebraMap K E (c j) * f j) ≤ WithZero.exp (-B) := by
    refine P.valuation.map_sum_le fun j hj ↦ ?_
    rw [map_mul]
    by_cases hc0 : c j = 0
    · simp [hc0]
    · by_cases hf0 : f j = 0
      · simp [hf0]
      · rw [P.isTrivialOn.eq_one _ hc0, one_mul, P.valuation_eq_exp_neg_ord hf0]
        exact WithZero.exp_le_exp.mpr (by linarith [hB j hj hf0])
  rw [P.valuation_eq_exp_neg_ord hne] at hval
  have := WithZero.exp_le_exp.mp hval
  omega

/-- The formal global section space `twistedChainSectionSpace e u₀ g m` inside `Fin g → E⟦T⟧`
for the twisted `A_{e-1}`-smoothed chain of `g` elliptic curves (`u v = u₀(T) * T ^ e`). -/
noncomputable def twistedChainSectionSpace {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    (g : ℕ) (m : ℕ) : Submodule (PowerSeries K) (Fin g → PowerSeries E) where
  carrier :=
    { s | (∀ (i : Fin g) (n : ℕ) (P : Place K E),
          PowerSeries.coeff n (s i) ≠ 0 →
            (P = O →
              -((ellipticPoleDegree K * m : ℕ) : ℤ) ≤ P.ord (PowerSeries.coeff n (s i))) ∧
            (P ≠ O → (i.1 = 0 ∨ P ≠ p) → (i.1 + 1 = g ∨ P ≠ q) →
              0 ≤ P.ord (PowerSeries.coeff n (s i)))) ∧
      (∀ (i : ℕ) (hi : i + 1 < g),
          ∃ h : nodeSubring K e,
            twistedNodeToLeft K he u₀ h =
              PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩) ∧
            twistedNodeToRight K he u₀ h =
              PowerSeries.map (placeLaurentHom hE p hup).toRingHom (s ⟨i + 1, hi⟩)) }
  zero_mem' := ⟨fun _ _ _ hne ↦ absurd (by simp) hne, fun _ _ ↦ ⟨0, by simp, by simp⟩⟩
  add_mem' := fun {a b} ha hb ↦ by
    refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Pi.add_apply, map_add] at hne ⊢
      have hord : ∀ (B : ℤ),
          (PowerSeries.coeff n (a i) ≠ 0 → B ≤ P.ord (PowerSeries.coeff n (a i))) →
          (PowerSeries.coeff n (b i) ≠ 0 → B ≤ P.ord (PowerSeries.coeff n (b i))) →
          B ≤ P.ord (PowerSeries.coeff n (a i) + PowerSeries.coeff n (b i)) := fun B hBa hBb ↦ by
        by_cases ha0 : PowerSeries.coeff n (a i) = 0
        · rw [ha0, zero_add] at hne ⊢; exact hBb hne
        · by_cases hb0 : PowerSeries.coeff n (b i) = 0
          · rw [hb0, add_zero] at hne ⊢; exact hBa hne
          · exact le_trans (le_min (hBa ha0) (hBb hb0)) (P.min_ord_le_ord_add hne)
      exact ⟨fun hPO ↦ hord _ (fun h ↦ (ha.1 i n P h).1 hPO) (fun h ↦ (hb.1 i n P h).1 hPO),
        fun hPO hp_ok hq_ok ↦ hord _
          (fun h ↦ (ha.1 i n P h).2 hPO hp_ok hq_ok)
          (fun h ↦ (hb.1 i n P h).2 hPO hp_ok hq_ok)⟩
    · obtain ⟨ha_h, haL, haR⟩ := ha.2 i hi
      obtain ⟨hb_h, hbL, hbR⟩ := hb.2 i hi
      exact ⟨ha_h + hb_h, by simp [map_add, haL, hbL], by simp [map_add, haR, hbR]⟩
  smul_mem' := fun c {a} ha ↦ by
    refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
    · have hcoeff : PowerSeries.coeff n ((c • a) i) =
          ∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
            algebraMap K E (PowerSeries.coeff jj.1 c) * PowerSeries.coeff jj.2 (a i) := by
        change PowerSeries.coeff n (PowerSeries.map (algebraMap K E) c * a i) = _
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun jj _ ↦ by rw [PowerSeries.coeff_map]
      rw [hcoeff] at hne ⊢
      exact ⟨fun hPO ↦ place_ord_sum_algebraMap_mul_ge P _ _ _ _
          (fun jj _ h ↦ (ha.1 i jj.2 P h).1 hPO) hne,
        fun hPO hp_ok hq_ok ↦ place_ord_sum_algebraMap_mul_ge P _ _ _ _
          (fun jj _ h ↦ (ha.1 i jj.2 P h).2 hPO hp_ok hq_ok) hne⟩
    · obtain ⟨h, hL, hR⟩ := ha.2 i hi
      obtain ⟨cNode, hcL, hcR⟩ := exists_twistedNode_scalar he u₀ c
      refine ⟨cNode * h, ?_, ?_⟩
      · rw [map_mul, hcL, hL]
        change PowerSeries.map (algebraMap K (LaurentSeries K)) c *
            PowerSeries.map (placeLaurentHom hE q huq).toRingHom (a ⟨i, by omega⟩) =
          PowerSeries.map (placeLaurentHom hE q huq).toRingHom
            (PowerSeries.map (algebraMap K E) c * a ⟨i, by omega⟩)
        rw [map_mul]
        congr 1; ext j; simp [PowerSeries.coeff_map]
      · rw [map_mul, hcR, hR]
        change PowerSeries.map (algebraMap K (LaurentSeries K)) c *
            PowerSeries.map (placeLaurentHom hE p hup).toRingHom (a ⟨i + 1, hi⟩) =
          PowerSeries.map (placeLaurentHom hE p hup).toRingHom
            (PowerSeries.map (algebraMap K E) c * a ⟨i + 1, hi⟩)
        rw [map_mul]
        congr 1; ext j; simp [PowerSeries.coeff_map]

/-- Membership characterization for `twistedChainSectionSpace`. -/
@[simp]
theorem mem_twistedChainSectionSpace_iff {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g m : ℕ} {s : Fin g → PowerSeries E} :
    s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m ↔
      (∀ (i : Fin g) (n : ℕ) (P : Place K E),
        PowerSeries.coeff n (s i) ≠ 0 →
          (P = O →
            -((ellipticPoleDegree K * m : ℕ) : ℤ) ≤ P.ord (PowerSeries.coeff n (s i))) ∧
          (P ≠ O → (i.1 = 0 ∨ P ≠ p) → (i.1 + 1 = g ∨ P ≠ q) →
            0 ≤ P.ord (PowerSeries.coeff n (s i)))) ∧
      (∀ (i : ℕ) (hi : i + 1 < g),
        ∃ h : nodeSubring K e,
          twistedNodeToLeft K he u₀ h =
            PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩) ∧
          twistedNodeToRight K he u₀ h =
            PowerSeries.map (placeLaurentHom hE p hup).toRingHom (s ⟨i + 1, hi⟩)) :=
  Iff.rfl

/-- Monotonicity of `twistedChainSectionSpace` in `m`. -/
theorem twistedChainSectionSpace_mono {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    twistedChainSectionSpace hE O hup huq he u₀ g m₁ ≤
      twistedChainSectionSpace hE O hup huq he u₀ g m₂ := by
  intro s hs
  refine ⟨fun i n P hne ↦ ⟨fun hPO ↦ ?_, (hs.1 i n P hne).2⟩, hs.2⟩
  have h1 := (hs.1 i n P hne).1 hPO
  have hmul : ellipticPoleDegree K * m₁ ≤ ellipticPoleDegree K * m₂ :=
    Nat.mul_le_mul_left _ hle
  omega

/-- Multiplication closure of `twistedChainSectionSpace`. -/
theorem mul_mem_twistedChainSectionSpace {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g m₁ m₂ : ℕ} {a b : Fin g → PowerSeries E}
    (ha : a ∈ twistedChainSectionSpace hE O hup huq he u₀ g m₁)
    (hb : b ∈ twistedChainSectionSpace hE O hup huq he u₀ g m₂) :
    a * b ∈ twistedChainSectionSpace hE O hup huq he u₀ g (m₁ + m₂) := by
  refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
  · change PowerSeries.coeff n (a i * b i) ≠ 0 at hne
    rw [Pi.mul_apply]
    rw [PowerSeries.coeff_mul] at hne ⊢
    have hval : ∀ (B₁ B₂ : ℤ),
        (∀ k, PowerSeries.coeff k (a i) ≠ 0 → B₁ ≤ P.ord (PowerSeries.coeff k (a i))) →
        (∀ k, PowerSeries.coeff k (b i) ≠ 0 → B₂ ≤ P.ord (PowerSeries.coeff k (b i))) →
        B₁ + B₂ ≤ P.ord (∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff jj.1 (a i) * PowerSeries.coeff jj.2 (b i)) := by
      intro B₁ B₂ hB₁ hB₂
      have hv : P.valuation (∑ jj ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff jj.1 (a i) * PowerSeries.coeff jj.2 (b i)) ≤
          WithZero.exp (-(B₁ + B₂)) := by
        refine P.valuation.map_sum_le fun jj _ ↦ ?_
        by_cases ha0 : PowerSeries.coeff jj.1 (a i) = 0
        · simp [ha0]
        · by_cases hb0 : PowerSeries.coeff jj.2 (b i) = 0
          · simp [hb0]
          · rw [map_mul, P.valuation_eq_exp_neg_ord ha0, P.valuation_eq_exp_neg_ord hb0,
              ← WithZero.exp_add]
            exact WithZero.exp_le_exp.mpr (by linarith [hB₁ jj.1 ha0, hB₂ jj.2 hb0])
      rw [P.valuation_eq_exp_neg_ord hne] at hv
      have := WithZero.exp_le_exp.mp hv; omega
    refine ⟨fun hPO ↦ ?_, fun hPO hp_ok hq_ok ↦ ?_⟩
    · have h := hval (-((ellipticPoleDegree K * m₁ : ℕ) : ℤ))
        (-((ellipticPoleDegree K * m₂ : ℕ) : ℤ))
        (fun k hk ↦ (ha.1 i k P hk).1 hPO) (fun k hk ↦ (hb.1 i k P hk).1 hPO)
      have heq : -((ellipticPoleDegree K * (m₁ + m₂) : ℕ) : ℤ) =
          -((ellipticPoleDegree K * m₁ : ℕ) : ℤ) +
          -((ellipticPoleDegree K * m₂ : ℕ) : ℤ) := by push_cast; ring
      rwa [heq]
    · simpa using hval 0 0
        (fun k hk ↦ (ha.1 i k P hk).2 hPO hp_ok hq_ok)
        (fun k hk ↦ (hb.1 i k P hk).2 hPO hp_ok hq_ok)
  · obtain ⟨h₁, h₁L, h₁R⟩ := ha.2 i hi
    obtain ⟨h₂, h₂L, h₂R⟩ := hb.2 i hi
    exact ⟨h₁ * h₂, by simp [map_mul, h₁L, h₂L], by simp [map_mul, h₁R, h₂R]⟩

/-- Pullback of an untwisted `A_0`-chain section (`e = 1`) along `π ↦ u₀(T) * T ^ e` lands in
`twistedChainSectionSpace e u₀ g m` with the same special fiber. -/
theorem pullback_mem_twistedChainSectionSpace {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g m : ℕ} {s : Fin g → PowerSeries E}
    (hs : s ∈ chainSectionSpace hE O hup huq le_rfl g m) :
    (fun i ↦ substUnitPow he u₀ (s i)) ∈ twistedChainSectionSpace hE O hup huq he u₀ g m := by
  refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only at hne ⊢
    rw [coeff_substUnitPow] at hne ⊢
    exact ⟨fun hPO ↦ place_ord_sum_algebraMap_mul_ge P _ _ _ _
        (fun k _ hk ↦ (hs.1 i k P hk).1 hPO) hne,
      fun hPO hp_ok hq_ok ↦ place_ord_sum_algebraMap_mul_ge P _ _ _ _
        (fun k _ hk ↦ (hs.1 i k P hk).2 hPO hp_ok hq_ok) hne⟩
  · obtain ⟨h, hL, hR⟩ := hs.2 i hi
    refine ⟨nodePullback he u₀ h, ?_, ?_⟩
    · rw [twistedNodeToLeft_nodePullback, hL, map_substUnitPow]
    · rw [twistedNodeToRight_nodePullback, hR, map_substUnitPow]

/-- Special-fiber restriction of a twisted chain section lies in `chainSpecialSpace g m`. -/
theorem constantCoeff_mem_chainSpecialSpace_of_twisted {e : ℕ} (he : 1 ≤ e)
    (u₀ : (PowerSeries K)ˣ) {g m : ℕ} {s : Fin g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m) :
    (fun i ↦ PowerSeries.constantCoeff (s i)) ∈ chainSpecialSpace hE O hup huq g m := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only
    by_cases h0 : PowerSeries.constantCoeff (s i) = 0
    · rw [h0]; exact Submodule.zero_mem _
    rw [mem_riemannRochSpace_iff_neg_le_ord h0]
    intro P
    have hcoeff0 : PowerSeries.coeff 0 (s i) ≠ 0 := by
      rwa [PowerSeries.coeff_zero_eq_constantCoeff]
    by_cases hPO : P = O
    · subst hPO
      simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using (hs.1 i 0 P hcoeff0).1 rfl
    · simp only [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hPO, mul_zero, neg_zero]
      by_cases hPp : P = p
      · rw [hPp]
        by_cases hi0 : i.1 = 0
        · by_cases hgp : i.1 + 1 = g
          · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
              (hs.1 i 0 p hcoeff0).2 (hPp ▸ hPO) (Or.inl hi0) (Or.inl hgp)
          · by_cases hpq' : p = q
            · obtain ⟨h, hL, _⟩ := hs.2 i.1 (by omega)
              have hidx : (⟨i.1, by omega⟩ : Fin g) = i := by ext; rfl
              rw [hidx] at hL
              have hord_q : 0 ≤ q.ord (PowerSeries.constantCoeff (s i)) :=
                le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE q huq h0 0 fun l hl ↦ by
                  have h2 := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff l) hL.symm
                  rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
                    PowerSeries.coeff_zero_eq_constantCoeff] at h2
                  exact h2.trans (twistedNodeToLeft_constantCoeff_neg he u₀ h hl)
              rwa [hpq']
            · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
                (hs.1 i 0 p hcoeff0).2 (hPp ▸ hPO) (Or.inl hi0) (Or.inr hpq')
        · obtain ⟨h, _, hR⟩ := hs.2 (i.1 - 1) (by omega)
          have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin g) = i := by ext; dsimp; omega
          rw [hidx] at hR
          refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE p hup h0 0 fun k hk ↦ ?_
          have h1 := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff k) hR.symm
          rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.coeff_zero_eq_constantCoeff] at h1
          exact h1.trans (twistedNodeToRight_constantCoeff_neg he u₀ h hk)
      · by_cases hPq : P = q
        · rw [hPq]
          by_cases hig : i.1 + 1 = g
          · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
              (hs.1 i 0 q hcoeff0).2 (hPq ▸ hPO) (Or.inr (hPq ▸ hPp)) (Or.inl hig)
          · obtain ⟨h, hL, _⟩ := hs.2 i.1 (by omega)
            have hidx : (⟨i.1, by omega⟩ : Fin g) = i := by ext; rfl
            rw [hidx] at hL
            refine le_ord_of_forall_coeff_placeLaurentHom_eq_zero hE q huq h0 0 fun k hk ↦ ?_
            have h1 := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff k) hL.symm
            rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
              PowerSeries.coeff_zero_eq_constantCoeff] at h1
            exact h1.trans (twistedNodeToLeft_constantCoeff_neg he u₀ h hk)
        · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using
            (hs.1 i 0 P hcoeff0).2 hPO (Or.inr hPp) (Or.inr hPq)
  · obtain ⟨h, hL, hR⟩ := hs.2 i hi
    have hL0 := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff 0) hL
    have hR0 := congrArg (fun f ↦ (PowerSeries.coeff 0 f).coeff 0) hR
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_zero_eq_constantCoeff] at hL0 hR0
    dsimp only
    change ((placeLaurentHom hE q huq).toRingHom
        (PowerSeries.constantCoeff (s ⟨i, by omega⟩))).coeff 0 =
      ((placeLaurentHom hE p hup).toRingHom
        (PowerSeries.constantCoeff (s ⟨i + 1, hi⟩))).coeff 0
    rw [← hL0, ← hR0]
    exact twistedNodeToLeft_constantCoeff_eq_twistedNodeToRight he u₀ h

/-- Dividing a twisted chain section with vanishing constant term by `T`. -/
theorem exists_shift_of_constantCoeff_eq_zero_twisted {e : ℕ} (he : 1 ≤ e)
    (u₀ : (PowerSeries K)ˣ) {g m : ℕ} {s : Fin g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m)
    (hs0 : ∀ i : Fin g, PowerSeries.constantCoeff (s i) = 0) :
    ∃ s' ∈ twistedChainSectionSpace hE O hup huq he u₀ g m,
      s = (PowerSeries.X : PowerSeries K) • s' := by
  let s' : Fin g → PowerSeries E := fun i ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (s i)
  have hcoeff_X_mul : ∀ {R : Type u} [CommRing R] (n : ℕ) (f : PowerSeries R),
      PowerSeries.coeff n (PowerSeries.X * f) =
        match n with | 0 => 0 | k + 1 => PowerSeries.coeff k f := by
    intro R _ n f
    rw [← pow_one (PowerSeries.X : PowerSeries R), PowerSeries.coeff_X_pow_mul']
    cases n <;> simp
  have hseq : s = (PowerSeries.X : PowerSeries K) • s' := by
    ext i n
    change PowerSeries.coeff n (s i) =
      PowerSeries.coeff n (PowerSeries.map (algebraMap K E) PowerSeries.X * s' i)
    rw [PowerSeries.map_X, hcoeff_X_mul]
    cases n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hs0 i
    | succ k => simp [s']
  refine ⟨s', ⟨fun i n P hne ↦ ?_, fun i hi ↦ ?_⟩, hseq⟩
  · simp only [s', PowerSeries.coeff_mk] at hne ⊢
    exact hs.1 i (n + 1) P hne
  · obtain ⟨h, hL, hR⟩ := hs.2 i hi
    let h' : nodeSubring K e :=
      ⟨PowerSeries.mk fun b ↦ PowerSeries.mk fun a ↦
          PowerSeries.coeff (a + 1) (PowerSeries.coeff (b + 1) h.1),
        fun a b hne ↦ by
          simp only [PowerSeries.coeff_mk] at hne
          have hd := h.2 (a + 1) (b + 1) hne
          have hdiff : ((a + 1 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by omega
          rwa [hdiff] at hd⟩
    have hX_map_L : PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩) =
        PowerSeries.map HahnSeries.C PowerSeries.X *
          PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s' ⟨i, by omega⟩) := by
      have h1 := congrFun hseq ⟨i, by omega⟩
      change s ⟨i, by omega⟩ = PowerSeries.map (algebraMap K E) PowerSeries.X *
        s' ⟨i, by omega⟩ at h1
      rw [h1, map_mul, PowerSeries.map_X, PowerSeries.map_X, PowerSeries.map_X]
    have hX_map_R : PowerSeries.map (placeLaurentHom hE p hup).toRingHom (s ⟨i + 1, hi⟩) =
        PowerSeries.map HahnSeries.C PowerSeries.X *
          PowerSeries.map (placeLaurentHom hE p hup).toRingHom (s' ⟨i + 1, hi⟩) := by
      have h1 := congrFun hseq ⟨i + 1, hi⟩
      change s ⟨i + 1, hi⟩ = PowerSeries.map (algebraMap K E) PowerSeries.X *
        s' ⟨i + 1, hi⟩ at h1
      rw [h1, map_mul, PowerSeries.map_X, PowerSeries.map_X, PowerSeries.map_X]
    have h0L : PowerSeries.constantCoeff (nodeToLeft K he h) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      change PowerSeries.coeff 0 (twistedNodeToLeft K he u₀ h) = 0
      rw [hL, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hs0, map_zero]
    have h0R : PowerSeries.constantCoeff (nodeToRight K he h) = 0 := by
      have htw : PowerSeries.constantCoeff (twistSeries u₀ (nodeToRight K he h)) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        change PowerSeries.coeff 0 (twistedNodeToRight K he u₀ h) = 0
        rw [hR, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hs0, map_zero]
      ext m
      have hm := congrArg (fun f : LaurentSeries K ↦ f.coeff m) htw
      rw [twistSeries_constantCoeff_coeff, HahnSeries.coeff_zero] at hm
      have hu : PowerSeries.constantCoeff
          (((u₀⁻¹ ^ m : (PowerSeries K)ˣ) : PowerSeries K)) ≠ 0 :=
        (PowerSeries.isUnit_iff_constantCoeff.mp (u₀⁻¹ ^ m).isUnit).ne_zero
      exact (mul_eq_zero.mp hm).resolve_left hu
    have hh_zero_b : ∀ a : ℕ, PowerSeries.coeff a (PowerSeries.coeff 0 h.1) = 0 := by
      intro a
      by_cases hdvd : (e : ℤ) ∣ (a : ℤ)
      · obtain ⟨m, hm⟩ := hdvd
        have h1 := congrArg (fun f : LaurentSeries K ↦ f.coeff m) h0L
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_nodeToLeft,
          HahnSeries.coeff_zero] at h1
        have hnn : 0 ≤ (e : ℤ) * m + ((0 : ℕ) : ℤ) := by omega
        have htoNat : ((e : ℤ) * m + ((0 : ℕ) : ℤ)).toNat = a := by omega
        simp only [hnn, ↓reduceIte, htoNat] at h1
        exact h1
      · by_contra hne
        exact hdvd (by simpa using h.2 a 0 hne)
    have hh_zero_a : ∀ b : ℕ, PowerSeries.coeff 0 (PowerSeries.coeff b h.1) = 0 := by
      intro b
      by_cases hdvd : (e : ℤ) ∣ -(b : ℤ)
      · obtain ⟨m, hm⟩ := hdvd
        have h1 := congrArg (fun f : LaurentSeries K ↦ f.coeff (-m)) h0R
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_coeff_nodeToRight,
          HahnSeries.coeff_zero] at h1
        have hem : (e : ℤ) * (-m) = (b : ℤ) := by linarith
        have hnn : 0 ≤ (e : ℤ) * (-m) + ((0 : ℕ) : ℤ) := by omega
        have htoNat : ((e : ℤ) * (-m) + ((0 : ℕ) : ℤ)).toNat = b := by omega
        simp only [hnn, ↓reduceIte, htoNat] at h1
        exact h1
      · by_contra hne
        exact hdvd (by simpa using h.2 0 b hne)
    have hL_mul : nodeToLeft K he h =
        PowerSeries.map HahnSeries.C PowerSeries.X * nodeToLeft K he h' := by
      ext n m
      rw [PowerSeries.map_X, hcoeff_X_mul, coeff_coeff_nodeToLeft]
      cases n with
      | zero =>
        split_ifs with hnn
        · exact hh_zero_b _
        · rfl
      | succ k =>
        rw [coeff_coeff_nodeToLeft]
        simp only [Nat.cast_add, Nat.cast_one]
        by_cases h1 : 0 ≤ (e : ℤ) * m + (k : ℤ)
        · have h2 : 0 ≤ (e : ℤ) * m + ((k : ℤ) + 1) := by omega
          have htoNat : ((e : ℤ) * m + ((k : ℤ) + 1)).toNat =
              ((e : ℤ) * m + (k : ℤ)).toNat + 1 := by omega
          simp only [h1, h2, ↓reduceIte, htoNat, h', PowerSeries.coeff_mk]
        · by_cases h2 : 0 ≤ (e : ℤ) * m + ((k : ℤ) + 1)
          · have htoNat : ((e : ℤ) * m + ((k : ℤ) + 1)).toNat = 0 := by omega
            simp only [h1, h2, ↓reduceIte, htoNat]
            exact hh_zero_a (k + 1)
          · simp only [h1, h2, ↓reduceIte]
    have hR_mul : nodeToRight K he h =
        PowerSeries.map HahnSeries.C PowerSeries.X * nodeToRight K he h' := by
      ext n m
      rw [PowerSeries.map_X, hcoeff_X_mul, coeff_coeff_nodeToRight]
      cases n with
      | zero =>
        split_ifs with hnn
        · exact hh_zero_a _
        · rfl
      | succ k =>
        rw [coeff_coeff_nodeToRight]
        simp only [Nat.cast_add, Nat.cast_one]
        by_cases h1 : 0 ≤ (e : ℤ) * m + (k : ℤ)
        · have h2 : 0 ≤ (e : ℤ) * m + ((k : ℤ) + 1) := by omega
          have htoNat : ((e : ℤ) * m + ((k : ℤ) + 1)).toNat =
              ((e : ℤ) * m + (k : ℤ)).toNat + 1 := by omega
          simp only [h1, h2, ↓reduceIte, htoNat, h', PowerSeries.coeff_mk]
        · by_cases h2 : 0 ≤ (e : ℤ) * m + ((k : ℤ) + 1)
          · have htoNat : ((e : ℤ) * m + ((k : ℤ) + 1)).toNat = 0 := by omega
            simp only [h1, h2, ↓reduceIte, htoNat]
            exact hh_zero_b (k + 1)
          · simp only [h1, h2, ↓reduceIte]
    have hX_ne : (PowerSeries.X : PowerSeries (LaurentSeries K)) ≠ 0 := PowerSeries.X_ne_zero
    refine ⟨h', ?_, ?_⟩
    · apply mul_left_cancel₀ hX_ne
      rw [← PowerSeries.map_X (f := HahnSeries.C)]
      change PowerSeries.map HahnSeries.C PowerSeries.X * nodeToLeft K he h' = _
      rw [← hL_mul, ← hX_map_L]
      exact hL
    · apply mul_left_cancel₀ hX_ne
      rw [← PowerSeries.map_X (f := HahnSeries.C)]
      change PowerSeries.map HahnSeries.C PowerSeries.X *
          twistSeries u₀ (nodeToRight K he h') = _
      rw [← twistSeries_map_C u₀ PowerSeries.X, ← map_mul, twistSeries_map_C, ← hR_mul, ← hX_map_R]
      exact hR

/-- Free `K⟦T⟧`-basis lifting for `twistedChainSectionSpace e u₀ g m`. -/
theorem existsUnique_coords_of_basis_lift_twisted {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g m N : ℕ}
    (b : Module.Basis (Fin N) K (chainSpecialSpace hE O hup huq g m))
    {B : Fin N → Fin g → PowerSeries E}
    (hB_mem : ∀ j : Fin N, B j ∈ twistedChainSectionSpace hE O hup huq he u₀ g m)
    (hB_const : ∀ (j : Fin N) (i : Fin g), PowerSeries.constantCoeff (B j i) = (b j).1 i)
    {s : Fin g → PowerSeries E}
    (hs : s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m) :
    ∃! c : Fin N → PowerSeries K, s = ∑ j : Fin N, c j • B j := by
  have hstep : ∀ (t : Fin g → PowerSeries E),
      t ∈ twistedChainSectionSpace hE O hup huq he u₀ g m →
      ∃ (a : Fin N → K) (t' : Fin g → PowerSeries E),
        t' ∈ twistedChainSectionSpace hE O hup huq he u₀ g m ∧
        t = (∑ j : Fin N, PowerSeries.C (a j) • B j) + (PowerSeries.X : PowerSeries K) • t' := by
    intro t ht
    let t0 : chainSpecialSpace hE O hup huq g m :=
      ⟨fun i ↦ PowerSeries.constantCoeff (t i),
        constantCoeff_mem_chainSpecialSpace_of_twisted hE O hup huq he u₀ ht⟩
    let a : Fin N → K := fun j ↦ b.repr t0 j
    let diff : Fin g → PowerSeries E := t - ∑ j : Fin N, PowerSeries.C (a j) • B j
    have hdiff_mem : diff ∈ twistedChainSectionSpace hE O hup huq he u₀ g m :=
      Submodule.sub_mem _ ht (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hB_mem j))
    have hdiff0 : ∀ i : Fin g, PowerSeries.constantCoeff (diff i) = 0 := by
      intro i
      have hrepr : ∑ j : Fin N, a j • (b j).1 i = t0.1 i := by
        have hsum := congrFun (congrArg Subtype.val (b.sum_repr t0)) i
        simpa only [a, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply]
          using hsum
      have hci : PowerSeries.constantCoeff ((∑ j : Fin N, PowerSeries.C (a j) • B j) i) =
          t0.1 i := by
        rw [Finset.sum_apply, map_sum, ← hrepr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change PowerSeries.constantCoeff
            (PowerSeries.map (algebraMap K E) (PowerSeries.C (a j)) * B j i) =
          a j • (b j).1 i
        rw [PowerSeries.map_C, map_mul, PowerSeries.constantCoeff_C, hB_const j i, Algebra.smul_def]
      change PowerSeries.constantCoeff (t i - (∑ j : Fin N, PowerSeries.C (a j) • B j) i) = 0
      rw [map_sub, hci, sub_self]
    obtain ⟨t', ht', heq⟩ :=
      exists_shift_of_constantCoeff_eq_zero_twisted hE O hup huq he u₀ hdiff_mem hdiff0
    exact ⟨a, t', ht', by rw [show t = (∑ j, PowerSeries.C (a j) • B j) + diff by simp [diff],
      heq]⟩
  let iter : ℕ → { t : Fin g → PowerSeries E //
      t ∈ twistedChainSectionSpace hE O hup huq he u₀ g m } :=
    Nat.rec ⟨s, hs⟩ fun _ cur ↦
      let h := hstep cur.1 cur.2
      let h2 := Classical.choose_spec h
      ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩
  let aSeq : ℕ → Fin N → K := fun k ↦ Classical.choose (hstep (iter k).1 (iter k).2)
  have hiter_eq : ∀ k : ℕ, (iter k).1 =
      (∑ j : Fin N, PowerSeries.C (aSeq k j) • B j) +
      (PowerSeries.X : PowerSeries K) • (iter (k + 1)).1 := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (hstep (iter k).1 (iter k).2))).2
  let c : Fin N → PowerSeries K := fun j ↦ PowerSeries.mk fun k ↦ aSeq k j
  have hceval : s = ∑ j : Fin N, c j • B j := by
    have htelesc : ∀ (M : ℕ) (i : Fin g),
        (iter 0).1 i =
          (∑ j : Fin N,
            (∑ k ∈ Finset.range M, PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) • B j) i +
          (PowerSeries.X : PowerSeries E) ^ M * (iter M).1 i := by
      intro M i
      induction M with
      | zero => simp
      | succ M ih =>
        rw [ih]
        have hM := congrFun (hiter_eq M) i
        change (iter M).1 i = (∑ j : Fin N, PowerSeries.C (aSeq M j) • B j) i +
          PowerSeries.map (algebraMap K E) PowerSeries.X * (iter (M + 1)).1 i at hM
        rw [PowerSeries.map_X] at hM
        rw [hM, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
        have hdist : ∀ j : Fin N,
            ((∑ k ∈ Finset.range (M + 1),
                PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) • B j) i =
              ((∑ k ∈ Finset.range M,
                PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) • B j) i +
              (PowerSeries.X : PowerSeries E) ^ M * (PowerSeries.C (aSeq M j) • B j) i := by
          intro j
          rw [Finset.sum_range_succ, add_smul, Pi.add_apply]
          congr 1
          change PowerSeries.map (algebraMap K E)
              (PowerSeries.C (aSeq M j) * PowerSeries.X ^ M) * B j i =
            PowerSeries.X ^ M * (PowerSeries.map (algebraMap K E) (PowerSeries.C (aSeq M j)) *
              B j i)
          rw [map_mul, map_pow, PowerSeries.map_X]; ring
        rw [Finset.sum_congr rfl fun j _ ↦ hdist j, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    ext i n
    have htel := congrArg (PowerSeries.coeff n) (htelesc (n + 1) i)
    have hrem : PowerSeries.coeff n
        ((PowerSeries.X : PowerSeries E) ^ (n + 1) * (iter (n + 1)).1 i) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']; simp
    change PowerSeries.coeff n ((iter 0).1 i) = PowerSeries.coeff n ((∑ j, c j • B j) i)
    rw [htel, map_add, hrem, add_zero, Finset.sum_apply, Finset.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change PowerSeries.coeff n
        (PowerSeries.map (algebraMap K E)
          (∑ k ∈ Finset.range (n + 1), PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) * B j i) =
      PowerSeries.coeff n (PowerSeries.map (algebraMap K E) (c j) * B j i)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun jj hjj ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
    congr 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    congr 1
    rw [map_sum]
    simp only [c, PowerSeries.coeff_mk]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.coeff jj.1 (PowerSeries.C (aSeq k j) * PowerSeries.X ^ k) =
          if k = jj.1 then aSeq k j else 0 := fun k _ ↦ by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h1 : jj.1 = k
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Finset.mem_range.mpr (by omega : jj.1 < n + 1)]
  refine ⟨c, hceval, fun c' hc' ↦ ?_⟩
  let d : Fin N → PowerSeries K := fun j ↦ c' j - c j
  have hd_sum : ∑ j : Fin N, d j • B j = 0 := by
    simp only [d, sub_smul, Finset.sum_sub_distrib, ← hc', ← hceval, sub_self]
  have hd_coeff : ∀ (n : ℕ) (j : Fin N), PowerSeries.coeff n (d j) = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hlin : ∑ j : Fin N, PowerSeries.coeff n (d j) • b j = 0 := by
        apply Subtype.ext; ext i
        have hi0 := congrArg (PowerSeries.coeff n) (congrFun hd_sum i)
        rw [Pi.zero_apply, map_zero, Finset.sum_apply, map_sum] at hi0
        rw [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply, ← hi0]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change PowerSeries.coeff n (d j) • (b j).1 i =
          PowerSeries.coeff n (PowerSeries.map (algebraMap K E) (d j) * B j i)
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
        · rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hB_const j i,
            Algebra.smul_def]
        · intro jj hjj hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
          have hlt : jj.1 < n := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [PowerSeries.coeff_map, ih jj.1 hlt j, map_zero, zero_mul]
        · intro hnot; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n)) hnot
      exact Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun j ↦ PowerSeries.coeff n (d j)) hlin
  funext j
  apply sub_eq_zero.mp
  ext n
  exact hd_coeff n j

/-- The formal twisted coordinate ring `twistedChainRing e u₀ g ⊂ Fin g → PowerSeries E`. -/
noncomputable def twistedChainRing {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (g : ℕ) :
    Subalgebra (PowerSeries K) (Fin g → PowerSeries E) where
  carrier := { s | ∃ m : ℕ, s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m }
  mul_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦
    ⟨m₁ + m₂, mul_mem_twistedChainSectionSpace hE O hup huq he u₀ h₁ h₂⟩
  one_mem' := ⟨0, by
    refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ⟨1, by simp, by simp⟩⟩
    change PowerSeries.coeff n (1 : PowerSeries E) ≠ 0 at hne
    rw [PowerSeries.coeff_one] at hne
    have hn0 : n = 0 := by by_contra h; simp [h] at hne
    subst hn0; simp [PowerSeries.coeff_one]⟩
  add_mem' := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦
    ⟨max m₁ m₂, Submodule.add_mem _
      (twistedChainSectionSpace_mono hE O hup huq he u₀ (le_max_left m₁ m₂) h₁)
      (twistedChainSectionSpace_mono hE O hup huq he u₀ (le_max_right m₁ m₂) h₂)⟩
  zero_mem' := ⟨0, Submodule.zero_mem _⟩
  algebraMap_mem' := fun c ↦ ⟨0, by
    have h1 : (1 : Fin g → PowerSeries E) ∈ twistedChainSectionSpace hE O hup huq he u₀ g 0 := by
      refine ⟨fun i n P hne ↦ ?_, fun i hi ↦ ⟨1, by simp, by simp⟩⟩
      change PowerSeries.coeff n (1 : PowerSeries E) ≠ 0 at hne
      rw [PowerSeries.coeff_one] at hne
      have hn0 : n = 0 := by by_contra h; simp [h] at hne
      subst hn0; simp [PowerSeries.coeff_one]
    simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ c h1⟩

/-- Membership characterization for `twistedChainRing`. -/
@[simp]
theorem mem_twistedChainRing_iff {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) {g : ℕ}
    {s : Fin g → PowerSeries E} :
    s ∈ twistedChainRing hE O hup huq he u₀ g ↔
      ∃ m : ℕ, s ∈ twistedChainSectionSpace hE O hup huq he u₀ g m :=
  Iff.rfl

/-- Component-zero propagation across twisted nodes. -/
theorem twistedChainRing_eq_zero_of_component_eq_zero {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} {s : Fin g → PowerSeries E} (hs : s ∈ twistedChainRing hE O hup huq he u₀ g)
    {i₀ : Fin g} (hi₀ : s i₀ = 0) : s = 0 := by
  obtain ⟨m, hm⟩ := hs
  have hstep_right : ∀ (i : ℕ) (hi : i + 1 < g),
      s ⟨i, by omega⟩ = 0 → s ⟨i + 1, hi⟩ = 0 := by
    intro i hi hzi
    obtain ⟨h, hL, hR⟩ := hm.2 i hi
    rw [hzi, map_zero] at hL
    have hh0 : h = 0 := injective_twistedNodeToLeft he u₀ (hL.trans (map_zero _).symm)
    rw [hh0, map_zero] at hR
    ext n
    have hn := congrArg (PowerSeries.coeff n) hR.symm
    rw [PowerSeries.coeff_map, map_zero] at hn
    exact (placeLaurentHom hE p hup).injective (by simpa using hn)
  have hstep_left : ∀ (i : ℕ) (hi : i + 1 < g),
      s ⟨i + 1, hi⟩ = 0 → s ⟨i, by omega⟩ = 0 := by
    intro i hi hzi
    obtain ⟨h, hL, hR⟩ := hm.2 i hi
    rw [hzi, map_zero] at hR
    have hh0 : h = 0 := injective_twistedNodeToRight he u₀ (hR.trans (map_zero _).symm)
    rw [hh0, map_zero] at hL
    ext n
    have hn := congrArg (PowerSeries.coeff n) hL.symm
    rw [PowerSeries.coeff_map, map_zero] at hn
    exact (placeLaurentHom hE q huq).injective (by simpa using hn)
  have hup_all : ∀ k : ℕ, ∀ hk : i₀.1 + k < g, s ⟨i₀.1 + k, hk⟩ = 0 := by
    intro k; induction k with
    | zero => intro _; simpa using hi₀
    | succ k ih => intro hk; exact hstep_right (i₀.1 + k) hk (ih (by omega))
  have hdown_all : ∀ k : ℕ, ∀ hk : k ≤ i₀.1, s ⟨i₀.1 - k, by omega⟩ = 0 := by
    intro k; induction k with
    | zero => intro _; simpa using hi₀
    | succ k ih =>
      intro hk
      have hidx : (⟨i₀.1 - (k + 1) + 1, by omega⟩ : Fin g) = ⟨i₀.1 - k, by omega⟩ := by
        ext; dsimp; omega
      have hprev := ih (by omega); rw [← hidx] at hprev
      exact hstep_left (i₀.1 - (k + 1)) (by omega) hprev
  funext i; change s i = 0
  by_cases hle : i₀.1 ≤ i.1
  · have h1 := hup_all (i.1 - i₀.1) (by omega)
    have hidx : (⟨i₀.1 + (i.1 - i₀.1), by omega⟩ : Fin g) = i := by ext; dsimp; omega
    rwa [hidx] at h1
  · have h1 := hdown_all (i₀.1 - i.1) (by omega)
    have hidx : (⟨i₀.1 - (i₀.1 - i.1), by omega⟩ : Fin g) = i := by ext; dsimp; omega
    rwa [hidx] at h1

/-- `twistedChainRing e u₀ g` is an integral domain whenever `NeZero g`. -/
instance instIsDomainTwistedChainRing {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ)
    {g : ℕ} [NeZero g] : IsDomain (twistedChainRing hE O hup huq he u₀ g) := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have _ : Nontrivial (twistedChainRing hE O hup huq he u₀ g) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) ⟨0, hg⟩)⟩⟩
  have _ : NoZeroDivisors (twistedChainRing hE O hup huq he u₀ g) := ⟨fun {a b} hab ↦ by
    have h0 : a.1 ⟨0, hg⟩ * b.1 ⟨0, hg⟩ = 0 := congrFun (congrArg Subtype.val hab) ⟨0, hg⟩
    rcases mul_eq_zero.mp h0 with ha0 | hb0
    · exact Or.inl (Subtype.ext (twistedChainRing_eq_zero_of_component_eq_zero
        hE O hup huq he u₀ a.2 ha0))
    · exact Or.inr (Subtype.ext (twistedChainRing_eq_zero_of_component_eq_zero
        hE O hup huq he u₀ b.2 hb0))⟩
  exact NoZeroDivisors.to_isDomain _


end TwistedChainField

end AlgebraicGeometry
