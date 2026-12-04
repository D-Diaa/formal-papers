module

public import PaperLib.FieldTheory.FunctionField.GarciaStichtenoth.Defs

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Splitting Places and Evaluation Homomorphisms of the Second Garcia–Stichtenoth Tower

This module constructs the explicit set `gsPoints E Q m` of `(Q - 1) * Q ^ (m + 1)` rational tuples
and the injective assignment `IsGSTower.gsPlace` of degree-`1` splitting places lying above the
splitting locus `gsOmega E Q` of the second Garcia–Stichtenoth tower, together with the residue
evaluation homomorphisms `IsGSTower.gsEval`.

## Main definitions

* `PaperLib.FieldTheory.gsPoints`: the finite set of `(Q - 1) * Q ^ (m + 1)` rational tuples.
* `PaperLib.FieldTheory.IsGSTower.gsPlace`: the unique degree-`1` place attached to a rational
  tuple in `gsPoints E Q m`.
* `PaperLib.FieldTheory.IsGSTower.gsEval`: residue evaluation at `gsPlace h α`.

## Main results

* `PaperLib.FieldTheory.card_gsPoints`: `|gsPoints E Q m| = (Q - 1) * Q ^ (m + 1)`.
* `PaperLib.FieldTheory.IsGSTower.gsPlace_injective`: distinct tuples yield distinct degree-`1`
  places disjoint from `inftyPlace`.
* `PaperLib.FieldTheory.IsGSTower.gsEval_coord`: `gsEval h hQ hcard hα (x i) = α i`.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 7.4.
-/

public section

open Polynomial TauCeti
open scoped IntermediateField BigOperators

namespace PaperLib.FieldTheory

/-! ### 4. Rational Tuples `gsPoints` and Splitting Places `gsPlace` -/

section SplittingPlaces

/-- The finite set `S_m` of rational tuples `α : Fin (m + 1) → E` satisfying `α 0 ∈ gsOmega E Q`
and `α_{i + 1} ^ Q + α_{i + 1} = gsStepRHS Q (α_i)` for all `i : Fin m`. -/
def gsPoints (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q m : ℕ) :
    Finset (Fin (m + 1) → E) :=
  Finset.univ.filter fun α =>
    α 0 ∈ gsOmega E Q ∧ ∀ i : Fin m, α i.succ ^ Q + α i.succ = gsStepRHS Q (α i.castSucc)

theorem mem_gsPoints_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q m : ℕ}
    {α : Fin (m + 1) → E} :
    α ∈ gsPoints E Q m ↔
      α 0 ∈ gsOmega E Q ∧ ∀ i : Fin m, α i.succ ^ Q + α i.succ = gsStepRHS Q (α i.castSucc) := by
  simp [gsPoints]

/-- Every coordinate of a tuple `α ∈ gsPoints E Q m` lies in `gsOmega E Q`. -/
theorem coord_mem_gsOmega_of_mem_gsPoints {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) :
    ∀ i : Fin (m + 1), α i ∈ gsOmega E Q := by
  rw [mem_gsPoints_iff] at hα
  intro ⟨k, hk⟩
  induction k with
  | zero => exact hα.1
  | succ k ih =>
    have hprev := ih (by omega)
    have hfib : α ⟨k + 1, hk⟩ ∈ gsFiber E Q (α ⟨k, by omega⟩) := by
      rw [mem_gsFiber_iff]
      exact hα.2 ⟨k, by omega⟩
    exact gsFiber_subset_gsOmega hQ hcard hprev hfib

/-- The number of rational tuples is `|gsPoints E Q m| = (Q - 1) * Q ^ (m + 1)`. -/
theorem card_gsPoints {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) :
    ∀ m : ℕ, (gsPoints E Q m).card = (Q - 1) * Q ^ (m + 1)
  | 0 => by
    let e : (Fin 1 → E) ≃ E := Equiv.funUnique (Fin 1) E
    have himg : (gsPoints E Q 0).map e.toEmbedding = gsOmega E Q := by
      ext a
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, mem_gsPoints_iff]
      constructor
      · rintro ⟨α, ⟨h0, _⟩, rfl⟩
        exact h0
      · intro ha
        exact ⟨fun _ => a, ⟨ha, fun i => Fin.elim0 i⟩, rfl⟩
    rw [← Finset.card_map e.toEmbedding, himg, card_gsOmega hQ hcard, pow_one, mul_comm]
  | m + 1 => by
    have hprev := card_gsPoints hQ hcard m
    -- Decompose `gsPoints E Q (m + 1)` as fibered over `gsPoints E Q m` via `Fin.init`.
    have hsum : (gsPoints E Q (m + 1)).card =
        ∑ β ∈ gsPoints E Q m, (gsFiber E Q (β (Fin.last m))).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun α : Fin (m + 2) → E => fun j : Fin (m + 1) => α j.castSucc)
        (t := gsPoints E Q m) (fun α hα => by
          rw [Finset.mem_coe, mem_gsPoints_iff] at hα ⊢
          exact ⟨hα.1, fun i => hα.2 i.castSucc⟩)]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hcard_eq : (Finset.filter
          (fun α : Fin (m + 2) → E => (fun j : Fin (m + 1) => α j.castSucc) = β)
          (gsPoints E Q (m + 1))).card = (gsFiber E Q (β (Fin.last m))).card := by
        refine Finset.card_bij (fun α _ => α (Fin.last (m + 1))) ?_ ?_ ?_
        · intro α hα
          simp only [Finset.mem_filter, mem_gsPoints_iff] at hα
          rw [mem_gsFiber_iff]
          have hlast := hα.1.2 (Fin.last m)
          have hβlast : α (Fin.last m).castSucc = β (Fin.last m) := congrFun hα.2 (Fin.last m)
          rwa [hβlast] at hlast
        · intro α₁ h₁ α₂ h₂ hlast
          simp only [Finset.mem_filter] at h₁ h₂
          ext i
          by_cases hi : i.val < m + 1
          · exact (congrFun h₁.2 ⟨i.val, hi⟩).trans (congrFun h₂.2 ⟨i.val, hi⟩).symm
          · have : i = Fin.last (m + 1) := by ext; simp; omega
            rwa [this]
        · intro c hc
          rw [mem_gsFiber_iff] at hc
          let snocβ : Fin (m + 2) → E := Fin.snoc (α := fun _ => E) β c
          refine ⟨snocβ, ?_, by simp [snocβ]⟩
          simp only [Finset.mem_filter, mem_gsPoints_iff]
          rw [mem_gsPoints_iff] at hβ
          refine ⟨⟨by simpa [snocβ, Fin.snoc] using hβ.1, fun i => ?_⟩, ?_⟩
          · by_cases hi : i.val < m
            · have h1 : snocβ i.castSucc = β ⟨i.val, by omega⟩ := by
                simp [snocβ]
              have h2 : snocβ i.succ = β ⟨i.val + 1, by omega⟩ := by
                simp only [snocβ, Fin.snoc, Fin.val_succ, show i.val + 1 < m + 1 by omega,
                  ↓reduceDIte, cast_eq]
                rfl
              rw [h1, h2]
              exact hβ.2 ⟨i.val, hi⟩
            · have heq_m : i.val = m := by omega
              have h1 : snocβ i.castSucc = β (Fin.last m) := by
                simp only [snocβ, Fin.snoc, Fin.val_castSucc, heq_m, Nat.lt_succ_self, ↓reduceDIte,
                  cast_eq]
                congr 1; ext; simp [heq_m]
              have h2 : snocβ i.succ = c := by
                have : i.succ = Fin.last (m + 1) := by ext; simp [heq_m]
                rw [this]
                simp [snocβ]
              rw [h1, h2]
              exact hc
          · ext j
            simp [snocβ]
      exact hcard_eq
    rw [hsum, Finset.sum_congr rfl fun β hβ =>
        card_gsFiber hQ hcard (coord_mem_gsOmega_of_mem_gsPoints hQ hcard hβ (Fin.last m)),
      Finset.sum_const, smul_eq_mul, hprev, pow_succ]
    ring

/-- Helper lifting `valuation < 1` from an opaque intermediate field `K₀` to `K` without unfolding
`K₀` during `isDefEq`. -/
private theorem gsPlace_val_lift {E K : Type*} [Field E] [Field K] [Algebra E K]
    (K₀ : IntermediateField E K) [Algebra.IsIntegral K₀ K]
    (P' : Place E K) (P₀ : Place E K₀) (hres : P'.restrict E K₀ = P₀)
    (z : K₀) (c : E) (hz : P₀.valuation (z - algebraMap E K₀ c) < 1) :
    P'.valuation ((z : K) - algebraMap E K c) < 1 := by
  have hcast : (z : K) - algebraMap E K c = algebraMap K₀ K (z - algebraMap E K₀ c) := rfl
  rw [hcast, Place.valuation_algebraMap_restrict (k := E) (F := K₀) (P' := P'), hres]
  exact pow_lt_one₀ zero_le hz (Place.ramificationIdx_pos K₀ P').ne'

/-- Helper restricting `valuation < 1` from `K` down to an opaque intermediate field `K₀`. -/
private theorem gsPlace_val_restrict {E K : Type*} [Field E] [Field K] [Algebra E K]
    (K₀ : IntermediateField E K) [Algebra.IsIntegral K₀ K]
    (P' : Place E K) (z : K₀) (c : E) (hz : P'.valuation ((z : K) - algebraMap E K c) < 1) :
    (P'.restrict E K₀).valuation (z - algebraMap E K₀ c) < 1 := by
  have hcast : (z : K) - algebraMap E K c = algebraMap K₀ K (z - algebraMap E K₀ c) := rfl
  rw [hcast, Place.valuation_algebraMap_restrict (k := E) (F := K₀) (P' := P')] at hz
  by_contra hge
  exact not_le.mpr hz (one_le_pow₀ (not_lt.mp hge))

/-- Step degree `finrank K₀ K = Q` and finiteness of `K / K₀` in the second Garcia–Stichtenoth
tower. -/
private theorem gsTower_step_finrank_and_finite {E K : Type*} [Field E] [Fintype E]
    [Field K] [Algebra E K] {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 2) → K} (h : IsGSTower E Q (m + 1) x) :
    FiniteDimensional (h.level ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) K ∧
    Module.finrank (h.level ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) K = Q := by
  let km : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
  let K₀ := h.level km
  let x₀ := h.prefixCoord km
  have h₀ : IsGSTower E Q m x₀ := h.isGSTower_prefix km
  have hgen : K₀⟮x (Fin.last (m + 1))⟯ = ⊤ := h.adjoin_last_over_prev
  have hFF₀ : IsFunctionField E K₀ := h₀.isFunctionField hQ hcard
  obtain ⟨V_fintype, hV_card, hV_alg, hV_poly⟩ := map_gsSubgroup_props (F := K₀) hQ hcard
  let V : AddSubgroup K₀ := (gsSubgroup E Q hQ hcard).map (algebraMap E K₀).toAddMonoidHom
  let _ : Fintype V := V_fintype
  let u : K₀ := x₀ (Fin.last m) ^ Q / (x₀ (Fin.last m) ^ (Q - 1) + 1)
  have hy : aeval (x (Fin.last (m + 1))) V.additivePolynomial = algebraMap K₀ K u := by
    rw [hV_poly, map_add, map_pow, aeval_X]
    exact h.equation_last_prefixCoord
  have hfd : FiniteDimensional K₀ K :=
    V.finiteDimensional_of_aeval_additivePolynomial_eq hy hgen
  let Pinf₀ := h₀.inftyPlace hQ hcard
  have hxm_ord : Pinf₀.ord (x₀ (Fin.last m)) = -1 := by
    simpa [Fin.last] using h₀.ord_inftyPlace hQ hcard (Fin.last m)
  have hxm_ne : x₀ (Fin.last m) ≠ 0 := h₀.coord_ne_zero hQ (Fin.last m)
  have hs_ne : x₀ (Fin.last m) ^ (Q - 1) + 1 ≠ 0 := h₀.s_ne_zero hQ (Fin.last m)
  have hs_ord : Pinf₀.ord (x₀ (Fin.last m) ^ (Q - 1) + 1) = -((Q - 1 : ℕ) : ℤ) := by
    have h1 : Pinf₀.ord (x₀ (Fin.last m) ^ (Q - 1)) = -((Q - 1 : ℕ) : ℤ) := by
      rw [Pinf₀.ord_pow, hxm_ord]; ring
    rw [Pinf₀.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hxm_ne) one_ne_zero
      (by rw [h1, Pinf₀.ord_one]; omega), h1, Pinf₀.ord_one]
    omega
  have hu_ord : Pinf₀.ord u = -1 := by
    rw [Pinf₀.ord_div (pow_ne_zero Q hxm_ne) hs_ne, Pinf₀.ord_pow, hxm_ord, hs_ord]
    have : 1 ≤ Q := by omega
    zify [this]
    ring
  refine ⟨hfd, (TauCeti.finrank_eq_card_of_exists_reduced_additivePolynomial_pole V
    hFF₀ hV_alg hgen hy Pinf₀ ⟨0, by
      rw [hV_poly, map_add, map_pow, aeval_X, zero_pow (by omega : Q ≠ 0), add_zero, sub_zero,
        hu_ord]
      omega, by
      rw [hV_poly, map_add, map_pow, aeval_X, zero_pow (by omega : Q ≠ 0), add_zero, sub_zero,
        hu_ord]
      simp⟩).trans hV_card⟩

/-- Kummer lifting of a single rational splitting place across an abstract Artin–Schreier step
`y ^ Q + y = x_last ^ Q / (x_last ^ (Q - 1) + 1)` over an opaque base field `F₀`. -/
private theorem gsPlace_kummer_step {E F₀ K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field F₀] [Field K] [Algebra E F₀] [Algebra E K] [Algebra F₀ K] [IsScalarTower E F₀ K]
    [FiniteDimensional F₀ K] {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (hFF₀ : IsFunctionField E F₀) (hfin_step : Module.finrank F₀ K = Q)
    {x_last : F₀} {y : K} (hs_ne : x_last ^ (Q - 1) + 1 ≠ 0) (hgen : F₀⟮y⟯ = ⊤)
    (heq : y ^ Q + y = algebraMap F₀ K (x_last ^ Q / (x_last ^ (Q - 1) + 1)))
    {a_last a_new : E} (ha_last_mem : a_last ∈ gsOmega E Q) (hfib : a_new ∈ gsFiber E Q a_last)
    (P₀ : Place E F₀) (hP₀_deg : P₀.degree = 1)
    (hx_sub : P₀.valuation (x_last - algebraMap E F₀ a_last) < 1) :
    ∃ P_wit : Place E K, P_wit.restrict E F₀ = P₀ ∧ P_wit.degree = 1 ∧
      P_wit.valuation (y - algebraMap E K a_new) < 1 ∧
      ∀ P' : Place E K, P'.restrict E F₀ = P₀ →
        P'.valuation (y - algebraMap E K a_new) < 1 → P' = P_wit := by
  have hx_int : x_last ∈ P₀.integers := by
    have h1 : x_last = (x_last - algebraMap E F₀ a_last) + algebraMap E F₀ a_last := by ring
    rw [h1]
    exact add_mem (P₀.mem_integers_iff.mpr hx_sub.le) (P₀.algebraMap_mem_integers a_last)
  have hx_res : IsLocalRing.residue P₀.integers ⟨x_last, hx_int⟩ =
      algebraMap E P₀.ResidueField a_last := by
    rw [Place.algebraMap_residueField, ← sub_eq_zero, ← map_sub]
    change IsLocalRing.residue P₀.integers
      ⟨x_last - algebraMap E F₀ a_last, P₀.mem_integers_iff.mpr hx_sub.le⟩ = 0
    exact P₀.residue_eq_zero_iff_valuation_lt_one.mpr hx_sub
  have hden_val : P₀.valuation (x_last ^ (Q - 1) + 1) = 1 := by
    have hR : (X ^ (Q - 1) + 1 : E[X]).eval a_last ≠ 0 := by
      simpa using denom_ne_zero_of_mem_gsOmega hQ ha_last_mem
    simpa using Place.valuation_aeval_eq_one_of_valuation_sub_lt_one hx_sub hR
  let u : F₀ := x_last ^ Q / (x_last ^ (Q - 1) + 1)
  have hu_int : u ∈ P₀.integers := by
    rw [Place.mem_integers_iff, map_div₀, hden_val, div_one, map_pow]
    exact pow_le_one₀ zero_le (P₀.mem_integers_iff.mp hx_int)
  have hden_int : x_last ^ (Q - 1) + 1 ∈ P₀.integers := P₀.mem_integers_iff.mpr hden_val.le
  have hu_res : IsLocalRing.residue P₀.integers ⟨u, hu_int⟩ =
      algebraMap E P₀.ResidueField (gsStepRHS Q a_last) := by
    have hmul : (⟨u, hu_int⟩ : P₀.integers) * ⟨x_last ^ (Q - 1) + 1, hden_int⟩ =
        ⟨x_last, hx_int⟩ ^ Q := by
      apply Subtype.ext
      change u * (x_last ^ (Q - 1) + 1) = x_last ^ Q
      exact div_mul_cancel₀ _ hs_ne
    have hres_mul := congrArg (IsLocalRing.residue P₀.integers) hmul
    rw [map_mul, map_pow, hx_res] at hres_mul
    have hden_res : IsLocalRing.residue P₀.integers ⟨x_last ^ (Q - 1) + 1, hden_int⟩ =
        algebraMap E P₀.ResidueField (a_last ^ (Q - 1) + 1) := by
      have hsub : (⟨x_last ^ (Q - 1) + 1, hden_int⟩ : P₀.integers) =
          ⟨x_last, hx_int⟩ ^ (Q - 1) + 1 := Subtype.ext rfl
      rw [hsub, map_add, map_pow, map_one, hx_res, map_add, map_pow, map_one]
    rw [hden_res] at hres_mul
    have hden_nz : algebraMap E P₀.ResidueField (a_last ^ (Q - 1) + 1) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap E P₀.ResidueField).injective).mpr
        (denom_ne_zero_of_mem_gsOmega hQ ha_last_mem)
    refine mul_right_cancel₀ hden_nz ?_
    rw [hres_mul, ← map_mul,
      gsStepRHS_mul_denom (denom_ne_zero_of_mem_gsOmega hQ ha_last_mem), map_pow]
  let φ : P₀.integers[X] := X ^ Q + X - C ⟨u, hu_int⟩
  have hφ_mon : φ.Monic := by
    dsimp [φ]
    rw [add_sub_assoc]
    exact monic_X_pow_add ((degree_X_sub_C_le _).trans_lt (by simpa [degree_X_pow] using hQ))
  have hφ_deg : φ.natDegree = Q := by
    dsimp [φ]
    rw [add_sub_assoc, natDegree_add_eq_left_of_degree_lt
      ((degree_X_sub_C_le _).trans_lt (by simpa [degree_X_pow] using hQ)), natDegree_X_pow]
  have hy_root : aeval y (φ.map (algebraMap P₀.integers F₀)) = 0 := by
    have hφ_map : φ.map (algebraMap P₀.integers F₀) = X ^ Q + X - C u := by
      simp only [φ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [hφ_map, map_sub, map_add, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr heq
  have hmin : φ.map (algebraMap P₀.integers F₀) = minpoly F₀ y := by
    have hdeg_min : (minpoly F₀ y).natDegree = Q := by
      rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F₀ y), hgen,
        IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hfin_step]
    have hdvd := minpoly.dvd F₀ y hy_root
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (IsIntegral.of_finite F₀ y))
      (hφ_mon.map _) hdvd (by rw [hφ_mon.natDegree_map, hφ_deg, hdeg_min])
  have hred : φ.map (IsLocalRing.residue P₀.integers) =
      ∏ c ∈ gsFiber E Q a_last, (X - C (algebraMap E P₀.ResidueField c)) := by
    have h1 : φ.map (IsLocalRing.residue P₀.integers) =
        (X ^ Q + X - C (gsStepRHS Q a_last)).map (algebraMap E P₀.ResidueField) := by
      simp [φ, hu_res]
    rw [h1, ← prod_X_sub_C_gsFiber hQ hcard ha_last_mem, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun c _ => by simp
  let γ : gsFiber E Q a_last → P₀.ResidueField[X] :=
    fun c => X - C (algebraMap E P₀.ResidueField c.1)
  have hγ_mon : ∀ c, (γ c).Monic := fun _ => monic_X_sub_C _
  have hγ_irr : ∀ c, Irreducible (γ c) := fun _ => irreducible_X_sub_C _
  have hγ_inj : Function.Injective γ := fun c₁ c₂ hEq => by
    have hC : C (algebraMap E P₀.ResidueField c₁.1) = C (algebraMap E P₀.ResidueField c₂.1) := by
      linear_combination -hEq
    exact Subtype.ext ((algebraMap E P₀.ResidueField).injective (C_injective hC))
  have hγ_prod : ∏ c : gsFiber E Q a_last, γ c = φ.map (IsLocalRing.residue P₀.integers) := by
    rw [hred]
    exact Finset.prod_coe_sort (gsFiber E Q a_last)
      (fun c => X - C (algebraMap E P₀.ResidueField c))
  have hgmap : (X - C (algebraMap E P₀.integers a_new)).map
      (IsLocalRing.residue P₀.integers) = γ ⟨a_new, hfib⟩ := by
    simp [γ, Place.algebraMap_residueField]
  have hdvd_last : γ ⟨a_new, hfib⟩ ∣ φ.map (IsLocalRing.residue P₀.integers) := by
    rw [← hγ_prod]
    exact Finset.dvd_prod_of_mem γ (Finset.mem_univ _)
  obtain ⟨P_wit, hP_wit_res, hP_wit_val, -⟩ :=
    Place.exists_restrict_eq_of_irreducible_map_residue (k' := E) hFF₀ P₀ y hmin
      (hgmap ▸ hγ_irr ⟨a_new, hfib⟩) (hgmap ▸ hdvd_last)
  rw [map_sub, Place.integersEval_X, Place.integersEval_algebraMap] at hP_wit_val
  obtain ⟨e_pl, he_pl⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k' := E)
    hFF₀ P₀ hgen hmin hγ_mon hγ_irr hγ_inj hγ_prod
  have hrel_one : ∀ P' : Place E K, P'.restrict E F₀ = P₀ → Place.relativeDegree E F₀ P' = 1 := by
    intro P' hP'
    have := he_pl (e_pl.symm ⟨P', hP'⟩)
    simp only [Equiv.apply_symm_apply] at this
    simpa [γ] using this
  have hP_wit_deg : P_wit.degree = 1 := by
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := E) (F := F₀),
      hP_wit_res, hP₀_deg, hrel_one P_wit hP_wit_res, mul_one]
  refine ⟨P_wit, hP_wit_res, hP_wit_deg, hP_wit_val, ?_⟩
  intro P' hres_eq hP'val
  have hfor : ∀ c : gsFiber E Q a_last, ∃ Q' : {Q' : Place E K // Q'.restrict E F₀ = P₀},
      Q'.1.valuation (y - algebraMap E K c.1) < 1 := by
    intro c
    by_cases hc : c.1 = a_new
    · exact ⟨⟨P_wit, hP_wit_res⟩, hc ▸ hP_wit_val⟩
    · have hgmap_c : (X - C (algebraMap E P₀.integers c.1)).map
          (IsLocalRing.residue P₀.integers) = γ c := by
        simp [γ, Place.algebraMap_residueField]
      have hdvd_c : γ c ∣ φ.map (IsLocalRing.residue P₀.integers) := by
        rw [← hγ_prod]
        exact Finset.dvd_prod_of_mem γ (Finset.mem_univ c)
      obtain ⟨Qc, hQc_res, hQc_val, -⟩ :=
        Place.exists_restrict_eq_of_irreducible_map_residue (k' := E) hFF₀ P₀ y hmin
          (hgmap_c ▸ hγ_irr c) (hgmap_c ▸ hdvd_c)
      rw [map_sub, Place.integersEval_X, Place.integersEval_algebraMap] at hQc_val
      exact ⟨⟨Qc, hQc_res⟩, hQc_val⟩
  choose Q_of hQ_of using hfor
  have hQ_inj : Function.Injective Q_of := by
    intro c₁ c₂ hEq
    have h1 := hQ_of c₁
    have h2 := hQ_of c₂
    rw [hEq] at h1
    exact Subtype.ext ((Q_of c₂).1.eq_of_valuation_sub_lt_one h1 h2)
  let _ : Fintype {Q' : Place E K // Q'.restrict E F₀ = P₀} := Fintype.ofEquiv _ e_pl
  have hQ_surj : Function.Surjective Q_of :=
    (Finite.injective_iff_surjective_of_equiv e_pl).mp hQ_inj
  obtain ⟨c, hc⟩ := hQ_surj ⟨P', hres_eq⟩
  obtain ⟨c_wit, hc_wit⟩ := hQ_surj ⟨P_wit, hP_wit_res⟩
  have hc_eq : c.1 = a_new := by
    have h1 : P'.valuation (y - algebraMap E K c.1) < 1 := by
      have := hQ_of c; rwa [hc] at this
    exact P'.eq_of_valuation_sub_lt_one h1 hP'val
  have hcwit_eq : c_wit.1 = a_new := by
    have h1 : P_wit.valuation (y - algebraMap E K c_wit.1) < 1 := by
      have := hQ_of c_wit; rwa [hc_wit] at this
    exact P_wit.eq_of_valuation_sub_lt_one h1 hP_wit_val
  have hceq : c = c_wit := Subtype.ext (hc_eq.trans hcwit_eq.symm)
  exact congrArg Subtype.val (hc.symm.trans (congrArg Q_of hceq |>.trans hc_wit))

/-- Inductive step for `existsUnique_gsPlace`: lifting a degree-`1` splitting place across one
Artin–Schreier step of the second Garcia–Stichtenoth tower via Kummer's theorem. -/
private theorem existsUnique_gsPlace_succ {E K : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Field K] [Algebra E K] {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 2) → K} (h : IsGSTower E Q (m + 1) x)
    {α : Fin (m + 2) → E} (hα : α ∈ gsPoints E Q (m + 1))
    (ih : ∃! P₀ : Place E (h.level ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩), P₀.degree = 1 ∧
      ∀ i : Fin (m + 1),
        P₀.valuation (h.prefixCoord ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ i -
          algebraMap E _ (α i.castSucc)) < 1) :
    ∃! P : Place E K, P.degree = 1 ∧
      ∀ i : Fin (m + 2), P.valuation (x i - algebraMap E K (α i)) < 1 := by
  let km : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
  let K₀ := h.level km
  let x₀ := h.prefixCoord km
  have h₀ : IsGSTower E Q m x₀ := h.isGSTower_prefix km
  let α₀ : Fin (m + 1) → E := fun j => α j.castSucc
  have hα₀ : α₀ ∈ gsPoints E Q m := by
    rw [mem_gsPoints_iff] at hα ⊢
    exact ⟨hα.1, fun i => hα.2 i.castSucc⟩
  obtain ⟨P₀, ⟨hP₀_deg, hP₀_val⟩, hP₀_uniq⟩ := ih
  have hFF₀ : IsFunctionField E K₀ := h₀.isFunctionField hQ hcard
  have ha_last_mem : α₀ (Fin.last m) ∈ gsOmega E Q :=
    coord_mem_gsOmega_of_mem_gsPoints hQ hcard hα₀ (Fin.last m)
  have hfib_last : α (Fin.last (m + 1)) ∈ gsFiber E Q (α₀ (Fin.last m)) := by
    rw [mem_gsFiber_iff]
    exact (mem_gsPoints_iff.mp hα).2 (Fin.last m)
  obtain ⟨hfd, hfin_step⟩ := gsTower_step_finrank_and_finite hQ hcard h
  have : FiniteDimensional K₀ K := hfd
  have heq_step : x (Fin.last (m + 1)) ^ Q + x (Fin.last (m + 1)) =
      algebraMap K₀ K (x₀ (Fin.last m) ^ Q / (x₀ (Fin.last m) ^ (Q - 1) + 1)) :=
    h.equation_last_prefixCoord
  obtain ⟨P_wit, hP_wit_res, hP_wit_deg, hP_wit_val, hP_wit_uniq⟩ :=
    gsPlace_kummer_step hQ hcard hFF₀ hfin_step (h₀.s_ne_zero hQ (Fin.last m))
      h.adjoin_last_over_prev heq_step ha_last_mem hfib_last P₀ hP₀_deg (hP₀_val (Fin.last m))
  refine ⟨P_wit, ⟨hP_wit_deg, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i.val < m + 1
    · have hx_eq : x i = (x₀ ⟨i.val, hi⟩ : K) := congrArg x (Fin.ext rfl)
      have hα_eq : α i = α₀ ⟨i.val, hi⟩ := congrArg α (Fin.ext rfl)
      rw [hx_eq, hα_eq]
      exact gsPlace_val_lift K₀ P_wit P₀ hP_wit_res (x₀ ⟨i.val, hi⟩) (α₀ ⟨i.val, hi⟩)
        (hP₀_val ⟨i.val, hi⟩)
    · have hlast : i = Fin.last (m + 1) := by ext; simp; omega
      rw [hlast]
      exact hP_wit_val
  · intro P' ⟨hP'deg, hP'val⟩
    have hres_deg : (P'.restrict E K₀).degree = 1 := by
      have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree (k := E) (F := K₀) P'
      rw [hP'deg] at hmul
      have hpos := Place.one_le_relativeDegree E K₀ P'
      have hpos2 := Place.one_le_degree_of_isFunctionField (P'.restrict E K₀) hFF₀
      nlinarith
    have hres_eq : P'.restrict E K₀ = P₀ := by
      refine hP₀_uniq (P'.restrict E K₀) ⟨hres_deg, fun j => ?_⟩
      have hx_eq : x j.castSucc = (x₀ j : K) := congrArg x (Fin.ext rfl)
      exact gsPlace_val_restrict K₀ P' (x₀ j) (α₀ j) (hx_eq ▸ hP'val j.castSucc)
    exact hP_wit_uniq P' hres_eq (hP'val (Fin.last (m + 1)))

/-- Existence and uniqueness of a degree-`1` place attached to each rational tuple
`α ∈ gsPoints E Q m`. -/
private theorem existsUnique_gsPlace {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) :
    ∀ {m : ℕ} {K : Type*} [Field K] [Algebra E K] {x : Fin (m + 1) → K},
      IsGSTower E Q m x → ∀ α ∈ gsPoints E Q m,
        ∃! P : Place E K, P.degree = 1 ∧
          ∀ i : Fin (m + 1), P.valuation (x i - algebraMap E K (α i)) < 1
  | 0, K, _, _, x, h, α, _ => by
    have htop : E⟮x 0⟯ = ⊤ := by
      have hrange : Set.range x = {x 0} := by
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm, fun hy => ⟨0, hy.symm⟩⟩
      simpa [hrange] using h.adjoin_eq_top
    let eRat : RatFunc E ≃ₐ[E] K :=
      (RatFunc.algEquivOfTranscendental (x 0) h.transcendental_zero).trans
        ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
    have heRat_X : eRat RatFunc.X = x 0 := by
      change ((RatFunc.algEquivOfTranscendental (x 0) h.transcendental_zero RatFunc.X :
        E⟮x 0⟯) : K) = x 0
      rw [RatFunc.algEquivOfTranscendental_X]
    have hXc_ne : (RatFunc.X - RatFunc.C (α 0) : RatFunc E) ≠ 0 := by
      have h1 : (RatFunc.X - RatFunc.C (α 0) : RatFunc E) =
          algebraMap E[X] (RatFunc E) (X - C (α 0)) := by
        rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [h1]
      exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective E[X] (RatFunc E))).mpr
        (X_sub_C_ne_zero (α 0))
    let P₀ : Place E K := (Place.adicOfIrreducible (irreducible_X_sub_C (α 0))).map eRat
    refine ⟨P₀, ⟨?_, ?_⟩, ?_⟩
    · rw [Place.degree_map, Place.degree_adicOfIrreducible, natDegree_X_sub_C]
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      have heq : x 0 - algebraMap E K (α 0) = eRat (RatFunc.X - RatFunc.C (α 0)) := by
        rw [map_sub, heRat_X, RatFunc.algebraMap_eq_C.symm, AlgEquiv.commutes]
      rw [heq, Place.valuation_map_apply, Place.valuation_lt_one_iff_ord_pos _ hXc_ne,
        Place.ord_adicOfIrreducible_X_sub_C_self]
      omega
    · intro P' ⟨hP'deg, hP'val⟩
      have hval0 := hP'val 0
      have heq : x 0 - algebraMap E K (α 0) = eRat (RatFunc.X - RatFunc.C (α 0)) := by
        rw [map_sub, heRat_X, RatFunc.algebraMap_eq_C.symm, AlgEquiv.commutes]
      have hlt : (P'.map eRat.symm).valuation (RatFunc.X - RatFunc.C (α 0)) < 1 := by
        rw [Place.valuation_map, AlgEquiv.symm_symm, ← heq]
        exact hval0
      have hdeg' : (P'.map eRat.symm).degree = 1 := by rwa [Place.degree_map]
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg' with hinf | ⟨a, ha⟩
      · rw [hinf, Place.valuation_lt_one_iff_ord_pos _ hXc_ne, Place.ord_infty] at hlt
        have hdeg1 : (RatFunc.X - RatFunc.C (α 0) : RatFunc E).intDegree = 1 := by
          rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
            RatFunc.intDegree_polynomial, natDegree_X_sub_C]
          rfl
        omega
      · rw [ha, Place.valuation_lt_one_iff_ord_pos _ hXc_ne] at hlt
        have hassoc : Associated (X - C a) (X - C (α 0)) := by
          by_contra hna
          rw [Place.ord_adicOfIrreducible_X_sub_C_of_not_associated (irreducible_X_sub_C a) hna]
            at hlt
          omega
        have ha_eq : a = α 0 := by
          obtain ⟨u, hu⟩ := hassoc
          have h1 : (X - C (α 0)).eval a = 0 := by
            rw [← hu, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
          simpa [sub_eq_zero] using h1
        rw [← Place.map_map_symm eRat P', ha, ha_eq]
  | m + 1, _, _, _, _, h, α, hα =>
    existsUnique_gsPlace_succ hQ hcard h hα
      (existsUnique_gsPlace hQ hcard
        (h.isGSTower_prefix ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
        (fun j => α j.castSucc) (by
          rw [mem_gsPoints_iff] at hα ⊢
          exact ⟨hα.1, fun i => hα.2 i.castSucc⟩))

namespace IsGSTower

variable {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K] [Algebra E K]
variable {Q m : ℕ} {x : Fin (m + 1) → K}

/-- The unique degree-`1` splitting place of `K` associated to a rational tuple
`α ∈ gsPoints E Q m`. -/
noncomputable def gsPlace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) : Place E K :=
  (existsUnique_gsPlace hQ hcard h α hα).choose

@[simp]
theorem degree_gsPlace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) :
    (h.gsPlace hQ hcard hα).degree = 1 :=
  (existsUnique_gsPlace hQ hcard h α hα).choose_spec.1.1

theorem valuation_sub_gsPlace_lt_one (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) (i : Fin (m + 1)) :
    (h.gsPlace hQ hcard hα).valuation (x i - algebraMap E K (α i)) < 1 :=
  (existsUnique_gsPlace hQ hcard h α hα).choose_spec.1.2 i

theorem coord_mem_integers_gsPlace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) (i : Fin (m + 1)) :
    x i ∈ (h.gsPlace hQ hcard hα).integers := by
  have h1 : x i = (x i - algebraMap E K (α i)) + algebraMap E K (α i) := by ring
  rw [h1]
  exact add_mem ((h.gsPlace hQ hcard hα).mem_integers_iff.mpr
      (h.valuation_sub_gsPlace_lt_one hQ hcard hα i).le)
    ((h.gsPlace hQ hcard hα).algebraMap_mem_integers (α i))

theorem gsPlace_ne_inftyPlace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) :
    h.gsPlace hQ hcard hα ≠ h.inftyPlace hQ hcard := by
  intro heq
  have hmem := h.coord_mem_integers_gsPlace hQ hcard hα 0
  rw [heq, Place.mem_integers_iff_ord_nonneg, h.ord_inftyPlace hQ hcard 0] at hmem
  simp only [Fin.val_zero, Nat.sub_zero] at hmem
  have hpos : (0 : ℤ) < (Q ^ m : ℤ) := by positivity
  omega

/-- Distinct rational tuples in `gsPoints E Q m` define distinct places of `K`. -/
theorem gsPlace_injective (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α β : Fin (m + 1) → E}
    (hα : α ∈ gsPoints E Q m) (hβ : β ∈ gsPoints E Q m)
    (heq : h.gsPlace hQ hcard hα = h.gsPlace hQ hcard hβ) : α = β := by
  ext i
  have h1 := h.valuation_sub_gsPlace_lt_one hQ hcard hα i
  have h2 := h.valuation_sub_gsPlace_lt_one hQ hcard hβ i
  rw [← heq] at h2
  exact (h.gsPlace hQ hcard hα).eq_of_valuation_sub_lt_one h1 h2

/-- Residue evaluation `𝒪_{P_α} →ₐ[E] E` at a rational splitting place `P_α`. -/
noncomputable def gsEval (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) :
    (h.gsPlace hQ hcard hα).integers →ₐ[E] E where
  toFun f :=
    ((h.gsPlace hQ hcard hα).residueFieldEquivOfDegreeEqOne
      (h.degree_gsPlace hQ hcard hα)).symm
      (IsLocalRing.residue (h.gsPlace hQ hcard hα).integers f)
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp
  commutes' c := by
    rw [← Place.algebraMap_residueField,
      ← Place.residueFieldEquivOfDegreeEqOne_apply _ (h.degree_gsPlace hQ hcard hα),
      AlgEquiv.symm_apply_apply]
    rfl

@[simp]
theorem gsEval_coord (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) (i : Fin (m + 1)) :
    h.gsEval hQ hcard hα ⟨x i, h.coord_mem_integers_gsPlace hQ hcard hα i⟩ = α i := by
  set P := h.gsPlace hQ hcard hα
  have hdeg := h.degree_gsPlace hQ hcard hα
  have hres : IsLocalRing.residue P.integers
      ⟨x i, h.coord_mem_integers_gsPlace hQ hcard hα i⟩ = algebraMap E P.ResidueField (α i) := by
    rw [Place.algebraMap_residueField, ← sub_eq_zero, ← map_sub]
    change IsLocalRing.residue P.integers
      ⟨x i - algebraMap E K (α i),
        P.mem_integers_iff.mpr (h.valuation_sub_gsPlace_lt_one hQ hcard hα i).le⟩ = 0
    exact P.residue_eq_zero_iff_valuation_lt_one.mpr (h.valuation_sub_gsPlace_lt_one hQ hcard hα i)
  simp only [gsEval, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hres, ← Place.residueFieldEquivOfDegreeEqOne_apply P hdeg, AlgEquiv.symm_apply_apply]

theorem gsEval_eq_zero_iff_ord_pos (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m)
    (f : (h.gsPlace hQ hcard hα).integers) (hf : (f : K) ≠ 0) :
    h.gsEval hQ hcard hα f = 0 ↔ 0 < (h.gsPlace hQ hcard hα).ord (f : K) := by
  simp only [gsEval, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_eq_zero_iff _ ((h.gsPlace hQ hcard hα).residueFieldEquivOfDegreeEqOne
      (h.degree_gsPlace hQ hcard hα)).symm.injective,
    (h.gsPlace hQ hcard hα).residue_eq_zero_iff_ord_pos hf]

end IsGSTower

end SplittingPlaces

end PaperLib.FieldTheory
