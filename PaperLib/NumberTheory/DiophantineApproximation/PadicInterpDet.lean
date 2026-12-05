module

public import PaperLib.NumberTheory.DiophantineApproximation.LaurentLattice
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.LinearAlgebra.Submodule.FiniteUnion
import PaperLib.NumberTheory.DiophantineApproximation.LaurentBivar
import PaperLib.NumberTheory.DiophantineApproximation.LaurentDetBounds
import PaperLib.NumberTheory.DiophantineApproximation.LaurentMomentBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Height
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.PadicValNat
import TauCeti.NumberTheory.Transcendental.Baker.Delta

/-!
# Rational $p$-Adic Interpolation Determinant Bounds and Liouville Estimates

All-sign rational lifted-triangle zero estimate, nonzero Baker-binomial interpolation determinant,
clamped split-axis product-formula valuation bound, and rational Liouville bound over $\mathbb{Q}$.

## Main declarations
- `clampedHolderK4`, `ratInterpMatrix`, `zero_estimate_rat_liftedTri`,
  `exists_rat_nonzero_interp_det`, `latticeDiamond_eq_clamped`, `clampedHolderK4_pos`,
  `clampedHolderK4_eq_of_ge_right`, `clampedHolderK4_ground_bounds`, `padicValRat_interp_det_le`,
  `padicValRat_pow_sub_pow_le_liouville`, `exists_ground_neg_three_five_interp_det`,
  `det_ratInterpMatrix_neg_one_left_eq_zero`, `det_ratInterpMatrix_zero_coeffs_eq_zero`,
  `padicValRat_pow_sub_pow_liouville_sharp`.
-/

public section

open Polynomial Finset IsDedekindDomain TauCeti.GlobalNumberFields
open scoped Matrix IntermediateField NumberField WithZero

namespace NumberTheory.DiophantineApproximation.PadicInterpDet

/-- Clamped fourth-moment lattice-diamond Hölder constant at $\tilde{a}_i = \min(a_i, T + 1)$. -/
noncomputable def clampedHolderK4 (M q : ℕ) (a₁ a₂ T : ℝ) : ℝ :=
  let a_tilde₁ : ℝ := min a₁ (T + 1)
  let a_tilde₂ : ℝ := min a₂ (T + 1)
  let R_tilde : ℝ := T + (a_tilde₁ + a_tilde₂) / 2
  let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
    6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
  L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (a_tilde₁ * a_tilde₂))) ^ ((1 : ℝ) / 4) * R_tilde ^ ((3 : ℝ) / 2)

/-- Centered Baker-binomial interpolation matrix over $\mathbb{Q}$ for `idx` and `pts`. -/
noncomputable def ratInterpMatrix {M q : ℕ}
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    (γ₁ γ₂ : ℚ) (d₁ d₂ : ℤ) (pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ) :
    Matrix (Fin (LaurentZero.liftedTriSet M q 0).card)
      (Fin (LaurentZero.liftedTriSet M q 0).card) ℚ :=
  Matrix.of fun i j ↦
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
        (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
      (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))

/-! ### Part 1: All-Sign Rational Zero Estimate and Nonzero Determinant -/

private theorem evalBivar_sum_rat {α : Type*} (s : Finset α) (f : α → (ℚ[X])[X]) (x y : ℚ) :
    (∑ a ∈ s, f a).evalEval x y = ∑ a ∈ s, (f a).evalEval x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Polynomial.evalEval_add, Finset.sum_insert has, ih]

private theorem card_filter_eval_eq_zero_le {α : Type*} (Ω : Finset α) (φ : α → ℚ)
    (hinj : Set.InjOn φ (Ω : Set α)) {F : ℚ[X]} (hF : F ≠ 0) :
    (Ω.filter fun z ↦ F.eval (φ z) = 0).card ≤ F.natDegree := by
  classical
  have hinj' : Set.InjOn φ ((Ω.filter fun z ↦ F.eval (φ z) = 0) : Set α) :=
    fun z₁ hz₁ z₂ hz₂ h ↦ hinj (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₂).1 h
  rw [← Finset.card_image_of_injOn hinj']
  refine (Finset.card_le_card fun x hx ↦ ?_).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' F))
  rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr (Finset.mem_filter.mp hz).2)

private theorem exists_linComb_avoiding_factors_rat {α : Type*} (S : Finset α)
    (Cσ : α → (ℚ[X])[X]) (e : ℕ) (σ₀ : α) (hσ₀ : σ₀ ∈ S) (hdeg : ∀ σ ∈ S, (Cσ σ).natDegree = e)
    (hne₀ : (Cσ σ₀).coeff e ≠ 0) (facList : List ((RatFunc ℚ)[X]))
    (hnot_all : ∀ j : Fin facList.length, ∃ σ ∈ S,
      ¬ (facList.get j ∣ (Cσ σ).map (algebraMap ℚ[X] (RatFunc ℚ)))) :
    ∃ (Q : (ℚ[X])[X]) (μ : α → ℚ),
      Q = ∑ σ ∈ S, Polynomial.C (Polynomial.C (μ σ)) * Cσ σ ∧ Q.natDegree = e ∧
      ∀ j : Fin facList.length, ¬ (facList.get j ∣ Q.map (algebraMap ℚ[X] (RatFunc ℚ))) := by
  classical
  let ι : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  let lc : (α → ℚ) → (ℚ[X])[X] := fun μ ↦ ∑ σ ∈ S, Polynomial.C (Polynomial.C (μ σ)) * Cσ σ
  have hlc_add : ∀ μ₁ μ₂, lc (μ₁ + μ₂) = lc μ₁ + lc μ₂ := fun μ₁ μ₂ ↦ by
    simp only [lc, ← Finset.sum_add_distrib, Pi.add_apply, Polynomial.C_add, add_mul]
  have hlc_smul : ∀ (c : ℚ) μ, lc (c • μ) = Polynomial.C (Polynomial.C c) * lc μ := fun c μ ↦ by
    simp only [lc, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, mul_assoc]
  have hlc_zero : lc 0 = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp
  have hδ : ∀ {σ}, σ ∈ S → lc (fun τ ↦ if τ = σ then 1 else 0) = Cσ σ := fun {σ} hσ ↦ by
    dsimp only [lc]
    rw [Finset.sum_eq_single σ]
    · simp
    · exact fun _ _ hne ↦ by simp [hne]
    · exact fun h ↦ absurd hσ h
  let W_lead : Submodule ℚ (α → ℚ) :=
    { carrier := { μ | (lc μ).coeff e = 0 }
      add_mem' := fun {a b} ha hb ↦ show (lc (a + b)).coeff e = 0 by
        rw [hlc_add, Polynomial.coeff_add, ha, hb, add_zero]
      zero_mem' := show (lc 0).coeff e = 0 by rw [hlc_zero, Polynomial.coeff_zero]
      smul_mem' := fun c {a} ha ↦ show (lc (c • a)).coeff e = 0 by
        rw [hlc_smul, Polynomial.coeff_C_mul, ha, mul_zero] }
  let W_fac : (RatFunc ℚ)[X] → Submodule ℚ (α → ℚ) := fun G ↦
    { carrier := { μ | G ∣ (lc μ).map ι }
      add_mem' := fun {a b} ha hb ↦ show G ∣ (lc (a + b)).map ι by
        simpa only [hlc_add, Polynomial.map_add] using dvd_add ha hb
      zero_mem' := show G ∣ (lc 0).map ι by simp [hlc_zero]
      smul_mem' := fun c {a} ha ↦ show G ∣ (lc (c • a)).map ι by
        simpa only [hlc_smul, Polynomial.map_mul] using dvd_mul_of_dvd_right ha _ }
  let W_all : Fin (facList.length + 1) → Submodule ℚ (α → ℚ) :=
    Fin.cases W_lead fun j ↦ W_fac (facList.get j)
  have hW_proper : ∀ i, W_all i ≠ ⊤ := fun i ↦ Fin.cases
    (fun htop ↦ by
      change W_lead = ⊤ at htop
      have hmem : (fun τ ↦ if τ = σ₀ then (1 : ℚ) else 0) ∈ W_lead := htop.symm ▸ Submodule.mem_top
      change (lc _).coeff e = 0 at hmem
      exact hne₀ (hδ hσ₀ ▸ hmem))
    (fun j htop ↦ by
      change W_fac (facList.get j) = ⊤ at htop
      obtain ⟨σ₁, hσ₁, hndvd⟩ := hnot_all j
      have hmem : (fun τ ↦ if τ = σ₁ then (1 : ℚ) else 0) ∈ W_fac (facList.get j) :=
        htop.symm ▸ Submodule.mem_top
      change facList.get j ∣ (lc _).map ι at hmem
      exact hndvd (hδ hσ₁ ▸ hmem)) i
  obtain ⟨μ, hμ⟩ := Submodule.exists_notMem_of_ne_top hW_proper
  refine ⟨lc μ, μ, rfl, le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero (hμ 0)), fun j ↦ hμ j.succ⟩
  simp only [lc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  exact Finset.sum_eq_zero fun σ hσ ↦ by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg σ hσ).trans_lt hk), mul_zero]

private theorem resultant_ne_zero_of_not_dvd_factors_rat (C₀ Q : (ℚ[X])[X]) (e : ℕ)
    (hC₀_deg : C₀.natDegree = e) (hQ_deg : Q.natDegree = e)
    (hC₀_ne : C₀.map (algebraMap ℚ[X] (RatFunc ℚ)) ≠ 0)
    (hnot_dvd : ∀ G : (RatFunc ℚ)[X], Irreducible G → G ∣ C₀.map (algebraMap ℚ[X] (RatFunc ℚ)) →
      ¬ (G ∣ Q.map (algebraMap ℚ[X] (RatFunc ℚ)))) :
    Polynomial.resultant C₀ Q e e ≠ 0 := by
  classical
  let ι : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  let g := EuclideanDomain.gcd (C₀.map ι) (Q.map ι)
  have hg_ne : g ≠ 0 := fun h ↦ hC₀_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hg_unit : IsUnit g := by
    by_contra hnu
    obtain ⟨G, hGirr, hGdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg_ne
    exact hnot_dvd G hGirr (hGdvd.trans (EuclideanDomain.gcd_dvd_left _ _))
      (hGdvd.trans (EuclideanDomain.gcd_dvd_right _ _))
  obtain ⟨u, hu⟩ := hg_unit
  have hcop : IsCoprime (C₀.map ι) (Q.map ι) :=
    ⟨↑u⁻¹ * EuclideanDomain.gcdA (C₀.map ι) (Q.map ι),
     ↑u⁻¹ * EuclideanDomain.gcdB (C₀.map ι) (Q.map ι), by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (C₀.map ι) (Q.map ι)
      calc ↑u⁻¹ * EuclideanDomain.gcdA (C₀.map ι) (Q.map ι) * C₀.map ι +
            ↑u⁻¹ * EuclideanDomain.gcdB (C₀.map ι) (Q.map ι) * Q.map ι
          = ↑u⁻¹ * (C₀.map ι * EuclideanDomain.gcdA (C₀.map ι) (Q.map ι) +
              Q.map ι * EuclideanDomain.gcdB (C₀.map ι) (Q.map ι)) := by ring
        _ = ↑u⁻¹ * g := by rw [← hbez]
        _ = 1 := by rw [← hu, Units.inv_mul]⟩
  have hinj := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  intro h0
  have hmap0 : Polynomial.resultant (C₀.map ι) (Q.map ι)
      (C₀.map ι).natDegree (Q.map ι).natDegree = 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hC₀_deg,
      Polynomial.natDegree_map_eq_of_injective hinj, hQ_deg, Polynomial.resultant_map_map, h0,
      map_zero]
  exact (Polynomial.resultant_eq_zero_iff.mp hmap0).2 hcop

open PaperLib.NumberTheory.DiophantineApproximation in
private theorem exists_coprime_translate_linComb_rat (xPt : ℤ × ℤ → ℚ) {γ₁ γ₂ : ℚ} (hγ₁ : γ₁ ≠ 0)
    (hγ₂ : γ₂ ≠ 0) (hindep : ∀ k₁ k₂ : ℤ, γ₁ ^ k₁ * γ₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0)
    (Cpoly : (ℚ[X])[X]) (hC_prim : Cpoly.IsPrimitive) (hC_ne : Cpoly ≠ 0)
    (hC_0 : Cpoly.coeff 0 ≠ 0) (S₁' : Finset (ℤ × ℤ)) (hS₁'_card : S₁'.card = Cpoly.natDegree + 1)
    (σ₀ : ℤ × ℤ) (hσ₀ : σ₀ ∈ S₁') :
    ∃ (Q : (ℚ[X])[X]) (μ : ℤ × ℤ → ℚ),
      Q = ∑ σ ∈ S₁', Polynomial.C (Polynomial.C (μ σ)) *
          translateBivar (xPt σ) (γ₁ ^ σ.1 * γ₂ ^ σ.2) Cpoly ∧
      Q.natDegree = Cpoly.natDegree ∧
      Polynomial.resultant (translateBivar (xPt σ₀) (γ₁ ^ σ₀.1 * γ₂ ^ σ₀.2) Cpoly) Q
        Cpoly.natDegree Cpoly.natDegree ≠ 0 := by
  classical
  let yPt : ℤ × ℤ → ℚ := fun p ↦ γ₁ ^ p.1 * γ₂ ^ p.2
  have hyPt_ne : ∀ p, yPt p ≠ 0 := fun p ↦ mul_ne_zero (zpow_ne_zero _ hγ₁) (zpow_ne_zero _ hγ₂)
  let e : ℕ := Cpoly.natDegree
  let ι : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  have hinj := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  let Cσ : (ℤ × ℤ) → (ℚ[X])[X] := fun σ ↦ translateBivar (xPt σ) (yPt σ) Cpoly
  have hCσ_prim : ∀ σ, (Cσ σ).IsPrimitive := fun σ ↦
    isPrimitive_translateBivar (hyPt_ne σ).isUnit hC_prim
  have hCσ_deg : ∀ σ, (Cσ σ).natDegree = e := fun σ ↦
    natDegree_translateBivar (hyPt_ne σ) Cpoly
  have hprim_dvd : ∀ {f P : (ℚ[X])[X]}, P.IsPrimitive → f ∣ P → f.IsPrimitive :=
    fun hP hfP ↦ Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP) r (hr.trans hfP)
  have hdeg_pos_of_irr_prim : ∀ {f : (ℚ[X])[X]}, Irreducible f → f.IsPrimitive →
      1 ≤ f.natDegree := fun {f} hfirr hfp ↦ by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    have hunit : IsUnit (f.coeff 0) := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hfp) _
      ⟨1, by rw [mul_one, ← Polynomial.eq_C_of_natDegree_eq_zero hd0]⟩
    have hf_C := Polynomial.eq_C_of_natDegree_eq_zero hd0
    exact hfirr.not_isUnit (hf_C ▸ Polynomial.isUnit_C.mpr hunit)
  let facs : Multiset (ℚ[X])[X] := UniqueFactorizationMonoid.factors Cpoly
  have hfacs_card : facs.card ≤ e := by
    have hcard_gen : ∀ s : Multiset (ℚ[X])[X],
        (∀ F ∈ s, F ≠ 0 ∧ 1 ≤ F.natDegree) → s.card ≤ s.prod.natDegree := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha := hs a (Multiset.mem_cons_self _ _)
        have hs_ne := Multiset.prod_ne_zero fun h0 ↦ (hs 0 (Multiset.mem_cons_of_mem h0)).1 rfl
        rw [Multiset.card_cons, Multiset.prod_cons, Polynomial.natDegree_mul ha.1 hs_ne]
        have hih := ih fun F hF ↦ hs F (Multiset.mem_cons_of_mem hF)
        omega
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hC_ne
    have hp_ne : facs.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
      (UniqueFactorizationMonoid.irreducible_of_factor 0 h0).ne_zero rfl
    have hp_deg : facs.prod.natDegree = e := by
      change facs.prod.natDegree = Cpoly.natDegree
      rw [← hu, Polynomial.natDegree_mul hp_ne u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    exact hp_deg ▸ hcard_gen facs fun F hF ↦
      have hFirr := UniqueFactorizationMonoid.irreducible_of_factor F hF
      ⟨hFirr.ne_zero, hdeg_pos_of_irr_prim hFirr
        (hprim_dvd hC_prim (UniqueFactorizationMonoid.dvd_of_mem_factors hF))⟩
  let facs₀ : Multiset (ℚ[X])[X] := UniqueFactorizationMonoid.factors (Cσ σ₀)
  have hnot_all_dvd : ∀ g ∈ facs₀, ∃ σ ∈ S₁', ¬ (g.map ι ∣ (Cσ σ).map ι) := by
    intro g hg
    have hg_irr : Irreducible g := UniqueFactorizationMonoid.irreducible_of_factor g hg
    have hg_prim := hprim_dvd (hCσ_prim σ₀) (UniqueFactorizationMonoid.dvd_of_mem_factors hg)
    have hback_dvd : ∀ {σ}, g.map ι ∣ (Cσ σ).map ι →
        translateBivar (-xPt σ) (yPt σ)⁻¹ g ∣ Cpoly := fun {σ} ⟨q, hq⟩ ↦ by
      obtain ⟨q', hq'⟩ := (hg_prim.mul_map_mem_lifts_iff (K := RatFunc ℚ)).mp
        ⟨Cσ σ, by rw [Polynomial.coe_mapRingHom, mul_comm, ← hq]⟩
      rw [Polynomial.coe_mapRingHom] at hq'
      have hgdvd : Cσ σ = g * q' :=
        Polynomial.map_injective ι hinj (by rw [hq, Polynomial.map_mul, hq', mul_comm])
      have h1 := congr_arg (translateBivar (-xPt σ) (yPt σ)⁻¹) hgdvd
      rw [map_mul, translateBivar_comp, neg_add_cancel, inv_mul_cancel₀ (hyPt_ne σ),
        translateBivar_zero_one] at h1
      exact ⟨_, h1⟩
    have hbad_sub : ∀ σ, g.map ι ∣ (Cσ σ).map ι →
        ∃ F ∈ facs.toFinset, Associated (translateBivar (-xPt σ) (yPt σ)⁻¹ g) F :=
      fun σ hGdvd ↦ by
        let trEq : (ℚ[X])[X] ≃* (ℚ[X])[X] :=
          { toFun := translateBivar (-xPt σ) (yPt σ)⁻¹
            invFun := translateBivar (xPt σ) (yPt σ)
            left_inv := fun P ↦ by
              rw [translateBivar_comp, add_neg_cancel, mul_inv_cancel₀ (hyPt_ne σ),
                translateBivar_zero_one]
            right_inv := fun P ↦ by
              rw [translateBivar_comp, neg_add_cancel, inv_mul_cancel₀ (hyPt_ne σ),
                translateBivar_zero_one]
            map_mul' := map_mul _ }
        obtain ⟨F, hF, hassF⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hC_ne
          ((MulEquiv.irreducible_iff trEq).mpr hg_irr) (hback_dvd hGdvd)
        exact ⟨F, Multiset.mem_toFinset.mpr hF, hassF⟩
    have hstab : ∀ {σ₁ σ₂}, g.map ι ∣ (Cσ σ₁).map ι → g.map ι ∣ (Cσ σ₂).map ι →
        Associated (translateBivar (-xPt σ₁) (yPt σ₁)⁻¹ g)
          (translateBivar (-xPt σ₂) (yPt σ₂)⁻¹ g) → σ₁ = σ₂ := by
      intro σ₁ σ₂ _ hG2 hass
      let f₂ := translateBivar (-xPt σ₂) (yPt σ₂)⁻¹ g
      have hf₁_eq : translateBivar (-xPt σ₁) (yPt σ₁)⁻¹ g =
          translateBivar (xPt σ₂ - xPt σ₁) (yPt σ₂ * (yPt σ₁)⁻¹) f₂ := by
        simp only [f₂, translateBivar_comp]
        have h2 : yPt σ₂ * (yPt σ₁)⁻¹ * (yPt σ₂)⁻¹ = (yPt σ₁)⁻¹ := by field_simp [hyPt_ne σ₂]
        rw [show xPt σ₂ - xPt σ₁ + -xPt σ₂ = -xPt σ₁ by ring, h2]
      rw [hf₁_eq] at hass
      have hf₂_0 : f₂.coeff 0 ≠ 0 := fun h0 ↦ by
        obtain ⟨r, hr⟩ := hback_dvd hG2
        exact hC_0 (by rw [hr, Polynomial.mul_coeff_zero, h0, zero_mul])
      have hf₂_deg : 1 ≤ f₂.natDegree :=
        (natDegree_translateBivar (inv_ne_zero (hyPt_ne σ₂)) g).symm ▸
          hdeg_pos_of_irr_prim hg_irr hg_prim
      have hlam_pow := pow_natDegree_eq_one_of_associated_translateBivar hf₂_0 hass
      have hlam_eq : yPt σ₂ * (yPt σ₁)⁻¹ = γ₁ ^ (σ₂.1 - σ₁.1) * γ₂ ^ (σ₂.2 - σ₁.2) := by
        simp only [yPt, mul_inv_rev, ← zpow_neg]
        rw [show γ₁ ^ σ₂.1 * γ₂ ^ σ₂.2 * (γ₂ ^ (-σ₁.2) * γ₁ ^ (-σ₁.1)) =
          (γ₁ ^ σ₂.1 * γ₁ ^ (-σ₁.1)) * (γ₂ ^ σ₂.2 * γ₂ ^ (-σ₁.2)) by ring,
          ← zpow_add₀ hγ₁, ← zpow_add₀ hγ₂, ← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [hlam_eq, ← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul] at hlam_pow
      obtain ⟨hk₁, hk₂⟩ := hindep _ _ hlam_pow
      have hd_ne : (f₂.natDegree : ℤ) ≠ 0 := by omega
      have hdr : σ₂.1 - σ₁.1 = 0 := (mul_eq_zero.mp hk₁).resolve_right hd_ne
      have hds : σ₂.2 - σ₁.2 = 0 := (mul_eq_zero.mp hk₂).resolve_right hd_ne
      exact Prod.ext (by omega) (by omega)
    let bad := S₁'.filter fun σ ↦ g.map ι ∣ (Cσ σ).map ι
    choose φ hφ_mem hφ_ass using fun x : ↥bad ↦ hbad_sub x.1 (Finset.mem_filter.mp x.2).2
    have hbad_le : bad.card ≤ facs.toFinset.card := by
      rw [← Finset.card_attach]
      exact Finset.card_le_card_of_injOn φ (fun x _ ↦ hφ_mem x) fun x₁ _ x₂ _ heq ↦
        Subtype.ext (hstab (Finset.mem_filter.mp x₁.2).2 (Finset.mem_filter.mp x₂.2).2
          ((hφ_ass x₁).trans (heq ▸ (hφ_ass x₂).symm)))
    have hlt : bad.card < S₁'.card :=
      lt_of_le_of_lt (hbad_le.trans ((Multiset.toFinset_card_le facs).trans hfacs_card)) (by omega)
    have hpos : 0 < (S₁' \ bad).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ S₁')]
      exact Nat.sub_pos_of_lt hlt
    obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff, Finset.mem_filter] at hσ
    exact ⟨σ, hσ.1, fun hdvd ↦ hσ.2 ⟨hσ.1, hdvd⟩⟩
  let facList := (facs₀.map (Polynomial.map ι)).toFinset.toList
  have hC0_coeff_e : (Cσ σ₀).coeff e ≠ 0 :=
    hCσ_deg σ₀ ▸ Polynomial.leadingCoeff_ne_zero.mpr (hCσ_prim σ₀).ne_zero
  obtain ⟨Q, μ, hQ_eq, hQ_deg, hQ_not_dvd⟩ := exists_linComb_avoiding_factors_rat S₁' Cσ
    e σ₀ hσ₀ (fun σ _ ↦ hCσ_deg σ) hC0_coeff_e facList fun j ↦ by
      have hmem := Multiset.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem facList j))
      rcases Multiset.mem_map.mp hmem with ⟨g, hg, hgeq⟩
      rcases hnot_all_dvd g hg with ⟨σ, hσ, hnd⟩
      exact ⟨σ, hσ, hgeq ▸ hnd⟩
  have hC0map_ne : (Cσ σ₀).map ι ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (hCσ_prim σ₀).ne_zero
  refine ⟨Q, μ, hQ_eq, hQ_deg, resultant_ne_zero_of_not_dvd_factors_rat (Cσ σ₀) Q e (hCσ_deg σ₀)
    hQ_deg hC0map_ne fun G hGirr hGC hGQ ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := UniqueFactorizationMonoid.factors_prod (hCσ_prim σ₀).ne_zero
  have hG_prod : G ∣ (facs₀.map (Polynomial.map ι)).prod := by
    have h1 : G ∣ (facs₀.prod * ↑u₀).map ι := hu₀.symm ▸ hGC
    rw [Polynomial.map_mul, ← Polynomial.coe_mapRingHom ι,
      ← Multiset.prod_hom facs₀ (Polynomial.mapRingHom ι), Polynomial.coe_mapRingHom ι] at h1
    have hu_map : IsUnit ((↑u₀ : (ℚ[X])[X]).map ι) := by
      rw [← Polynomial.coe_mapRingHom ι]
      exact u₀.isUnit.map (Polynomial.mapRingHom ι)
    exact (IsUnit.dvd_mul_right hu_map).mp h1
  obtain ⟨G', hG'mem, hGG'⟩ :=
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hGirr).exists_mem_multiset_dvd hG_prod
  rcases Multiset.mem_map.mp hG'mem with ⟨g, hg, rfl⟩
  have hgp := hprim_dvd (hCσ_prim σ₀) (UniqueFactorizationMonoid.dvd_of_mem_factors hg)
  have hg_map_irr : Irreducible (g.map ι) :=
    (hgp.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℚ)).mp
      (UniqueFactorizationMonoid.irreducible_of_factor g hg)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (Multiset.mem_toFinset.mpr hG'mem))
  exact hQ_not_dvd j (hj ▸ (hGirr.associated_of_dvd hg_map_irr hGG').symm.dvd.trans hGQ)

/-- **All-Sign Rational Lifted-Triangle Zero Estimate**: no nonzero $P \in (\mathbb{Q}[X])[Y]$
supported on $\mathcal{I}(M, q, 0)$ vanishes on $\Omega_{T_1 + T_2}(a_1, a_2)$. -/
theorem zero_estimate_rat_liftedTri {γ₁ γ₂ : ℚ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, γ₁ ^ k₁ * γ₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0) {M q : ℕ} (hM : 1 ≤ M)
    (hq : 3 ≤ q) {a₁ a₂ T₁ T₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {d₁ d₂ : ℤ}
    (hcard₁ : 2 * M + 1 ≤ (LaurentZero.latticeDiamond a₁ a₂ T₁).card)
    (hcard₂ : 2 * (q * M ^ 2) + 1 ≤ (LaurentZero.latticeDiamond a₁ a₂ T₂).card)
    (hinj_x : Set.InjOn (fun p : ℤ × ℤ ↦ p.1 * d₂ + p.2 * d₁)
      (LaurentZero.latticeDiamond a₁ a₂ (T₁ + T₂) : Set (ℤ × ℤ)))
    (P : (ℚ[X])[X]) (hP_ne : P ≠ 0) (hP_Y : P.natDegree ≤ 2 * M)
    (hP_X : ∀ l, (P.coeff l).natDegree ≤ LaurentZero.liftedTriDeg M q 0 l)
    (hvanish : ∀ p ∈ LaurentZero.latticeDiamond a₁ a₂ (T₁ + T₂),
      P.evalEval ((p.1 * d₂ + p.2 * d₁ : ℤ) : ℚ) (γ₁ ^ p.1 * γ₂ ^ p.2) = 0) :
    False := by
  classical
  let xPt : ℤ × ℤ → ℚ := fun p ↦ ((p.1 * d₂ + p.2 * d₁ : ℤ) : ℚ)
  let yPt : ℤ × ℤ → ℚ := fun p ↦ γ₁ ^ p.1 * γ₂ ^ p.2
  have hyPt_ne : ∀ p, yPt p ≠ 0 := fun p ↦ mul_ne_zero (zpow_ne_zero _ hγ₁) (zpow_ne_zero _ hγ₂)
  have hinj_y : Function.Injective yPt := fun p₁ p₂ heq ↦ by
    have h1 : γ₁ ^ (p₁.1 - p₂.1) * γ₂ ^ (p₁.2 - p₂.2) = 1 := by
      have hmul : γ₁ ^ p₁.1 * (γ₁ ^ p₂.1)⁻¹ * (γ₂ ^ p₁.2 * (γ₂ ^ p₂.2)⁻¹) =
          yPt p₁ * (yPt p₂)⁻¹ := by
        simp only [yPt, mul_inv_rev]
        ring
      rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hγ₁, zpow_add₀ hγ₂, zpow_neg, zpow_neg, hmul,
        heq, mul_inv_cancel₀ (hyPt_ne p₂)]
    obtain ⟨hr, hs⟩ := hindep _ _ h1
    exact Prod.ext (by omega) (by omega)
  have hxPt_add : ∀ p₁ p₂ : ℤ × ℤ, xPt (p₁.1 + p₂.1, p₁.2 + p₂.2) = xPt p₁ + xPt p₂ := fun _ _ ↦ by
    simp only [xPt]
    push_cast
    ring
  have hyPt_add : ∀ p₁ p₂ : ℤ × ℤ, yPt (p₁.1 + p₂.1, p₁.2 + p₂.2) = yPt p₁ * yPt p₂ := fun _ _ ↦ by
    simp only [yPt, zpow_add₀ hγ₁, zpow_add₀ hγ₂]
    ring
  have hT₁_nn : 0 ≤ T₁ := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (LaurentZero.latticeDiamond a₁ a₂ T₁).card)
    have hnn : 0 ≤ a₁ * |(p.1 : ℝ)| + a₂ * |(p.2 : ℝ)| := by positivity
    linarith [(LaurentZero.mem_latticeDiamond ha₁ ha₂).mp hp]
  let Ω₂ := LaurentZero.latticeDiamond a₁ a₂ T₂
  have hinj_x₂ : Set.InjOn xPt (Ω₂ : Set (ℤ × ℤ)) := fun p₁ hp₁ p₂ hp₂ heq ↦
    hinj_x ((LaurentZero.mem_latticeDiamond ha₁ ha₂).mpr
        (by linarith [(LaurentZero.mem_latticeDiamond ha₁ ha₂).mp hp₁]))
      ((LaurentZero.mem_latticeDiamond ha₁ ha₂).mpr
        (by linarith [(LaurentZero.mem_latticeDiamond ha₁ ha₂).mp hp₂])) (Int.cast_injective heq)
  set l₀ : ℕ := P.natTrailingDegree
  obtain ⟨P₁, hP_eq₁⟩ : (Polynomial.X : (ℚ[X])[X]) ^ l₀ ∣ P := Polynomial.X_pow_dvd_iff.mpr
    fun k hk ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
  have hP₁_ne : P₁ ≠ 0 := fun h ↦ hP_ne (by rw [hP_eq₁, h, mul_zero])
  have hP₁_0 : P₁.coeff 0 ≠ 0 := by
    have h : P.coeff l₀ ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP_ne
    have hcoeff := Polynomial.coeff_X_pow_mul P₁ l₀ 0
    rw [zero_add] at hcoeff
    rwa [hP_eq₁, hcoeff] at h
  set A : ℚ[X] := P₁.content
  set P₂ : (ℚ[X])[X] := P₁.primPart
  have hP₁_eq₂ : P₁ = Polynomial.C A * P₂ := P₁.eq_C_content_mul_primPart
  have hA_ne : A ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP₁_ne
  have hP₂_prim : P₂.IsPrimitive := P₁.isPrimitive_primPart
  set Btilde : ℚ[X] := (Polynomial.Bivariate.swap P₂).content
  set Cpoly : (ℚ[X])[X] := Polynomial.Bivariate.swap (Polynomial.Bivariate.swap P₂).primPart
  have hP₂_eq₃ : P₂ = Btilde.map Polynomial.C * Cpoly := by
    have h := congr_arg Polynomial.Bivariate.swap
      (Polynomial.Bivariate.swap P₂).eq_C_content_mul_primPart
    rwa [Polynomial.Bivariate.swap_swap_apply, map_mul, ← Polynomial.Bivariate.swap_map_C Btilde,
      Polynomial.Bivariate.swap_swap_apply] at h
  have hBtilde_ne : Btilde ≠ 0 := fun h0 ↦
    hP₂_prim.ne_zero (by rw [hP₂_eq₃, h0, Polynomial.map_zero, zero_mul])
  have hC_ne : Cpoly ≠ 0 := fun h0 ↦ hP₂_prim.ne_zero (by rw [hP₂_eq₃, h0, mul_zero])
  have hBtilde_0 : Btilde.coeff 0 ≠ 0 := fun h0 ↦ hP₁_0 (by
    rw [hP₁_eq₂, Polynomial.coeff_C_mul, hP₂_eq₃, Polynomial.mul_coeff_zero, Polynomial.coeff_map,
      h0, map_zero, zero_mul, mul_zero])
  have hC_0 : Cpoly.coeff 0 ≠ 0 := fun h0 ↦ hP₁_0 (by
    rw [hP₁_eq₂, Polynomial.coeff_C_mul, hP₂_eq₃, Polynomial.mul_coeff_zero, h0]
    simp)
  have hC_prim : Cpoly.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd] at hP₂_prim ⊢
    exact fun r hr ↦ hP₂_prim r (hr.trans ⟨Btilde.map Polynomial.C, by rw [hP₂_eq₃, mul_comm]⟩)
  set dA : ℕ := A.natDegree
  set eB' : ℕ := Btilde.natDegree
  set e : ℕ := Cpoly.natDegree
  have hsum_deg : l₀ + eB' + e ≤ 2 * M := by
    have hd1 : P.natDegree = l₀ + P₁.natDegree := by
      rw [hP_eq₁, Polynomial.natDegree_mul (pow_ne_zero l₀ Polynomial.X_ne_zero) hP₁_ne,
        Polynomial.natDegree_X_pow]
    have hBmap_ne := (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr hBtilde_ne
    have hd2 : P₁.natDegree = eB' + e := by
      rw [hP₁_eq₂, Polynomial.natDegree_C_mul hA_ne, hP₂_eq₃,
        Polynomial.natDegree_mul hBmap_ne hC_ne,
        Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective Btilde]
    omega
  have hP₂_deg : ∀ l, P₂.coeff l = 0 ∨ ((P₂.coeff l).natDegree : ℤ) + (dA : ℤ) ≤
      (q : ℤ) * (min (l₀ + l) (2 * M - l₀ - l) : ℕ) + (0 : ℤ) := fun l ↦ by
    by_cases h0 : P₂.coeff l = 0
    · exact Or.inl h0
    · right
      have hdeg := hP_X (l₀ + l)
      have hPl : P.coeff (l₀ + l) = A * P₂.coeff l := by
        rw [add_comm l₀ l, hP_eq₁, Polynomial.coeff_X_pow_mul, hP₁_eq₂, Polynomial.coeff_C_mul]
      rw [hPl, Polynomial.natDegree_mul hA_ne h0, LaurentZero.liftedTriDeg_def,
        show 2 * M - (l₀ + l) = 2 * M - l₀ - l by omega] at hdeg
      omega
  have hC_Xdeg : ∀ k ≤ e, Cpoly.coeff k = 0 ∨ ((Cpoly.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
      (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (0 : ℤ) := by
    let f : ℕ → ℤ := fun k ↦ (q : ℤ) * ((l₀ + k : ℕ) : ℤ) - (dA : ℤ)
    let g : ℕ → ℤ := fun k ↦ (q : ℤ) * ((2 * M - l₀ - eB' - k : ℕ) : ℤ) - (dA : ℤ)
    have hf_mono : Monotone f := fun a b hab ↦ by
      have hle : ((l₀ + a : ℕ) : ℤ) ≤ ((l₀ + b : ℕ) : ℤ) := by
        exact_mod_cast Nat.add_le_add_left hab l₀
      have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℤ) q)
      dsimp only [f]
      linarith
    have hg_anti : Antitone g := fun a b hab ↦ by
      have hle : ((2 * M - l₀ - eB' - b : ℕ) : ℤ) ≤ ((2 * M - l₀ - eB' - a : ℕ) : ℤ) := by
        exact_mod_cast Nat.sub_le_sub_left hab (2 * M - l₀ - eB')
      have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℤ) q)
      dsimp only [g]
      linarith
    have hC_mono :=
      PaperLib.NumberTheory.DiophantineApproximation.coeff_natDegree_le_of_mul_map_C_of_monotone
        hBtilde_0 hf_mono (n := e) fun l _ ↦ by
          rw [← hP₂_eq₃]
          rcases hP₂_deg l with hz | hdeg
          · exact Or.inl hz
          · right
            have hmin : ((min (l₀ + l) (2 * M - l₀ - l) : ℕ) : ℤ) ≤ ((l₀ + l : ℕ) : ℤ) := by
              exact_mod_cast min_le_left _ _
            have hmul := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (α := ℤ) q)
            dsimp only [f]
            linarith
    have hC_anti :=
      PaperLib.NumberTheory.DiophantineApproximation.coeff_natDegree_le_of_mul_map_C_of_antitone
        hBtilde_ne (le_rfl : Cpoly.natDegree ≤ e) hg_anti fun k _ ↦ by
          rw [← hP₂_eq₃]
          change P₂.coeff (k + eB') = 0 ∨ _
          rcases hP₂_deg (k + eB') with hz | hdeg
          · exact Or.inl hz
          · right
            have hmin : ((min (l₀ + (k + eB')) (2 * M - l₀ - (k + eB')) : ℕ) : ℤ) ≤
                ((2 * M - l₀ - eB' - k : ℕ) : ℤ) := by
              exact_mod_cast (min_le_right (l₀ + (k + eB')) (2 * M - l₀ - (k + eB'))).trans_eq
                (by omega)
            have hmul := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (α := ℤ) q)
            dsimp only [g]
            linarith
    intro k hk
    by_cases hck : Cpoly.coeff k = 0
    · exact Or.inl hck
    · right
      rcases le_total (l₀ + k) (2 * M - l₀ - eB' - k) with hmin | hmin
      · rw [min_eq_left hmin]
        have h1 := (hC_mono k hk).resolve_left hck
        dsimp only [f] at h1
        omega
      · rw [min_eq_right hmin]
        have h1 := (hC_anti k hk).resolve_left hck
        dsimp only [g] at h1
        omega
  have hdA_le : dA ≤ q * M := by
    have h0 := (hC_Xdeg 0 (Nat.zero_le e)).resolve_left hC_0
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have hmin_z : ((min (l₀ + 0) (2 * M - l₀ - eB' - 0) : ℕ) : ℤ) ≤ (M : ℤ) := by omega
    nlinarith
  have hbad_pair : ∀ σ, ((Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) ∪
      (Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0)).card ≤ dA + eB' := fun σ ↦
    (Finset.card_union_le _ _).trans (add_le_add
      (card_filter_eval_eq_zero_le Ω₂ (fun z ↦ xPt σ + xPt z)
        (fun z₁ hz₁ z₂ hz₂ h ↦ hinj_x₂ hz₁ hz₂ (add_left_cancel h)) hA_ne)
      (card_filter_eval_eq_zero_le Ω₂ (fun z ↦ yPt σ * yPt z)
        (fun _ _ _ _ h ↦ hinj_y (mul_left_cancel₀ (hyPt_ne σ) h)) hBtilde_ne))
  rcases Nat.eq_zero_or_pos e with he0 | he_pos
  · have hC_const := Polynomial.eq_C_of_natDegree_eq_zero he0
    have hC0_deg0 := Polynomial.natDegree_eq_zero_of_isUnit
      ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hC_prim) _ ⟨1, by rw [mul_one, ← hC_const]⟩)
    set cC : ℚ := (Cpoly.coeff 0).coeff 0
    have hcC_ne : cC ≠ 0 := fun h ↦ hC_0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hC0_deg0, show (Cpoly.coeff 0).coeff 0 = 0 from h,
        map_zero])
    obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp
      (by omega : 0 < (LaurentZero.latticeDiamond a₁ a₂ T₁).card)
    have hsub : Ω₂ ⊆ (Ω₂.filter fun z ↦ A.eval (xPt σ₀ + xPt z) = 0) ∪
        (Ω₂.filter fun z ↦ Btilde.eval (yPt σ₀ * yPt z) = 0) := fun z hz ↦ by
      have hv := hvanish (σ₀.1 + z.1, σ₀.2 + z.2)
        (LaurentZero.add_mem_latticeDiamond ha₁ ha₂ hσ₀ hz)
      change P.evalEval (xPt (σ₀.1 + z.1, σ₀.2 + z.2))
        (yPt (σ₀.1 + z.1, σ₀.2 + z.2)) = 0 at hv
      rw [hxPt_add, hyPt_add, hP_eq₁, hP₁_eq₂, hP₂_eq₃, hC_const,
        Polynomial.eq_C_of_natDegree_eq_zero hC0_deg0] at hv
      simp only [Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X,
        Polynomial.evalEval_C, Polynomial.evalEval_map_C, Polynomial.eval_C] at hv
      have hynz := pow_ne_zero l₀ (mul_ne_zero (hyPt_ne σ₀) (hyPt_ne z))
      rcases mul_eq_zero.mp hv with h1 | h2
      · exact absurd h1 hynz
      · rcases mul_eq_zero.mp h2 with h21 | h22
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h21⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hz, (mul_eq_zero.mp h22).resolve_right hcC_ne⟩)
    have htot := (Finset.card_le_card hsub).trans (hbad_pair σ₀)
    nlinarith
  · obtain ⟨S₁', hS₁'_sub, hS₁'_card⟩ :=
      Finset.exists_subset_card_eq (by omega : e + 1 ≤ (LaurentZero.latticeDiamond a₁ a₂ T₁).card)
    obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁'.card)
    set Cσ : (ℤ × ℤ) → (ℚ[X])[X] := fun σ ↦
      PaperLib.NumberTheory.DiophantineApproximation.translateBivar (xPt σ) (yPt σ) Cpoly
    have hCσ_Xdeg : ∀ σ, ∀ k ≤ e, (Cσ σ).coeff k = 0 ∨
        (((Cσ σ).coeff k).natDegree : ℤ) + (dA : ℤ) ≤
          (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (0 : ℤ) := fun σ k hk ↦ by
      rcases hC_Xdeg k hk with hz | hdeg
      · exact Or.inl (by simp [Cσ, hz])
      · exact Or.inr (by
          rwa [PaperLib.NumberTheory.DiophantineApproximation.natDegree_coeff_translateBivar
            (hyPt_ne σ) Cpoly k])
    obtain ⟨Q, μ, hQ_eq, hQ_deg, hres_ne⟩ := exists_coprime_translate_linComb_rat xPt hγ₁ hγ₂
      hindep Cpoly hC_prim hC_ne hC_0 S₁' hS₁'_card σ₀ hσ₀
    have hQ_Xdeg : ∀ k ≤ e, Q.coeff k = 0 ∨ ((Q.coeff k).natDegree : ℤ) + (dA : ℤ) ≤
        (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) + (0 : ℤ) := fun k hk ↦ by
      by_cases hzk : Q.coeff k = 0
      · exact Or.inl hzk
      · right
        have hsum_eq : Q.coeff k = ∑ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k := by
          simp only [hQ_eq, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
          rfl
        rw [hsum_eq] at hzk ⊢
        let B : ℤ := (q : ℤ) * (min (l₀ + k) (2 * M - l₀ - eB' - k) : ℕ) - (dA : ℤ)
        have hterm : ∀ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k = 0 ∨
            ((Polynomial.C (μ σ) * (Cσ σ).coeff k).natDegree : ℤ) ≤ B := fun σ _ ↦ by
          rcases eq_or_ne (μ σ) 0 with hμ0 | hμ0
          · exact Or.inl (by simp [hμ0])
          · rcases hCσ_Xdeg σ k hk with h0 | hdeg
            · exact Or.inl (by simp [h0])
            · right
              rw [Polynomial.natDegree_C_mul hμ0]
              linarith
        have hB0 : 0 ≤ B := by
          obtain ⟨σ, hσ, hnz⟩ : ∃ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hzk (Finset.sum_eq_zero hall)
          have h1 := (hterm σ hσ).resolve_left hnz
          omega
        have hnat : (∑ σ ∈ S₁', Polynomial.C (μ σ) * (Cσ σ).coeff k).natDegree ≤ B.toNat := by
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ hσ ↦ ?_)
          rcases hterm σ hσ with hz | hle
          · simp [hz]
          · dsimp only [Function.comp_apply]
            omega
        omega
    have hres_deg : (Polynomial.resultant (Cσ σ₀) Q e e).natDegree + (e + 1) * (dA + eB') ≤
        2 * (q * M ^ 2) := by
      simpa only [mul_zero, add_zero] using
        LaurentZero.sylvester_natDegree_le hM hq he_pos hsum_deg (hCσ_Xdeg σ₀) hQ_Xdeg hres_ne
    let badZ := Ω₂.filter fun z ↦
      ∃ σ ∈ S₁', A.eval (xPt σ + xPt z) = 0 ∨ Btilde.eval (yPt σ * yPt z) = 0
    have hbadZ_card : badZ.card ≤ (e + 1) * (dA + eB') := by
      have hsub : badZ ⊆ S₁'.biUnion fun σ ↦
          (Ω₂.filter fun z ↦ A.eval (xPt σ + xPt z) = 0) ∪
            (Ω₂.filter fun z ↦ Btilde.eval (yPt σ * yPt z) = 0) := fun z hz ↦ by
        rcases Finset.mem_filter.mp hz with ⟨hz2, σ, hσ, hA0 | hB0⟩
        · exact Finset.mem_biUnion.mpr
            ⟨σ, hσ, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz2, hA0⟩)⟩
        · exact Finset.mem_biUnion.mpr
            ⟨σ, hσ, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz2, hB0⟩)⟩
      refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_sum fun σ _ ↦ hbad_pair σ).trans_eq ?_
      rw [Finset.sum_const, hS₁'_card, smul_eq_mul]
    obtain ⟨p_bez, q_bez, _, _, hbez_eq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (Cσ σ₀) Q
      (PaperLib.NumberTheory.DiophantineApproximation.natDegree_translateBivar
        (hyPt_ne σ₀) Cpoly).le hQ_deg.le (Or.inl (by omega))
    have hgood_sub : Ω₂ \ badZ ⊆
        Ω₂.filter fun z ↦ (Polynomial.resultant (Cσ σ₀) Q e e).eval (xPt z) = 0 := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      refine Finset.mem_filter.mpr ⟨hz.1, ?_⟩
      have hCσ_zero : ∀ σ ∈ S₁', (Cσ σ).evalEval (xPt z) (yPt z) = 0 := fun σ hσ ↦ by
        have hnotbad : ¬ (A.eval (xPt σ + xPt z) = 0 ∨ Btilde.eval (yPt σ * yPt z) = 0) :=
          fun h ↦ hz.2 (Finset.mem_filter.mpr ⟨hz.1, σ, hσ, h⟩)
        have hv := hvanish (σ.1 + z.1, σ.2 + z.2)
          (LaurentZero.add_mem_latticeDiamond ha₁ ha₂ (hS₁'_sub hσ) hz.1)
        change P.evalEval (xPt (σ.1 + z.1, σ.2 + z.2))
          (yPt (σ.1 + z.1, σ.2 + z.2)) = 0 at hv
        rw [hxPt_add, hyPt_add, hP_eq₁, hP₁_eq₂, hP₂_eq₃] at hv
        simp only [Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X,
          Polynomial.evalEval_C, Polynomial.evalEval_map_C] at hv
        have hynz := pow_ne_zero l₀ (mul_ne_zero (hyPt_ne σ) (hyPt_ne z))
        have hBC := (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hynz)).resolve_left
          fun h ↦ hnotbad (Or.inl h)
        have hC0 := (mul_eq_zero.mp hBC).resolve_left fun h ↦ hnotbad (Or.inr h)
        rwa [add_comm (xPt σ) (xPt z),
          ← PaperLib.NumberTheory.DiophantineApproximation.evalEval_translateBivar] at hC0
      have hQ_zero : Q.evalEval (xPt z) (yPt z) = 0 := by
        rw [hQ_eq, evalBivar_sum_rat]
        exact Finset.sum_eq_zero fun σ hσ ↦ by
          rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C, hCσ_zero σ hσ,
            mul_zero]
      have hres_eval := congr_arg (fun F ↦ F.evalEval (xPt z) (yPt z)) hbez_eq
      rw [Polynomial.evalEval_add, Polynomial.evalEval_mul, Polynomial.evalEval_mul,
        Polynomial.evalEval_C, hCσ_zero σ₀ hσ₀, hQ_zero, zero_mul, zero_mul,
        add_zero] at hres_eval
      exact hres_eval.symm
    have hgood_card : (Ω₂ \ badZ).card ≤ (Polynomial.resultant (Cσ σ₀) Q e e).natDegree :=
      (Finset.card_le_card hgood_sub).trans (card_filter_eval_eq_zero_le Ω₂ xPt hinj_x₂ hres_ne)
    have hsplit : (Ω₂ \ badZ).card + badZ.card = Ω₂.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Ω₂)
    have hcard₂' : 2 * (q * M ^ 2) + 1 ≤ Ω₂.card := hcard₂
    omega

private theorem exists_det_ne_zero_of_row_linearIndependent_rat {α : Type*} {Ω : Finset α} {N : ℕ}
    (rowVec : Fin N → (↥Ω → ℚ)) (hli_row : LinearIndependent ℚ rowVec) :
    ∃ pts : Fin N → ↥Ω, Function.Injective pts ∧
      (Matrix.of fun i j : Fin N ↦ rowVec i (pts j)).det ≠ 0 := by
  classical
  let A : Matrix (↥Ω) (Fin N) ℚ := Matrix.of fun z i ↦ rowVec i z
  have hkerA : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun c hc ↦ funext (Fintype.linearIndependent_iff.mp hli_row c (by
      funext z
      have hz : ∑ i : Fin N, rowVec i z * c i = 0 := congr_fun (LinearMap.mem_ker.mp hc) z
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
        (Finset.sum_congr rfl fun i _ ↦ mul_comm (c i) (rowVec i z)).trans hz))
  have hrangeAT : LinearMap.range Aᵀ.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← Matrix.rank, Matrix.rank_transpose, Matrix.rank,
      LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hkerA), Module.finrank_fin_fun])
  let r : ↥Ω → (Fin N → ℚ) := fun z i ↦ rowVec i z
  have hspan_r : Submodule.span ℚ (Set.range r) = ⊤ := by
    rw [← hrangeAT]
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨z, hz⟩ ↦
      ⟨Pi.single z 1, hz ▸ funext fun i ↦ by simp [A, r]⟩) fun _ ⟨w, hw⟩ ↦ ?_
    have hvec : Aᵀ.mulVecLin w = ∑ z : ↥Ω, w z • r z := funext fun i ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, r]
      exact Finset.sum_congr rfl fun z _ ↦ mul_comm (rowVec i z) (w z)
    exact hw ▸ hvec ▸ Submodule.sum_mem _ fun z _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)
  obtain ⟨S, hS_sub, hspanS, hliS⟩ := exists_linearIndependent ℚ (Set.range r)
  rw [hspan_r] at hspanS
  let T : Finset (Fin N → ℚ) := (Finset.univ.image r).filter (· ∈ S)
  have hT_coe : (T : Set (Fin N → ℚ)) = S := by
    ext v
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨by simpa using hS_sub hv, hv⟩⟩
  have hliT : LinearIndependent ℚ (fun v : ↥T ↦ (v : Fin N → ℚ)) :=
    hliS.comp (fun v : ↥T ↦ (⟨v.1, hT_coe ▸ v.2⟩ : ↥S))
      fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : ↥S → Fin N → ℚ) h)
  have hspanT : ⊤ ≤ Submodule.span ℚ (Set.range (fun v : ↥T ↦ (v : Fin N → ℚ))) := by
    rw [Subtype.range_coe_subtype]
    change ⊤ ≤ Submodule.span ℚ (T : Set (Fin N → ℚ))
    rw [hT_coe, hspanS]
  have hT_card : T.card = N := by
    have h := Module.finrank_eq_card_basis (Module.Basis.mk hliT hspanT)
    rw [Module.finrank_fin_fun, Fintype.card_coe] at h
    exact h.symm
  let eT : Fin N ≃ ↥T := (T.equivFinOfCardEq hT_card).symm
  choose pts hpts using fun j : Fin N ↦
    hS_sub (hT_coe ▸ (Finset.mem_coe.mpr (eT j).2 : ((eT j).1 : Fin N → ℚ) ∈ (T : Set _)))
  have hli_pts : LinearIndependent ℚ (fun j : Fin N ↦ r (pts j)) :=
    (show (fun j : Fin N ↦ r (pts j)) = (fun v : ↥T ↦ (v : Fin N → ℚ)) ∘ eT from
      funext fun j ↦ funext fun i ↦ congr_fun (hpts j) i) ▸ hliT.comp eT eT.injective
  refine ⟨pts, fun _ _ h ↦ hli_pts.injective (congr_arg r h), fun h0 ↦ ?_⟩
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli_pts v (by
    funext i
    have hi : ∑ j : Fin N, rowVec i (pts j) * v j = 0 := congr_fun hv_zero i
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, r] using
      (Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) (rowVec i (pts j))).trans hi)))

/-- **All-Sign Rational Nonzero Interpolation Determinant**: existence of $N$ distinct points in
$\Omega_{T_1 + T_2}(a_1, a_2)$ with nonzero Baker-binomial determinant over $\mathbb{Q}$. -/
theorem exists_rat_nonzero_interp_det {γ₁ γ₂ : ℚ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hindep : ∀ k₁ k₂ : ℤ, γ₁ ^ k₁ * γ₂ ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0) {M q : ℕ} (hM : 1 ≤ M)
    (hq : 3 ≤ q) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) {d₁ d₂ : ℤ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hcop : Int.gcd d₁ d₂ = 1) {T₁ T₂ : ℝ}
    (hcard₁ : 2 * M + 1 ≤ (LaurentZero.latticeDiamond a₁ a₂ T₁).card)
    (hcard₂ : 2 * (q * M ^ 2) + 1 ≤ (LaurentZero.latticeDiamond a₁ a₂ T₂).card)
    (h2T : 2 * (T₁ + T₂) < (d₁ : ℝ) * a₁ + (d₂ : ℝ) * a₂)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0)) :
    ∃ pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ,
      Function.Injective pts ∧ (∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ (T₁ + T₂)) ∧
      (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
            (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
          (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det ≠ 0 := by
  classical
  have hinj_x := LaurentZero.injOn_linComb_latticeDiamond ha₁ ha₂ hd₁ hd₂ hcop h2T
  let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
  let Ω : Finset (ℤ × ℤ) := LaurentZero.latticeDiamond a₁ a₂ (T₁ + T₂)
  let rowVec : Fin N → (↥Ω → ℚ) := fun i z ↦
    (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
        (((z.1.1 * d₂ + z.1.2 * d₁ : ℤ) : ℚ)) * (γ₁ ^ z.1.1 * γ₂ ^ z.1.2) ^ (idx i).1.2
  have hli_row : LinearIndependent ℚ rowVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P : (ℚ[X])[X] := ∑ i : Fin N, Polynomial.C (Polynomial.C (c i) *
      Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1) * Polynomial.X ^ (idx i).1.2
    have hP_Y : P.natDegree ≤ 2 * M :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ by
        dsimp only [Function.comp_apply]
        have hmem := (LaurentZero.mem_liftedTriSet.mp (idx i).2).1
        exact Polynomial.natDegree_mul_le.trans
          ((add_le_add (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le _)).trans
            (by omega)))
    have hP_X : ∀ l, (P.coeff l).natDegree ≤ LaurentZero.liftedTriDeg M q 0 l := fun l ↦ by
      simp only [P, Polynomial.finsetSum_coeff]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hl
      · subst hl
        rw [mul_one]
        have hkle := (LaurentZero.mem_liftedTriSet.mp (idx i).2).2
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, TauCeti.natDegree_multichoose_X_add_one ((idx i).1.1)]
        omega
      · simp
    have hvan : ∀ p ∈ Ω,
        P.evalEval ((p.1 * d₂ + p.2 * d₁ : ℤ) : ℚ) (γ₁ ^ p.1 * γ₂ ^ p.2) = 0 := by
      intro p hp
      simp only [P, evalBivar_sum_rat]
      have hterm : ∀ i : Fin N,
          (Polynomial.C (Polynomial.C (c i) *
            Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1) *
              Polynomial.X ^ (idx i).1.2).evalEval
            ((p.1 * d₂ + p.2 * d₁ : ℤ) : ℚ) (γ₁ ^ p.1 * γ₂ ^ p.2) = c i * rowVec i ⟨p, hp⟩ :=
        fun i ↦ by
          rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
            Polynomial.evalEval_X, Polynomial.eval_mul, Polynomial.eval_C]
          simp only [rowVec, mul_assoc]
      simp_rw [hterm]
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
        congr_fun hc ⟨p, hp⟩
    have hP0 : P = 0 := by
      by_contra hPne
      exact zero_estimate_rat_liftedTri hγ₁ hγ₂ hindep hM hq ha₁ ha₂ hcard₁ hcard₂ hinj_x
        P hPne hP_Y hP_X hvan
    by_contra hne
    push Not at hne
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ c i ≠ 0
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨imax, himax_mem, himax_ge⟩ := Finset.exists_max_image S (fun i ↦ (idx i).1.1)
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let kmax := (idx imax).1.1
    let lmax := (idx imax).1.2
    have hcoeff0 : (P.coeff lmax).coeff kmax = 0 := by
      rw [hP0, Polynomial.coeff_zero, Polynomial.coeff_zero]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hcoeff0
    rw [Finset.sum_eq_single imax] at hcoeff0
    · simp only [lmax, ↓reduceIte, mul_one, Polynomial.coeff_C_mul] at hcoeff0
      have hdeg := TauCeti.natDegree_multichoose_X_add_one kmax
      have hne_q : Ring.multichoose (Polynomial.X + 1 : ℚ[X]) kmax ≠ 0 :=
        Polynomial.degree_ne_bot.mp (by
          rw [TauCeti.degree_multichoose_X_add_one]
          exact WithBot.coe_ne_bot)
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne_q
      rw [Polynomial.leadingCoeff, hdeg] at hlc
      exact mul_ne_zero (Finset.mem_filter.mp himax_mem).2 hlc hcoeff0
    · intro i _ hi_ne
      split_ifs with hl
      · rw [mul_one, Polynomial.coeff_C_mul]
        by_cases hci : c i = 0
        · simp [hci]
        · have hk_le := himax_ge i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
          have hk_ne : (idx i).1.1 ≠ kmax := fun hk_eq ↦
            hi_ne (idx.injective (Subtype.ext (Prod.ext hk_eq hl.symm)))
          have hdeg := TauCeti.natDegree_multichoose_X_add_one (idx i).1.1
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  obtain ⟨pts', hpts'_inj, hB_det⟩ :=
    exists_det_ne_zero_of_row_linearIndependent_rat rowVec hli_row
  refine ⟨fun j ↦ (pts' j).1, fun _ _ h ↦ hpts'_inj (Subtype.ext h), fun j ↦ (pts' j).2, ?_⟩
  let scale : Fin N → ℚ := fun j ↦ (γ₁ ^ (pts' j).1.1 * γ₂ ^ (pts' j).1.2) ^ (-(M : ℤ))
  have hscale_ne : ∀ j, scale j ≠ 0 := fun j ↦
    zpow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ hγ₁) (zpow_ne_zero _ hγ₂))
  let B : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ rowVec i (pts' j)
  have hmat_eq : (Matrix.of fun i j : Fin N ↦
        (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
            ((((pts' j).1.1 * d₂ + (pts' j).1.2 * d₁ : ℤ) : ℚ)) *
          (γ₁ ^ (pts' j).1.1 * γ₂ ^ (pts' j).1.2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))) =
      Matrix.of fun i j : Fin N ↦ scale j * B i j := Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply, B, rowVec, scale]
    let y : ℚ := γ₁ ^ (pts' j).1.1 * γ₂ ^ (pts' j).1.2
    have hy : y ≠ 0 := mul_ne_zero (zpow_ne_zero _ hγ₁) (zpow_ne_zero _ hγ₂)
    rw [show y ^ (((idx i).1.2 : ℤ) - (M : ℤ)) = y ^ (-(M : ℤ)) * y ^ (idx i).1.2 by
      rw [← zpow_natCast y (idx i).1.2, ← zpow_add₀ hy, neg_add_eq_sub]]
    ring
  dsimp only
  rw [hmat_eq, Matrix.det_mul_row scale B]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hscale_ne j) hB_det

/-! ### Part 2: Clamped Lattice Diamonds, Place Decomposition, and Determinant Bound -/

/-- **Clamped Weight Invariance of Lattice Diamonds**: $\Omega_T(a_1, a_2) =
\Omega_T(\min(a_1, T + 1), \min(a_2, T + 1))$ for $a_1, a_2 > 0$ and $T \ge 0$. -/
theorem latticeDiamond_eq_clamped {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T) :
    LaurentZero.latticeDiamond a₁ a₂ T =
      LaurentZero.latticeDiamond (min a₁ (T + 1)) (min a₂ (T + 1)) T := by
  have hc₁ : 0 < min a₁ (T + 1) := lt_min ha₁ (by linarith)
  have hc₂ : 0 < min a₂ (T + 1) := lt_min ha₂ (by linarith)
  ext p
  rw [LaurentZero.mem_latticeDiamond ha₁ ha₂, LaurentZero.mem_latticeDiamond hc₁ hc₂]
  refine ⟨fun h ↦ by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left a₁ (T + 1)) (abs_nonneg (p.1 : ℝ))
    have h2 := mul_le_mul_of_nonneg_right (min_le_left a₂ (T + 1)) (abs_nonneg (p.2 : ℝ))
    linarith, fun h ↦ ?_⟩
  have hcoord : ∀ {a b : ℝ} {r s : ℤ}, 0 < b →
      min a (T + 1) * |(r : ℝ)| + min b (T + 1) * |(s : ℝ)| ≤ T →
      a * |(r : ℝ)| = min a (T + 1) * |(r : ℝ)| := fun {a b r s} hb hsum ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
      have hnn : 0 ≤ min b (T + 1) * |(s : ℝ)| :=
        mul_nonneg (lt_min hb (by linarith)).le (abs_nonneg _)
      have hle : a ≤ T + 1 := by
        by_contra hgt
        push Not at hgt
        rw [min_eq_right hgt.le] at hsum
        nlinarith
      rw [min_eq_left hle]
  rw [hcoord ha₂ h,
    hcoord ha₁ (by linarith : min a₂ (T + 1) * |(p.2 : ℝ)| + min a₁ (T + 1) * |(p.1 : ℝ)| ≤ T)]
  exact h

/-- Strict positivity of `clampedHolderK4 M q a₁ a₂ T` for $a_1, a_2 > 0$ and $T \ge 0$. -/
theorem clampedHolderK4_pos (M q : ℕ) {a₁ a₂ T : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T) :
    0 < clampedHolderK4 M q a₁ a₂ T := by
  dsimp only [clampedHolderK4]
  have hc₁ : 0 < min a₁ (T + 1) := lt_min ha₁ (by linarith)
  have hc₂ : 0 < min a₂ (T + 1) := lt_min ha₂ (by linarith)
  have hR : 0 < T + (min a₁ (T + 1) + min a₂ (T + 1)) / 2 := by linarith
  have hL : 0 < 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3) := by positivity
  positivity

/-- Skew-weight stabilization of `clampedHolderK4` once $a_2 \ge T + 1$. -/
theorem clampedHolderK4_eq_of_ge_right (M q : ℕ) (a₁ : ℝ) {a₂ T : ℝ} (ha₂ : T + 1 ≤ a₂) :
    clampedHolderK4 M q a₁ a₂ T = clampedHolderK4 M q a₁ (T + 1) T := by
  dsimp only [clampedHolderK4]
  rw [min_eq_right ha₂, min_self]

/-- Closed ground enclosure $1 < \mathrm{clampedHolderK4}(1, 3, 1, 1, 1) < 5$. -/
theorem clampedHolderK4_ground_bounds :
    1 < clampedHolderK4 1 3 1 1 1 ∧ clampedHolderK4 1 3 1 1 1 < 5 := by
  have hpos := clampedHolderK4_pos 1 3 zero_lt_one zero_lt_one zero_le_one
  let L43 : ℝ := 9 / 35 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ ((10 : ℝ) / 3) +
    6 / 7 * (((1 : ℕ) : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
  have hK_eq : clampedHolderK4 1 3 1 1 1 =
      L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (1 * 1))) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    dsimp only [clampedHolderK4]
    rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 1 + 1)]
    norm_num [L43]
  have h32_gt : (1 : ℝ) < (3 / 2 : ℝ) ^ ((7 : ℝ) / 3) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have h32_lt : (3 / 2 : ℝ) ^ ((7 : ℝ) / 3) < 3 := by
    have hp : ((3 / 2 : ℝ) ^ ((7 : ℝ) / 3)) ^ (3 : ℕ) < (3 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ ((7 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hge
    push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num) hge 3]
  have hL_gt : 1 < L43 := by
    norm_num [L43] at h32_gt ⊢
    linarith
  have hL_lt : L43 < 4 := by
    norm_num [L43] at h32_lt ⊢
    linarith
  have hpow4 : (clampedHolderK4 1 3 1 1 1) ^ (4 : ℕ) = L43 ^ (3 : ℕ) * (128 / 15 : ℝ) := by
    rw [hK_eq, mul_pow, mul_pow, ← Real.rpow_natCast (L43 ^ ((3 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast ((2 / (15 * (1 * 1)) : ℝ) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
    ring
  refine ⟨by
    by_contra hle
    push Not at hle
    have hp4 := pow_le_one₀ hpos.le hle (n := 4)
    have hL3 := one_lt_pow₀ hL_gt (by norm_num : 3 ≠ 0)
    rw [hpow4] at hp4
    nlinarith, by
    by_contra hge
    push Not at hge
    have hp4 := pow_le_pow_left₀ (by norm_num) hge 4
    have hL3 := pow_lt_pow_left₀ hL_lt (by linarith) (by norm_num : 3 ≠ 0)
    rw [hpow4] at hp4
    nlinarith⟩

private theorem padicValRat_eq_neg_log_adicAbv {E : IntermediateField ℚ ℝ} [NumberField E]
    (hfin : Module.finrank ℚ E = 1) {p : ℕ} (hp : p.Prime) {Δ : ℚ} (hΔ : Δ ≠ 0) :
    ∃ vp : HeightOneSpectrum (𝓞 E), (padicValRat p Δ : ℝ) * Real.log p =
      -Real.log (NumberField.HeightOneSpectrum.adicAbv E vp (algebraMap ℚ E Δ)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_isp : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  obtain ⟨𝔭, hprime, hover⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E)))
  let _ := hprime
  let _ := hover
  let vp : HeightOneSpectrum (𝓞 E) := TauCeti.NumberField.heightOneSpectrumOfLiesOver p 𝔭
  have hfinZ : Module.finrank ℤ (𝓞 E) = 1 := (NumberField.RingOfIntegers.rank E).trans hfin
  have hsum : ∑ q : (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = 1 := by
    simpa [hfinZ] using Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 E)
  have hle1 : vp.asIdeal.ramificationIdx ℤ * vp.asIdeal.inertiaDeg ℤ ≤ 1 := by
    have h := Finset.single_le_sum
      (f := fun q : (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E) ↦
        q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨𝔭, ⟨hprime, hover⟩⟩)
    simpa [vp, hsum] using h
  have hr_pos := vp.asIdeal.ramificationIdx_pos ℤ
  have hi_pos := vp.asIdeal.inertiaDeg_pos ℤ
  have he1 : vp.asIdeal.ramificationIdx ℤ = 1 := by nlinarith
  have hf1 : vp.asIdeal.inertiaDeg ℤ = 1 := by nlinarith
  let vpZ : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, hp_isp, by simp [hp.ne_zero]⟩
  let _ : vp.asIdeal.LiesOver vpZ.asIdeal := ⟨by simpa [vp, vpZ] using hover.over⟩
  have hvpZ_p : vpZ.valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
    change vpZ.valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_if_neg vpZ hpZ.ne_zero]
    have hspan : (Ideal.span {(p : ℤ)} : Ideal ℤ) = vpZ.asIdeal := rfl
    rw [hspan, Associates.count_self vpZ.associates_irreducible]
    simp
  have hvpZ_nat : ∀ {n : ℕ}, n ≠ 0 →
      vpZ.valuation ℚ (n : ℚ) = WithZero.exp (-(multiplicity p n : ℤ)) := fun {n} hn ↦ by
    set k := multiplicity p n
    obtain ⟨m, hm⟩ : p ^ k ∣ n := (multiplicity_dvd_iff_le (p := p) hn).mpr le_rfl
    have hm_ndvd : ¬ ((p : ℤ) ∣ (m : ℤ)) := fun hd ↦ by
      obtain ⟨w, hw⟩ := Int.natCast_dvd_natCast.mp hd
      have hpow : p ^ (k + 1) ∣ n := ⟨w, by
        rw [hm, hw, pow_succ]
        ring⟩
      have hle := (multiplicity_dvd_iff_le (p := p) hn).mp hpow
      omega
    have hm_not_mem : (m : ℤ) ∉ vpZ.asIdeal := fun hmem ↦
      hm_ndvd (Ideal.mem_span_singleton.mp hmem)
    have hvm : vpZ.valuation ℚ (m : ℚ) = 1 := by
      change vpZ.valuation ℚ (algebraMap ℤ ℚ (m : ℤ)) = 1
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hm_not_mem
    have hnQ : (n : ℚ) = (p : ℚ) ^ k * (m : ℚ) := by exact_mod_cast hm
    rw [hnQ, map_mul, map_pow, hvm, mul_one, hvpZ_p, ← WithZero.exp_nsmul]
    simp
  have hvpZ_int : ∀ {z : ℤ}, z ≠ 0 →
      vpZ.valuation ℚ (z : ℚ) = WithZero.exp (-(padicValInt p z : ℤ)) := fun {z} hz ↦ by
    have h1 : vpZ.valuation ℚ (z : ℚ) = vpZ.valuation ℚ ((z.natAbs : ℕ) : ℚ) := by
      rcases Int.natAbs_eq z with h | h
      · conv_lhs => rw [h]
        rw [Int.cast_natCast]
      · conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
    rw [h1, hvpZ_nat (Int.natAbs_ne_zero.mpr hz)]
    rfl
  have hval_Δ : vp.valuation E (algebraMap ℚ E Δ) = WithZero.exp (-(padicValRat p Δ)) := by
    have hlies := HeightOneSpectrum.valuation_liesOver (A := ℤ) (K := ℚ) (L := E) (B := 𝓞 E)
      vpZ vp Δ
    rw [he1, pow_one] at hlies
    rw [← hlies]
    conv_lhs => rw [← Rat.num_div_den Δ]
    rw [map_div₀, hvpZ_int (Rat.num_ne_zero.mpr hΔ), hvpZ_nat Δ.den_nz, ← WithZero.exp_sub,
      padicValRat_def]
    congr 1
    ring
  have hnorm : Ideal.absNorm vp.asIdeal = p := by
    have h := (Ideal.pow_inertiaDeg p vp.asIdeal).symm
    rwa [hf1, pow_one] at h
  refine ⟨vp, ?_⟩
  rw [NumberField.HeightOneSpectrum.log_adicAbv, hval_Δ, WithZero.log_exp, Int.cast_neg, hnorm]
  ring

/-- **Sharp Split-Axis Rational Product-Formula Valuation Bound**: $v_p(\Delta) \log p$ is bounded
by the Chebyshev-Stirling term plus $4 K_{4,\mathrm{clamped}}$ at $\tilde{a}_i = \min(a_i, T + 1)$.
-/
theorem padicValRat_interp_det_le {p M q : ℕ} (hp : p.Prime) (hM : 1 ≤ M) (hq : 1 ≤ q)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    {a₁ a₂ T B_cheb : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hT : 0 ≤ T) (hB : 0 < B_cheb) {γ₁ γ₂ : ℚ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hht₁ : Height.logHeight₁ γ₁ ≤ a₁)
    (hht₂ : Height.logHeight₁ γ₂ ≤ a₂) {d₁ d₂ : ℤ}
    {pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ} (hpts_inj : Function.Injective pts)
    (hpts_mem : ∀ j, pts j ∈ LaurentZero.latticeDiamond a₁ a₂ T)
    (hx_le : ∀ j, |(((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℝ)| ≤ B_cheb)
    (hdet : (Matrix.of fun i j : Fin (LaurentZero.liftedTriSet M q 0).card ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
          (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det ≠ 0) :
    let N : ℕ := (LaurentZero.liftedTriSet M q 0).card
    let sum_k : ℝ := ∑ u ∈ LaurentZero.liftedTriSet M q 0, (u.1 : ℝ)
    let a_tilde₁ : ℝ := min a₁ (T + 1)
    let a_tilde₂ : ℝ := min a₂ (T + 1)
    let R_tilde : ℝ := T + (a_tilde₁ + a_tilde₂) / 2
    let L43 : ℝ := 9 / 35 * (q : ℝ) * (M : ℝ) ^ ((10 : ℝ) / 3) +
      6 / 7 * ((M : ℝ) + 1 / 2) ^ ((7 : ℝ) / 3)
    let K4_clamped : ℝ :=
      L43 ^ ((3 : ℝ) / 4) * (2 / (15 * (a_tilde₁ * a_tilde₂))) ^ ((1 : ℝ) / 4) *
        R_tilde ^ ((3 : ℝ) / 2)
    (padicValRat p (Matrix.of fun i j : Fin N ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
          (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det : ℝ) * Real.log p ≤
      (sum_k * Real.log (B_cheb / 2) -
        (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
          (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2) +
      4 * K4_clamped := by
  classical
  intro N sum_k a_tilde₁ a_tilde₂ R_tilde L43 K4_clamped
  have hac₁ : 0 < a_tilde₁ := lt_min ha₁ (by linarith)
  have hac₂ : 0 < a_tilde₂ := lt_min ha₂ (by linarith)
  let γc₁ : ℚ := if a₁ ≤ T + 1 then γ₁ else 1
  let γc₂ : ℚ := if a₂ ≤ T + 1 then γ₂ else 1
  have hclamp_prop : ∀ {a : ℝ} {γ : ℚ}, 0 < a → γ ≠ 0 → Height.logHeight₁ γ ≤ a →
      (if a ≤ T + 1 then γ else 1) ≠ 0 ∧
      Height.logHeight₁ (if a ≤ T + 1 then γ else 1) ≤ min a (T + 1) :=
    fun {a γ} ha hγ hht ↦ by
      split_ifs with h
      · exact ⟨hγ, (min_eq_left h).symm ▸ hht⟩
      · exact ⟨one_ne_zero, (Height.logHeight₁_one (K := ℚ)).symm ▸ (lt_min ha (by linarith)).le⟩
  obtain ⟨hγc₁, hhtc₁⟩ := hclamp_prop ha₁ hγ₁ hht₁
  obtain ⟨hγc₂, hhtc₂⟩ := hclamp_prop ha₂ hγ₂ hht₂
  have hpts_clamped : ∀ j, pts j ∈ LaurentZero.latticeDiamond a_tilde₁ a_tilde₂ T := fun j ↦
    latticeDiamond_eq_clamped ha₁ ha₂ hT ▸ hpts_mem j
  have hpow_clamp : ∀ (a b : ℝ) (γ : ℚ) (r s : ℤ), 0 < b →
      a * |(r : ℝ)| + b * |(s : ℝ)| ≤ T → (if a ≤ T + 1 then γ else 1) ^ r = γ ^ r :=
    fun a b γ r s hb hmem ↦ by
      split_ifs with h
      · rfl
      · push Not at h
        have hr0 : r = 0 := by
          by_contra hr_ne
          nlinarith [show (1 : ℝ) ≤ |(r : ℝ)| by exact_mod_cast Int.one_le_abs hr_ne,
            mul_nonneg hb.le (abs_nonneg (s : ℝ))]
        rw [hr0, zpow_zero, zpow_zero]
  have hmat_eq : ratInterpMatrix idx γc₁ γc₂ d₁ d₂ pts = ratInterpMatrix idx γ₁ γ₂ d₁ d₂ pts := by
    ext i j
    dsimp only [ratInterpMatrix, Matrix.of_apply, γc₁, γc₂]
    have hm := (LaurentZero.mem_latticeDiamond ha₁ ha₂).mp (hpts_mem j)
    rw [hpow_clamp a₁ a₂ γ₁ (pts j).1 (pts j).2 ha₂ hm,
      hpow_clamp a₂ a₁ γ₂ (pts j).2 (pts j).1 ha₁ (by linarith)]
  let Δ : ℚ := (ratInterpMatrix idx γc₁ γc₂ d₁ d₂ pts).det
  have hΔ_eq : (Matrix.of fun i j : Fin N ↦
      (Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).eval
          (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : ℚ) *
        (γ₁ ^ (pts j).1 * γ₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det = Δ :=
    congr_arg Matrix.det hmat_eq.symm
  have hΔ_ne : Δ ≠ 0 := hΔ_eq ▸ hdet
  rw [hΔ_eq]
  let E0 : IntermediateField ℚ ℝ := ⊥
  have hfin : Module.finrank ℚ E0 = 1 := IntermediateField.finrank_bot
  let _ : NumberField E0 := { to_finiteDimensional := Module.finite_of_finrank_pos (by omega) }
  have hinj_E0 := (algebraMap ℚ E0).injective
  let γE₁ : E0 := algebraMap ℚ E0 γc₁
  let γE₂ : E0 := algebraMap ℚ E0 γc₂
  set ΔE : E0 := algebraMap ℚ E0 Δ
  have hγE₁ : γE₁ ≠ 0 := (map_ne_zero_iff _ hinj_E0).mpr hγc₁
  have hγE₂ : γE₂ ≠ 0 := (map_ne_zero_iff _ hinj_E0).mpr hγc₂
  have hΔE_ne : ΔE ≠ 0 := (map_ne_zero_iff (algebraMap ℚ E0) hinj_E0).mpr hΔ_ne
  have hmap_det : ΔE =
      (Matrix.of fun i j : Fin N ↦
        ((Ring.multichoose (Polynomial.X + 1 : ℚ[X]) (idx i).1.1).map (algebraMap ℚ E0)).eval
            (((pts j).1 * d₂ + (pts j).2 * d₁ : ℤ) : E0) *
          (γE₁ ^ (pts j).1 * γE₂ ^ (pts j).2) ^ (((idx i).1.2 : ℤ) - (M : ℤ))).det := by
    dsimp only [ΔE, Δ]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [ratInterpMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul,
      map_zpow₀, γE₁, γE₂]
    congr 1
    rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, map_intCast,
      ← Polynomial.eval_map]
  have hdet_E0 := hmap_det ▸ hΔE_ne
  obtain ⟨vp, hvp_eq⟩ := padicValRat_eq_neg_log_adicAbv (E := E0) hfin hp hΔ_ne
  have hS1 := hasFiniteMulSupport_adicAbv hγE₁
  have hS2 := hasFiniteMulSupport_adicAbv hγE₂
  have hSΔ := hasFiniteMulSupport_adicAbv hΔE_ne
  let S : Finset (HeightOneSpectrum (𝓞 E0)) :=
    insert vp (hS1.toFinset ∪ hS2.toFinset ∪ hSΔ.toFinset)
  have hS_γ₁ : ∀ v ∉ S, NumberField.HeightOneSpectrum.adicAbv E0 v γE₁ = 1 := fun v hv ↦
    Function.notMem_mulSupport.mp fun hm ↦ hv (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (hS1.mem_toFinset.mpr hm))))
  have hS_γ₂ : ∀ v ∉ S, NumberField.HeightOneSpectrum.adicAbv E0 v γE₂ = 1 := fun v hv ↦
    Function.notMem_mulSupport.mp fun hm ↦ hv (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ (hS2.mem_toFinset.mpr hm))))
  have hS_Δ : ∀ v ∉ S, NumberField.HeightOneSpectrum.adicAbv E0 v ΔE = 1 := fun v hv ↦
    Function.notMem_mulSupport.mp fun hm ↦ hv (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (hSΔ.mem_toFinset.mpr hm)))
  have hpf := sum_log_adicAbv_add_sum_mult_mul_log_eq_zero S hS_Δ
  rw [← Finset.add_sum_erase S _ (Finset.mem_insert_self vp _)] at hpf
  have hfin_sum : ∑ v ∈ S.erase vp, Real.log (NumberField.HeightOneSpectrum.adicAbv E0 v ΔE) ≤
      K4_clamped / a_tilde₁ *
        (∑ v ∈ S.erase vp, |Real.log (NumberField.HeightOneSpectrum.adicAbv E0 v γE₁)|) +
      K4_clamped / a_tilde₂ *
        (∑ v ∈ S.erase vp, |Real.log (NumberField.HeightOneSpectrum.adicAbv E0 v γE₂)|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hub := LaurentProof.ultrametric_interp_det_bound (E := E0) hM idx hac₁ hac₂ hT
      hγE₁ hγE₂ hpts_inj hpts_clamped hdet_E0 v
    dsimp only at hub
    rwa [← hmap_det] at hub
  let C_arch : ℝ := sum_k * Real.log (B_cheb / 2) -
    (sum_k * (Real.log ((q : ℝ) * (M : ℝ)) - 3 / 2) -
      (q : ℝ) ^ 2 * (M : ℝ) ^ 3 / 9 - (q : ℝ) * (M : ℝ) ^ 2 / 4) +
    (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * Real.log 2
  have hinf_sum : ∑ w : NumberField.InfinitePlace E0, (w.mult : ℝ) * Real.log (w ΔE) ≤
      (∑ w : NumberField.InfinitePlace E0, (w.mult : ℝ)) * C_arch +
      K4_clamped / a_tilde₁ *
        (∑ w : NumberField.InfinitePlace E0, (w.mult : ℝ) * |Real.log (w γE₁)|) +
      K4_clamped / a_tilde₂ *
        (∑ w : NumberField.InfinitePlace E0, (w.mult : ℝ) * |Real.log (w γE₂)|) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hab := LaurentProof.archimedean_interp_det_bound (E := E0) hM hq idx hac₁ hac₂ hT hB
      hγE₁ hγE₂ hpts_inj hpts_clamped hx_le hdet_E0 w
    dsimp only at hab
    rw [← hmap_det] at hab
    change Real.log (w ΔE) ≤ C_arch + K4_clamped / a_tilde₁ * |Real.log (w γE₁)| +
      K4_clamped / a_tilde₂ * |Real.log (w γE₂)| at hab
    linarith [mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg w.mult)]
  have hmult_one : ∑ w : NumberField.InfinitePlace E0, (w.mult : ℝ) = 1 := by
    rw [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq, hfin, Nat.cast_one]
  rw [hmult_one, one_mul] at hinf_sum
  have hht_bd : ∀ {γc : ℚ} {ac : ℝ},
      (∀ v ∉ S, NumberField.HeightOneSpectrum.adicAbv E0 v (algebraMap ℚ E0 γc) = 1) →
      Height.logHeight₁ γc ≤ ac →
      (∑ v ∈ S.erase vp,
          |Real.log (NumberField.HeightOneSpectrum.adicAbv E0 v (algebraMap ℚ E0 γc))|) +
        (∑ w : NumberField.InfinitePlace E0, (w.mult : ℝ) * |Real.log (w (algebraMap ℚ E0 γc))|) ≤
        2 * ac := fun {γc ac} hS_γ hle ↦ by
    have h2h := two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log S hS_γ
    rw [NumberField.logHeight₁_algebraMap, hfin, Nat.cast_one, one_mul] at h2h
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun v ↦ |Real.log (NumberField.HeightOneSpectrum.adicAbv E0 v (algebraMap ℚ E0 γc))|)
      (Finset.erase_subset vp S) fun _ _ _ ↦ abs_nonneg _
    linarith
  have hK4_nn : 0 ≤ K4_clamped := by
    have hK_eq : clampedHolderK4 M q a_tilde₁ a_tilde₂ T = K4_clamped := by
      dsimp only [clampedHolderK4, K4_clamped, R_tilde, L43]
      rw [min_eq_left (min_le_right a₁ (T + 1)), min_eq_left (min_le_right a₂ (T + 1))]
    exact hK_eq ▸ (clampedHolderK4_pos M q hac₁ hac₂ hT).le
  have h1 := mul_le_mul_of_nonneg_left (hht_bd hS_γ₁ hhtc₁) (div_nonneg hK4_nn hac₁.le)
  have h2 := mul_le_mul_of_nonneg_left (hht_bd hS_γ₂ hhtc₂) (div_nonneg hK4_nn hac₂.le)
  have hc1 : K4_clamped / a_tilde₁ * (2 * a_tilde₁) = 2 * K4_clamped := by field_simp [hac₁.ne']
  have hc2 : K4_clamped / a_tilde₂ * (2 * a_tilde₂) = 2 * K4_clamped := by field_simp [hac₂.ne']
  change (padicValRat p Δ : ℝ) * Real.log p ≤ C_arch + 4 * K4_clamped
  change (padicValRat p Δ : ℝ) * Real.log p =
    -Real.log (NumberField.HeightOneSpectrum.adicAbv E0 vp ΔE) at hvp_eq
  linarith

/-! ### Part 3: Elementary Rational Liouville Valuation Upper Bound -/

private theorem zpow_eq_intCast_div_and_max_le {γ : ℚ} (hγ : γ ≠ 0) (m : ℤ) :
    ∃ a b : ℤ, b ≠ 0 ∧ γ ^ m = (a : ℚ) / (b : ℚ) ∧
      max |(a : ℝ)| |(b : ℝ)| ≤ (Height.mulHeight₁ γ) ^ m.natAbs := by
  have hnum_ne : γ.num ≠ 0 := Rat.num_ne_zero.mpr hγ
  have hden_ne : (γ.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr γ.den_nz
  have hnum_le : |(γ.num : ℝ)| ≤ Height.mulHeight₁ γ := by
    rw [Rat.mulHeight₁_eq_max, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left γ.num.natAbs γ.den
  have hden_le : |((γ.den : ℤ) : ℝ)| ≤ Height.mulHeight₁ γ := by
    rw [Rat.mulHeight₁_eq_max, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast le_max_right γ.num.natAbs γ.den
  rcases le_or_gt 0 m with hm | hm
  · refine ⟨γ.num ^ m.natAbs, (γ.den : ℤ) ^ m.natAbs, pow_ne_zero _ hden_ne, ?_, ?_⟩
    · have hpow : γ ^ m = γ ^ m.natAbs := by
        conv_lhs => rw [← Int.natAbs_of_nonneg hm]
        rw [zpow_natCast]
      rw [hpow]
      conv_lhs => rw [← Rat.num_div_den γ]
      rw [div_pow, Int.cast_pow, Int.cast_pow, Int.cast_natCast]
    · simp only [Int.cast_pow, abs_pow]
      exact max_le (pow_le_pow_left₀ (abs_nonneg _) hnum_le _)
        (pow_le_pow_left₀ (abs_nonneg _) hden_le _)
  · refine ⟨(γ.den : ℤ) ^ m.natAbs, γ.num ^ m.natAbs, pow_ne_zero _ hnum_ne, ?_, ?_⟩
    · have hm_eq : -(m.natAbs : ℤ) = m := by linarith [Int.ofNat_natAbs_of_nonpos hm.le]
      have hpow : γ ^ m = (γ ^ m.natAbs)⁻¹ := by
        conv_lhs => rw [← hm_eq]
        rw [zpow_neg, zpow_natCast]
      rw [hpow]
      conv_lhs => rw [← Rat.num_div_den γ]
      rw [div_pow, inv_div, Int.cast_pow, Int.cast_pow, Int.cast_natCast]
    · simp only [Int.cast_pow, abs_pow]
      exact max_le (pow_le_pow_left₀ (abs_nonneg _) hden_le _)
        (pow_le_pow_left₀ (abs_nonneg _) hnum_le _)

/-- **Elementary Rational Liouville Valuation Upper Bound**: $v_p(\gamma_1^{m_1} - \gamma_2^{m_2})
\log p \le \lvert m_1 \rvert h(\gamma_1) + \lvert m_2 \rvert h(\gamma_2) + \log 2$. -/
theorem padicValRat_pow_sub_pow_le_liouville {p : ℕ} (hp : p.Prime) {γ₁ γ₂ : ℚ} (hγ₁ : γ₁ ≠ 0)
    (hγ₂ : γ₂ ≠ 0) (m₁ m₂ : ℤ) (hne : γ₁ ^ m₁ - γ₂ ^ m₂ ≠ 0) :
    (padicValRat p (γ₁ ^ m₁ - γ₂ ^ m₂) : ℝ) * Real.log p ≤
      |(m₁ : ℝ)| * Height.logHeight₁ γ₁ + |(m₂ : ℝ)| * Height.logHeight₁ γ₂ + Real.log 2 := by
  let ξ : ℚ := γ₁ ^ m₁ - γ₂ ^ m₂
  have hξ_num_pos : 1 ≤ ξ.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hne)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hval_le_ht : (padicValRat p ξ : ℝ) * Real.log (p : ℝ) ≤ Height.logHeight₁ ξ := by
    have hval_le_num : (padicValRat p ξ : ℝ) ≤ (padicValNat p ξ.num.natAbs : ℝ) := by
      rw [padicValRat_def, padicValInt, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        ← Nat.padicValNat_def]
      linarith [Nat.cast_nonneg (α := ℝ) (multiplicity p ξ.den)]
    have hnum_ht : Real.log (ξ.num.natAbs : ℝ) ≤ Height.logHeight₁ ξ := by
      rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
      exact Real.log_le_log (Nat.cast_pos.mpr hξ_num_pos) (by exact_mod_cast le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right hval_le_num hlogp_pos.le).trans
      ((TauCeti.padicValNat_mul_log_le_log p ξ.num.natAbs).trans hnum_ht)
  obtain ⟨u₁, v₁, hv₁, hpow₁, hmax₁⟩ := zpow_eq_intCast_div_and_max_le hγ₁ m₁
  obtain ⟨u₂, v₂, hv₂, hpow₂, hmax₂⟩ := zpow_eq_intCast_div_and_max_le hγ₂ m₂
  have hξ_frac : ξ = ((u₁ * v₂ - u₂ * v₁ : ℤ) : ℚ) / ((v₁ * v₂ : ℤ) : ℚ) := by
    dsimp only [ξ]
    rw [hpow₁, hpow₂]
    have hv₁Q : (v₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv₁
    have hv₂Q : (v₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv₂
    push_cast
    field_simp [hv₁Q, hv₂Q]
  have hmul_ht : Height.mulHeight₁ ξ ≤
      2 * (Height.mulHeight₁ γ₁) ^ m₁.natAbs * (Height.mulHeight₁ γ₂) ^ m₂.natAbs := by
    rw [hξ_frac]
    refine (Rat.mulHeight₁_intCast_div_le _ (mul_ne_zero hv₁ hv₂)).trans ?_
    let M₁ : ℝ := max |(u₁ : ℝ)| |(v₁ : ℝ)|
    let M₂ : ℝ := max |(u₂ : ℝ)| |(v₂ : ℝ)|
    have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (le_max_left _ _)
    have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (le_max_left _ _)
    have hProd := mul_le_mul hmax₁ hmax₂ hM₂_nn (by positivity)
    have hnum_bd : |((u₁ * v₂ - u₂ * v₁ : ℤ) : ℝ)| ≤ 2 * (M₁ * M₂) := by
      push_cast
      have ht1 : |(u₁ : ℝ) * (v₂ : ℝ)| ≤ M₁ * M₂ := (abs_mul _ _).trans_le
        (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) hM₁_nn)
      have ht2 : |(u₂ : ℝ) * (v₁ : ℝ)| ≤ M₂ * M₁ := (abs_mul _ _).trans_le
        (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) hM₂_nn)
      linarith [abs_sub ((u₁ : ℝ) * (v₂ : ℝ)) ((u₂ : ℝ) * (v₁ : ℝ))]
    have hden_bd : |((v₁ * v₂ : ℤ) : ℝ)| ≤ 2 * (M₁ * M₂) := by
      push_cast
      rw [abs_mul]
      linarith [mul_le_mul (le_max_right |(u₁ : ℝ)| |(v₁ : ℝ)|)
        (le_max_right |(u₂ : ℝ)| |(v₂ : ℝ)|) (abs_nonneg _) hM₁_nn, mul_nonneg hM₁_nn hM₂_nn]
    exact (max_le hnum_bd hden_bd).trans (by linarith)
  have hlog := Real.log_le_log (Height.mulHeight₁_pos ξ) hmul_ht
  have hp1 : 0 < (Height.mulHeight₁ γ₁) ^ m₁.natAbs := pow_pos (Height.mulHeight₁_pos γ₁) _
  have hp2 : 0 < (Height.mulHeight₁ γ₂) ^ m₂.natAbs := pow_pos (Height.mulHeight₁_pos γ₂) _
  rw [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_mul (mul_pos two_pos hp1).ne' hp2.ne',
    Real.log_mul two_pos.ne' hp1.ne', Real.log_pow, Real.log_pow,
    ← Height.logHeight₁_eq_log_mulHeight₁, ← Height.logHeight₁_eq_log_mulHeight₁, Nat.cast_natAbs,
    Int.cast_abs, Nat.cast_natAbs, Int.cast_abs] at hlog
  linarith

/-! ### Part 4: Closed Ground Producers and Hypothesis-Sharpness Counterexamples -/

private theorem mulIndep_neg_three_five :
    ∀ k₁ k₂ : ℤ, (-3 : ℚ) ^ k₁ * (5 : ℚ) ^ k₂ = 1 → k₁ = 0 ∧ k₂ = 0 := by
  intro k₁ k₂ hmul
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hv5 := congr_arg (padicValRat 5) hmul
  rw [padicValRat.mul (zpow_ne_zero k₁ (by norm_num)) (zpow_ne_zero k₂ (by norm_num)),
    padicValRat.zpow, padicValRat.zpow, padicValRat.one] at hv5
  have hv5_3 : padicValRat 5 (-3 : ℚ) = 0 := by
    rw [padicValRat.neg, show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num), Nat.cast_zero]
  have hv5_5 : padicValRat 5 (5 : ℚ) = 1 := by simpa using padicValRat.self (p := 5) (by norm_num)
  rw [hv5_3, hv5_5, mul_zero, zero_add, mul_one] at hv5
  have hv3 := congr_arg (padicValRat 3) hmul
  rw [padicValRat.mul (zpow_ne_zero k₁ (by norm_num)) (zpow_ne_zero k₂ (by norm_num)),
    padicValRat.zpow, padicValRat.zpow, padicValRat.one] at hv3
  have hv3_3 : padicValRat 3 (-3 : ℚ) = 1 := by
    rw [padicValRat.neg]
    simpa using padicValRat.self (p := 3) (by norm_num)
  have hv3_5 : padicValRat 3 (5 : ℚ) = 0 := by
    rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by norm_num), Nat.cast_zero]
  rw [hv3_3, hv3_5, mul_one, mul_zero, add_zero] at hv3
  exact ⟨hv3, hv5⟩

/-- **Closed Ground Producer on Negative $2$-Adic Rational Units**: nonzero determinant and
explicit $2$-adic valuation bound at $(2, -3, 5, 1, 3, 4, 4, 20, 6, 7)$. -/
theorem exists_ground_neg_three_five_interp_det :
    ∃ (idx : Fin (LaurentZero.liftedTriSet 1 3 0).card ≃ ↥(LaurentZero.liftedTriSet 1 3 0))
      (pts : Fin (LaurentZero.liftedTriSet 1 3 0).card → ℤ × ℤ),
      Function.Injective pts ∧ (ratInterpMatrix idx (-3) 5 6 7 pts).det ≠ 0 ∧
      (padicValRat 2 (ratInterpMatrix idx (-3) 5 6 7 pts).det : ℝ) * Real.log 2 ≤
        70 + 4 * clampedHolderK4 1 3 4 4 20 := by
  let idx := (LaurentZero.liftedTriSet 1 3 0).equivFin.symm
  have hsqrt16 : Real.sqrt ((4 : ℝ) * 4) = 4 := by
    rw [show (4 : ℝ) * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcard₁ : 2 * 1 + 1 ≤ (LaurentZero.latticeDiamond 4 4 10).card := by
    refine LaurentZero.card_latticeDiamond_ge (by norm_num) (by norm_num) ?_
    rw [hsqrt16]
    norm_num
    have hs2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hcard₂ : 2 * (3 * 1 ^ 2) + 1 ≤ (LaurentZero.latticeDiamond 4 4 10).card := by
    refine LaurentZero.card_latticeDiamond_ge (by norm_num) (by norm_num) ?_
    push_cast
    rw [hsqrt16, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨pts, hpts_inj, hpts_mem, hdet⟩ := exists_rat_nonzero_interp_det (γ₁ := -3) (γ₂ := 5)
    (by norm_num) (by norm_num) mulIndep_neg_three_five le_rfl le_rfl (a₁ := 4) (a₂ := 4)
    (by norm_num) (by norm_num) (d₁ := 6) (d₂ := 7) (by norm_num) (by norm_num) (by norm_num)
    (T₁ := 10) (T₂ := 10) hcard₁ hcard₂ (by norm_num) idx
  have hexp4_gt : (16 : ℝ) < Real.exp 4 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hp := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : 4 ≠ 0)
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact hp
  have hht₁ : Height.logHeight₁ (-3 : ℚ) ≤ 4 := by
    rw [Height.logHeight₁_neg, show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, Rat.logHeight₁_natCast 3]
    exact (Real.log_lt_log (by norm_num) (by linarith : (3 : ℝ) < Real.exp 4)).le.trans_eq
      (Real.log_exp 4)
  have hht₂ : Height.logHeight₁ (5 : ℚ) ≤ 4 := by
    rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, Rat.logHeight₁_natCast 5]
    exact (Real.log_lt_log (by norm_num) (by linarith : (5 : ℝ) < Real.exp 4)).le.trans_eq
      (Real.log_exp 4)
  have hpts_mem20 : ∀ j, pts j ∈ LaurentZero.latticeDiamond 4 4 20 := by
    simpa only [show (10 : ℝ) + 10 = 20 by norm_num] using hpts_mem
  have hx_le : ∀ j, |(((pts j).1 * 7 + (pts j).2 * 6 : ℤ) : ℝ)| ≤ 35 := fun j ↦ by
    have hm := (LaurentZero.mem_latticeDiamond (by norm_num) (by norm_num)).mp (hpts_mem20 j)
    push_cast
    have htri := abs_add_le (((pts j).1 : ℝ) * 7) (((pts j).2 : ℝ) * 6)
    rw [abs_mul, abs_mul] at htri
    norm_num at htri
    linarith [abs_nonneg ((pts j).1 : ℝ), abs_nonneg ((pts j).2 : ℝ)]
  have hval := padicValRat_interp_det_le Nat.prime_two le_rfl (by norm_num) idx (by norm_num)
    (by norm_num) (by norm_num) (B_cheb := 35) (by norm_num) (by norm_num) (by norm_num) hht₁ hht₂
    hpts_inj hpts_mem20 hx_le hdet
  change (padicValRat 2 (ratInterpMatrix idx (-3) 5 6 7 pts).det : ℝ) * Real.log (2 : ℕ) ≤
    ((∑ u ∈ LaurentZero.liftedTriSet 1 3 0, (u.1 : ℝ)) * Real.log (35 / 2) -
      ((∑ u ∈ LaurentZero.liftedTriSet 1 3 0, (u.1 : ℝ)) *
        (Real.log (((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) - 3 / 2) -
        ((3 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 3 / 9 - ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / 4) +
      ((LaurentZero.liftedTriSet 1 3 0).card : ℝ) *
        Real.log ((LaurentZero.liftedTriSet 1 3 0).card : ℝ) +
      ((LaurentZero.liftedTriSet 1 3 0).card : ℝ) * Real.log 2) +
    4 * clampedHolderK4 1 3 4 4 20 at hval
  have hN_real : ((LaurentZero.liftedTriSet 1 3 0).card : ℝ) = 6 := by
    norm_num [LaurentZero.card_liftedTriSet]
  have hsumk_eq : ∑ u ∈ LaurentZero.liftedTriSet 1 3 0, (u.1 : ℝ) = 6 := by
    norm_num [LaurentMoment.sum_fst_liftedTriSet_zero_real]
  have hlog35_le : Real.log (35 / 2 : ℝ) ≤ 4 := by
    have hlog := Real.log_lt_log (by norm_num) (by norm_num : (35 / 2 : ℝ) < (2 : ℝ) ^ (5 : ℕ))
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith [Real.log_two_lt_d9]
  have hlog6_le : Real.log (6 : ℝ) ≤ 3 := by
    have hlog := Real.log_lt_log (by norm_num) (by norm_num : (6 : ℝ) < (2 : ℝ) ^ (3 : ℕ))
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith [Real.log_two_lt_d9]
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  refine ⟨idx, pts, hpts_inj, hdet, ?_⟩
  rw [hN_real, hsumk_eq] at hval
  norm_num at hval
  linarith

/-- **Sharpness of Torsion-Free Multiplicative Independence**: $\det = 0$ at $(-1, 1)$. -/
theorem det_ratInterpMatrix_neg_one_left_eq_zero {M q : ℕ} (hM : 1 ≤ M)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    (d₁ d₂ : ℤ) (pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ) :
    (ratInterpMatrix idx (-1) 1 d₁ d₂ pts).det = 0 := by
  have hm0 : ((0 : ℕ), (0 : ℕ)) ∈ LaurentZero.liftedTriSet M q 0 :=
    LaurentZero.mem_liftedTriSet.mpr ⟨by omega, Nat.zero_le _⟩
  have hm2 : ((0 : ℕ), (2 : ℕ)) ∈ LaurentZero.liftedTriSet M q 0 :=
    LaurentZero.mem_liftedTriSet.mpr ⟨by omega, Nat.zero_le _⟩
  let i₀ := idx.symm ⟨(0, 0), hm0⟩
  let i₂ := idx.symm ⟨(0, 2), hm2⟩
  have hne : i₀ ≠ i₂ := fun heq ↦ by simpa [i₀, i₂] using congr_arg (fun x ↦ (idx x).1.2) heq
  refine Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_)
  simp only [ratInterpMatrix, Matrix.of_apply, i₀, i₂, Equiv.apply_symm_apply]
  let y : ℚ := (-1 : ℚ) ^ (pts j).1 * (1 : ℚ) ^ (pts j).2
  have hy_ne : y ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ one_ne_zero)
  have hy_sq : y ^ (2 : ℤ) = 1 := by
    dsimp only [y]
    rw [one_zpow, mul_one, ← zpow_mul, mul_comm _ (2 : ℤ), zpow_mul,
      show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hadd : ((2 : ℕ) : ℤ) - (M : ℤ) = (2 : ℤ) + (((0 : ℕ) : ℤ) - (M : ℤ)) := by
    push_cast
    ring
  rw [hadd, zpow_add₀ hy_ne, hy_sq, one_mul]

/-- **Sharpness of Positive Coprime Linear-Form Coefficients**: $\det = 0$ at $(d_1, d_2) = 0$. -/
theorem det_ratInterpMatrix_zero_coeffs_eq_zero {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    (idx : Fin (LaurentZero.liftedTriSet M q 0).card ≃ ↥(LaurentZero.liftedTriSet M q 0))
    (γ₁ γ₂ : ℚ) (pts : Fin (LaurentZero.liftedTriSet M q 0).card → ℤ × ℤ) :
    (ratInterpMatrix idx γ₁ γ₂ 0 0 pts).det = 0 := by
  have hm0 : ((0 : ℕ), (1 : ℕ)) ∈ LaurentZero.liftedTriSet M q 0 :=
    LaurentZero.mem_liftedTriSet.mpr ⟨by omega, Nat.zero_le _⟩
  have hm1 : ((1 : ℕ), (1 : ℕ)) ∈ LaurentZero.liftedTriSet M q 0 := by
    rw [LaurentZero.mem_liftedTriSet, LaurentZero.liftedTriDeg_def]
    refine ⟨by omega, ?_⟩
    rw [show min 1 (2 * M - 1) = 1 by omega]
    omega
  let i₀ := idx.symm ⟨(0, 1), hm0⟩
  let i₁ := idx.symm ⟨(1, 1), hm1⟩
  have hne : i₀ ≠ i₁ := fun heq ↦ by simpa [i₀, i₁] using congr_arg (fun x ↦ (idx x).1.1) heq
  refine Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_)
  simp [ratInterpMatrix, i₀, i₁]

/-- **Sharpness of the $+\log 2$ Term in the Rational Liouville Bound**. -/
theorem padicValRat_pow_sub_pow_liouville_sharp :
    ((padicValRat 2 ((-1 : ℚ) ^ (1 : ℤ) - (1 : ℚ) ^ (1 : ℤ)) : ℝ) * Real.log (2 : ℕ) =
      |((1 : ℤ) : ℝ)| * Height.logHeight₁ (-1 : ℚ) +
        |((1 : ℤ) : ℝ)| * Height.logHeight₁ (1 : ℚ) + Real.log 2) ∧
    (|((1 : ℤ) : ℝ)| * Height.logHeight₁ (3 : ℚ) +
        |((1 : ℤ) : ℝ)| * Height.logHeight₁ (-1 : ℚ) <
      (padicValRat 2 ((3 : ℚ) ^ (1 : ℤ) - (-1 : ℚ) ^ (1 : ℤ)) : ℝ) * Real.log (2 : ℕ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by
    have hdiff : (-1 : ℚ) ^ (1 : ℤ) - (1 : ℚ) ^ (1 : ℤ) = -2 := by norm_num
    have hv2 : padicValRat 2 (-2 : ℚ) = 1 := by
      rw [padicValRat.neg]
      simpa using padicValRat.self (p := 2) one_lt_two
    rw [hdiff, hv2, Height.logHeight₁_neg, Height.logHeight₁_one]
    norm_num, by
    have hdiff : (3 : ℚ) ^ (1 : ℤ) - (-1 : ℚ) ^ (1 : ℤ) = 4 := by norm_num
    have hv4 : padicValRat 2 (4 : ℚ) = 2 := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ (2 : ℕ) by norm_num, padicValRat.pow]
      simpa using padicValRat.self (p := 2) one_lt_two
    have hht3 : Height.logHeight₁ (3 : ℚ) = Real.log 3 := by
      simpa using Rat.logHeight₁_natCast 3
    rw [hdiff, hv4, hht3, Height.logHeight₁_neg, Height.logHeight₁_one]
    norm_num
    have hlt := Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
    rw [Real.log_pow] at hlt
    norm_num at hlt
    exact hlt⟩

end NumberTheory.DiophantineApproximation.PadicInterpDet
