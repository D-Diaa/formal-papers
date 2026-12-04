/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.LocalOrderFreeness

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Principal Divisor Specialization for Good-Reduction Models

This module proves that the intrinsic divisor specialization homomorphism
`M.divisorSpecHom : Divisor K E →+ Divisor (ResidueField V) E_bar` of a two-chart good-reduction
model `M : GoodReductionAtlas V hFE hFE_bar` preserves principal divisors
(`M.divisorSpecHom_principal`), under standard Lean axioms:

1. **Generic-fiber and special-fiber base changes**: identifies
   `K ⊗[V] (R_β ⧸ (a)) ≃ₗ[K] holomorphyRing (M.fiberPlacesK β) ⧸ (a)` and
   `ResidueField V ⊗[V] (R_β ⧸ (a)) ≃ₗ[ResidueField V] holomorphyRing (M.fiberPlacesBar β) ⧸ (ā)`
   equivariantly for multiplication by `r ∈ R_β`.
2. **Characteristic-polynomial comparison and `M.divisorSpecHom_principal`**: lifts a CRT
   separation witness `rB` from the special fiber to `r₀ ∈ R_β`, applies
   `LinearMap.charpoly_baseChange` and `charpoly_mulLeft_holomorphyQuot` on both fibers, compares
   multiplicities at `1`, and glues Chart 0 and Chart ∞ (`M.swap`) to deduce
   `Divisor.principal hFE_bar u' = M.divisorSpecHom (Divisor.principal hFE u)`.

## References

* M. Deuring, *Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers*,
  Math. Z. **47** (1942), 643–654.
* P. Roquette, *Zur Theorie der Konstantenreduktion algebraischer Mannigfaltigkeiten*,
  J. Reine Angew. Math. **200** (1958), 1–44.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 3.
-/

public section

open IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

/-! ### 3. Base-Change Identification and `divisorSpecHom_principal` -/

section PrincipalDivisorSpecialization

variable {K E E_bar : Type*} [Field K] [IsAlgClosed K]
  [Field E] [Algebra K E] {V : ValuationSubring K}
  {hFE : IsFunctionField K E}
  [Field E_bar] [Algebra (ResidueField V) E_bar]
  {hFE_bar : IsFunctionField (ResidueField V) E_bar}

/-- Every element of `M.localOrderSubring β` reduces under `M.redMap` into
`holomorphyRing (M.fiberPlacesBar β)`. -/
private theorem redMap_localOrder_mem_fiberPlacesBar (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) (z : M.localOrderSubring β) :
    M.redMap ⟨z.1, M.localOrder_le_W_E β z.2⟩ ∈ holomorphyRing (M.fiberPlacesBar β) := by
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  rw [mem_holomorphyRing_iff]
  intro P hP
  have hP_x : M.xBar ∈ P.integers := hP.1
  obtain ⟨c, hc⟩ := z.2
  have hsum : (⟨z.1, M.localOrder_le_W_E β z.2⟩ : M.valRing) =
      ∑ i, ⟨M.ratFuncEmb (c i).1, mem_of_comap_eq M.comap_ratFuncEmb
        (localPolySubring_le_gauss V β (c i).2)⟩ * ⟨M.b i, M.b_mem i⟩ := by
    apply Subtype.ext
    change z.1 = M.valRing.subtype (∑ i, _)
    rw [map_sum]; exact hc
  rw [hsum, map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [map_mul]
  refine mul_mem ?_ (coe_holomorphyRing_subset_integers hP_x (M.bBar_mem_bar0 i))
  obtain ⟨p, g, hg, hci⟩ := (c i).2
  have hmul : (⟨M.ratFuncEmb (c i).1, mem_of_comap_eq M.comap_ratFuncEmb
      (localPolySubring_le_gauss V β (c i).2)⟩ : M.valRing) *
      ⟨Polynomial.aeval M.x (g.map V.subtype), M.aeval_V_mem g⟩ =
      ⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ := by
    ext
    change M.ratFuncEmb (c i).1 * Polynomial.aeval M.x (g.map V.subtype) = _
    have hg0 : Polynomial.aeval M.x (g.map V.subtype) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g.map V.subtype),
        M.aeval_V_mem g⟩ : M.valRing) = 0 from Subtype.ext h0)
      rw [M.redMap_aeval_V, map_zero] at h1
      exact hg (by
        rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
    rw [hci, map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly,
      div_mul_cancel₀ _ hg0]
  have hred := congrArg M.redMap hmul
  rw [map_mul, M.redMap_aeval_V, M.redMap_aeval_V] at hred
  have haeval_int : ∀ r : (ResidueField V)[X], Polynomial.aeval M.xBar r ∈ P.integers := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | monomial k t =>
      rw [Polynomial.aeval_monomial]
      exact mul_mem (P.algebraMap_mem_integers t) (pow_mem hP_x k)
  have hg_int := haeval_int (g.map (IsLocalRing.residue V))
  have hp_int := haeval_int (p.map (IsLocalRing.residue V))
  have hg_ev : placeEval (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
      ⟨Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V)), hg_int⟩ =
      (g.map (IsLocalRing.residue V)).eval β := by
    have hlift : ∀ r : (ResidueField V)[X],
        Polynomial.aeval M.xBar r =
          (Polynomial.aeval (⟨M.xBar, hP_x⟩ : P.integers) r : E_bar) := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      | monomial k t => simp only [Polynomial.aeval_monomial]; rfl
    have hsub : (⟨Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V)), hg_int⟩ :
        P.integers) = Polynomial.aeval (⟨M.xBar, hP_x⟩ : P.integers)
          (g.map (IsLocalRing.residue V)) :=
      Subtype.ext (hlift (g.map (IsLocalRing.residue V)))
    rw [hsub]
    have hev_r : ∀ r : (ResidueField V)[X],
        placeEval (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
          (Polynomial.aeval (⟨M.xBar, hP_x⟩ : P.integers) r) = r.eval β := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
      | monomial k t =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, hP.2]
        congr 1; exact placeEval_algebraMap _ t
    exact hev_r (g.map (IsLocalRing.residue V))
  have hg_val1 : P.valuation (Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V))) = 1 :=
    le_antisymm ((Place.mem_integers_iff _).mp hg_int)
      (le_of_not_gt fun hlt ↦ hg (hg_ev ▸ (placeEval_eq_zero_iff _ _).mpr hlt))
  have hg_ne : Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V)) ≠ 0 :=
    P.valuation.ne_zero_iff.mp (by rw [hg_val1]; exact one_ne_zero)
  rw [eq_div_of_mul_eq hg_ne hred, Place.mem_integers_iff, map_div₀, hg_val1, div_one]
  exact (Place.mem_integers_iff _).mp hp_int

/-- Surjectivity of reduction `M.localOrderSubring β → holomorphyRing (M.fiberPlacesBar β)`. -/
private theorem exists_localOrder_redMap_eq (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) (y : holomorphyRing (M.fiberPlacesBar β)) :
    ∃ z : M.localOrderSubring β, M.redMap ⟨z.1, M.localOrder_le_W_E β z.2⟩ = y.1 := by
  classical
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  by_cases hy0 : (y : E_bar) = 0
  · exact ⟨0, by rw [hy0]; exact map_zero M.redMap⟩
  let S_poles : Finset (Place (ResidueField V) E_bar) :=
    ((Divisor.principal hFE_bar (Units.mk0 y.1 hy0)).support).filter fun P ↦
      M.xBar ∈ P.integers ∧ P.ord y.1 < 0
  let gBar : (ResidueField V)[X] := ∏ P ∈ S_poles,
    if hx : M.xBar ∈ P.integers then
      (Polynomial.X - Polynomial.C (placeEval
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M.xBar, hx⟩)) ^
          (-P.ord y.1).toNat
    else 1
  have hgBar_ev : gBar.eval β ≠ 0 := by
    dsimp only [gBar]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun P hP ↦ ?_
    have hPs := hP
    simp only [S_poles, Finset.mem_filter] at hPs
    simp only [hPs.2.1, ↓reduceDIte, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    refine pow_ne_zero _ (sub_ne_zero.mpr fun hEq ↦ ?_)
    have hPfib : P ∈ M.fiberPlacesBar β := ⟨hPs.2.1, hEq.symm⟩
    have hyP := P.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp y.2) P hPfib)
    omega
  have hgy_B0 : Polynomial.aeval M.xBar gBar * y.1 ∈
      holomorphyRing ({P : Place (ResidueField V) E_bar | M.xBar ∈ P.integers}) := by
    rw [mem_holomorphyRing_iff_forall_ord_nonneg]
    intro P hPx
    have haeval_int : ∀ r : (ResidueField V)[X],
        Polynomial.aeval M.xBar r ∈ P.integers := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | monomial k t =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (P.algebraMap_mem_integers t) (pow_mem hPx k)
    by_cases hyP : 0 ≤ P.ord y.1
    · by_cases h0 : Polynomial.aeval M.xBar gBar * y.1 = 0
      · rw [h0, Place.ord_zero]
      · rw [P.ord_mul (left_ne_zero_of_mul h0) hy0]
        have hg_nn : 0 ≤ P.ord (Polynomial.aeval M.xBar gBar) :=
          P.mem_integers_iff_ord_nonneg.mp (haeval_int gBar)
        omega
    · push Not at hyP
      have hP_in : P ∈ S_poles := by
        simp only [S_poles, Finset.mem_filter, Finsupp.mem_support_iff]
        refine ⟨?_, hPx, hyP⟩
        change (Divisor.principal hFE_bar (Units.mk0 y.1 hy0)).coeff P ≠ 0
        rw [Divisor.coeff_principal]; exact hyP.ne
      have hg_ne : Polynomial.aeval M.xBar gBar ≠ 0 := fun h0 ↦
        hgBar_ev (by
          rw [M.aeval_x_bar_injective (h0.trans (map_zero _).symm), Polynomial.eval_zero])
      rw [P.ord_mul hg_ne hy0]
      have hg_fac : Polynomial.aeval M.xBar gBar =
          (M.xBar - algebraMap (ResidueField V) E_bar (placeEval
            (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M.xBar, hPx⟩)) ^
            (-P.ord y.1).toNat *
          Polynomial.aeval M.xBar (∏ Q ∈ S_poles.erase P,
            if hx : M.xBar ∈ Q.integers then
              (Polynomial.X - Polynomial.C (placeEval
                (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M.xBar, hx⟩)) ^
                  (-Q.ord y.1).toNat
            else 1) := by
        dsimp only [gBar]
        rw [← Finset.mul_prod_erase S_poles _ hP_in, map_mul]
        congr 1
        have hif : (if hx : M.xBar ∈ P.integers then
            (Polynomial.X - Polynomial.C (placeEval
              (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M.xBar, hx⟩)) ^
                (-P.ord y.1).toNat
            else 1) = (Polynomial.X - Polynomial.C (placeEval
              (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M.xBar, hPx⟩)) ^
                (-P.ord y.1).toNat := by
          split_ifs with h; · rfl
          exact absurd hPx h
        rw [hif, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [hg_fac]
      let hPdeg : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar
      have hmx_ne : M.xBar - algebraMap (ResidueField V) E_bar
          (placeEval hPdeg ⟨M.xBar, hPx⟩) ≠ 0 := fun h0 ↦ by
        have h1 : Polynomial.aeval M.xBar (Polynomial.X - Polynomial.C
            (placeEval hPdeg ⟨M.xBar, hPx⟩)) = 0 := by simpa [map_sub] using h0
        exact Polynomial.X_sub_C_ne_zero _ (M.aeval_x_bar_injective (h1.trans (map_zero _).symm))
      have hrem_ne : Polynomial.aeval M.xBar (∏ Q ∈ S_poles.erase P,
          if hx : M.xBar ∈ Q.integers then
            (Polynomial.X - Polynomial.C (placeEval
              (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M.xBar, hx⟩)) ^
                (-Q.ord y.1).toNat
          else 1) ≠ 0 := fun h0 ↦ hg_ne (by rw [hg_fac, h0, mul_zero])
      rw [P.ord_mul (pow_ne_zero _ hmx_ne) hrem_ne, P.ord_pow]
      have hmx_pos : 1 ≤ P.ord (M.xBar - algebraMap (ResidueField V) E_bar
          (placeEval hPdeg ⟨M.xBar, hPx⟩)) := by
        have := (P.valuation_lt_one_iff_ord_pos hmx_ne).mp
          (placeEval_sub_valuation_lt_one hPdeg ⟨M.xBar, hPx⟩)
        omega
      have hrem_nn : 0 ≤ P.ord (Polynomial.aeval M.xBar (∏ Q ∈ S_poles.erase P,
          if hx : M.xBar ∈ Q.integers then
            (Polynomial.X - Polynomial.C (placeEval
              (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M.xBar, hx⟩)) ^
                (-Q.ord y.1).toNat
          else 1)) :=
        P.mem_integers_iff_ord_nonneg.mp (haeval_int _)
      have hmp : ((-P.ord y.1).toNat : ℤ) = -P.ord y.1 := Int.toNat_of_nonneg (by omega)
      nlinarith
  obtain ⟨g, hg⟩ := exists_poly_map_residue_eq V gBar
  obtain ⟨w, hw_chart, hw_red⟩ := M.redMap_chart0_surj hgy_B0
  obtain ⟨cw, hcw⟩ := hw_chart
  let z : M.localOrderSubring β := ⟨∑ i, M.ratFuncEmb (algebraMap K[X] (RatFunc K)
      ((cw i).map V.subtype) / algebraMap K[X] (RatFunc K) (g.map V.subtype)) * M.b i,
    ⟨fun i ↦ ⟨_, cw i, g, hg.symm ▸ hgBar_ev, rfl⟩, rfl⟩⟩
  refine ⟨z, ?_⟩
  have hg0 : Polynomial.aeval M.x (g.map V.subtype) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g.map V.subtype),
      M.aeval_V_mem g⟩ : M.valRing) = 0 from Subtype.ext h0)
    rw [M.redMap_aeval_V, map_zero] at h1
    exact (hg.symm ▸ hgBar_ev) (by
      rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
  have hmulW : (⟨Polynomial.aeval M.x (g.map V.subtype), M.aeval_V_mem g⟩ : M.valRing) *
      ⟨z.1, M.localOrder_le_W_E β z.2⟩ = ⟨w, M.chart0Set_subset_W_E ⟨cw, hcw⟩⟩ := by
    apply Subtype.ext
    change Polynomial.aeval M.x (g.map V.subtype) * z.1 = w
    dsimp only [z]
    rw [hcw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly]; field_simp
  have hredW := congrArg M.redMap hmulW
  rw [map_mul, M.redMap_aeval_V, hg, hw_red] at hredW
  have hgBar_ne : Polynomial.aeval M.xBar gBar ≠ 0 := fun h0 ↦
    hgBar_ev (by rw [M.aeval_x_bar_injective (h0.trans (map_zero _).symm), Polynomial.eval_zero])
  exact mul_left_cancel₀ hgBar_ne hredW

/-- Clearing poles outside `M.fiberPlacesK β` and rescaling by a nonzero `v ∈ V` moves any element
of `holomorphyRing (M.fiberPlacesK β)` into `M.localOrderSubring β`. -/
private theorem exists_scale_mem_localOrder_of_holomorphyFiber
    (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V)
    (y : holomorphyRing (M.fiberPlacesK β)) :
    ∃ v : V, v ≠ 0 ∧ algebraMap K E v.1 * y.1 ∈ M.localOrderSubring β := by
  classical
  by_cases hy0 : (y : E) = 0
  · exact ⟨1, one_ne_zero, by rw [hy0, mul_zero]; exact (M.localOrderSubring β).zero_mem⟩
  let S_poles : Finset (Place K E) :=
    ((Divisor.principal hFE (Units.mk0 y.1 hy0)).support).filter fun Q ↦
      M.x ∈ Q.integers ∧ Q.ord y.1 < 0
  let m_pole : Place K E → ℕ := fun Q ↦ (-Q.ord y.1).toNat
  let root_ms : Multiset K := S_poles.val.bind fun Q ↦
    Multiset.replicate (m_pole Q)
      (if hx : M.x ∈ Q.integers then
        placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hx⟩ else 0)
  obtain ⟨c_r, hc_r0, f_r, g_r, d_r, hf_r_mon, hf_r_deg, hf_r_bar, hg_r_ev, hroot_prod⟩ :=
    exists_root_split_at_residue V β root_ms
  have hd_r0 : d_r = 0 := by
    by_contra hpos
    have hroot_ex : ∃ α ∈ root_ms, ∃ hαV : α ∈ V, IsLocalRing.residue V ⟨α, hαV⟩ = β := by
      have hfd0 : f_r.natDegree ≠ 0 := by omega
      obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (f_r.map V.subtype) (by
        rw [Polynomial.degree_map_eq_of_injective V.subtype_injective,
          Polynomial.degree_eq_natDegree hf_r_mon.ne_zero]; exact_mod_cast hfd0)
      have hαV : α ∈ V := by
        have hint : IsIntegral V α := ⟨f_r, hf_r_mon, by
          change Polynomial.eval₂ V.subtype α f_r = 0
          rw [← Polynomial.eval_map]; exact hα_root⟩
        obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
        exact hw ▸ w.2
      have hres_α : IsLocalRing.residue V ⟨α, hαV⟩ = β := by
        have h1 : f_r.eval ⟨α, hαV⟩ = 0 := V.subtype_injective (by
          rw [map_zero, ← Polynomial.eval_map_apply]; exact hα_root)
        have h2 := congrArg (IsLocalRing.residue V) h1
        rw [map_zero, ← Polynomial.eval_map_apply, hf_r_bar, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
      have hprod0 : ((root_ms.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval α = 0 := by
        rw [hroot_prod, Polynomial.eval_mul, Polynomial.eval_mul, hα_root, mul_zero, zero_mul]
      rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
      rw [Multiset.mem_map] at hprod0
      obtain ⟨_, hmem, hev0⟩ := hprod0
      rw [Multiset.mem_map] at hmem
      obtain ⟨r, hr, rfl⟩ := hmem
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hev0
      exact ⟨α, hev0 ▸ hr, hαV, hres_α⟩
    obtain ⟨α, hα_ms, hαV, hres_α⟩ := hroot_ex
    rw [Multiset.mem_bind] at hα_ms
    obtain ⟨Q, hQ_mem, hα_rep⟩ := hα_ms
    have hQ_s : Q ∈ S_poles := hQ_mem
    simp only [S_poles, Finset.mem_filter] at hQ_s
    have hα_eq := Multiset.eq_of_mem_replicate hα_rep
    simp only [hQ_s.2.1, ↓reduceDIte] at hα_eq
    have hQ_fib : Q ∈ M.fiberPlacesK β := ⟨⟨hQ_s.2.1, hα_eq ▸ hαV⟩, by
      have hsub : (⟨placeEval _ ⟨M.x, hQ_s.2.1⟩, hα_eq ▸ hαV⟩ : V) = ⟨α, hαV⟩ :=
        Subtype.ext hα_eq.symm
      rw [hsub]; exact hres_α⟩
    have hy_Q : 0 ≤ Q.ord y.1 := Q.mem_integers_iff_ord_nonneg.mp
      ((mem_holomorphyRing_iff.mp y.2) Q hQ_fib)
    omega
  have hf_r1 : f_r = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero hf_r_mon (hf_r_deg.trans hd_r0)
  have hgry_hol : Polynomial.aeval M.x (g_r.map V.subtype) * y.1 ∈
      holomorphyRing ({Q : Place K E | M.x ∈ Q.integers}) := by
    rw [mem_holomorphyRing_iff_forall_ord_nonneg]
    intro Q hQx
    by_cases hyQ : 0 ≤ Q.ord y.1
    · have hg_Q : 0 ≤ Q.ord (Polynomial.aeval M.x (g_r.map V.subtype)) :=
        Q.mem_integers_iff_ord_nonneg.mp ((mem_holomorphyRing_iff.mp
          ((M.chart0Set_eq_inter_W_E _).mp (M.aeval_V_mem_chart0Set g_r)).1) Q hQx)
      by_cases h0 : Polynomial.aeval M.x (g_r.map V.subtype) * y.1 = 0
      · rw [h0, Place.ord_zero]
      · rw [Q.ord_mul (left_ne_zero_of_mul h0) hy0]; omega
    · push Not at hyQ
      have hQ_in : Q ∈ S_poles := by
        simp only [S_poles, Finset.mem_filter, Finsupp.mem_support_iff]
        refine ⟨?_, hQx, hyQ⟩
        change (Divisor.principal hFE (Units.mk0 y.1 hy0)).coeff Q ≠ 0
        rw [Divisor.coeff_principal]; exact hyQ.ne
      let α := placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ⟨M.x, hQx⟩
      have hle_ms : Multiset.replicate (m_pole Q) α ≤ root_ms := by
        have hval : S_poles.val = Q ::ₘ (S_poles.erase Q).val := by
          rw [← Finset.insert_val_of_notMem (Finset.notMem_erase Q S_poles),
            Finset.insert_erase hQ_in]
        have hQx' : M.x ∈ Q.integers := hQx
        dsimp only [root_ms]
        rw [hval, Multiset.cons_bind]
        simp only [hQx', ↓reduceDIte]
        exact Multiset.le_add_right _ _
      have hdvd_prod : (Polynomial.X - Polynomial.C α) ^ m_pole Q ∣
          (root_ms.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
        have h1 := Multiset.prod_dvd_prod_of_le
          (Multiset.map_le_map (f := fun r ↦ Polynomial.X - Polynomial.C r) hle_ms)
        simpa [Multiset.map_replicate, Multiset.prod_replicate] using h1
      rw [hroot_prod, hf_r1, Polynomial.map_one, mul_one] at hdvd_prod
      obtain ⟨q_div, hq_div⟩ := hdvd_prod
      have hgr_fac : Polynomial.aeval M.x (g_r.map V.subtype) =
          algebraMap K E c_r⁻¹ * ((M.x - algebraMap K E α) ^ m_pole Q *
            Polynomial.aeval M.x q_div) := by
        have h1 := congrArg (Polynomial.aeval M.x) hq_div
        simp only [map_mul, Polynomial.aeval_C, map_pow, map_sub, Polynomial.aeval_X] at h1
        have h2 := congrArg (algebraMap K E c_r⁻¹ * ·) h1
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_r0, map_one, one_mul] at h2
        exact h2
      have hgr_ne : Polynomial.aeval M.x (g_r.map V.subtype) ≠ 0 := fun h0 ↦ by
        have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g_r.map V.subtype),
          M.aeval_V_mem g_r⟩ : M.valRing) = 0 from Subtype.ext h0)
        rw [M.redMap_aeval_V, map_zero] at h1
        exact hg_r_ev (by rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm),
          Polynomial.eval_zero])
      rw [Q.ord_mul hgr_ne hy0, hgr_fac]
      have hmx_ne : M.x - algebraMap K E α ≠ 0 := fun h0 ↦
        hgr_ne (by rw [hgr_fac, h0, zero_pow (by dsimp only [m_pole]; omega), zero_mul, mul_zero])
      have hq_ne : Polynomial.aeval M.x q_div ≠ 0 := fun h0 ↦
        hgr_ne (by rw [hgr_fac, h0, mul_zero, mul_zero])
      rw [Q.ord_mul ((_root_.map_ne_zero _).mpr (inv_ne_zero hc_r0))
          (mul_ne_zero (pow_ne_zero _ hmx_ne) hq_ne),
        Q.ord_mul (pow_ne_zero _ hmx_ne) hq_ne, Q.ord_pow,
        Q.ord_algebraMap c_r⁻¹, zero_add]
      have hmx_pos : 1 ≤ Q.ord (M.x - algebraMap K E α) := by
        have := (Q.valuation_lt_one_iff_ord_pos hmx_ne).mp
          (placeEval_sub_valuation_lt_one _ ⟨M.x, hQx⟩)
        omega
      have hq_nn : 0 ≤ Q.ord (Polynomial.aeval M.x q_div) := by
        have haeval_Q : ∀ r : K[X], Polynomial.aeval M.x r ∈ Q.integers := fun r ↦ by
          induction r using Polynomial.induction_on' with
          | add r₁ r₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
          | monomial k t =>
            rw [Polynomial.aeval_monomial]
            exact mul_mem (Q.algebraMap_mem_integers t) (pow_mem hQx k)
        exact Q.mem_integers_iff_ord_nonneg.mp (haeval_Q q_div)
      have hmp : (m_pole Q : ℤ) = -Q.ord y.1 := Int.toNat_of_nonneg (by omega)
      nlinarith
  have hex_v : ∃ v : V, v ≠ 0 ∧
      algebraMap K E v.1 * (Polynomial.aeval M.x (g_r.map V.subtype) * y.1) ∈ M.valRing := by
    by_cases h0 : Polynomial.aeval M.x (g_r.map V.subtype) * y.1 = 0
    · exact ⟨1, one_ne_zero, by rw [h0, mul_zero]; exact M.valRing.zero_mem⟩
    · obtain ⟨c, hc_mem, _⟩ := M.exists_const_mul_unit_W_E h0
      by_cases hcV : c.1 ∈ V
      · exact ⟨⟨c.1, hcV⟩, fun h ↦ c.ne_zero (congrArg Subtype.val h), hc_mem⟩
      · have hinvV : c.1⁻¹ ∈ V := (V.mem_or_inv_mem c.1).resolve_left hcV
        exact ⟨1, one_ne_zero, by
          have h1 : algebraMap K E (1 : V).1 * (Polynomial.aeval M.x (g_r.map V.subtype) * y.1) =
              algebraMap K E c.1⁻¹ *
                (algebraMap K E c.1 * (Polynomial.aeval M.x (g_r.map V.subtype) * y.1)) := by
            rw [OneMemClass.coe_one, map_one, one_mul, ← mul_assoc, ← map_mul,
              inv_mul_cancel₀ c.ne_zero, map_one, one_mul]
          rw [h1]; exact mul_mem (mem_of_comap_eq M.comap_base hinvV) hc_mem⟩
  obtain ⟨v, hv0, hvgry_W⟩ := hex_v
  have hvgry_chart : algebraMap K E v.1 * (Polynomial.aeval M.x (g_r.map V.subtype) * y.1) ∈
      M.chart0Set := by
    rw [M.chart0Set_eq_inter_W_E]
    exact ⟨mul_mem ((holomorphyRing _).algebraMap_mem v.1) hgry_hol, hvgry_W⟩
  obtain ⟨c0, hc0⟩ := hvgry_chart
  refine ⟨v, hv0, fun i ↦ ⟨algebraMap K[X] (RatFunc K) ((c0 i).map V.subtype) /
    algebraMap K[X] (RatFunc K) (g_r.map V.subtype), c0 i, g_r, hg_r_ev, rfl⟩, ?_⟩
  have hgr0 : Polynomial.aeval M.x (g_r.map V.subtype) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g_r.map V.subtype),
      M.aeval_V_mem g_r⟩ : M.valRing) = 0 from Subtype.ext h0)
    rw [M.redMap_aeval_V, map_zero] at h1
    exact hg_r_ev (by rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm),
      Polynomial.eval_zero])
  apply mul_left_cancel₀ hgr0
  rw [show Polynomial.aeval M.x (g_r.map V.subtype) * (algebraMap K E v.1 * y.1) =
    algebraMap K E v.1 * (Polynomial.aeval M.x (g_r.map V.subtype) * y.1) by ring, hc0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly]; field_simp

/-- Generic-fiber base-change equivalence
`K ⊗[V] (R_β ⧸ (a)) ≃ₗ[K] holomorphyRing (M.fiberPlacesK β) ⧸ (a)` commuting with
multiplication by any `r ∈ R_β`. -/
private theorem exists_localOrder_baseChangeK_equiv (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) (a : M.localOrderSubring β)
    (ha_red : M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ ≠ 0) :
    let _ : Algebra V (M.localOrderSubring β) := M.localOrderAlgebraV β
    let I : Ideal (M.localOrderSubring β) := Ideal.span ({a} : Set (M.localOrderSubring β))
    let D_K := holomorphyRing (M.fiberPlacesK β)
    let aK : D_K := ⟨a.1, M.localOrder_le_holomorphyFiber β a.2⟩
    let IK : Ideal D_K := Ideal.span ({aK} : Set D_K)
    ∃ eK : (K ⊗[V] (M.localOrderSubring β ⧸ I)) ≃ₗ[K] (D_K ⧸ IK),
      ∀ (r z : M.localOrderSubring β) (c : K),
        eK (c ⊗ₜ[V] Ideal.Quotient.mk I (r * z)) =
          Ideal.Quotient.mk IK ⟨r.1, M.localOrder_le_holomorphyFiber β r.2⟩ *
            eK (c ⊗ₜ[V] Ideal.Quotient.mk I z) := by
  classical
  let _ : Algebra V (M.localOrderSubring β) := M.localOrderAlgebraV β
  let R := M.localOrderSubring β
  let I : Ideal R := Ideal.span ({a} : Set R)
  let D_K := holomorphyRing (M.fiberPlacesK β)
  let aK : D_K := ⟨a.1, M.localOrder_le_holomorphyFiber β a.2⟩
  let IK : Ideal D_K := Ideal.span ({aK} : Set D_K)
  obtain ⟨f_a, d, hf_mon, _hf_deg, hf_bar, w_a, hwa⟩ :=
    M.exists_monic_mem_span_localOrder β a ha_red
  let inclR : R →+* D_K :=
    { toFun := fun z ↦ ⟨z.1, M.localOrder_le_holomorphyFiber β z.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let qRing : (R ⧸ I) →+* (D_K ⧸ IK) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk IK).comp inclR) fun z hz ↦ by
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨w, rfl⟩ := hz
      change Ideal.Quotient.mk IK (aK * inclR w) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨inclR w, rfl⟩
  let qLin : (R ⧸ I) →ₗ[V] (D_K ⧸ IK) :=
    { toFun := qRing
      map_add' := qRing.map_add
      map_smul' := fun v x ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [show v • Ideal.Quotient.mk I z = Ideal.Quotient.mk I (v • z) from
          (_root_.map_smul (Ideal.Quotient.mkₐ V I) v z).symm]
        change Ideal.Quotient.mk IK (inclR (v • z)) = v • Ideal.Quotient.mk IK (inclR z)
        have hsm : inclR (v • z) = algebraMap K D_K v.1 * inclR z := Subtype.ext rfl
        rw [hsm, ← Algebra.smul_def]
        exact _root_.map_smul (Ideal.Quotient.mkₐ K IK) v.1 (inclR z) }
  let Φ : (K ⊗[V] (R ⧸ I)) →ₗ[K] (D_K ⧸ IK) := qLin.liftBaseChange K
  have hΦ_tmul : ∀ (c : K) (z : R),
      Φ (c ⊗ₜ[V] Ideal.Quotient.mk I z) = c • Ideal.Quotient.mk IK (inclR z) := fun c z ↦ by
    dsimp only [Φ]; rw [LinearMap.liftBaseChange_tmul]; rfl
  -- Injectivity of `Φ`: clear denominators over `V` to a single pure tensor `v⁻¹ ⊗ₜ [z]`.
  have hpure : ∀ t : K ⊗[V] (R ⧸ I), ∃ (v : V) (_ : v ≠ 0) (z : R),
      t = (v : K)⁻¹ ⊗ₜ[V] Ideal.Quotient.mk I z := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      by_cases hcV : c ∈ V
      · refine ⟨1, one_ne_zero, (⟨c, hcV⟩ : V) • z, ?_⟩
        rw [show Ideal.Quotient.mk I ((⟨c, hcV⟩ : V) • z) = (⟨c, hcV⟩ : V) • Ideal.Quotient.mk I z
          from _root_.map_smul (Ideal.Quotient.mkₐ V I) ⟨c, hcV⟩ z, TensorProduct.tmul_smul]
        congr 1
        change c = (⟨c, hcV⟩ : V) • (1 : K)⁻¹; simp [Algebra.smul_def]
      · have hinvV : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hcV
        have hc0 : c ≠ 0 := fun h0 ↦ hcV (h0.symm ▸ V.zero_mem)
        refine ⟨⟨c⁻¹, hinvV⟩, fun h0 ↦ inv_ne_zero hc0 (congrArg Subtype.val h0), z, ?_⟩
        simp [inv_inv]
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨v₁, hv₁, z₁, rfl⟩ := ih₁
      obtain ⟨v₂, hv₂, z₂, rfl⟩ := ih₂
      refine ⟨v₁ * v₂, mul_ne_zero hv₁ hv₂, v₂ • z₁ + v₁ • z₂, ?_⟩
      rw [map_add,
        show Ideal.Quotient.mk I (v₂ • z₁) = v₂ • Ideal.Quotient.mk I z₁ from
          _root_.map_smul (Ideal.Quotient.mkₐ V I) v₂ z₁,
        show Ideal.Quotient.mk I (v₁ • z₂) = v₁ • Ideal.Quotient.mk I z₂ from
          _root_.map_smul (Ideal.Quotient.mkₐ V I) v₁ z₂,
        TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      congr 1
      · change (v₁ : K)⁻¹ ⊗ₜ _ = (v₂ • ((v₁ : K) * (v₂ : K))⁻¹) ⊗ₜ _
        congr 1; have : (v₂ : K) ≠ 0 := fun h ↦ hv₂ (Subtype.ext h)
        change (v₁ : K)⁻¹ = (v₂ : K) * ((v₁ : K) * (v₂ : K))⁻¹; field_simp
      · change (v₂ : K)⁻¹ ⊗ₜ _ = (v₁ • ((v₁ : K) * (v₂ : K))⁻¹) ⊗ₜ _
        congr 1; have : (v₁ : K) ≠ 0 := fun h ↦ hv₁ (Subtype.ext h)
        change (v₂ : K)⁻¹ = (v₁ : K) * ((v₁ : K) * (v₂ : K))⁻¹; field_simp
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨v, hv0, z, rfl⟩ := hpure t
    rw [hΦ_tmul] at ht
    have hvK0 : (v : K) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have hmk0 : Ideal.Quotient.mk IK (inclR z) = 0 := by
      have h1 := congrArg ((v : K) • ·) ht
      rw [smul_zero, smul_smul, mul_inv_cancel₀ hvK0, one_smul] at h1
      exact h1
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
    obtain ⟨y, hy⟩ := hmk0
    have ha_unitW : IsUnit (⟨a.1, M.localOrder_le_W_E β a.2⟩ : M.valRing) :=
      not_not.mp ((IsLocalRing.mem_maximalIdeal _).not.mp
        (fun hmax ↦ ha_red ((M.redMap_eq_zero_iff _).mpr hmax)))
    have ha0 : a.1 ≠ 0 := fun h0 ↦ ha_unitW.ne_zero (Subtype.ext h0)
    have hy_eq : y.1 = z.1 / a.1 := by
      have hzay : z.1 = a.1 * y.1 := congrArg Subtype.val hy
      rw [hzay, mul_div_cancel_left₀ _ ha0]
    -- `y ∈ D_K` and `y ∈ M.valRing` and `f_a(M.x) * y = z * w_a ∈ R` -> `y ∈ R`!
    obtain ⟨uW, huW⟩ := ha_unitW
    have hy_W : y.1 ∈ M.valRing := by
      have h1 :
          y.1 = ((⟨z.1, M.localOrder_le_W_E β z.2⟩ * (uW⁻¹ : M.valRingˣ).1 : M.valRing) : E) := by
        rw [hy_eq, div_eq_iff ha0]
        have hmul : (⟨z.1, M.localOrder_le_W_E β z.2⟩ * (uW⁻¹ : M.valRingˣ).1) *
            ⟨a.1, M.localOrder_le_W_E β a.2⟩ = ⟨z.1, M.localOrder_le_W_E β z.2⟩ := by
          rw [mul_assoc, ← huW, Units.inv_mul, mul_one]
        exact (congrArg Subtype.val hmul).symm
      rw [h1]; exact Subtype.prop _
    have hfy_R : Polynomial.aeval M.x (f_a.map V.subtype) * y.1 ∈ R := by
      have h1 : Polynomial.aeval M.x (f_a.map V.subtype) * y.1 = z.1 * w_a.1 := by
        rw [← hwa, hy_eq]; field_simp
      rw [h1]; exact R.mul_mem z.2 w_a.2
    obtain ⟨cfy, hcfy⟩ := hfy_R
    choose p_i g_i hg_i hci using fun i ↦ (cfy i).2
    let g₀ : V[X] := ∏ i : Fin M.n, g_i i
    have hg₀ : (g₀.map (IsLocalRing.residue V)).eval β ≠ 0 := by
      dsimp only [g₀]; rw [Polynomial.map_prod, Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg_i i
    -- Show `g₀(M.x) * y ∈ holomorphyRing {Q | M.x ∈ Q.integers} ∩ M.valRing = M.chart0Set`!
    have hg0y_chart : Polynomial.aeval M.x (g₀.map V.subtype) * y.1 ∈ M.chart0Set := by
      rw [M.chart0Set_eq_inter_W_E]
      refine ⟨mem_holomorphyRing_iff.mpr fun Q hQx ↦ ?_, mul_mem (M.aeval_V_mem g₀) hy_W⟩
      by_cases hQfib : Q ∈ M.fiberPlacesK β
      · have hg0_Q : Polynomial.aeval M.x (g₀.map V.subtype) ∈ Q.integers :=
          (mem_holomorphyRing_iff.mp
            ((M.chart0Set_eq_inter_W_E _).mp (M.aeval_V_mem_chart0Set g₀)).1) Q hQx
        exact mul_mem hg0_Q ((mem_holomorphyRing_iff.mp y.2) Q hQfib)
      · -- For `Q ∉ M.fiberPlacesK β` with `M.x ∈ Q.integers`, `f_a(M.x)⁻¹ ∈ Q.integers`!
        let hQdeg : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
        have hfa_Q_val1 : Q.valuation (Polynomial.aeval M.x (f_a.map V.subtype)) = 1 := by
          have hfa_int : Polynomial.aeval M.x (f_a.map V.subtype) ∈ Q.integers :=
            (mem_holomorphyRing_iff.mp
              ((M.chart0Set_eq_inter_W_E _).mp (M.aeval_V_mem_chart0Set f_a)).1) Q hQx
          refine le_antisymm ((Place.mem_integers_iff Q).mp hfa_int)
            (le_of_not_gt fun hlt ↦ ?_)
          have hev0 : placeEval hQdeg ⟨Polynomial.aeval M.x (f_a.map V.subtype), hfa_int⟩ = 0 :=
            (placeEval_eq_zero_iff hQdeg _).mpr hlt
          -- Since `placeEval` is a ring hom, `(f_a.map V.subtype).eval (placeEval hQdeg M.x) = 0`.
          let α : K := placeEval hQdeg ⟨M.x, hQx⟩
          have hroot : (f_a.map V.subtype).eval α = 0 := by
            rw [← hev0]
            have hlift : ∀ r : K[X], Polynomial.aeval M.x r =
                (Polynomial.aeval (⟨M.x, hQx⟩ : Q.integers) r : E) := fun r ↦ by
              induction r using Polynomial.induction_on' with
              | add q₁ q₂ h₁ h₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
              | monomial k t => simp only [Polynomial.aeval_monomial]; rfl
            have hsub : (⟨Polynomial.aeval M.x (f_a.map V.subtype), hfa_int⟩ : Q.integers) =
                Polynomial.aeval (⟨M.x, hQx⟩ : Q.integers) (f_a.map V.subtype) :=
              Subtype.ext (hlift (f_a.map V.subtype))
            rw [hsub]
            have hev_r : ∀ r : K[X],
                r.eval α = placeEval hQdeg (Polynomial.aeval (⟨M.x, hQx⟩ : Q.integers) r) :=
              fun r ↦ by
                induction r using Polynomial.induction_on' with
                | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
                | monomial k t =>
                  rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow]
                  congr 1; exact (placeEval_algebraMap hQdeg t).symm
            exact hev_r (f_a.map V.subtype)
          -- Every root `α` of monic `f_a ∈ V[X]` lies in `V` and reduces to `β`!
          have hαV : α ∈ V := by
            have hint : IsIntegral V α := ⟨f_a, hf_mon, by
              change Polynomial.eval₂ V.subtype α f_a = 0; rwa [← Polynomial.eval_map]⟩
            obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
            exact hw ▸ w.2
          have hres_eq : IsLocalRing.residue V ⟨α, hαV⟩ = β := by
            have hbar0 : (f_a.map (IsLocalRing.residue V)).eval (IsLocalRing.residue V ⟨α, hαV⟩) =
                0 := by
              have h1 : f_a.eval ⟨α, hαV⟩ = 0 := V.subtype_injective (by
                rw [map_zero, ← Polynomial.eval_map_apply]; exact hroot)
              have h2 := congrArg (IsLocalRing.residue V) h1
              rwa [map_zero, ← Polynomial.eval_map_apply] at h2
            rw [hf_bar, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C] at hbar0
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hbar0)
          exact hQfib ⟨⟨hQx, hαV⟩, hres_eq⟩
        have hfa_inv_int : (Polynomial.aeval M.x (f_a.map V.subtype))⁻¹ ∈ Q.integers := by
          rw [Place.mem_integers_iff, map_inv₀, hfa_Q_val1, inv_one]
        have hfa0 : Polynomial.aeval M.x (f_a.map V.subtype) ≠ 0 :=
          Q.valuation.ne_zero_iff.mp (by rw [hfa_Q_val1]; exact one_ne_zero)
        -- `g₀(M.x) * (f_a(M.x) * y) ∈ M.chart0Set ⊆ Q.integers`!
        have hg0fy_chart : Polynomial.aeval M.x (g₀.map V.subtype) *
            (Polynomial.aeval M.x (f_a.map V.subtype) * y.1) ∈ M.chart0Set := by
          refine ⟨fun i ↦ p_i i * ∏ j ∈ Finset.univ.erase i, g_i j, ?_⟩
          rw [hcfy, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc]; congr 1
          have hg0_fac : g₀ = g_i i * ∏ j ∈ Finset.univ.erase i, g_i j :=
            (Finset.mul_prod_erase Finset.univ g_i (Finset.mem_univ i)).symm
          have hgi0 : Polynomial.aeval M.x ((g_i i).map V.subtype) ≠ 0 := fun h0 ↦ by
            have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x ((g_i i).map V.subtype),
              M.aeval_V_mem (g_i i)⟩ : M.valRing) = 0 from Subtype.ext h0)
            rw [M.redMap_aeval_V, map_zero] at h1
            exact hg_i i (by rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm),
              Polynomial.eval_zero])
          rw [hg0_fac, hci i, Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul, map_div₀,
            M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly]
          field_simp
        have hg0fy_Q : Polynomial.aeval M.x (g₀.map V.subtype) *
            (Polynomial.aeval M.x (f_a.map V.subtype) * y.1) ∈ Q.integers :=
          (mem_holomorphyRing_iff.mp ((M.chart0Set_eq_inter_W_E _).mp hg0fy_chart).1) Q hQx
        have hfac : Polynomial.aeval M.x (g₀.map V.subtype) * y.1 =
            (Polynomial.aeval M.x (f_a.map V.subtype))⁻¹ *
              (Polynomial.aeval M.x (g₀.map V.subtype) *
                (Polynomial.aeval M.x (f_a.map V.subtype) * y.1)) := by field_simp
        rw [hfac]
        exact mul_mem hfa_inv_int hg0fy_Q
    -- From `g₀(M.x) * y ∈ M.chart0Set` with `ḡ₀(β) ≠ 0`, conclude `y ∈ R`!
    obtain ⟨c0, hc0⟩ := hg0y_chart
    have hy_R : y.1 ∈ R := by
      refine ⟨fun i ↦ ⟨algebraMap K[X] (RatFunc K) ((c0 i).map V.subtype) /
        algebraMap K[X] (RatFunc K) (g₀.map V.subtype), c0 i, g₀, hg₀, rfl⟩, ?_⟩
      have hg0_ne : Polynomial.aeval M.x (g₀.map V.subtype) ≠ 0 := fun h0 ↦ by
        have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g₀.map V.subtype),
          M.aeval_V_mem g₀⟩ : M.valRing) = 0 from Subtype.ext h0)
        rw [M.redMap_aeval_V, map_zero] at h1
        exact hg₀ (by
          rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
      apply mul_left_cancel₀ hg0_ne
      rw [hc0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly]; field_simp
    have hz_in_I : z ∈ I := Ideal.mem_span_singleton.mpr
      ⟨⟨y.1, hy_R⟩, Subtype.ext (show z.1 = a.1 * y.1 from congrArg Subtype.val hy)⟩
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hz_in_I, TensorProduct.tmul_zero]
  -- Surjectivity of `Φ`: clear poles of `y ∈ D_K` outside `M.fiberPlacesK β`, then clear `V`.
  have hΦ_surj : Function.Surjective Φ := fun q ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨v, hv0, hvy_R⟩ := exists_scale_mem_localOrder_of_holomorphyFiber M β y
    refine ⟨(v : K)⁻¹ ⊗ₜ[V] Ideal.Quotient.mk I ⟨algebraMap K E v.1 * y.1, hvy_R⟩, ?_⟩
    rw [hΦ_tmul]
    have hvK0 : (v : K) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have hEq : (v : K)⁻¹ • Ideal.Quotient.mk IK (inclR ⟨algebraMap K E v.1 * y.1, hvy_R⟩) =
        Ideal.Quotient.mk IK ((v : K)⁻¹ • inclR ⟨algebraMap K E v.1 * y.1, hvy_R⟩) :=
      (_root_.map_smul (Ideal.Quotient.mkₐ K IK) _ _).symm
    rw [hEq]
    congr 1; apply Subtype.ext
    change (v : K)⁻¹ • (algebraMap K E v.1 * y.1) = y.1
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hvK0, map_one, one_mul]
  refine ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩, fun r z c ↦ ?_⟩
  change Φ (c ⊗ₜ[V] Ideal.Quotient.mk I (r * z)) =
    Ideal.Quotient.mk IK (inclR r) * Φ (c ⊗ₜ[V] Ideal.Quotient.mk I z)
  rw [hΦ_tmul, hΦ_tmul, map_mul, map_mul, mul_smul_comm]

private lemma scalarTower_quotient_of_comp {R S B : Type*} [CommRing R] [CommRing S]
    [CommRing B] [Algebra R S] [Algebra S B] (I : Ideal B) :
    let _ : Algebra R (B ⧸ I) :=
      ((algebraMap S (B ⧸ I)).comp (algebraMap R S)).toAlgebra
    IsScalarTower R S (B ⧸ I) := by
  intro _
  refine ⟨fun r s y ↦ ?_⟩
  rw [Algebra.smul_def r s, Algebra.smul_def (algebraMap R S r * s) y,
    Algebra.smul_def s y, Algebra.smul_def r (algebraMap S (B ⧸ I) s * y)]
  change algebraMap S (B ⧸ I) (algebraMap R S r * s) * y =
    algebraMap S (B ⧸ I) (algebraMap R S r) * (algebraMap S (B ⧸ I) s * y)
  rw [map_mul, mul_assoc]

/-- Special-fiber base-change equivalence
`ResidueField V ⊗[V] (R_β ⧸ (a)) ≃ₗ[ResidueField V] holomorphyRing (M.fiberPlacesBar β) ⧸ (ā)`
commuting with multiplication by any `r ∈ R_β`. -/
private theorem exists_localOrder_baseChangeRes_equiv (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) (a : M.localOrderSubring β) :
    let _ : Algebra V (M.localOrderSubring β) := M.localOrderAlgebraV β
    let I : Ideal (M.localOrderSubring β) := Ideal.span ({a} : Set (M.localOrderSubring β))
    let B_β := holomorphyRing (M.fiberPlacesBar β)
    let aB : B_β := ⟨M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩,
      redMap_localOrder_mem_fiberPlacesBar M β a⟩
    let IB : Ideal B_β := Ideal.span ({aB} : Set B_β)
    ∃ eB : (ResidueField V ⊗[V] (M.localOrderSubring β ⧸ I)) ≃ₗ[ResidueField V] (B_β ⧸ IB),
      ∀ (r z : M.localOrderSubring β) (c : ResidueField V)
        (hr_mem : M.redMap ⟨r.1, M.localOrder_le_W_E β r.2⟩ ∈ B_β),
        eB (c ⊗ₜ[V] Ideal.Quotient.mk I (r * z)) =
          Ideal.Quotient.mk IB ⟨M.redMap ⟨r.1, M.localOrder_le_W_E β r.2⟩, hr_mem⟩ *
            eB (c ⊗ₜ[V] Ideal.Quotient.mk I z) := by
  classical
  let _ : Algebra V (M.localOrderSubring β) := M.localOrderAlgebraV β
  let R := M.localOrderSubring β
  let I : Ideal R := Ideal.span ({a} : Set R)
  let B_β := holomorphyRing (M.fiberPlacesBar β)
  let redR : R →+* B_β :=
    { toFun := fun z ↦ ⟨M.redMap ⟨z.1, M.localOrder_le_W_E β z.2⟩,
        redMap_localOrder_mem_fiberPlacesBar M β z⟩
      map_one' := Subtype.ext (map_one M.redMap)
      map_mul' := fun x y ↦ Subtype.ext (map_mul M.redMap ⟨x.1, _⟩ ⟨y.1, _⟩)
      map_zero' := Subtype.ext (map_zero M.redMap)
      map_add' := fun x y ↦ Subtype.ext (map_add M.redMap ⟨x.1, _⟩ ⟨y.1, _⟩) }
  have hredR_surj : Function.Surjective redR := fun y ↦ by
    obtain ⟨z, hz⟩ := exists_localOrder_redMap_eq M β y
    exact ⟨z, Subtype.ext hz⟩
  -- Kernel of `redR : R →+* B_β` equals `𝔪_V · R`!
  have hker_redR : ∀ u : R, redR u = 0 →
      ∃ (π : V) (_ : π ∈ IsLocalRing.maximalIdeal V) (u' : R), u = algebraMap V R π * u' := by
    intro u hu0
    obtain ⟨cu, hcu⟩ := u.2
    have hmaxW :
        (⟨u.1, M.localOrder_le_W_E β u.2⟩ : M.valRing) ∈ IsLocalRing.maximalIdeal M.valRing :=
      (M.redMap_eq_zero_iff _).mp (congrArg Subtype.val hu0)
    have hmaxG := (M.mem_maximalIdeal_W_E_iff_coords hcu).mp hmaxW
    choose p_i g_i hg_i hci using fun i ↦ (cu i).2
    -- Every coefficient of every `p_i` lies in `maximalIdeal V`.
    have hp_max : ∀ (i : Fin M.n) (k : ℕ), (p_i i).coeff k ∈ IsLocalRing.maximalIdeal V := by
      intro i k
      obtain ⟨hiW, hi_max⟩ := hmaxG i
      by_contra hnot
      have huV : IsUnit ((p_i i).coeff k) :=
        not_not.mp ((IsLocalRing.mem_maximalIdeal _).not.mp hnot)
      have hv_p : polyGaussValuation V ((p_i i).map V.subtype) = 1 := by
        refine le_antisymm ((polyGaussValuation_le_one_iff V _).mpr fun j ↦ by
          rw [Polynomial.coeff_map]; exact ((p_i i).coeff j).2) ?_
        have hvk : V.valuation (((p_i i).map V.subtype).coeff k) = 1 := by
          rw [Polynomial.coeff_map]; exact (V.valuation_eq_one_iff _).mp huV
        rw [← hvk]
        exact le_polyGaussValuation_coeff V ((p_i i).map V.subtype) k
      have hv_g : polyGaussValuation V ((g_i i).map V.subtype) = 1 := by
        refine le_antisymm ((polyGaussValuation_le_one_iff V _).mpr fun j ↦ by
          rw [Polynomial.coeff_map]; exact ((g_i i).coeff j).2) ?_
        have hbar : (g_i i).map (IsLocalRing.residue V) ≠ 0 := fun h0 ↦
          hg_i i (by rw [h0, Polynomial.eval_zero])
        have hex : ∃ j, IsLocalRing.residue V ((g_i i).coeff j) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hbar (by ext j; rw [Polynomial.coeff_map, Polynomial.coeff_zero]; exact hall j)
        obtain ⟨j, hj⟩ := hex
        have hvj : V.valuation (((g_i i).map V.subtype).coeff j) = 1 := by
          rw [Polynomial.coeff_map]
          exact (V.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hj)
        rw [← hvj]
        exact le_polyGaussValuation_coeff V ((g_i i).map V.subtype) j
      have hval1 : ratFuncGaussValuation V (cu i).1 = 1 := by
        rw [hci i, map_div₀, ratFuncGaussValuation_algebraMap_poly,
          ratFuncGaussValuation_algebraMap_poly, hv_p, hv_g, div_one]
      have hnz : (cu i).1 ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hval1; exact zero_ne_one hval1
      have hunitG : IsUnit (⟨(cu i).1, hiW⟩ : ratFuncGaussValSubring V) :=
        isUnit_iff_exists_inv.mpr ⟨⟨(cu i).1⁻¹, by
          rw [mem_ratFuncGaussValSubring_iff, map_inv₀, hval1, inv_one]⟩,
          Subtype.ext (mul_inv_cancel₀ hnz)⟩
      exact (IsLocalRing.mem_maximalIdeal _).mp hi_max hunitG
    let S_all : Finset (Fin M.n × ℕ) := Finset.univ.biUnion fun i ↦
      ((p_i i).support).image (i, ·)
    obtain ⟨π, hπ_max, d_c, hd_c⟩ := exists_factor_maximalIdeal_of_finset V S_all
      (fun pair ↦ (p_i pair.1).coeff pair.2) (fun pair _ ↦ hp_max pair.1 pair.2)
    let q_i : Fin M.n → V[X] := fun i ↦
      ∑ k ∈ (p_i i).support, Polynomial.monomial k (d_c (i, k))
    have hpi_eq : ∀ i, p_i i = Polynomial.C π * q_i i := fun i ↦ by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      change (p_i i).coeff k = (Polynomial.C π * q_i i).coeff k
      rw [Polynomial.coeff_C_mul]
      change (p_i i).coeff k = π * (Polynomial.lcoeff V k) (q_i i)
      dsimp only [q_i]; rw [map_sum]
      change (p_i i).coeff k =
        π * ∑ j ∈ (p_i i).support, (Polynomial.monomial j (d_c (i, j))).coeff k
      simp only [Polynomial.coeff_monomial]
      by_cases hk : k ∈ (p_i i).support
      · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h),
          Finsupp.single_eq_same]
        exact hd_c (i, k)
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hk⟩)
      · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)],
          mul_zero, Polynomial.notMem_support_iff.mp hk]
    refine ⟨π, hπ_max, ⟨∑ i, M.ratFuncEmb (algebraMap K[X] (RatFunc K) ((q_i i).map V.subtype) /
        algebraMap K[X] (RatFunc K) ((g_i i).map V.subtype)) * M.b i,
      ⟨fun i ↦ ⟨_, q_i i, g_i i, hg_i i, rfl⟩, rfl⟩⟩, Subtype.ext ?_⟩
    change u.1 = algebraMap K E π.1 * _
    rw [hcu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hci i, hpi_eq i, Polynomial.map_mul, Polynomial.map_C, map_mul, mul_div_assoc, map_mul,
      M.ratFuncEmb_algebraMap_poly, Polynomial.aeval_C, mul_assoc]
    rfl
  -- Build `Φ : ResidueField V ⊗[V] (R ⧸ I) →ₗ[ResidueField V] (B_β ⧸ IB)`.
  let aB : B_β := redR a
  let IB : Ideal B_β := Ideal.span ({aB} : Set B_β)
  let _ : Algebra V (B_β ⧸ IB) :=
    ((algebraMap (ResidueField V) (B_β ⧸ IB)).comp (IsLocalRing.residue V)).toAlgebra
  have _ : IsScalarTower V (ResidueField V) (B_β ⧸ IB) :=
    scalarTower_quotient_of_comp IB
  let qRing : (R ⧸ I) →+* (B_β ⧸ IB) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk IB).comp redR) fun z hz ↦ by
      rw [Ideal.mem_span_singleton] at hz
      obtain ⟨w, rfl⟩ := hz
      rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨redR w, rfl⟩
  let qLin : (R ⧸ I) →ₗ[V] (B_β ⧸ IB) :=
    { toFun := qRing
      map_add' := qRing.map_add
      map_smul' := fun v x ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [show v • Ideal.Quotient.mk I z = Ideal.Quotient.mk I (v • z) from
          (_root_.map_smul (Ideal.Quotient.mkₐ V I) v z).symm]
        change Ideal.Quotient.mk IB (redR (algebraMap V R v * z)) =
          v • Ideal.Quotient.mk IB (redR z)
        have hrv : redR (algebraMap V R v) =
            algebraMap (ResidueField V) B_β (IsLocalRing.residue V v) :=
          Subtype.ext (M.redMap_algebraMap v)
        rw [map_mul, hrv, ← Algebra.smul_def, ← IsScalarTower.algebraMap_smul (ResidueField V) v]
        exact _root_.map_smul (Ideal.Quotient.mkₐ (ResidueField V) IB)
          (IsLocalRing.residue V v) (redR z) }
  let Φ : (ResidueField V ⊗[V] (R ⧸ I)) →ₗ[ResidueField V] (B_β ⧸ IB) :=
    qLin.liftBaseChange (ResidueField V)
  have hΦ_tmul : ∀ (c : ResidueField V) (z : R),
      Φ (c ⊗ₜ[V] Ideal.Quotient.mk I z) = c • Ideal.Quotient.mk IB (redR z) := fun c z ↦ by
    dsimp only [Φ]; rw [LinearMap.liftBaseChange_tmul]; rfl
  have hpure : ∀ t : ResidueField V ⊗[V] (R ⧸ I), ∃ z : R,
      t = (1 : ResidueField V) ⊗ₜ[V] Ideal.Quotient.mk I z := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      obtain ⟨v, rfl⟩ := IsLocalRing.residue_surjective c
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨v • z, ?_⟩
      rw [show Ideal.Quotient.mk I (v • z) = v • Ideal.Quotient.mk I z from
        _root_.map_smul (Ideal.Quotient.mkₐ V I) v z, TensorProduct.tmul_smul]; congr 1
      change IsLocalRing.residue V v = v • (1 : ResidueField V)
      rw [Algebra.smul_def, mul_one]; rfl
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨z₁, rfl⟩ := ih₁; obtain ⟨z₂, rfl⟩ := ih₂
      exact ⟨z₁ + z₂, by rw [map_add, TensorProduct.tmul_add]⟩
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨z, rfl⟩ := hpure t
    rw [hΦ_tmul, one_smul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ht
    obtain ⟨y, hy⟩ := ht
    obtain ⟨w, hw⟩ := hredR_surj y
    have hdiff0 : redR (z - a * w) = 0 := by rw [map_sub, map_mul, hw, hy, sub_self]
    obtain ⟨π, hπ_max, u', hu'⟩ := hker_redR (z - a * w) hdiff0
    have hz_mk : Ideal.Quotient.mk I z = π • Ideal.Quotient.mk I u' := by
      have h1 : z - algebraMap V R π * u' ∈ I := by
        rw [← hu', sub_sub_cancel]; exact Ideal.mem_span_singleton.mpr ⟨w, rfl⟩
      have h0 : Ideal.Quotient.mk I (z - algebraMap V R π * u') = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr h1
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, ← Algebra.smul_def]
      exact _root_.map_smul (Ideal.Quotient.mkₐ V I) π u'
    rw [hz_mk, ← TensorProduct.smul_tmul]
    have hπ0 : π • (1 : ResidueField V) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact RingHom.mem_ker.mp ((IsLocalRing.ker_residue (R := V)).symm ▸ hπ_max)
    rw [hπ0, TensorProduct.zero_tmul]
  have hΦ_surj : Function.Surjective Φ := fun q ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨z, rfl⟩ := hredR_surj y
    exact ⟨(1 : ResidueField V) ⊗ₜ[V] Ideal.Quotient.mk I z, by rw [hΦ_tmul, one_smul]⟩
  refine ⟨LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩, fun r z c hr_mem ↦ ?_⟩
  change Φ (c ⊗ₜ[V] Ideal.Quotient.mk I (r * z)) =
    Ideal.Quotient.mk IB ⟨M.redMap ⟨r.1, M.localOrder_le_W_E β r.2⟩, hr_mem⟩ *
      Φ (c ⊗ₜ[V] Ideal.Quotient.mk I z)
  rw [hΦ_tmul, hΦ_tmul, map_mul, map_mul, mul_smul_comm]
  rfl

private theorem rootMultiplicity_prod_X_sub_C_pow {k ι : Type*} [Field k] [DecidableEq k]
    (S : Finset ι) (c : ι → k) (e : ι → ℕ) :
    Polynomial.rootMultiplicity (1 : k)
        (∏ i ∈ S, (Polynomial.X - Polynomial.C (c i)) ^ e i) =
      ∑ i ∈ S.filter (fun i ↦ c i = 1), e i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.filter_insert]
    have hne1 : (Polynomial.X - Polynomial.C (c i)) ^ e i ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hne2 : ∏ j ∈ t, (Polynomial.X - Polynomial.C (c j)) ^ e j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2), ih]
    by_cases hci : c i = 1
    · simp only [hci, ↓reduceIte, Finset.sum_insert (fun h ↦ hi (Finset.mem_filter.mp h).1),
        Polynomial.rootMultiplicity_X_sub_C_pow]
    · simp only [hci, ↓reduceIte]
      have hm0 : Polynomial.rootMultiplicity (1 : k)
          ((Polynomial.X - Polynomial.C (c i)) ^ e i) = 0 :=
        Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hroot ↦ by
          have hev : ((Polynomial.X - Polynomial.C (c i)) ^ e i).eval (1 : k) = 0 := hroot
          rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hev
          exact absurd (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hev)).symm hci
      rw [hm0, zero_add]

private theorem linearEquiv_conj_baseChange_eq {R A M N : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N]
    (T : M →ₗ[R] M) (mulA : N →ₗ[A] N) (e : (A ⊗[R] M) ≃ₗ[A] N)
    (h : ∀ (a : A) (m : M), e (a ⊗ₜ[R] T m) = mulA (e (a ⊗ₜ[R] m))) :
    e.conj (T.baseChange A) = mulA := by
  have hcomp : ∀ t : A ⊗[R] M, e ((T.baseChange A) t) = mulA (e t) := fun t ↦ by
    refine TensorProduct.inductionOn t (fun a m ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [LinearMap.baseChange_tmul]; exact h a m
    · rw [map_add, map_add, map_add, map_add, hx, hy]
  apply LinearMap.ext; intro x
  obtain ⟨t, rfl⟩ := e.surjective x
  change e ((T.baseChange A) (e.symm (e t))) = mulA (e t)
  rw [e.symm_apply_apply]
  exact hcomp t

private theorem placeEval_congr_place {k F : Type*} [Field k] [Field F] [Algebra k F]
    {P₁ P₂ : Place k F} (hP : P₁ = P₂)
    (hd₁ : P₁.degree = 1) (hd₂ : P₂.degree = 1)
    {x : F} (hx₁ : x ∈ P₁.integers) (hx₂ : x ∈ P₂.integers) :
    placeEval hd₁ ⟨x, hx₁⟩ = placeEval hd₂ ⟨x, hx₂⟩ := by
  subst hP; rfl

/-- Helper for Case 2 (`0 < P.ord aB`) of `ord_redMap_eq_divisorSpecHom_of_localOrder`:
given a CRT separator `rB` lifted to `r₀ ∈ M.localOrderSubring β`, comparing `rootMultiplicity 1`
of `T.charpoly.map (residue V)` across generic and special fibers yields the order identity. -/
private theorem ord_eq_sum_of_localOrder_crt
    [DecidableEq (Place (ResidueField V) E_bar)]
    (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V)
    (a : M.localOrderSubring β) (ha_red : M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ ≠ 0)
    (ha0 : a.1 ≠ 0) (P : Place (ResidueField V) E_bar)
    (S_a_K : Finset (Place K E))
    (hSaK : ∀ Q, Q ∈ S_a_K ↔ Q ∈ M.fiberPlacesK β ∧ 0 < Q.ord a.1)
    (S_a_B : Finset (Place (ResidueField V) E_bar))
    (hSaB : ∀ P', P' ∈ S_a_B ↔ P' ∈ M.fiberPlacesBar β ∧
      0 < P'.ord (M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩))
    (hP_in : P ∈ S_a_B)
    (hP_nn : 0 ≤ P.ord (M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩))
    (Q₀B : Place (ResidueField V) E_bar) (hQ₀B : Q₀B ∉ M.fiberPlacesBar β)
    (Q₀K : Place K E) (hQ₀K : Q₀K ∉ M.fiberPlacesK β)
    (rB : holomorphyRing (M.fiberPlacesBar β))
    (hrB1 : let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
      placeEval (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
        ⟨rB.1, (mem_holomorphyRing_iff.mp rB.2) P ((hSaB P).mp hP_in).1⟩ = 1)
    (hrB0 : let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
      ∀ Q (hQ : Q ∈ S_a_B), Q ≠ P →
        placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
          ⟨rB.1, (mem_holomorphyRing_iff.mp rB.2) Q ((hSaB Q).mp hQ).1⟩ = 0)
    (r₀ : M.localOrderSubring β)
    (hr₀ : M.redMap ⟨r₀.1, M.localOrder_le_W_E β r₀.2⟩ = rB.1) :
    P.ord (M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩) =
      ∑ Q ∈ S_a_K.filter (fun Q ↦ M.specPlace Q = P), Q.ord a.1 := by
  classical
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  let _ : Algebra V (M.localOrderSubring β) := M.localOrderAlgebraV β
  let R := M.localOrderSubring β
  let I : Ideal R := Ideal.span ({a} : Set R)
  have ⟨hfinV, hfreeV⟩ := M.module_finite_free_localOrder_quot β a ha_red
  let D_K := holomorphyRing (M.fiberPlacesK β)
  let aK : D_K := ⟨a.1, M.localOrder_le_holomorphyFiber β a.2⟩
  let IK : Ideal D_K := Ideal.span ({aK} : Set D_K)
  obtain ⟨eK, heK⟩ := exists_localOrder_baseChangeK_equiv M β a ha_red
  obtain ⟨eB, heB⟩ := exists_localOrder_baseChangeRes_equiv M β a
  let B_β := holomorphyRing (M.fiberPlacesBar β)
  let aB : B_β := ⟨M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩,
    redMap_localOrder_mem_fiberPlacesBar M β a⟩
  let IB : Ideal B_β := Ideal.span ({aB} : Set B_β)
  have hfinK : FiniteDimensional K (D_K ⧸ IK) := Module.Finite.equiv eK
  have hfinB : FiniteDimensional (ResidueField V) (B_β ⧸ IB) := Module.Finite.equiv eB
  let T : (R ⧸ I) →ₗ[V] (R ⧸ I) :=
    { toFun := fun x ↦ Ideal.Quotient.mk I r₀ * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun v x ↦ by rw [mul_smul_comm]; rfl }
  let rK : D_K := ⟨r₀.1, M.localOrder_le_holomorphyFiber β r₀.2⟩
  let mulK : (D_K ⧸ IK) →ₗ[K] (D_K ⧸ IK) :=
    { toFun := fun x ↦ Ideal.Quotient.mk IK rK * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun c x ↦ by rw [mul_smul_comm]; rfl }
  let mulB : (B_β ⧸ IB) →ₗ[ResidueField V] (B_β ⧸ IB) :=
    { toFun := fun x ↦ Ideal.Quotient.mk IB rB * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun c x ↦ by rw [mul_smul_comm]; rfl }
  have hconjK : eK.conj (T.baseChange K) = mulK :=
    linearEquiv_conj_baseChange_eq T mulK eK fun c y ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact heK r₀ z c
  have hconjB : eB.conj (T.baseChange (ResidueField V)) = mulB :=
    linearEquiv_conj_baseChange_eq T mulB eB fun c y ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hr_mem : M.redMap ⟨r₀.1, M.localOrder_le_W_E β r₀.2⟩ ∈ B_β := hr₀.symm ▸ rB.2
      have h1 := heB r₀ z c hr_mem
      have h2 : (⟨M.redMap ⟨r₀.1, M.localOrder_le_W_E β r₀.2⟩, hr_mem⟩ : B_β) = rB :=
        Subtype.ext hr₀
      rwa [h2] at h1
  let _ : Module.Free K (D_K ⧸ IK) := Module.Free.of_divisionRing K _
  let _ : Module.Free (ResidueField V) (B_β ⧸ IB) := Module.Free.of_divisionRing (ResidueField V) _
  have hcharK : T.charpoly.map V.subtype =
      ∏ Q ∈ S_a_K.attach,
        (Polynomial.X - Polynomial.C (placeEval
          (Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨rK.1, (mem_holomorphyRing_iff.mp rK.2) Q.1 ((hSaK Q.1).mp Q.2).1⟩)) ^
          (Q.1.ord a.1).toNat := by
    rw [show V.subtype = algebraMap V K from rfl, ← LinearMap.charpoly_baseChange T K,
      ← LinearEquiv.charpoly_conj eK, hconjK]
    exact charpoly_mulLeft_holomorphyQuot hFE hQ₀K aK ha0 S_a_K hSaK rK
  have hcharV : T.charpoly =
      ∏ Q ∈ S_a_K.attach,
        (Polynomial.X - Polynomial.C (⟨placeEval
          (Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨r₀.1, (M.localOrder_subset_composite β ((hSaK Q.1).mp Q.2).1 r₀.2).1⟩,
          (M.localOrder_subset_composite β ((hSaK Q.1).mp Q.2).1 r₀.2).2⟩ : V)) ^
          (Q.1.ord a.1).toNat := by
    apply Polynomial.map_injective V.subtype V.subtype_injective
    rw [hcharK, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun Q _ ↦ ?_
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hcharB1 : T.charpoly.map (IsLocalRing.residue V) =
      ∏ P' ∈ S_a_B.attach,
        (Polynomial.X - Polynomial.C (placeEval
          (P'.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
          ⟨rB.1, (mem_holomorphyRing_iff.mp rB.2) P'.1 ((hSaB P'.1).mp P'.2).1⟩)) ^
          (P'.1.ord aB.1).toNat := by
    rw [show IsLocalRing.residue V = algebraMap V (ResidueField V) from rfl,
      ← LinearMap.charpoly_baseChange T (ResidueField V), ← LinearEquiv.charpoly_conj eB, hconjB]
    exact charpoly_mulLeft_holomorphyQuot hFE_bar hQ₀B aB ha_red S_a_B hSaB rB
  have hcharB2 : T.charpoly.map (IsLocalRing.residue V) =
      ∏ Q ∈ S_a_K,
        (Polynomial.X - Polynomial.C (if M.specPlace Q = P then (1 : ResidueField V) else 0)) ^
          (Q.ord a.1).toNat := by
    rw [hcharV, Polynomial.map_prod, ← Finset.prod_attach S_a_K]
    refine Finset.prod_congr rfl fun Q _ ↦ ?_
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 3
    obtain ⟨hQ_fib, hQ_pos⟩ := (hSaK Q.1).mp Q.2
    rw [← M.specPlace_localOrder_eval β hQ_fib r₀.2]
    have hsp_in : M.specPlace Q.1 ∈ S_a_B := by
      refine (hSaB _).mpr ⟨(M.specPlace_mem_fiberPlacesBar_iff β Q.1).mpr hQ_fib, ?_⟩
      have hsp_a := M.specPlace_localOrder_eval β hQ_fib a.2
      have hQa0 : placeEval (Q.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨a.1, (M.localOrder_subset_composite β hQ_fib a.2).1⟩ = 0 :=
        (placeEval_eq_zero_iff _ _).mpr ((Q.1.valuation_lt_one_iff_ord_pos ha0).mpr hQ_pos)
      have hres0 : IsLocalRing.residue V
          ⟨placeEval _ ⟨a.1, (M.localOrder_subset_composite β hQ_fib a.2).1⟩,
            (M.localOrder_subset_composite β hQ_fib a.2).2⟩ = 0 := by
        have : (⟨placeEval _ ⟨a.1, (M.localOrder_subset_composite β hQ_fib a.2).1⟩,
            (M.localOrder_subset_composite β hQ_fib a.2).2⟩ : V) = 0 := Subtype.ext hQa0
        rw [this, map_zero]
      exact ((M.specPlace Q.1).valuation_lt_one_iff_ord_pos ha_red).mp
        ((placeEval_eq_zero_iff _ _).mp (hsp_a.trans hres0))
    have hsub : (⟨M.redMap ⟨r₀.1, M.localOrder_le_W_E β r₀.2⟩,
        M.specPlace_localOrder_mem_integers β hQ_fib r₀.2⟩ : (M.specPlace Q.1).integers) =
        ⟨rB.1, (mem_holomorphyRing_iff.mp rB.2) (M.specPlace Q.1)
          ((M.specPlace_mem_fiberPlacesBar_iff β Q.1).mpr hQ_fib)⟩ := Subtype.ext hr₀
    rw [hsub]
    by_cases hsp : M.specPlace Q.1 = P
    · simp only [hsp, ↓reduceIte]
      exact (placeEval_congr_place hsp _ _ _ _).trans hrB1
    · simp only [hsp, ↓reduceIte]
      exact hrB0 (M.specPlace Q.1) hsp_in hsp
  have hL : Polynomial.rootMultiplicity (1 : ResidueField V)
      (T.charpoly.map (IsLocalRing.residue V)) = (P.ord aB.1).toNat := by
    rw [hcharB1]
    have hrew : (∏ P' ∈ S_a_B.attach,
          (Polynomial.X - Polynomial.C (placeEval
            (P'.1.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
            ⟨rB.1, (mem_holomorphyRing_iff.mp rB.2) P'.1 ((hSaB P'.1).mp P'.2).1⟩)) ^
            (P'.1.ord aB.1).toNat) =
        ∏ P' ∈ S_a_B, (Polynomial.X - Polynomial.C (if P' = P then (1 : ResidueField V) else 0)) ^
          (P'.ord aB.1).toNat := by
      rw [← Finset.prod_attach S_a_B]
      refine Finset.prod_congr rfl fun P' _ ↦ ?_
      by_cases hEq : P'.1 = P
      · simp only [hEq, ↓reduceIte]
        congr 3
        exact (placeEval_congr_place hEq _ _ _ _).trans hrB1
      · simp only [hEq, ↓reduceIte, hrB0 P'.1 P'.2 hEq]
    rw [hrew, rootMultiplicity_prod_X_sub_C_pow S_a_B
      (fun P' ↦ if P' = P then (1 : ResidueField V) else 0) (fun P' ↦ (P'.ord aB.1).toNat)]
    have hfilt : S_a_B.filter (fun P' ↦ (if P' = P then (1 : ResidueField V) else 0) = 1) =
        {P} := by
      ext P'; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hif⟩; by_contra hne; simp only [hne, ↓reduceIte] at hif; exact zero_ne_one hif
      · rintro rfl; exact ⟨hP_in, by simp⟩
    rw [hfilt, Finset.sum_singleton]
  have hR : Polynomial.rootMultiplicity (1 : ResidueField V)
      (T.charpoly.map (IsLocalRing.residue V)) =
      ∑ Q ∈ S_a_K.filter (fun Q ↦ M.specPlace Q = P), (Q.ord a.1).toNat := by
    rw [hcharB2, rootMultiplicity_prod_X_sub_C_pow S_a_K
      (fun Q ↦ if M.specPlace Q = P then (1 : ResidueField V) else 0)
      (fun Q ↦ (Q.ord a.1).toNat)]
    congr 1; ext Q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hQ, hif⟩
      refine ⟨hQ, ?_⟩
      by_contra hne; simp only [hne, ↓reduceIte] at hif; exact zero_ne_one hif
    · rintro ⟨hQ, hsp⟩; exact ⟨hQ, by simp only [hsp, ↓reduceIte]⟩
  have hnat : (P.ord aB.1).toNat =
      ∑ Q ∈ S_a_K.filter (fun Q ↦ M.specPlace Q = P), (Q.ord a.1).toNat := hL.symm.trans hR
  have hint := congrArg (Nat.cast (R := ℤ)) hnat
  rw [Int.toNat_of_nonneg hP_nn, Nat.cast_sum] at hint
  rw [show M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ = aB.1 from rfl, hint]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  have hQ_pos : 0 < Q.ord a.1 := ((hSaK Q).mp (Finset.mem_filter.mp hQ).1).2
  exact Int.toNat_of_nonneg hQ_pos.le

/-- **Chart-0 Order Equality on `R_β`**: for any `a ∈ M.localOrderSubring β` with `M.redMap a ≠ 0`
and any `P ∈ M.fiberPlacesBar β`,
`P.ord (M.redMap a) = (M.divisorSpecHom (Divisor.principal hFE a)).coeff P`. -/
private theorem ord_redMap_eq_divisorSpecHom_of_localOrder
    (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V)
    (a : M.localOrderSubring β) (ha_red : M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ ≠ 0)
    (P : Place (ResidueField V) E_bar) (hP : P ∈ M.fiberPlacesBar β) :
    have ha0 : a.1 ≠ 0 := fun h0 ↦ ha_red (by
      have : (⟨a.1, M.localOrder_le_W_E β a.2⟩ : M.valRing) = 0 := Subtype.ext h0
      rw [this, map_zero])
    P.ord (M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩) =
      (M.divisorSpecHom (Divisor.principal hFE (Units.mk0 a.1 ha0))).coeff P := by
  classical
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  intro ha0
  let B_β := holomorphyRing (M.fiberPlacesBar β)
  let aB : B_β := ⟨M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩,
    redMap_localOrder_mem_fiberPlacesBar M β a⟩
  let S_a_K : Finset (Place K E) :=
    ((Divisor.principal hFE (Units.mk0 a.1 ha0)).support).filter fun Q ↦
      Q ∈ M.fiberPlacesK β ∧ 0 < Q.ord a.1
  have hSaK : ∀ Q, Q ∈ S_a_K ↔ Q ∈ M.fiberPlacesK β ∧ 0 < Q.ord a.1 := fun Q ↦ by
    simp only [S_a_K, Finset.mem_filter, Finsupp.mem_support_iff]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
    change (Divisor.principal hFE (Units.mk0 a.1 ha0)).coeff Q ≠ 0
    rw [Divisor.coeff_principal]; exact h2.ne'
  let S_a_B : Finset (Place (ResidueField V) E_bar) :=
    ((Divisor.principal hFE_bar (Units.mk0 aB.1 ha_red)).support).filter fun P' ↦
      P' ∈ M.fiberPlacesBar β ∧ 0 < P'.ord aB.1
  have hSaB : ∀ P', P' ∈ S_a_B ↔ P' ∈ M.fiberPlacesBar β ∧ 0 < P'.ord aB.1 := fun P' ↦ by
    simp only [S_a_B, Finset.mem_filter, Finsupp.mem_support_iff]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩⟩
    change (Divisor.principal hFE_bar (Units.mk0 aB.1 ha_red)).coeff P' ≠ 0
    rw [Divisor.coeff_principal]; exact h2.ne'
  have hRHS_eq : (M.divisorSpecHom (Divisor.principal hFE (Units.mk0 a.1 ha0))).coeff P =
      ∑ Q ∈ S_a_K.filter (fun Q ↦ M.specPlace Q = P), Q.ord a.1 := by
    change (Finsupp.mapDomain M.specPlace (Divisor.principal hFE (Units.mk0 a.1 ha0))) P = _
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    have hsub : S_a_K.filter (fun Q ↦ M.specPlace Q = P) ⊆
        (Divisor.principal hFE (Units.mk0 a.1 ha0)).support := fun Q hQ ↦ by
      simp only [Finset.mem_filter, S_a_K] at hQ; exact hQ.1.1
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      simp only [Finset.mem_filter] at hQ
      rw [hQ.2, Finsupp.single_eq_same]
      exact Divisor.coeff_principal hFE (Units.mk0 a.1 ha0) Q
    · intro Q hQ_supp hQ_not
      by_cases hsp : M.specPlace Q = P
      · have hQ_fib : Q ∈ M.fiberPlacesK β :=
          (M.specPlace_mem_fiberPlacesBar_iff β Q).mp (hsp.symm ▸ hP)
        have hQ_nn : 0 ≤ Q.ord a.1 := Q.mem_integers_iff_ord_nonneg.mp
          (M.localOrder_subset_composite β hQ_fib a.2).1
        have hQ_ne : Q.ord a.1 ≠ 0 := by
          have := Finsupp.mem_support_iff.mp hQ_supp
          rwa [show (Divisor.principal hFE (Units.mk0 a.1 ha0)) Q = Q.ord a.1 from
            Divisor.coeff_principal hFE _ Q] at this
        exact absurd (Finset.mem_filter.mpr ⟨(hSaK Q).mpr ⟨hQ_fib, by omega⟩, hsp⟩) hQ_not
      · exact Finsupp.single_eq_of_ne (Ne.symm hsp)
  rw [hRHS_eq]
  have hP_nn : 0 ≤ P.ord aB.1 := P.mem_integers_iff_ord_nonneg.mp
    ((mem_holomorphyRing_iff.mp aB.2) P hP)
  by_cases hP0 : P.ord aB.1 = 0
  · rw [show M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ = aB.1 from rfl, hP0]
    symm
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    simp only [Finset.mem_filter] at hQ
    obtain ⟨hQ_fib, hQ_pos⟩ := (hSaK Q).mp hQ.1
    have hsp_ev := M.specPlace_localOrder_eval β hQ_fib a.2
    have hQ_ev0 : placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
        ⟨a.1, (M.localOrder_subset_composite β hQ_fib a.2).1⟩ = 0 :=
      (placeEval_eq_zero_iff _ _).mpr ((Q.valuation_lt_one_iff_ord_pos ha0).mpr hQ_pos)
    have hP_ev0 : placeEval (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
        ⟨aB.1, (mem_holomorphyRing_iff.mp aB.2) P hP⟩ = 0 := by
      have hres0 : IsLocalRing.residue V
          ⟨placeEval _ ⟨a.1, (M.localOrder_subset_composite β hQ_fib a.2).1⟩,
            (M.localOrder_subset_composite β hQ_fib a.2).2⟩ = 0 := by
        have : (⟨placeEval _ ⟨a.1, (M.localOrder_subset_composite β hQ_fib a.2).1⟩,
            (M.localOrder_subset_composite β hQ_fib a.2).2⟩ : V) = 0 := Subtype.ext hQ_ev0
        rw [this, map_zero]
      exact (placeEval_congr_place hQ.2.symm _ _ _ _).trans (hsp_ev.trans hres0)
    have hP_pos := (P.valuation_lt_one_iff_ord_pos ha_red).mp
      ((placeEval_eq_zero_iff _ _).mp hP_ev0)
    exact absurd hP0 (by simpa [aB] using hP_pos.ne')
  have hP_in : P ∈ S_a_B := (hSaB P).mpr ⟨hP, by omega⟩
  have hex_pole_B : ∃ Q₀ : Place (ResidueField V) E_bar, Q₀ ∉ M.fiberPlacesBar β := by
    by_contra hall; push Not at hall
    exact M.x_bar_transc (mem_algebraicClosure_iff.mp
      ((Place.mem_algebraicClosure_iff_forall_mem_integers hFE_bar).mpr fun Q ↦ (hall Q).1))
  have hex_pole_K : ∃ Q₀ : Place K E, Q₀ ∉ M.fiberPlacesK β := by
    by_contra hall; push Not at hall
    exact M.x_transc (mem_algebraicClosure_iff.mp
      ((Place.mem_algebraicClosure_iff_forall_mem_integers hFE).mpr fun Q ↦ (hall Q).1.1))
  obtain ⟨Q₀B, hQ₀B⟩ := hex_pole_B
  obtain ⟨Q₀K, hQ₀K⟩ := hex_pole_K
  let _ : Algebra V (M.localOrderSubring β) := M.localOrderAlgebraV β
  have ⟨hfinV, _⟩ := M.module_finite_free_localOrder_quot β a ha_red
  obtain ⟨eB, _⟩ := exists_localOrder_baseChangeRes_equiv M β a
  have hfinB : FiniteDimensional (ResidueField V) (B_β ⧸ Ideal.span ({aB} : Set B_β)) :=
    Module.Finite.equiv eB
  obtain ⟨rB, hrB1, hrB0⟩ := exists_holomorphyRing_crt hFE_bar hQ₀B aB ha_red S_a_B hSaB P hP_in
  obtain ⟨r₀, hr₀⟩ := exists_localOrder_redMap_eq M β rB
  exact ord_eq_sum_of_localOrder_crt M β a ha_red ha0 P S_a_K hSaK S_a_B hSaB hP_in hP_nn
    Q₀B hQ₀B Q₀K hQ₀K rB hrB1 hrB0 r₀ hr₀

/-- **Principal Divisor Preservation (`M.divisorSpecHom_principal`)**: for every `u : Eˣ`, there
exists `u' : E_barˣ` such that
`Divisor.principal hFE_bar u' = M.divisorSpecHom (Divisor.principal hFE u)`. -/
theorem GoodReductionAtlas.divisorSpecHom_principal (M : GoodReductionAtlas V hFE hFE_bar)
    (u : Eˣ) :
    ∃ u' : E_barˣ,
      Divisor.principal hFE_bar u' = M.divisorSpecHom (Divisor.principal hFE u) := by
  classical
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  -- Rescale `u` by `c ∈ Kˣ` so `u₁ := c * u ∈ M.valRingˣ` (principal divisor is unchanged!).
  obtain ⟨c, hc_mem, hc_inv⟩ := M.exists_const_mul_unit_W_E u.ne_zero
  let u₁ : Eˣ := Units.mk0 (algebraMap K E c.1 * u.1)
    (mul_ne_zero ((_root_.map_ne_zero _).mpr c.ne_zero) u.ne_zero)
  have hprin_eq : Divisor.principal hFE u₁ = Divisor.principal hFE u := by
    refine WeilDivisor.ext fun Q ↦ ?_
    rw [Divisor.coeff_principal, Divisor.coeff_principal]
    change Q.ord (algebraMap K E c.1 * u.1) = Q.ord u.1
    rw [Q.ord_mul ((_root_.map_ne_zero _).mpr c.ne_zero) u.ne_zero,
      Q.ord_algebraMap c.1, zero_add]
  have hu₁_red_ne : M.redMap ⟨u₁.1, hc_mem⟩ ≠ 0 := by
    intro h0
    have hmul : (⟨u₁.1, hc_mem⟩ : M.valRing) * ⟨u₁.1⁻¹, hc_inv⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ u₁.ne_zero)
    have h1 := congrArg M.redMap hmul
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  let u' : E_barˣ := Units.mk0 (M.redMap ⟨u₁.1, hc_mem⟩) hu₁_red_ne
  refine ⟨u', ?_⟩
  rw [← hprin_eq]
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal]
  change P.ord (M.redMap ⟨u₁.1, hc_mem⟩) = (M.divisorSpecHom (Divisor.principal hFE u₁)).coeff P
  -- Helper proving the coefficient equality on Chart 0 of any `GoodReductionAtlas`.
  have hchart0 : ∀ (M' : GoodReductionAtlas V hFE hFE_bar)
      (hu' : u₁.1 ∈ M'.valRing) (_hred' : M'.redMap ⟨u₁.1, hu'⟩ ≠ 0)
      (_hxP : M'.xBar ∈ P.integers),
      P.ord (M'.redMap ⟨u₁.1, hu'⟩) = (M'.divisorSpecHom (Divisor.principal hFE u₁)).coeff P := by
    intro M' hu' hred' hxP
    let β := placeEval (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M'.xBar, hxP⟩
    have hP_fib : P ∈ M'.fiberPlacesBar β := ⟨hxP, rfl⟩
    obtain ⟨a, b, ha, hb, ha_red, hb_red, huab⟩ :=
      M'.exists_localOrder_quot_of_unit_W_E β hu' hred'
    have ha0 : a ≠ 0 := fun h0 ↦ ha_red (by
      have : (⟨a, M'.localOrder_le_W_E β ha⟩ : M'.valRing) = 0 := Subtype.ext h0
      rw [this, map_zero])
    have hb0 : b ≠ 0 := fun h0 ↦ hb_red (by
      have : (⟨b, M'.localOrder_le_W_E β hb⟩ : M'.valRing) = 0 := Subtype.ext h0
      rw [this, map_zero])
    have hred_div : M'.redMap ⟨u₁.1, hu'⟩ =
        M'.redMap ⟨a, M'.localOrder_le_W_E β ha⟩ / M'.redMap ⟨b, M'.localOrder_le_W_E β hb⟩ := by
      have hmul : (⟨u₁.1, hu'⟩ : M'.valRing) * ⟨b, M'.localOrder_le_W_E β hb⟩ =
          ⟨a, M'.localOrder_le_W_E β ha⟩ := Subtype.ext (by
        change u₁.1 * b = a; rw [huab, div_mul_cancel₀ _ hb0])
      exact eq_div_of_mul_eq hb_red (by rw [← map_mul, hmul])
    have hdiv_prin : Divisor.principal hFE u₁ =
        Divisor.principal hFE (Units.mk0 a ha0) - Divisor.principal hFE (Units.mk0 b hb0) := by
      refine WeilDivisor.ext fun Q ↦ ?_
      rw [WeilDivisor.coeff_sub, Divisor.coeff_principal, Divisor.coeff_principal,
        Divisor.coeff_principal]
      change Q.ord u₁.1 = Q.ord a - Q.ord b
      rw [huab, Q.ord_div ha0 hb0]
    rw [hred_div, P.ord_div ha_red hb_red, hdiv_prin, map_sub, WeilDivisor.coeff_sub,
      ord_redMap_eq_divisorSpecHom_of_localOrder M' β ⟨a, ha⟩ ha_red P hP_fib,
      ord_redMap_eq_divisorSpecHom_of_localOrder M' β ⟨b, hb⟩ hb_red P hP_fib]
  by_cases hxP : M.xBar ∈ P.integers
  · exact hchart0 M hc_mem hu₁_red_ne hxP
  · -- Chart ∞: apply `hchart0` to `M.swap` (`M.swap.valRing = M.valRing`).
    have hxinvP : M.xBar⁻¹ ∈ P.integers := (P.integers.mem_or_inv_mem M.xBar).resolve_left hxP
    have hsw := hchart0 M.swap hc_mem hu₁_red_ne hxinvP
    rw [show M.swap.redMap ⟨u₁.1, hc_mem⟩ = M.redMap ⟨u₁.1, hc_mem⟩ from rfl] at hsw
    rw [hsw]
    -- Show `(M.swap.divisorSpecHom D).coeff P = (M.divisorSpecHom D).coeff P` at Chart ∞.
    change (Finsupp.mapDomain M.swap.specPlace (Divisor.principal hFE u₁)) P =
      (Finsupp.mapDomain M.specPlace (Divisor.principal hFE u₁)) P
    rw [Finsupp.mapDomain_apply, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    have hiff : M.swap.specPlace Q = P ↔ M.specPlace Q = P := by
      constructor
      · intro h1
        have hnot : M.x ∉ placeCompositeValSubring V
            (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) := by
          intro hxQ
          have hP_xinv : M.swap.xBar ∈ (M.swap.specPlace Q).integers := h1.symm ▸ hxinvP
          have hQ_xinv := (M.swap.specPlace_chart0_iff Q).mp hP_xinv
          have hxinv_c : M.x⁻¹ ∈ M.swap.chart0Set := by
            rw [M.swap.chart0Set_eq_inter_W_E]
            exact ⟨mem_holomorphyRing_iff.mpr fun _ h ↦ h, M.x_inv_mem⟩
          have hsp_ev := M.swap.specPlace_chart0_eval hQ_xinv hxinv_c
          have hP_ev0 : placeEval (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
              ⟨M.xBar⁻¹, hxinvP⟩ = 0 := by
            rw [placeEval_eq_zero_iff]
            refine lt_of_le_of_ne ((Place.mem_integers_iff P).mp hxinvP) fun h1v ↦ hxP ?_
            rw [Place.mem_integers_iff]
            have h2 := congrArg Inv.inv h1v
            rw [← map_inv₀, inv_inv, inv_one] at h2; exact h2.le
          have hres0 : IsLocalRing.residue V
              ⟨placeEval _ ⟨M.x⁻¹, hQ_xinv.1⟩, hQ_xinv.2⟩ = 0 := by
            rw [← hsp_ev]
            convert hP_ev0 using 1
            generalize_proofs _ _ _ _
            cases h1; congr 1; exact Subtype.ext M.redMap_x_inv
          have hmulV : (⟨placeEval _ ⟨M.x, hxQ.1⟩, hxQ.2⟩ : V) *
              ⟨placeEval _ ⟨M.x⁻¹, hQ_xinv.1⟩, hQ_xinv.2⟩ = 1 := by
            apply Subtype.ext
            change placeEval _ ⟨M.x, hxQ.1⟩ * placeEval _ ⟨M.x⁻¹, hQ_xinv.1⟩ = 1
            rw [← map_mul]
            have : (⟨M.x, hxQ.1⟩ : Q.integers) * ⟨M.x⁻¹, hQ_xinv.1⟩ = 1 :=
              Subtype.ext (mul_inv_cancel₀ M.x_ne_zero)
            rw [this, map_one]
          have h1res := congrArg (IsLocalRing.residue V) hmulV
          rw [map_mul, map_one, hres0, mul_zero] at h1res
          exact zero_ne_one h1res
        rw [← M.specPlace_swap_of_notMem hnot, h1]
      · intro h1
        have hnot : M.x ∉ placeCompositeValSubring V
            (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) := fun hxQ ↦
          hxP (h1 ▸ M.specPlace_chart0_mem_integers hxQ)
        rw [M.specPlace_swap_of_notMem hnot, h1]
    simp only [Finsupp.single_apply, hiff]

end PrincipalDivisorSpecialization

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
