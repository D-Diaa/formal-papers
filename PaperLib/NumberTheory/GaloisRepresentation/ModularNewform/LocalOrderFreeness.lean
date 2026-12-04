/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.AdjoinRoot
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.PlaceSpecialization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Factorization and Freeness of Localized Good-Reduction Orders

This module develops local polynomial factorization over valuation rings and proves finiteness
and `V`-freeness of quotients of localized Chart-0 integral orders `R_β ⧸ (a · R_β)` for a
good-reduction curve model `M : GoodReductionAtlas V hFE hFE_bar`, under standard Lean axioms:

1. **Local factorization over a valuation ring** (`exists_monic_factor_at_residue`,
   `exists_isUnit_mod_monic_of_eval_ne_zero`): splits any primitive polynomial `p ∈ V[X]` over an
   algebraically closed fraction field `K` at a residue point `β ∈ ResidueField V` into
   `p = C c * f * g` with `c ∈ Vˣ`, monic `f` reducing to `(X - C β)^d`, and `ḡ(β) ≠ 0`, and
   proves that every `g` with `ḡ(β) ≠ 0` is a unit modulo `f`.
2. **Localized integral order and `V`-freeness** (`localPolySubring`, `localOrderSubring`,
   `module_free_localOrder_quot`): for `a ∈ R_β` with `M.redMap a ≠ 0`, the quotient
   `M_a := R_β ⧸ (a · R_β)` is finitely generated and `V`-torsion-free, hence free of finite rank
   over `V` via `module_free_of_finite_of_isTorsionFree_valuationRing`.
3. **Characteristic-polynomial comparison and `divisorSpecHom_principal`**: identifies
   `K ⊗[V] M_a ≃ₗ[K] D_K ⧸ (a)` and `ResidueField V ⊗[V] M_a ≃ₗ[ResidueField V] B_bar_β ⧸ (ā)`,
   compares characteristic polynomials of multiplication by a lifted CRT witness `r₀ ∈ R_β` via
   `LinearMap.charpoly_baseChange` and `charpoly_mulLeft_holomorphyQuot`, and equates multiplicities
   at `1` to deduce `P.ord (M.redMap u) = (M.divisorSpecHom (Divisor.principal hFE u)).coeff P`.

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

/-! ### 1. Local Factorization and Unit Criterion over Valuation Rings -/

section LocalRingFactorization

theorem exists_poly_map_residue_eq {K : Type*} [Field K] (V : ValuationSubring K)
    (r : (ResidueField V)[X]) :
    ∃ p : V[X], p.map (IsLocalRing.residue V) = r := by
  classical
  refine ⟨∑ k ∈ r.support,
      Polynomial.monomial k (IsLocalRing.residue_surjective (r.coeff k)).choose, ?_⟩
  ext k
  rw [Polynomial.coeff_map]
  change IsLocalRing.residue V ((Polynomial.lcoeff V k) _) = r.coeff k
  rw [map_sum]
  change IsLocalRing.residue V (∑ j ∈ r.support,
    (Polynomial.monomial j (IsLocalRing.residue_surjective (r.coeff j)).choose).coeff k) = _
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ r.support
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h),
      Finsupp.single_eq_same]
    exact (IsLocalRing.residue_surjective (r.coeff k)).choose_spec
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)],
      map_zero, Polynomial.notMem_support_iff.mp hk]

theorem exists_factor_maximalIdeal_of_finset {K α : Type*} [Field K] (V : ValuationSubring K)
    (S : Finset α) (c : α → V) (hc : ∀ i ∈ S, c i ∈ IsLocalRing.maximalIdeal V) :
    ∃ (π : V) (_ : π ∈ IsLocalRing.maximalIdeal V) (d : α → V),
      ∀ i ∈ S, c i = π * d i := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨i₀, hi₀S, hmax⟩ := Finset.exists_max_image S (fun i ↦ V.valuation (c i).1) hne
    refine ⟨c i₀, hc i₀ hi₀S, fun i ↦
      if hi : i ∈ S then
        if _h0 : (c i₀).1 = 0 then 0
        else ⟨(c i).1 / (c i₀).1, by
          rw [← V.valuation_le_one_iff, map_div₀]
          exact div_le_one_of_le₀ (hmax i hi) zero_le⟩
      else 0, fun i hi ↦ ?_⟩
    simp only [hi, ↓reduceDIte]
    split_ifs with h0
    · have hci0 : (c i).1 = 0 := by
        have hle := hmax i hi
        rw [h0, map_zero] at hle
        exact (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
      exact Subtype.ext (by simp [hci0])
    · exact Subtype.ext (by change (c i).1 = (c i₀).1 * ((c i).1 / (c i₀).1); field_simp)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨0, zero_mem _, fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩

theorem exists_root_split_at_residue {K : Type*} [Field K] (V : ValuationSubring K)
    (β : ResidueField V) (S : Multiset K) :
    ∃ (a : K) (_ : a ≠ 0) (f g : V[X]) (d : ℕ),
      f.Monic ∧ f.natDegree = d ∧
      f.map (IsLocalRing.residue V) = (Polynomial.X - Polynomial.C β) ^ d ∧
      (g.map (IsLocalRing.residue V)).eval β ≠ 0 ∧
      (S.map fun α ↦ Polynomial.X - Polynomial.C α).prod =
        Polynomial.C a * f.map V.subtype * g.map V.subtype := by
  classical
  induction S using Multiset.induction with
  | empty =>
    refine ⟨1, one_ne_zero, 1, 1, 0, Polynomial.monic_one, Polynomial.natDegree_one,
      by simp, by simp, by simp⟩
  | cons α S ih =>
    obtain ⟨a, ha0, f, g, d, hf_mon, hf_deg, hf_bar, hg_eval, hprod⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons, hprod]
    by_cases hαV : α ∈ V
    · by_cases hres : IsLocalRing.residue V ⟨α, hαV⟩ = β
      · refine ⟨a, ha0, (Polynomial.X - Polynomial.C ⟨α, hαV⟩) * f, g, d + 1,
          (Polynomial.monic_X_sub_C _).mul hf_mon, ?_, ?_, hg_eval, ?_⟩
        · rw [Polynomial.Monic.natDegree_mul (Polynomial.monic_X_sub_C _) hf_mon,
            Polynomial.natDegree_X_sub_C, hf_deg, add_comm]
        · rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hres,
            hf_bar, pow_succ']
        · simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            ValuationSubring.coe_subtype]
          ring
      · refine ⟨a, ha0, f, (Polynomial.X - Polynomial.C ⟨α, hαV⟩) * g, d, hf_mon, hf_deg,
          hf_bar, ?_, ?_⟩
        · rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
            Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hres)) hg_eval
        · simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            ValuationSubring.coe_subtype]
          ring
    · have hα0 : α ≠ 0 := fun h0 ↦ hαV (h0.symm ▸ V.zero_mem)
      have hinvV : α⁻¹ ∈ V := (V.mem_or_inv_mem α).resolve_left hαV
      have hinv_res : IsLocalRing.residue V ⟨α⁻¹, hinvV⟩ = 0 := by
        by_contra hne
        have hu : IsUnit (⟨α⁻¹, hinvV⟩ : V) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne
        obtain ⟨u, hu_eq⟩ := hu
        have h1 : (u⁻¹ : Vˣ).1.1 = α := by
          apply mul_left_cancel₀ (inv_ne_zero hα0)
          rw [inv_mul_cancel₀ hα0]
          have := congrArg Subtype.val u.mul_inv
          simpa [hu_eq] using this
        exact hαV (h1 ▸ (u⁻¹ : Vˣ).1.2)
      let q : V[X] := Polynomial.C ⟨α⁻¹, hinvV⟩ * Polynomial.X - 1
      refine ⟨α * a, mul_ne_zero hα0 ha0, f, q * g, d, hf_mon, hf_deg, hf_bar, ?_, ?_⟩
      · rw [Polynomial.map_mul, Polynomial.eval_mul]
        have hq_ev : (q.map (IsLocalRing.residue V)).eval β = -1 := by
          simp [q, hinv_res]
        rw [hq_ev]
        exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hg_eval
      · have hlin : Polynomial.X - Polynomial.C α = Polynomial.C α * q.map V.subtype := by
          simp only [q, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.map_one]
          change Polynomial.X - Polynomial.C α =
            Polynomial.C α * (Polynomial.C α⁻¹ * Polynomial.X - 1)
          rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hα0, Polynomial.C_1,
            one_mul, mul_one]
        rw [hlin, Polynomial.map_mul, Polynomial.C_mul]; ring

/-- **Local Factorization at a Residue Point**: over a valuation subring `V` of an algebraically
closed field `K`, any polynomial `p ∈ V[X]` with nonzero reduction modulo `𝔪_V` factors at any
`β ∈ ResidueField V` as `p = C c * f * g` with `c ∈ Vˣ`, monic `f` reducing to `(X - C β)^d`, and
`(g.map (residue V)).eval β ≠ 0`. -/
theorem exists_monic_factor_at_residue {K : Type*} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) (β : ResidueField V) (p : V[X])
    (hp : p.map (IsLocalRing.residue V) ≠ 0) :
    ∃ (c : Vˣ) (f g : V[X]) (d : ℕ),
      f.Monic ∧ f.natDegree = d ∧
      f.map (IsLocalRing.residue V) = (Polynomial.X - Polynomial.C β) ^ d ∧
      (g.map (IsLocalRing.residue V)).eval β ≠ 0 ∧
      p = Polynomial.C c.1 * f * g := by
  let pK : K[X] := p.map V.subtype
  have hpK0 : pK ≠ 0 := fun h0 ↦ hp (by
    have hp0 : p = 0 :=
      Polynomial.map_injective V.subtype V.subtype_injective (by simpa [pK] using h0)
    simp [hp0])
  have hlc0 : pK.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpK0
  let pMon : K[X] := Polynomial.C pK.leadingCoeff⁻¹ * pK
  have hpMon : pMon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc0]
  have hsplit := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpMon
    (IsAlgClosed.splits pMon).natDegree_eq_card_roots.symm
  obtain ⟨a, _ha0, f, g, d, hf_mon, hf_deg, hf_bar, hg_eval, hprod⟩ :=
    exists_root_split_at_residue V β pMon.roots
  have hpK_eq : pK = Polynomial.C (pK.leadingCoeff * a) * f.map V.subtype * g.map V.subtype := by
    have h1 : pK = Polynomial.C pK.leadingCoeff * pMon := by
      dsimp only [pMon]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hlc0, Polynomial.C_1, one_mul]
    conv_lhs => rw [h1, ← hsplit, hprod]
    rw [Polynomial.C_mul]; ring
  have hgauss_eq_one : ∀ r : V[X], r.map (IsLocalRing.residue V) ≠ 0 →
      polyGaussValuation V (r.map V.subtype) = 1 := fun r hr ↦ by
    refine le_antisymm ((polyGaussValuation_le_one_iff V _).mpr fun k ↦ by
      rw [Polynomial.coeff_map]; exact (r.coeff k).2) ?_
    have hex : ∃ k, IsLocalRing.residue V (r.coeff k) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hr (by ext k; rw [Polynomial.coeff_map, Polynomial.coeff_zero]; exact hall k)
    obtain ⟨k, hk⟩ := hex
    have hvk : V.valuation ((r.map V.subtype).coeff k) = 1 := by
      rw [Polynomial.coeff_map]
      exact (V.valuation_eq_one_iff (r.coeff k)).mp
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk)
    rw [← hvk]
    exact le_polyGaussValuation_coeff V (r.map V.subtype) k
  have hf_bar_ne : f.map (IsLocalRing.residue V) ≠ 0 := by
    rw [hf_bar]; exact pow_ne_zero d (Polynomial.X_sub_C_ne_zero β)
  have hg_bar_ne : g.map (IsLocalRing.residue V) ≠ 0 := fun h0 ↦
    hg_eval (by rw [h0, Polynomial.eval_zero])
  have hv_const : V.valuation (pK.leadingCoeff * a) = 1 := by
    have hv := congrArg (polyGaussValuation V) hpK_eq
    rw [hgauss_eq_one p hp, map_mul, map_mul, hgauss_eq_one f hf_bar_ne, hgauss_eq_one g hg_bar_ne,
      mul_one, mul_one, polyGaussValuation_C V _] at hv
    exact hv.symm
  have hc_mem : pK.leadingCoeff * a ∈ V := (V.valuation_le_one_iff _).mp hv_const.le
  have hc_unit : IsUnit (⟨pK.leadingCoeff * a, hc_mem⟩ : V) :=
    (V.valuation_eq_one_iff _).mpr hv_const
  obtain ⟨c, hc⟩ := hc_unit
  refine ⟨c, f, g, d, hf_mon, hf_deg, hf_bar, hg_eval, ?_⟩
  apply Polynomial.map_injective V.subtype V.subtype_injective
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
  change pK = Polynomial.C (c.1 : K) * f.map V.subtype * g.map V.subtype
  have hcval : (c.1 : K) = pK.leadingCoeff * a := congrArg Subtype.val hc
  rw [hcval]; exact hpK_eq

/-- **Local Unit Criterion Modulo a Monic Residue Power**: if `f ∈ V[X]` is monic with
`f.map (residue V) = (X - C β)^d` and `(g.map (residue V)).eval β ≠ 0`, then `g` is invertible
modulo `f` in `V[X]`. -/
theorem exists_isUnit_mod_monic_of_eval_ne_zero {K : Type*} [Field K] (V : ValuationSubring K)
    (β : ResidueField V) {f g : V[X]} {d : ℕ} (hf_monic : f.Monic) (_hf_deg : f.natDegree = d)
    (hf_bar : f.map (IsLocalRing.residue V) = (Polynomial.X - Polynomial.C β) ^ d)
    (hg : (g.map (IsLocalRing.residue V)).eval β ≠ 0) :
    ∃ u q : V[X], g * u + f * q = 1 := by
  classical
  -- Step 1: Bézout identity over `ResidueField V`.
  let fBar := f.map (IsLocalRing.residue V)
  let gBar := g.map (IsLocalRing.residue V)
  have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C β) gBar := by
    have hdiv := Polynomial.modByMonic_add_div gBar (Polynomial.X - Polynomial.C β)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
    refine ⟨-(Polynomial.C (gBar.eval β)⁻¹ * (gBar /ₘ (Polynomial.X - Polynomial.C β))),
      Polynomial.C (gBar.eval β)⁻¹, ?_⟩
    have hmul : Polynomial.C (gBar.eval β)⁻¹ * gBar -
        Polynomial.C (gBar.eval β)⁻¹ * ((Polynomial.X - Polynomial.C β) *
          (gBar /ₘ (Polynomial.X - Polynomial.C β))) = 1 := by
      have hsub : gBar - (Polynomial.X - Polynomial.C β) *
          (gBar /ₘ (Polynomial.X - Polynomial.C β)) =
          Polynomial.C (gBar.eval β) := by linear_combination -hdiv
      rw [← mul_sub, hsub, ← Polynomial.C_mul, inv_mul_cancel₀ hg, Polynomial.C_1]
    linear_combination hmul
  have hcop : IsCoprime fBar gBar := by
    rw [show fBar = (Polynomial.X - Polynomial.C β) ^ d from hf_bar]
    exact hcop_lin.pow_left
  obtain ⟨qBar, uBar, hbez⟩ := hcop
  obtain ⟨q₀, hq₀⟩ := exists_poly_map_residue_eq V qBar
  obtain ⟨u₀, hu₀⟩ := exists_poly_map_residue_eq V uBar
  -- Step 2: Lift `g * u₀ + f * q₀ = 1 + r` with `r.map (residue V) = 0`, hence `r = C π * r₁`.
  let r : V[X] := g * u₀ + f * q₀ - 1
  have hr_bar : r.map (IsLocalRing.residue V) = 0 := by
    simp only [r, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
      hq₀, hu₀]
    change gBar * uBar + fBar * qBar - 1 = 0
    linear_combination hbez
  have hr_mem : ∀ k ∈ r.support, r.coeff k ∈ IsLocalRing.maximalIdeal V := fun k _ ↦ by
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
    have := congrArg (fun p : (ResidueField V)[X] ↦ p.coeff k) hr_bar
    rwa [Polynomial.coeff_map, Polynomial.coeff_zero] at this
  obtain ⟨π, hπ_max, d_c, hd_c⟩ := exists_factor_maximalIdeal_of_finset V r.support r.coeff hr_mem
  let r₁ : V[X] := ∑ k ∈ r.support, Polynomial.monomial k (d_c k)
  have hr_eq : r = Polynomial.C π * r₁ := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    change r.coeff k = (Polynomial.C π * r₁).coeff k
    rw [Polynomial.coeff_C_mul]
    change r.coeff k = π * (Polynomial.lcoeff V k) r₁
    dsimp only [r₁]
    rw [map_sum]
    change r.coeff k = π * ∑ j ∈ r.support, (Polynomial.monomial j (d_c j)).coeff k
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ r.support
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h),
        Finsupp.single_eq_same]
      exact hd_c k hk
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)],
        mul_zero, Polynomial.notMem_support_iff.mp hk]
  -- Step 3: On the free `V`-module `AdjoinRoot f`, `lmul (1 + r)` has matrix `1 + π • M₁`,
  -- whose determinant maps to `1` in `ResidueField V`, hence is a unit in `V`!
  let A := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis' hf_monic
  let B := pb.basis
  let y : A := AdjoinRoot.mk f (1 + r)
  let L_y : A →ₗ[V] A := Algebra.lmul V A y
  let L_r1 : A →ₗ[V] A := Algebra.lmul V A (AdjoinRoot.mk f r₁)
  have hLy_eq : L_y = LinearMap.id + π • L_r1 := by
    ext x
    change AdjoinRoot.mk f (1 + r) * x = x + π • (AdjoinRoot.mk f r₁ * x)
    rw [hr_eq, map_add, map_one, map_mul, add_mul, one_mul, mul_assoc, Algebra.smul_def]
    rfl
  have hM_eq : LinearMap.toMatrix B B L_y = 1 + π • LinearMap.toMatrix B B L_r1 := by
    rw [hLy_eq, map_add, map_smul, LinearMap.toMatrix_id]
  have hπ_res : IsLocalRing.residue V π = 0 :=
    RingHom.mem_ker.mp ((IsLocalRing.ker_residue (R := V)).symm ▸ hπ_max)
  have hdet_res : IsLocalRing.residue V (LinearMap.toMatrix B B L_y).det = 1 := by
    rw [RingHom.map_det, hM_eq]
    have hmap1 : (1 + π • LinearMap.toMatrix B B L_r1).map (IsLocalRing.residue V) = 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
        map_mul, hπ_res, zero_mul, add_zero, Matrix.one_apply]
      split_ifs <;> simp
    rw [RingHom.mapMatrix_apply, hmap1, Matrix.det_one]
  have hdet_unit : IsUnit (LinearMap.toMatrix B B L_y).det :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [hdet_res]; exact one_ne_zero)
  have hM_unit : IsUnit (LinearMap.toMatrix B B L_y) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit
  obtain ⟨U_M, hUM⟩ := hM_unit
  -- `L_y` is surjective since `U_M⁻¹` provides a right inverse.
  let L_inv : A →ₗ[V] A := (LinearMap.toMatrix B B).symm (U_M⁻¹ : (Matrix _ _ V)ˣ).1
  have hLy_inv : L_y (L_inv 1) = 1 := by
    have hcomp : L_y.comp L_inv = LinearMap.id := by
      apply (LinearMap.toMatrix B B).injective
      rw [LinearMap.toMatrix_comp B B B, LinearMap.toMatrix_id]
      dsimp only [L_inv]
      rw [LinearEquiv.apply_symm_apply, ← hUM]
      exact U_M.mul_inv
    exact congrArg (fun T : A →ₗ[V] A ↦ T 1) hcomp
  obtain ⟨u₁, hu₁⟩ := AdjoinRoot.mk_surjective (L_inv 1)
  have hmk1 : AdjoinRoot.mk f (g * (u₀ * u₁)) = 1 := by
    have hy_eq : y = AdjoinRoot.mk f (g * u₀) := by
      dsimp only [y, r]
      have h1 : 1 + (g * u₀ + f * q₀ - 1) = g * u₀ + f * q₀ := by ring
      rw [h1, map_add, map_mul (AdjoinRoot.mk f) f q₀, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [← mul_assoc, map_mul, ← hy_eq, hu₁]
    exact hLy_inv
  have hdvd : f ∣ g * (u₀ * u₁) - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, hmk1, map_one, sub_self]
  obtain ⟨q₁, hq₁⟩ := hdvd
  exact ⟨u₀ * u₁, -q₁, by linear_combination hq₁⟩

end LocalRingFactorization

/-! ### 2. Localized Integral Order, `V`-Freeness, and Base Changes -/

section LocalOrderAndBaseChange

variable {K E E_bar : Type*} [Field K] [IsAlgClosed K]
  [Field E] [Algebra K E] {V : ValuationSubring K}
  {hFE : IsFunctionField K E}
  [Field E_bar] [Algebra (ResidueField V) E_bar]
  {hFE_bar : IsFunctionField (ResidueField V) E_bar}

/-- Local rational-function subring `O_β = {p / g | p, g ∈ V[X], ḡ(β) ≠ 0}` inside `RatFunc K`. -/
@[expose]
noncomputable def localPolySubring (V : ValuationSubring K) (β : ResidueField V) :
    Subring (RatFunc K) where
  carrier := {z : RatFunc K | ∃ p g : V[X], (g.map (IsLocalRing.residue V)).eval β ≠ 0 ∧
    z = algebraMap K[X] (RatFunc K) (p.map V.subtype) /
      algebraMap K[X] (RatFunc K) (g.map V.subtype)}
  mul_mem' := by
    rintro _ _ ⟨p₁, g₁, hg₁, rfl⟩ ⟨p₂, g₂, hg₂, rfl⟩
    refine ⟨p₁ * p₂, g₁ * g₂,
      by rw [Polynomial.map_mul, Polynomial.eval_mul]; exact mul_ne_zero hg₁ hg₂, ?_⟩
    simp only [Polynomial.map_mul, map_mul]; ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p₁, g₁, hg₁, rfl⟩ ⟨p₂, g₂, hg₂, rfl⟩
    have hg1K : algebraMap K[X] (RatFunc K) (g₁.map V.subtype) ≠ 0 := by
      intro h0
      have h1 : g₁.map V.subtype = 0 :=
        IsFractionRing.injective K[X] (RatFunc K) (h0.trans (map_zero _).symm)
      have h2 : g₁ = 0 := Polynomial.map_injective V.subtype V.subtype_injective (by simpa using h1)
      exact hg₁ (by simp [h2])
    have hg2K : algebraMap K[X] (RatFunc K) (g₂.map V.subtype) ≠ 0 := by
      intro h0
      have h1 : g₂.map V.subtype = 0 :=
        IsFractionRing.injective K[X] (RatFunc K) (h0.trans (map_zero _).symm)
      have h2 : g₂ = 0 := Polynomial.map_injective V.subtype V.subtype_injective (by simpa using h1)
      exact hg₂ (by simp [h2])
    refine ⟨p₁ * g₂ + p₂ * g₁, g₁ * g₂,
      by rw [Polynomial.map_mul, Polynomial.eval_mul]; exact mul_ne_zero hg₁ hg₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul]
    field_simp
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨p, g, hg, rfl⟩
    exact ⟨-p, g, hg, by simp only [Polynomial.map_neg, map_neg]; ring⟩

omit [IsAlgClosed K] in
theorem localPolySubring_le_gauss (V : ValuationSubring K) (β : ResidueField V)
    {z : RatFunc K} (hz : z ∈ localPolySubring V β) :
    z ∈ ratFuncGaussValSubring V := by
  obtain ⟨p, g, hg, rfl⟩ := hz
  rw [mem_ratFuncGaussValSubring_iff]
  rw [map_div₀, ratFuncGaussValuation_algebraMap_poly, ratFuncGaussValuation_algebraMap_poly]
  have hp_le : polyGaussValuation V (p.map V.subtype) ≤ 1 :=
    (polyGaussValuation_le_one_iff V _).mpr fun k ↦ by
      rw [Polynomial.coeff_map]; exact (p.coeff k).2
  have hg_bar : g.map (IsLocalRing.residue V) ≠ 0 := fun h0 ↦ hg (by rw [h0, Polynomial.eval_zero])
  have hg_eq : polyGaussValuation V (g.map V.subtype) = 1 := by
    refine le_antisymm ((polyGaussValuation_le_one_iff V _).mpr fun k ↦ by
      rw [Polynomial.coeff_map]; exact (g.coeff k).2) ?_
    have hex : ∃ k, IsLocalRing.residue V (g.coeff k) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hg_bar (by ext k; rw [Polynomial.coeff_map, Polynomial.coeff_zero]; exact hall k)
    obtain ⟨k, hk⟩ := hex
    have hvk : V.valuation ((g.map V.subtype).coeff k) = 1 := by
      rw [Polynomial.coeff_map]
      exact (V.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk)
    rw [← hvk]
    exact le_polyGaussValuation_coeff V (g.map V.subtype) k
  rw [hg_eq, div_one]; exact hp_le

omit [IsAlgClosed K] in
theorem poly_mem_localPolySubring (V : ValuationSubring K) (β : ResidueField V) (p : V[X]) :
    algebraMap K[X] (RatFunc K) (p.map V.subtype) ∈ localPolySubring V β :=
  ⟨p, 1, by simp, by simp⟩

/-- Localized Chart-0 order `R_β = ⨁_{i : Fin M.n} O_β · M.b i` inside `E`. -/
@[expose]
noncomputable def GoodReductionAtlas.localOrderSubring
    (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V) : Subring E where
  carrier := {z : E | ∃ coeff : Fin M.n → localPolySubring V β,
    z = ∑ i, M.ratFuncEmb (coeff i).1 * M.b i}
  zero_mem' := ⟨fun _ ↦ 0, by simp⟩
  one_mem' := by
    have h1 : (1 : E) ∈ M.chart0Set := by
      rw [M.chart0Set_eq_inter_W_E]; exact ⟨one_mem _, M.valRing.one_mem⟩
    obtain ⟨c, hc⟩ := h1
    refine ⟨fun i ↦ ⟨algebraMap K[X] (RatFunc K) ((c i).map V.subtype),
      poly_mem_localPolySubring V β (c i)⟩, ?_⟩
    rw [hc]; exact Finset.sum_congr rfl fun i _ ↦ by rw [M.ratFuncEmb_algebraMap_poly]
  add_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨fun i ↦ c₁ i + c₂ i, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only
      rw [Subring.coe_add, map_add, add_mul]
  neg_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun i ↦ -c i, ?_⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only
      rw [Subring.coe_neg, map_neg, neg_mul]
  mul_mem' := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    have hprod_b : ∀ i j : Fin M.n, M.b i * M.b j ∈ M.chart0Set := fun i j ↦ by
      have hbi : M.b i ∈ M.chart0Set :=
        ⟨fun k ↦ if k = i then 1 else 0, by
          rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
            (fun h ↦ absurd (Finset.mem_univ i) h)]; simp⟩
      have hbj : M.b j ∈ M.chart0Set :=
        ⟨fun k ↦ if k = j then 1 else 0, by
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
            (fun h ↦ absurd (Finset.mem_univ j) h)]; simp⟩
      rw [M.chart0Set_eq_inter_W_E] at hbi hbj ⊢
      exact ⟨mul_mem hbi.1 hbj.1, mul_mem hbi.2 hbj.2⟩
    choose tab htab using hprod_b
    refine ⟨fun k ↦ ∑ i, ∑ j, c₁ i * c₂ j *
      ⟨algebraMap K[X] (RatFunc K) ((tab i j k).map V.subtype),
        poly_mem_localPolySubring V β (tab i j k)⟩, ?_⟩
    rw [Finset.sum_mul]
    have hstep : ∑ i, M.ratFuncEmb (c₁ i).1 * M.b i * ∑ j, M.ratFuncEmb (c₂ j).1 * M.b j =
        ∑ i, ∑ j, M.ratFuncEmb ((c₁ i).1 * (c₂ j).1) *
          ∑ k, M.ratFuncEmb (algebraMap K[X] (RatFunc K) ((tab i j k).map V.subtype)) * M.b k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : M.ratFuncEmb (c₁ i).1 * M.b i * (M.ratFuncEmb (c₂ j).1 * M.b j) =
          M.ratFuncEmb ((c₁ i).1 * (c₂ j).1) * (M.b i * M.b j) := by rw [map_mul]; ring
      rw [h1, htab i j]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [M.ratFuncEmb_algebraMap_poly]
    rw [hstep]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoe : (localPolySubring V β).subtype
        (∑ i : Fin M.n, ∑ j : Fin M.n, c₁ i * c₂ j *
          (⟨algebraMap K[X] (RatFunc K) ((tab i j k).map V.subtype),
            poly_mem_localPolySubring V β (tab i j k)⟩ : localPolySubring V β)) =
        ∑ i, ∑ j, (c₁ i).1 * (c₂ j).1 *
          algebraMap K[X] (RatFunc K) ((tab i j k).map V.subtype) := by
      simp only [map_sum, map_mul]; rfl
    change _ = M.ratFuncEmb ((localPolySubring V β).subtype _) * M.b k
    rw [hcoe, map_sum, Finset.sum_mul]
    simp_rw [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_mul, map_mul]; ring

theorem GoodReductionAtlas.chart0Set_subset_localOrder (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) {z : E} (hz : z ∈ M.chart0Set) :
    z ∈ M.localOrderSubring β := by
  obtain ⟨c, rfl⟩ := hz
  refine ⟨fun i ↦ ⟨algebraMap K[X] (RatFunc K) ((c i).map V.subtype),
    poly_mem_localPolySubring V β (c i)⟩, ?_⟩
  exact Finset.sum_congr rfl fun i _ ↦ by rw [M.ratFuncEmb_algebraMap_poly]

theorem GoodReductionAtlas.localOrder_le_W_E (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) {z : E} (hz : z ∈ M.localOrderSubring β) :
    z ∈ M.valRing := by
  obtain ⟨c, rfl⟩ := hz
  exact (M.mem_W_E_iff_coords rfl).mpr fun i ↦ localPolySubring_le_gauss V β (c i).2

/-- The fiber of `Place K E` specializing over `β` in Chart 0:
`{Q : Place K E | M.x ∈ R_Q ∧ residue V (placeEval hQ M.x) = β}`. -/
@[expose]
def GoodReductionAtlas.fiberPlacesK (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V) :
    Set (Place K E) :=
  {Q : Place K E | ∃ hx : M.x ∈ placeCompositeValSubring V
      (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE),
    IsLocalRing.residue V ⟨placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
      ⟨M.x, hx.1⟩, hx.2⟩ = β}

/-- The fiber of `Place (ResidueField V) E_bar` over `β` in Chart 0. -/
@[expose]
def GoodReductionAtlas.fiberPlacesBar (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V) :
    Set (Place (ResidueField V) E_bar) :=
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  {P : Place (ResidueField V) E_bar | ∃ hx : M.xBar ∈ P.integers,
    placeEval (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar) ⟨M.xBar, hx⟩ = β}

theorem GoodReductionAtlas.aeval_V_mem_chart0Set (M : GoodReductionAtlas V hFE hFE_bar)
    (p : V[X]) : Polynomial.aeval M.x (p.map V.subtype) ∈ M.chart0Set := by
  rw [M.chart0Set_eq_inter_W_E]
  refine ⟨?_, M.aeval_V_mem p⟩
  rw [mem_holomorphyRing_iff]
  intro Q₁ hQ₁
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [Polynomial.map_add, map_add]; exact add_mem h₁ h₂
  | monomial k a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial]
    exact mul_mem (Q₁.algebraMap_mem_integers a.1) (pow_mem hQ₁ k)

@[simp]
theorem GoodReductionAtlas.specPlace_mem_fiberPlacesBar_iff (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) (Q : Place K E) :
    M.specPlace Q ∈ M.fiberPlacesBar β ↔ Q ∈ M.fiberPlacesK β := by
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  have hx_chart : M.x ∈ M.chart0Set := by
    rw [M.chart0Set_eq_inter_W_E]
    exact ⟨mem_holomorphyRing_iff.mpr fun _ hP ↦ hP, M.x_mem⟩
  constructor
  · rintro ⟨hxbar, hev⟩
    have hxQ := (M.specPlace_chart0_iff Q).mp hxbar
    refine ⟨hxQ, ?_⟩
    have hsp := M.specPlace_chart0_eval hxQ hx_chart
    rw [← hsp]
    convert hev using 2
    exact Subtype.ext M.redMap_x
  · rintro ⟨hxQ, hres⟩
    refine ⟨M.specPlace_chart0_mem_integers hxQ, ?_⟩
    have hsp := M.specPlace_chart0_eval hxQ hx_chart
    rw [← hres, ← hsp]
    congr 1
    exact Subtype.ext M.redMap_x.symm

theorem GoodReductionAtlas.aeval_unit_at_fiberPlace (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) {g : V[X]} (hg : (g.map (IsLocalRing.residue V)).eval β ≠ 0)
    {Q : Place K E} (hQ : Q ∈ M.fiberPlacesK β) :
    Polynomial.aeval M.x (g.map V.subtype) ∈
      placeCompositeValSubring V (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) ∧
    (Polynomial.aeval M.x (g.map V.subtype))⁻¹ ∈
      placeCompositeValSubring V (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) := by
  obtain ⟨hxQ, hres⟩ := hQ
  let hQdeg : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  let RQ := placeCompositeValSubring V hQdeg
  have hmem : Polynomial.aeval M.x (g.map V.subtype) ∈ RQ :=
    M.chart0Set_subset_composite hQdeg hxQ (M.aeval_V_mem_chart0Set g)
  refine ⟨hmem, ?_⟩
  -- Show `residue V (placeEval hQdeg (g(M.x))) = ḡ(β) ≠ 0`, hence `g(M.x)` is a unit in `RQ`!
  have hev_g : IsLocalRing.residue V ⟨placeEval hQdeg ⟨Polynomial.aeval M.x (g.map V.subtype),
      hmem.1⟩, hmem.2⟩ = (g.map (IsLocalRing.residue V)).eval β := by
    have hchart : Polynomial.aeval M.x (g.map V.subtype) ∈ M.chart0Set :=
      M.aeval_V_mem_chart0Set g
    have hsp := M.specPlace_chart0_eval hxQ hchart
    rw [← hsp]
    let P := M.specPlace Q
    let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
    let hPdeg : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar
    have hPx : M.xBar ∈ P.integers := M.specPlace_chart0_mem_integers hxQ
    have hPx_ev : placeEval hPdeg ⟨M.xBar, hPx⟩ = β :=
      ((M.specPlace_mem_fiberPlacesBar_iff β Q).mpr ⟨hxQ, hres⟩).2
    have hsub : (⟨M.redMap ⟨Polynomial.aeval M.x (g.map V.subtype), M.chart0Set_subset_W_E hchart⟩,
        coe_holomorphyRing_subset_integers hPx (M.redMap_chart0_mem_bar0 hchart)⟩ : P.integers) =
        Polynomial.aeval (⟨M.xBar, hPx⟩ : P.integers) (g.map (IsLocalRing.residue V)) := by
      apply Subtype.ext
      change M.redMap ⟨Polynomial.aeval M.x (g.map V.subtype), M.aeval_V_mem g⟩ = _
      rw [M.redMap_aeval_V]
      have hlift : ∀ r : (ResidueField V)[X],
          Polynomial.aeval M.xBar r =
            (Polynomial.aeval (⟨M.xBar, hPx⟩ : P.integers) r : E_bar) := fun r ↦ by
        induction r using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add]; exact congrArg₂ (· + ·) hp hq
        | monomial k a => simp only [Polynomial.aeval_monomial]; rfl
      exact hlift (g.map (IsLocalRing.residue V))
    rw [hsub]
    have hev_poly : ∀ r : (ResidueField V)[X],
        placeEval hPdeg (Polynomial.aeval (⟨M.xBar, hPx⟩ : P.integers) r) = r.eval β := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
      | monomial k a =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, hPx_ev]
        congr 1
        exact placeEval_algebraMap hPdeg a
    exact hev_poly (g.map (IsLocalRing.residue V))
  have hunitV : IsUnit (⟨placeEval hQdeg ⟨Polynomial.aeval M.x (g.map V.subtype), hmem.1⟩,
      hmem.2⟩ : V) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hev_g ▸ hg)
  have hev_ne : placeEval hQdeg ⟨Polynomial.aeval M.x (g.map V.subtype), hmem.1⟩ ≠ 0 := fun h0 ↦
    hunitV.ne_zero (Subtype.ext h0)
  have hval1 : Q.valuation (Polynomial.aeval M.x (g.map V.subtype)) = 1 :=
    le_antisymm ((Place.mem_integers_iff Q).mp hmem.1)
      (le_of_not_gt fun hlt ↦ hev_ne ((placeEval_eq_zero_iff hQdeg _).mpr hlt))
  have hg0 : Polynomial.aeval M.x (g.map V.subtype) ≠ 0 :=
    Q.valuation.ne_zero_iff.mp (by rw [hval1]; exact one_ne_zero)
  have hinv_int : (Polynomial.aeval M.x (g.map V.subtype))⁻¹ ∈ Q.integers := by
    rw [Place.mem_integers_iff, map_inv₀, hval1, inv_one]
  obtain ⟨uV, huV⟩ := hunitV
  have hinv_ev : placeEval hQdeg ⟨(Polynomial.aeval M.x (g.map V.subtype))⁻¹, hinv_int⟩ =
      (uV⁻¹ : Vˣ).1.1 := by
    apply mul_left_cancel₀ hev_ne
    have hmul : (⟨Polynomial.aeval M.x (g.map V.subtype), hmem.1⟩ : Q.integers) *
        ⟨(Polynomial.aeval M.x (g.map V.subtype))⁻¹, hinv_int⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ hg0)
    rw [← map_mul, hmul, map_one]
    have := congrArg Subtype.val uV.mul_inv
    simpa [huV] using this.symm
  exact ⟨hinv_int, hinv_ev ▸ (uV⁻¹ : Vˣ).1.2⟩

theorem GoodReductionAtlas.localOrder_subset_composite (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) {Q : Place K E} (hQ : Q ∈ M.fiberPlacesK β)
    {z : E} (hz : z ∈ M.localOrderSubring β) :
    z ∈ placeCompositeValSubring V (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE) := by
  let hQdeg : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
  let RQ := placeCompositeValSubring V hQdeg
  obtain ⟨c, rfl⟩ := hz
  refine sum_mem fun i _ ↦ mul_mem ?_ ?_
  · obtain ⟨p, g, hg, hci⟩ := (c i).2
    rw [hci, map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly, div_eq_mul_inv]
    have hp_mem : Polynomial.aeval M.x (p.map V.subtype) ∈ RQ :=
      M.chart0Set_subset_composite hQdeg hQ.1 (M.aeval_V_mem_chart0Set p)
    exact mul_mem hp_mem (M.aeval_unit_at_fiberPlace β hg hQ).2
  · have hbi : M.b i ∈ M.chart0Set :=
      ⟨fun j ↦ if j = i then 1 else 0, by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun h ↦ absurd (Finset.mem_univ i) h)]; simp⟩
    exact M.chart0Set_subset_composite hQdeg hQ.1 hbi

theorem GoodReductionAtlas.localOrder_le_holomorphyFiber (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) :
    M.localOrderSubring β ≤ (holomorphyRing (M.fiberPlacesK β)).toSubring := fun _ hz ↦
  mem_holomorphyRing_iff.mpr fun _ hQ ↦ (M.localOrder_subset_composite β hQ hz).1

/-- Elements of `M.localOrderSubring β` reduce to elements regular at `M.specPlace Q` for every
`Q ∈ M.fiberPlacesK β`. -/
theorem GoodReductionAtlas.specPlace_localOrder_mem_integers (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) {Q : Place K E} (hQ : Q ∈ M.fiberPlacesK β)
    {z : E} (hz : z ∈ M.localOrderSubring β) :
    M.redMap ⟨z, M.localOrder_le_W_E β hz⟩ ∈ (M.specPlace Q).integers := by
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  have hP_x : M.xBar ∈ (M.specPlace Q).integers := M.specPlace_chart0_mem_integers hQ.1
  obtain ⟨c, rfl⟩ := hz
  have hsum : (⟨∑ i, M.ratFuncEmb (c i).1 * M.b i, M.localOrder_le_W_E β ⟨c, rfl⟩⟩ : M.valRing) =
      ∑ i, (⟨M.ratFuncEmb (c i).1, mem_of_comap_eq M.comap_ratFuncEmb
        (localPolySubring_le_gauss V β (c i).2)⟩ : M.valRing) * ⟨M.b i, M.b_mem i⟩ := by
    apply Subtype.ext
    change ∑ i, M.ratFuncEmb (c i).1 * M.b i = M.valRing.subtype (∑ i : Fin M.n,
      (⟨M.ratFuncEmb (c i).1, mem_of_comap_eq M.comap_ratFuncEmb
        (localPolySubring_le_gauss V β (c i).2)⟩ : M.valRing) * ⟨M.b i, M.b_mem i⟩)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hsum, map_sum M.redMap]
  refine (M.specPlace Q).integers.toSubring.sum_mem fun i _ ↦ ?_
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
        have h2 := M.aeval_x_bar_injective (h1.trans (map_zero _).symm)
        rw [h2, Polynomial.eval_zero])
    rw [hci, map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly,
      div_mul_cancel₀ _ hg0]
  have hred := congrArg M.redMap hmul
  rw [map_mul, M.redMap_aeval_V, M.redMap_aeval_V] at hred
  have hP_ev_x : placeEval
      ((M.specPlace Q).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
      ⟨M.xBar, hP_x⟩ = β := ((M.specPlace_mem_fiberPlacesBar_iff β Q).mpr hQ).2
  have haeval_int : ∀ r : (ResidueField V)[X],
      Polynomial.aeval M.xBar r ∈ (M.specPlace Q).integers := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | monomial k a =>
      rw [Polynomial.aeval_monomial]
      exact mul_mem ((M.specPlace Q).algebraMap_mem_integers a) (pow_mem hP_x k)
  have hg_int := haeval_int (g.map (IsLocalRing.residue V))
  have hp_int := haeval_int (p.map (IsLocalRing.residue V))
  have hg_ev : placeEval
      ((M.specPlace Q).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
      ⟨Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V)), hg_int⟩ =
      (g.map (IsLocalRing.residue V)).eval β := by
    have hlift : ∀ r : (ResidueField V)[X],
        Polynomial.aeval M.xBar r =
          (Polynomial.aeval (⟨M.xBar, hP_x⟩ : (M.specPlace Q).integers) r : E_bar) := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add]; exact congrArg₂ (· + ·) h₁ h₂
      | monomial k a => simp only [Polynomial.aeval_monomial]; rfl
    have hsub : (⟨Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V)), hg_int⟩ :
        (M.specPlace Q).integers) =
        Polynomial.aeval (⟨M.xBar, hP_x⟩ : (M.specPlace Q).integers)
          (g.map (IsLocalRing.residue V)) :=
      Subtype.ext (hlift (g.map (IsLocalRing.residue V)))
    rw [hsub]
    have hev_r : ∀ r : (ResidueField V)[X],
        placeEval ((M.specPlace Q).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
          (Polynomial.aeval (⟨M.xBar, hP_x⟩ : (M.specPlace Q).integers) r) = r.eval β := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
      | monomial k a =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow, hP_ev_x]
        congr 1; exact placeEval_algebraMap _ a
    exact hev_r (g.map (IsLocalRing.residue V))
  have hg_val1 : (M.specPlace Q).valuation
      (Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V))) = 1 :=
    le_antisymm ((Place.mem_integers_iff _).mp hg_int)
      (le_of_not_gt fun hlt ↦ hg (hg_ev ▸ (placeEval_eq_zero_iff _ _).mpr hlt))
  have hg_ne : Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V)) ≠ 0 :=
    (M.specPlace Q).valuation.ne_zero_iff.mp (by rw [hg_val1]; exact one_ne_zero)
  have hdiv : M.redMap ⟨M.ratFuncEmb (c i).1, _⟩ =
      Polynomial.aeval M.xBar (p.map (IsLocalRing.residue V)) /
        Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V)) :=
    eq_div_of_mul_eq hg_ne hred
  change M.redMap ⟨M.ratFuncEmb (c i).1, _⟩ ∈ (M.specPlace Q).integers
  rw [hdiv, Place.mem_integers_iff, map_div₀, hg_val1, div_one]
  exact (Place.mem_integers_iff _).mp hp_int

/-- Evaluation compatibility `placeEval hP (M.redMap z) = residue V (placeEval hQ z)` extends from
`M.chart0Set` to the full localized order `M.localOrderSubring β`. -/
theorem GoodReductionAtlas.specPlace_localOrder_eval (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) {Q : Place K E} (hQ : Q ∈ M.fiberPlacesK β)
    {z : E} (hz : z ∈ M.localOrderSubring β) :
    let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
    placeEval ((M.specPlace Q).degree_eq_one_of_isAlgClosed_of_isFunctionField hFE_bar)
        ⟨M.redMap ⟨z, M.localOrder_le_W_E β hz⟩, M.specPlace_localOrder_mem_integers β hQ hz⟩ =
      IsLocalRing.residue V
        ⟨placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
          ⟨z, (M.localOrder_subset_composite β hQ hz).1⟩,
          (M.localOrder_subset_composite β hQ hz).2⟩ := by
  let _ : IsAlgClosed (ResidueField V) := isAlgClosed_residueField_of_isAlgClosed V
  have hP_x : M.xBar ∈ (M.specPlace Q).integers := M.specPlace_chart0_mem_integers hQ.1
  have hP_z : M.redMap ⟨z, M.localOrder_le_W_E β hz⟩ ∈ (M.specPlace Q).integers :=
    M.specPlace_localOrder_mem_integers β hQ hz
  -- Clear denominators across `i : Fin M.n` to get `g(M.x) * z ∈ M.chart0Set` with `ḡ(β) ≠ 0`.
  obtain ⟨c, hz_eq⟩ := hz
  choose p g hg hci using fun i ↦ (c i).2
  let g₀ : V[X] := ∏ i : Fin M.n, g i
  have hg₀ : (g₀.map (IsLocalRing.residue V)).eval β ≠ 0 := by
    dsimp only [g₀]; rw [Polynomial.map_prod, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg i
  have hgz_chart : Polynomial.aeval M.x (g₀.map V.subtype) * z ∈ M.chart0Set := by
    refine ⟨fun i ↦ p i * ∏ j ∈ Finset.univ.erase i, g j, ?_⟩
    rw [hz_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc]
    congr 1
    have hg0_fac : g₀ = g i * ∏ j ∈ Finset.univ.erase i, g j :=
      (Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)).symm
    have hgi_ne : Polynomial.aeval M.x (g i |>.map V.subtype) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x ((g i).map V.subtype),
        M.aeval_V_mem (g i)⟩ : M.valRing) = 0 from Subtype.ext h0)
      rw [M.redMap_aeval_V, map_zero] at h1
      exact hg i (by
        rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
    rw [hg0_fac, hci i, Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul, map_div₀,
      M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly]
    field_simp
  have hg₀_chart : Polynomial.aeval M.x (g₀.map V.subtype) ∈ M.chart0Set :=
    M.aeval_V_mem_chart0Set g₀
  have hsp_gz := M.specPlace_chart0_eval hQ.1 hgz_chart
  have hsp_g := M.specPlace_chart0_eval hQ.1 hg₀_chart
  have hred_mul : (⟨M.redMap ⟨Polynomial.aeval M.x (g₀.map V.subtype) * z,
        M.chart0Set_subset_W_E hgz_chart⟩,
      coe_holomorphyRing_subset_integers hP_x (M.redMap_chart0_mem_bar0 hgz_chart)⟩ :
      (M.specPlace Q).integers) =
      ⟨M.redMap ⟨Polynomial.aeval M.x (g₀.map V.subtype), M.chart0Set_subset_W_E hg₀_chart⟩,
        coe_holomorphyRing_subset_integers hP_x (M.redMap_chart0_mem_bar0 hg₀_chart)⟩ *
      ⟨M.redMap ⟨z, M.localOrder_le_W_E β ⟨c, hz_eq⟩⟩, hP_z⟩ :=
    Subtype.ext (map_mul M.redMap ⟨Polynomial.aeval M.x (g₀.map V.subtype), _⟩ ⟨z, _⟩)
  have hQ_mul : (⟨placeEval _ ⟨Polynomial.aeval M.x (g₀.map V.subtype) * z,
        (M.chart0Set_subset_composite _ hQ.1 hgz_chart).1⟩,
      (M.chart0Set_subset_composite _ hQ.1 hgz_chart).2⟩ : V) =
      ⟨placeEval _ ⟨Polynomial.aeval M.x (g₀.map V.subtype),
        (M.chart0Set_subset_composite _ hQ.1 hg₀_chart).1⟩,
        (M.chart0Set_subset_composite _ hQ.1 hg₀_chart).2⟩ *
      ⟨placeEval _ ⟨z, (M.localOrder_subset_composite β hQ ⟨c, hz_eq⟩).1⟩,
        (M.localOrder_subset_composite β hQ ⟨c, hz_eq⟩).2⟩ :=
    Subtype.ext (map_mul (placeEval _) ⟨Polynomial.aeval M.x (g₀.map V.subtype), _⟩ ⟨z, _⟩)
  rw [hred_mul, map_mul, hQ_mul, map_mul, hsp_g] at hsp_gz
  have hres_g_ne : IsLocalRing.residue V
      ⟨placeEval (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE)
        ⟨Polynomial.aeval M.x (g₀.map V.subtype),
          (M.chart0Set_subset_composite _ hQ.1 hg₀_chart).1⟩,
        (M.chart0Set_subset_composite _ hQ.1 hg₀_chart).2⟩ ≠ 0 := by
    have hunit_g := M.aeval_unit_at_fiberPlace β hg₀ hQ
    intro h0
    have hval := (IsLocalRing.residue_ne_zero_iff_isUnit _).not.mp (not_not.mpr h0)
    let hQdeg : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hFE
    let hev_inv := placeEval hQdeg
      ⟨(Polynomial.aeval M.x (g₀.map V.subtype))⁻¹, hunit_g.2.1⟩
    have hg0_ne : Polynomial.aeval M.x (g₀.map V.subtype) ≠ 0 := fun hz0 ↦ by
      have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g₀.map V.subtype),
        M.aeval_V_mem g₀⟩ : M.valRing) = 0 from Subtype.ext hz0)
      rw [M.redMap_aeval_V, map_zero] at h1
      exact hg₀ (by rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
    have hmul1 : (⟨placeEval hQdeg ⟨Polynomial.aeval M.x (g₀.map V.subtype),
        (M.chart0Set_subset_composite hQdeg hQ.1 hg₀_chart).1⟩,
        (M.chart0Set_subset_composite hQdeg hQ.1 hg₀_chart).2⟩ : V) *
        ⟨hev_inv, hunit_g.2.2⟩ = 1 := by
      apply Subtype.ext
      change placeEval hQdeg ⟨Polynomial.aeval M.x (g₀.map V.subtype),
          (M.chart0Set_subset_composite hQdeg hQ.1 hg₀_chart).1⟩ *
        placeEval hQdeg ⟨(Polynomial.aeval M.x (g₀.map V.subtype))⁻¹, hunit_g.2.1⟩ = 1
      rw [← map_mul]
      have : (⟨Polynomial.aeval M.x (g₀.map V.subtype),
            (M.chart0Set_subset_composite hQdeg hQ.1 hg₀_chart).1⟩ : Q.integers) *
          ⟨(Polynomial.aeval M.x (g₀.map V.subtype))⁻¹, hunit_g.2.1⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ hg0_ne)
      rw [this, map_one]
    exact hval (isUnit_iff_exists_inv.mpr ⟨⟨hev_inv, hunit_g.2.2⟩, hmul1⟩)
  exact mul_left_cancel₀ hres_g_ne hsp_gz

/-- Every unit `u ∈ M.valRingˣ` factors as `u = a / b` with `a, b ∈ M.localOrderSubring β`,
`M.redMap a ≠ 0`, and `M.redMap b ≠ 0`. -/
theorem GoodReductionAtlas.exists_localOrder_quot_of_unit_W_E
    (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V)
    {u : E} (hu : u ∈ M.valRing) (hred : M.redMap ⟨u, hu⟩ ≠ 0) :
    ∃ (a b : E) (ha : a ∈ M.localOrderSubring β) (hb : b ∈ M.localOrderSubring β),
      M.redMap ⟨a, M.localOrder_le_W_E β ha⟩ ≠ 0 ∧
      M.redMap ⟨b, M.localOrder_le_W_E β hb⟩ ≠ 0 ∧
      u = a / b := by
  classical
  obtain ⟨f, hf, -⟩ := M.existsUnique_ratFunc_coords u
  have hfW := (M.mem_W_E_iff_coords hf).mp hu
  choose p q hqbar hfq using fun i ↦ exists_poly_rep_ratFuncGaussValSubring V ⟨f i, hfW i⟩
  let q₀ : V[X] := ∏ i : Fin M.n, q i
  have hq₀bar : q₀.map (IsLocalRing.residue V) ≠ 0 := by
    dsimp only [q₀]; rw [Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hqbar i
  obtain ⟨c, f_q, g_q, d_q, _hf_mon, _hf_deg, hf_bar, hg_ev, hq₀_eq⟩ :=
    exists_monic_factor_at_residue V β q₀ hq₀bar
  let b : E := Polynomial.aeval M.x (f_q.map V.subtype)
  let a : E := b * u
  have hb_chart : b ∈ M.chart0Set := M.aeval_V_mem_chart0Set f_q
  have hb : b ∈ M.localOrderSubring β := M.chart0Set_subset_localOrder β hb_chart
  have hb_red : M.redMap ⟨b, M.localOrder_le_W_E β hb⟩ ≠ 0 := by
    change M.redMap ⟨Polynomial.aeval M.x (f_q.map V.subtype), M.aeval_V_mem f_q⟩ ≠ 0
    rw [M.redMap_aeval_V, hf_bar, map_pow]
    refine pow_ne_zero d_q fun h0 ↦ ?_
    exact Polynomial.X_sub_C_ne_zero β (M.aeval_x_bar_injective (h0.trans (map_zero _).symm))
  have hb0 : b ≠ 0 := fun h0 ↦ hb_red (by
    have : (⟨b, M.localOrder_le_W_E β hb⟩ : M.valRing) = 0 := Subtype.ext h0
    rw [this, map_zero])
  have ha : a ∈ M.localOrderSubring β := by
    refine ⟨fun i ↦
      ⟨algebraMap K[X] (RatFunc K)
          (((p i * ∏ j ∈ Finset.univ.erase i, q j) : V[X]).map V.subtype) /
        algebraMap K[X] (RatFunc K) ((Polynomial.C c.1 * g_q).map V.subtype),
        ⟨p i * ∏ j ∈ Finset.univ.erase i, q j, Polynomial.C c.1 * g_q, by
          rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C]
          exact mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr c.isUnit) hg_ev, rfl⟩⟩,
      ?_⟩
    dsimp only [a, b]
    rw [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc]
    congr 1
    have hq_fac : q₀ = q i * ∏ j ∈ Finset.univ.erase i, q j :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
    have hqi0 : Polynomial.aeval M.x ((q i).map V.subtype) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x ((q i).map V.subtype),
        M.aeval_V_mem (q i)⟩ : M.valRing) = 0 from Subtype.ext h0)
      rw [M.redMap_aeval_V, map_zero] at h1
      exact hqbar i (M.aeval_x_bar_injective (h1.trans (map_zero _).symm))
    have hcg0 : Polynomial.aeval M.x ((Polynomial.C c.1 * g_q).map V.subtype) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg M.redMap
        (show (⟨Polynomial.aeval M.x ((Polynomial.C c.1 * g_q).map V.subtype),
          M.aeval_V_mem _⟩ : M.valRing) = 0 from Subtype.ext h0)
      rw [M.redMap_aeval_V, map_zero] at h1
      have h2 := M.aeval_x_bar_injective (h1.trans (map_zero _).symm)
      have h3 := congrArg (Polynomial.eval β) h2
      rw [Polynomial.eval_zero, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
        Polynomial.eval_C] at h3
      exact mul_ne_zero ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr c.isUnit) hg_ev h3
    have hq_eq : Polynomial.aeval M.x (q₀.map V.subtype) =
        Polynomial.aeval M.x ((Polynomial.C c.1 * g_q).map V.subtype) *
          Polynomial.aeval M.x (f_q.map V.subtype) := by
      rw [hq₀_eq, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_mul, map_mul,
        map_mul]; ring
    have hq_eq2 : Polynomial.aeval M.x (q₀.map V.subtype) =
        Polynomial.aeval M.x ((q i).map V.subtype) *
          Polynomial.aeval M.x ((∏ j ∈ Finset.univ.erase i, q j).map V.subtype) := by
      rw [hq_fac, Polynomial.map_mul, map_mul]
    rw [map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly,
      show f i = _ from hfq i, map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly,
      Polynomial.map_mul, map_mul]
    have hcross : Polynomial.aeval M.x (f_q.map V.subtype) *
        Polynomial.aeval M.x ((p i).map V.subtype) *
        Polynomial.aeval M.x ((Polynomial.C c.1 * g_q).map V.subtype) =
        Polynomial.aeval M.x ((p i).map V.subtype) *
        Polynomial.aeval M.x ((∏ j ∈ Finset.univ.erase i, q j).map V.subtype) *
        Polynomial.aeval M.x ((q i).map V.subtype) := by
      calc Polynomial.aeval M.x (f_q.map V.subtype) *
            Polynomial.aeval M.x ((p i).map V.subtype) *
            Polynomial.aeval M.x ((Polynomial.C c.1 * g_q).map V.subtype)
          = Polynomial.aeval M.x ((p i).map V.subtype) *
              Polynomial.aeval M.x (q₀.map V.subtype) := by rw [hq_eq]; ring
        _ = _ := by rw [hq_eq2]; ring
    field_simp
    linear_combination hcross
  have ha_red : M.redMap ⟨a, M.localOrder_le_W_E β ha⟩ ≠ 0 := by
    have hmul : (⟨a, M.localOrder_le_W_E β ha⟩ : M.valRing) =
        ⟨b, M.localOrder_le_W_E β hb⟩ * ⟨u, hu⟩ := Subtype.ext rfl
    rw [hmul, map_mul]
    exact mul_ne_zero hb_red hred
  exact ⟨a, b, ha, hb, ha_red, hb_red, by dsimp only [a]; field_simp⟩

/-- For any `a ∈ M.localOrderSubring β` with `M.redMap a ≠ 0`, there exists a monic `f_a ∈ V[X]`
of degree `d` reducing to `(X - C β)^d` such that `f_a(M.x) ∈ a · M.localOrderSubring β`. -/
theorem GoodReductionAtlas.exists_monic_mem_span_localOrder
    (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V)
    (a : M.localOrderSubring β) (ha_red : M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ ≠ 0) :
    ∃ (f_a : V[X]) (d : ℕ),
      f_a.Monic ∧ f_a.natDegree = d ∧
      f_a.map (IsLocalRing.residue V) = (Polynomial.X - Polynomial.C β) ^ d ∧
      ∃ w : M.localOrderSubring β, a.1 * w.1 = Polynomial.aeval M.x (f_a.map V.subtype) := by
  classical
  -- Express `a * M.b j` in the `O_β`-basis `M.b : Fin M.n → R_β`.
  have hba : ∀ j : Fin M.n, a.1 * M.b j ∈ M.localOrderSubring β := fun j ↦
    (M.localOrderSubring β).mul_mem a.2 (M.chart0Set_subset_localOrder β
      ⟨fun k ↦ if k = j then 1 else 0, by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
          (fun h ↦ absurd (Finset.mem_univ j) h)]; simp⟩)
  choose mat hmat using fun j ↦ hba j
  let A_mat : Matrix (Fin M.n) (Fin M.n) (localPolySubring V β) := fun i j ↦ mat j i
  let N : localPolySubring V β := A_mat.det
  -- Adjugate identity: `M.ratFuncEmb N ∈ a · R_β`!
  -- Write `1 = ∑ j, c₁ j * M.b j` with `c₁ j ∈ O_β`, then `M.ratFuncEmb N = a * w`!
  have h1_mem : (1 : E) ∈ M.localOrderSubring β := (M.localOrderSubring β).one_mem
  obtain ⟨c₁, hc₁⟩ := h1_mem
  let v_adj : Fin M.n → localPolySubring V β := fun j ↦ ∑ k, (A_mat.adjugate j k) * c₁ k
  let w : E := ∑ j, M.ratFuncEmb (v_adj j).1 * M.b j
  have hw_mem : w ∈ M.localOrderSubring β := ⟨v_adj, rfl⟩
  have haw : a.1 * w = M.ratFuncEmb N.1 := by
    dsimp only [w]
    rw [Finset.mul_sum]
    have hstep : ∑ j, a.1 * (M.ratFuncEmb (v_adj j).1 * M.b j) =
        ∑ i, (∑ j, M.ratFuncEmb (A_mat i j).1 * M.ratFuncEmb (v_adj j).1) * M.b i := by
      calc ∑ j, a.1 * (M.ratFuncEmb (v_adj j).1 * M.b j)
          = ∑ j, M.ratFuncEmb (v_adj j).1 * (a.1 * M.b j) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j, M.ratFuncEmb (v_adj j).1 * ∑ i, M.ratFuncEmb (A_mat i j).1 * M.b i :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hmat j]
        _ = ∑ j, ∑ i, (M.ratFuncEmb (A_mat i j).1 * M.ratFuncEmb (v_adj j).1) * M.b i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    rw [hstep]
    have hmul_adj : ∀ i : Fin M.n,
        ∑ j, M.ratFuncEmb (A_mat i j).1 * M.ratFuncEmb (v_adj j).1 =
          M.ratFuncEmb N.1 * M.ratFuncEmb (c₁ i).1 := fun i ↦ by
      have hring : (∑ j, A_mat i j * v_adj j) = N * c₁ i := by
        dsimp only [v_adj]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hEntry : ∀ k : Fin M.n,
            (∑ j, A_mat i j * (A_mat.adjugate j k * c₁ k)) =
              (if i = k then N else 0) * c₁ k := fun k ↦ by
          have h1 : ∑ j, A_mat i j * (A_mat.adjugate j k * c₁ k) =
              (∑ j, A_mat i j * A_mat.adjugate j k) * c₁ k := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1]
          congr 1
          have hma := congrArg (fun M' : Matrix (Fin M.n) (Fin M.n) _ ↦ M' i k)
            (Matrix.mul_adjugate A_mat)
          simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero, N] using hma
        simp_rw [hEntry]
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp
      have hmap := congrArg (M.ratFuncEmb.comp (localPolySubring V β).subtype) hring
      simpa only [RingHom.comp_apply, map_sum, map_mul, Subring.coe_subtype] using hmap
    simp_rw [hmul_adj, mul_assoc]
    rw [← Finset.mul_sum, ← hc₁, mul_one]
  -- Show `M.redMap (M.ratFuncEmb N) ≠ 0` by comparing with `det(mulLeft ā)` over `κ(x_bar)`!
  have hN_red_ne : M.redMap ⟨M.ratFuncEmb N.1,
      mem_of_comap_eq M.comap_ratFuncEmb (localPolySubring_le_gauss V β N.2)⟩ ≠ 0 := by
    let redO : localPolySubring V β →+* RatFunc (ResidueField V) :=
      (ratFuncGaussValSubringResidueEquiv V).toRingHom.comp
        ((IsLocalRing.residue (ratFuncGaussValSubring V)).comp
          { toFun := fun z ↦ ⟨z.1, localPolySubring_le_gauss V β z.2⟩
            map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
            map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
    let A_bar : Matrix (Fin M.n) (Fin M.n) (RatFunc (ResidueField V)) := A_mat.map redO
    have hN_bar : M.redMap ⟨M.ratFuncEmb N.1,
        mem_of_comap_eq M.comap_ratFuncEmb (localPolySubring_le_gauss V β N.2)⟩ =
        M.ratFuncBarEmb A_bar.det := by
      rw [M.redMap_ratFuncEmb ⟨N.1, localPolySubring_le_gauss V β N.2⟩]
      congr 1
      change redO A_mat.det = A_bar.det
      exact RingHom.map_det redO A_mat
    rw [hN_bar]
    intro h0
    have hdet0 : A_bar.det = 0 := M.ratFuncBarEmb.injective (h0.trans (map_zero _).symm)
    obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hv_sum_ne : ∑ j, M.ratFuncBarEmb (v j) * M.bBar j ≠ 0 := fun hsum0 ↦
      hv0 (funext (M.bBar_ratFunc_linearIndependent v hsum0))
    have hmul_zero : M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ *
        ∑ j, M.ratFuncBarEmb (v j) * M.bBar j = 0 := by
      have hba_bar : ∀ j, M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ * M.bBar j =
          ∑ i, M.ratFuncBarEmb (A_bar i j) * M.bBar i := fun j ↦ by
        have h1 : (⟨a.1, M.localOrder_le_W_E β a.2⟩ : M.valRing) * ⟨M.b j, M.b_mem j⟩ =
            ∑ i, ⟨M.ratFuncEmb (A_mat i j).1, mem_of_comap_eq M.comap_ratFuncEmb
              (localPolySubring_le_gauss V β (A_mat i j).2)⟩ * ⟨M.b i, M.b_mem i⟩ :=
          Subtype.ext (by simpa [A_mat] using hmat j)
        have h2 := congrArg M.redMap h1
        rw [map_mul, map_sum] at h2
        rw [show M.bBar j = M.redMap ⟨M.b j, M.b_mem j⟩ from rfl, h2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul,
          M.redMap_ratFuncEmb ⟨(A_mat i j).1, localPolySubring_le_gauss V β (A_mat i j).2⟩]
        rfl
      rw [Finset.mul_sum]
      calc ∑ j, M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ * (M.ratFuncBarEmb (v j) * M.bBar j)
          = ∑ j, M.ratFuncBarEmb (v j) *
              (M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ * M.bBar j) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j, M.ratFuncBarEmb (v j) * ∑ i, M.ratFuncBarEmb (A_bar i j) * M.bBar i :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hba_bar j]
        _ = ∑ i, M.ratFuncBarEmb ((A_bar.mulVec v) i) * M.bBar i := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul, map_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hAv]; simp
    exact mul_ne_zero ha_red hv_sum_ne hmul_zero
  -- Factor `N = p / g` and apply `exists_monic_factor_at_residue` to `p`!
  obtain ⟨p, g, hg_ev, hN_eq⟩ := N.2
  have hp_bar : p.map (IsLocalRing.residue V) ≠ 0 := fun hp0 ↦ hN_red_ne (by
    have hmul : (⟨M.ratFuncEmb N.1, mem_of_comap_eq M.comap_ratFuncEmb
        (localPolySubring_le_gauss V β N.2)⟩ : M.valRing) *
        ⟨Polynomial.aeval M.x (g.map V.subtype), M.aeval_V_mem g⟩ =
        ⟨Polynomial.aeval M.x (p.map V.subtype), M.aeval_V_mem p⟩ := by
      ext
      change M.ratFuncEmb N.1 * Polynomial.aeval M.x (g.map V.subtype) = _
      have hg0 : Polynomial.aeval M.x (g.map V.subtype) ≠ 0 := fun h0 ↦ by
        have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g.map V.subtype),
          M.aeval_V_mem g⟩ : M.valRing) = 0 from Subtype.ext h0)
        rw [M.redMap_aeval_V, map_zero] at h1
        exact hg_ev (by
          rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
      rw [hN_eq, map_div₀, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly,
        div_mul_cancel₀ _ hg0]
    have hred := congrArg M.redMap hmul
    rw [map_mul, M.redMap_aeval_V, M.redMap_aeval_V, hp0, map_zero] at hred
    have hg_bar_ne : Polynomial.aeval M.xBar (g.map (IsLocalRing.residue V)) ≠ 0 := fun h0 ↦
      hg_ev (by rw [M.aeval_x_bar_injective (h0.trans (map_zero _).symm), Polynomial.eval_zero])
    exact (mul_eq_zero.mp hred).resolve_right hg_bar_ne)
  obtain ⟨c, f_a, g_a, d, hf_mon, hf_deg, hf_bar, hga_ev, hp_eq⟩ :=
    exists_monic_factor_at_residue V β p hp_bar
  let u_scal : localPolySubring V β :=
    ⟨algebraMap K[X] (RatFunc K) ((Polynomial.C (c⁻¹ : Vˣ).1 * g).map V.subtype) /
      algebraMap K[X] (RatFunc K) (g_a.map V.subtype),
      Polynomial.C (c⁻¹ : Vˣ).1 * g, g_a, hga_ev, rfl⟩
  have hu_mem : M.ratFuncEmb u_scal.1 ∈ M.localOrderSubring β := by
    have h1 : (1 : E) ∈ M.localOrderSubring β := (M.localOrderSubring β).one_mem
    obtain ⟨e, he⟩ := h1
    refine ⟨fun i ↦ u_scal * e i, ?_⟩
    calc M.ratFuncEmb u_scal.1
        = M.ratFuncEmb u_scal.1 * 1 := (mul_one _).symm
      _ = M.ratFuncEmb u_scal.1 * ∑ i, M.ratFuncEmb (e i).1 * M.b i := by rw [← he]
      _ = ∑ i, M.ratFuncEmb (u_scal * e i).1 * M.b i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          change M.ratFuncEmb u_scal.1 * (M.ratFuncEmb (e i).1 * M.b i) =
            M.ratFuncEmb (u_scal.1 * (e i).1) * M.b i
          rw [map_mul, mul_assoc]
  refine ⟨f_a, d, hf_mon, hf_deg, hf_bar, ⟨w * M.ratFuncEmb u_scal.1,
    (M.localOrderSubring β).mul_mem hw_mem hu_mem⟩, ?_⟩
  change a.1 * (w * M.ratFuncEmb u_scal.1) = Polynomial.aeval M.x (f_a.map V.subtype)
  rw [← mul_assoc, haw, ← map_mul]
  have hga0 : Polynomial.aeval M.x (g_a.map V.subtype) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g_a.map V.subtype),
      M.aeval_V_mem g_a⟩ : M.valRing) = 0 from Subtype.ext h0)
    rw [M.redMap_aeval_V, map_zero] at h1
    exact hga_ev (by
      rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
  have hg0 : Polynomial.aeval M.x (g.map V.subtype) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x (g.map V.subtype),
      M.aeval_V_mem g⟩ : M.valRing) = 0 from Subtype.ext h0)
    rw [M.redMap_aeval_V, map_zero] at h1
    exact hg_ev (by rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
  rw [map_mul, hN_eq, map_div₀, map_div₀, M.ratFuncEmb_algebraMap_poly,
    M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly, M.ratFuncEmb_algebraMap_poly,
    hp_eq]
  simp only [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C]
  have hc_inv : algebraMap K E ((c⁻¹ : Vˣ).1 : K) * algebraMap K E (c.1 : K) = 1 := by
    rw [← map_mul]; change algebraMap K E (((c⁻¹ * c : Vˣ).1 : V) : K) = 1
    rw [inv_mul_cancel]; simp
  have hmul_c : algebraMap K E (c.1 : K) * Polynomial.aeval M.x (f_a.map V.subtype) *
      Polynomial.aeval M.x (g_a.map V.subtype) / Polynomial.aeval M.x (g.map V.subtype) *
      (algebraMap K E ((c⁻¹ : Vˣ).1 : K) * Polynomial.aeval M.x (g.map V.subtype) /
        Polynomial.aeval M.x (g_a.map V.subtype)) =
      (algebraMap K E ((c⁻¹ : Vˣ).1 : K) * algebraMap K E (c.1 : K)) *
        Polynomial.aeval M.x (f_a.map V.subtype) := by
    field_simp
  simp only [ValuationSubring.coe_subtype]
  rw [hmul_c, hc_inv, one_mul]

/-- Canonical `V`-algebra structure on `M.localOrderSubring β`. -/
@[expose, instance_reducible]
noncomputable def GoodReductionAtlas.localOrderAlgebraV (M : GoodReductionAtlas V hFE hFE_bar)
    (β : ResidueField V) : Algebra V (M.localOrderSubring β) :=
  RingHom.toAlgebra
    { toFun := fun v ↦ ⟨algebraMap K E v.1, by
        refine M.chart0Set_subset_localOrder β ?_
        rw [M.chart0Set_eq_inter_W_E]
        exact ⟨(holomorphyRing _).algebraMap_mem v.1, mem_of_comap_eq M.comap_base v.2⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }

/-- **Finiteness and `V`-Freeness of `R_β ⧸ (a · R_β)`**: for `a ∈ M.localOrderSubring β` with
`M.redMap a ≠ 0`, `M_a := M.localOrderSubring β ⧸ Ideal.span {a}` is finitely generated and
`V`-torsion-free, hence free of finite rank over `V`. -/
theorem GoodReductionAtlas.module_finite_free_localOrder_quot
    (M : GoodReductionAtlas V hFE hFE_bar) (β : ResidueField V)
    (a : M.localOrderSubring β) (ha_red : M.redMap ⟨a.1, M.localOrder_le_W_E β a.2⟩ ≠ 0) :
    let _ : Algebra V (M.localOrderSubring β) := M.localOrderAlgebraV β
    let I : Ideal (M.localOrderSubring β) := Ideal.span ({a} : Set (M.localOrderSubring β))
    Module.Finite V (M.localOrderSubring β ⧸ I) ∧
    Module.Free V (M.localOrderSubring β ⧸ I) := by
  classical
  let _ : Algebra V (M.localOrderSubring β) := M.localOrderAlgebraV β
  let R := M.localOrderSubring β
  let I : Ideal R := Ideal.span ({a} : Set R)
  obtain ⟨f_a, d, hf_mon, hf_deg, hf_bar, w_a, hwa⟩ :=
    M.exists_monic_mem_span_localOrder β a ha_red
  have hfa_mem : Polynomial.aeval M.x (f_a.map V.subtype) ∈ R := by
    rw [← hwa]; exact R.mul_mem a.2 w_a.2
  have hfa_in_I : (⟨Polynomial.aeval M.x (f_a.map V.subtype), hfa_mem⟩ : R) ∈ I :=
    Ideal.mem_span_singleton.mpr ⟨w_a, Subtype.ext hwa.symm⟩
  -- Step 1: Finite generation over `V` by `{x^k · b_i | i : Fin M.n, k : Fin d}`.
  have hx_mem_R : M.x ∈ R := M.chart0Set_subset_localOrder β
    (by rw [M.chart0Set_eq_inter_W_E]; exact ⟨mem_holomorphyRing_iff.mpr fun _ hP ↦ hP, M.x_mem⟩)
  have hb_mem_R : ∀ i : Fin M.n, M.b i ∈ R := fun i ↦ M.chart0Set_subset_localOrder β
    ⟨fun j ↦ if j = i then 1 else 0, by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp⟩
  have hpoly_R : ∀ p : V[X], Polynomial.aeval M.x (p.map V.subtype) ∈ R := fun p ↦
    M.chart0Set_subset_localOrder β (M.aeval_V_mem_chart0Set p)
  have hfin : Module.Finite V (R ⧸ I) := by
    let S_gen : Finset (R ⧸ I) := (Finset.univ : Finset (Fin M.n × Fin d)).image fun p ↦
      Ideal.Quotient.mk I (⟨M.x, hx_mem_R⟩ ^ p.2.1 * ⟨M.b p.1, hb_mem_R p.1⟩)
    refine Module.Finite.of_fg_top
      (Submodule.fg_def.mpr ⟨(S_gen : Set _), S_gen.finite_toSet, ?_⟩)
    rw [eq_top_iff]
    intro q _
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨c, hz⟩ := z.2
    choose p g hg hci using fun i ↦ (c i).2
    choose u_i q_i huq using fun i ↦
      exists_isUnit_mod_monic_of_eval_ne_zero V β hf_mon hf_deg hf_bar (hg i)
    -- Reduce each `p i * u_i` modulo `f_a` to `r_i` of degree `< d`.
    let r_i : Fin M.n → V[X] := fun i ↦ (p i * u_i i) %ₘ f_a
    let z_red : R := ∑ i : Fin M.n,
      ⟨Polynomial.aeval M.x ((r_i i).map V.subtype), hpoly_R (r_i i)⟩ * ⟨M.b i, hb_mem_R i⟩
    have hz_mod : z - z_red ∈ I := by
      have hdiff_i : ∀ i : Fin M.n,
          M.ratFuncEmb (c i).1 - Polynomial.aeval M.x ((r_i i).map V.subtype) =
            Polynomial.aeval M.x (f_a.map V.subtype) *
              M.ratFuncEmb (algebraMap K[X] (RatFunc K)
                ((p i * q_i i + g i * ((p i * u_i i) /ₘ f_a)).map V.subtype) /
                algebraMap K[X] (RatFunc K) ((g i).map V.subtype)) := fun i ↦ by
        have hgi0 : Polynomial.aeval M.x ((g i).map V.subtype) ≠ 0 := fun h0 ↦ by
          have h1 := congrArg M.redMap (show (⟨Polynomial.aeval M.x ((g i).map V.subtype),
            M.aeval_V_mem (g i)⟩ : M.valRing) = 0 from Subtype.ext h0)
          rw [M.redMap_aeval_V, map_zero] at h1
          exact hg i (by
        rw [M.aeval_x_bar_injective (h1.trans (map_zero _).symm), Polynomial.eval_zero])
        have hdiv := Polynomial.modByMonic_add_div (p i * u_i i) f_a
        have hbez := congrArg (fun t : V[X] ↦ p i * t) (huq i)
        have hid : p i - g i * r_i i = f_a * (p i * q_i i + g i * ((p i * u_i i) /ₘ f_a)) := by
          dsimp only [r_i]; linear_combination -hbez - g i * hdiv
        have hidE := congrArg (fun t : V[X] ↦ Polynomial.aeval M.x (t.map V.subtype)) hid
        simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_sub, map_add,
          map_mul] at hidE
        simp only [hci i, map_div₀, M.ratFuncEmb_algebraMap_poly, Polynomial.map_add,
          Polynomial.map_mul, map_add, map_mul]
        field_simp
        linear_combination hidE
      let q_elt : R := ⟨∑ i, M.ratFuncEmb (algebraMap K[X] (RatFunc K)
          ((p i * q_i i + g i * ((p i * u_i i) /ₘ f_a)).map V.subtype) /
          algebraMap K[X] (RatFunc K) ((g i).map V.subtype)) * M.b i,
        ⟨fun i ↦ ⟨_, p i * q_i i + g i * ((p i * u_i i) /ₘ f_a), g i, hg i, rfl⟩, rfl⟩⟩
      have hfac : z - z_red = ⟨Polynomial.aeval M.x (f_a.map V.subtype), hfa_mem⟩ * q_elt := by
        apply Subtype.ext
        change z.1 - R.subtype z_red = Polynomial.aeval M.x (f_a.map V.subtype) * q_elt.1
        dsimp only [z_red, q_elt]
        rw [map_sum, Finset.mul_sum]
        rw [hz, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change M.ratFuncEmb (c i).1 * M.b i -
            Polynomial.aeval M.x ((r_i i).map V.subtype) * M.b i = _
        rw [← sub_mul, hdiff_i i, mul_assoc]
      rw [hfac]
      exact I.mul_mem_right q_elt hfa_in_I
    have hmk_eq : Ideal.Quotient.mk I z = Ideal.Quotient.mk I z_red :=
      sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hz_mod ▸ (map_sub _ z z_red).symm)
    rw [hmk_eq]
    dsimp only [z_red]
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hri_deg : (r_i i).degree < f_a.degree := by
      rcases eq_or_ne d 0 with rfl | _hd0
      · have hfa1 : f_a = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon hf_deg
        have hr0 : r_i i = 0 := by dsimp only [r_i]; rw [hfa1]; simp
        rw [hr0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hf_mon.ne_zero, hf_deg]
        exact WithBot.bot_lt_coe 0
      · exact Polynomial.degree_modByMonic_lt _ hf_mon
    have hri_sum : (⟨Polynomial.aeval M.x ((r_i i).map V.subtype), hpoly_R (r_i i)⟩ : R) =
        ∑ k : Fin d, algebraMap V R ((r_i i).coeff k.1) * ⟨M.x, hx_mem_R⟩ ^ k.1 := by
      rcases eq_or_ne d 0 with rfl | hd0
      · have hfa1 : f_a = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon hf_deg
        have hr0 : r_i i = 0 := by dsimp only [r_i]; rw [hfa1]; simp
        apply Subtype.ext
        simp [hr0]
      · apply Subtype.ext
        change Polynomial.aeval M.x ((r_i i).map V.subtype) = R.subtype (∑ k : Fin d, _)
        rw [map_sum]
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range' (n := d)]
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, map_pow]; rfl
        · by_cases hr0 : r_i i = 0
          · rw [hr0, Polynomial.natDegree_zero]; exact Nat.pos_of_ne_zero hd0
          · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf_mon.ne_zero,
              hf_deg, Nat.cast_lt] at hri_deg
            exact hri_deg
    rw [hri_sum, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [mul_assoc, ← Algebra.smul_def]
    have hsm : Ideal.Quotient.mk I
          ((r_i i).coeff k.1 • (⟨M.x, hx_mem_R⟩ ^ k.1 * ⟨M.b i, hb_mem_R i⟩)) =
        (r_i i).coeff k.1 • Ideal.Quotient.mk I (⟨M.x, hx_mem_R⟩ ^ k.1 * ⟨M.b i, hb_mem_R i⟩) :=
      _root_.map_smul (Ideal.Quotient.mkₐ V I) _ _
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, k))))
  -- Step 2: `V`-torsion-freeness of `R ⧸ I`!
  have htf : Module.IsTorsionFree V (R ⧸ I) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro v q hvq
    by_cases hv0 : v = 0
    · exact Or.inl hv0
    right
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmem : v • z ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hsm : Ideal.Quotient.mk I (v • z) = v • Ideal.Quotient.mk I z :=
        _root_.map_smul (Ideal.Quotient.mkₐ V I) v z
      rw [hsm]; exact hvq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨w, hw⟩ := hmem
    -- `a ∈ M.valRingˣ`, so `z / a ∈ M.valRing`, and `z / a = v⁻¹ * w = ∑ (v⁻¹ * w_i) * b_i ∈ R`!
    have ha_unitW : IsUnit (⟨a.1, M.localOrder_le_W_E β a.2⟩ : M.valRing) :=
      not_not.mp ((IsLocalRing.mem_maximalIdeal _).not.mp
        (fun hmax ↦ ha_red ((M.redMap_eq_zero_iff _).mpr hmax)))
    have ha0 : a.1 ≠ 0 := fun h0 ↦ ha_unitW.ne_zero (Subtype.ext h0)
    have hvK0 : (v : K) ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
    obtain ⟨uW, huW⟩ := ha_unitW
    have hdiv_W : z.1 / a.1 ∈ M.valRing := by
      have heq : z.1 / a.1 =
          ((⟨z.1, M.localOrder_le_W_E β z.2⟩ * (uW⁻¹ : M.valRingˣ).1 : M.valRing) : E) := by
        rw [div_eq_iff ha0]
        have hmul : (⟨z.1, M.localOrder_le_W_E β z.2⟩ * (uW⁻¹ : M.valRingˣ).1) *
            ⟨a.1, M.localOrder_le_W_E β a.2⟩ = ⟨z.1, M.localOrder_le_W_E β z.2⟩ := by
          rw [mul_assoc, ← huW, Units.inv_mul, mul_one]
        exact (congrArg Subtype.val hmul).symm
      rw [heq]; exact Subtype.prop _
    obtain ⟨cw, hcw⟩ := w.2
    have hdiv_eq : z.1 / a.1 =
        ∑ i, M.ratFuncEmb (algebraMap K (RatFunc K) (v : K)⁻¹ * (cw i).1) * M.b i := by
      have hw_val : algebraMap K E (v : K) * z.1 = a.1 * w.1 := congrArg Subtype.val hw
      have h1 : z.1 / a.1 = algebraMap K E (v : K)⁻¹ * w.1 := by
        rw [div_eq_iff ha0]
        have := congrArg (algebraMap K E (v : K)⁻¹ * ·) hw_val
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hvK0, map_one, one_mul] at this
        rw [this]; ring
      rw [h1, hcw, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, mul_assoc]
      congr 1
      have hC : M.ratFuncEmb (algebraMap K (RatFunc K) (v : K)⁻¹) = algebraMap K E (v : K)⁻¹ := by
        rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), M.ratFuncEmb_algebraMap_poly]
        simp
      rw [hC]
    have hcoordsW := (M.mem_W_E_iff_coords hdiv_eq).mp hdiv_W
    have hdiv_R : z.1 / a.1 ∈ R := by
      refine ⟨fun i ↦ ⟨algebraMap K (RatFunc K) (v : K)⁻¹ * (cw i).1, ?_⟩, hdiv_eq⟩
      obtain ⟨p, g, hg, hci⟩ := (cw i).2
      have hgauss_g : polyGaussValuation V (g.map V.subtype) = 1 := by
        refine le_antisymm ((polyGaussValuation_le_one_iff V _).mpr fun k ↦ by
          rw [Polynomial.coeff_map]; exact (g.coeff k).2) ?_
        have hg_bar : g.map (IsLocalRing.residue V) ≠ 0 :=
          fun h0 ↦ hg (by rw [h0, Polynomial.eval_zero])
        have hex : ∃ k, IsLocalRing.residue V (g.coeff k) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hg_bar (by ext k; rw [Polynomial.coeff_map, Polynomial.coeff_zero]; exact hall k)
        obtain ⟨k, hk⟩ := hex
        have hvk : V.valuation ((g.map V.subtype).coeff k) = 1 := by
          rw [Polynomial.coeff_map]
          exact (V.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk)
        rw [← hvk]
        exact le_polyGaussValuation_coeff V (g.map V.subtype) k
      have hp_scaled_le : polyGaussValuation V (Polynomial.C (v : K)⁻¹ * p.map V.subtype) ≤ 1 := by
        have hi := (mem_ratFuncGaussValSubring_iff V _).mp (hcoordsW i)
        rw [hci, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), mul_div_assoc', ← map_mul,
          map_div₀, ratFuncGaussValuation_algebraMap_poly, ratFuncGaussValuation_algebraMap_poly,
          hgauss_g, div_one] at hi
        exact hi
      have hcoeffV : ∀ k, (Polynomial.C (v : K)⁻¹ * p.map V.subtype).coeff k ∈ V :=
        (polyGaussValuation_le_one_iff V _).mp hp_scaled_le
      let qV : V[X] := ∑ k ∈ (Polynomial.C (v : K)⁻¹ * p.map V.subtype).support,
        Polynomial.monomial k ⟨(Polynomial.C (v : K)⁻¹ * p.map V.subtype).coeff k, hcoeffV k⟩
      have hqV_map : qV.map V.subtype = Polynomial.C (v : K)⁻¹ * p.map V.subtype := by
        ext k
        rw [Polynomial.coeff_map]
        change V.subtype ((Polynomial.lcoeff V k) qV) = _
        dsimp only [qV]; rw [map_sum]
        change V.subtype (∑ j ∈ _, (Polynomial.monomial j _).coeff k) = _
        simp only [Polynomial.coeff_monomial]
        by_cases hk : k ∈ (Polynomial.C (v : K)⁻¹ * p.map V.subtype).support
        · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun h ↦ absurd hk h),
            Finsupp.single_eq_same]; rfl
        · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun h ↦ hk (h ▸ hj)],
            map_zero, Polynomial.notMem_support_iff.mp hk]
      refine ⟨qV, g, hg, ?_⟩
      rw [hqV_map, hci, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), map_mul, mul_div_assoc']
      rfl
    exact ⟨⟨z.1 / a.1, hdiv_R⟩, Subtype.ext (by change z.1 = a.1 * (z.1 / a.1); field_simp)⟩
  exact ⟨hfin, module_free_of_finite_of_isTorsionFree_valuationRing (V := V) (M := R ⧸ I)⟩

end LocalOrderAndBaseChange

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
