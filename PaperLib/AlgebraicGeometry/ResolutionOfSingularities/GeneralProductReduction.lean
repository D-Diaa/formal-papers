/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MultiplierIdeal

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.CanonicalDivisor
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Comparison
import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison
import PaperLib.AlgebraicGeometry.MinimalModelProgram.BirationalRoof
import PaperLib.AlgebraicGeometry.MinimalModelProgram.CrepantModification
import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.AffineBertiniSnc
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Hironaka
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.LogDiscrepancyBound
import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
import PaperLib.Meta.Megatheorem
import PaperLib.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Extension
import TauCeti.RingTheory.RingHom.Quotient

/-!
# General-Product Principal Reduction for Multiplier Ideals on Affine Smooth Varieties

Under standard Lean axioms and Hironaka's strong log resolution theorem, this module proves
Lazarsfeld's general-product principal reduction theorem for valuative multiplier ideals on affine
smooth algebraic varieties over a characteristic-zero field `K`: for any nonzero proper ideal
`J : Ideal Γ(X, ⊤)` and any `0 < lam < d` (`d : ℕ`), a general linear combination `h ∈ J ^ d` of
generators of `J ^ d` satisfies
`𝒥(X, (J · 𝒪_X)^α) = 𝒥(X, ((h) · 𝒪_X)^{α / d})` simultaneously for all `0 ≤ α ≤ lam`.

## Main results

- `PaperLib.AlgebraicGeometry.ResolutionOfSingularities.multiplierIdeal_general_product`:
  general-product principal reduction for valuative multiplier ideals on affine smooth varieties
  over a characteristic-zero field `K`.

## References

- R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 49, Springer-Verlag, Berlin, 2004, ISBN `978-3-540-22534-8`,
  DOI `10.1007/978-3-642-18810-7`, Proposition 9.2.28.
- L. Ein, R. Lazarsfeld, K. E. Smith, and D. Varolin, *Jumping coefficients of multiplier ideals*,
  Duke Math. J. **123** (2004), no. 3, 469–506, DOI `10.1215/S0012-7094-04-12333-4`, §1.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SmoothPair
open PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ChartDivisorOrder
open scoped BigOperators nonZeroDivisors

universe u

namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities

noncomputable section

/-! ### 1. Finite Affine Chart Cover and General-Product Element Construction -/

section CoverAndGeneralElement

private lemma mvPolynomial_exists_eval_ne_zero {K : Type u} [Field K] [Infinite K] :
    ∀ {M : ℕ} (G : MvPolynomial (Fin M) K), G ≠ 0 →
      ∃ t : Fin M → K, MvPolynomial.eval t G ≠ 0
  | 0, G, hG => ⟨Fin.elim0, fun h0 ↦ hG (by
      have hC := MvPolynomial.eq_C_of_isEmpty G
      have hev : MvPolynomial.eval Fin.elim0 G = G.coeff 0 := by conv_lhs => rw [hC]; simp
      rw [hev] at h0; rw [hC, h0, map_zero])⟩
  | M + 1, G, hG => by
    let p : Polynomial (MvPolynomial (Fin M) K) := MvPolynomial.finSuccEquiv K M G
    have hp : p ≠ 0 := fun h0 ↦
      hG ((MvPolynomial.finSuccEquiv K M).injective (by simpa [p] using h0))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p.coeff k ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hp (AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext hnone))
    obtain ⟨t', ht'⟩ := mvPolynomial_exists_eval_ne_zero (p.coeff k) hk
    let q : Polynomial K := p.map (MvPolynomial.eval t')
    have hq : q ≠ 0 := fun h0 ↦ ht' (by
      have := congrArg (fun f : Polynomial K ↦ f.coeff k) h0
      simpa [q, Polynomial.coeff_map] using this)
    obtain ⟨a, ha⟩ : ∃ a : K, Polynomial.eval a q ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact hq (Polynomial.funext fun r ↦ by simpa using hnone r)
    refine ⟨Fin.cons a t', ?_⟩
    have hev : ∀ H : MvPolynomial (Fin (M + 1)) K,
        MvPolynomial.eval (Fin.cons a t') H =
          Polynomial.eval a ((MvPolynomial.finSuccEquiv K M H).map (MvPolynomial.eval t')) := by
      intro H; induction H using MvPolynomial.induction_on with
      | C c₀ => simp [MvPolynomial.finSuccEquiv_apply]
      | add H₁ H₂ ih₁ ih₂ =>
        simp only [map_add, Polynomial.map_add, Polynomial.eval_add]; rw [ih₁, ih₂]
      | mul_X H₁ j ih =>
        simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih]; congr 1
        rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X']
        refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp
    exact (hev G).symm ▸ ha

private lemma exists_finset_chart_cover (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over Y (Spec (.of K))] [CompactSpace Y]
    (f : Y ⟶ X) {I : X.IdealSheafData} {B : Y.IdealSheafData}
    (hIf_ec : (I.comap f).IsEffectiveCartier) (hB_nc : B.IsNormalCrossings K) :
    ∃ (s : Finset Y) (U : Y → Y.affineOpens) (a : ∀ y, Γ(Y, (U y).1))
      (_c : ∀ y, AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op (U y).1)).hom)
        (B.ideal (U y))),
      (∀ y, y ∈ (U y).1) ∧ (∀ y : Y, ∃ u ∈ s, y ∈ (U u).1) ∧
      (∀ u, a u ≠ 0 ∧ (I.comap f).ideal (U u) = Ideal.span {a u}) := by
  choose W hyW a_W _ hWa using (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hIf_ec
  have hch : ∀ y : Y, ∃ (U_y : Y.affineOpens) (_ : U_y.1 ≤ (W y).1) (_ : y ∈ U_y.1),
      Nonempty (AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op U_y.1)).hom)
        (B.ideal U_y)) := fun y ↦ by
    obtain ⟨U_y, hUW, hyU, ⟨c_y⟩⟩ := hB_nc.exists_algebraicChart_le (W y).1 (hyW y)
    rw [← Y.baseRingToStructurePresheaf_app_eq_appLE K] at c_y; exact ⟨U_y, hUW, hyU, ⟨c_y⟩⟩
  choose U hUW hyU hc using hch
  let a : ∀ y : Y, Γ(Y, (U y).1) := fun y ↦ (Y.presheaf.map (homOfLE (hUW y)).op).hom (a_W y)
  let c : ∀ y : Y, AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op (U y).1)).hom)
      (B.ideal (U y)) := fun y ↦ Classical.choice (hc y)
  have ha_spec : ∀ y : Y, a y ≠ 0 ∧ (I.comap f).ideal (U y) = Ideal.span {a y} := fun y ↦ by
    have hU : (I.comap f).ideal (U y) = Ideal.span {a y} := by
      have hm := (I.comap f).map_ideal' (homOfLE (hUW y)).op
      rw [← hm, hWa y, Ideal.map_span, Set.image_singleton]
    have : Nonempty (U y).1 := ⟨⟨y, hyU y⟩⟩; exact ⟨hIf_ec.ne_zero_of_ideal_eq_span hU, hU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun y : Y ↦ ((U y).1 : Set Y))
    (fun y ↦ (U y).1.isOpen) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyU y⟩)
  refine ⟨s, U, a, c, hyU, fun y ↦ ?_, ha_spec⟩
  obtain ⟨u, hu, hyu⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y)); exact ⟨u, hu, hyu⟩

private lemma exists_general_product_element (K : Type u) [Field K] [CharZero K]
    {X Y : Scheme.{u}} [IsAffine X] [Scheme.Over X (Spec (.of K))] [IsIntegral X] [IsNoetherian X]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))] {B : Y.IdealSheafData}
    {J : Ideal Γ(X, ⊤)} (hJ_bot : J ≠ ⊥) (hJ_top : J ≠ ⊤) {d : ℕ} (hd1 : 1 ≤ d)
    (s : Finset Y) (U : Y → Y.affineOpens) (a : ∀ y, Γ(Y, (U y).1))
    (c : ∀ y, AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op (U y).1)).hom)
      (B.ideal (U y)))
    (hu_mem : ∀ u, u ∈ (U u).1)
    (ha_spec : ∀ u, a u ≠ 0 ∧ (Scheme.IdealSheafData.ofIdealTop J |>.comap f).ideal (U u) =
      Ideal.span {a u}) :
    ∃ (h : Γ(X, ⊤)) (q : ∀ u ∈ s, Γ(Y, (U u).1)),
      h ≠ 0 ∧ ¬ IsUnit h ∧ h ∈ J ^ d ∧
      (∀ u (hu : u ∈ s), (f.appLE ⊤ (U u).1 le_top).hom h = a u ^ d * q u hu) ∧
      (∀ u (hu : u ∈ s) (P : Ideal Γ(Y, (U u).1)) [P.IsPrime], q u hu ∈ P →
        ∃ k : Fin (c u).n,
          (∀ i : Fin (c u).r, (c u).coord (MvPolynomial.X (Fin.castLE (c u).le i)) ∈ P →
            Fin.castLE (c u).le i ≠ k) ∧
          chartPartialDeriv (c u) k (q u hu) ∉ P) := by
  classical
  let R_X := Γ(X, ⊤)
  have hRX_noeth : IsNoetherianRing R_X :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  have hRX_dom : IsDomain R_X := isDomain_sections_of_isIntegral ⊤ ⟨Classical.arbitrary X, trivial⟩
  let _ : Algebra K R_X := ((X.baseRingToStructurePresheaf K).app (op ⊤)).hom.toAlgebra
  obtain ⟨S_gen, hS_gen⟩ := IsNoetherian.noetherian (J ^ d)
  let M := Fintype.card S_gen; let e_gen : Fin M ≃ S_gen := (Fintype.equivFin S_gen).symm
  let g : Fin M → R_X := fun j ↦ (e_gen j).1
  have hg_span : Ideal.span (Set.range g) = J ^ d := by
    have hrange : Set.range g = (S_gen : Set R_X) := by
      ext x; simp only [Set.mem_range, Finset.mem_coe, g]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e_gen j).2, fun hx ↦ ⟨e_gen.symm ⟨x, hx⟩, by simp⟩⟩
    exact hrange ▸ hS_gen
  have hJd_ne_bot : J ^ d ≠ ⊥ := fun h0 ↦ by
    obtain ⟨⟨x₀, hx₀_mem⟩, hx₀_ne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hJ_bot)
    have hx₀_pow : x₀ ^ d = 0 := by
      rw [← Ideal.mem_bot (R := R_X), ← h0]; exact Ideal.pow_mem_pow hx₀_mem d
    have hpow0 : ∀ k : ℕ, x₀ ^ k = 0 → x₀ = 0 := fun k hk ↦ by
      induction k with
      | zero => exact absurd hk (by simp)
      | succ k ih => exact (mul_eq_zero.mp (by simpa [pow_succ'] using hk)).elim id ih
    exact hx₀_ne (Subtype.ext (hpow0 d hx₀_pow))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin M, g j₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hJd_ne_bot; rw [← hg_span, Ideal.span_eq_bot]; rintro _ ⟨j, rfl⟩; exact hnone j
  let bas := Module.Basis.ofVectorSpace K R_X
  obtain ⟨idx, hidx⟩ : ∃ idx, bas.repr (g j₀) idx ≠ 0 := by
    by_contra h0; push Not at h0; apply hj₀; apply bas.repr.injective; ext i; simp [h0 i]
  let φ : R_X →ₗ[K] K := bas.coord idx
  let G₀ : MvPolynomial (Fin M) K := ∑ j : Fin M, MvPolynomial.C (φ (g j)) * MvPolynomial.X j
  have hG₀_ne : G₀ ≠ 0 := fun h0 ↦ hidx <| by
    have hev := congrArg (MvPolynomial.eval (Pi.single j₀ 1)) h0
    have hev' : φ (g j₀) = 0 := by simpa [G₀, Pi.single_apply, Finset.sum_ite_eq'] using hev
    exact hev'
  have hchart_step : ∀ u : Y, ∃ (q_u : Fin M → Γ(Y, (U u).1)) (G_u : MvPolynomial (Fin M) K),
      G_u ≠ 0 ∧ (∀ j, (f.appLE ⊤ (U u).1 le_top).hom (g j) = a u ^ d * q_u j) ∧
      (∀ t : Fin M → K, MvPolynomial.eval t G_u ≠ 0 →
        let _ : Algebra K Γ(Y, (U u).1) :=
          ((Y.baseRingToStructurePresheaf K).app (op (U u).1)).hom.toAlgebra
        let q_t : Γ(Y, (U u).1) := ∑ j : Fin M, t j • q_u j
        ∀ (P : Ideal Γ(Y, (U u).1)) [P.IsPrime], q_t ∈ P →
          ∃ k : Fin (c u).n,
            (∀ i : Fin (c u).r, (c u).coord (MvPolynomial.X (Fin.castLE (c u).le i)) ∈ P →
              Fin.castLE (c u).le i ≠ k) ∧
            chartPartialDeriv (c u) k q_t ∉ P) := fun u ↦ by
    let φ_u := (f.appLE ⊤ (U u).1 le_top).hom
    have hmap_span : Ideal.span (Set.range fun j ↦ φ_u (g j)) = Ideal.span {a u ^ d} := by
      change Ideal.span (Set.range (φ_u ∘ g)) = Ideal.span {a u ^ d}
      rw [Set.range_comp, ← Ideal.map_span, hg_span, Ideal.map_pow]
      have hJ_map : Ideal.map φ_u J =
          (Scheme.IdealSheafData.ofIdealTop J |>.comap f).ideal (U u) := by
        rw [Scheme.IdealSheafData.ideal_comap_of_le _ f ⟨⊤, isAffineOpen_top X⟩ (U u) le_top,
          ofIdealTop_ideal_top]
      rw [hJ_map, (ha_spec u).2, Ideal.span_singleton_pow]
    have hq_ex : ∀ j : Fin M, ∃ r : Γ(Y, (U u).1), φ_u (g j) = a u ^ d * r :=
      fun j ↦ Ideal.mem_span_singleton.mp (hmap_span ▸ Ideal.subset_span ⟨j, rfl⟩)
    choose q_u hq_u using hq_ex
    have hq_top : Ideal.span (Set.range q_u) = ⊤ := by
      obtain ⟨coeff, hcoeff⟩ := Ideal.mem_span_range_iff_exists_fun.mp
        (hmap_span.symm ▸ Ideal.subset_span rfl)
      have : Nonempty (U u).1 := ⟨⟨u, hu_mem u⟩⟩
      have hdom : IsDomain Γ(Y, (U u).1) := isDomain_sections_of_isIntegral (U u).1 ⟨u, hu_mem u⟩
      have h1 : a u ^ d * 1 = a u ^ d * ∑ j : Fin M, coeff j * q_u j := by
        conv_lhs => rw [mul_one, ← hcoeff]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        change coeff j * φ_u (g j) = a u ^ d * (coeff j * q_u j); rw [hq_u j]; ring
      rw [Ideal.eq_top_iff_one, mul_left_cancel₀ (pow_ne_zero d (ha_spec u).1) h1]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    obtain ⟨G_u, hG_u_ne, hG_u_trans⟩ :=
      exists_nonzero_poly_snc_transverse_of_algebraicChart (c u) q_u hq_top
    exact ⟨q_u, G_u, hG_u_ne, hq_u, hG_u_trans⟩
  choose q_u G_u hG_u_ne hq_u hG_u_trans using hchart_step
  let G : MvPolynomial (Fin M) K := G₀ * ∏ u ∈ s, G_u u
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨t, htG⟩ := mvPolynomial_exists_eval_ne_zero G
    (mul_ne_zero hG₀_ne (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hG_u_ne u))
  let h : R_X := ∑ j : Fin M, t j • g j
  have hh_ne : h ≠ 0 := fun h0 ↦ htG <| by
    have ht0 : MvPolynomial.eval t G₀ = 0 := by
      have hφ_eval : MvPolynomial.eval t G₀ = φ h := by
        simp only [G₀, h, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hφ_eval, h0, map_zero]
    simp [G, ht0]
  have hh_mem : h ∈ J ^ d := Ideal.sum_mem _ fun j _ ↦ by
    rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hg_span ▸ Ideal.subset_span ⟨j, rfl⟩)
  refine ⟨h, fun u _ ↦
    let _ : Algebra K Γ(Y, (U u).1) :=
      ((Y.baseRingToStructurePresheaf K).app (op (U u).1)).hom.toAlgebra
    ∑ j : Fin M, t j • q_u u j, hh_ne,
    fun hu ↦ hJ_top <| Ideal.eq_top_of_isUnit_mem J (Ideal.pow_le_self (by omega) hh_mem) hu,
    hh_mem, ?_, ?_⟩
  · intro u _
    have hsmul : ∀ (a₀ : K) (x₀ : R_X),
        (f.appLE ⊤ (U u).1 le_top).hom (a₀ • x₀) =
        ((Y.baseRingToStructurePresheaf K).app (op (U u).1)).hom a₀ *
          (f.appLE ⊤ (U u).1 le_top).hom x₀ := fun c₀ x₀ ↦ by
      rw [Algebra.smul_def, map_mul]; congr 1
      change (f.appLE ⊤ (U u).1 le_top).hom
        (((X.baseRingToStructurePresheaf K).app (op ⊤)).hom c₀) = _
      have h1 : f.appLE ⊤ (U u).1 le_top =
          f.app ⊤ ≫ Y.presheaf.map (homOfLE (le_top : (U u).1 ≤ f ⁻¹ᵁ ⊤)).op := rfl
      rw [h1, CommRingCat.hom_comp, RingHom.comp_apply,
        Scheme.Modules.app_baseRingToStructurePresheaf K f ⊤ c₀]
      exact (ConcreteCategory.congr_hom ((Y.baseRingToStructurePresheaf K).naturality
        (homOfLE (le_top : (U u).1 ≤ f ⁻¹ᵁ ⊤)).op) c₀).symm
    let _ : Algebra K Γ(Y, (U u).1) :=
      ((Y.baseRingToStructurePresheaf K).app (op (U u).1)).hom.toAlgebra
    rw [map_sum]; simp_rw [hsmul, hq_u u]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((Y.baseRingToStructurePresheaf K).app (op (U u).1)).hom (t j) * (a u ^ d * q_u u j) =
      a u ^ d * (((Y.baseRingToStructurePresheaf K).app (op (U u).1)).hom (t j) * q_u u j)
    ring
  · intro u hu P hP hqt
    have htGu : MvPolynomial.eval t (G_u u) ≠ 0 := fun h0 ↦ htG <| by
      rw [map_mul, map_prod, Finset.prod_eq_zero hu h0, mul_zero]
    exact hG_u_trans u t htGu P hqt

end CoverAndGeneralElement

/-! ### 2. Main Theorem: General-Product Principal Reduction -/

section MainTheorem

private lemma factor_chart_and_relCanonical_at_stalk {K : Type u} [Field K]
    {X Y W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    (f : Y ⟶ X) [IsModification f]
    (p : W ⟶ Y) [IsDominant p]
    {I : X.IdealSheafData} {E B : Y.IdealSheafData}
    (hE_supp : (E.support : Set Y) = f.exceptionalLocus)
    (hB_def : B = (I.comap f * E).radical) (hIf_ec : (I.comap f).IsEffectiveCartier)
    {K_X : SchemeWeilDivisor X}
    (hRC_X : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    {K_Y : SchemeWeilDivisor Y}
    (_hcomp_f : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X K_Y)
    (C_rel : Scheme.CartierDivisor Y) (hCrel_eff : C_rel.IsEffective)
    (hCrel_exc : ∀ e : CodimensionOnePoint Y, e.1 ∉ f.exceptionalLocus →
      WeilDivisor.coeff C_rel.toWeilDivisor e = 0)
    (hCrel_disc : ∀ e : CodimensionOnePoint Y,
      1 + (WeilDivisor.coeff C_rel.toWeilDivisor e : ℝ) =
        SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y e)
    (w : CodimensionOnePoint W) (Uu : Y.affineOpens) (hwu : p w.1 ∈ Uu.1) [Nonempty Uu.1]
    (au : Γ(Y, Uu.1)) (_hau0 : au ≠ 0) (hIu : (I.comap f).ideal Uu = Ideal.span {au})
    (cu : AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op Uu.1)).hom) (B.ideal Uu)) :
    let R := Γ(Y, Uu.1)
    let P : Ideal R := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
    let ι_P : R →+* Y.presheaf.stalk (p w.1) := (Y.presheaf.germ Uu.1 (p w.1) hwu).hom
    let x : Fin cu.r → R := fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i))
    let Λ : Finset (Fin cu.r) :=
      @Finset.filter _ (fun i ↦ x i ∈ P) (Classical.decPred _) Finset.univ
    ∃ (e_i : ∀ i ∈ Λ, CodimensionOnePoint Y) (r_raw : Fin cu.r → ℕ)
      (u_a : (Y.presheaf.stalk (p w.1))ˣ) (_d_rel : Fin cu.r → ℕ) (A_i : Fin cu.r → ℝ),
      (∀ i ∈ Λ, Prime (ι_P (x i))) ∧
      (∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → ¬ Associated (ι_P (x i)) (ι_P (x j))) ∧
      (∀ i : Fin cu.r, x i ≠ 0) ∧
      (∀ i : Fin cu.r, (p.stalkMap w.1).hom (ι_P (x i)) ≠ 0) ∧
      (∀ i (hi : i ∈ Λ), ∃ heU : (e_i i hi).1 ∈ Uu.1, (e_i i hi).1 ⤳ p w.1 ∧
        (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩).asIdeal = (Ideal.span {ι_P (x i)}).comap ι_P) ∧
      ι_P au = (u_a : _) * ∏ i ∈ Λ, ι_P (x i) ^ r_raw i ∧
      (∀ i (hi : i ∈ Λ), I.comap f ≤ Y.primeDivisorIdeal (e_i i hi) ^ r_raw i) ∧
      (∀ i (hi : i ∈ Λ),
        A_i i = SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y (e_i i hi)) ∧
      ((WeilDivisor.coeff (Scheme.CartierDivisor.pullback p C_rel).toWeilDivisor w : ℤ) : ℝ) =
        ∑ i ∈ Λ, (A_i i - 1) *
          (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ) := by
  classical
  let _ : IsRegular Y := Scheme.IsSmoothVarietyOver.isRegular (K := K)
  let R := Γ(Y, Uu.1)
  have : Nonempty Uu.1 := ⟨⟨p w.1, hwu⟩⟩
  have hR_dom : IsDomain R := isDomain_sections_of_isIntegral Uu.1 ⟨p w.1, hwu⟩
  let P : Ideal R := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
  let RP := Y.presheaf.stalk (p w.1); let ι_P : R →+* RP := (Y.presheaf.germ Uu.1 (p w.1) hwu).hom
  let _ : Algebra R RP := ι_P.toAlgebra
  have hlocP : IsLocalization.AtPrime RP P := Uu.2.isLocalization_stalk ⟨p w.1, hwu⟩
  let eAlgP : Localization.AtPrime P ≃ₐ[R] RP := IsLocalization.algEquiv P.primeCompl _ RP
  have heAlgP : ∀ r : R, eAlgP (algebraMap R (Localization.AtPrime P) r) = ι_P r := eAlgP.commutes
  have hRP_dom : IsDomain RP := by
    have : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
    exact Function.Injective.isDomain eAlgP.symm.toRingEquiv.toRingHom eAlgP.symm.injective
  have hRP_ufd : UniqueFactorizationMonoid RP :=
    IsRegular.uniqueFactorizationMonoid_stalk_of_isRegular Y (p w.1)
  let x : Fin cu.r → R := fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i))
  let Λ : Finset (Fin cu.r) := Finset.univ.filter (fun i ↦ x i ∈ P)
  have hx_prime_or_unit : ∀ i : Fin cu.r, IsUnit (ι_P (x i)) ∨ Prime (ι_P (x i)) := fun i ↦ by
    by_cases hi : x i ∈ P
    · right; rw [← heAlgP (x i)]
      exact (MulEquiv.prime_iff eAlgP.toRingEquiv.toMulEquiv).mpr
        (prime_algebraMap_coord_atPrime cu (Fin.castLE cu.le i) P hi)
    · left; rw [← heAlgP (x i)]
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ P (x i)).mpr hi).map
        eAlgP.toRingHom.toMonoidHom
  have hx_prime_Λ : ∀ i ∈ Λ, Prime (ι_P (x i)) := fun i hi ↦ by
    rw [← heAlgP (x i)]
    exact (MulEquiv.prime_iff eAlgP.toRingEquiv.toMulEquiv).mpr
      (prime_algebraMap_coord_atPrime cu (Fin.castLE cu.le i) P (Finset.mem_filter.mp hi).2)
  have hx_na_Λ : ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j → ¬ Associated (ι_P (x i)) (ι_P (x j)) :=
    fun i hi j hj hij ⟨r, hr⟩ ↦ not_associated_coord_X_of_ne cu P
      (fun h ↦ hij (Fin.castLE_injective cu.le h))
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      ⟨Units.map eAlgP.symm.toRingHom.toMonoidHom r, eAlgP.injective (by
        rw [map_mul, heAlgP, heAlgP]
        have hsym : eAlgP ((Units.map eAlgP.symm.toRingHom.toMonoidHom r :
            (Localization.AtPrime P)ˣ) : Localization.AtPrime P) = (r : RP) := by
          erw [eAlgP.apply_symm_apply]
        rw [hsym]; exact hr)⟩
  have hx_ne0 : ∀ i : Fin cu.r, x i ≠ 0 := fun i h0 ↦ by
    have hnzd := coord_X_mem_nonZeroDivisors cu (Fin.castLE cu.le i)
    change x i ∈ nonZeroDivisors R at hnzd; rw [h0] at hnzd
    exact one_ne_zero (mem_nonZeroDivisors_iff_left.mp hnzd 1 (zero_mul 1))
  have hW_ff_x : ∀ i : Fin cu.r,
      algebraMap (W.presheaf.stalk w.1) W.functionField ((p.stalkMap w.1).hom (ι_P (x i))) =
        p.functionFieldMap (Y.germToFunctionField Uu.1 (x i)) := fun i ↦ by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hgm : (p.stalkMap w.1).hom (ι_P (x i)) =
        (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom (x i)) :=
      ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) (x i)
    rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
    exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) (x i)).symm
  have hx_W_ne0 : ∀ i : Fin cu.r, (p.stalkMap w.1).hom (ι_P (x i)) ≠ 0 := fun i h0 ↦
    hx_ne0 i (Y.germToFunctionField_injective Uu.1 (p.functionFieldMap.hom.injective (by
      rw [← hW_ff_x i, h0, map_zero, map_zero, map_zero])))
  have he_data : ∀ i ∈ Λ, ∃ (e : CodimensionOnePoint Y) (heU : e.1 ∈ Uu.1), e.1 ⤳ p w.1 ∧
      (Uu.2.primeIdealOf ⟨e.1, heU⟩).asIdeal = (Ideal.span {ι_P (x i)}).comap ι_P ∧
      Y.ord (Y.germToFunctionField Uu.1 (x i)) e.1 = 1 ∧
      ∀ j : Fin cu.r, j ≠ i → Y.ord (Y.germToFunctionField Uu.1 (x j)) e.1 = 0 :=
    fun i hi ↦ exists_codimOne_of_chart_coord Uu hwu cu i (Finset.mem_filter.mp hi).2
  let e_i : ∀ i ∈ Λ, CodimensionOnePoint Y := fun i hi ↦ (he_data i hi).choose
  have he_spec : ∀ i (hi : i ∈ Λ), ∃ heU : (e_i i hi).1 ∈ Uu.1, (e_i i hi).1 ⤳ p w.1 ∧
      (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩).asIdeal = (Ideal.span {ι_P (x i)}).comap ι_P ∧
      Y.ord (Y.germToFunctionField Uu.1 (x i)) (e_i i hi).1 = 1 ∧
      ∀ j : Fin cu.r, j ≠ i → Y.ord (Y.germToFunctionField Uu.1 (x j)) (e_i i hi).1 = 0 :=
    fun i hi ↦ (he_data i hi).choose_spec
  have hprod_mem_B : ∏ i : Fin cu.r, x i ∈ B.ideal Uu :=
    (SetLike.ext_iff.mp cu.ideal_eq (∏ i : Fin cu.r, x i)).mpr
      (by rw [map_prod]; exact Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨N_a, ha_dvdN⟩ : ∃ N : ℕ, ι_P au ∣ (∏ i : Fin cu.r, ι_P (x i)) ^ N := by
    have hB_le : B.ideal Uu ≤ (Ideal.span {au}).radical := by
      rw [hB_def, Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_mul,
        Pi.mul_apply, hIu]
      exact Ideal.radical_mono Ideal.mul_le_left
    obtain ⟨N, hN⟩ := hB_le hprod_mem_B; obtain ⟨qN, hqN⟩ := Ideal.mem_span_singleton.mp hN
    exact ⟨N, ⟨ι_P qN, by rw [← map_prod, ← map_pow, hqN, map_mul]⟩⟩
  obtain ⟨r_raw, u_a_raw, hu_a_raw⟩ := exists_associated_prod_pow_of_dvd_prod_pow
    (fun i ↦ ι_P (x i)) Finset.univ (fun i _ ↦ hx_prime_or_unit i) N_a (ι_P au) ha_dvdN
  have hunit_compl : IsUnit (∏ i ∈ Finset.univ \ Λ, ι_P (x i) ^ r_raw i) := by
    rw [isUnit_iff_dvd_one, ← Finset.prod_const_one (s := Finset.univ \ Λ)]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_
    have hi_notP : x i ∉ P := fun hm ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩)
    exact (((IsLocalization.AtPrime.isUnit_to_map_iff RP P (x i)).mpr hi_notP).pow (r_raw i)).dvd
  let u_a : RPˣ := u_a_raw⁻¹ * hunit_compl.unit
  have ha_eq : ι_P au = (u_a : RP) * ∏ i ∈ Λ, ι_P (x i) ^ r_raw i := by
    have hsplit : (∏ i : Fin cu.r, ι_P (x i) ^ r_raw i) =
        (∏ i ∈ Λ, ι_P (x i) ^ r_raw i) * ∏ i ∈ Finset.univ \ Λ, ι_P (x i) ^ r_raw i := by
      rw [← Finset.prod_sdiff (Finset.subset_univ Λ), mul_comm]
    have hmul_inv : ι_P au = (↑u_a_raw⁻¹ : RP) * ∏ i : Fin cu.r, ι_P (x i) ^ r_raw i := by
      rw [← hu_a_raw, mul_left_comm, Units.inv_mul, mul_one]
    rw [hmul_inv, hsplit]; simp only [u_a, Units.val_mul, IsUnit.unit_spec]; ring
  have hI_le_ei : ∀ i (hi : i ∈ Λ), I.comap f ≤ Y.primeDivisorIdeal (e_i i hi) ^ r_raw i :=
    fun i hi ↦ by
    obtain ⟨heU, hsp, _, hord_self, hord_ne⟩ := he_spec i hi
    rw [isEffectiveCartier_le_primeDivisorIdeal_pow_iff hIf_ec (e_i i hi) (r_raw i)]
    have hres := hIf_ec.toCartierDivisor_restrict_of_ideal_eq_span Uu hIu
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ (e_i i hi) heU _ hres.symm]
    simp only [Units.val_mk0, ← Y.algebraMap_germ_eq_germToFunctionField heU au,
      show (Y.presheaf.germ Uu.1 (e_i i hi).1 heU).hom au =
        (Y.presheaf.stalkSpecializes hsp).hom (ι_P au) from
        (ConcreteCategory.congr_hom (Y.presheaf.germ_stalkSpecializes hwu hsp) au).symm]
    exact (ord_Y_prod_pow_at_coord Uu hwu Λ x hx_ne0 (ι_P au) u_a r_raw ha_eq hi (e_i i hi)
      heU hsp hord_self hord_ne).ge
  -- Factor local equation of `C_rel` at `p w.1`
  let hI_rel := hCrel_eff.isEffectiveCartier_idealSheaf; let I_rel := hCrel_eff.idealSheaf
  obtain ⟨W_rel, hwW_rel, b_Wrel, _, hWb_rel⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp hI_rel (p w.1)
  obtain ⟨_, ⟨V_rel_raw, hV_rel_aff, rfl⟩, hwV, hV_le⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show p w.1 ∈ (Uu.1 ⊓ W_rel.1 : Set Y) from
      ⟨hwu, hwW_rel⟩) (Uu.1 ⊓ W_rel.1).isOpen
  let V_rel : Y.affineOpens := ⟨V_rel_raw, hV_rel_aff⟩
  have hVU : V_rel.1 ≤ Uu.1 := hV_le.trans inf_le_left; have : Nonempty V_rel.1 := ⟨⟨p w.1, hwV⟩⟩
  let b_V : Γ(Y, V_rel.1) := (Y.presheaf.map (homOfLE (hV_le.trans inf_le_right)).op).hom b_Wrel
  have hVb : I_rel.ideal V_rel = Ideal.span {b_V} := by
    have hm := I_rel.map_ideal' (U := V_rel) (V := W_rel) (homOfLE (hV_le.trans inf_le_right)).op
    rw [← hm, hWb_rel, Ideal.map_span, Set.image_singleton]
  have hbV_ne0 : b_V ≠ 0 := hI_rel.ne_zero_of_ideal_eq_span hVb
  let ι_VP : Γ(Y, V_rel.1) →+* RP := (Y.presheaf.germ V_rel.1 (p w.1) hwV).hom
  let b_rel : RP := ι_VP b_V
  have hfac_rel : ∀ q₀ : RP, Prime q₀ → q₀ ∣ b_rel → ∃ i ∈ Λ, Associated q₀ (ι_P (x i)) := by
    intro q₀ hq₀ hqdvd
    obtain ⟨e, heV, _, hprime_eV⟩ := exists_codimOne_of_prime_stalk V_rel hwV hq₀
    have heU : e.1 ∈ Uu.1 := hVU heV
    have hord_pos : 1 ≤ WeilDivisor.coeff C_rel.toWeilDivisor e := by
      have hres := hI_rel.toCartierDivisor_restrict_of_ideal_eq_span V_rel hVb
      rw [Scheme.IdealSheafData.toCartierDivisor_isEffectiveCartier_idealSheaf hCrel_eff] at hres
      rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ e heV _ hres.symm]
      simp only [Units.val_mk0, ← Y.algebraMap_germ_eq_germToFunctionField heV b_V]
      have hb_e_ne0 : (Y.presheaf.germ V_rel.1 e.1 heV).hom b_V ≠ 0 :=
        (map_ne_zero_iff _ (germ_injective_of_isIntegral Y e.1 heV)).mpr hbV_ne0
      rw [ord_algebraMap_stalk_eq_addVal e hb_e_ne0]
      have hbV_mem : b_V ∈ (V_rel.2.primeIdealOf ⟨e.1, heV⟩).asIdeal := by
        rw [hprime_eV, Ideal.mem_comap, Ideal.mem_span_singleton]; exact hqdvd
      have hmem_max := mem_maximalIdeal_stalk_of_mem_prime V_rel heV hbV_mem
      have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme e
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk e.1)
      obtain ⟨k, u_e, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_e_ne0 hϖ
      have hk0 : k ≠ 0 := fun h0 ↦ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem_max
          (by rw [hk, h0, pow_zero, mul_one]; exact u_e.isUnit))
      rw [IsDiscreteValuationRing.addVal_def _ u_e hϖ k hk, ENat.toNat_natCast]; omega
    have he_E : e.1 ∈ (E.support : Set Y) := by
      rw [hE_supp, f.mem_exceptionalLocus_iff]
      intro hnot; have := hCrel_exc e (by rw [f.mem_exceptionalLocus_iff]; exact not_not.mpr hnot)
      omega
    have hE_le : E.ideal Uu ≤ (Uu.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := fun f_sec hf_sec ↦ by
      have hzl := (Scheme.IdealSheafData.mem_support_iff.mp he_E) Uu
      have hnot_bo := (Scheme.mem_zeroLocus_iff Y _ _).mp hzl f_sec hf_sec
      by_contra hnot_mem
      exact hnot_bo ((Scheme.mem_basicOpen Y f_sec e.1 heU).mpr
        (isUnit_germ_of_notMem_prime Uu heU hnot_mem))
    have hprod_mem_e : ∏ j : Fin cu.r, x j ∈ (Uu.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := by
      have hB_le : B.ideal Uu ≤ (Uu.2.primeIdealOf ⟨e.1, heU⟩).asIdeal := by
        rw [hB_def, Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_mul,
          Pi.mul_apply, ← (Uu.2.primeIdealOf ⟨e.1, heU⟩).isPrime.radical]
        exact Ideal.radical_mono (Ideal.mul_le_right.trans hE_le)
      exact hB_le hprod_mem_B
    have hprod_dvd : q₀ ∣ ∏ j : Fin cu.r, ι_P (x j) := by
      rw [← map_prod]
      have hres_mem : (Y.presheaf.map (homOfLE hVU).op).hom (∏ j : Fin cu.r, x j) ∈
          (V_rel.2.primeIdealOf ⟨e.1, heV⟩).asIdeal := by
        let _ : Algebra Γ(Y, V_rel.1) (Y.presheaf.stalk e.1) :=
          (Y.presheaf.germ V_rel.1 e.1 heV).hom.toAlgebra
        have := V_rel.2.isLocalization_stalk ⟨e.1, heV⟩
        let eAlgEV := IsLocalization.algEquiv (V_rel.2.primeIdealOf ⟨e.1, heV⟩).asIdeal.primeCompl
          (Localization.AtPrime (V_rel.2.primeIdealOf ⟨e.1, heV⟩).asIdeal) (Y.presheaf.stalk e.1)
        have heAlgEV : ∀ r, eAlgEV (algebraMap _ _ r) = (Y.presheaf.germ V_rel.1 e.1 heV).hom r :=
          eAlgEV.commutes
        have h1 : (Y.presheaf.germ V_rel.1 e.1 heV).hom
            ((Y.presheaf.map (homOfLE hVU).op).hom (∏ j : Fin cu.r, x j)) ∈
            maximalIdeal (Y.presheaf.stalk e.1) := by
          rw [Y.presheaf.germ_res_apply (homOfLE hVU) e.1 heV _]
          exact mem_maximalIdeal_stalk_of_mem_prime Uu heU hprod_mem_e
        rw [← heAlgEV, IsLocalRing.mem_maximalIdeal] at h1
        by_contra hnot
        exact h1 (((IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).mpr hnot).map
          eAlgEV.toRingHom.toMonoidHom)
      rw [hprime_eV, Ideal.mem_comap, Ideal.mem_span_singleton] at hres_mem
      rwa [show ι_VP ((Y.presheaf.map (homOfLE hVU).op).hom (∏ j : Fin cu.r, x j)) =
        ι_P (∏ j : Fin cu.r, x j) from Y.presheaf.germ_res_apply (homOfLE hVU) (p w.1) hwV _]
          at hres_mem
    obtain ⟨j, _, hq₀_dvd_j⟩ := (prime_dvd_finset_prod_iff hq₀ Finset.univ _).mp hprod_dvd
    rcases hx_prime_or_unit j with hu | hpj
    · exact (hq₀.not_isUnit (isUnit_of_dvd_unit hq₀_dvd_j hu)).elim
    · have hj_Λ : j ∈ Λ := by
        by_contra hnot
        have hi_notP : x j ∉ P := fun hm ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm⟩)
        exact hpj.not_isUnit (by
          rw [← heAlgP]
          exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ P (x j)).mpr hi_notP).map
            eAlgP.toRingHom.toMonoidHom)
      exact ⟨j, hj_Λ, hq₀.associated_of_dvd hpj hq₀_dvd_j⟩
  obtain ⟨d_rel, u_rel, hb_rel_eq⟩ := exists_prod_pow_associated_of_ufd (fun i ↦ ι_P (x i)) Λ
    hx_prime_Λ ((map_ne_zero_iff ι_VP (germ_injective_of_isIntegral Y (p w.1) hwV)).mpr hbV_ne0)
    hfac_rel
  let A_i : Fin cu.r → ℝ := fun i ↦
    if hi : i ∈ Λ then SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y (e_i i hi) else 1
  have hAi_eq : ∀ i (hi : i ∈ Λ),
      A_i i = SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y (e_i i hi) :=
    fun i hi ↦ by simp only [A_i, hi, ↓reduceDIte]
  have hd_rel_eq : ∀ i (hi : i ∈ Λ), (d_rel i : ℝ) = A_i i - 1 := fun i hi ↦ by
    obtain ⟨heU, hsp, _, hord_self, hord_ne⟩ := he_spec i hi
    have heV : (e_i i hi).1 ∈ V_rel.1 := hsp.mem_open V_rel.1.isOpen hwV
    have hres := hI_rel.toCartierDivisor_restrict_of_ideal_eq_span V_rel hVb
    rw [Scheme.IdealSheafData.toCartierDivisor_isEffectiveCartier_idealSheaf hCrel_eff] at hres
    have hcoeff : WeilDivisor.coeff C_rel.toWeilDivisor (e_i i hi) = (d_rel i : ℤ) := by
      rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ (e_i i hi) heV _ hres.symm]
      simp only [Units.val_mk0, ← Y.algebraMap_germ_eq_germToFunctionField heV b_V,
        show (Y.presheaf.germ V_rel.1 (e_i i hi).1 heV).hom b_V =
          (Y.presheaf.stalkSpecializes hsp).hom b_rel from
          (ConcreteCategory.congr_hom (Y.presheaf.germ_stalkSpecializes hwV hsp) b_V).symm]
      exact ord_Y_prod_pow_at_coord Uu hwu Λ x hx_ne0 b_rel u_rel d_rel hb_rel_eq hi (e_i i hi)
        heU hsp hord_self hord_ne
    have hcoeffR : (WeilDivisor.coeff C_rel.toWeilDivisor (e_i i hi) : ℝ) = (d_rel i : ℝ) := by
      exact_mod_cast hcoeff
    rw [hAi_eq i hi]; linarith [hCrel_disc (e_i i hi), hcoeffR]
  have hord_W_stalk : ∀ i ∈ Λ,
      W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 =
        ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
          ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ) := fun i _ ↦ by
    rw [← hW_ff_x i]; exact ord_algebraMap_stalk_eq_addVal w (hx_W_ne0 i)
  refine ⟨e_i, r_raw, u_a, d_rel, A_i, hx_prime_Λ, hx_na_Λ, hx_ne0, hx_W_ne0,
    fun i hi ↦ ⟨(he_spec i hi).1, (he_spec i hi).2.1, (he_spec i hi).2.2.1⟩, ha_eq, hI_le_ei,
    hAi_eq, ?_⟩
  have hres := hI_rel.toCartierDivisor_restrict_of_ideal_eq_span V_rel hVb
  rw [Scheme.IdealSheafData.toCartierDivisor_isEffectiveCartier_idealSheaf hCrel_eff] at hres
  have hwV_pre : w.1 ∈ p ⁻¹ᵁ V_rel.1 := hwV; have : Nonempty (p ⁻¹ᵁ V_rel.1) := ⟨⟨w.1, hwV_pre⟩⟩
  rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ w hwV_pre _
    (Scheme.CartierDivisor.pullback_restrict_rationalUnitClass p hres.symm)]
  simp only [Units.coe_map, Units.val_mk0]
  have hff_b : algebraMap (W.presheaf.stalk w.1) W.functionField ((p.stalkMap w.1).hom b_rel) =
      p.functionFieldMap (Y.germToFunctionField V_rel.1 b_V) := by
    have hgm : (p.stalkMap w.1).hom b_rel =
        (W.presheaf.germ (p ⁻¹ᵁ V_rel.1) w.1 hwV_pre).hom ((p.app V_rel.1).hom b_V) :=
      ConcreteCategory.congr_hom (p.germ_stalkMap V_rel.1 w.1 hwV_pre) b_V
    rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwV_pre]
    exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap V_rel.1) b_V).symm
  have hpb_b_ne : (p.stalkMap w.1).hom b_rel ≠ 0 := fun h0 ↦ hbV_ne0
    (Y.germToFunctionField_injective V_rel.1 ((p.functionFieldMap.hom.injective (by
      rw [← hff_b, h0, map_zero, map_zero])).trans
      (map_zero (Y.germToFunctionField V_rel.1).hom).symm))
  have hord_b : W.ord (p.functionFieldMap (Y.germToFunctionField V_rel.1 b_V)) w.1 =
      ∑ i ∈ Λ, (d_rel i : ℤ) *
        W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 := by
    rw [← hff_b, ord_algebraMap_stalk_eq_addVal w hpb_b_ne,
      ord_stalk_prod_pow w (p.stalkMap w.1).hom Λ b_rel u_rel (fun i ↦ ι_P (x i))
        d_rel hb_rel_eq (fun i _ ↦ hx_W_ne0 i)]
    exact Finset.sum_congr rfl fun i hi ↦ congrArg ((d_rel i : ℤ) * ·) (hord_W_stalk i hi).symm
  change ((W.ord ((p.functionFieldMap) (Y.germToFunctionField V_rel.1 b_V)) w.1 : ℤ) : ℝ) = _
  rw [hord_b]; push_cast
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (· * _) (hd_rel_eq i hi)

private lemma snc_etale_transverse_ord_bound {K : Type u} [Field K] [PerfectField K]
    {Y W : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] [Scheme.IsSmoothVarietyOver K (X := Y)]
    [Scheme.Over W (Spec (.of K))] [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    [LocallyOfFiniteType (W ↘ Spec (.of K))]
    (p : W ⟶ Y) [Scheme.Hom.IsOver p (Spec (.of K))] [IsModification p]
    {K_Y : SchemeWeilDivisor Y}
    (hRC_Y : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Y + 0))
    {K_W : SchemeWeilDivisor W}
    (hcomp_p : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K p K_Y K_W)
    (w : CodimensionOnePoint W) (Uu : Y.affineOpens) (hwu : p w.1 ∈ Uu.1) [Nonempty Uu.1]
    {B_Uu : Ideal Γ(Y, Uu.1)}
    (cu : AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op Uu.1)).hom) B_Uu)
    (q_t : Γ(Y, Uu.1)) (hqt_ne0 : q_t ≠ 0)
    (hx_ne0 : ∀ i : Fin cu.r, cu.coord (MvPolynomial.X (Fin.castLE cu.le i)) ≠ 0)
    (hq_trans : ∀ (P : Ideal Γ(Y, Uu.1)) [P.IsPrime], q_t ∈ P →
      ∃ k : Fin cu.n,
        (∀ i : Fin cu.r, cu.coord (MvPolynomial.X (Fin.castLE cu.le i)) ∈ P →
          Fin.castLE cu.le i ≠ k) ∧
        chartPartialDeriv cu k q_t ∉ P) :
    let P : Ideal Γ(Y, Uu.1) := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
    let Λ : Finset (Fin cu.r) :=
      @Finset.filter _ (fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i)) ∈ P)
        (Classical.decPred _) Finset.univ
    (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 q_t)) w.1 : ℝ) +
      ∑ i ∈ Λ, (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1
        (cu.coord (MvPolynomial.X (Fin.castLE cu.le i))))) w.1 : ℝ) ≤
      SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w := by
  classical
  let R := Γ(Y, Uu.1); let P : Ideal R := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
  let Λ : Finset (Fin cu.r) :=
    @Finset.filter _ (fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i)) ∈ P)
      (Classical.decPred _) Finset.univ
  let S_Λ : Finset (Fin cu.n) := Λ.image (Fin.castLE cu.le)
  let g_ord : Fin cu.n → ℝ := fun k ↦
    (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (cu.coord (MvPolynomial.X k)))) w.1 : ℝ)
  have hsum_Λ : ∑ i ∈ Λ, g_ord (Fin.castLE cu.le i) = ∑ k ∈ S_Λ, g_ord k :=
    (Finset.sum_image (f := g_ord) fun i _ j _ hij ↦ Fin.castLE_injective cu.le hij).symm
  let _ : Algebra K R := ((Y.baseRingToStructurePresheaf K).app (op Uu.1)).hom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin cu.n) K) R := cu.coord.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin cu.n) K) R :=
    IsScalarTower.of_algebraMap_eq fun a₀ ↦ (cu.coord_C a₀).symm
  let _ : Algebra.Etale (MvPolynomial (Fin cu.n) K) R := cu.etale
  have : Algebra.FormallyEtale (MvPolynomial (Fin cu.n) K) R := inferInstance
  let δ : Fin cu.n → Derivation K R R := fun j ↦
    ((Algebra.linearMap (MvPolynomial (Fin cu.n) K) R).compDer
      (MvPolynomial.pderiv j)).extendOfFormallyEtale R
  have hδ_X : ∀ j i : Fin cu.n, δ j (cu.coord (MvPolynomial.X i)) = if i = j then 1 else 0 := by
    intro j i
    change ((Algebra.linearMap (MvPolynomial (Fin cu.n) K) R).compDer
      (MvPolynomial.pderiv j)).extendOfFormallyEtale R
        (algebraMap (MvPolynomial (Fin cu.n) K) R (MvPolynomial.X i)) = _
    rw [Derivation.extendOfFormallyEtale_algebraMap]
    change cu.coord (MvPolynomial.pderiv j (MvPolynomial.X i)) = _
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, MvPolynomial.pderiv_X_of_ne hij]
  have hδ_eq : ∀ j : Fin cu.n, δ j = chartPartialDeriv cu j := fun j ↦ by
    apply Derivation.eq_of_formallyUnramified (S := MvPolynomial (Fin cu.n) K)
    intro p₀; induction p₀ using MvPolynomial.induction_on with
    | C a₀ =>
      have hc : algebraMap (MvPolynomial (Fin cu.n) K) R (MvPolynomial.C a₀) = algebraMap K R a₀ :=
        cu.coord_C a₀
      rw [hc, (δ j).map_algebraMap, (chartPartialDeriv cu j).map_algebraMap]
    | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
    | mul_X p₁ i hp₁ =>
      rw [map_mul, (δ j).leibniz, (chartPartialDeriv cu j).leibniz, hp₁]; congr 1; congr 1
      change δ j (cu.coord (MvPolynomial.X i)) =
        chartPartialDeriv cu j (cu.coord (MvPolynomial.X i))
      rw [hδ_X, chartPartialDeriv_apply_X]
  by_cases hqP : q_t ∈ P
  · obtain ⟨k₀, hk₀_disj, hk₀_deriv⟩ := hq_trans P hqP
    have hk₀_not_S : k₀ ∉ S_Λ := fun hmem ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      exact hk₀_disj i (Finset.mem_filter.mp hi).2 rfl
    let y_fn : Fin cu.n → R := fun k ↦ if k = k₀ then q_t else cu.coord (MvPolynomial.X k)
    have hjac : (Matrix.of fun i j : Fin cu.n ↦ δ j (y_fn i)).det ∉ P := by
      have hmat : Matrix.of (fun i j : Fin cu.n ↦ δ j (y_fn i)) =
          Matrix.updateRow (1 : Matrix (Fin cu.n) (Fin cu.n) R) k₀ (fun j ↦ δ j q_t) := by
        ext i j; simp only [Matrix.of_apply, y_fn]
        by_cases hik : i = k₀
        · subst hik; simp [Matrix.updateRow_self]
        · simp only [hik, ↓reduceIte, Matrix.updateRow_ne hik, Matrix.one_apply, hδ_X]
      rw [hmat, det_updateRow_one, hδ_eq k₀]; exact hk₀_deriv
    have hyS : ∀ k ∈ insert k₀ S_Λ, Y.germToFunctionField Uu.1 (y_fn k) ≠ 0 := fun k hk h0 ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hkS
      · exact hqt_ne0 (Y.germToFunctionField_injective Uu.1
          (by simpa [y_fn] using h0.trans (map_zero (Y.germToFunctionField Uu.1).hom).symm))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkS
        have hne : Fin.castLE cu.le i ≠ k₀ := fun heq ↦ hk₀_not_S (heq ▸ hkS)
        exact hx_ne0 i (Y.germToFunctionField_injective Uu.1
          (by simpa [y_fn, hne] using h0.trans (map_zero (Y.germToFunctionField Uu.1).hom).symm))
    have hbound := sum_ord_le_logDiscrepancy_of_etale_chart p hcomp_p hRC_Y w Uu hwu cu.coord
      (fun a₀ ↦ cu.coord_C a₀) cu.etale y_fn hjac (insert k₀ S_Λ) hyS
    dsimp only at hbound; rw [Finset.sum_insert hk₀_not_S] at hbound
    have hcongr_sum : ∑ k ∈ S_Λ, (W.ord (p.functionFieldMap
        (Y.germToFunctionField Uu.1 (y_fn k))) w.1 : ℝ) = ∑ k ∈ S_Λ, g_ord k :=
      Finset.sum_congr rfl fun k hkS ↦ by
        have hne : k ≠ k₀ := fun heq ↦ hk₀_not_S (heq ▸ hkS); simp [y_fn, g_ord, hne]
    dsimp only; rw [hsum_Λ, ← hcongr_sum]; simpa [y_fn] using hbound
  · have hvq0 : (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 q_t)) w.1 : ℝ) = 0 := by
      have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
      have hunit_q := isUnit_germ_of_notMem_prime Uu hwu hqP
      have hgm : (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom q_t) =
          (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom q_t) :=
        ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) q_t
      have hff_q : algebraMap (W.presheaf.stalk w.1) W.functionField
          ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom q_t)) =
          p.functionFieldMap (Y.germToFunctionField Uu.1 q_t) := by
        rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
        exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) q_t).symm
      have h0 : W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 q_t)) w.1 = 0 := by
        rw [← hff_q]
        exact Scheme.ord_algebraMap_eq_zero_of_isUnit
          (hunit_q.map (p.stalkMap w.1).hom.toMonoidHom)
      simp [h0]
    dsimp only; rw [hvq0, zero_add, show ∑ i ∈ Λ, (W.ord (p.functionFieldMap
      (Y.germToFunctionField Uu.1 (cu.coord (MvPolynomial.X (Fin.castLE cu.le i))))) w.1 : ℝ) =
      ∑ k ∈ S_Λ, g_ord k from hsum_Λ]
    let y_fn : Fin cu.n → R := fun k ↦ cu.coord (MvPolynomial.X k)
    have hjac : (Matrix.of fun i j : Fin cu.n ↦ δ j (y_fn i)).det ∉ P := by
      have hmat : Matrix.of (fun i j : Fin cu.n ↦ δ j (y_fn i)) = 1 := by
        ext i j; simp only [Matrix.of_apply, y_fn, Matrix.one_apply, hδ_X]
      rw [hmat, Matrix.det_one]
      exact (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).isPrime.one_notMem
    exact sum_ord_le_logDiscrepancy_of_etale_chart p hcomp_p hRC_Y w Uu hwu cu.coord
      (fun a₀ ↦ cu.coord_C a₀) cu.etale y_fn hjac S_Λ fun k hk h0 ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact hx_ne0 i (Y.germToFunctionField_injective Uu.1
        (h0.trans (map_zero (Y.germToFunctionField Uu.1).hom).symm))

private lemma ord_section_ge_of_chart_divisors {K : Type u} [Field K] [PerfectField K]
    {X Y Z W : Scheme.{u}} [IsAffine X] [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [Scheme.IsSmoothVarietyOver K (X := X)]
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    [IsIntegral Z] [IsNoetherian Z]
    [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))] [IsModification f]
    (g_Z : Z ⟶ X) [IsDominant g_Z] (p : W ⟶ Y) [IsDominant p] (q_Z : W ⟶ Z) [IsBirational q_Z]
    (hcomm : p ≫ f = q_Z ≫ g_Z)
    {K_X : SchemeWeilDivisor X}
    (hRC_X : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    {K_Y : SchemeWeilDivisor Y}
    (hcomp_f : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K f K_X K_Y)
    (z : CodimensionOnePoint Z) (w : CodimensionOnePoint W)
    (hw_notExc : w.1 ∉ q_Z.exceptionalLocus) (hqwz : q_Z w.1 = z.1)
    (Uu : Y.affineOpens) (hwu : p w.1 ∈ Uu.1) [Nonempty Uu.1]
    {ι : Type*} (Λ : Finset ι) (x : ι → Γ(Y, Uu.1))
    (hx_prime : ∀ i ∈ Λ, Prime ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)))
    (hx_na : ∀ i ∈ Λ, ∀ j ∈ Λ, i ≠ j →
      ¬ Associated ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i))
        ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x j)))
    (hx_W_ne0 : ∀ i, (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)) ≠ 0)
    (e_i : ∀ i ∈ Λ, CodimensionOnePoint Y)
    (he_spec : ∀ i (hi : i ∈ Λ), ∃ heU : (e_i i hi).1 ∈ Uu.1, (e_i i hi).1 ⤳ p w.1 ∧
      (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩).asIdeal =
        (Ideal.span {(Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)}).comap
          (Y.presheaf.germ Uu.1 (p w.1) hwu).hom)
    (r_raw : ι → ℕ) (I : X.IdealSheafData)
    (hI_le : ∀ i (hi : i ∈ Λ), I.comap f ≤ Y.primeDivisorIdeal (e_i i hi) ^ r_raw i)
    (A_i : ι → ℝ)
    (hAi : ∀ i (hi : i ∈ Λ), A_i i = SchemeWeilDivisor.logDiscrepancy f K_X 0 hRC_X K_Y (e_i i hi))
    {α : ℝ} {s_sec : Γ(X, ⊤)} (hs0 : s_sec ≠ 0)
    (hs_sec : s_sec ∈ (X.multiplierIdeal K I α).ideal ⟨⊤, isAffineOpen_top X⟩) :
    let m_i : ι → ℕ := fun i ↦ (⌊α * (r_raw i : ℝ) + 1 - A_i i⌋).toNat
    ∑ i ∈ Λ, (m_i i : ℝ) * (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ)
      ≤ (Z.ord (g_Z.functionFieldMap (X.germToFunctionField ⊤ s_sec)) z.1 : ℝ) := by
  classical
  let ι_P := (Y.presheaf.germ Uu.1 (p w.1) hwu).hom
  let m_i : ι → ℕ := fun i ↦ (⌊α * (r_raw i : ℝ) + 1 - A_i i⌋).toNat
  have hR_dom : IsDomain Γ(Y, Uu.1) := isDomain_sections_of_isIntegral Uu.1 ⟨p w.1, hwu⟩
  have hRP_dom : IsDomain (Y.presheaf.stalk (p w.1)) := by
    let P := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
    let _ : Algebra Γ(Y, Uu.1) (Y.presheaf.stalk (p w.1)) := ι_P.toAlgebra
    have := Uu.2.isLocalization_stalk ⟨p w.1, hwu⟩
    let eAlgP := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
      (Y.presheaf.stalk (p w.1))
    have : IsDomain (Localization.AtPrime P) :=
      IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
    exact Function.Injective.isDomain eAlgP.symm.toRingEquiv.toRingHom eAlgP.symm.injective
  have hs_dvd_prod : (∏ i ∈ Λ, ι_P (x i) ^ m_i i) ∣ ι_P ((f.appLE ⊤ Uu.1 le_top).hom s_sec) := by
    refine dvd_prod_pow_of_forall_prime_pow_dvd (fun i ↦ ι_P (x i)) m_i _ Λ hx_prime hx_na
      fun i hi ↦ ?_
    obtain ⟨heU, _, hprime_eq⟩ := he_spec i hi
    have hs_mem_map := multiplierIdeal_le_primeDivisorIdeal_pow_map f hRC_X hcomp_f (e_i i hi)
      (one_le_logDiscrepancy_of_smooth f hcomp_f hRC_X (e_i i hi)) I α (r_raw i) (hI_le i hi)
    rw [← hAi i hi] at hs_mem_map
    have hcomap : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s_sec})).comap f ≤
        Y.primeDivisorIdeal (e_i i hi) ^ m_i i := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      exact (idealSheafData_le_of_ideal_top_le (by
        rw [ofIdealTop_ideal_top, Ideal.span_singleton_le_iff_mem]; exact hs_sec)).trans hs_mem_map
    have hmem_U : (f.appLE ⊤ Uu.1 le_top).hom s_sec ∈
        (Y.primeDivisorIdeal (e_i i hi) ^ m_i i).ideal Uu := by
      have := hcomap Uu; rw [ideal_comap_ofIdealTop_span] at this
      exact this (Ideal.subset_span rfl)
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] at hmem_U
    have hx_mem_e : x i ∈ (Y.primeDivisorIdeal (e_i i hi)).ideal Uu := by
      rw [Scheme.primeDivisorIdeal_def, Scheme.IdealSheafData.vanishingIdeal_ideal]
      refine Ideal.mem_iInf.mpr fun q ↦ Ideal.mem_iInf.mpr fun hq ↦ ?_
      have _ : IsOpenImmersion Uu.2.fromSpec := Uu.2.isOpenImmersion_fromSpec
      have hcl : Uu.2.fromSpec ⁻¹' closure {(e_i i hi).1} =
          closure {Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩} := by
        have himg : (Uu.2.fromSpec : _ → _) '' {Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩} =
            {(e_i i hi).1} :=
          Set.image_singleton.trans
            (congrArg ({·}) (Uu.2.fromSpec_primeIdealOf ⟨(e_i i hi).1, heU⟩))
        rw [← himg]
        exact (Uu.2.fromSpec.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image _).symm
      have hq_sp : Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩ ⤳ q :=
        specializes_iff_mem_closure.mpr (hcl ▸ hq)
      exact ((PrimeSpectrum.le_iff_specializes _ _).mpr hq_sp) (by
        rw [hprime_eq]; exact Ideal.mem_comap.mpr (Ideal.subset_span rfl))
    have hmap_P : (((Y.primeDivisorIdeal (e_i i hi)).ideal Uu ^ m_i i).map ι_P) =
        Ideal.span {ι_P (x i) ^ m_i i} := by
      rw [Ideal.map_pow, ← Ideal.span_singleton_pow]; congr 1
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (le_trans (fun a ha ↦ ?_) hprime_eq.le))
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem ι_P hx_mem_e)))
      rw [Scheme.primeDivisorIdeal_def, Scheme.IdealSheafData.vanishingIdeal_ideal] at ha
      exact Ideal.mem_iInf.mp (Ideal.mem_iInf.mp ha (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩))
        (by change Uu.2.fromSpec (Uu.2.primeIdealOf ⟨(e_i i hi).1, heU⟩) ∈ closure {(e_i i hi).1}
            rw [Uu.2.fromSpec_primeIdealOf ⟨(e_i i hi).1, heU⟩]; exact subset_closure rfl)
    rw [← Ideal.mem_span_singleton, ← hmap_P]; exact Ideal.mem_map_of_mem ι_P hmem_U
  have hfs_ff_ne0 : Y.germToFunctionField Uu.1 ((f.appLE ⊤ Uu.1 le_top).hom s_sec) ≠ 0 :=
    fun h0 ↦ hs0 (X.germToFunctionField_injective ⊤ <| (f.functionFieldMap.hom.injective (by
      rw [← germToFunctionField_appLE_top f Uu s_sec, h0, map_zero])).trans
      (map_zero (X.germToFunctionField ⊤).hom).symm)
  have hff_fs :
      let _ : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
      algebraMap (W.presheaf.stalk w.1) W.functionField
        ((p.stalkMap w.1).hom (ι_P ((f.appLE ⊤ Uu.1 le_top).hom s_sec))) =
        p.functionFieldMap (Y.germToFunctionField Uu.1 ((f.appLE ⊤ Uu.1 le_top).hom s_sec)) := by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hgm := ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu)
      ((f.appLE ⊤ Uu.1 le_top).hom s_sec)
    change (p.stalkMap w.1).hom (ι_P ((f.appLE ⊤ Uu.1 le_top).hom s_sec)) =
      (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom
        ((p.app Uu.1).hom ((f.appLE ⊤ Uu.1 le_top).hom s_sec)) at hgm
    rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
    exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) _).symm
  have hord_W_fs : W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1
      ((f.appLE ⊤ Uu.1 le_top).hom s_sec))) w.1 =
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P ((f.appLE ⊤ Uu.1 le_top).hom s_sec)))).toNat : ℤ) := by
    rw [← hff_fs]
    exact ord_algebraMap_stalk_eq_addVal w fun h0 ↦
      hfs_ff_ne0 (p.functionFieldMap.hom.injective (by rw [← hff_fs, h0, map_zero, map_zero]))
  rw [ord_pullback_eq_W f g_Z p q_Z hcomm z w hw_notExc hqwz Uu s_sec, hord_W_fs]
  obtain ⟨c_w, hc_w⟩ := hs_dvd_prod
  have hstalk_eq : (p.stalkMap w.1).hom (ι_P ((f.appLE ⊤ Uu.1 le_top).hom s_sec)) =
      (∏ i ∈ Λ, (p.stalkMap w.1).hom (ι_P (x i)) ^ m_i i) * (p.stalkMap w.1).hom c_w := by
    rw [hc_w, map_mul, map_prod]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _
  have hcw_ne0 : (p.stalkMap w.1).hom c_w ≠ 0 := fun h0 ↦ by
    apply p.functionFieldMap.hom.injective.ne hfs_ff_ne0
    rw [← hff_fs, hstalk_eq, h0, mul_zero, map_zero, map_zero]
  have := CodimensionOnePoint.isDiscreteValuationRing_stalk_of_isNormalScheme w
  have hord_x : ∀ i : ι, W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 =
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ) := fun i ↦ by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hgm := ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) (x i)
    have hff_x : algebraMap (W.presheaf.stalk w.1) W.functionField
        ((p.stalkMap w.1).hom (ι_P (x i))) =
        p.functionFieldMap (Y.germToFunctionField Uu.1 (x i)) := by
      change (p.stalkMap w.1).hom (ι_P (x i)) =
        (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom (x i)) at hgm
      rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
      exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) _).symm
    rw [← hff_x]; exact ord_algebraMap_stalk_eq_addVal w (hx_W_ne0 i)
  have hprod_eq := ord_stalk_prod_pow w (RingHom.id (W.presheaf.stalk w.1)) Λ
    (∏ i ∈ Λ, (p.stalkMap w.1).hom (ι_P (x i)) ^ m_i i) 1
    (fun i ↦ (p.stalkMap w.1).hom (ι_P (x i))) m_i (by simp) (fun i _ ↦ hx_W_ne0 i)
  have hprod_nt : IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
      (∏ i ∈ Λ, (p.stalkMap w.1).hom (ι_P (x i)) ^ m_i i) ≠ ⊤ :=
    addVal_ne_top_of_ne_zero w (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx_W_ne0 i))
  have hcw_nt : IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
      ((p.stalkMap w.1).hom c_w) ≠ ⊤ := addVal_ne_top_of_ne_zero w hcw_ne0
  have hge_int : ∑ i ∈ Λ, (m_i i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ) ≤
      ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P ((f.appLE ⊤ Uu.1 le_top).hom s_sec)))).toNat : ℤ) := by
    rw [hstalk_eq, AddValuation.map_mul, ENat.toNat_add hprod_nt hcw_nt, Nat.cast_add]
    change _ ≤ ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
      (RingHom.id _ (∏ i ∈ Λ, (p.stalkMap w.1).hom (ι_P (x i)) ^ m_i i))).toNat : ℤ) + _
    rw [hprod_eq]
    have hcw0 : (0 : ℤ) ≤ ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom c_w)).toNat : ℤ) := Int.natCast_nonneg _
    change (∑ i ∈ Λ, (m_i i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ)) ≤
      (∑ i ∈ Λ, (m_i i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ)) + _
    linarith
  dsimp only
  have hsum_cast : ∑ i ∈ Λ, (m_i i : ℝ) *
      (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ) =
      ((∑ i ∈ Λ, (m_i i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom (ι_P (x i)))).toNat : ℤ) : ℤ) : ℝ) := by
    simp only [hord_x]; push_cast; rfl
  rw [hsum_cast]; exact_mod_cast hge_int

private lemma general_product_arith_bound {ι : Type*} (Λ : Finset ι)
    {α lam A_z A_Y v_q : ℝ} {d r_h : ℕ} (hr_h_pos : 0 < r_h)
    (hα0 : 0 ≤ α) (hαlam : α ≤ lam) (hd : lam < (d : ℝ)) (hd_pos : (0 : ℝ) < (d : ℝ))
    (r_raw : ι → ℕ) (A_i v : ι → ℝ) (hv_nonneg : ∀ i, 0 ≤ v i) (hvq_nonneg : 0 ≤ v_q)
    (hAz_eq : A_z = A_Y + ∑ i ∈ Λ, (A_i i - 1) * v i)
    (hsnc_bound : v_q + ∑ i ∈ Λ, v i ≤ A_Y)
    (hrh_bound : (r_h : ℝ) ≤ (d : ℝ) * (∑ i ∈ Λ, (r_raw i : ℝ) * v i) + v_q)
    {ord_s : ℤ}
    (hord_s_ge : ∑ i ∈ Λ, ((⌊α * (r_raw i : ℝ) + 1 - A_i i⌋).toNat : ℝ) * v i ≤ (ord_s : ℝ)) :
    ((⌊(α / (d : ℝ)) * (r_h : ℝ) + 1 - A_z⌋).toNat : ℤ) ≤ ord_s := by
  classical
  let m_i : ι → ℕ := fun i ↦ (⌊α * (r_raw i : ℝ) + 1 - A_i i⌋).toNat
  have h1_sub : 0 < 1 - α / (d : ℝ) := by rw [sub_pos, div_lt_one hd_pos]; exact hαlam.trans_lt hd
  have hmi_pos : ∀ i ∈ Λ, 0 < (m_i i : ℝ) + A_i i - α * (r_raw i : ℝ) := fun i _ ↦ by
    have hfl : (⌊α * (r_raw i : ℝ) + 1 - A_i i⌋ : ℝ) ≤ (m_i i : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    linarith [Int.lt_floor_add_one (α * (r_raw i : ℝ) + 1 - A_i i)]
  have hsome_pos : 0 < v_q ∨ ∃ i ∈ Λ, 0 < v i := by
    by_contra hnone; push Not at hnone
    have hrh0 : (r_h : ℝ) ≤ 0 := calc
      (r_h : ℝ) ≤ (d : ℝ) * (∑ i ∈ Λ, (r_raw i : ℝ) * v i) + v_q := hrh_bound
      _ = 0 := by
        rw [le_antisymm hnone.1 hvq_nonneg, Finset.sum_eq_zero fun i hi ↦ by
            rw [le_antisymm (hnone.2 i hi) (hv_nonneg i), mul_zero], mul_zero, add_zero]
    linarith [show (0 : ℝ) < (r_h : ℝ) from by exact_mod_cast hr_h_pos]
  have hpos_term : 0 < (1 - α / (d : ℝ)) * v_q +
      ∑ i ∈ Λ, ((m_i i : ℝ) + A_i i - α * (r_raw i : ℝ)) * v i := by
    rcases hsome_pos with hvq_pos | ⟨i₀, hi₀, hvi₀_pos⟩
    · linarith [mul_pos h1_sub hvq_pos, Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hmi_pos i hi).le (hv_nonneg i)]
    · rw [← Finset.add_sum_erase Λ _ hi₀]
      linarith [mul_nonneg h1_sub.le hvq_nonneg, mul_pos (hmi_pos i₀ hi₀) hvi₀_pos,
        Finset.sum_nonneg (s := Λ.erase i₀) fun i hi ↦
          mul_nonneg (hmi_pos i (Finset.mem_of_mem_erase hi)).le (hv_nonneg i)]
  have hmul_sum : (α / (d : ℝ)) * ((d : ℝ) * ∑ i ∈ Λ, (r_raw i : ℝ) * v i) =
      ∑ i ∈ Λ, α * (r_raw i : ℝ) * v i := by
    rw [← mul_assoc, div_mul_cancel₀ _ hd_pos.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_comb :
      (∑ i ∈ Λ, (m_i i : ℝ) * v i) + ∑ i ∈ Λ, (A_i i - 1) * v i -
        ∑ i ∈ Λ, α * (r_raw i : ℝ) * v i =
      (∑ i ∈ Λ, ((m_i i : ℝ) + A_i i - α * (r_raw i : ℝ)) * v i) - ∑ i ∈ Λ, v i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have harith_pos : (0 : ℝ) < (ord_s : ℝ) + A_z - (α / (d : ℝ)) * (r_h : ℝ) := calc
    (0 : ℝ) < (A_Y - (v_q + ∑ i ∈ Λ, v i)) + (1 - α / (d : ℝ)) * v_q +
        ∑ i ∈ Λ, ((m_i i : ℝ) + A_i i - α * (r_raw i : ℝ)) * v i := by
          linarith [hsnc_bound, hpos_term]
    _ = (∑ i ∈ Λ, (m_i i : ℝ) * v i) + A_z -
          (α / (d : ℝ)) * ((d : ℝ) * (∑ i ∈ Λ, (r_raw i : ℝ) * v i) + v_q) := by
        rw [hAz_eq, mul_add, hmul_sum]; linarith [hsum_comb]
    _ ≤ (ord_s : ℝ) + A_z - (α / (d : ℝ)) * (r_h : ℝ) := by
        linarith [hord_s_ge, mul_le_mul_of_nonneg_left hrh_bound (div_nonneg hα0 hd_pos.le)]
  have hlt_fl : ⌊(α / (d : ℝ)) * (r_h : ℝ) + 1 - A_z⌋ < ord_s + 1 := by
    rw [Int.floor_lt]; push_cast; linarith
  have hord_nonneg_r : (0 : ℝ) ≤ (ord_s : ℝ) :=
    le_trans (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hv_nonneg i)) hord_s_ge
  have hord_nonneg : (0 : ℤ) ≤ ord_s := by exact_mod_cast hord_nonneg_r
  omega

private lemma general_product_pointwise_bound (K : Type u) [Field K] [CharZero K]
    {X Y : Scheme.{u}} [IsAffine X] [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [IsNormalScheme X] [IsNoetherian X] [Scheme.IsSmoothVarietyOver K (X := X)]
    {J : Ideal Γ(X, ⊤)} {d : ℕ}
    [Scheme.Over Y (Spec (.of K))] [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [Scheme.IsSmoothVarietyOver K (X := Y)]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of K))] [IsModification f]
    {E : Y.IdealSheafData} (hE_supp : (E.support : Set Y) = f.exceptionalLocus)
    {B : Y.IdealSheafData} (hB_def : B = ((Scheme.IdealSheafData.ofIdealTop J).comap f * E).radical)
    (hIf_ec : ((Scheme.IdealSheafData.ofIdealTop J).comap f).IsEffectiveCartier)
    (s : Finset Y) (U : Y → Y.affineOpens) (a : ∀ y, Γ(Y, (U y).1))
    (c : ∀ y, AlgebraicChart K (((Y.baseRingToStructurePresheaf K).app (op (U y).1)).hom)
      (B.ideal (U y)))
    (hs_cov : ∀ y : Y, ∃ u ∈ s, y ∈ (U u).1)
    (ha_spec : ∀ u, a u ≠ 0 ∧ ((Scheme.IdealSheafData.ofIdealTop J).comap f).ideal (U u) =
      Ideal.span {a u})
    {h : Γ(X, ⊤)} {q : ∀ u ∈ s, Γ(Y, (U u).1)} (hh_ne : h ≠ 0)
    (hfh_eq : ∀ u (hu : u ∈ s), (f.appLE ⊤ (U u).1 le_top).hom h = a u ^ d * q u hu)
    (hq_trans : ∀ u (hu : u ∈ s) (P : Ideal Γ(Y, (U u).1)) [P.IsPrime], q u hu ∈ P →
      ∃ k : Fin (c u).n,
        (∀ i : Fin (c u).r, (c u).coord (MvPolynomial.X (Fin.castLE (c u).le i)) ∈ P →
          Fin.castLE (c u).le i ≠ k) ∧
        chartPartialDeriv (c u) k (q u hu) ∉ P)
    {lam : ℝ} (hd : lam < (d : ℝ)) (hd_pos : (0 : ℝ) < (d : ℝ))
    {α : ℝ} (hα0 : 0 ≤ α) (hαlam : α ≤ lam)
    (Z : Scheme.{u}) [Scheme.Over Z (Spec (.of K))] [IsIntegral Z] [IsNormalScheme Z]
    [IsNoetherian Z] [Scheme.IsSmoothVarietyOver K (X := Z)]
    (g_Z : Z ⟶ X) [Scheme.Hom.IsOver g_Z (Spec (.of K))] [IsModification g_Z]
    (K_X : SchemeWeilDivisor X)
    (hRC_X : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_X + 0))
    (K_Z : SchemeWeilDivisor Z)
    (hcomp_Z : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K g_Z K_X K_Z)
    (z : CodimensionOnePoint Z)
    (hAz : 1 ≤ SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z)
    (r_h : ℕ)
    (hr_h : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {h})).comap g_Z ≤
      Z.primeDivisorIdeal z ^ r_h) :
    X.multiplierIdeal K (Scheme.IdealSheafData.ofIdealTop J) α ≤
      (Z.primeDivisorIdeal z ^
        (⌊(α / (d : ℝ)) * (r_h : ℝ) + 1 -
          SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z⌋).toNat).map g_Z := by
  classical
  let I : X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop J
  have _ : IsRegular Z := Scheme.IsSmoothVarietyOver.isRegular (K := K)
  let A_z : ℝ := SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z
  let m : ℕ := (⌊(α / (d : ℝ)) * (r_h : ℝ) + 1 - A_z⌋).toNat
  by_cases hm0 : m = 0
  · change X.multiplierIdeal K I α ≤ (Z.primeDivisorIdeal z ^ m).map g_Z
    rw [hm0, pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.map_top]
    exact le_top
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hfl_ge1 : (1 : ℤ) ≤ ⌊(α / (d : ℝ)) * (r_h : ℝ) + 1 - A_z⌋ := by
    have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
    omega
  have hAz_le : A_z ≤ (α / (d : ℝ)) * (r_h : ℝ) := by
    have : (1 : ℝ) ≤ (α / (d : ℝ)) * (r_h : ℝ) + 1 - A_z := by
      exact_mod_cast Int.le_floor.mp hfl_ge1
    linarith
  have hr_h_pos : 0 < r_h := by
    by_contra h0; have hrh0 : r_h = 0 := by omega
    rw [hrh0, Nat.cast_zero, mul_zero] at hAz_le; linarith [hAz]
  obtain ⟨W, _, _, _, _, _, p, _, _, q_Z, _, _, hcomm⟩ := exists_common_modification_over K f g_Z
  obtain ⟨w, hw_notExc, hqwz⟩ := exists_codimOne_preimage_notMem_exceptionalLocus q_Z z
  obtain ⟨K_Y, hcomp_f⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField f hcomp_Z.1
  obtain ⟨K_W, hcomp_p⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField p hcomp_f.2.1
  obtain ⟨K_W', hcomp_q'⟩ := exists_isCompatibleCanonicalDivisor_of_perfectField q_Z hcomp_Z.2.1
  have hcomp_q : SchemeWeilDivisor.IsCompatibleCanonicalDivisor K q_Z K_Z K_W := by
    have : IsModification (p ≫ f) := ⟨IsBirational.exists_isIso_morphismRestrict (f := p ≫ f)⟩
    have hKW_eq := eq_of_isCompatibleCanonicalDivisor
      (isCompatibleCanonicalDivisor_comp hcomp_f hcomp_p)
      (hcomm ▸ isCompatibleCanonicalDivisor_comp hcomp_Z hcomp_q')
    exact hKW_eq ▸ hcomp_q'
  have hlp_Y :=
    PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth
      K (X := Y) hcomp_f.2.1
  let C_Y := hlp_Y.cartierDivisorOfIsNormalScheme
  have hRC_Y : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K_Y + 0) := by
    rw [← SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hlp_Y, add_zero]
    exact SchemeRealWeilDivisor.isRCartier_toRealWeilDivisor_toWeilDivisor C_Y
  obtain ⟨C_rel, hCrel_eff, hCrel_exc, hCrel_disc, hAz_decomp⟩ :=
    exists_relCanonicalCartier_and_discrepancy_eq f g_Z p q_Z hcomm hRC_X hRC_Y hcomp_f hcomp_p
      hcomp_q z w hw_notExc hqwz
  obtain ⟨u, hu_s, hwu⟩ := hs_cov (p w.1)
  let Uu := U u; let cu := c u; let R := Γ(Y, Uu.1); have : Nonempty Uu.1 := ⟨⟨p w.1, hwu⟩⟩
  let P : Ideal R := (Uu.2.primeIdealOf ⟨p w.1, hwu⟩).asIdeal
  let x : Fin cu.r → R := fun i ↦ cu.coord (MvPolynomial.X (Fin.castLE cu.le i))
  let Λ : Finset (Fin cu.r) := @Finset.filter _ (fun i ↦ x i ∈ P) (Classical.decPred _) Finset.univ
  obtain ⟨e_i, r_raw, u_a, _, A_i, hx_prime, hx_na, hx_ne0, hx_W_ne0, he_spec, ha_eq,
    hI_le_ei, hAi_eq, hCrel_pb_eq⟩ :=
    factor_chart_and_relCanonical_at_stalk f p hE_supp hB_def hIf_ec hRC_X hcomp_f C_rel
      hCrel_eff hCrel_exc hCrel_disc w Uu hwu (a u) (ha_spec u).1 (ha_spec u).2 cu
  let v : Fin cu.r → ℝ := fun i ↦
    (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ)
  have hv_nonneg : ∀ i, 0 ≤ v i := fun i ↦ by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hff := ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) (x i)
    dsimp only [v]; rw [show p.functionFieldMap (Y.germToFunctionField Uu.1 (x i)) =
      W.germToFunctionField (p ⁻¹ᵁ Uu.1) ((p.app Uu.1).hom (x i)) from hff]
    exact_mod_cast Scheme.ord_germToFunctionField_nonneg (X := W) ((p.app Uu.1).hom (x i)) hwu
  let q_t : R := q u hu_s
  have hqt_ne0 : q_t ≠ 0 := fun h0 ↦ hh_ne (X.germToFunctionField_injective ⊤ <|
    (f.functionFieldMap.hom.injective (by
      have h1 := germToFunctionField_appLE_top f Uu h
      rw [hfh_eq u hu_s, show q u hu_s = q_t from rfl, h0, mul_zero, map_zero] at h1
      exact h1.symm.trans (map_zero f.functionFieldMap.hom).symm)).trans
      (map_zero (X.germToFunctionField ⊤).hom).symm)
  let v_q : ℝ := (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 q_t)) w.1 : ℝ)
  have hvq_nonneg : 0 ≤ v_q := by
    have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
    have hff := ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) q_t
    dsimp only [v_q]; rw [show p.functionFieldMap (Y.germToFunctionField Uu.1 q_t) =
      W.germToFunctionField (p ⁻¹ᵁ Uu.1) ((p.app Uu.1).hom q_t) from hff]
    exact_mod_cast Scheme.ord_germToFunctionField_nonneg (X := W) ((p.app Uu.1).hom q_t) hwu
  have hsnc_bound : v_q + ∑ i ∈ Λ, v i ≤ SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w :=
    snc_etale_transverse_ord_bound p hRC_Y hcomp_p w Uu hwu cu q_t hqt_ne0 hx_ne0
      (hq_trans u hu_s)
  have hrh_bound : (r_h : ℝ) ≤ (d : ℝ) * (∑ i ∈ Λ, (r_raw i : ℝ) * v i) + v_q := by
    have hK_h := comap_ofIdealTop_span_isEffectiveCartier g_Z hh_ne
    have hrh_le := (isEffectiveCartier_le_primeDivisorIdeal_pow_iff hK_h z r_h).mp hr_h
    obtain ⟨_, ⟨V_z, hVz, rfl⟩, hzVz, -⟩ :=
      Z.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_top z.1) (⊤ : Z.Opens).isOpen
    let V_z' : Z.affineOpens := ⟨V_z, hVz⟩; have : Nonempty V_z'.1 := ⟨⟨z.1, hzVz⟩⟩
    rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ z hzVz _
      (hK_h.toCartierDivisor_restrict_of_ideal_eq_span V_z'
        (ideal_comap_ofIdealTop_span g_Z h V_z')).symm] at hrh_le
    simp only [Units.val_mk0, germToFunctionField_appLE_top g_Z V_z' h] at hrh_le
    have hau_ff_ne : Y.germToFunctionField Uu.1 (a u) ≠ 0 := fun h0 ↦
      (ha_spec u).1 (Y.germToFunctionField_injective Uu.1
        (h0.trans (map_zero (Y.germToFunctionField Uu.1).hom).symm))
    have hqt_ff_ne : Y.germToFunctionField Uu.1 q_t ≠ 0 := fun h0 ↦
      hqt_ne0 (Y.germToFunctionField_injective Uu.1
        (h0.trans (map_zero (Y.germToFunctionField Uu.1).hom).symm))
    have hord_au : W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (a u))) w.1 =
        ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
          ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (a u)))).toNat : ℤ) := by
      have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
      have hgm := ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) (a u)
      have hff_au : algebraMap (W.presheaf.stalk w.1) W.functionField
          ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (a u))) =
          p.functionFieldMap (Y.germToFunctionField Uu.1 (a u)) := by
        change (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (a u)) =
          (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom (a u)) at hgm
        rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
        exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) _).symm
      rw [← hff_au]; exact ord_algebraMap_stalk_eq_addVal w fun h0 ↦
        hau_ff_ne (p.functionFieldMap.hom.injective (by rw [← hff_au, h0, map_zero, map_zero]))
    have hord_x : ∀ i ∈ Λ, W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 =
        ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
          ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)))).toNat : ℤ) :=
      fun i _ ↦ by
      have : Nonempty (p ⁻¹ᵁ Uu.1) := ⟨⟨w.1, hwu⟩⟩
      have hgm := ConcreteCategory.congr_hom (p.germ_stalkMap Uu.1 w.1 hwu) (x i)
      have hff_x : algebraMap (W.presheaf.stalk w.1) W.functionField
          ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i))) =
          p.functionFieldMap (Y.germToFunctionField Uu.1 (x i)) := by
        change (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)) =
          (W.presheaf.germ (p ⁻¹ᵁ Uu.1) w.1 hwu).hom ((p.app Uu.1).hom (x i)) at hgm
        rw [hgm, W.algebraMap_germ_eq_germToFunctionField hwu]
        exact (ConcreteCategory.congr_hom (p.germToFunctionField_functionFieldMap Uu.1) _).symm
      rw [← hff_x]; exact ord_algebraMap_stalk_eq_addVal w (hx_W_ne0 i)
    have hp_au : p.functionFieldMap (Y.germToFunctionField Uu.1 (a u)) ≠ 0 := fun h0 ↦
      hau_ff_ne (p.functionFieldMap.hom.injective (h0.trans (map_zero _).symm))
    have hp_qt : p.functionFieldMap (Y.germToFunctionField Uu.1 q_t) ≠ 0 := fun h0 ↦
      hqt_ff_ne (p.functionFieldMap.hom.injective (h0.trans (map_zero _).symm))
    rw [ord_pullback_eq_W f g_Z p q_Z hcomm z w hw_notExc hqwz Uu h,
      hfh_eq u hu_s, show q u hu_s = q_t from rfl, map_mul, map_pow, map_mul, map_pow,
      W.ord_mul (pow_ne_zero d hp_au) hp_qt,
      W.ord_pow, hord_au] at hrh_le
    have ha_stalk_w : (p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (a u)) =
        ((u_a.map (p.stalkMap w.1).hom.toMonoidHom : (W.presheaf.stalk w.1)ˣ) : _) *
          ∏ i ∈ Λ, (p.stalkMap w.1).hom
            ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)) ^ r_raw i := by
      rw [ha_eq, map_mul, map_prod]; congr 1; exact Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _
    have hord_prod := ord_stalk_prod_pow w (RingHom.id (W.presheaf.stalk w.1)) Λ _
      (u_a.map (p.stalkMap w.1).hom.toMonoidHom) _ r_raw ha_stalk_w (fun i _ ↦ hx_W_ne0 i)
    dsimp only [RingHom.id_apply] at hord_prod
    rw [hord_prod] at hrh_le
    have hsum_x : ∑ i ∈ Λ, (r_raw i : ℤ) * ((IsDiscreteValuationRing.addVal (W.presheaf.stalk w.1)
        ((p.stalkMap w.1).hom ((Y.presheaf.germ Uu.1 (p w.1) hwu).hom (x i)))).toNat : ℤ) =
        ∑ i ∈ Λ, (r_raw i : ℤ) *
          W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 :=
      Finset.sum_congr rfl fun i hi ↦ congrArg ((r_raw i : ℤ) * ·) (hord_x i hi).symm
    rw [hsum_x] at hrh_le
    have hrh_r : (r_h : ℝ) ≤ (d : ℝ) * ∑ i ∈ Λ, (r_raw i : ℝ) *
        (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 (x i))) w.1 : ℝ) +
        (W.ord (p.functionFieldMap (Y.germToFunctionField Uu.1 q_t)) w.1 : ℝ) := by
      exact_mod_cast hrh_le
    exact hrh_r
  refine idealSheafData_le_of_ideal_top_le fun s_sec hs_sec ↦ ?_
  by_cases hs0 : s_sec = 0
  · subst hs0; exact Submodule.zero_mem _
  have hord_s_ge := ord_section_ge_of_chart_divisors f g_Z p q_Z hcomm hRC_X hcomp_f z w hw_notExc
    hqwz Uu hwu Λ x hx_prime hx_na hx_W_ne0 e_i he_spec r_raw I hI_le_ei A_i hAi_eq hs0 hs_sec
  have hAz_val : A_z = SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w +
      ∑ i ∈ Λ, (A_i i - 1) * v i := by
    change SchemeWeilDivisor.logDiscrepancy g_Z K_X 0 hRC_X K_Z z = _
    rw [hAz_decomp, hCrel_pb_eq]
  have hm_le_ord := general_product_arith_bound Λ (A_z := A_z)
    (A_Y := SchemeWeilDivisor.logDiscrepancy p K_Y 0 hRC_Y K_W w)
    hr_h_pos hα0 hαlam hd hd_pos r_raw A_i v hv_nonneg hvq_nonneg hAz_val
    hsnc_bound hrh_bound hord_s_ge
  have hmem := (le_map_primeDivisorIdeal_pow_of_ord g_Z z m hs0 hm_le_ord) ⟨⊤, isAffineOpen_top X⟩
  rw [ofIdealTop_ideal_top, Ideal.span_singleton_le_iff_mem] at hmem; exact hmem

/-- **General-product principal reduction for multiplier ideals on affine smooth varieties**
(R. Lazarsfeld, *Positivity in Algebraic Geometry. II*, Springer-Verlag, Berlin (2004),
Proposition 9.2.28): on an affine smooth variety `X` over a characteristic-zero field `K`, for any
nonzero proper ideal `J : Ideal Γ(X, ⊤)`, any `lam > 0`, and any integer `d : ℕ` with `lam < d`,
there exists a nonzero non-unit `h ∈ J ^ d` such that
`𝒥(X, (J · 𝒪_X)^α) = 𝒥(X, ((h) · 𝒪_X)^{α / d})` for all `0 ≤ α ≤ lam`. -/
@[megatheorem_corollary]
theorem multiplierIdeal_general_product (K : Type u) [Field K] [CharZero K]
    (X : Scheme.{u}) [IsAffine X] [X.Over (Spec (.of K))] [IsIntegral X] [IsNormalScheme X]
    [IsNoetherian X] [X.IsSmoothVarietyOver K]
    {J : Ideal Γ(X, ⊤)} (hJ_bot : J ≠ ⊥) (hJ_top : J ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) {d : ℕ}
    (hd : lam < (d : ℝ)) :
    ∃ h : Γ(X, ⊤), h ≠ 0 ∧ ¬ IsUnit h ∧ h ∈ J ^ d ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ lam →
        X.multiplierIdeal K (Scheme.IdealSheafData.ofIdealTop J) α =
          X.multiplierIdeal K (Scheme.IdealSheafData.ofIdealTop (Ideal.span {h}))
            (α / (d : ℝ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := hlam.trans hd
  have hd1 : 1 ≤ d := by exact_mod_cast (by exact_mod_cast hd_pos : 0 < d)
  let I : X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop J
  have hI_bot : I ≠ ⊥ := ofIdealTop_ne_bot_of_isAffine hJ_bot
  obtain ⟨Y, _, f, _, n, E, hf_log, _, hE_nc, hB_nc, hE_supp⟩ :=
    hironaka_logResolution K X I (dense_support_compl_of_ne_bot_of_isIntegral hI_bot)
  let B : Y.IdealSheafData := ((I.comap f) * E).radical
  have hB_nc' : B.IsNormalCrossings K := hB_nc
  have hY_int : IsIntegral Y := IsDesingularization.isIntegral_source f
  have hY_sm : Smooth (Y ↘ Spec (.of K)) := hB_nc'.smooth_over
  have _ : IsRegular Y := hB_nc'.isRegular; have _ : IsProper f := inferInstance
  have hcomp_over : (Y ↘ Spec (.of K)) = f ≫ (X ↘ Spec (.of K)) :=
    (CategoryTheory.comp_over f (Spec (.of K))).symm
  have _ : IsSeparated (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : QuasiCompact (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : LocallyOfFiniteType (Y ↘ Spec (.of K)) := by rw [hcomp_over]; infer_instance
  have _ : Scheme.IsVarietyOver K (X := Y) := ⟨hY_int⟩
  have _ : Y.IsSmoothVarietyOver K := ⟨⟩
  have ⟨_, _⟩ := Scheme.isNormalScheme_and_isNoetherian_of_isSmoothVarietyOver K Y
  have _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  have hIf_ec : (I.comap f).IsEffectiveCartier :=
    IsPrincipalization.isEffectiveCartier_comap (I := I) (f := f)
  obtain ⟨s, U, a, c, hu_mem, hs_cov, ha_spec⟩ := exists_finset_chart_cover K f hIf_ec hB_nc'
  obtain ⟨h, q, hh_ne, hh_nu, hh_mem, hfh_eq, hq_trans⟩ :=
    exists_general_product_element K f hJ_bot hJ_top hd1 s U a c hu_mem ha_spec
  refine ⟨h, hh_ne, hh_nu, hh_mem, fun α hα0 hαlam ↦ le_antisymm ?_
    (X.multiplierIdeal_pow_le K hd1 (ofIdealTop_span_le_pow hh_mem) α)⟩
  refine le_iInf fun Z ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun g_Z ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun K_X ↦ le_iInf fun hRC_X ↦ le_iInf fun K_Z ↦ le_iInf fun hcomp_Z ↦
    le_iInf fun z ↦ le_iInf fun hAz ↦ le_iInf fun r_h ↦ le_iInf fun hr_h ↦ ?_
  exact general_product_pointwise_bound K f hE_supp rfl hIf_ec s U a c hs_cov ha_spec
    hh_ne hfh_eq hq_trans hd hd_pos hα0 hαlam Z g_Z K_X hRC_X K_Z hcomp_Z z hAz r_h hr_h

end MainTheorem

/-! ### 3. Concrete Non-Vacuity Witness on `𝔸¹_ℚ` -/

example :
    let X₀ : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℚ))
    let J : Ideal Γ(X₀, ⊤) :=
      Ideal.span {(Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) ℚ))).inv (MvPolynomial.X 0)}
    ∃ h : Γ(X₀, ⊤), h ≠ 0 ∧ ¬ IsUnit h ∧ h ∈ J ^ 1 ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ (1 / 2 : ℝ) →
        X₀.multiplierIdeal ℚ (Scheme.IdealSheafData.ofIdealTop J) α =
          X₀.multiplierIdeal ℚ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {h}))
            (α / ((1 : ℕ) : ℝ)) := by
  intro X₀ J
  let x₀ : Γ(X₀, ⊤) := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) ℚ))).inv (MvPolynomial.X 0)
  refine ⟨x₀, ?_, ?_, ?_, fun α _ _ ↦ ?_⟩
  · intro h0
    have h1 := congrArg (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) ℚ))).hom.hom h0
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, map_zero] at h1
    exact MvPolynomial.X_ne_zero 0 h1
  · intro hu
    have hu' := hu.map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) ℚ))).hom.hom
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply] at hu'
    have h0 := hu'.map (MvPolynomial.eval (0 : Fin 1 → ℚ))
    simp only [MvPolynomial.eval_X] at h0; exact not_isUnit_zero h0
  · rw [pow_one]; exact Ideal.subset_span rfl
  · simp only [Nat.cast_one, div_one]; rfl

end

end PaperLib.AlgebraicGeometry.ResolutionOfSingularities
