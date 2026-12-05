module

public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.DerivativeIdeal
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.EtaleBaseChange
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.TschirnhausContact
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.MarkedRescaling
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.BlowupTransform
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.FlatTransform
public import PaperLib.AlgebraicGeometry.Birational.MaximalContactBlowup.FlatBlowupPullback

import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Maximal Contact Hypersurfaces, Derivative Ideals, and Smooth-Center Blowups

Headline synthesis module uniting all seven pillars of the maximal-contact and permissible-blowup
engine for characteristic-zero principalization and embedded desingularization following
Bierstone–Milman (*Invent. Math.* 128, 1997, §§1, 4), Włodarczyk (*J. Amer. Math. Soc.* 18, 2005,
§§3–4), and Kollár (*Lectures on Resolution of Singularities*, Princeton Univ. Press, 2007, Ch. 3):
1. **Grothendieck–Tschirnhaus maximal contact & `b!`-coefficient reduction** (`DerivativeIdeal` +
   `EtaleBaseChange` + `TschirnhausContact`).
2. **Chart-atlas persistence of maximal contact & commensurable rescaling** (`TschirnhausContact` +
   `BlowupTransform` + `MarkedRescaling`).
3. **Étale cover descent, closed-subscheme restriction & equivariant towers** (`EtaleBaseChange` +
   `FlatTransform` + `FlatBlowupPullback` + `MarkedRescaling`).
4. **End-to-end classical `ℚ`-examples & unified four-obstruction sharpness**.

## Main declarations

* `toDerivMarkedIdeal`, `weierstrassDerivMarked`, `coeffDerivMarked`,
  `grothendieckTschirnhausContact`, `grothendieckTschirnhausSingEquiv`,
  `grothendieck_tschirnhaus_maximal_contact_reduction`: Cross-Pillar Theorem 1.
* `WeierstrassBlowupPresentation`, `weierstrassPolyToOptionPoly`,
  `complete_chart_atlas_persistence_of_maximal_contact`: Cross-Pillar Theorem 2.
* `range_blowupMap_of_flat`, `etale_cover_descent_permissible_and_markedTransform`,
  `closed_subscheme_restriction_markedTransform`, `markedBlowupTower_rescalePow`,
  `markedBlowupTower_etale_principalization_equivariance`: Cross-Pillar Theorem 3.
* `shiftedCusp_end_to_end_resolution_rat`, `whitney_and_cubic_end_to_end_rat`,
  `affinePlane_equivariant_tower_and_cover_rat`, `unified_four_obstruction_sharpness`: Pillar 4.
-/

@[expose] public section
noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.Localization
open scoped AlgebraicGeometry Polynomial

namespace AlgebraicGeometry.MaximalContactBlowup

open scoped BlowupTransform EtaleBaseChange FlatTransform
attribute [local instance] DerivativeIdeal.instIsMaximalPointMaximalIdeal
  FlatTransform.isIso_blowupMap FlatTransform.flat_blowupMap
  FlatTransform.universallyOpen_blowupMap FlatTransform.smooth_blowupMap
  FlatTransform.etale_blowupMap FlatTransform.isClosedImmersion_affinePlaneYZeroι

/-! ### 1. Grothendieck–Tschirnhaus Maximal Contact and Coefficient Reduction -/

section GrothendieckTschirnhaus

/-- Converts a Taylor-order marked polynomial ideal `TschirnhausContact.MarkedPolyIdeal τ K` into
`DerivativeIdeal.MarkedPolyIdeal τ K` (`\label{def:mcb_main_gt_reduction}`,
`\label{def:mcb_deriv_marked}`). -/
def toDerivMarkedIdeal {τ K : Type*} [CommRing K]
    (M : TschirnhausContact.MarkedPolyIdeal τ K) : DerivativeIdeal.MarkedPolyIdeal τ K :=
  ⟨M.ideal, M.mult⟩

/-- Underlying ideal of `toDerivMarkedIdeal M` (`\label{def:mcb_main_gt_reduction}`). -/
@[simp] theorem toDerivMarkedIdeal_ideal {τ K : Type*} [CommRing K]
    (M : TschirnhausContact.MarkedPolyIdeal τ K) : (toDerivMarkedIdeal M).ideal = M.ideal := rfl

/-- Marking multiplicity of `toDerivMarkedIdeal M` (`\label{def:mcb_main_gt_reduction}`). -/
@[simp] theorem toDerivMarkedIdeal_mult {τ K : Type*} [CommRing K]
    (M : TschirnhausContact.MarkedPolyIdeal τ K) : (toDerivMarkedIdeal M).mult = M.mult := rfl

/-- The ambient Weierstrass marked polynomial ideal `(⟨Ψ⁻¹(f)⟩, b)` on `MvPolynomial (Option σ) K`
(`\label{def:mcb_main_gt_reduction}`, `\label{def:mcb_tsch_weierstrass_coord}`). -/
def weierstrassDerivMarked {σ K : Type*} [CommRing K]
    (f : Polynomial (MvPolynomial σ K)) (b : ℕ) : DerivativeIdeal.MarkedPolyIdeal (Option σ) K :=
  ⟨Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}, b⟩

/-- Underlying ideal of `weierstrassDerivMarked f b` (`\label{def:mcb_main_gt_reduction}`). -/
@[simp] theorem weierstrassDerivMarked_ideal {σ K : Type*} [CommRing K]
    (f : Polynomial (MvPolynomial σ K)) (b : ℕ) :
    (weierstrassDerivMarked f b).ideal =
      Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f} := rfl

/-- Marking multiplicity of `weierstrassDerivMarked f b` (`\label{def:mcb_main_gt_reduction}`). -/
@[simp] theorem weierstrassDerivMarked_mult {σ K : Type*} [CommRing K]
    (f : Polynomial (MvPolynomial σ K)) (b : ℕ) : (weierstrassDerivMarked f b).mult = b := rfl

/-- The `b!`-weighted centered coefficient marked ideal on `MvPolynomial σ K` associated to `f`
(`\label{def:mcb_main_gt_reduction}`, `\label{def:mcb_tsch_coeff_ideal}`). -/
def coeffDerivMarked {σ K : Type*} [Field K]
    (f : Polynomial (MvPolynomial σ K)) (b : ℕ) : DerivativeIdeal.MarkedPolyIdeal σ K :=
  toDerivMarkedIdeal
    (TschirnhausContact.coeffMarkedIdeal (TschirnhausContact.tschirnhausCentered f) b)

/-- Underlying ideal of `coeffDerivMarked f b` (`\label{def:mcb_main_gt_reduction}`). -/
@[simp] theorem coeffDerivMarked_ideal {σ K : Type*} [Field K]
    (f : Polynomial (MvPolynomial σ K)) (b : ℕ) :
    (coeffDerivMarked f b).ideal =
      TschirnhausContact.coeffIdeal (TschirnhausContact.tschirnhausCentered f) b := rfl

/-- Marking multiplicity `b!` of `coeffDerivMarked f b` (`\label{def:mcb_main_gt_reduction}`). -/
@[simp] theorem coeffDerivMarked_mult {σ K : Type*} [Field K]
    (f : Polynomial (MvPolynomial σ K)) (b : ℕ) :
    (coeffDerivMarked f b).mult = b.factorial := rfl

/-- Canonical Grothendieck–Tschirnhaus maximal-contact hypersurface associated to a Weierstrass
polynomial `f` of order `b` in characteristic zero
(`\label{def:mcb_main_gt_reduction}`, `\label{def:mcb_tsch_maximal_contact}`). -/
def grothendieckTschirnhausContact {σ : Type u} {K : Type v} [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f) :
    TschirnhausContact.MaximalContactHypersurface σ K
      (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b :=
  TschirnhausContact.tschirnhausMaximalContact hw (Ideal.subset_span (Set.mem_singleton _))

/-- Defining carrier equation of `grothendieckTschirnhausContact hw`
(`\label{def:mcb_main_gt_reduction}`). -/
theorem grothendieckTschirnhausContact_carrier {σ : Type u} {K : Type v} [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f) :
    (grothendieckTschirnhausContact hw).carrier =
      (MvPolynomial.optionEquivLeft K σ).symm (TschirnhausContact.tschirnhausCoord f) := rfl

private lemma derivation_iterate_mem_diffOps {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) :
    ∀ j : ℕ, ∃ D ∈ TauCeti.differentialOperators R A A A j, ∀ P : A, D P = (δ^[j]) P
  | 0 =>
    ⟨LinearMap.restrictScalars R (LinearMap.id : A →ₗ[A] A),
      LinearMap.restrictScalars_mem_differentialOperators_zero (LinearMap.id : A →ₗ[A] A),
      fun _ ↦ rfl⟩
  | j + 1 => by
    obtain ⟨D, hD, hDP⟩ := derivation_iterate_mem_diffOps δ j
    refine ⟨D.comp δ.toLinearMap, ?_, fun P ↦ ?_⟩
    · exact TauCeti.comp_mem_differentialOperators hD δ.mem_differentialOperators_one
    · rw [LinearMap.comp_apply, Derivation.coeFn_coe, hDP, Function.iterate_succ_apply]

/-- Over any commutative ring `K` and any index set `σ`, the transverse `z`-derivative ideal
`TschirnhausContact.zDerivIdeal k I` is contained in Grothendieck's differential-operator ideal
`DerivativeIdeal.derivIdeal K k I` (`\label{prop:mcb_main_deriv_unification}`,
`\label{def:mcb_deriv_grothendieck}`). -/
theorem zDerivIdeal_le_derivIdeal {σ K : Type*} [CommRing K] (k : ℕ)
    (I : Ideal (MvPolynomial (Option σ) K)) :
    TschirnhausContact.zDerivIdeal k I ≤ DerivativeIdeal.derivIdeal K k I := by
  change Ideal.span {Q | ∃ j ≤ k, ∃ P ∈ I,
      Q = (MvPolynomial.pderiv (none : Option σ))^[j] P} ≤
    DerivativeIdeal.derivIdeal K k I
  rw [Ideal.span_le]
  rintro Q ⟨j, hj, P, hP, rfl⟩
  obtain ⟨D, hD, hDP⟩ :=
    derivation_iterate_mem_diffOps (MvPolynomial.pderiv (R := K) (none : Option σ)) j
  rw [← hDP P]
  exact DerivativeIdeal.apply_mem_derivIdeal (TauCeti.differentialOperators_mono hj hD) hP

/-- Over any commutative `R`-algebra `A`, the `k`-th iterated `R`-derivation ideal
`EtaleBaseChange.iterDerivIdeal R k I` is contained in `DerivativeIdeal.derivIdeal R k I`
(`\label{prop:mcb_main_deriv_unification}`, `\label{prop:mcb_deriv_calculus}`,
`\label{def:mcb_etale_deriv_ideals}`, `\label{prop:mcb_etale_deriv_calculus}`). -/
theorem iterDerivIdeal_le_derivIdeal (R : Type*) {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (k : ℕ) (I : Ideal A) :
    EtaleBaseChange.iterDerivIdeal R k I ≤ DerivativeIdeal.derivIdeal R k I := by
  induction k with
  | zero =>
    rw [EtaleBaseChange.iterDerivIdeal_zero, DerivativeIdeal.derivIdeal_zero]
  | succ k ih =>
    rw [EtaleBaseChange.iterDerivIdeal_succ]
    have hfirst : EtaleBaseChange.firstDerivIdeal R (EtaleBaseChange.iterDerivIdeal R k I) ≤
        DerivativeIdeal.derivIdeal R 1 (DerivativeIdeal.derivIdeal R k I) := by
      rw [EtaleBaseChange.firstDerivIdeal_le_iff]
      refine ⟨ih.trans (DerivativeIdeal.le_derivIdeal R 1 _), fun D f hf ↦ ?_⟩
      exact DerivativeIdeal.derivation_apply_mem_derivIdeal_one D (ih hf)
    have hadd : 1 + k = k + 1 := Nat.add_comm 1 k
    exact hfirst.trans (hadd ▸ DerivativeIdeal.derivIdeal_derivIdeal_le R 1 k I)

private lemma pderivMultiIndex_mem_iterDerivIdeal {τ : Type*} [Fintype τ] (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial τ K)) :
    ∀ (k : ℕ) (α : τ → ℕ), (∑ i, α i) ≤ k → ∀ f ∈ I,
      DerivativeIdeal.pderivMultiIndex K α f ∈ EtaleBaseChange.iterDerivIdeal K k I
  | 0, α, hα, f, hf => by
    have hzero : α = 0 := funext fun i ↦
      Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα)
    subst hzero
    simpa only [DerivativeIdeal.pderivMultiIndex_zero, one_apply_eq_self,
      EtaleBaseChange.iterDerivIdeal_zero] using hf
  | k + 1, α, hα, f, hf => by
    classical
    by_cases hsum0 : (∑ i, α i) = 0
    · exact EtaleBaseChange.iterDerivIdeal_mono_left (Nat.zero_le (k + 1)) I
        (pderivMultiIndex_mem_iterDerivIdeal K I 0 α hsum0.le f hf)
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : τ, α i₀ ≠ 0 := by
        by_contra! hc
        exact hsum0 (by simp [hc])
      let α' : τ → ℕ := α - Pi.single i₀ 1
      have hle : Pi.single i₀ 1 ≤ α := fun l ↦ by
        rcases eq_or_ne l i₀ with rfl | hne
        · simpa using Nat.one_le_iff_ne_zero.mpr hi₀
        · simp [hne]
      have hsplit : α = Pi.single i₀ 1 + α' := by
        dsimp only [α']
        rw [add_comm]
        exact (tsub_add_cancel_of_le hle).symm
      have hsum' : (∑ i, α' i) ≤ k := by
        have h1 : (∑ i, α i) = 1 + ∑ i, α' i := by
          conv_lhs => rw [hsplit]
          simp [Pi.add_apply, Finset.sum_add_distrib]
        omega
      rw [hsplit, DerivativeIdeal.pderivMultiIndex_add, DerivativeIdeal.pderivMultiIndex_single,
        pow_one, mul_apply_eq_comp, Derivation.coeFn_coe, EtaleBaseChange.iterDerivIdeal_succ]
      exact EtaleBaseChange.derivation_apply_mem_firstDerivIdeal (MvPolynomial.pderiv i₀)
        (pderivMultiIndex_mem_iterDerivIdeal K I k α' hsum' f hf)

/-- Over any commutative ring `K` and finite index set `τ`, `DerivativeIdeal.coordDerivIdeal K k I`
is contained in `EtaleBaseChange.iterDerivIdeal K k I`
(`\label{prop:mcb_main_deriv_unification}`, `\label{def:mcb_deriv_coord}`). -/
theorem coordDerivIdeal_le_iterDerivIdeal {τ : Type*} [Fintype τ] (K : Type*) [CommRing K]
    (k : ℕ) (I : Ideal (MvPolynomial τ K)) :
    DerivativeIdeal.coordDerivIdeal K k I ≤ EtaleBaseChange.iterDerivIdeal K k I := by
  rw [DerivativeIdeal.coordDerivIdeal_def, Ideal.span_le]
  rintro _ ⟨α, hα, f, hf, rfl⟩
  exact pderivMultiIndex_mem_iterDerivIdeal K I k α hα f hf

/-- **Three-way coincidence of derivative ideals in characteristic zero**: over a field `K` of
characteristic zero and finite `τ`, `iterDerivIdeal`, `derivIdeal`, and `coordDerivIdeal` coincide
on `MvPolynomial τ K` (`\label{prop:mcb_main_deriv_unification}`, `\label{thm:mcb_deriv_coord_eq}`).
-/
theorem iterDerivIdeal_eq_derivIdeal_mvPolynomial {τ : Type*} [Fintype τ] (K : Type*)
    [Field K] [CharZero K] (k : ℕ) (J : Ideal (MvPolynomial τ K)) :
    EtaleBaseChange.iterDerivIdeal K k J = DerivativeIdeal.derivIdeal K k J ∧
      EtaleBaseChange.iterDerivIdeal K k J = DerivativeIdeal.coordDerivIdeal K k J := by
  have heq := DerivativeIdeal.coordDerivIdeal_eq_derivIdeal K k J
  have h1 : EtaleBaseChange.iterDerivIdeal K k J = DerivativeIdeal.derivIdeal K k J :=
    le_antisymm (iterDerivIdeal_le_derivIdeal K k J)
      (heq ▸ coordDerivIdeal_le_iterDerivIdeal K k J)
  exact ⟨h1, h1.trans heq.symm⟩

/-- Along any formally étale `MvPolynomial τ K`-algebra `B` in characteristic zero (`[Finite τ]`),
Grothendieck's differential-operator ideal extends to the iterated derivation ideal on `B`
(`\label{prop:mcb_main_deriv_unification}`, `\label{thm:mcb_etale_formally_etale_comm}`). -/
theorem map_derivIdeal_mvPolynomial_of_formallyEtale {τ : Type*} [Finite τ] (K : Type*)
    [Field K] [CharZero K] {B : Type*} [CommRing B] [Algebra K B] [Algebra (MvPolynomial τ K) B]
    [IsScalarTower K (MvPolynomial τ K) B] [Algebra.FormallyEtale (MvPolynomial τ K) B]
    (k : ℕ) (J : Ideal (MvPolynomial τ K)) :
    (DerivativeIdeal.derivIdeal K k J).map (algebraMap (MvPolynomial τ K) B) =
      EtaleBaseChange.iterDerivIdeal K k (J.map (algebraMap (MvPolynomial τ K) B)) := by
  cases nonempty_fintype τ
  rw [← (iterDerivIdeal_eq_derivIdeal_mvPolynomial K k J).1]
  exact EtaleBaseChange.map_iterDerivIdeal_eq_of_smooth k J

/-- For any relative normal crossings chart `c : TauCeti.SmoothPair.AlgebraicChart K σ I` over a
field `K`, Grothendieck's `c.r`-th differential-operator ideal exhausts `R` (`⊤`) and bounds prime
vanishing orders by `c.r` (`\label{prop:mcb_main_deriv_unification}`,
`\label{prop:mcb_etale_algebraic_chart}`). -/
theorem algebraicChart_derivIdeal_eq_top {K R : Type*} [Field K] [CommRing R] {σ : K →+* R}
    {I : Ideal R} (c : TauCeti.SmoothPair.AlgebraicChart K σ I) :
    let _ : Algebra K R := σ.toAlgebra
    DerivativeIdeal.derivIdeal K c.r I = ⊤ ∧ ∀ p : PrimeSpectrum R, I.orderAt p ≤ c.r := by
  let _ : Algebra K R := σ.toAlgebra
  have htop : DerivativeIdeal.derivIdeal K c.r I = ⊤ :=
    top_unique ((EtaleBaseChange.algebraicChart_iterDerivIdeal_eq_top c).symm.trans_le
      (iterDerivIdeal_le_derivIdeal K c.r I))
  exact ⟨htop, EtaleBaseChange.algebraicChart_orderAt_le_r c⟩

/-- Over any field `K`, membership of `a : τ → K` in `TschirnhausContact.ratSingLocus I b` is
equivalent to `(b : ℕ∞) ≤ I.orderAt (DerivativeIdeal.pointPrime K a)`
(`\label{prop:mcb_main_deriv_unification}`, `\label{thm:mcb_deriv_char_zero}`). -/
theorem mem_ratSingLocus_iff_le_orderAt_pointPrime {τ K : Type*} [Field K]
    (I : Ideal (MvPolynomial τ K)) (b : ℕ) (a : τ → K) :
    a ∈ TschirnhausContact.ratSingLocus I b ↔
      (b : ℕ∞) ≤ I.orderAt (DerivativeIdeal.pointPrime K a) := by
  rw [TschirnhausContact.mem_ratSingLocus_iff, DerivativeIdeal.natCast_le_orderAt_pointPrime_iff]
  refine ⟨fun h P hP ↦ (DerivativeIdeal.mem_pointMaximalIdeal_pow_iff_le_orderAt K a b P).mpr
    (h P hP), fun h P hP ↦ (DerivativeIdeal.mem_pointMaximalIdeal_pow_iff_le_orderAt K a b P).mp
      (h hP)⟩

/-- Over any field `K`, `TschirnhausContact.ratSingLocus I b` equals the prime-localization
rational singular locus of `⟨I, b⟩ : DerivativeIdeal.MarkedPolyIdeal τ K`
(`\label{prop:mcb_main_deriv_unification}`, `\label{prop:mcb_deriv_marked_sing}`). -/
theorem ratSingLocus_eq_rationalSingularSet {τ K : Type*} [Field K]
    (I : Ideal (MvPolynomial τ K)) (b : ℕ) :
    TschirnhausContact.ratSingLocus I b =
      (⟨I, b⟩ : DerivativeIdeal.MarkedPolyIdeal τ K).rationalSingularSet := by
  ext a
  exact mem_ratSingLocus_iff_le_orderAt_pointPrime I b a

/-- Dictionary equality `M.singLocus = (toDerivMarkedIdeal M).rationalSingularSet` over any field
`K` (`\label{prop:mcb_main_deriv_unification}`). -/
theorem singLocus_eq_rationalSingularSet_toDerivMarkedIdeal {τ K : Type*} [Field K]
    (M : TschirnhausContact.MarkedPolyIdeal τ K) :
    M.singLocus = (toDerivMarkedIdeal M).rationalSingularSet :=
  ratSingLocus_eq_rationalSingularSet M.ideal M.mult

/-- **Differential-operator exhaustion for Weierstrass polynomials**: over `[Field K] [CharZero K]`,
if `f` is Weierstrass of order `b ≥ 1`, then `derivIdeal K b ⟨Ψ⁻¹(f)⟩ = ⊤`
(`\label{thm:mcb_main_grothendieck_tschirnhaus}`, `\label{thm:mcb_tsch_tschirnhaus_centering}`). -/
theorem derivIdeal_weierstrass_eq_top {σ K : Type*} [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f) :
    DerivativeIdeal.derivIdeal K b
      (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) = ⊤ := by
  rcases (TschirnhausContact.isWeierstrassOfOrder_iff.mp hw) with ⟨hb, hmon, hdeg⟩
  let F := (MvPolynomial.optionEquivLeft K σ).symm f
  have hiter_poly :
      Polynomial.derivative^[b] f = Polynomial.C (b.factorial : MvPolynomial σ K) := by
    have h1 : b = 1 + (b - 1) := by omega
    conv_lhs => rw [h1]
    rw [Function.iterate_add_apply, Function.iterate_one,
      TschirnhausContact.iterDerivZ_sub_one_of_monic hmon hdeg hb, map_add,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
  have hiter_mv : (MvPolynomial.pderiv (none : Option σ))^[b] F =
      MvPolynomial.C (b.factorial : K) := by
    apply (MvPolynomial.optionEquivLeft K σ).injective
    rw [TschirnhausContact.optionEquivLeft_iter_pderiv_none, AlgEquiv.apply_symm_apply, hiter_poly]
    simp
  have hmem : MvPolynomial.C (σ := Option σ) (b.factorial : K) ∈
      DerivativeIdeal.derivIdeal K b (Ideal.span {F}) := by
    rw [← hiter_mv]
    exact zDerivIdeal_le_derivIdeal b _
      (TschirnhausContact.iter_pderiv_none_mem_zDerivIdeal le_rfl
        (Ideal.subset_span (Set.mem_singleton F)))
  rw [Ideal.eq_top_iff_one]
  have hne : (b.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hmul := (DerivativeIdeal.derivIdeal K b (Ideal.span {F})).mul_mem_left
    (MvPolynomial.C (b.factorial : K)⁻¹) hmem
  rwa [← map_mul, inv_mul_cancel₀ hne, map_one] at hmul

/-- At **every** prime ideal `p : PrimeSpectrum (MvPolynomial (Option σ) K)`, a Weierstrass
polynomial of order `b ≥ 1` in characteristic zero has `orderAt p ≤ b`
(`\label{thm:mcb_main_grothendieck_tschirnhaus}`, `\label{thm:mcb_deriv_order_drop}`). -/
theorem orderAt_weierstrass_le_mult {σ K : Type*} [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f)
    (p : PrimeSpectrum (MvPolynomial (Option σ) K)) :
    (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}).orderAt p ≤ b := by
  have hdrop := DerivativeIdeal.orderAt_le_orderAt_derivIdeal_add K b
    (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) p
  rw [derivIdeal_weierstrass_eq_top hw, Ideal.orderAt_top, zero_add] at hdrop
  exact hdrop

/-- For a Weierstrass polynomial `f` of order `b ≥ 1` in characteristic zero (`[Fintype σ]`), its
embedded Tschirnhaus coordinate lies in both `derivIdeal K (b - 1)` and `coordDerivIdeal K (b - 1)`
(`\label{thm:mcb_main_grothendieck_tschirnhaus}`, `\label{thm:mcb_tsch_existence_containment}`). -/
theorem tschirnhausCoord_mem_derivIdeal_and_coordDerivIdeal {σ : Type*} [Fintype σ] {K : Type*}
    [Field K] [CharZero K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f) :
    let F := (MvPolynomial.optionEquivLeft K σ).symm f
    let h_f := (grothendieckTschirnhausContact hw).carrier
    h_f ∈ DerivativeIdeal.derivIdeal K (b - 1) (Ideal.span {F}) ∧
      h_f ∈ DerivativeIdeal.coordDerivIdeal K (b - 1) (Ideal.span {F}) := by
  intro F h_f
  have hmem : h_f ∈ DerivativeIdeal.derivIdeal K (b - 1) (Ideal.span {F}) :=
    zDerivIdeal_le_derivIdeal (b - 1) (Ideal.span {F})
      (grothendieckTschirnhausContact hw).carrier_mem_zDerivIdeal
  refine ⟨hmem, ?_⟩
  rwa [DerivativeIdeal.coordDerivIdeal_eq_derivIdeal]

/-- At every rational zero `x ∈ ratZeroLocus h_f`, the Tschirnhaus carrier `h_f` has exact Taylor
vanishing order `1` and exact prime-localization vanishing order `1`
(`\label{thm:mcb_main_grothendieck_tschirnhaus}`). -/
theorem orderAt_pointPrime_tschirnhausCoord_eq_one {σ : Type u} {K : Type v} [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f) {x : Option σ → K}
    (hx : x ∈ TschirnhausContact.ratZeroLocus (grothendieckTschirnhausContact hw).carrier) :
    let h_f := (grothendieckTschirnhausContact hw).carrier
    h_f.orderAt x = 1 ∧ (Ideal.span {h_f}).orderAt (DerivativeIdeal.pointPrime K x) = 1 := by
  intro h_f
  have hord1 : h_f.orderAt x = 1 := (grothendieckTschirnhausContact hw).orderAt_carrier_eq_one hx
  refine ⟨hord1, le_antisymm ?_ ?_⟩
  · by_contra hgt
    have hge2 : ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {h_f}).orderAt (DerivativeIdeal.pointPrime K x) :=
      Order.add_one_le_of_lt (not_le.mp hgt)
    rw [DerivativeIdeal.natCast_le_orderAt_pointPrime_iff, Ideal.span_singleton_le_iff_mem,
      DerivativeIdeal.mem_pointMaximalIdeal_pow_iff_le_orderAt, hord1] at hge2
    exact absurd hge2 (by decide)
  · change ((1 : ℕ) : ℕ∞) ≤ (Ideal.span {h_f}).orderAt (DerivativeIdeal.pointPrime K x)
    rw [DerivativeIdeal.natCast_le_orderAt_pointPrime_iff, Ideal.span_singleton_le_iff_mem,
      DerivativeIdeal.mem_pointMaximalIdeal_pow_iff_le_orderAt, hord1]
    exact le_rfl

/-- At every rational singular point `x ∈ (weierstrassDerivMarked f b).rationalSingularSet`, `x`
lies on `V_rat(h_f)`, `⟨F⟩` has exact prime-localization order `b`, and `derivIdeal K (b - 1) ⟨F⟩`
has exact prime-localization order `1` (`\label{thm:mcb_main_grothendieck_tschirnhaus}`). -/
theorem exact_order_and_containment_on_weierstrassSing {σ : Type u} [Finite σ] {K : Type v}
    [Field K] [CharZero K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f) {x : Option σ → K}
    (hx : x ∈ (weierstrassDerivMarked f b).rationalSingularSet) :
    let F := (MvPolynomial.optionEquivLeft K σ).symm f
    x ∈ TschirnhausContact.ratZeroLocus (grothendieckTschirnhausContact hw).carrier ∧
      (Ideal.span {F}).orderAt (DerivativeIdeal.pointPrime K x) = b ∧
      (DerivativeIdeal.derivIdeal K (b - 1) (Ideal.span {F})).orderAt
        (DerivativeIdeal.pointPrime K x) = 1 := by
  cases nonempty_fintype σ
  intro F
  have hrat : x ∈ TschirnhausContact.ratSingLocus (Ideal.span {F}) b :=
    (mem_ratSingLocus_iff_le_orderAt_pointPrime (Ideal.span {F}) b x).mpr hx
  have hz : x ∈ TschirnhausContact.ratZeroLocus (grothendieckTschirnhausContact hw).carrier :=
    (grothendieckTschirnhausContact hw).singLocus_subset_zeroLocus hrat
  have hge : (b : ℕ∞) ≤ (Ideal.span {F}).orderAt (DerivativeIdeal.pointPrime K x) := hx
  have heq_b : (Ideal.span {F}).orderAt (DerivativeIdeal.pointPrime K x) = b :=
    le_antisymm (orderAt_weierstrass_le_mult hw _) hge
  have hb_pos : 0 < b := (TschirnhausContact.isWeierstrassOfOrder_iff.mp hw).1
  have hdrop : (DerivativeIdeal.derivIdeal K (b - 1) (Ideal.span {F})).orderAt
      (DerivativeIdeal.pointPrime K x) = 1 := by
    rw [DerivativeIdeal.orderAt_derivIdeal_pointPrime, heq_b]
    change ((b - (b - 1) : ℕ) : ℕ∞) = 1
    have hsub : b - (b - 1) = 1 := by omega
    rw [hsub, Nat.cast_one]
  exact ⟨hz, heq_b, hdrop⟩

/-- **Grothendieck–Tschirnhaus singular-locus dimension-reduction bijection** between the order-`b`
rational singular locus of `weierstrassDerivMarked f b` on `𝔸^{Option σ}_K` and the order-`b!`
rational singular locus of `coeffDerivMarked f b` on `𝔸^σ_K`
(`\label{thm:mcb_main_grothendieck_tschirnhaus}`, `\label{thm:mcb_tsch_coeff_locus_bijection}`). -/
def grothendieckTschirnhausSingEquiv {σ : Type u} {K : Type v} [Field K] [CharZero K]
    {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f) :
    ↥((weierstrassDerivMarked f b).rationalSingularSet) ≃
      ↥((coeffDerivMarked f b).rationalSingularSet) where
  toFun x :=
    ⟨fun s ↦ x.1 (some s), by
      have hdep := TschirnhausContact.isDepressedWeierstrass_tschirnhausCentered hw
      have hx : x.1 ∈
          TschirnhausContact.ratSingLocus
            (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b :=
        (mem_ratSingLocus_iff_le_orderAt_pointPrime _ b x.1).mpr x.2
      have hord := (TschirnhausContact.ratSingLocus_span_singleton _ b x.1).mp hx
      rw [TschirnhausContact.orderAt_weierstrass_eq_orderAt_centered,
        TschirnhausContact.depressedWeierstrass_orderAt_ge_iff hdep] at hord
      change (fun s ↦ x.1 (some s)) ∈ (toDerivMarkedIdeal _).rationalSingularSet
      rw [← singLocus_eq_rationalSingularSet_toDerivMarkedIdeal]
      exact (TschirnhausContact.mem_singLocus_coeffMarkedIdeal_iff _ b _).mpr hord.2⟩
  invFun y :=
    ⟨fun o ↦ Option.elim o (-MvPolynomial.eval y.1 (TschirnhausContact.tschirnhausShift f)) y.1, by
      have hdep := TschirnhausContact.isDepressedWeierstrass_tschirnhausCentered hw
      have hy : y.1 ∈
          (TschirnhausContact.coeffMarkedIdeal
            (TschirnhausContact.tschirnhausCentered f) b).singLocus := by
        rw [singLocus_eq_rationalSingularSet_toDerivMarkedIdeal]
        exact y.2
      apply (mem_ratSingLocus_iff_le_orderAt_pointPrime _ b _).mp
      rw [weierstrassDerivMarked_ideal, TschirnhausContact.ratSingLocus_span_singleton,
        TschirnhausContact.orderAt_weierstrass_eq_orderAt_centered]
      simp only [Option.elim_none, Option.elim_some, neg_add_cancel]
      rw [TschirnhausContact.depressedWeierstrass_orderAt_ge_iff hdep]
      exact ⟨rfl, (TschirnhausContact.mem_singLocus_coeffMarkedIdeal_iff _ b y.1).mp hy⟩⟩
  left_inv x := by
    have hdep := TschirnhausContact.isDepressedWeierstrass_tschirnhausCentered hw
    have hx : x.1 ∈
        TschirnhausContact.ratSingLocus
          (Ideal.span {(MvPolynomial.optionEquivLeft K σ).symm f}) b :=
      (mem_ratSingLocus_iff_le_orderAt_pointPrime _ b x.1).mpr x.2
    have hord := (TschirnhausContact.ratSingLocus_span_singleton _ b x.1).mp hx
    rw [TschirnhausContact.orderAt_weierstrass_eq_orderAt_centered,
      TschirnhausContact.depressedWeierstrass_orderAt_ge_iff hdep] at hord
    apply Subtype.ext
    ext o
    cases o with
    | none => exact (eq_neg_of_add_eq_zero_left hord.1).symm
    | some _ => rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Forward coordinate projection formula for `grothendieckTschirnhausSingEquiv`
(`\label{thm:mcb_main_grothendieck_tschirnhaus}`). -/
@[simp] theorem grothendieckTschirnhausSingEquiv_apply {σ : Type u} {K : Type v}
    [Field K] [CharZero K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f)
    (x : ↥((weierstrassDerivMarked f b).rationalSingularSet)) (s : σ) :
    (grothendieckTschirnhausSingEquiv hw x).1 s = x.1 (some s) := rfl

/-- Inverse Tschirnhaus section formula for `grothendieckTschirnhausSingEquiv`
(`\label{thm:mcb_main_grothendieck_tschirnhaus}`). -/
@[simp] theorem grothendieckTschirnhausSingEquiv_symm_apply {σ : Type u} {K : Type v}
    [Field K] [CharZero K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f)
    (y : ↥((coeffDerivMarked f b).rationalSingularSet)) (o : Option σ) :
    ((grothendieckTschirnhausSingEquiv hw).symm y).1 o =
      Option.elim o (-MvPolynomial.eval y.1 (TschirnhausContact.tschirnhausShift f)) y.1 := rfl

/-- **Grothendieck–Tschirnhaus Maximal Contact & Coefficient Reduction**: unifies `DerivativeIdeal`
and `TschirnhausContact` for any Weierstrass polynomial `f` of order `b ≥ 1` in characteristic zero
(`\label{thm:mcb_main_grothendieck_tschirnhaus}`). -/
theorem grothendieck_tschirnhaus_maximal_contact_reduction {σ : Type u} [Fintype σ] {K : Type v}
    [Field K] [CharZero K] {f : Polynomial (MvPolynomial σ K)} {b : ℕ}
    (hw : TschirnhausContact.IsWeierstrassOfOrder b f) :
    let F := (MvPolynomial.optionEquivLeft K σ).symm f
    let h_f := (grothendieckTschirnhausContact hw).carrier
    DerivativeIdeal.derivIdeal K (b - 1) (Ideal.span {F}) =
        DerivativeIdeal.coordDerivIdeal K (b - 1) (Ideal.span {F}) ∧
      h_f ∈ DerivativeIdeal.derivIdeal K (b - 1) (Ideal.span {F}) ∧
      (∀ x ∈ TschirnhausContact.ratZeroLocus h_f,
        (Ideal.span {h_f}).orderAt (DerivativeIdeal.pointPrime K x) = 1) ∧
      (weierstrassDerivMarked f b).rationalSingularSet ⊆ TschirnhausContact.ratZeroLocus h_f ∧
      (∀ x ∈ (weierstrassDerivMarked f b).rationalSingularSet,
        (DerivativeIdeal.derivIdeal K (b - 1) (Ideal.span {F})).orderAt
          (DerivativeIdeal.pointPrime K x) = 1) ∧
      Nonempty (↥((weierstrassDerivMarked f b).rationalSingularSet) ≃
        ↥((coeffDerivMarked f b).rationalSingularSet)) ∧
      Nonempty (↥(TschirnhausContact.ratSingLocus (Ideal.span {F}) b) ≃
        ↥((TschirnhausContact.coeffMarkedIdeal
          (TschirnhausContact.tschirnhausCentered f) b).singLocus)) := by
  intro F h_f
  refine ⟨(DerivativeIdeal.coordDerivIdeal_eq_derivIdeal K (b - 1) (Ideal.span {F})).symm,
    (tschirnhausCoord_mem_derivIdeal_and_coordDerivIdeal hw).1,
    fun x hx ↦ (orderAt_pointPrime_tschirnhausCoord_eq_one hw hx).2,
    fun x hx ↦ (exact_order_and_containment_on_weierstrassSing hw hx).1,
    fun x hx ↦ (exact_order_and_containment_on_weierstrassSing hw hx).2.2,
    ⟨grothendieckTschirnhausSingEquiv hw⟩, ⟨TschirnhausContact.weierstrassSingLocusEquiv hw⟩⟩

end GrothendieckTschirnhaus

/-! ### 2. Giraud Persistence & Marked-Equivalence Across Smooth-Center Blowup Charts -/

section ChartAtlasPersistence

/-- A *depressed Weierstrass blowup presentation* on `𝔸^n_K = Spec K[X_0, …, X_{n-1}]` along the
smooth coordinate center `C = ⟨X_0, …, X_{r-1}⟩` (`r ≤ n`) with maximal-contact coordinate `X_h`
and multiplicity threshold `mult ≥ 1` (`\label{def:mcb_main_weierstrass_presentation}`,
`\label{def:mcb_bltr_weierstrass_chart}`). -/
structure WeierstrassBlowupPresentation (K : Type u) [Field K] (n r : ℕ) where
  /-- Coordinate center dimension bound `r ≤ n`. -/
  hr : r ≤ n
  /-- Index `hIdx : Fin r` of the maximal-contact hyperplane `H = V(X_{hIdx})`. -/
  hIdx : Fin r
  /-- Marked multiplicity threshold `b ≥ 1`. -/
  mult : ℕ
  /-- Positivity `1 ≤ mult`. -/
  one_le_mult : 1 ≤ mult
  /-- Coefficient sequence `a_0, …, a_{b-1} ∈ K[X_0, …, X_{n-1}]`. -/
  coeff : ℕ → MvPolynomial (Fin n) K
  /-- Depressed Weierstrass condition (`d_{hIdx} = 0`, `a_k ∈ C^{b - k}`, and `a_{b - 1} = 0`). -/
  isDepressed : BlowupTransform.IsDepressedWeierstrassAlongCenter K hr hIdx mult coeff

namespace WeierstrassBlowupPresentation
variable {K : Type u} [Field K] {n r : ℕ} (P : WeierstrassBlowupPresentation K n r)
/-- Ambient depressed Weierstrass polynomial `X_h^b + ∑_{k < b} a_k X_h^k` of `P`
(`\label{def:mcb_main_weierstrass_presentation}`). -/
def poly : MvPolynomial (Fin n) K :=
  BlowupTransform.weierstrassPoly K P.hr P.hIdx P.mult P.coeff

/-- Scheme-theoretic marked ideal `(⟨P.poly⟩~, P.mult)` on `Spec (.of (MvPolynomial (Fin n) K))`
(`\label{def:mcb_main_weierstrass_presentation}`). -/
def markedIdeal : MarkedIdeal (Spec (.of (MvPolynomial (Fin n) K))) :=
  ⟨Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span {P.poly}).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv.hom), P.mult⟩

/-- Smooth coordinate center ideal sheaf `C~` on `Spec (.of (MvPolynomial (Fin n) K))`
(`\label{def:mcb_main_weierstrass_presentation}`). -/
def centerSheaf : (Spec (.of (MvPolynomial (Fin n) K))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((coordCenterIdeal K P.hr).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) K))).inv.hom)

/-- Positive rescaling exponent `(b - 1)!` (`\label{def:mcb_main_weierstrass_presentation}`). -/
def factorialScale : ℕ := (P.mult - 1).factorial

/-- Positivity `0 < P.factorialScale` (`\label{def:mcb_main_weierstrass_presentation}`). -/
theorem factorialScale_pos : 0 < P.factorialScale := Nat.factorial_pos (P.mult - 1)

/-- The `(b - 1)!`-rescaled marked ideal `rescalePow P.markedIdeal (b - 1)!` of multiplicity `b!`
(`\label{def:mcb_main_weierstrass_presentation}`, `\label{def:mcb_mres_equivalence_rescaling}`). -/
def factorialMarkedIdeal : MarkedIdeal (Spec (.of (MvPolynomial (Fin n) K))) :=
  MarkedRescaling.rescalePow P.markedIdeal P.factorialScale

/-- `P.factorialMarkedIdeal` has marking multiplicity `P.mult.factorial`
(`\label{def:mcb_main_weierstrass_presentation}`). -/
@[simp] theorem factorialMarkedIdeal_mult :
    P.factorialMarkedIdeal.mult = P.mult.factorial := by
  change (P.mult - 1).factorial * P.mult = P.mult.factorial
  rw [Nat.mul_comm]
  exact Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp P.one_le_mult)
end WeierstrassBlowupPresentation

/-- Transverse polynomial projection sending `(x₀, b, a')` on `MvPolynomial (Fin n) K` to the monic
degree-`b` polynomial `z^b + ∑_{k < b} π_{x₀}(a'_k) z^k` over `MvPolynomial {i // i ≠ x₀} K`
(`\label{def:mcb_main_weierstrass_presentation}`). -/
def weierstrassPolyToOptionPoly {K : Type u} [CommRing K] {n : ℕ} (x₀ : Fin n) (b : ℕ)
    (a' : ℕ → MvPolynomial (Fin n) K) :
    Polynomial (MvPolynomial {i : Fin n // i ≠ x₀} K) :=
  let π : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial {i : Fin n // i ≠ x₀} K :=
    MvPolynomial.aeval fun i : Fin n ↦
      if h : i = x₀ then 0 else MvPolynomial.X ⟨i, h⟩
  Polynomial.X ^ b + ∑ k ∈ Finset.range b, Polynomial.C (π (a' k)) * Polynomial.X ^ k

private lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X])
    (m : ℕ) : (∑ k ∈ s, g k).coeff m = ∑ k ∈ s, (g k).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih => rw [Finset.sum_insert hks, Polynomial.coeff_add, ih, Finset.sum_insert hks]

/-- Whenever `1 ≤ b` and `a' (b - 1) = 0` over a field `K`, `weierstrassPolyToOptionPoly x₀ b a'`
satisfies `TschirnhausContact.IsDepressedWeierstrass b`
(`\label{thm:mcb_main_chart_atlas_persistence}`). -/
theorem isDepressedWeierstrass_weierstrassPolyToOptionPoly {K : Type u} [Field K] {n : ℕ}
    (x₀ : Fin n) {b : ℕ} (hb : 1 ≤ b) {a' : ℕ → MvPolynomial (Fin n) K}
    (hdep : a' (b - 1) = 0) :
    TschirnhausContact.IsDepressedWeierstrass b (weierstrassPolyToOptionPoly x₀ b a') := by
  let π : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial {i : Fin n // i ≠ x₀} K :=
    MvPolynomial.aeval fun i : Fin n ↦
      if h : i = x₀ then 0 else MvPolynomial.X ⟨i, h⟩
  let tail : Polynomial (MvPolynomial {i : Fin n // i ≠ x₀} K) :=
    ∑ k ∈ Finset.range b, Polynomial.C (π (a' k)) * Polynomial.X ^ k
  have hdeg_lt : tail.degree < (b : WithBot ℕ) := by
    refine (Polynomial.degree_lt_iff_coeff_zero tail b).mpr fun m hm ↦ ?_
    dsimp only [tail]
    rw [coeff_finset_sum_poly]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < m := (Finset.mem_range.mp hk).trans_le hm
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hklt.ne'), mul_zero]
  have hmon : (Polynomial.X ^ b + tail).Monic := Polynomial.monic_X_pow_add hdeg_lt
  have hnat : (Polynomial.X ^ b + tail).natDegree = b := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow b
    · rw [Polynomial.natDegree_X_pow]
      by_cases htail0 : tail = 0
      · rw [htail0, Polynomial.natDegree_zero]
        exact hb
      · rw [Polynomial.degree_eq_natDegree htail0] at hdeg_lt
        exact WithBot.coe_lt_coe.mp hdeg_lt
  have hcoeff : (Polynomial.X ^ b + tail).coeff (b - 1) = 0 := by
    have hb_ne : b - 1 ≠ b := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq hb_ne), zero_add]
    dsimp only [tail]
    rw [coeff_finset_sum_poly]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hkb
    · subst hkb
      rw [hdep, map_zero, zero_mul]
    · rw [mul_zero]
  rw [TschirnhausContact.isDepressedWeierstrass_iff, TschirnhausContact.isWeierstrassOfOrder_iff]
  exact ⟨⟨hb, hmon, hnat⟩, hcoeff⟩

namespace WeierstrassBlowupPresentation

/-- **Transverse chart `D_+(X_h)` theorem**: on `B_h`, the `1`-controlled transform of `⟨X_h⟩` is
`⊤`, Giraud's Euler operator sends `weierstrassChartZeroTransform` to `(-1)^(b - 1) * b!`, and the
`b`-controlled transform has `orderAt q < b` at every prime `q`
(`\label{thm:mcb_main_chart_atlas_persistence}`, `\label{thm:mcb_bltr_giraud_chart_zero}`). -/
theorem chart_self_persistence_and_drop {K : Type u} [Field K] [CharZero K] {n r : ℕ}
    (P : WeierstrassBlowupPresentation K n r) :
    let B := (coordCenterIdeal K P.hr).affineBlowup
      (MvPolynomial.X (R := K) (Fin.castLE P.hr P.hIdx))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE P.hr P.hIdx)))
    let f₀ := BlowupTransform.weierstrassChartZeroTransform K P.hr P.hIdx P.mult P.coeff
    (((Ideal.span {MvPolynomial.X (R := K) (Fin.castLE P.hr P.hIdx)}).map
        (algebraMap (MvPolynomial (Fin n) K) B)).colon
          ((coordCenterIdeal K P.hr).map (algebraMap (MvPolynomial (Fin n) K) B) : Set B)) = ⊤ ∧
      BlowupTransform.chartZeroEulerOp K P.hr P.hIdx P.mult f₀ =
        ((-1 : K) ^ (P.mult - 1) * (P.mult.factorial : K)) • 1 ∧
      ∀ q : PrimeSpectrum B,
        (((Ideal.span {P.poly}).map (algebraMap (MvPolynomial (Fin n) K) B)).colon
          ((((coordCenterIdeal K P.hr).map (algebraMap (MvPolynomial (Fin n) K) B)) ^ P.mult :
            Ideal B) : Set B)).orderAt q < P.mult :=
  ⟨BlowupTransform.controlledTransform_hyperplane_chart_self K P.hr P.hIdx,
   BlowupTransform.chartZeroEulerOp_weierstrassChartZeroTransform K P.hr P.hIdx P.one_le_mult
     P.isDepressed,
   BlowupTransform.orderAt_controlledTransform_chart_self_lt K P.hr P.hIdx P.one_le_mult
     P.isDepressed⟩

/-- **Strict-transform chart `D_+(X_j)` (`j ≠ hIdx`) theorem**: the transformed polynomial `f_j`
remains depressed Weierstrass of order `b`, satisfies `(∂_{X_h})^{[b - 1]} f_j = b! • X_h`, and
confines all primes of `orderAt ≥ b` on `B_j` to the strict-transform hyperplane
(`\label{thm:mcb_main_chart_atlas_persistence}`,
`\label{thm:mcb_bltr_maximal_contact_persistence}`). -/
theorem chart_ne_depressed_persistence {K : Type u} [Field K] [CharZero K] {n r : ℕ}
    (P : WeierstrassBlowupPresentation K n r) (j : Fin r) (hj : j ≠ P.hIdx) :
    let B := (coordCenterIdeal K P.hr).affineBlowup
      (MvPolynomial.X (R := K) (Fin.castLE P.hr j))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE P.hr j)))
    let a_j := BlowupTransform.weierstrassChartCoeff K P.hr j P.mult P.coeff
    let f_j := BlowupTransform.weierstrassPoly K P.hr P.hIdx P.mult a_j
    TschirnhausContact.IsDepressedWeierstrass P.mult
        (weierstrassPolyToOptionPoly (Fin.castLE P.hr P.hIdx) P.mult a_j) ∧
      (MvPolynomial.pderiv (Fin.castLE P.hr P.hIdx))^[P.mult - 1] f_j =
        (P.mult.factorial : K) • MvPolynomial.X (Fin.castLE P.hr P.hIdx) ∧
      (((Ideal.span {P.poly}).map (algebraMap (MvPolynomial (Fin n) K) B)).colon
        ((((coordCenterIdeal K P.hr).map (algebraMap (MvPolynomial (Fin n) K) B)) ^ P.mult :
          Ideal B) : Set B)) = Ideal.span {coordBlowupAlgEquiv K P.hr j f_j} ∧
      ∀ q : PrimeSpectrum B,
        (P.mult : ℕ∞) ≤ (((Ideal.span {P.poly}).map (algebraMap (MvPolynomial (Fin n) K) B)).colon
          ((((coordCenterIdeal K P.hr).map (algebraMap (MvPolynomial (Fin n) K) B)) ^ P.mult :
            Ideal B) : Set B)).orderAt q →
        (((Ideal.span {MvPolynomial.X (R := K) (Fin.castLE P.hr P.hIdx)}).map
          (algebraMap (MvPolynomial (Fin n) K) B)).colon
            ((coordCenterIdeal K P.hr).map (algebraMap (MvPolynomial (Fin n) K) B) : Set B)) ≤
          q.asIdeal := by
  intro B a_j f_j
  obtain ⟨hindep, hdep⟩ :=
    BlowupTransform.weierstrassChartCoeff_indep_and_depressed K P.hr P.hIdx j hj P.mult
      P.isDepressed
  have hdw := (BlowupTransform.isDepressedWeierstrassAlongCenter_iff.mp P.isDepressed).1
  exact ⟨isDepressedWeierstrass_weierstrassPolyToOptionPoly _ P.one_le_mult hdep,
    BlowupTransform.iterate_pderiv_depressed_weierstrassPoly K P.hr P.hIdx P.one_le_mult hindep
      hdep,
    BlowupTransform.controlledTransform_weierstrassPoly_chart_ne K P.hr P.hIdx j hj P.mult hdw,
    BlowupTransform.orderAt_controlledTransform_chart_ne_mem_hyperplane K P.hr P.hIdx j hj
      P.one_le_mult P.isDepressed⟩

/-- `P.centerSheaf` is algebraically permissible for `P.markedIdeal` on `𝔸^n_K`
(`\label{thm:mcb_main_chart_atlas_persistence}`). -/
theorem isPermissibleCenter_markedIdeal {K : Type u} [Field K] {n r : ℕ}
    (P : WeierstrassBlowupPresentation K n r) :
    P.markedIdeal.IsPermissibleCenter P.centerSheaf := by
  let R := CommRingCat.of (MvPolynomial (Fin n) K)
  let φ := (Scheme.ΓSpecIso R).inv.hom
  have hdw := (BlowupTransform.isDepressedWeierstrassAlongCenter_iff.mp P.isDepressed).1
  have hf_mem : P.poly ∈ coordCenterIdeal K P.hr ^ P.mult :=
    BlowupTransform.weierstrassPoly_mem_coordCenterIdeal_pow K P.hr P.hIdx P.mult hdw
  rw [MarkedIdeal.isPermissibleCenter_iff]
  change Scheme.IdealSheafData.ofIdealTop ((Ideal.span {P.poly}).map φ) ≤
    Scheme.IdealSheafData.ofIdealTop ((coordCenterIdeal K P.hr).map φ) ^ P.mult
  rw [← Scheme.IdealSheafData.ofIdealTop_pow, ← Ideal.map_pow]
  intro U
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.map_mono (Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr hf_mem))

/-- `P.centerSheaf` is algebraically permissible for `P.factorialMarkedIdeal` of multiplicity `b!`
(`\label{thm:mcb_main_chart_atlas_persistence}`). -/
theorem isPermissibleCenter_factorialMarkedIdeal {K : Type u} [Field K] {n r : ℕ}
    (P : WeierstrassBlowupPresentation K n r) :
    P.factorialMarkedIdeal.IsPermissibleCenter P.centerSheaf :=
  MarkedRescaling.isPermissibleCenter_rescalePow P.isPermissibleCenter_markedIdeal P.factorialScale

/-- For every `k > 0`, `rescalePow P.markedIdeal k` commutes with `markedTransform P.centerSheaf`
and remains `MarkedEquivalent` to `P.markedIdeal.markedTransform P.centerSheaf`
(`\label{thm:mcb_main_chart_atlas_persistence}`,
`\label{thm:mcb_mres_cartier_transform_commutation}`). -/
theorem rescalePow_markedTransform_comm {K : Type u} [Field K] {n r : ℕ}
    (P : WeierstrassBlowupPresentation K n r) {k : ℕ} (hk : 0 < k) :
    (MarkedRescaling.rescalePow P.markedIdeal k).IsPermissibleCenter P.centerSheaf ∧
      (MarkedRescaling.rescalePow P.markedIdeal k).markedTransform P.centerSheaf =
        MarkedRescaling.rescalePow (P.markedIdeal.markedTransform P.centerSheaf) k ∧
      MarkedRescaling.MarkedEquivalent (P.markedIdeal.markedTransform P.centerSheaf)
        ((MarkedRescaling.rescalePow P.markedIdeal k).markedTransform P.centerSheaf) := by
  have hperm := P.isPermissibleCenter_markedIdeal
  have hpermk := MarkedRescaling.isPermissibleCenter_rescalePow hperm k
  have heqv := MarkedRescaling.markedEquivalent_rescalePow P.markedIdeal hk
  exact ⟨hpermk, MarkedRescaling.markedTransform_rescalePow_of_isPermissibleCenter hperm k,
    heqv.markedTransform_of_isPermissibleCenter hperm hpermk⟩

end WeierstrassBlowupPresentation

/-- **Complete Chart-Atlas Persistence of Maximal Contact & Rescaling**: combines transverse
Chart-`h` order drop, strict-transform Chart-`j` (`j ≠ h`) depressed maximal contact persistence,
and `b!`-rescaled scheme-theoretic blowup commutation
(`\label{thm:mcb_main_chart_atlas_persistence}`, `\label{prop:mcb_mres_rescaling_singular_locus}`).
-/
theorem complete_chart_atlas_persistence_of_maximal_contact {K : Type u} [Field K] [CharZero K]
    {n r : ℕ} (P : WeierstrassBlowupPresentation K n r) {Y : Scheme.{u}} [IsRegular Y]
    (N : MarkedIdeal Y) {k : ℕ} (hk : 0 < k) :
    let B_h := (coordCenterIdeal K P.hr).affineBlowup
      (MvPolynomial.X (R := K) (Fin.castLE P.hr P.hIdx))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE P.hr P.hIdx)))
    (∀ q : PrimeSpectrum B_h,
      (((Ideal.span {P.poly}).map (algebraMap (MvPolynomial (Fin n) K) B_h)).colon
        ((((coordCenterIdeal K P.hr).map (algebraMap (MvPolynomial (Fin n) K) B_h)) ^ P.mult :
          Ideal B_h) : Set B_h)).orderAt q < P.mult) ∧
    (∀ j : Fin r, j ≠ P.hIdx →
      TschirnhausContact.IsDepressedWeierstrass P.mult
        (weierstrassPolyToOptionPoly (Fin.castLE P.hr P.hIdx) P.mult
          (BlowupTransform.weierstrassChartCoeff K P.hr j P.mult P.coeff)) ∧
      let B_j := (coordCenterIdeal K P.hr).affineBlowup
        (MvPolynomial.X (R := K) (Fin.castLE P.hr j))
        (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE P.hr j)))
      ∀ q : PrimeSpectrum B_j,
        (P.mult : ℕ∞) ≤
          (((Ideal.span {P.poly}).map (algebraMap (MvPolynomial (Fin n) K) B_j)).colon
            ((((coordCenterIdeal K P.hr).map (algebraMap (MvPolynomial (Fin n) K) B_j)) ^ P.mult :
              Ideal B_j) : Set B_j)).orderAt q →
        (((Ideal.span {MvPolynomial.X (R := K) (Fin.castLE P.hr P.hIdx)}).map
          (algebraMap (MvPolynomial (Fin n) K) B_j)).colon
            ((coordCenterIdeal K P.hr).map (algebraMap (MvPolynomial (Fin n) K) B_j) : Set B_j)) ≤
          q.asIdeal) ∧
    P.factorialMarkedIdeal.mult = P.mult.factorial ∧
    P.factorialMarkedIdeal.markedTransform P.centerSheaf =
      MarkedRescaling.rescalePow (P.markedIdeal.markedTransform P.centerSheaf) P.factorialScale ∧
    ((MarkedRescaling.rescalePow N k).singularLocus = N.singularLocus ∧
      ((MarkedRescaling.rescalePow N k).IsResolved ↔ N.IsResolved)) :=
  ⟨P.chart_self_persistence_and_drop.2.2,
   fun j hj ↦ ⟨(P.chart_ne_depressed_persistence j hj).1,
     (P.chart_ne_depressed_persistence j hj).2.2.2⟩,
   P.factorialMarkedIdeal_mult,
   (P.rescalePow_markedTransform_comm P.factorialScale_pos).2.1,
   ⟨MarkedRescaling.singularLocus_rescalePow N hk,
     MarkedRescaling.isResolved_rescalePow_iff N hk⟩⟩

end ChartAtlasPersistence

/-! ### 3. Étale Cover Descent, Closed-Subscheme Restriction & Equivariant Blowup Towers -/

section EtaleDescentAndTowers

/-- For any flat morphism `g : Y ⟶ X`, the set-theoretic image of `C.blowupMap g` equals
`C.blowupToBase ⁻¹' Set.range g` via `FlatTransform.blowupBaseChangeIso`
(`\label{thm:mcb_main_etale_descent_and_towers}`, `\label{def:mcb_ftr_blowup_base_change}`). -/
theorem range_blowupMap_of_flat {Y X : Scheme.{u}} (C : X.IdealSheafData) (g : Y ⟶ X) [Flat g] :
    Set.range (C.blowupMap g) = C.blowupToBase ⁻¹' Set.range g := by
  ext z
  rw [← FlatTransform.blowupBaseChangeIso_hom_snd C g, ← Scheme.Pullback.range_snd]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(FlatTransform.blowupBaseChangeIso C g).hom y, ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨(FlatTransform.blowupBaseChangeIso C g).inv p, ?_⟩⟩
  · rwa [← Scheme.Hom.comp_apply]
  · rw [← Scheme.Hom.comp_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, hp]

/-- If `{u i : U i ⟶ X}` is a jointly surjective family of flat morphisms, then the lifted blowup
morphisms `{C.blowupMap (u i)}` jointly cover `C.blowup`
(`\label{thm:mcb_main_etale_descent_and_towers}`). -/
theorem iUnion_range_blowupMap_eq_univ {ι : Type*} {U : ι → Scheme.{u}} {X : Scheme.{u}}
    (C : X.IdealSheafData) (u : ∀ i, U i ⟶ X) [∀ i, Flat (u i)]
    (hcov : (⋃ i, Set.range (u i)) = Set.univ) :
    (⋃ i, Set.range (C.blowupMap (u i))) = Set.univ := by
  simp_rw [range_blowupMap_of_flat C (u _), ← Set.preimage_iUnion, hcov, Set.preimage_univ]

/-- **Post-blowup étale cover descent of `IsResolved`**: along a jointly surjective étale cover
`{u i : U i ⟶ X}`, `(M.markedTransform C).IsResolved` holds on `C.blowup` iff every local marked
transform `((M.comap (u i)).markedTransform (C.comap (u i))).IsResolved` holds
(`\label{thm:mcb_main_etale_descent_and_towers}`,
`\label{thm:mcb_ftr_flat_transform_and_etale_singular_locus}`). -/
theorem isResolved_markedTransform_iff_forall_comap_of_etale_cover {ι : Type*} {U : ι → Scheme.{u}}
    {X : Scheme.{u}} (M : MarkedIdeal X) (C : X.IdealSheafData) (u : ∀ i, U i ⟶ X)
    [∀ i, Etale (u i)] (hcov : (⋃ i, Set.range (u i)) = Set.univ) :
    (M.markedTransform C).IsResolved ↔
      ∀ i, ((M.comap (u i)).markedTransform (C.comap (u i))).IsResolved := by
  have hflat : ∀ i, Flat (u i) := fun i ↦ (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  have het_bl : ∀ i, Etale (C.blowupMap (u i)) := fun i ↦ FlatTransform.etale_blowupMap C (u i)
  have hstalk : ∀ i, EtaleBaseChange.IsStalkEtaleLike (C.blowupMap (u i)) := fun _ ↦ inferInstance
  have hcov_bl : (⋃ i, Set.range (C.blowupMap (u i))) = Set.univ :=
    iUnion_range_blowupMap_eq_univ C u hcov
  rw [EtaleBaseChange.isResolved_iff_forall_comap_of_iUnion_range_eq_univ (M.markedTransform C)
    (fun i ↦ C.blowupMap (u i)) hcov_bl]
  exact forall_congr' fun i ↦ by rw [FlatTransform.comap_markedTransform_blowupMap_of_flat]

/-- **Étale-Local Cover Descent & Base Change for Marked Blowups**: both center permissibility and
post-blowup resolution descend along jointly surjective étale covers and commute with cartesian
blowup base change (`\label{thm:mcb_main_etale_descent_and_towers}`,
`\label{prop:mcb_etale_local_order_laws}`, `\label{def:mcb_etale_stalk_etale_like}`,
`\label{thm:mcb_etale_marked_base_change}`). -/
theorem etale_cover_descent_permissible_and_markedTransform {ι : Type*} {U : ι → Scheme.{u}}
    {X : Scheme.{u}} (M : MarkedIdeal X) (C : X.IdealSheafData) (u : ∀ i, U i ⟶ X)
    [∀ i, Etale (u i)] (hcov : (⋃ i, Set.range (u i)) = Set.univ) :
    (M.IsPermissibleCenter C ↔
        ∀ i, (M.comap (u i)).IsPermissibleCenter (C.comap (u i))) ∧
      ((M.markedTransform C).IsResolved ↔
        ∀ i, ((M.comap (u i)).markedTransform (C.comap (u i))).IsResolved) ∧
      ∀ i, Nonempty ((C.comap (u i)).blowup ≅ pullback (u i) C.blowupToBase) := by
  have hflat : ∀ i, Flat (u i) := fun i ↦ (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  exact ⟨EtaleBaseChange.isPermissibleCenter_iff_forall_comap_of_iUnion_range_eq_univ M C u hcov,
    isResolved_markedTransform_iff_forall_comap_of_etale_cover M C u hcov,
    fun i ↦ ⟨FlatTransform.blowupBaseChangeIso C (u i)⟩⟩

/-- **Closed-Subscheme Restriction of Marked Transforms**: along any morphism `i_H : H ⟶ X` (in
particular a closed immersion of a maximal-contact hypersurface), Cartier divisibility
`C.totalTransform M.ideal ≤ E_C ^ M.mult` yields exact pullback commutation of `markedTransform`
and disjointness of `Set.range (C.blowupMap i_H)` from the ambient post-blowup singular locus
whenever the restricted marked transform is resolved
(`\label{thm:mcb_main_etale_descent_and_towers}`,
`\label{prop:mcb_ftr_blowup_map_and_permissible_pullback}`). -/
theorem closed_subscheme_restriction_markedTransform {H X : Scheme.{u}} (M : MarkedIdeal X)
    (C : X.IdealSheafData) (i_H : H ⟶ X)
    (hle : C.totalTransform M.ideal ≤ C.exceptionalIdealSheaf ^ M.mult) :
    (M.markedTransform C).comap (C.blowupMap i_H) =
        (M.comap i_H).markedTransform (C.comap i_H) ∧
      C.blowupMap i_H ⁻¹' (M.markedTransform C).singularLocus ⊆
        ((M.comap i_H).markedTransform (C.comap i_H)).singularLocus ∧
      (((M.comap i_H).markedTransform (C.comap i_H)).IsResolved →
        Disjoint (Set.range (C.blowupMap i_H)) (M.markedTransform C).singularLocus) := by
  have hcomm := FlatTransform.comap_markedTransform_blowupMap_of_totalTransform_le i_H hle
  have hpre : C.blowupMap i_H ⁻¹' (M.markedTransform C).singularLocus ⊆
      ((M.comap i_H).markedTransform (C.comap i_H)).singularLocus := by
    rw [← hcomm]
    exact EtaleBaseChange.preimage_singularLocus_subset_comap (M.markedTransform C)
      (C.blowupMap i_H)
  refine ⟨hcomm, hpre, fun hres ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨y, rfl⟩ hy_sing
  exact Set.eq_empty_iff_forall_notMem.mp (MarkedIdeal.isResolved_iff.mp hres) y (hpre hy_sing)

private lemma markedBlowupTower_rescalePow_aux {k : ℕ} {Z X : Scheme.{u}} {M : MarkedIdeal X}
    {f : Z ⟶ X} (ht : FlatBlowupPullback.MarkedBlowupTower k M f) (hreg : IsRegular Z)
    {m : ℕ} (hm : 0 < m) :
    FlatBlowupPullback.MarkedBlowupTower k (MarkedRescaling.rescalePow M m) f := by
  induction ht with
  | @zero Z₀ X₀ M₀ f₀ _ hres =>
    have : IsRegular Z₀ := hreg
    refine .zero (MarkedRescaling.rescalePow M₀ m) f₀ ?_
    rw [MarkedRescaling.comap_rescalePow]
    exact (MarkedRescaling.isResolved_rescalePow_iff (M₀.comap f₀) hm).mpr hres
  | @succ j Z₀ X₀ M₀ C hstep h hh ih =>
    have hstep_m : FlatBlowupPullback.MarkedBlowupStep (MarkedRescaling.rescalePow M₀ m) C := by
      rw [FlatBlowupPullback.markedBlowupStep_iff]
      exact ⟨MarkedRescaling.isPermissibleCenter_rescalePow hstep.isPermissibleCenter m,
        hstep.isModification_blowupToBase⟩
    have hh_m : FlatBlowupPullback.MarkedBlowupTower j
        ((MarkedRescaling.rescalePow M₀ m).markedTransform C) h := by
      rw [MarkedRescaling.markedTransform_rescalePow_of_isPermissibleCenter
        hstep.isPermissibleCenter m]
      exact ih hreg
    exact .succ C hstep_m h hh_m

/-- **Rescaling invariance of permissible marked blowup towers**: when the top scheme `Z` is
regular and `0 < m`, any `k`-step permissible marked blowup tower for `M` is also a `k`-step
permissible marked blowup tower for `MarkedRescaling.rescalePow M m`
(`\label{thm:mcb_main_etale_descent_and_towers}`, `\label{def:mcb_fpb_aut_and_towers}`). -/
theorem markedBlowupTower_rescalePow {k : ℕ} {Z X : Scheme.{u}} [hreg : IsRegular Z]
    {M : MarkedIdeal X} {f : Z ⟶ X} (ht : FlatBlowupPullback.MarkedBlowupTower k M f)
    {m : ℕ} (hm : 0 < m) :
    FlatBlowupPullback.MarkedBlowupTower k (MarkedRescaling.rescalePow M m) f :=
  markedBlowupTower_rescalePow_aux ht hreg hm

/-- **Étale Pullback, Principalization Realization & Equivariance of Marked Blowup Towers**
(`\label{thm:mcb_main_etale_descent_and_towers}`, `\label{thm:mcb_fpb_principalization_bridge}`,
`\label{thm:mcb_fpb_tower_base_change_and_equivariance}`). -/
theorem markedBlowupTower_etale_principalization_equivariance {k : ℕ} {Z Y X : Scheme.{u}}
    [IsRegular Z] {I : X.IdealSheafData} {f : Z ⟶ X}
    (ht : FlatBlowupPullback.MarkedBlowupTower k ⟨I, 1⟩ f) (g : Y ⟶ X) [Etale g]
    {G : Type*} [Group G] {C : X.IdealSheafData} {M : MarkedIdeal X}
    (σ : G →* Aut X) (hσ : ∀ γ : G, C.comap (σ γ).asIso.hom = C)
    (hM : ∀ γ : G, M.comap (σ γ).asIso.hom = M) {m : ℕ} (hm : 0 < m) :
    IsPrincipalization I f ∧
      FlatBlowupPullback.MarkedBlowupTower k (MarkedRescaling.rescalePow ⟨I, 1⟩ m) f ∧
      (∃ (Z' : Scheme.{u}) (f' : Z' ⟶ Y) (g' : Z' ⟶ Z),
        Etale g' ∧ IsPullback f' g' g f ∧
          FlatBlowupPullback.MarkedBlowupTower k ⟨I.comap g, 1⟩ f') ∧
      (∀ γ : G,
        (FlatBlowupPullback.liftBlowupAction C σ hσ γ).asIso.hom ≫ C.blowupToBase =
          C.blowupToBase ≫ (σ γ).asIso.hom ∧
        (M.markedTransform C).comap (FlatBlowupPullback.liftBlowupAction C σ hσ γ).asIso.hom =
          M.markedTransform C) :=
  ⟨ht.isPrincipalization,
   markedBlowupTower_rescalePow ht hm,
   ht.pullback_of_etale g,
   fun γ ↦ ⟨FlatBlowupPullback.blowupAut_hom_blowupToBase C (σ γ) (hσ γ),
     FlatBlowupPullback.comap_markedTransform_liftBlowupAction σ hσ hM γ⟩⟩

end EtaleDescentAndTowers

/-! ### 4. End-to-End Classical `ℚ`-Examples & Unified Four-Obstruction Sharpness -/

section ClassicalExamplesAndSharpness

/-- Cusp producer (`\label{prop:mcb_main_classical_examples}`). -/
def shiftedCuspDerivMarked : DerivativeIdeal.MarkedPolyIdeal (Option (Fin 2)) ℚ :=
  toDerivMarkedIdeal TschirnhausContact.cuspMarkedIdeal

/-- Cubic producer (`\label{prop:mcb_main_classical_examples}`). -/
def shiftedCubicDerivMarked : DerivativeIdeal.MarkedPolyIdeal (Option (Fin 2)) ℚ :=
  toDerivMarkedIdeal TschirnhausContact.cubicMarkedIdeal

/-- Cusp contact producer (`\label{prop:mcb_main_classical_examples}`). -/
def shiftedCuspGTContact :
    TschirnhausContact.MaximalContactHypersurface (Fin 2) ℚ TschirnhausContact.cuspIdeal 2 :=
  grothendieckTschirnhausContact TschirnhausContact.isWeierstrassOfOrder_cuspPoly

/-- Cubic contact producer (`\label{prop:mcb_main_classical_examples}`). -/
def shiftedCubicGTContact :
    TschirnhausContact.MaximalContactHypersurface (Fin 2) ℚ TschirnhausContact.cubicIdeal 3 :=
  grothendieckTschirnhausContact TschirnhausContact.isWeierstrassOfOrder_cubicPoly

/-- Cusp locus bijection (`\label{prop:mcb_main_classical_examples}`). -/
def shiftedCuspGTSingEquiv :
    ↥((weierstrassDerivMarked TschirnhausContact.cuspPoly 2).rationalSingularSet) ≃
      ↥((coeffDerivMarked TschirnhausContact.cuspPoly 2).rationalSingularSet) :=
  grothendieckTschirnhausSingEquiv TschirnhausContact.isWeierstrassOfOrder_cuspPoly

/-- Cubic locus bijection (`\label{prop:mcb_main_classical_examples}`). -/
def shiftedCubicGTSingEquiv :
    ↥((weierstrassDerivMarked TschirnhausContact.cubicPoly 3).rationalSingularSet) ≃
      ↥((coeffDerivMarked TschirnhausContact.cubicPoly 3).rationalSingularSet) :=
  grothendieckTschirnhausSingEquiv TschirnhausContact.isWeierstrassOfOrder_cubicPoly

/-- Cusp blowup presentation (`\label{prop:mcb_main_classical_examples}`). -/
def cuspBlowupPresentation : WeierstrassBlowupPresentation ℚ 3 2 where
  hr := by decide
  hIdx := 0
  mult := 2
  one_le_mult := by decide
  coeff := BlowupTransform.cuspCoeff
  isDepressed := BlowupTransform.isDepressedWeierstrass_cusp_rat

/-- Whitney blowup presentation (`\label{prop:mcb_main_classical_examples}`). -/
def whitneyBlowupPresentation : WeierstrassBlowupPresentation ℚ 3 3 where
  hr := le_rfl
  hIdx := 0
  mult := 2
  one_le_mult := by decide
  coeff := BlowupTransform.whitneyCoeff
  isDepressed := BlowupTransform.isDepressedWeierstrass_whitney_rat

/-- **End-to-End Classical Example 1 (Shifted Semicubical Cusp Over `ℚ`)**: connects
Grothendieck–Tschirnhaus centering of `(z + y_0)^2 - y_1^3` to two-chart blowup resolution of
`cuspBlowupPresentation` (`\label{prop:mcb_main_classical_examples}`,
`\label{prop:mcb_tsch_concrete_witnesses}`). -/
theorem shiftedCusp_end_to_end_resolution_rat :
    let hr : 2 ≤ 3 := by decide
    let f₀ := BlowupTransform.weierstrassChartZeroTransform ℚ hr 0 2 BlowupTransform.cuspCoeff
    let f₁ := BlowupTransform.weierstrassPoly ℚ hr 0 2
      (BlowupTransform.weierstrassChartCoeff ℚ hr 1 2 BlowupTransform.cuspCoeff)
    shiftedCuspGTContact.carrier = MvPolynomial.X none + MvPolynomial.X (some 0) ∧
      shiftedCuspGTContact.carrier ∈
        DerivativeIdeal.derivIdeal ℚ 1 TschirnhausContact.cuspIdeal ∧
      (coeffDerivMarked TschirnhausContact.cuspPoly 2).ideal =
        Ideal.span {MvPolynomial.X (1 : Fin 2) ^ 3} ∧
      (fun o : Option (Fin 2) ↦ Option.elim o (-1 : ℚ) ![1, 0]) ∈
        shiftedCuspDerivMarked.rationalSingularSet ∧
      (∀ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ),
        (Ideal.span {f₀}).orderAt q < 2 ∧ (Ideal.span {f₁}).orderAt q < 2) ∧
      cuspBlowupPresentation.factorialMarkedIdeal.markedTransform
          cuspBlowupPresentation.centerSheaf =
        MarkedRescaling.rescalePow
          (cuspBlowupPresentation.markedIdeal.markedTransform cuspBlowupPresentation.centerSheaf)
          cuspBlowupPresentation.factorialScale := by
  intro hr f₀ f₁
  have hmem_ridge : (fun o : Option (Fin 2) ↦ Option.elim o (-1 : ℚ) ![1, 0]) ∈
      shiftedCuspDerivMarked.rationalSingularSet := by
    change (fun o : Option (Fin 2) ↦ Option.elim o (-1 : ℚ) ![1, 0]) ∈
      (toDerivMarkedIdeal TschirnhausContact.cuspMarkedIdeal).rationalSingularSet
    rw [← singLocus_eq_rationalSingularSet_toDerivMarkedIdeal]
    exact TschirnhausContact.mem_singLocus_cuspMarkedIdeal_ridge
  have hcharts := BlowupTransform.cusp_blowup_chart_zero_and_one_rat
  exact ⟨TschirnhausContact.carrier_cuspMaximalContact,
    (tschirnhausCoord_mem_derivIdeal_and_coordDerivIdeal
      TschirnhausContact.isWeierstrassOfOrder_cuspPoly).1,
    TschirnhausContact.coeffIdeal_centered_cuspPoly,
    hmem_ridge,
    fun q ↦ ⟨hcharts.2.2.2.1 q, hcharts.2.2.2.2 q⟩,
    (cuspBlowupPresentation.rescalePow_markedTransform_comm
      cuspBlowupPresentation.factorialScale_pos).2.1⟩

/-- **End-to-End Classical Example 2 (Shifted Cubic Surface & Whitney Umbrella Over `ℚ`)**
(`\label{prop:mcb_main_classical_examples}`). -/
theorem whitney_and_cubic_end_to_end_rat :
    let origin : PrimeSpectrum (MvPolynomial (Fin 3) ℚ) :=
      ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 3) ℚ →+* ℚ),
        RingHom.ker_isPrime _⟩
    let f₀ := BlowupTransform.weierstrassChartZeroTransform ℚ (le_rfl : 3 ≤ 3) 0 2
      BlowupTransform.whitneyCoeff
    let f₁ := BlowupTransform.weierstrassPoly ℚ (le_rfl : 3 ≤ 3) 0 2
      (BlowupTransform.weierstrassChartCoeff ℚ (le_rfl : 3 ≤ 3) 1 2 BlowupTransform.whitneyCoeff)
    shiftedCubicGTContact.carrier = MvPolynomial.X none + MvPolynomial.X (some 0) ∧
      shiftedCubicGTContact.carrier ∈
        DerivativeIdeal.derivIdeal ℚ 2 TschirnhausContact.cubicIdeal ∧
      (0 : Option (Fin 2) → ℚ) ∈ shiftedCubicDerivMarked.rationalSingularSet ∧
      DerivativeIdeal.derivIdeal ℚ 1 DerivativeIdeal.whitneyIdeal =
        Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 ^ 2} ∧
      (∀ t : ℚ, DerivativeIdeal.whitneyIdeal.orderAt (DerivativeIdeal.pointPrime ℚ ![0, 0, t]) =
        2) ∧
      ((∀ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ), (Ideal.span {f₀}).orderAt q < 2) ∧
        (2 : ℕ∞) ≤ (Ideal.span {f₁}).orderAt origin ∧ MvPolynomial.X 0 ∈ origin.asIdeal) := by
  intro origin f₀ f₁
  have hcubic0 : (0 : Option (Fin 2) → ℚ) ∈ shiftedCubicDerivMarked.rationalSingularSet := by
    change (0 : Option (Fin 2) → ℚ) ∈
      (toDerivMarkedIdeal TschirnhausContact.cubicMarkedIdeal).rationalSingularSet
    rw [← singLocus_eq_rationalSingularSet_toDerivMarkedIdeal]
    exact TschirnhausContact.mem_singLocus_cubicMarkedIdeal_origin
  have hwhit_deriv : DerivativeIdeal.derivIdeal ℚ 1 DerivativeIdeal.whitneyIdeal =
      Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 ^ 2} := by
    rw [← DerivativeIdeal.coordDerivIdeal_eq_derivIdeal]
    exact DerivativeIdeal.coordDerivIdeal_one_whitneyIdeal
  have hw_charts := BlowupTransform.whitney_blowup_charts_rat
  exact ⟨TschirnhausContact.carrier_cubicMaximalContact,
    (tschirnhausCoord_mem_derivIdeal_and_coordDerivIdeal
      TschirnhausContact.isWeierstrassOfOrder_cubicPoly).1,
    hcubic0,
    hwhit_deriv,
    DerivativeIdeal.orderAt_whitneyIdeal_handle,
    ⟨hw_charts.2.1, hw_charts.2.2.1, hw_charts.2.2.2⟩⟩

/-- **End-to-End Classical Example 3 (`S_2`-Equivariant `𝔸²_ℚ` Tower, `Spec ℤ` Rescaled Tower &
Zariski Open Invariance)** (`\label{prop:mcb_main_classical_examples}`). -/
theorem affinePlane_equivariant_tower_and_cover_rat :
    let C₀ := affinePlaneOriginIdealSheaf
    let M₀ : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) := ⟨C₀, 1⟩
    let τ := FlatBlowupPullback.affinePlaneBlowupPermAction (Equiv.swap 0 1)
    let C_Z := Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2
    let M_Z : MarkedIdeal (Spec (.of ℤ)) := ⟨Scheme.IdealSheafData.specIntPrincipalIdealSheaf 4, 2⟩
    FlatBlowupPullback.MarkedBlowupTower 1 M₀ C₀.blowupToBase ∧
      ¬ IsIso C₀.blowupToBase ∧
      τ ≠ 1 ∧ τ * τ = 1 ∧
      (∀ σ : Equiv.Perm (Fin 2),
        (M₀.markedTransform C₀).comap
          (FlatBlowupPullback.affinePlaneBlowupPermAction σ).asIso.hom =
          M₀.markedTransform C₀) ∧
      (M₀.comap EtaleBaseChange.affinePlaneBasicOpenX0ι).singularLocus =
        EtaleBaseChange.affinePlaneBasicOpenX0ι ⁻¹' M₀.singularLocus ∧
      FlatBlowupPullback.MarkedBlowupTower 1 (MarkedRescaling.rescalePow M_Z 2) C_Z.blowupToBase :=
  by
  intro C₀ M₀ τ C_Z M_Z
  have hC_Z : C_Z.IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_specIntPrincipalIdealSheaf (by decide)
  have hiso_Z : IsIso C_Z.blowupToBase := C_Z.isIso_blowupToBase_iff.mpr hC_Z
  have hreg_Z : IsRegular C_Z.blowup := IsRegular.of_isOpenImmersion C_Z.blowupToBase
  exact ⟨FlatBlowupPullback.markedBlowupTower_affinePlaneOrigin.1,
    FlatBlowupPullback.markedBlowupTower_affinePlaneOrigin.2,
    FlatBlowupPullback.liftBlowupAction_witness_affinePlane.1,
    FlatBlowupPullback.liftBlowupAction_witness_affinePlane.2,
    FlatBlowupPullback.comap_markedTransform_affinePlaneBlowupPermAction,
    EtaleBaseChange.singularLocus_comap_affinePlaneBasicOpenX0ι M₀,
    markedBlowupTower_rescalePow FlatBlowupPullback.markedBlowupTower_specInt_four_two.2
      (by decide : 0 < 2)⟩

/-- **Unified Four-Obstruction Sharpness Theorem**: packages the prime-characteristic obstruction to
order drop and maximal contact, the uncentered blowup obstruction on `D_+(X_0)`, the ramified
base-change obstruction to derivation commutation and `IsStalkEtaleLike`, and the non-flat pullback
obstruction to blowup base change and `markedTransform` commutation
(`\label{thm:mcb_main_four_obstructions}`, `\label{thm:mcb_tsch_char_two_obstruction}`). -/
theorem unified_four_obstruction_sharpness (p : ℕ) [Fact p.Prime] :
    let hr : 2 ≤ 3 := by decide
    let f_shift := BlowupTransform.weierstrassChartZeroTransform ℚ hr 0 2
      BlowupTransform.shiftedSquareCoeff
    ((DerivativeIdeal.coordDerivIdeal (ZMod p) 1
        (DerivativeIdeal.charPCounterexampleIdeal p)).orderAt
          (DerivativeIdeal.pointPrime (ZMod p) (0 : Fin 1 → ZMod p)) ≠ ((p - 1 : ℕ) : ℕ∞) ∧
      IsEmpty (TschirnhausContact.MaximalContactHypersurface Unit (ZMod 2)
        (Ideal.span {TschirnhausContact.diagCharTwoMv}) 2)) ∧
    (BlowupTransform.IsWeierstrassAlongCenter ℚ hr 0 2 BlowupTransform.shiftedSquareCoeff ∧
      ∃ q : PrimeSpectrum (MvPolynomial (Fin 3) ℚ),
        (2 : ℕ∞) ≤ (Ideal.span {f_shift}).orderAt q) ∧
    ((EtaleBaseChange.firstDerivIdeal ℚ (Ideal.span {(Polynomial.X : ℚ[X])})).map
        EtaleBaseChange.quadRamifiedHom ≠
      EtaleBaseChange.firstDerivIdeal ℚ
        ((Ideal.span {(Polynomial.X : ℚ[X])}).map EtaleBaseChange.quadRamifiedHom) ∧
      ¬ EtaleBaseChange.IsStalkEtaleLike EtaleBaseChange.quadRamifiedSpecMap) ∧
    (¬ IsIso (affinePlaneOriginIdealSheaf.blowupBaseChangeHom FlatTransform.affinePlaneYZeroι) ∧
      let M_par : MarkedIdeal (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
        ⟨FlatTransform.affinePlaneParabolaIdealSheaf, 2⟩
      (M_par.markedTransform affinePlaneOriginIdealSheaf).comap
        (affinePlaneOriginIdealSheaf.blowupMap FlatTransform.affinePlaneYZeroι) ≠
        (M_par.comap FlatTransform.affinePlaneYZeroι).markedTransform
          (affinePlaneOriginIdealSheaf.comap FlatTransform.affinePlaneYZeroι)) :=
  ⟨⟨(DerivativeIdeal.orderAt_coordDerivIdeal_one_charPCounterexample_ne p).2,
     TschirnhausContact.isEmpty_maximalContactHypersurface_diagCharTwoMv⟩,
   ⟨BlowupTransform.nonDepressed_shiftedSquare_chartZero_orderAt_ge_two.1,
     BlowupTransform.nonDepressed_shiftedSquare_chartZero_orderAt_ge_two.2.2⟩,
   ⟨EtaleBaseChange.map_firstDerivIdeal_ne_quadRamifiedHom.2.2,
     EtaleBaseChange.not_isStalkEtaleLike_quadRamifiedSpecMap⟩,
   ⟨FlatTransform.not_isIso_blowupBaseChangeHom_affinePlaneYZero,
     FlatTransform.markedTransform_comap_ne_comap_markedTransform_affinePlaneYZero⟩⟩

/-- Companion sharpness theorem combining characteristic-`2` failure of Giraud's depressed Chart-`0`
order drop with dual-number failure of `rescalePow` resolution invariance without ambient regularity
(`\label{thm:mcb_main_four_obstructions}`, `\label{rem:mcb_main_obstruction_discussion}`). -/
theorem char_p_and_nonregular_rescaling_obstructions :
    let f_ch2 := BlowupTransform.weierstrassChartZeroTransform (ZMod 2) (le_rfl : 2 ≤ 2) 0 2
      BlowupTransform.charTwoDepressedCoeff
    (BlowupTransform.IsDepressedWeierstrassAlongCenter (ZMod 2) (le_rfl : 2 ≤ 2) 0 2
        BlowupTransform.charTwoDepressedCoeff ∧
      ∃ q : PrimeSpectrum (MvPolynomial (Fin 2) (ZMod 2)),
        (2 : ℕ∞) ≤ (Ideal.span {f_ch2}).orderAt q) ∧
    ∃ (X : Scheme.{0}) (M : MarkedIdeal X),
      Nonempty X ∧ ¬ IsRegular X ∧ M.IsResolved ∧
        ¬ (MarkedRescaling.rescalePow M 2).IsResolved := by
  obtain ⟨X, M, hne, hreg, _, hres, hnotres⟩ :=
    MarkedRescaling.exists_not_isRegular_isResolved_not_isResolved_rescalePow
  exact ⟨BlowupTransform.charTwo_depressedSquare_chartZero_orderAt_ge_two,
    ⟨X, M, hne, hreg, hres, hnotres⟩⟩

end ClassicalExamplesAndSharpness

end AlgebraicGeometry.MaximalContactBlowup
