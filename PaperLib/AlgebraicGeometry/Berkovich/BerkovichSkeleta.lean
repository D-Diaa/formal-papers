module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel
public import PaperLib.AlgebraicGeometry.Tropical.BerkovichSkeleton
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic
public import TauCeti.Topology.Homotopy.DeformationRetract

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Berkovich Analytification, Curve Point Classification, Semistable Skeleta, and Payne Limit

This module develops textbook foundations for Berkovich analytifications of algebraic schemes,
completed residue fields and Abhyankar invariants, Type I–IV point classification on Berkovich
curves, metric dual-graph skeleta and strong deformation retractions, and Payne's projective-limit
tropicalization theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.BerkovichSeminorm.BaseExtensionLocus`, `PaperLib.BerkovichSeminorm.PayneTropLimit`,
  `PaperLib.BerkovichSeminorm.payneTropHomeomorphBaseExt`
* `PaperLib.BerkovichSeminorm.ClosedUnitDisc`, `PaperLib.BerkovichSeminorm.polyGaussPoint`,
  `PaperLib.BerkovichSeminorm.discDeformation`,
  `PaperLib.BerkovichSeminorm.discStrongDeformationHomotopy`,
  `PaperLib.BerkovichSeminorm.closedUnitDiscHomotopyEquivGauss`
* `PaperLib.AlgebraicGeometry.Scheme.BerkovichAnalytification.CompletedResidueField`,
  `PaperLib.AlgebraicGeometry.Scheme.specBerkovichAnalytificationHomeomorph`,
  `PaperLib.AlgebraicGeometry.Scheme.payneSpecAnalytificationHomeomorph`
* `PaperLib.AlgebraicGeometry.BerkovichCurvePointType`,
  `PaperLib.AlgebraicGeometry.Scheme.BerkovichAnalytification.rationalRank`,
  `PaperLib.AlgebraicGeometry.Scheme.BerkovichAnalytification.residueTrdeg`,
  `PaperLib.AlgebraicGeometry.Scheme.BerkovichAnalytification.IsBerkovichTypeI`,
  `PaperLib.AlgebraicGeometry.Scheme.BerkovichAnalytification.curvePointType`,
  `PaperLib.AlgebraicGeometry.Scheme.affineLineEvalBerkovichPoint`,
  `PaperLib.AlgebraicGeometry.Scheme.affineLineGaussBerkovichPoint`
* `PaperLib.DualGraph.SkeletonRealization`, `PaperLib.DualGraph.vertexι`,
  `PaperLib.DualGraph.edgePath`, `PaperLib.AlgebraicGeometry.SemistableCurveSkeleton`,
  `PaperLib.AlgebraicGeometry.SemistableCurveSkeleton.homotopyEquiv`
-/

public section

universe u v

open CategoryTheory Filter Multiplicative Polynomial TopologicalSpace
open scoped Topology NNReal unitInterval TensorProduct ContinuousMap

namespace PaperLib

/-! ### 1. Base-Extension Seminorm Loci and Payne's Projective-Limit Homeomorphism -/

namespace BerkovichSeminorm
open _root_.BerkovichSeminorm
section PayneLimit
variable (K : Type u) [NormedField K] (A : Type u) [CommRing A] [Algebra K A]
/-- Closed locus of multiplicative ultrametric seminorms on a `K`-algebra `A` extending `‖·‖`. -/
def baseExtensionSet : Set (BerkovichSeminorm A) :=
  {v : BerkovichSeminorm A | ∀ c : K, v (algebraMap K A c) = ‖c‖}
/-- Type of Berkovich multiplicative seminorms on `A` extending the base norm on `K`. -/
abbrev BaseExtensionLocus : Type u := ↥(baseExtensionSet K A)

variable {K A}
/-- Definitional unfolding of `PaperLib.BerkovichSeminorm.baseExtensionSet`. -/
theorem baseExtensionSet_def :
    baseExtensionSet K A = {v : BerkovichSeminorm A | ∀ c : K, v (algebraMap K A c) = ‖c‖} := by rfl
/-- Membership characterization for `PaperLib.BerkovichSeminorm.baseExtensionSet`. -/
@[grind =] theorem mem_baseExtensionSet_iff {v : BerkovichSeminorm A} :
    v ∈ baseExtensionSet K A ↔ ∀ c : K, v (algebraMap K A c) = ‖c‖ := by rfl
/-- `PaperLib.BerkovichSeminorm.baseExtensionSet K A` is closed in `BerkovichSeminorm A`. -/
theorem isClosed_baseExtensionSet : IsClosed (baseExtensionSet K A) := by
  rw [show baseExtensionSet K A =
      ⋂ c : K, {v | v (algebraMap K A c) = ‖c‖} by ext v; simp [baseExtensionSet]]
  exact isClosed_iInter fun c ↦ isClosed_eq (continuous_eval (algebraMap K A c)) continuous_const
/-- Direct-sum amalgamation of two free coordinate monoid homomorphisms into `A`. -/
def FreeCoordHom.prod (p q : FreeCoordHom A) : FreeCoordHom A :=
  ⟨p.1 + q.1,
    { toFun := fun m ↦ p.2 (ofAdd fun i ↦ toAdd m (Fin.castAdd q.1 i)) *
        q.2 (ofAdd fun j ↦ toAdd m (Fin.natAdd p.1 j))
      map_one' := by change p.2 (ofAdd 0) * q.2 (ofAdd 0) = 1; simp
      map_mul' := fun m₁ m₂ ↦ by
        change p.2 (ofAdd ((fun i ↦ toAdd m₁ (Fin.castAdd q.1 i)) +
              (fun i ↦ toAdd m₂ (Fin.castAdd q.1 i)))) *
            q.2 (ofAdd ((fun j ↦ toAdd m₁ (Fin.natAdd p.1 j)) +
              (fun j ↦ toAdd m₂ (Fin.natAdd p.1 j)))) = _
        rw [ofAdd_add, ofAdd_add, map_mul, map_mul]; ring }⟩
/-- Left block inclusion `(Fin r → ℕ) →+ (Fin (r + s) → ℕ)` padding right coordinates by zero. -/
def FreeCoordHom.inlAddHom (r s : ℕ) : (Fin r → ℕ) →+ (Fin (r + s) → ℕ) where
  toFun u k := Fin.addCases u (fun _ ↦ 0) k
  map_zero' := by ext k; cases k using Fin.addCases <;> simp
  map_add' _ _ := by ext k; cases k using Fin.addCases <;> simp
/-- Right block inclusion `(Fin s → ℕ) →+ (Fin (r + s) → ℕ)` padding left coordinates by zero. -/
def FreeCoordHom.inrAddHom (r s : ℕ) : (Fin s → ℕ) →+ (Fin (r + s) → ℕ) where
  toFun u k := Fin.addCases (fun _ ↦ 0) u k
  map_zero' := by ext k; cases k using Fin.addCases <;> simp
  map_add' _ _ := by ext k; cases k using Fin.addCases <;> simp
private theorem FreeCoordHom.prod_inl (p q : FreeCoordHom A) (u : Fin p.1 → ℕ) :
    (FreeCoordHom.prod p q).2 (ofAdd (FreeCoordHom.inlAddHom p.1 q.1 u)) = p.2 (ofAdd u) := by
  change p.2 (ofAdd fun i ↦ FreeCoordHom.inlAddHom p.1 q.1 u (Fin.castAdd q.1 i)) *
    q.2 (ofAdd fun j ↦ FreeCoordHom.inlAddHom p.1 q.1 u (Fin.natAdd p.1 j)) = p.2 (ofAdd u)
  rw [show (fun i ↦ FreeCoordHom.inlAddHom p.1 q.1 u (Fin.castAdd q.1 i)) = u by
      ext i; simp [FreeCoordHom.inlAddHom],
    show (fun j ↦ FreeCoordHom.inlAddHom p.1 q.1 u (Fin.natAdd p.1 j)) = 0 by
      ext j; simp [FreeCoordHom.inlAddHom], ofAdd_zero, map_one, mul_one]
private theorem FreeCoordHom.prod_inr (p q : FreeCoordHom A) (u : Fin q.1 → ℕ) :
    (FreeCoordHom.prod p q).2 (ofAdd (FreeCoordHom.inrAddHom p.1 q.1 u)) = q.2 (ofAdd u) := by
  change p.2 (ofAdd fun i ↦ FreeCoordHom.inrAddHom p.1 q.1 u (Fin.castAdd q.1 i)) *
    q.2 (ofAdd fun j ↦ FreeCoordHom.inrAddHom p.1 q.1 u (Fin.natAdd p.1 j)) = q.2 (ofAdd u)
  rw [show (fun i ↦ FreeCoordHom.inrAddHom p.1 q.1 u (Fin.castAdd q.1 i)) = 0 by
      ext i; simp [FreeCoordHom.inrAddHom],
    show (fun j ↦ FreeCoordHom.inrAddHom p.1 q.1 u (Fin.natAdd p.1 j)) = u by
      ext j; simp [FreeCoordHom.inrAddHom], ofAdd_zero, map_one, one_mul]
/-- Any finite collection `F` of free coordinate homomorphisms into `A` admits a single dominating
free coordinate homomorphism `P` factoring every `p ∈ F` via an additive monoid map. -/
theorem FreeCoordHom.exists_common_lift (F : Finset (FreeCoordHom A)) :
    ∃ P : FreeCoordHom A, ∀ p ∈ F, ∃ g : (Fin p.1 → ℕ) →+ (Fin P.1 → ℕ),
      ∀ u : Fin p.1 → ℕ, P.2 (ofAdd (g u)) = p.2 (ofAdd u) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨⟨0, 1⟩, fun _ hp ↦ absurd hp (Finset.notMem_empty _)⟩
  | @insert p₀ F _ ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨FreeCoordHom.prod p₀ Q, fun p hp ↦ ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpF
    · exact ⟨FreeCoordHom.inlAddHom p.1 Q.1, FreeCoordHom.prod_inl p Q⟩
    · obtain ⟨g, hg⟩ := hQ p hpF
      refine ⟨(FreeCoordHom.inrAddHom p₀.1 Q.1).comp g, fun u ↦ ?_⟩
      change (FreeCoordHom.prod p₀ Q).2 (ofAdd (FreeCoordHom.inrAddHom p₀.1 Q.1 (g u))) = _
      rw [FreeCoordHom.prod_inr, hg]

variable (K A) in
/-- Subset of `FreeCoordTropLimit A` consisting of compatible families lying in the closures of all
analytic coordinate tropicalizations of `baseExtensionSet K A`. -/
def payneTropLimitSet : Set (FreeCoordTropLimit A) :=
  {y | ∀ p : FreeCoordHom A, y.1 p ∈ closure (coordTrop p.2 '' baseExtensionSet K A)}

variable (K A) in
/-- Payne's projective-limit tropicalization space
`lim_{(ℕ^r, α)} closure(trop_α(BaseExtensionLocus K A))`. -/
abbrev PayneTropLimit : Type u := ↥(payneTropLimitSet K A)
/-- Membership characterization for `PaperLib.BerkovichSeminorm.payneTropLimitSet`. -/
@[grind =] theorem mem_payneTropLimitSet_iff {y : FreeCoordTropLimit A} :
    y ∈ payneTropLimitSet K A ↔
      ∀ p : FreeCoordHom A, y.1 p ∈ closure (coordTrop p.2 '' baseExtensionSet K A) := by rfl
/-- `payneTropLimitSet K A` is closed in `FreeCoordTropLimit A`. -/
theorem isClosed_payneTropLimitSet : IsClosed (payneTropLimitSet K A) := by
  rw [show payneTropLimitSet K A = ⋂ q : FreeCoordHom A,
      {y : FreeCoordTropLimit A | y.1 q ∈ closure (coordTrop q.2 '' baseExtensionSet K A)} by
    ext y; simp [payneTropLimitSet]]
  exact isClosed_iInter fun q ↦ isClosed_closure.preimage
    ((continuous_apply q).comp continuous_subtype_val)
/-- Canonical continuous map from `BaseExtensionLocus K A` into `PayneTropLimit K A`. -/
noncomputable def toPayneTropLimit : C(BaseExtensionLocus K A, PayneTropLimit K A) where
  toFun v := ⟨toFreeCoordTropLimit v.1, fun _ ↦ subset_closure ⟨v.1, v.2, rfl⟩⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_toFreeCoordTropLimit.comp continuous_subtype_val) _
/-- Underlying element in `FreeCoordTropLimit A` of `toPayneTropLimit v`. -/
@[simp, grind =] theorem coe_toPayneTropLimit (v : BaseExtensionLocus K A) :
    (toPayneTropLimit (K := K) (A := A) v).1 = toFreeCoordTropLimit v.1 := by rfl
/-- **Payne's Projective-Limit Tropicalization Theorem** (Payne, *Math. Res. Lett.* 16, 2009,
Theorem 1.1): `toPayneTropLimit` is a homeomorphism from `BaseExtensionLocus K A` onto the
projective limit `PayneTropLimit K A` of the closures of all coordinate tropicalizations. -/
noncomputable def payneTropHomeomorphBaseExt :
    BaseExtensionLocus K A ≃ₜ PayneTropLimit K A := by
  classical
  let f := toPayneTropLimit (K := K) (A := A)
  have hce_sub : Topology.IsClosedEmbedding
      (fun v : BaseExtensionLocus K A ↦ toFreeCoordTropLimit v.1) :=
    isClosedEmbedding_toFreeCoordTropLimit.comp
      isClosed_baseExtensionSet.isClosedEmbedding_subtypeVal
  have hemb : Topology.IsEmbedding f :=
    ⟨Topology.IsInducing.of_comp f.continuous continuous_subtype_val hce_sub.toIsInducing,
      Function.Injective.of_comp (f := Subtype.val) hce_sub.injective⟩
  refine hemb.toHomeomorphOfSurjective fun y ↦ ?_
  have hmem_cl : y.1 ∈ closure (Set.range fun v : BaseExtensionLocus K A ↦
      toFreeCoordTropLimit v.1) := by
    rw [mem_closure_iff_nhds]
    intro W hW
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hW
    obtain ⟨V, hV, hVW⟩ := hW
    rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨F, U, hU_nhds, hFU⟩ := hV
    choose U' hU'_sub hU'_open hyU' using fun q ↦ mem_nhds_iff.mp (hU_nhds q)
    obtain ⟨P, hP⟩ := FreeCoordHom.exists_common_lift F
    choose g hg using fun q (hq : q ∈ F) ↦ hP q hq
    let gTot : ∀ q : FreeCoordHom A, (Fin q.1 → ℕ) →+ (Fin P.1 → ℕ) :=
      fun q ↦ if hq : q ∈ F then g q hq else 0
    let Ω : Set (TauCeti.Toric.AffineExtendedTrop (Fin P.1 → ℕ)) :=
      ⋂ q ∈ F, (TauCeti.Toric.AffineExtendedTrop.comap (gTot q)) ⁻¹' (U' q)
    have hΩ_open : IsOpen Ω := isOpen_biInter_finset fun q _ ↦
      (hU'_open q).preimage (TauCeti.Toric.AffineExtendedTrop.comap (gTot q)).continuous
    have hyΩ : y.1.1 P ∈ Ω := Set.mem_iInter₂.mpr fun q hq ↦ by
      change TauCeti.Toric.AffineExtendedTrop.comap (gTot q) (y.1.1 P) ∈ U' q
      simp only [gTot, hq, ↓reduceDIte, y.1.2 q P (g q hq) (hg q hq)]; exact hyU' q
    obtain ⟨z, hzΩ, ⟨v, hv_ext, rfl⟩⟩ := mem_closure_iff.mp (y.2 P) Ω hΩ_open hyΩ
    refine ⟨toFreeCoordTropLimit v, hVW (hFU fun q hqF ↦ hU'_sub q ?_), ⟨⟨v, hv_ext⟩, rfl⟩⟩
    have hq : q ∈ F := hqF
    have hmem := Set.mem_iInter₂.mp hzΩ q hq
    change TauCeti.Toric.AffineExtendedTrop.comap (gTot q) (coordTrop P.2 v) ∈ U' q at hmem
    simp only [gTot, hq, ↓reduceDIte] at hmem
    have hcomp : TauCeti.Toric.AffineExtendedTrop.comap (g q hq) (coordTrop P.2 v) =
        coordTrop q.2 v := by simpa using comap_coordTrop (φ := RingHom.id A) (hg q hq) v
    rw [hcomp] at hmem; exact hmem
  obtain ⟨v, hv⟩ := hce_sub.isClosed_range.closure_eq ▸ hmem_cl
  exact ⟨v, Subtype.ext hv⟩
/-- Applying `payneTropHomeomorphBaseExt` evaluates `toPayneTropLimit`. -/
@[simp, grind =] theorem payneTropHomeomorphBaseExt_apply (v : BaseExtensionLocus K A) :
    payneTropHomeomorphBaseExt v = toPayneTropLimit v := by rfl
end PayneLimit

/-! ### 2. Berkovich Closed Unit Disc and Strong Deformation Retraction onto the Gauss Point -/

section ClosedUnitDisc
variable {A : Type u} [CommRing A]
/-- Ring equivalence between `Polynomial R` and `AddMonoidAlgebra R ℕ`. -/
noncomputable def polynomialRingEquivAddMonoidAlgebra (R : Type*) [CommRing R] :
    Polynomial R ≃+* AddMonoidAlgebra R ℕ :=
  RingEquiv.refl _
/-- Additive tropical point `ℕ →+ WithTop ℝ` sending `1 ↦ -log t` (`⊤` when `t = 0`). -/
noncomputable def radiusTropPoint (t : ℝ≥0) : TauCeti.Toric.AffineExtendedTrop ℕ :=
  ⟨{ toFun := fun n ↦ n • WithTop.negLog t
     map_zero' := zero_nsmul _
     map_add' := fun m n ↦ add_nsmul _ m n }⟩
private theorem expNeg_radiusTropPoint_apply (t : ℝ≥0) (n : ℕ) :
    (WithTop.expNeg (radiusTropPoint t n) : ℝ) = (t : ℝ) ^ n := by
  induction n with
  | zero =>
    change (WithTop.expNeg ((0 : ℕ) • WithTop.negLog t) : ℝ) = 1
    rw [zero_nsmul, WithTop.expNeg_zero]; rfl
  | succ k ih =>
    have hexp : (WithTop.expNeg (WithTop.negLog t) : ℝ) = (t : ℝ) := by
      by_cases ht : t = 0
      · subst ht; simp
      · rw [WithTop.negLog_of_ne_zero ht, WithTop.expNeg_coe]
        change Real.exp (-(-Real.log (t : ℝ))) = (t : ℝ)
        rw [neg_neg]; exact Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
    rw [show radiusTropPoint t (k + 1) = radiusTropPoint t k + WithTop.negLog t from
        succ_nsmul (WithTop.negLog t) k, WithTop.expNeg_add, NNReal.coe_mul, ih, hexp, pow_succ]
/-- Radius-`t` Gauss seminorm on `Polynomial R` extending `w : BerkovichSeminorm R`. -/
noncomputable def polyRadiusGauss {R : Type*} [CommRing R] (w : BerkovichSeminorm R) (t : ℝ≥0) :
    BerkovichSeminorm (Polynomial R) :=
  (gaussSkeleton w (radiusTropPoint t)).comap (polynomialRingEquivAddMonoidAlgebra R).toRingHom
/-- Evaluation formula for `polyRadiusGauss w t` as a supremum over `f.support`. -/
theorem polyRadiusGauss_apply {R : Type*} [CommRing R] (w : BerkovichSeminorm R) (t : ℝ≥0)
    (f : Polynomial R) :
    polyRadiusGauss w t f =
      (((f.support.sup fun n ↦ w.toNNReal (f.coeff n) * t ^ n) : ℝ≥0) : ℝ) := by
  rw [polyRadiusGauss, comap_apply, gaussSkeleton_apply, monomialGaussFun_def]
  congr 1; refine Finset.sup_congr rfl fun n _ ↦ Subtype.ext ?_
  change w (f.coeff n) * (WithTop.expNeg (radiusTropPoint t n) : ℝ) = w (f.coeff n) * (t : ℝ) ^ n
  rw [expNeg_radiusTropPoint_apply]
/-- Unit Gauss point `η_{v₀, 1}` on `Polynomial A` extending `v₀ : BerkovichSeminorm A`. -/
noncomputable abbrev polyGaussPoint (v₀ : BerkovichSeminorm A) : BerkovichSeminorm (Polynomial A) :=
  polyRadiusGauss v₀ 1
/-- Restricting `polyRadiusGauss w t` along `Polynomial.C` recovers `w`. -/
@[simp, grind =]
theorem comap_C_polyRadiusGauss {R : Type*} [CommRing R] (w : BerkovichSeminorm R) (t : ℝ≥0) :
    (polyRadiusGauss w t).comap Polynomial.C = w := by
  ext r; rw [comap_apply, polyRadiusGauss, comap_apply]
  have hC : (polynomialRingEquivAddMonoidAlgebra R).toRingHom (Polynomial.C r) =
      AddMonoidAlgebra.single 0 r := rfl
  rw [hC, gaussSkeleton_single, expNeg_radiusTropPoint_apply, pow_zero, mul_one]
/-- Value of `polyRadiusGauss w t` on `Polynomial.X` equals `t`. -/
@[simp, grind =]
theorem polyRadiusGauss_X {R : Type*} [CommRing R] (w : BerkovichSeminorm R) (t : ℝ≥0) :
    polyRadiusGauss w t Polynomial.X = (t : ℝ) := by
  rw [polyRadiusGauss, comap_apply]
  have hX : (polynomialRingEquivAddMonoidAlgebra R).toRingHom Polynomial.X =
      AddMonoidAlgebra.single 1 1 := rfl
  rw [hX, gaussSkeleton_single, map_one, one_mul, expNeg_radiusTropPoint_apply, pow_one]
/-- Each coefficient bound `w (f.coeff n) * t ^ n ≤ polyRadiusGauss w t f`. -/
theorem coeff_mul_pow_le_polyRadiusGauss {R : Type*} [CommRing R] (w : BerkovichSeminorm R)
    (t : ℝ≥0) (f : Polynomial R) (n : ℕ) :
    w (f.coeff n) * (t : ℝ) ^ n ≤ polyRadiusGauss w t f := by
  have h := term_le_monomialGaussFun w (radiusTropPoint t)
    (polynomialRingEquivAddMonoidAlgebra R f) n
  rwa [expNeg_radiusTropPoint_apply] at h
/-- Upper bound criterion for `polyRadiusGauss w t f`. -/
theorem polyRadiusGauss_le_iff {R : Type*} [CommRing R] (w : BerkovichSeminorm R) (t : ℝ≥0)
    (f : Polynomial R) {M : ℝ} (hM : 0 ≤ M) :
    polyRadiusGauss w t f ≤ M ↔ ∀ n ∈ f.support, w (f.coeff n) * (t : ℝ) ^ n ≤ M := by
  rw [polyRadiusGauss, comap_apply, gaussSkeleton_apply]
  have h := monomialGaussFun_le_iff w (radiusTropPoint t)
    (polynomialRingEquivAddMonoidAlgebra R f) hM
  simp only [expNeg_radiusTropPoint_apply] at h; exact h
/-- Closed Berkovich unit disc over `v₀ : BerkovichSeminorm A`. -/
def closedUnitDiscSet (v₀ : BerkovichSeminorm A) : Set (BerkovichSeminorm (Polynomial A)) :=
  {v | v.comap Polynomial.C = v₀ ∧ v Polynomial.X ≤ 1}
/-- Closed Berkovich unit disc carrier over `(A, v₀)`. -/
abbrev ClosedUnitDisc (v₀ : BerkovichSeminorm A) : Type u := ↥(closedUnitDiscSet v₀)
/-- Membership characterization for `closedUnitDiscSet v₀`. -/
@[simp, grind =] theorem mem_closedUnitDiscSet_iff {v₀ : BerkovichSeminorm A}
    {v : BerkovichSeminorm (Polynomial A)} :
    v ∈ closedUnitDiscSet v₀ ↔ v.comap Polynomial.C = v₀ ∧ v Polynomial.X ≤ 1 := by rfl
/-- `closedUnitDiscSet v₀` is closed in `BerkovichSeminorm (Polynomial A)`. -/
theorem isClosed_closedUnitDiscSet (v₀ : BerkovichSeminorm A) :
    IsClosed (closedUnitDiscSet v₀) :=
  (isClosed_eq (continuous_comap Polynomial.C) continuous_const).inter
    (isClosed_le (continuous_eval Polynomial.X) continuous_const)
/-- The Gauss point `polyGaussPoint v₀` belongs to `closedUnitDiscSet v₀`. -/
theorem polyGaussPoint_mem_closedUnitDiscSet (v₀ : BerkovichSeminorm A) :
    polyGaussPoint v₀ ∈ closedUnitDiscSet v₀ :=
  ⟨comap_C_polyRadiusGauss v₀ 1, by simp [polyGaussPoint]⟩
/-- Every seminorm `v ∈ closedUnitDiscSet v₀` is bounded above by `polyGaussPoint v₀`. -/
theorem le_polyGaussPoint_of_mem_closedUnitDiscSet {v₀ : BerkovichSeminorm A}
    {v : BerkovichSeminorm (Polynomial A)} (hv : v ∈ closedUnitDiscSet v₀)
    (f : Polynomial A) : v f ≤ polyGaussPoint v₀ f := by
  let M : ℝ := polyGaussPoint v₀ f
  change v f ≤ M
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  have hult : v.toMulRingSeminorm.IsUltrametric := v.map_add_le_max'
  refine hult.finset_sum_le f.support _
    (_root_.BerkovichSeminorm.apply_nonneg (polyGaussPoint v₀) f) fun n _ ↦ ?_
  change v (Polynomial.C (f.coeff n) * Polynomial.X ^ n) ≤ M
  rw [map_mul, _root_.map_pow, ← comap_apply, hv.1]
  calc v₀ (f.coeff n) * v Polynomial.X ^ n
      ≤ v₀ (f.coeff n) * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (_root_.BerkovichSeminorm.apply_nonneg v _) hv.2)
        (_root_.BerkovichSeminorm.apply_nonneg v₀ _)
    _ = v₀ (f.coeff n) * (1 : ℝ) ^ n := by simp
    _ ≤ M := coeff_mul_pow_le_polyRadiusGauss v₀ 1 f n
/-- Formal Taylor shift `R[T] →+* (R[T])[S]` sending `T ↦ T + S`. -/
noncomputable def taylorShiftHom (R : Type*) [CommRing R] :
    Polynomial R →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
    (Polynomial.X + Polynomial.C Polynomial.X)
private theorem coeff_zero_taylorShiftHom {R : Type*} [CommRing R] (f : Polynomial R) :
    (taylorShiftHom R f).coeff 0 = f := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [taylorShiftHom]
private theorem eval_sub_taylorShiftHom {R : Type*} [CommRing R] (f : Polynomial R) :
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C Polynomial.X)
      (taylorShiftHom R f) = f.map Polynomial.C := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [taylorShiftHom, map_mul, _root_.map_pow, coe_eval₂RingHom,
      Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    rw [Polynomial.eval₂_C, RingHom.comp_apply, Polynomial.eval₂_C, Polynomial.eval₂_X,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_add_cancel]
/-- Berkovich's disc-radius deformation operator on `BerkovichSeminorm (Polynomial A)`. -/
noncomputable def discDeformation (t : ℝ≥0) (v : BerkovichSeminorm (Polynomial A)) :
    BerkovichSeminorm (Polynomial A) :=
  (polyRadiusGauss v t).comap (taylorShiftHom A)
/-- Joint continuity of `(t, v) ↦ discDeformation t v`. -/
theorem continuous_discDeformation :
    Continuous (fun p : ℝ≥0 × BerkovichSeminorm (Polynomial A) ↦ discDeformation p.1 p.2) := by
  rw [isEmbedding_coe.continuous_iff]
  refine continuous_pi fun f ↦ ?_
  let F := taylorShiftHom A f
  rw [show (fun a : ℝ≥0 × BerkovichSeminorm (Polynomial A) ↦
        (DFunLike.coe ∘ fun p : ℝ≥0 × BerkovichSeminorm (Polynomial A) ↦
          discDeformation p.1 p.2) a f) =
      fun p ↦ (((F.support.sup fun n ↦ p.2.toNNReal (F.coeff n) * p.1 ^ n) : ℝ≥0) : ℝ) by
    funext p; exact polyRadiusGauss_apply p.2 p.1 F]
  refine NNReal.continuous_coe.comp ?_
  induction F.support using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert n _ _ ih =>
    simp only [Finset.sup_insert]
    exact (((continuous_toNNReal_eval (F.coeff n)).comp continuous_snd).mul
      (continuous_fst.pow n)).sup ih
/-- At radius `t = 0`, `discDeformation 0 v = v`. -/
@[simp, grind =] theorem discDeformation_zero (v : BerkovichSeminorm (Polynomial A)) :
    discDeformation 0 v = v := by
  ext f; change polyRadiusGauss v 0 (taylorShiftHom A f) = v f
  apply le_antisymm
  · rw [polyRadiusGauss_le_iff v 0 _ (_root_.BerkovichSeminorm.apply_nonneg v f)]
    rintro (_ | _) _ <;> simp [coeff_zero_taylorShiftHom]
  · simpa [coeff_zero_taylorShiftHom] using
      coeff_mul_pow_le_polyRadiusGauss v 0 (taylorShiftHom A f) 0
/-- `discDeformation t` preserves `closedUnitDiscSet v₀` for all `t ≤ 1`. -/
theorem discDeformation_mem_closedUnitDiscSet {v₀ : BerkovichSeminorm A} {t : ℝ≥0} (ht : t ≤ 1)
    {v : BerkovichSeminorm (Polynomial A)} (hv : v ∈ closedUnitDiscSet v₀) :
    discDeformation t v ∈ closedUnitDiscSet v₀ := by
  refine ⟨?_, ?_⟩
  · ext a; change polyRadiusGauss v t (taylorShiftHom A (Polynomial.C a)) = v₀ a
    rw [show taylorShiftHom A (Polynomial.C a) = Polynomial.C (Polynomial.C a) by
      simp [taylorShiftHom], ← comap_apply, comap_C_polyRadiusGauss, ← comap_apply, hv.1]
  · change polyRadiusGauss v t (taylorShiftHom A Polynomial.X) ≤ 1
    rw [show taylorShiftHom A Polynomial.X = Polynomial.X + Polynomial.C Polynomial.X by
      simp [taylorShiftHom]]
    refine ((polyRadiusGauss v t).map_add_le_max' _ _).trans (max_le ?_ ?_)
    · change polyRadiusGauss v t Polynomial.X ≤ 1; rw [polyRadiusGauss_X]; exact_mod_cast ht
    · change polyRadiusGauss v t (Polynomial.C Polynomial.X) ≤ 1
      rw [← comap_apply, comap_C_polyRadiusGauss]; exact hv.2
/-- At radius `t = 1`, `discDeformation 1` sends every point of `closedUnitDiscSet v₀` to the
Gauss point `polyGaussPoint v₀`. -/
theorem discDeformation_one_of_mem_closedUnitDiscSet {v₀ : BerkovichSeminorm A}
    {v : BerkovichSeminorm (Polynomial A)} (hv : v ∈ closedUnitDiscSet v₀) :
    discDeformation 1 v = polyGaussPoint v₀ := by
  ext f
  apply le_antisymm
    (le_polyGaussPoint_of_mem_closedUnitDiscSet (discDeformation_mem_closedUnitDiscSet le_rfl hv) f)
  let G := taylorShiftHom A f
  let w := polyRadiusGauss v 1
  have hw_ult : w.toMulRingSeminorm.IsUltrametric := w.map_add_le_max'
  let ψ := Polynomial.eval₂RingHom Polynomial.C
    (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial A))
  have hXsub : w (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial A)) ≤ 1 := by
    rw [sub_eq_add_neg]; refine (w.map_add_le_max' _ _).trans (max_le ?_ ?_)
    · change polyRadiusGauss v 1 Polynomial.X ≤ 1; simp
    · change w (-Polynomial.C (Polynomial.X : Polynomial A)) ≤ 1
      rw [_root_.BerkovichSeminorm.map_neg, ← comap_apply, comap_C_polyRadiusGauss]; exact hv.2
  have hsub_le : w (ψ G) ≤ polyRadiusGauss v 1 G := by
    let M : ℝ := polyRadiusGauss v 1 G
    change w (ψ G) ≤ M
    conv_lhs => rw [G.as_sum_support_C_mul_X_pow, map_sum]
    refine hw_ult.finset_sum_le G.support _
      (_root_.BerkovichSeminorm.apply_nonneg _ G) fun n _ ↦ ?_
    change w (ψ (Polynomial.C (G.coeff n) * Polynomial.X ^ n)) ≤ M
    rw [show ψ (Polynomial.C (G.coeff n) * Polynomial.X ^ n) =
        Polynomial.C (G.coeff n) * (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial A)) ^
          n by simp [ψ], map_mul, _root_.map_pow]
    have hC : w (Polynomial.C (G.coeff n)) = v (G.coeff n) := by
      change polyRadiusGauss v 1 (Polynomial.C (G.coeff n)) = v (G.coeff n)
      rw [← comap_apply, comap_C_polyRadiusGauss]
    calc w (Polynomial.C (G.coeff n)) *
          w (Polynomial.X - Polynomial.C (Polynomial.X : Polynomial A)) ^ n
        ≤ v (G.coeff n) * 1 := by
          rw [hC]; exact mul_le_mul_of_nonneg_left
            (pow_le_one₀ (_root_.BerkovichSeminorm.apply_nonneg w _) hXsub)
            (_root_.BerkovichSeminorm.apply_nonneg v _)
      _ = v (G.coeff n) * (1 : ℝ) ^ n := by simp
      _ ≤ M := coeff_mul_pow_le_polyRadiusGauss v 1 G n
  have hmap_eq : w (f.map Polynomial.C) = polyGaussPoint v₀ f := by
    rw [polyRadiusGauss_apply, polyRadiusGauss_apply]; congr 1
    rw [Polynomial.support_map_of_injective f Polynomial.C_injective]
    refine Finset.sup_congr rfl fun n _ ↦ ?_
    rw [Polynomial.coeff_map]; congr 1; ext
    change v (Polynomial.C (f.coeff n)) = v₀ (f.coeff n); rw [← comap_apply, hv.1]
  rwa [eval_sub_taylorShiftHom f, hmap_eq] at hsub_le
/-- The Gauss point `polyGaussPoint v₀` is fixed by `discDeformation t` for all `t ≤ 1`. -/
@[simp, grind =]
theorem discDeformation_polyGaussPoint {v₀ : BerkovichSeminorm A} {t : ℝ≥0} (ht : t ≤ 1) :
    discDeformation t (polyGaussPoint v₀) = polyGaussPoint v₀ := by
  ext f; apply le_antisymm
  · exact le_polyGaussPoint_of_mem_closedUnitDiscSet
      (discDeformation_mem_closedUnitDiscSet ht (polyGaussPoint_mem_closedUnitDiscSet v₀)) f
  · simpa [coeff_zero_taylorShiftHom, discDeformation] using
      coeff_mul_pow_le_polyRadiusGauss (polyGaussPoint v₀) t (taylorShiftHom A f) 0
/-- Continuous deformation homotopy `I × ClosedUnitDisc v₀ → ClosedUnitDisc v₀` contracting the
closed Berkovich unit disc strongly onto its Gauss point. -/
noncomputable def discStrongDeformationHomotopy (v₀ : BerkovichSeminorm A) :
    C(I × ClosedUnitDisc v₀, ClosedUnitDisc v₀) where
  toFun p := ⟨discDeformation ⟨(p.1 : ℝ), p.1.2.1⟩ p.2.1,
    discDeformation_mem_closedUnitDiscSet (by exact_mod_cast p.1.2.2) p.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_discDeformation.comp
      ((Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
        (continuous_subtype_val.comp continuous_snd))) _
/-- At `t = 0`, `discStrongDeformationHomotopy v₀` is the identity on `ClosedUnitDisc v₀`. -/
@[simp, grind =]
theorem discStrongDeformationHomotopy_zero (v₀ : BerkovichSeminorm A) (x : ClosedUnitDisc v₀) :
    discStrongDeformationHomotopy v₀ (0, x) = x :=
  Subtype.ext (discDeformation_zero x.1)
/-- At `t = 1`, `discStrongDeformationHomotopy v₀` collapses `ClosedUnitDisc v₀` to the Gauss
point. -/
@[simp, grind =]
theorem discStrongDeformationHomotopy_one (v₀ : BerkovichSeminorm A) (x : ClosedUnitDisc v₀) :
    discStrongDeformationHomotopy v₀ (1, x) =
      ⟨polyGaussPoint v₀, polyGaussPoint_mem_closedUnitDiscSet v₀⟩ :=
  Subtype.ext (discDeformation_one_of_mem_closedUnitDiscSet x.2)
/-- `discStrongDeformationHomotopy v₀` fixes the Gauss point throughout `I`. -/
@[simp, grind =] theorem discStrongDeformationHomotopy_gauss (v₀ : BerkovichSeminorm A) (t : I) :
    discStrongDeformationHomotopy v₀
      (t, ⟨polyGaussPoint v₀, polyGaussPoint_mem_closedUnitDiscSet v₀⟩) =
      ⟨polyGaussPoint v₀, polyGaussPoint_mem_closedUnitDiscSet v₀⟩ :=
  Subtype.ext (discDeformation_polyGaussPoint (by exact_mod_cast t.2.2))
/-- Homotopy equivalence between the singleton Gauss skeleton and `ClosedUnitDisc v₀` induced by
`discStrongDeformationHomotopy v₀`. -/
noncomputable def closedUnitDiscHomotopyEquivGauss (v₀ : BerkovichSeminorm A) :
    ({⟨polyGaussPoint v₀, polyGaussPoint_mem_closedUnitDiscSet v₀⟩} :
      Set (ClosedUnitDisc v₀)) ≃ₕ ClosedUnitDisc v₀ :=
  let g₀ : ClosedUnitDisc v₀ := ⟨polyGaussPoint v₀, polyGaussPoint_mem_closedUnitDiscSet v₀⟩
  (ContinuousMap.HomotopyEquiv.ofRetraction (B := Set.univ) (Set.subset_univ {g₀})
    ⟨fun _ ↦ ⟨g₀, rfl⟩, continuous_const⟩ (fun ⟨a, ha⟩ ↦ by subst ha; rfl)
    { toFun := fun p ↦ ⟨discStrongDeformationHomotopy v₀ ((unitInterval.symm p.1 : I), p.2.1),
        Set.mem_univ _⟩
      continuous_toFun := Continuous.subtype_mk
        ((discStrongDeformationHomotopy v₀).continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun b ↦ Subtype.ext (by simp [g₀])
      map_one_left := fun b ↦ Subtype.ext (by simp) }).trans
    (Homeomorph.Set.univ (ClosedUnitDisc v₀)).toHomotopyEquiv
end ClosedUnitDisc
end BerkovichSeminorm

/-! ### 3. Completed Residue Fields and Abhyankar Curve Point Classification -/

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry
/-- Berkovich's four-fold point classification on curves over non-Archimedean fields. -/
inductive BerkovichCurvePointType : Type
  /-- Classical / algebraic-completion-embedded points (`s = 0, t = 0`). -/
  | typeI
  /-- Divisorial / residually transcendental points (`s = 0, t = 1`). -/
  | typeII
  /-- Irrational-radius points (`s = 1, t = 0`). -/
  | typeIII
  /-- Immediate transcendental spherical-incompleteness points (`s = 0, t = 0`, non-Type I). -/
  | typeIV
  deriving DecidableEq, Repr
private noncomputable def coeCompletionRingHom {F : Type*} [Field F] (w : AbsoluteValue F ℝ) :
    F →+* w.Completion where
  toFun a := (WithAbs.toAbs w a : w.Completion)
  map_zero' := AbsoluteValue.Completion.coe_zero
  map_one' := AbsoluteValue.Completion.coe_one
  map_add' a b := AbsoluteValue.Completion.coe_add (WithAbs.toAbs w a) (WithAbs.toAbs w b)
  map_mul' a b := AbsoluteValue.Completion.coe_mul (WithAbs.toAbs w a) (WithAbs.toAbs w b)
private theorem isUltrametricDist_completion {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) : IsUltrametricDist w.Completion := by
  refine ⟨fun x y z ↦ ?_⟩
  refine AbsoluteValue.Completion.induction_on x
    (isClosed_le (continuous_id.dist continuous_const)
      ((continuous_id.dist continuous_const).max continuous_const)) fun a ↦ ?_
  refine AbsoluteValue.Completion.induction_on y
    (isClosed_le continuous_const
      ((continuous_const.dist continuous_id).max (continuous_id.dist continuous_const))) fun b ↦ ?_
  refine AbsoluteValue.Completion.induction_on z
    (isClosed_le (continuous_const.dist continuous_id)
      (continuous_const.max (continuous_const.dist continuous_id))) fun c ↦ ?_
  simp only [dist_eq_norm, ← AbsoluteValue.Completion.coe_sub, AbsoluteValue.Completion.norm_coe,
    WithAbs.ofAbs_sub]
  rw [show a.ofAbs - c.ofAbs = (a.ofAbs - b.ofAbs) + (b.ofAbs - c.ofAbs) by ring]
  exact hw _ _

namespace Scheme.BerkovichAnalytification
section CompletedResidueAndTypes
variable {K : Type u} [NormedField K]
variable {X : Scheme.{u}} [X.Over (Spec (.of K))]
/-- Promote `p.seminorm` at `p : X.BerkovichAnalytification K` to a `BerkovichSeminorm` on
`X.residueField p.point`. -/
def toBerkovichSeminorm (p : X.BerkovichAnalytification K) :
    _root_.BerkovichSeminorm (X.residueField p.point) := ⟨p.seminorm, p.isUltrametric⟩
/-- Underlying real absolute value on the residue field `X.residueField p.point` defined by `p`. -/
noncomputable def absVal (p : X.BerkovichAnalytification K) :
    AbsoluteValue (X.residueField p.point) ℝ where
  toFun := p.seminorm
  map_mul' := map_mul p.seminorm
  nonneg' := apply_nonneg p.seminorm
  eq_zero' _ := p.seminorm_eq_zero_iff
  add_le' := map_add_le_add p.seminorm
/-- Evaluation of `absVal p` equals `p.seminorm`. -/
@[simp, grind =]
theorem absVal_apply (p : X.BerkovichAnalytification K) (a : X.residueField p.point) :
    absVal p a = p.seminorm a := by rfl
/-- `absVal p` is non-Archimedean on `X.residueField p.point`. -/
theorem isNonarchimedean_absVal (p : X.BerkovichAnalytification K) :
    IsNonarchimedean (absVal p) := p.isUltrametric
/-- Berkovich's completed residue field `ℋ(p)` at `p : X.BerkovichAnalytification K`. -/
abbrev CompletedResidueField (p : X.BerkovichAnalytification K) : Type u :=
  (absVal p).Completion
/-- `CompletedResidueField p` inherits an ultrametric distance from `p.isUltrametric`. -/
noncomputable instance instIsUltrametricDistCompletedResidueField
    (p : X.BerkovichAnalytification K) : IsUltrametricDist (CompletedResidueField p) :=
  isUltrametricDist_completion p.isUltrametric
/-- Canonical isometric ring homomorphism `K →+* CompletedResidueField p`. -/
noncomputable def baseToCompletedResidueField (p : X.BerkovichAnalytification K) :
    K →+* CompletedResidueField p :=
  (coeCompletionRingHom (absVal p)).comp (X.residueFieldFromBase K p.point)
/-- `baseToCompletedResidueField p` preserves norms isometrically. -/
@[simp, grind =]
theorem norm_baseToCompletedResidueField (p : X.BerkovichAnalytification K) (c : K) :
    ‖baseToCompletedResidueField p c‖ = ‖c‖ := by
  change ‖((WithAbs.toAbs (absVal p) (X.residueFieldFromBase K p.point c) :
    WithAbs (absVal p)) : CompletedResidueField p)‖ = ‖c‖
  rw [AbsoluteValue.Completion.norm_coe, WithAbs.ofAbs_toAbs, absVal_apply, p.extends_norm]
/-- Nonzero elements of the completed residue field `ℋ(p)` have the exact same set of norms as
nonzero elements of the algebraic residue field `κ(p)` (`|ℋ(p)^×| = |κ(p)^×|`). -/
theorem exists_residue_norm_eq_of_ne_zero (p : X.BerkovichAnalytification K)
    {z : CompletedResidueField p} (hz : z ≠ 0) :
    ∃ a : X.residueField p.point, a ≠ 0 ∧ p.seminorm a = ‖z‖ := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨w, hw⟩ := Metric.denseRange_iff.mp (AbsoluteValue.Completion.denseRange_coe (absVal p))
    z ‖z‖ hpos
  have hw1 : ‖(w : CompletedResidueField p) - z‖ < ‖z‖ := by rwa [dist_comm, dist_eq_norm] at hw
  have hw2 : ‖z - (w : CompletedResidueField p)‖ < ‖z‖ := by rwa [dist_eq_norm] at hw
  have heq : ‖(w : CompletedResidueField p)‖ = ‖z‖ := by
    refine le_antisymm ?_ (by_contra fun hlt ↦ ?_)
    · have h1 := IsUltrametricDist.norm_add_le_max ((w : CompletedResidueField p) - z) z
      rw [sub_add_cancel] at h1; exact h1.trans (max_le hw1.le le_rfl)
    · push Not at hlt
      have h2 := IsUltrametricDist.norm_add_le_max (z - (w : CompletedResidueField p))
        (w : CompletedResidueField p)
      rw [sub_add_cancel] at h2; exact not_lt_of_ge h2 (max_lt hw2 hlt)
  refine ⟨w.ofAbs, fun h0 ↦ ?_, by rwa [AbsoluteValue.Completion.norm_coe, absVal_apply] at heq⟩
  have hnorm0 : ‖(w : CompletedResidueField p)‖ = 0 := by
    rw [AbsoluteValue.Completion.norm_coe, absVal_apply, h0, map_zero]
  linarith
/-- Additive subgroup of `ℝ` generated by `log ‖u‖` for `u ∈ Kˣ`. -/
noncomputable def baseLogValueSubgroup (F : Type u) [NormedField F] : AddSubgroup ℝ :=
  AddMonoidHom.range
    { toFun := fun u : Additive Fˣ ↦ Real.log ‖((Additive.toMul u : Fˣ) : F)‖
      map_zero' := by rw [toMul_zero, Units.val_one, norm_one, Real.log_one]
      map_add' := fun x y ↦ by
        rw [toMul_add, Units.val_mul, norm_mul,
          Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero _))
            (norm_ne_zero_iff.mpr (Units.ne_zero _))] }
/-- Logarithmic value subgroup `{log (p.seminorm u) | u ∈ κ(p)ˣ}` of `p` inside `ℝ`. -/
noncomputable def logValueSubgroup (p : X.BerkovichAnalytification K) : AddSubgroup ℝ :=
  AddMonoidHom.range
    { toFun := fun u : Additive (X.residueField p.point)ˣ ↦
        Real.log (p.seminorm ((Additive.toMul u : (X.residueField p.point)ˣ) :
          X.residueField p.point))
      map_zero' := by rw [toMul_zero, Units.val_one, map_one, Real.log_one]
      map_add' := fun x y ↦ by
        rw [toMul_add, Units.val_mul, map_mul,
          Real.log_mul (p.seminorm_pos_iff.mpr (Additive.toMul x).ne_zero).ne'
            (p.seminorm_pos_iff.mpr (Additive.toMul y).ne_zero).ne'] }
/-- `baseLogValueSubgroup K` is contained in `logValueSubgroup p`. -/
theorem baseLogValueSubgroup_le (p : X.BerkovichAnalytification K) :
    baseLogValueSubgroup K ≤ logValueSubgroup p := by
  rintro r ⟨u, rfl⟩
  refine ⟨Additive.ofMul (Units.map (X.residueFieldFromBase K p.point).toMonoidHom
    (Additive.toMul u)), ?_⟩
  change Real.log (p.seminorm (X.residueFieldFromBase K p.point (Additive.toMul u : Kˣ).1)) = _
  rw [p.extends_norm]; rfl
/-- Quotient abelian group `Γ_p / Γ_K` of logarithmic value groups at `p`. -/
abbrev RelLogValueGroup (p : X.BerkovichAnalytification K) : Type :=
  logValueSubgroup p ⧸ (baseLogValueSubgroup K).comap (logValueSubgroup p).subtype
/-- Abhyankar rational rank `s(p) = dim_ℚ ((Γ_p / Γ_K) ⊗_ℤ ℚ)` at `p`. -/
noncomputable def rationalRank (p : X.BerkovichAnalytification K) : Cardinal :=
  Module.rank ℚ (ℚ ⊗[ℤ] RelLogValueGroup p)

/-- Algebra structure on the valuation residue field `κ(p)~` over the base residue field `K̃`. -/
noncomputable local instance instResidueFieldValuationAlgebra [IsUltrametricDist K]
    (p : X.BerkovichAnalytification K) :
    Algebra (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (IsLocalRing.ResidueField p.valuationSubring) :=
  (IsLocalRing.ResidueField.map p.baseToValuationSubring).toAlgebra
/-- Abhyankar residue transcendence degree `t(p) = tr.deg_{K̃}(κ(p)~)` at `p`. -/
noncomputable def residueTrdeg [IsUltrametricDist K]
    (p : X.BerkovichAnalytification K) : Cardinal :=
  Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
    (IsLocalRing.ResidueField p.valuationSubring)

/-- Algebra structure on `X.residueField x` over the base field `K`. -/
noncomputable local instance instResidueFieldBaseAlgebra (x : X) : Algebra K (X.residueField x) :=
  (X.residueFieldFromBase K x).toAlgebra
/-- A Berkovich point `p` is of **Type I** if `κ(p)` admits a `K`-linear isometric embedding into
the completion of an algebraic ultrametric normed field extension of `K`. -/
def IsBerkovichTypeI (p : X.BerkovichAnalytification K) : Prop :=
  ∃ (L : Type u) (_ : Field L) (w : AbsoluteValue L ℝ) (_ : Algebra K L),
    Algebra.IsAlgebraic K L ∧ IsNonarchimedean w ∧ (∀ c : K, w (algebraMap K L c) = ‖c‖) ∧
    ∃ ι : X.residueField p.point →+* w.Completion,
      (∀ a, ‖ι a‖ = p.seminorm a) ∧
      (∀ c : K, ι (X.residueFieldFromBase K p.point c) =
        (WithAbs.toAbs w (algebraMap K L c) : w.Completion))
/-- Definitional unfolding of `IsBerkovichTypeI`. -/
theorem isBerkovichTypeI_def (p : X.BerkovichAnalytification K) :
    IsBerkovichTypeI p =
      ∃ (L : Type u) (_ : Field L) (w : AbsoluteValue L ℝ) (_ : Algebra K L),
        Algebra.IsAlgebraic K L ∧ IsNonarchimedean w ∧ (∀ c : K, w (algebraMap K L c) = ‖c‖) ∧
        ∃ ι : X.residueField p.point →+* w.Completion,
          (∀ a, ‖ι a‖ = p.seminorm a) ∧
          (∀ c : K, ι (X.residueFieldFromBase K p.point c) =
            (WithAbs.toAbs w (algebraMap K L c) : w.Completion)) := by rfl
/-- Every point `p` whose scheme point has algebraic residue field over `K` is a Type I point. -/
theorem isBerkovichTypeI_of_isAlgebraic (p : X.BerkovichAnalytification K)
    (halg : Algebra.IsAlgebraic K (X.residueField p.point)) : IsBerkovichTypeI p :=
  ⟨X.residueField p.point, inferInstance, absVal p, instResidueFieldBaseAlgebra p.point,
    halg, p.isUltrametric, fun c ↦ p.extends_norm c, coeCompletionRingHom (absVal p),
    fun a ↦ by
      change ‖((WithAbs.toAbs (absVal p) a : WithAbs (absVal p)) :
        CompletedResidueField p)‖ = _
      rw [AbsoluteValue.Completion.norm_coe, WithAbs.ofAbs_toAbs, absVal_apply],
    fun _ ↦ rfl⟩
/-- Every Type I Berkovich point has vanishing residue transcendence degree `residueTrdeg = 0`. -/
theorem residueTrdeg_eq_zero_of_isBerkovichTypeI [IsUltrametricDist K]
    {p : X.BerkovichAnalytification K} (hp : IsBerkovichTypeI p) :
    residueTrdeg p = 0 := by
  rw [residueTrdeg, trdeg_eq_zero_iff]
  rcases hp with ⟨L, _, w, _, halgL, hw_ult, hw_ext, ι, hι_norm, hι_base⟩
  have : IsUltrametricDist w.Completion := isUltrametricDist_completion hw_ult
  refine ⟨fun xbar ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective xbar
  obtain ⟨yw, hyw⟩ := Metric.denseRange_iff.mp (AbsoluteValue.Completion.denseRange_coe w)
    (ι x.1) 1 zero_lt_one
  rw [dist_comm, dist_eq_norm] at hyw
  let y : L := yw.ofAbs
  have hy_le : w y ≤ 1 := by
    have h1 : ‖(yw : w.Completion)‖ ≤ max ‖(yw : w.Completion) - ι x.1‖ ‖ι x.1‖ := by
      simpa [sub_add_cancel] using
        IsUltrametricDist.norm_add_le_max ((yw : w.Completion) - ι x.1) (ι x.1)
    rw [AbsoluteValue.Completion.norm_coe] at h1
    exact h1.trans (max_le hyw.le ((hι_norm x.1).le.trans (p.mem_valuationSubring_iff.mp x.2)))
  obtain ⟨P, hP_ne, hP_eval⟩ := halgL.isAlgebraic y
  have hsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP_ne
  obtain ⟨m, hm_supp, hm_max⟩ := P.support.exists_max_image (fun n ↦ ‖P.coeff n‖) hsupp
  have hPm_ne : P.coeff m ≠ 0 := Polynomial.mem_support_iff.mp hm_supp
  let c₀ : K := P.coeff m
  let cVal : ∀ n ∈ P.support, NormedField.valuationSubring K := fun n hn ↦
    ⟨P.coeff n / c₀, by
      rw [NormedField.mem_valuationSubring_iff, norm_div]
      exact (div_le_one (norm_pos_iff.mpr hPm_ne)).mpr (hm_max n hn)⟩
  let Qk : Polynomial (NormedField.valuationSubring K) :=
    ∑ n ∈ P.support.attach, Polynomial.monomial n.1 (cVal n.1 n.2)
  let Qres : Polynomial (IsLocalRing.ResidueField (NormedField.valuationSubring K)) :=
    Qk.map (IsLocalRing.residue (NormedField.valuationSubring K))
  have hQres_ne : Qres ≠ 0 := by
    intro h0
    have hcm : Qres.coeff m = 0 := by rw [h0]; rfl
    have hQkm : Qk.coeff m = cVal m hm_supp := by
      change Polynomial.lcoeff _ m Qk = _; rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
      rw [Finset.sum_eq_single ⟨m, hm_supp⟩]
      · simp
      · intro b _ hb; split_ifs with h
        · exact absurd (Subtype.ext h) hb
        · rfl
      · intro hm'; exact absurd (Finset.mem_attach _ ⟨m, hm_supp⟩) hm'
    rw [Polynomial.coeff_map, hQkm, show cVal m hm_supp = 1 from Subtype.ext (div_self hPm_ne),
      map_one] at hcm
    exact one_ne_zero hcm
  refine ⟨Qres, hQres_ne, ?_⟩
  let zVal : p.valuationSubring :=
    ∑ n ∈ P.support.attach, p.baseToValuationSubring (cVal n.1 n.2) * x ^ n.1
  have haeval_eq : Polynomial.aeval (IsLocalRing.residue p.valuationSubring x) Qres =
      IsLocalRing.residue p.valuationSubring zVal := by
    simp only [Qres, Qk, zVal, Polynomial.map_sum, map_sum, Polynomial.map_monomial,
      Polynomial.aeval_monomial, map_mul, map_pow]; rfl
  rw [haeval_eq, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    p.mem_nonunits_valuationSubring_iff, ← hι_norm zVal.1]
  have hy_zero : (∑ n ∈ P.support, algebraMap K L (P.coeff n / c₀) * y ^ n) = 0 := by
    have hPeval : (∑ n ∈ P.support, algebraMap K L (P.coeff n) * y ^ n) = 0 := by
      have h1 := hP_eval
      rw [Polynomial.aeval_def, ← Polynomial.coe_eval₂RingHom,
        P.as_sum_support_C_mul_X_pow, map_sum] at h1
      simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X] using h1
    have hmul : algebraMap K L c₀⁻¹ * (∑ n ∈ P.support, algebraMap K L (P.coeff n) * y ^ n) =
        ∑ n ∈ P.support, algebraMap K L (P.coeff n / c₀) * y ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [div_eq_inv_mul, map_mul, mul_assoc]
    rw [← hmul, hPeval, mul_zero]
  have hdiff : ι zVal.1 =
      ∑ n ∈ P.support, (WithAbs.toAbs w (algebraMap K L (P.coeff n / c₀)) : w.Completion) *
        ((ι x.1) ^ n - (yw : w.Completion) ^ n) := by
    have hz1 : ι zVal.1 = ∑ n ∈ P.support,
        (WithAbs.toAbs w (algebraMap K L (P.coeff n / c₀)) : w.Completion) * (ι x.1) ^ n := by
      have hcoe_z : zVal.1 = ∑ n ∈ P.support,
          X.residueFieldFromBase K p.point (P.coeff n / c₀) * x.1 ^ n := by
        change p.valuationSubring.subtype zVal = _; rw [map_sum]
        simp only [cVal, map_mul, map_pow]
        exact Finset.sum_attach P.support
          (fun n ↦ X.residueFieldFromBase K p.point (P.coeff n / c₀) * x.1 ^ n)
      rw [hcoe_z]; simp only [map_sum, map_mul, map_pow, hι_base]
    have hz2 : (∑ n ∈ P.support,
        (WithAbs.toAbs w (algebraMap K L (P.coeff n / c₀)) : w.Completion) *
          (yw : w.Completion) ^ n) = 0 := by
      have h := map_sum (coeCompletionRingHom w)
        (fun n ↦ algebraMap K L (P.coeff n / c₀) * y ^ n) P.support
      rw [hy_zero, map_zero] at h
      simp only [coeCompletionRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        map_mul, map_pow] at h
      exact h.symm
    rw [hz1, ← sub_zero (∑ n ∈ P.support, _), ← hz2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ (mul_sub _ _ _).symm
  rw [hdiff]
  have hpow_lt : ∀ n : ℕ, ‖(ι x.1) ^ n - (yw : w.Completion) ^ n‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show (ι x.1) ^ (k + 1) - (yw : w.Completion) ^ (k + 1) =
          (ι x.1 - (yw : w.Completion)) * (ι x.1) ^ k +
            (yw : w.Completion) * ((ι x.1) ^ k - (yw : w.Completion) ^ k) by
        simp [pow_succ]; ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul, norm_sub_rev, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
          ((hι_norm x.1).le.trans (p.mem_valuationSubring_iff.mp x.2)))).trans_lt hyw
      · rw [norm_mul, AbsoluteValue.Completion.norm_coe]
        exact (mul_le_of_le_one_left (norm_nonneg _) hy_le).trans_lt ih
  have hterm_lt : ∀ n ∈ P.support,
      ‖(WithAbs.toAbs w (algebraMap K L (P.coeff n / c₀)) : w.Completion) *
        ((ι x.1) ^ n - (yw : w.Completion) ^ n)‖ < 1 := by
    intro n hn
    rw [norm_mul, AbsoluteValue.Completion.norm_coe, WithAbs.ofAbs_toAbs, hw_ext, norm_div]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one (norm_pos_iff.mpr hPm_ne)).mpr (hm_max n hn))).trans_lt (hpow_lt n)
  have hsum_lt : ∀ (S : Finset ℕ), S.Nonempty → (∀ n ∈ S,
      ‖(WithAbs.toAbs w (algebraMap K L (P.coeff n / c₀)) : w.Completion) *
        ((ι x.1) ^ n - (yw : w.Completion) ^ n)‖ < 1) →
      ‖∑ n ∈ S, (WithAbs.toAbs w (algebraMap K L (P.coeff n / c₀)) : w.Completion) *
        ((ι x.1) ^ n - (yw : w.Completion) ^ n)‖ < 1 := by
    intro S hS hltS; classical
    induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simpa using hltS a (Finset.mem_singleton_self a)
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (hltS a (Finset.mem_insert_self a s))
            (ih hs_ne fun n hn ↦ hltS n (Finset.mem_insert_of_mem hn)))
  exact hsum_lt P.support hsupp hterm_lt
/-- Berkovich curve point-type classifier attached to `(IsBerkovichTypeI p, s(p), t(p))`. -/
noncomputable def curvePointType [IsUltrametricDist K]
    (p : X.BerkovichAnalytification K) : BerkovichCurvePointType := by
  classical
  exact if IsBerkovichTypeI p then .typeI
    else if residueTrdeg p ≠ 0 then .typeII
    else if rationalRank p ≠ 0 then .typeIII else .typeIV
/-- If `IsBerkovichTypeI p`, then `curvePointType p = .typeI`. -/
theorem curvePointType_eq_typeI_of_isBerkovichTypeI [IsUltrametricDist K]
    {p : X.BerkovichAnalytification K} (hp : IsBerkovichTypeI p) :
    curvePointType p = .typeI := by classical simp [curvePointType, hp]
/-- If `¬ IsBerkovichTypeI p` and `residueTrdeg p ≠ 0`, then `curvePointType p = .typeII`. -/
theorem curvePointType_eq_typeII [IsUltrametricDist K] {p : X.BerkovichAnalytification K}
    (h1 : ¬ IsBerkovichTypeI p) (ht : residueTrdeg p ≠ 0) : curvePointType p = .typeII := by
  classical simp [curvePointType, h1, ht]
/-- If `¬ IsBerkovichTypeI p`, `residueTrdeg p = 0`, and `rationalRank p ≠ 0`, then
`curvePointType p = .typeIII`. -/
theorem curvePointType_eq_typeIII [IsUltrametricDist K] {p : X.BerkovichAnalytification K}
    (h1 : ¬ IsBerkovichTypeI p) (ht : residueTrdeg p = 0) (hs : rationalRank p ≠ 0) :
    curvePointType p = .typeIII := by classical simp [curvePointType, h1, ht, hs]
/-- If `¬ IsBerkovichTypeI p`, `residueTrdeg p = 0`, and `rationalRank p = 0`, then
`curvePointType p = .typeIV`. -/
theorem curvePointType_eq_typeIV [IsUltrametricDist K] {p : X.BerkovichAnalytification K}
    (h1 : ¬ IsBerkovichTypeI p) (ht : residueTrdeg p = 0) (hs : rationalRank p = 0) :
    curvePointType p = .typeIV := by classical simp [curvePointType, h1, ht, hs]
end CompletedResidueAndTypes
end Scheme.BerkovichAnalytification

/-! ### 4. Affine Scheme Analytification Homeomorphism & Curve Type I / Type II Witnesses -/

namespace Scheme
open _root_.AlgebraicGeometry.Scheme
section AffineAnalytification
variable (K : Type u) [NormedField K] [IsUltrametricDist K]
variable (A : Type u) [CommRing A] [Algebra K A]
/-- Structural morphism making `Spec (.of A)` a scheme over `Spec (.of K)`. -/
noncomputable local instance instSpecAlgebraOver :
    _root_.AlgebraicGeometry.Scheme.Over (Spec (.of A)) (Spec (.of K)) where
  hom := Spec.map (CommRingCat.ofHom (algebraMap K A))
private theorem gammaSpecIso_inv_appTop_specMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : (ΓSpecIso (.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (ΓSpecIso (.of S)).inv :=
  (SpecΓIdentity.inv.naturality (CommRingCat.ofHom φ)).symm
private theorem spec_residueFieldIso_inv_algebraMap {R : Type u} [CommRing R]
    (x : PrimeSpectrum R) (r : R) :
    (Spec.residueFieldIso (.of R) x).inv (algebraMap R x.asIdeal.ResidueField r) =
      (Spec (.of R)).evaluation ⊤ x trivial ((ΓSpecIso (.of R)).inv r) := by
  have h := Spec.algebraMap_residueFieldIso_inv (.of R) x
  rw [(Spec (.of R)).germ_residue (U := ⊤) x trivial] at h; exact congrArg (fun φ ↦ φ.hom r) h
private theorem spec_residueFieldIso_hom_evaluation_top {R : Type u} [CommRing R]
    (x : PrimeSpectrum R) (r : R) :
    (Spec.residueFieldIso (.of R) x).hom
      ((Spec (.of R)).evaluation ⊤ x trivial ((ΓSpecIso (.of R)).inv r)) =
      algebraMap R x.asIdeal.ResidueField r := by
  rw [← spec_residueFieldIso_inv_algebraMap x r]
  exact congrArg (fun φ ↦ φ.hom (algebraMap R x.asIdeal.ResidueField r))
    (Spec.residueFieldIso (.of R) x).inv_hom_id
omit [IsUltrametricDist K] in
private theorem spec_evaluation_algebraMap (x : Spec (.of A)) (c : K) :
    (Spec (.of A)).evaluation ⊤ x trivial ((ΓSpecIso (.of A)).inv (algebraMap K A c)) =
      (Spec (.of A)).residueFieldFromBase K x c := by
  have hrf := congrArg (fun φ ↦ φ c) (residueFieldFromBase_eq_Γevaluation K (Spec (.of A)) x)
  dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hrf
  have hmap : (Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop
      ((ΓSpecIso (.of K)).inv c) = (ΓSpecIso (.of A)).inv (algebraMap K A c) := by
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] using
      congrArg (fun φ ↦ φ.hom c) (gammaSpecIso_inv_appTop_specMap (algebraMap K A))
  exact (congrArg ((Spec (.of A)).evaluation ⊤ x trivial) hmap).symm.trans hrf.symm
omit [IsUltrametricDist K] in
private theorem spec_residueFieldIso_hom_residueFieldFromBase (x : PrimeSpectrum A) (c : K) :
    (Spec.residueFieldIso (.of A) x).hom ((Spec (.of A)).residueFieldFromBase K x c) =
      algebraMap A x.asIdeal.ResidueField (algebraMap K A c) := by
  rw [← spec_evaluation_algebraMap K A x c, spec_residueFieldIso_hom_evaluation_top]
/-- Continuous map sending `p : (Spec (.of A)).BerkovichAnalytification K` to the induced
`BerkovichSeminorm A` in `BaseExtensionLocus K A`. -/
noncomputable def specAnalytificationToBaseExt :
    C((Spec (.of A)).BerkovichAnalytification K, BerkovichSeminorm.BaseExtensionLocus K A) where
  toFun p :=
    ⟨{ toFun := fun a ↦ (Spec (.of A)).evalNorm K ⊤ ((ΓSpecIso (.of A)).inv a) p
       map_zero' := by simp
       add_le' := fun a b ↦ by
         rw [map_add]
         exact (evalNorm_add_le_max ⊤ _ _ p).trans
           (max_le_add_of_nonneg (evalNorm_nonneg ⊤ _ p) (evalNorm_nonneg ⊤ _ p))
       neg' := fun a ↦ by
         rw [map_neg, evalNorm_of_mem (U := ⊤) _ trivial, evalNorm_of_mem (U := ⊤) _ trivial,
           map_neg, map_neg_eq_map]
       map_one' := by rw [map_one, evalNorm_one (U := ⊤) trivial]
       map_mul' := fun a b ↦ by rw [map_mul, evalNorm_mul]
       map_add_le_max' := fun a b ↦ by rw [map_add]; exact evalNorm_add_le_max ⊤ _ _ p },
      fun c ↦ by
        change (Spec (.of A)).evalNorm K ⊤ ((ΓSpecIso (.of A)).inv (algebraMap K A c)) p =
          ‖c‖
        rw [evalNorm_of_mem (U := ⊤) _ trivial, spec_evaluation_algebraMap K A p.point c,
          p.extends_norm]⟩
  continuous_toFun := Continuous.subtype_mk
    (_root_.BerkovichSeminorm.isEmbedding_coe.continuous_iff.mpr <| continuous_pi fun a ↦
      continuous_evalNorm_top ((ΓSpecIso (.of A)).inv a)) _
private theorem valuationOnPrime_supp_le {R : Type u} [CommRing R]
    (v : _root_.BerkovichSeminorm R) :
    v.toPrimeSpectrum.asIdeal ≤ v.toValuation.supp := by
  rw [v.supp_toValuation]; exact v.toPrimeSpectrum_asIdeal.le
private theorem valuationOnPrime_nzd_le {R : Type u} [CommRing R]
    (v : _root_.BerkovichSeminorm R) :
    nonZeroDivisors (R ⧸ v.toPrimeSpectrum.asIdeal) ≤
      (v.toValuation.onQuot (valuationOnPrime_supp_le v)).supp.primeCompl := by
  intro q hq hmem
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hrJ : r ∈ v.toPrimeSpectrum.asIdeal := by
    rw [v.toPrimeSpectrum_asIdeal, ← v.supp_toValuation, Valuation.mem_supp_iff]
    exact (Valuation.mem_supp_iff _ _).mp hmem
  exact nonZeroDivisors.ne_zero hq (Ideal.Quotient.eq_zero_iff_mem.mpr hrJ)
private noncomputable def valuationOnPrimeResidueField {R : Type u} [CommRing R]
    (v : _root_.BerkovichSeminorm R) : Valuation v.toPrimeSpectrum.asIdeal.ResidueField ℝ≥0 :=
  (v.toValuation.onQuot (valuationOnPrime_supp_le v)).extendToLocalization
    (valuationOnPrime_nzd_le v) v.toPrimeSpectrum.asIdeal.ResidueField
private theorem valuationOnPrimeResidueField_algebraMap {R : Type u} [CommRing R]
    (v : _root_.BerkovichSeminorm R) (r : R) :
    (valuationOnPrimeResidueField v (algebraMap R v.toPrimeSpectrum.asIdeal.ResidueField r) : ℝ) =
      v r := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ v.toPrimeSpectrum.asIdeal)
      v.toPrimeSpectrum.asIdeal.ResidueField r]
  dsimp only [valuationOnPrimeResidueField]
  rw [Valuation.extendToLocalization_apply_map_apply]
  exact v.coe_toValuation_apply r
private noncomputable def mulRingSeminormOfValuation {F : Type*} [Field F] (w : Valuation F ℝ≥0) :
    MulRingSeminorm F where
  toFun x := (w x : ℝ)
  map_zero' := by simp
  add_le' x y := (NNReal.coe_le_coe.mpr (w.map_add x y)).trans
    (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
  neg' _ := by simp
  map_one' := by simp
  map_mul' _ _ := by simp
/-- Construct a Berkovich analytification point on `Spec (.of A)` from
`v : PaperLib.BerkovichSeminorm.BaseExtensionLocus K A`. -/
noncomputable def baseExtToSpecAnalytificationFun
    (v : BerkovichSeminorm.BaseExtensionLocus K A) :
    (Spec (.of A)).BerkovichAnalytification K where
  point := v.1.toPrimeSpectrum
  seminorm := (mulRingSeminormOfValuation (valuationOnPrimeResidueField v.1)).comp
    (Spec.residueFieldIso (.of A) v.1.toPrimeSpectrum).hom.hom
  isUltrametric := MulRingSeminorm.IsUltrametric.comp
    (fun x y ↦ NNReal.coe_le_coe.mpr ((valuationOnPrimeResidueField v.1).map_add x y)) _
  extends_norm c := by
    change (valuationOnPrimeResidueField v.1
      ((Spec.residueFieldIso (.of A) v.1.toPrimeSpectrum).hom
        ((Spec (.of A)).residueFieldFromBase K v.1.toPrimeSpectrum c)) : ℝ) = ‖c‖
    rw [spec_residueFieldIso_hom_residueFieldFromBase K A v.1.toPrimeSpectrum c,
      valuationOnPrimeResidueField_algebraMap, v.2 c]
omit [IsUltrametricDist K] in
private theorem evalNorm_top_baseExtToSpecAnalytificationFun
    (v : BerkovichSeminorm.BaseExtensionLocus K A) (a : A) :
    (Spec (.of A)).evalNorm K ⊤ ((ΓSpecIso (.of A)).inv a)
      (baseExtToSpecAnalytificationFun K A v) = v.1 a := by
  rw [evalNorm_of_mem (U := ⊤) _ trivial]
  change (valuationOnPrimeResidueField v.1
    ((Spec.residueFieldIso (.of A) v.1.toPrimeSpectrum).hom
      ((Spec (.of A)).evaluation ⊤ v.1.toPrimeSpectrum trivial
        ((ΓSpecIso (.of A)).inv a))) : ℝ) = v.1 a
  rw [spec_residueFieldIso_hom_evaluation_top, valuationOnPrimeResidueField_algebraMap]
omit [IsUltrametricDist K] in
private theorem specAnalytification_left_inv (p : (Spec (.of A)).BerkovichAnalytification K) :
    baseExtToSpecAnalytificationFun K A (specAnalytificationToBaseExt K A p) = p := by
  let X := Spec (.of A); let γ := (ΓSpecIso (.of A)).inv
  let v := specAnalytificationToBaseExt K A p
  let pPt : PrimeSpectrum A := p.point
  let isoP := Spec.residueFieldIso (.of A) pPt
  have hiso_inv_zero : ∀ w : pPt.asIdeal.ResidueField, isoP.inv w = 0 ↔ w = 0 := fun w ↦
    ⟨fun h0 ↦ by
      have h := congrArg isoP.hom h0; rw [map_zero] at h
      exact (congrArg (fun φ ↦ φ.hom w) isoP.inv_hom_id).symm.trans h,
      fun h0 ↦ by rw [h0, map_zero]⟩
  have hpt : (baseExtToSpecAnalytificationFun K A v).point = p.point := by
    change (v.1.toPrimeSpectrum : PrimeSpectrum A) = pPt
    refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
    change X.evalNorm K ⊤ (γ a) p = 0 ↔ a ∈ pPt.asIdeal
    rw [evalNorm_of_mem (U := ⊤) (γ a) trivial, p.seminorm_eq_zero_iff]
    dsimp only [X, γ]
    rw [← spec_residueFieldIso_inv_algebraMap pPt a, hiso_inv_zero,
      IsScalarTower.algebraMap_apply A (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField a]
    exact ⟨fun h ↦ Ideal.Quotient.eq_zero_iff_mem.mp
      ((IsFractionRing.injective (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField)
        (h.trans (map_zero _).symm)),
      fun ha ↦ by
        change algebraMap (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField
          (Ideal.Quotient.mk pPt.asIdeal a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]⟩
  refine (_root_.AlgebraicGeometry.Scheme.BerkovichAnalytification.ext hpt.symm fun z ↦ ?_).symm
  have hagree_A : ∀ a : A, (baseExtToSpecAnalytificationFun K A v).seminorm
      ((X.residueFieldCongr hpt.symm).hom (X.evaluation ⊤ p.point trivial (γ a))) =
      p.seminorm (X.evaluation ⊤ p.point trivial (γ a)) := fun a ↦ by
    have hcongr : ∀ (x y : X) (hxy : x = y),
        (X.residueFieldCongr hxy).hom (X.evaluation ⊤ x trivial (γ a)) =
          X.evaluation ⊤ y trivial (γ a) := fun _ _ hxy ↦ by subst hxy; simp
    rw [hcongr _ _ hpt.symm, ← evalNorm_of_mem (U := ⊤) (γ a)
      (p := baseExtToSpecAnalytificationFun K A v) trivial,
      evalNorm_top_baseExtToSpecAnalytificationFun]
    dsimp only [X, γ]
    exact evalNorm_of_mem (U := ⊤) ((ΓSpecIso (.of A)).inv a) (p := p) trivial
  let z' : pPt.asIdeal.ResidueField := isoP.hom z
  obtain ⟨⟨q₁, s⟩, hqs⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ pPt.asIdeal)) z'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective s.1
  have hzb : z * X.evaluation ⊤ p.point trivial (γ b) = X.evaluation ⊤ p.point trivial (γ a) := by
    dsimp only [X, γ]
    rw [← spec_residueFieldIso_inv_algebraMap pPt a, ← spec_residueFieldIso_inv_algebraMap pPt b,
      show z = isoP.inv z' from (congrArg (fun φ ↦ φ.hom z) isoP.hom_inv_id).symm, ← map_mul]
    congr 1; rw [IsScalarTower.algebraMap_apply A (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField b,
      IsScalarTower.algebraMap_apply A (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField a]
    change z' * algebraMap _ _ (Ideal.Quotient.mk _ b) = algebraMap _ _ (Ideal.Quotient.mk _ a)
    rw [hb, hqs]
  have hb_ne : X.evaluation ⊤ p.point trivial (γ b) ≠ 0 := by
    dsimp only [X, γ]
    rw [← spec_residueFieldIso_inv_algebraMap pPt b, ne_eq, hiso_inv_zero]
    intro h0'
    rw [IsScalarTower.algebraMap_apply A (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField] at h0'
    exact nonZeroDivisors.ne_zero s.2 (hb ▸ (injective_iff_map_eq_zero _).mp
      (IsFractionRing.injective (A ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField) _ h0')
  let S₁ := (baseExtToSpecAnalytificationFun K A v).seminorm.comp
    (X.residueFieldCongr hpt.symm).hom.hom
  have hmul₁ : S₁ z * S₁ (X.evaluation ⊤ p.point trivial (γ b)) =
      S₁ (X.evaluation ⊤ p.point trivial (γ a)) := by rw [← map_mul, hzb]
  have hmul₂ : p.seminorm z * p.seminorm (X.evaluation ⊤ p.point trivial (γ b)) =
      p.seminorm (X.evaluation ⊤ p.point trivial (γ a)) := by rw [← map_mul, hzb]
  dsimp only [S₁, MulRingSeminorm.comp_apply] at hmul₁ ⊢
  rw [hagree_A b, hagree_A a] at hmul₁
  exact mul_right_cancel₀ (p.seminorm_pos_iff.mpr hb_ne).ne' (hmul₂.trans hmul₁.symm)
omit [IsUltrametricDist K] in
private theorem continuous_baseExtToSpecAnalytificationFun :
    Continuous (baseExtToSpecAnalytificationFun K A) := by
  let X := Spec (.of A); let γ := (ΓSpecIso (.of A)).inv
  rw [_root_.AlgebraicGeometry.Scheme.BerkovichAnalytification.continuous_iff]
  refine ⟨_root_.BerkovichSeminorm.continuous_toPrimeSpectrum.comp continuous_subtype_val,
    fun U f ↦ ?_⟩
  have hdom : IsOpen {t : BerkovichSeminorm.BaseExtensionLocus K A |
      (baseExtToSpecAnalytificationFun K A t).point ∈ U} :=
    U.2.preimage (_root_.BerkovichSeminorm.continuous_toPrimeSpectrum.comp continuous_subtype_val)
  rw [continuousOn_open_iff hdom]
  intro W hW; rw [isOpen_iff_forall_mem_open]; intro v ⟨hvU, hvfW⟩
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj v.1.toPrimeSpectrum.asIdeal.primeCompl
    ((Spec.stalkIso (.of A) v.1.toPrimeSpectrum).hom (X.presheaf.germ U v.1.toPrimeSpectrum hvU f))
  have hgerm_eq : X.presheaf.germ U v.1.toPrimeSpectrum hvU
      (f * X.presheaf.map (homOfLE le_top).op (γ b)) =
      X.presheaf.germ U v.1.toPrimeSpectrum hvU (X.presheaf.map (homOfLE le_top).op (γ a)) := by
    have hinj : Function.Injective (Spec.stalkIso (.of A) v.1.toPrimeSpectrum).hom := fun x y h ↦
      (congrArg (fun φ ↦ φ.hom x) (Spec.stalkIso (.of A) v.1.toPrimeSpectrum).hom_inv_id).symm.trans
        ((congrArg (Spec.stalkIso (.of A) v.1.toPrimeSpectrum).inv h).trans
          (congrArg (fun φ ↦ φ.hom y) (Spec.stalkIso (.of A) v.1.toPrimeSpectrum).hom_inv_id))
    apply hinj
    have hmap_germ : ∀ r : A, (Spec.stalkIso (.of A) v.1.toPrimeSpectrum).hom
        (X.presheaf.germ U v.1.toPrimeSpectrum hvU (X.presheaf.map (homOfLE le_top).op (γ r))) =
        algebraMap A (Localization.AtPrime v.1.toPrimeSpectrum.asIdeal) r := fun r ↦ by
      have hres : X.presheaf.germ U (v.1.toPrimeSpectrum : X) hvU
          (X.presheaf.map (homOfLE le_top).op (γ r)) =
          X.presheaf.germ ⊤ (v.1.toPrimeSpectrum : X) trivial (γ r) :=
        TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) (v.1.toPrimeSpectrum : X) hvU
          (γ r)
      have hst : γ ≫ X.presheaf.germ ⊤ v.1.toPrimeSpectrum trivial ≫
          (Spec.stalkIso (.of A) v.1.toPrimeSpectrum).hom = CommRingCat.ofHom (algebraMap A _) := by
        dsimp only [X, γ]
        rw [Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
      exact (congrArg (Spec.stalkIso (.of A) v.1.toPrimeSpectrum).hom hres).trans
        (congrArg (fun φ ↦ φ.hom r) hst)
    let φ := (X.presheaf.germ U v.1.toPrimeSpectrum hvU ≫
      (Spec.stalkIso (.of A) v.1.toPrimeSpectrum).hom).hom
    change φ (f * _) = φ _
    exact (map_mul φ f _).trans ((congrArg (φ f * ·) (hmap_germ b)).trans
      (hab.trans (hmap_germ a).symm))
  obtain ⟨V, hvV, iVU, iVU', hV_eq⟩ := X.presheaf.germ_eq v.1.toPrimeSpectrum hvU hvU _ _ hgerm_eq
  have hi_eq : iVU' = iVU := Subsingleton.elim _ _
  rw [hi_eq] at hV_eq
  have hb_ne : v.1 b ≠ 0 := fun h0 ↦ hb ((v.1.mem_toPrimeSpectrum_asIdeal_iff b).mpr h0)
  have heq_on : ∀ w : BerkovichSeminorm.BaseExtensionLocus K A,
      w.1.toPrimeSpectrum ∈ V → w.1 b ≠ 0 →
      (Spec (.of A)).evalNorm K U f (baseExtToSpecAnalytificationFun K A w) = w.1 a / w.1 b := by
    intro w hwV hwb; rw [← evalNorm_res iVU.le f hwV]; refine (eq_div_iff hwb).mpr ?_
    have h1 : w.1 b = (Spec (.of A)).evalNorm K V
        (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (γ b))
        (baseExtToSpecAnalytificationFun K A w) := by
      rw [evalNorm_res le_top _ hwV, evalNorm_top_baseExtToSpecAnalytificationFun]
    have h2 : w.1 a = (Spec (.of A)).evalNorm K V
        (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (γ a))
        (baseExtToSpecAnalytificationFun K A w) := by
      rw [evalNorm_res le_top _ hwV, evalNorm_top_baseExtToSpecAnalytificationFun]
    rw [h1, h2, ← evalNorm_mul]
    refine congrArg (fun s ↦ (Spec (.of A)).evalNorm K V s
      (baseExtToSpecAnalytificationFun K A w)) ?_
    have hsub : Subsingleton (V ⟶ ⊤) := inferInstance
    rw [← show (homOfLE (le_top : U ≤ ⊤)).op ≫ iVU.op = (homOfLE (le_top : V ≤ ⊤)).op from
      congrArg Opposite.op (hsub.elim _ _), X.presheaf.map_comp,
      show homOfLE iVU.le = iVU from Subsingleton.elim _ _]
    change X.presheaf.map iVU.op f * X.presheaf.map iVU.op _ = X.presheaf.map iVU.op _
    rw [← map_mul]; exact hV_eq
  refine ⟨{w | w.1.toPrimeSpectrum ∈ V ∧ w.1 b ≠ 0} ∩
    (fun w : BerkovichSeminorm.BaseExtensionLocus K A ↦ w.1 a / w.1 b) ⁻¹' W, ?_, ?_, ?_⟩
  · rintro w ⟨⟨hwV, hwb⟩, hwW⟩
    refine ⟨iVU.le hwV, ?_⟩
    change (Spec (.of A)).evalNorm K U f (baseExtToSpecAnalytificationFun K A w) ∈ W
    rw [heq_on w hwV hwb]; exact hwW
  · rw [isOpen_iff_mem_nhds]; intro w ⟨⟨hwV, hwb⟩, hwW⟩
    refine Filter.inter_mem (Filter.inter_mem
      ((V.2.preimage (_root_.BerkovichSeminorm.continuous_toPrimeSpectrum.comp
        continuous_subtype_val)).mem_nhds hwV)
      ((isOpen_ne.preimage ((_root_.BerkovichSeminorm.continuous_eval b).comp
        continuous_subtype_val)).mem_nhds hwb))
      ((ContinuousAt.div
        (((_root_.BerkovichSeminorm.continuous_eval a).comp continuous_subtype_val).continuousAt)
        (((_root_.BerkovichSeminorm.continuous_eval b).comp continuous_subtype_val).continuousAt)
        hwb).preimage_mem_nhds (hW.mem_nhds hwW))
  · refine ⟨⟨hvV, hb_ne⟩, ?_⟩
    change v.1 a / v.1 b ∈ W
    rw [← heq_on v hvV hb_ne]; exact hvfW
/-- **Affine Berkovich Analytification Homeomorphism**: `(Spec (.of A)).BerkovichAnalytification K`
is canonically homeomorphic to `PaperLib.BerkovichSeminorm.BaseExtensionLocus K A`. -/
noncomputable def specBerkovichAnalytificationHomeomorph :
    (Spec (.of A)).BerkovichAnalytification K ≃ₜ BerkovichSeminorm.BaseExtensionLocus K A where
  toFun := specAnalytificationToBaseExt K A
  invFun := baseExtToSpecAnalytificationFun K A
  left_inv := specAnalytification_left_inv K A
  right_inv v := by ext a; exact evalNorm_top_baseExtToSpecAnalytificationFun K A v a
  continuous_toFun := (specAnalytificationToBaseExt K A).continuous
  continuous_invFun := continuous_baseExtToSpecAnalytificationFun K A
omit [IsUltrametricDist K] in
/-- Underlying scheme point of `(specBerkovichAnalytificationHomeomorph K A).symm v`. -/
@[simp] theorem point_specBerkovichAnalytificationHomeomorph_symm
    (v : BerkovichSeminorm.BaseExtensionLocus K A) :
    ((specBerkovichAnalytificationHomeomorph K A).symm v).point = v.1.toPrimeSpectrum := by rfl
omit [IsUltrametricDist K] in
/-- Evaluating a global section `a : A` at `(specBerkovichAnalytificationHomeomorph K A).symm v`
equals `v.1 a`. -/
@[simp] theorem evalNorm_top_specBerkovichAnalytificationHomeomorph_symm
    (v : BerkovichSeminorm.BaseExtensionLocus K A) (a : A) :
    (Spec (.of A)).evalNorm K ⊤ ((ΓSpecIso (.of A)).inv a)
      ((specBerkovichAnalytificationHomeomorph K A).symm v) = v.1 a :=
  evalNorm_top_baseExtToSpecAnalytificationFun K A v a
/-- **Scheme-Level Payne Tropicalization Limit Theorem**:
`(Spec (.of A)).BerkovichAnalytification K` is canonically homeomorphic to
`PaperLib.BerkovichSeminorm.PayneTropLimit K A`. -/
noncomputable def payneSpecAnalytificationHomeomorph :
    (Spec (.of A)).BerkovichAnalytification K ≃ₜ BerkovichSeminorm.PayneTropLimit K A :=
  (specBerkovichAnalytificationHomeomorph K A).trans BerkovichSeminorm.payneTropHomeomorphBaseExt
end AffineAnalytification

section AffineLineCurveWitnesses
variable (K : Type u) [NormedField K] [IsUltrametricDist K]
/-- Structural morphism making the affine line `Spec K[T]` a scheme over `Spec K`. -/
noncomputable local instance instAffineLinePolyOver :
    _root_.AlgebraicGeometry.Scheme.Over (Spec (.of (Polynomial K))) (Spec (.of K)) where
  hom := Spec.map (CommRingCat.ofHom Polynomial.C)
/-- Base norm on `K` packaged as a `BerkovichSeminorm K`. -/
noncomputable def fieldNormBerkovichSeminorm : _root_.BerkovichSeminorm K where
  toFun := norm; map_zero' := norm_zero; add_le' := norm_add_le; neg' := norm_neg
  map_one' := norm_one; map_mul' := norm_mul; map_add_le_max' := IsUltrametricDist.norm_add_le_max
@[simp] private theorem fieldNormBerkovichSeminorm_apply (x : K) :
    fieldNormBerkovichSeminorm K x = ‖x‖ := rfl
/-- Classical Type I evaluation point `p_a ∈ (𝔸¹_K)^{\mathrm{an}}` at `a ∈ K`. -/
noncomputable def affineLineEvalBerkovichPoint (a : K) :
    (Spec (.of (Polynomial K))).BerkovichAnalytification K :=
  (specBerkovichAnalytificationHomeomorph K (Polynomial K)).symm
    ⟨(fieldNormBerkovichSeminorm K).comap (Polynomial.evalRingHom a), fun c ↦ by
      change ‖(Polynomial.evalRingHom a) (algebraMap K K[X] c)‖ = ‖c‖; simp⟩
/-- Every `K`-rational evaluation point `affineLineEvalBerkovichPoint K a` on `(𝔸¹_K)^{\mathrm{an}}`
has Type I (`curvePointType = .typeI`). -/
theorem curvePointType_affineLineEvalBerkovichPoint (a : K) :
    BerkovichAnalytification.curvePointType (affineLineEvalBerkovichPoint K a) = .typeI := by
  apply BerkovichAnalytification.curvePointType_eq_typeI_of_isBerkovichTypeI
  apply BerkovichAnalytification.isBerkovichTypeI_of_isAlgebraic
  let p := affineLineEvalBerkovichPoint K a
  let pPt : PrimeSpectrum (Polynomial K) := p.point
  have hmem : Polynomial.X - Polynomial.C a ∈ pPt.asIdeal := by
    dsimp only [pPt, p, affineLineEvalBerkovichPoint]
    rw [point_specBerkovichAnalytificationHomeomorph_symm,
      _root_.BerkovichSeminorm.mem_toPrimeSpectrum_asIdeal_iff]
    change ‖(Polynomial.X - Polynomial.C a).eval a‖ = 0; simp
  let isoP := Spec.residueFieldIso (.of (Polynomial K)) p.point
  have : IsDomain (Polynomial K ⧸ pPt.asIdeal) := Ideal.Quotient.isDomain pPt.asIdeal
  let φ := (Spec (.of (Polynomial K))).residueFieldFromBase K p.point
  have hsurj : Function.Surjective φ := fun z ↦ by
    have hdom : ∀ q : Polynomial K ⧸ pPt.asIdeal,
        ∃ c : K, algebraMap (Polynomial K) (Polynomial K ⧸ pPt.asIdeal) (Polynomial.C c) = q := by
      intro q; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨f.eval a, Ideal.Quotient.eq.mpr ?_⟩
      simpa [neg_sub] using pPt.asIdeal.neg_mem
        (pPt.asIdeal.mem_of_dvd (Polynomial.dvd_iff_isRoot.mpr (by simp)) hmem)
    obtain ⟨⟨q₁, s⟩, hqs⟩ := IsLocalization.surj
      (nonZeroDivisors (Polynomial K ⧸ pPt.asIdeal)) (isoP.hom z)
    obtain ⟨c₁, hc₁⟩ := hdom q₁; obtain ⟨c₂, hc₂⟩ := hdom s.1
    have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero s.2
      (by rw [← hc₂, h0, map_zero, map_zero])
    have hφc₂_ne : φ c₂ ≠ 0 := fun h0 ↦ hc₂_ne ((RingHom.injective φ) (h0.trans (map_zero φ).symm))
    refine ⟨c₁ / c₂, mul_right_cancel₀ hφc₂_ne ?_⟩
    rw [← map_mul, div_mul_cancel₀ c₁ hc₂_ne]
    have hinj_iso : Function.Injective isoP.hom := fun x y h ↦
      (congrArg (fun g ↦ g.hom x) isoP.hom_inv_id).symm.trans
        ((congrArg isoP.inv h).trans (congrArg (fun g ↦ g.hom y) isoP.hom_inv_id))
    apply hinj_iso
    rw [map_mul]
    have h₁ : isoP.hom (φ c₁) =
        algebraMap (Polynomial K ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField q₁ :=
      (spec_residueFieldIso_hom_residueFieldFromBase K (Polynomial K) pPt c₁).trans <| by
        rw [Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply (Polynomial K)
          (Polynomial K ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField (Polynomial.C c₁), hc₁]
    have h₂ : isoP.hom (φ c₂) =
        algebraMap (Polynomial K ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField s.1 :=
      (spec_residueFieldIso_hom_residueFieldFromBase K (Polynomial K) pPt c₂).trans <| by
        rw [Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply (Polynomial K)
          (Polynomial K ⧸ pPt.asIdeal) pPt.asIdeal.ResidueField (Polynomial.C c₂), hc₂]
    exact h₁.trans (hqs.symm.trans (congrArg (isoP.hom z * ·) h₂.symm))
  let _ : Algebra K ((Spec (.of (Polynomial K))).residueField p.point) := φ.toAlgebra
  refine ⟨fun z ↦ ?_⟩; obtain ⟨c, rfl⟩ := hsurj z; exact isAlgebraic_algebraMap c
/-- Canonical Type II Gauss point `η_{0, 1} ∈ (𝔸¹_K)^{\mathrm{an}}` extending the norm on `K`. -/
noncomputable def affineLineGaussBerkovichPoint :
    (Spec (.of (Polynomial K))).BerkovichAnalytification K :=
  (specBerkovichAnalytificationHomeomorph K (Polynomial K)).symm
    ⟨BerkovichSeminorm.polyGaussPoint (fieldNormBerkovichSeminorm K), fun c ↦ by
      change (BerkovichSeminorm.polyGaussPoint (fieldNormBerkovichSeminorm K)).comap
        Polynomial.C c = ‖c‖
      rw [BerkovichSeminorm.comap_C_polyRadiusGauss]; rfl⟩
/-- The Gauss point `affineLineGaussBerkovichPoint K` has positive residue transcendence degree
(`residueTrdeg ≠ 0`). -/
theorem residueTrdeg_affineLineGaussBerkovichPoint_ne_zero :
    BerkovichAnalytification.residueTrdeg (affineLineGaussBerkovichPoint K) ≠ 0 := by
  let p := affineLineGaussBerkovichPoint K
  let _ : Algebra (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (IsLocalRing.ResidueField p.valuationSubring) :=
    (IsLocalRing.ResidueField.map p.baseToValuationSubring).toAlgebra
  rw [BerkovichAnalytification.residueTrdeg, ne_eq, trdeg_eq_zero_iff]
  intro halg
  let xSec : p.valuationSubring :=
    ⟨(Spec (.of (Polynomial K))).evaluation ⊤ p.point trivial
      ((ΓSpecIso (.of (Polynomial K))).inv Polynomial.X), by
      rw [_root_.AlgebraicGeometry.Scheme.BerkovichAnalytification.mem_valuationSubring_iff,
        ← evalNorm_of_mem (U := ⊤) _ trivial]
      let vGauss : BerkovichSeminorm.BaseExtensionLocus K (Polynomial K) :=
        ⟨BerkovichSeminorm.polyGaussPoint (fieldNormBerkovichSeminorm K), fun c ↦ by
          change (BerkovichSeminorm.polyGaussPoint (fieldNormBerkovichSeminorm K)).comap
            Polynomial.C c = ‖c‖
          rw [BerkovichSeminorm.comap_C_polyRadiusGauss]; rfl⟩
      have hev : (Spec (.of (Polynomial K))).evalNorm K ⊤
          ((ΓSpecIso (.of (Polynomial K))).inv Polynomial.X) p =
          BerkovichSeminorm.polyRadiusGauss (fieldNormBerkovichSeminorm K) 1 Polynomial.X :=
        evalNorm_top_specBerkovichAnalytificationHomeomorph_symm K (Polynomial K) vGauss
          Polynomial.X
      rw [hev, BerkovichSeminorm.polyRadiusGauss_X]; norm_num⟩
  obtain ⟨P, hP_ne, hP_eval⟩ := halg.isAlgebraic (IsLocalRing.residue p.valuationSubring xSec)
  choose liftCoeff hliftCoeff using fun n ↦
    IsLocalRing.residue_surjective (R := NormedField.valuationSubring K) (P.coeff n)
  let Q : Polynomial K := ∑ n ∈ P.support, Polynomial.C (liftCoeff n : K) * Polynomial.X ^ n
  obtain ⟨n₀, hn₀⟩ := Polynomial.support_nonempty.mpr hP_ne
  have hPn₀ : P.coeff n₀ ≠ 0 := Polynomial.mem_support_iff.mp hn₀
  have hnorm_n₀ : ‖(liftCoeff n₀ : K)‖ = 1 := by
    have hle : ‖(liftCoeff n₀ : K)‖ ≤ 1 := NormedField.mem_valuationSubring_iff.mp (liftCoeff n₀).2
    have hge : ¬ ‖(liftCoeff n₀ : K)‖ < 1 := by
      rw [← NormedField.mem_nonunits_valuationSubring_iff]; intro hnu
      exact hPn₀ (hliftCoeff n₀ ▸ (IsLocalRing.residue_eq_zero_iff _).mpr
        ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    linarith
  let qVal : p.valuationSubring :=
    ∑ n ∈ P.support, p.baseToValuationSubring (liftCoeff n) * xSec ^ n
  have hres_qVal : IsLocalRing.residue p.valuationSubring qVal = 0 := by
    rw [map_sum]
    have haeval_sum : Polynomial.aeval (IsLocalRing.residue p.valuationSubring xSec) P =
        ∑ n ∈ P.support, Polynomial.aeval (IsLocalRing.residue p.valuationSubring xSec)
          (Polynomial.C (P.coeff n) * Polynomial.X ^ n) := by
      conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
      exact map_sum _ _ _
    have heq : (∑ n ∈ P.support, IsLocalRing.residue p.valuationSubring
          (p.baseToValuationSubring (liftCoeff n) * xSec ^ n)) =
        Polynomial.aeval (IsLocalRing.residue p.valuationSubring xSec) P := by
      rw [haeval_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; congr 1
      change IsLocalRing.ResidueField.map p.baseToValuationSubring
        (IsLocalRing.residue _ (liftCoeff n)) = _
      rw [hliftCoeff n]; rfl
    rw [heq, hP_eval]
  have hlt1 : p.seminorm (qVal : (Spec (.of (Polynomial K))).residueField p.point) < 1 :=
    p.mem_nonunits_valuationSubring_iff.mp
      ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hres_qVal))
  have hval_eq : (qVal : (Spec (.of (Polynomial K))).residueField p.point) =
      (Spec (.of (Polynomial K))).evaluation ⊤ p.point trivial
        ((ΓSpecIso (.of (Polynomial K))).inv Q) := by
    change p.valuationSubring.subtype qVal = _; rw [map_sum]; simp only [Q, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul p.valuationSubring.subtype, map_pow p.valuationSubring.subtype,
      map_mul (ΓSpecIso (.of (Polynomial K))).inv.hom,
      map_pow (ΓSpecIso (.of (Polynomial K))).inv.hom,
      map_mul ((Spec (.of (Polynomial K))).evaluation ⊤ p.point trivial).hom,
      map_pow ((Spec (.of (Polynomial K))).evaluation ⊤ p.point trivial).hom]
    congr 1
    exact (spec_evaluation_algebraMap K (Polynomial K) p.point (liftCoeff n : K)).symm
  have hQ_norm : p.seminorm (qVal : (Spec (.of (Polynomial K))).residueField p.point) =
      BerkovichSeminorm.polyGaussPoint (fieldNormBerkovichSeminorm K) Q := by
    rw [hval_eq, ← evalNorm_of_mem (U := ⊤) _ trivial]
    exact evalNorm_top_specBerkovichAnalytificationHomeomorph_symm K (Polynomial K) _ Q
  have hQ_coeff : Q.coeff n₀ = (liftCoeff n₀ : K) := by
    change Polynomial.lcoeff K n₀ Q = _; rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial_apply]
    rw [Finset.sum_eq_single n₀]
    · simp
    · intro b _ hb; split_ifs with h
      · exact absurd h.symm (Ne.symm hb)
      · rfl
    · intro hn₀'; exact absurd hn₀ hn₀'
  have hge1 := BerkovichSeminorm.coeff_mul_pow_le_polyRadiusGauss
    (fieldNormBerkovichSeminorm K) 1 Q n₀
  rw [hQ_coeff, fieldNormBerkovichSeminorm_apply, hnorm_n₀] at hge1
  norm_num at hge1
  linarith
/-- The Gauss point `affineLineGaussBerkovichPoint K` on `(𝔸¹_K)^{\mathrm{an}}` has Type II
(`curvePointType = .typeII`). -/
theorem curvePointType_affineLineGaussBerkovichPoint :
    BerkovichAnalytification.curvePointType (affineLineGaussBerkovichPoint K) = .typeII :=
  BerkovichAnalytification.curvePointType_eq_typeII
    (fun h1 ↦ residueTrdeg_affineLineGaussBerkovichPoint_ne_zero K
      (BerkovichAnalytification.residueTrdeg_eq_zero_of_isBerkovichTypeI h1))
    (residueTrdeg_affineLineGaussBerkovichPoint_ne_zero K)
end AffineLineCurveWitnesses
end Scheme
end AlgebraicGeometry

/-! ### 5. Dual-Graph Topological Skeleta and Semistable Curve Skeleton Retractions -/

namespace DualGraph
open TauCeti.DualGraph
section SkeletonRealization
/-- Disjoint union `G.Vertex ⊕ (G.Edge × I)` of vertices and unit-interval-parameterized edges. -/
abbrev SkeletonRaw {ι : Type v} (G : TauCeti.DualGraph.{u} ι) : Type u :=
  G.Vertex ⊕ (G.Edge × I)
/-- Endpoint-gluing relation on `SkeletonRaw G` identifying `(e, 0)` with `G.endpoint e 0` and
`(e, 1)` with `G.endpoint e 1`. -/
inductive SkeletonRel {ι : Type v} (G : TauCeti.DualGraph.{u} ι) :
    SkeletonRaw G → SkeletonRaw G → Prop
  | refl (x : SkeletonRaw G) : SkeletonRel G x x
  | edge_zero (e : G.Edge) : SkeletonRel G (Sum.inr (e, 0)) (Sum.inl (G.endpoint e 0))
  | zero_edge (e : G.Edge) : SkeletonRel G (Sum.inl (G.endpoint e 0)) (Sum.inr (e, 0))
  | edge_one (e : G.Edge) : SkeletonRel G (Sum.inr (e, 1)) (Sum.inl (G.endpoint e 1))
  | one_edge (e : G.Edge) : SkeletonRel G (Sum.inl (G.endpoint e 1)) (Sum.inr (e, 1))

variable {ι : Type v} (G : TauCeti.DualGraph.{u} ι)
/-- Equivalence closure setoid on `SkeletonRaw G` gluing edges to their endpoints. -/
def skeletonSetoid : Setoid (SkeletonRaw G) := Relation.EqvGen.setoid (SkeletonRel G)
/-- Topological realization `|G|` of the dual graph `G` as a 1-dimensional cell quotient. -/
def SkeletonRealization : Type u := Quotient (skeletonSetoid G)

/-- Discrete topology on the vertex type `G.Vertex`. -/
local instance instTopologicalSpaceVertex : TopologicalSpace G.Vertex := ⊥
local instance instDiscreteTopologyVertex : DiscreteTopology G.Vertex := ⟨rfl⟩
/-- Discrete topology on the edge type `G.Edge`. -/
local instance instTopologicalSpaceEdge : TopologicalSpace G.Edge := ⊥
local instance instDiscreteTopologyEdge : DiscreteTopology G.Edge := ⟨rfl⟩
/-- Quotient topology on `SkeletonRealization G`. -/
instance instTopologicalSpaceSkeletonRealization : TopologicalSpace (SkeletonRealization G) :=
  inferInstanceAs (TopologicalSpace (Quotient (skeletonSetoid G)))
/-- Canonical vertex inclusion `G.Vertex → SkeletonRealization G`. -/
def vertexι : C(G.Vertex, SkeletonRealization G) where
  toFun v := Quotient.mk (skeletonSetoid G) (Sum.inl v)
  continuous_toFun := continuous_quotient_mk'.comp continuous_inl
/-- Canonical continuous edge path `I → SkeletonRealization G` along edge `e : G.Edge`. -/
def edgePath (e : G.Edge) : C(I, SkeletonRealization G) where
  toFun t := Quotient.mk (skeletonSetoid G) (Sum.inr (e, t))
  continuous_toFun := continuous_quotient_mk'.comp
    (continuous_inr.comp (continuous_const.prodMk continuous_id))
/-- Edge `e` begins at `vertexι G (G.endpoint e 0)`. -/
@[simp, grind =]
theorem edgePath_zero (e : G.Edge) : edgePath G e 0 = vertexι G (G.endpoint e 0) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (SkeletonRel.edge_zero e))
/-- Edge `e` ends at `vertexι G (G.endpoint e 1)`. -/
@[simp, grind =]
theorem edgePath_one (e : G.Edge) : edgePath G e 1 = vertexι G (G.endpoint e 1) :=
  Quotient.sound (Relation.EqvGen.rel _ _ (SkeletonRel.edge_one e))
/-- Metric coordinate `[0, ℓ(e)]` along edge `e` for an edge-length assignment `ℓ : G.Edge → ℝ`. -/
def edgeMetricCoord (ℓ : G.Edge → ℝ) (e : G.Edge) (t : I) : ℝ := (t : ℝ) * ℓ e
/-- `SkeletonRealization G` is nonempty since `G.Vertex` is nonempty. -/
instance instNonemptySkeletonRealization : Nonempty (SkeletonRealization G) :=
  ⟨vertexι G (Classical.arbitrary G.Vertex)⟩
/-- `SkeletonRealization G` is compact because `G.Vertex` and `G.Edge` are finite. -/
instance instCompactSpaceSkeletonRealization : CompactSpace (SkeletonRealization G) :=
  Quotient.compactSpace
/-- `SkeletonRealization G` is connected because every edge interval `I` is connected and `G` is a
connected graph. -/
instance instConnectedSpaceSkeletonRealization : ConnectedSpace (SkeletonRealization G) := by
  refine connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, isPreconnected_iff_subset_of_disjoint.mpr
    fun U V hU hV huniv hdisj ↦ ?_⟩
  rw [Set.univ_inter] at hdisj
  let v₀ : G.Vertex := Classical.arbitrary G.Vertex
  have hconn_edge : ∀ e : G.Edge,
      (∀ t : I, edgePath G e t ∈ U) ∨ (∀ t : I, edgePath G e t ∈ V) := fun e ↦ by
    have hsub := isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ
      ((edgePath G e) ⁻¹' U) ((edgePath G e) ⁻¹' V)
      (hU.preimage (edgePath G e).continuous) (hV.preimage (edgePath G e).continuous)
      (fun t _ ↦ huniv (Set.mem_univ (edgePath G e t)))
      (by rw [Set.univ_inter, ← Set.preimage_inter, hdisj, Set.preimage_empty])
    exact hsub.imp (fun h t ↦ h (Set.mem_univ t)) (fun h t ↦ h (Set.mem_univ t))
  have hpropagate : ∀ (A B : Set (SkeletonRealization G)), A ∩ B = ∅ →
      (∀ e : G.Edge, (∀ t : I, edgePath G e t ∈ A) ∨ (∀ t : I, edgePath G e t ∈ B)) →
      vertexι G v₀ ∈ A → Set.univ ⊆ A := fun A B hAB hce hvA ↦ by
    have hallA_vert : ∀ w : G.Vertex, vertexι G w ∈ A := fun w ↦ by
      induction G.reflTransGen_adj v₀ w with
      | refl => exact hvA
      | @tail _ _ _ hadj ih =>
        obtain ⟨e, ⟨he0, he1⟩ | ⟨he0, he1⟩⟩ := G.adj_iff.mp hadj
        · rcases hce e with heA | heB
          · rw [← he1, ← edgePath_one G e]; exact heA 1
          · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hAB _
              ⟨by rw [edgePath_zero G, he0]; exact ih, heB 0⟩)
        · rcases hce e with heA | heB
          · rw [← he0, ← edgePath_zero G e]; exact heA 0
          · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hAB _
              ⟨by rw [edgePath_one G, he1]; exact ih, heB 1⟩)
    intro z _; refine Quotient.ind (fun r ↦ ?_) z
    rcases r with v | ⟨e, t⟩
    · exact hallA_vert v
    · rcases hce e with heA | heB
      · exact heA t
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hAB _
          ⟨by rw [edgePath_zero G]; exact hallA_vert _, heB 0⟩)
  rcases huniv (Set.mem_univ (vertexι G v₀)) with hvU | hvV
  · exact Or.inl (hpropagate U V hdisj hconn_edge hvU)
  · exact Or.inr (hpropagate V U (Set.inter_comm U V ▸ hdisj)
      (fun e ↦ (hconn_edge e).symm) hvV)
end SkeletonRealization
end DualGraph

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry
section SemistableSkeleton
/-- A **Berkovich dual-graph skeleton** of a `K`-scheme `X` indexed by a dual graph
`G : TauCeti.DualGraph ι` with edge lengths `edgeLength : G.Edge → ℝ`. -/
structure SemistableCurveSkeleton (K : Type u) [NormedField K] [IsUltrametricDist K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] {ι : Type v}
    (G : TauCeti.DualGraph.{u} ι) where
  /-- Metric length `ℓ(e) ≥ 0` assigned to each edge `e` of `G` (node modulus `-log |a_e|`). -/
  edgeLength : G.Edge → ℝ
  /-- Nonnegativity of edge lengths. -/
  edgeLength_nonneg : ∀ e : G.Edge, 0 ≤ edgeLength e
  /-- Continuous skeleton inclusion `|G| → X^{\mathrm{an}}`. -/
  embedding : C(DualGraph.SkeletonRealization G, X.BerkovichAnalytification K)
  /-- `embedding` is a topological closed embedding. -/
  isClosedEmbedding : Topology.IsClosedEmbedding embedding
  /-- Continuous skeleton retraction `τ : X^{\mathrm{an}} → |G|`. -/
  retraction : C(X.BerkovichAnalytification K, DualGraph.SkeletonRealization G)
  /-- `retraction` is a left inverse to `embedding`. -/
  retraction_embedding : ∀ x : DualGraph.SkeletonRealization G, retraction (embedding x) = x
  /-- Strong deformation retraction homotopy `I × X^{\mathrm{an}} → X^{\mathrm{an}}`. -/
  homotopy : C(I × X.BerkovichAnalytification K, X.BerkovichAnalytification K)
  /-- At `t = 0`, `homotopy` is the identity on `X^{\mathrm{an}}`. -/
  homotopy_zero : ∀ p : X.BerkovichAnalytification K, homotopy (0, p) = p
  /-- At `t = 1`, `homotopy` equals `embedding ∘ retraction`. -/
  homotopy_one : ∀ p : X.BerkovichAnalytification K, homotopy (1, p) = embedding (retraction p)
  /-- Points on the embedded skeleton remain fixed for all `t ∈ I`. -/
  homotopy_skeleton : ∀ (t : I) (x : DualGraph.SkeletonRealization G),
    homotopy (t, embedding x) = embedding x

namespace SemistableCurveSkeleton
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
variable {X : Scheme.{u}} [X.Over (Spec (.of K))] {ι : Type v} {G : TauCeti.DualGraph.{u} ι}
/-- Image subset `Σ ⊆ X^{\mathrm{an}}` of the embedded skeleton `|G|`. -/
def skeletonSet (S : SemistableCurveSkeleton K X G) : Set (X.BerkovichAnalytification K) :=
  Set.range S.embedding
/-- `S.skeletonSet` is closed in `X.BerkovichAnalytification K`. -/
theorem isClosed_skeletonSet (S : SemistableCurveSkeleton K X G) : IsClosed S.skeletonSet :=
  S.isClosedEmbedding.isClosed_range
/-- Canonical homotopy equivalence
`PaperLib.DualGraph.SkeletonRealization G ≃ₕ X.BerkovichAnalytification K` induced by a
`SemistableCurveSkeleton`. -/
noncomputable def homotopyEquiv (S : SemistableCurveSkeleton K X G) :
    DualGraph.SkeletonRealization G ≃ₕ X.BerkovichAnalytification K where
  toFun := S.embedding
  invFun := S.retraction
  left_inv := by
    rw [show S.retraction.comp S.embedding = ContinuousMap.id _ from
      ContinuousMap.ext S.retraction_embedding]
  right_inv := ⟨{
    toFun := fun p ↦ S.homotopy (unitInterval.symm p.1, p.2)
    continuous_toFun := S.homotopy.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := fun x ↦ by simpa using S.homotopy_one x
    map_one_left := fun x ↦ by simpa using S.homotopy_zero x }⟩
end SemistableCurveSkeleton
end SemistableSkeleton
end AlgebraicGeometry
end PaperLib
