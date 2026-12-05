module

public import PaperLib.AlgebraicGeometry.Birational.DivisorialValuation
public import PaperLib.AlgebraicGeometry.Birational.RationalMap
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors

import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# Log Pair Singularities, Birational Contractions, Minimal/Canonical Models, and Witnesses

Under standard Lean axioms, scheme-theoretic API for log pair singularities and birational models
in the Minimal Model
Program: log discrepancies and singularity classes ($\varepsilon$-lc, lc, klt), divisorial
valuations, birational contractions and birational pushforward of $\mathbb{R}$-Weil divisors,
nonpositivity and negativity on common resolutions, log minimal models and log canonical models,
and domain-authentic `[Nontrivial]` witnesses on $\mathbb{A}^1_{\mathbb{Q}}$ and
$\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.logDiscrepancy`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ForallLogDiscrepancy`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsEpsLogCanonical`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLogCanonical`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsKlt`
- `TauCeti.AlgebraicGeometry.CodimensionOnePoint.valuationSubring`,
  `TauCeti.AlgebraicGeometry.Scheme.RationalMap.functionFieldRingEquiv`,
  `TauCeti.AlgebraicGeometry.Scheme.RationalMap.IsBirationalContraction`,
  `TauCeti.AlgebraicGeometry.SchemeRealWeilDivisor.birationalPushforward`
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsNonpositivityOnCommonResolutions`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsNegativityOnCommonResolutions`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLogMinimalModel`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLogCanonicalModel`
- Positive and negative witnesses on `Spec (.of ℚ[X])` and `projectiveLine ℚ`:
  `TauCeti.AlgebraicGeometry.specRatPolyOrigin`,
  `TauCeti.AlgebraicGeometry.isEpsLogCanonical_zero_zero_spec_ratPoly`,
  `TauCeti.AlgebraicGeometry.isKlt_zero_zero_spec_ratPoly`,
  `TauCeti.AlgebraicGeometry.isLogCanonical_zero_origin_spec_ratPoly`,
  `TauCeti.AlgebraicGeometry.not_isKlt_zero_origin_spec_ratPoly`,
  `TauCeti.AlgebraicGeometry.projectiveLineRatHyperplane`,
  `TauCeti.AlgebraicGeometry.isRAmple_projectiveLineRatHyperplane`,
  `TauCeti.AlgebraicGeometry.not_isRPseudoEffective_neg_projectiveLineRatHyperplane`
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct Polynomial
namespace TauCeti.AlgebraicGeometry
universe u
noncomputable section

/-! ### Part 4: Log Discrepancies and Singularity Classes ($\varepsilon$-lc, lc, klt) -/
namespace SchemeWeilDivisor
section Singularities
open SchemeRealWeilDivisor
variable {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]

/-- Log discrepancy $a(y; X, \Delta) = 1 + (K_Y - f^*(K_X + \Delta))(y)$ of $y \in Y^{(1)}$. -/
def logDiscrepancy (f : Y ⟶ X) [IsDominant f] (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (K_Y : SchemeWeilDivisor Y) (y : CodimensionOnePoint Y) : ℝ :=
  1 + (WeilDivisor.toRealWeilDivisor K_Y -
    pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X + Δ) hRC) y

/-- Definitional unfolding of `logDiscrepancy`. -/
theorem logDiscrepancy_def (f : Y ⟶ X) [IsDominant f] (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (K_Y : SchemeWeilDivisor Y) (y : CodimensionOnePoint Y) : logDiscrepancy f K_X Δ hRC K_Y y =
      1 + (WeilDivisor.toRealWeilDivisor K_Y -
        pullbackRCartier f (WeilDivisor.toRealWeilDivisor K_X + Δ) hRC) y := rfl

/-- On the identity modification, the log discrepancy at `x` equals `1 - Δ x`. -/
theorem logDiscrepancy_id (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (x : CodimensionOnePoint X) : logDiscrepancy (𝟙 X) K_X Δ hRC K_X x = 1 - Δ x := by
  rw [logDiscrepancy_def, pullbackRCartier_id]; simp; ring
end Singularities

section SingularityClasses
open SchemeRealWeilDivisor
variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  {K_X : SchemeWeilDivisor X} {Δ : SchemeRealWeilDivisor X} {ε ε₁ ε₂ : ℝ}

/-- Universal condition $P(a(y; X, \Delta))$ over all compatible $k$-modifications $f : Y \to X$. -/
def ForallLogDiscrepancy (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ)) (P : ℝ → Prop) : Prop :=
  ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
    IsCompatibleCanonicalDivisor k f K_X K_Y →
      ∀ y : CodimensionOnePoint Y, P (logDiscrepancy f K_X Δ hRC K_Y y)

/-- Definitional unfolding of `ForallLogDiscrepancy`. -/
theorem forallLogDiscrepancy_def (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ)) (P : ℝ → Prop) :
    ForallLogDiscrepancy k K_X Δ hRC P =
      ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
        [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
        [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
        IsCompatibleCanonicalDivisor k f K_X K_Y →
          ∀ y : CodimensionOnePoint Y, P (logDiscrepancy f K_X Δ hRC K_Y y) := rfl

/-- Characterization of `ForallLogDiscrepancy` over all compatible $k$-modifications. -/
theorem forallLogDiscrepancy_iff (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (P : ℝ → Prop) : ForallLogDiscrepancy k K_X Δ hRC P ↔
      ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
        [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
        [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
        IsCompatibleCanonicalDivisor k f K_X K_Y →
          ∀ y : CodimensionOnePoint Y, P (logDiscrepancy f K_X Δ hRC K_Y y) := Iff.rfl

private lemma ForallLogDiscrepancy.mono {hRC} {P Q : ℝ → Prop}
    (h : ForallLogDiscrepancy k K_X Δ hRC P) (hPQ : ∀ a, P a → Q a) :
    ForallLogDiscrepancy k K_X Δ hRC Q := fun Y _ _ _ _ _ f _ _ K_Y hc y ↦ hPQ _ (h Y f K_Y hc y)

/-- A log pair $(X, \Delta)$ is **$\varepsilon$-log canonical** ($\varepsilon$-lc) if $K_X$ is
canonical, $\Delta \ge 0$, $K_X + \Delta$ is $\mathbb{R}$-Cartier, and every divisorial log
discrepancy is at least $\varepsilon$. -/
def IsEpsLogCanonical (ε : ℝ) (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X) :
    Prop :=
  K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
      ForallLogDiscrepancy k K_X Δ hRC (ε ≤ ·)

/-- Characterization of `IsEpsLogCanonical` via log discrepancies $\ge \varepsilon$. -/
@[grind =] theorem isEpsLogCanonical_iff : IsEpsLogCanonical k ε K_X Δ ↔
    K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
      ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
        ForallLogDiscrepancy k K_X Δ hRC (ε ≤ ·) := Iff.rfl

/-- Every $\varepsilon$-lc pair has an $\mathbb{R}$-Cartier log canonical divisor. -/
theorem IsEpsLogCanonical.isRCartier (h : IsEpsLogCanonical k ε K_X Δ) :
    IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ) := h.2.2.choose

/-- A log pair $(X, \Delta)$ is **log canonical** (lc) if it is $0$-log canonical. -/
def IsLogCanonical (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X) : Prop :=
  IsEpsLogCanonical k 0 K_X Δ

/-- Characterization of `IsLogCanonical` as $0$-log canonicity. -/
@[simp, grind =] theorem isLogCanonical_iff :
    IsLogCanonical k K_X Δ ↔ IsEpsLogCanonical k 0 K_X Δ := Iff.rfl

/-- A log pair $(X, \Delta)$ is **Kawamata log terminal** (klt) if $K_X$ is canonical,
$\Delta \ge 0$, $K_X + \Delta$ is $\mathbb{R}$-Cartier, and every divisorial log discrepancy is
strictly positive. -/
def IsKlt (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X) : Prop :=
  K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
      ForallLogDiscrepancy k K_X Δ hRC (0 < ·)

/-- Characterization of `IsKlt` via strictly positive divisorial log discrepancies. -/
@[grind =] theorem isKlt_iff : IsKlt k K_X Δ ↔ K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
      ForallLogDiscrepancy k K_X Δ hRC (0 < ·) := Iff.rfl

/-- Every klt pair has an $\mathbb{R}$-Cartier log canonical divisor. -/
theorem IsKlt.isRCartier (h : IsKlt k K_X Δ) :
    IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ) := h.2.2.choose

/-- Being $\varepsilon$-lc is antitone in $\varepsilon$: $\varepsilon_2$-lc implies
$\varepsilon_1$-lc whenever $\varepsilon_1 \le \varepsilon_2$. -/
theorem IsEpsLogCanonical.anti_eps (h : IsEpsLogCanonical k ε₂ K_X Δ) (hle : ε₁ ≤ ε₂) :
    IsEpsLogCanonical k ε₁ K_X Δ :=
  let ⟨hK, hΔ, hRC, hall⟩ := h; ⟨hK, hΔ, hRC, hall.mono k fun _ ha ↦ hle.trans ha⟩

/-- Every $\varepsilon$-lc pair with $\varepsilon > 0$ is klt. -/
theorem IsEpsLogCanonical.isKlt_of_pos (h : IsEpsLogCanonical k ε K_X Δ) (hε : 0 < ε) :
    IsKlt k K_X Δ :=
  let ⟨hK, hΔ, hRC, hall⟩ := h; ⟨hK, hΔ, hRC, hall.mono k fun _ ha ↦ hε.trans_le ha⟩

/-- Every klt pair is log canonical. -/
theorem IsKlt.isLogCanonical (h : IsKlt k K_X Δ) : IsLogCanonical k K_X Δ :=
  let ⟨hK, hΔ, hRC, hall⟩ := h; ⟨hK, hΔ, hRC, hall.mono k fun _ ha ↦ ha.le⟩

/-- Every boundary coefficient of an $\varepsilon$-lc pair satisfies
$\Delta_x \le 1 - \varepsilon$. -/
theorem IsEpsLogCanonical.coeff_le_one_sub (h : IsEpsLogCanonical k ε K_X Δ)
    (x : CodimensionOnePoint X) : Δ x ≤ 1 - ε := by
  have h1 := h.2.2.choose_spec X (𝟙 X) K_X (IsCompatibleCanonicalDivisor.refl k h.1) x
  rw [logDiscrepancy_id] at h1; linarith

/-- Every boundary coefficient of a klt pair satisfies $\Delta_x < 1$. -/
theorem IsKlt.coeff_lt_one (h : IsKlt k K_X Δ) (x : CodimensionOnePoint X) : Δ x < 1 := by
  have h1 := h.2.2.choose_spec X (𝟙 X) K_X (IsCompatibleCanonicalDivisor.refl k h.1) x
  rw [logDiscrepancy_id] at h1; linarith

/-- A pair with some boundary coefficient $\ge 1$ is not klt. -/
theorem not_isKlt_of_exists_coeff_ge_one (hx : ∃ x : CodimensionOnePoint X, 1 ≤ Δ x) :
    ¬ IsKlt k K_X Δ := fun h ↦ let ⟨x, hx1⟩ := hx; not_lt_of_ge hx1 (h.coeff_lt_one k x)

/-- A pair with some boundary coefficient $> 1 - \varepsilon$ is not $\varepsilon$-lc. -/
theorem not_isEpsLogCanonical_of_exists_coeff_gt
    (hx : ∃ x : CodimensionOnePoint X, 1 - ε < Δ x) : ¬ IsEpsLogCanonical k ε K_X Δ :=
  fun h ↦ let ⟨x, hx1⟩ := hx; not_le_of_gt hx1 (h.coeff_le_one_sub k x)
end SingularityClasses
end SchemeWeilDivisor

/-! ### Part 5: Birational Contractions, Log Minimal Models, and Log Canonical Models -/
section DivisorialValuations
variable {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]

/-- Valuation subring $\mathcal{O}_{X, x} \subset K(X)$ of a codimension-one point $x$. -/
def CodimensionOnePoint.valuationSubring (x : CodimensionOnePoint X) :
    ValuationSubring X.functionField :=
  ValuationRing.valuationSubring (X.presheaf.stalk x.1) X.functionField

/-- On a separated normal locally Noetherian integral scheme, distinct codimension-one points have
distinct valuation subrings in the function field. -/
theorem CodimensionOnePoint.valuationSubring_injective [X.IsSeparated] :
    Function.Injective (CodimensionOnePoint.valuationSubring (X := X)) := fun x₁ x₂ h ↦ by
  let P (x : CodimensionOnePoint X) :=
    AlgebraicGeometry.Scheme.PrimeDivisorOver.ofCoheightEqOne (𝟙 X) x.1 x.2
  have hmem : ∀ (x : CodimensionOnePoint X) (z : X.functionField),
      z ∈ (P x).valuationSubring ↔ z ∈ x.valuationSubring := fun x z ↦ by
    change (∃ s : X.presheaf.stalk x.1, algebraMap _ X.functionField s =
      (IsBirational.functionFieldRingEquiv (𝟙 X)) z) ↔ _
    rw [show (IsBirational.functionFieldRingEquiv (𝟙 X)) z = z by
      rw [IsBirational.functionFieldRingEquiv_apply, Scheme.Hom.functionFieldMap_id]; rfl]; rfl
  have hval : (P x₁).valuationSubring = (P x₂).valuationSubring := by
    ext z; rw [hmem x₁, hmem x₂, h]
  exact Subtype.ext (AlgebraicGeometry.Scheme.PrimeDivisorOver.Equiv.hom_point_eq hval)
end DivisorialValuations

namespace Scheme.RationalMap
section FunctionFieldEquiv
open _root_.AlgebraicGeometry.Scheme (PartialMap PartialIso)
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- Induced function-field isomorphism $K(Y) \simeq+* K(X)$ of a birational rational map. -/
def functionFieldRingEquiv (φ : X ⤏ Y) [φ.IsBirational] :
    Y.functionField ≃+* X.functionField :=
  have : Nonempty φ.partialIso.source := φ.partialIso.dense_source.nonempty.to_subtype
  have : Nonempty φ.partialIso.target := φ.partialIso.dense_target.nonempty.to_subtype
  ((IsBirational.functionFieldRingEquiv φ.partialIso.target.ι).trans
    (IsBirational.functionFieldRingEquiv φ.partialIso.iso.hom)).trans
    (IsBirational.functionFieldRingEquiv φ.partialIso.source.ι).symm

/-- The identity rational map induces the identity automorphism on the function field. -/
theorem functionFieldRingEquiv_id :
    functionFieldRingEquiv (AlgebraicGeometry.Scheme.RationalMap.id X) =
      RingEquiv.refl X.functionField := by
  let e := (AlgebraicGeometry.Scheme.RationalMap.id X).partialIso
  have : Nonempty e.source := e.dense_source.nonempty.to_subtype
  have : Nonempty e.target := e.dense_target.nonempty.to_subtype
  obtain ⟨W, hW, hW₁, hW₂, hcomm⟩ := PartialMap.toRationalMap_eq_iff.mp
    (AlgebraicGeometry.Scheme.RationalMap.toRationalMap_partialIso
      (AlgebraicGeometry.Scheme.RationalMap.id X))
  have : Nonempty W := hW.nonempty.to_subtype; have hle : W ≤ e.source := hW₁
  have : IsDominant (X.homOfLE hle) :=
    ⟨(X.homOfLE hle).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have hW_eq : X.homOfLE hle ≫ e.iso.hom ≫ e.target.ι = X.homOfLE hle ≫ e.source.ι := by
    dsimp only [PartialMap.restrict, PartialMap.id, PartialIso.toPartialMap] at hcomm
    have h1 : X.homOfLE hle ≫ e.iso.hom ≫ e.target.ι = X.homOfLE hW₂ ≫ (⊤ : X.Opens).ι := by
      simpa [Category.assoc] using hcomm
    exact h1.trans ((X.homOfLE_ι hW₂).trans (X.homOfLE_ι hle).symm)
  ext a
  have hff : ∀ {f g : W.toScheme ⟶ X} [IsDominant f] [IsDominant g],
      f = g → f.functionFieldMap a = g.functionFieldMap a := by rintro _ _ _ _ rfl; rfl
  change (IsBirational.functionFieldRingEquiv e.source.ι).symm
    (e.iso.hom.functionFieldMap (e.target.ι.functionFieldMap a)) = a
  apply (IsBirational.functionFieldRingEquiv e.source.ι).injective; rw [RingEquiv.apply_symm_apply]
  apply (IsBirational.functionFieldRingEquiv (X.homOfLE hle)).injective
  change (X.homOfLE hle).functionFieldMap
      (e.iso.hom.functionFieldMap (e.target.ι.functionFieldMap a)) =
    (X.homOfLE hle).functionFieldMap (e.source.ι.functionFieldMap a)
  rw [show (X.homOfLE hle).functionFieldMap (e.iso.hom.functionFieldMap
        (e.target.ι.functionFieldMap a)) =
      (X.homOfLE hle ≫ e.iso.hom ≫ e.target.ι).functionFieldMap a by
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp]; rfl,
    show (X.homOfLE hle).functionFieldMap (e.source.ι.functionFieldMap a) =
      (X.homOfLE hle ≫ e.source.ι).functionFieldMap a by
    rw [Scheme.Hom.functionFieldMap_comp]; rfl]
  exact hff hW_eq
end FunctionFieldEquiv

section BirationalContraction
variable {X Y : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
  [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y]

/-- A birational rational map $\varphi : X \dashrightarrow Y$ is a **birational contraction** if
every $y \in Y^{(1)}$ matches some $x \in X^{(1)}$ via $\varphi^* : K(Y) \simeq+* K(X)$. -/
def IsBirationalContraction (φ : X ⤏ Y) [φ.IsBirational] : Prop :=
  ∀ y : CodimensionOnePoint Y, ∃ x : CodimensionOnePoint X,
    x.valuationSubring.comap (functionFieldRingEquiv φ).toRingHom = y.valuationSubring

/-- Characterization of `IsBirationalContraction` via comap of divisorial valuation subrings. -/
@[grind =] theorem isBirationalContraction_iff (φ : X ⤏ Y) [φ.IsBirational] :
    IsBirationalContraction φ ↔ ∀ y : CodimensionOnePoint Y, ∃ x : CodimensionOnePoint X,
      x.valuationSubring.comap (functionFieldRingEquiv φ).toRingHom = y.valuationSubring := Iff.rfl

/-- Induced map $Y^{(1)} \to X^{(1)}$ identifying each prime divisor on $Y$ with its strict
transform on $X$ along a birational contraction $\varphi : X \dashrightarrow Y$. -/
def IsBirationalContraction.codimOneMap {φ : X ⤏ Y} [φ.IsBirational]
    (hφ : IsBirationalContraction φ) (y : CodimensionOnePoint Y) : CodimensionOnePoint X :=
  (hφ y).choose

/-- Defining valuation-subring compatibility of `IsBirationalContraction.codimOneMap`. -/
theorem IsBirationalContraction.codimOneMap_spec {φ : X ⤏ Y} [φ.IsBirational]
    (hφ : IsBirationalContraction φ) (y : CodimensionOnePoint Y) :
    (hφ.codimOneMap y).valuationSubring.comap (functionFieldRingEquiv φ).toRingHom =
      y.valuationSubring := (hφ y).choose_spec

/-- When $Y$ is separated, `IsBirationalContraction.codimOneMap` is injective. -/
theorem IsBirationalContraction.codimOneMap_injective [Y.IsSeparated] {φ : X ⤏ Y}
    [φ.IsBirational] (hφ : IsBirationalContraction φ) : Function.Injective hφ.codimOneMap :=
  fun y₁ y₂ heq ↦ CodimensionOnePoint.valuationSubring_injective <| by
    rw [← hφ.codimOneMap_spec y₁, ← hφ.codimOneMap_spec y₂, heq]
end BirationalContraction

/-- The identity rational map is a birational contraction. -/
theorem IsBirationalContraction.id (X : Scheme.{u}) [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] :
    IsBirationalContraction (AlgebraicGeometry.Scheme.RationalMap.id X) := fun y ↦
  ⟨y, by rw [functionFieldRingEquiv_id]; ext z; rfl⟩

/-- On a separated scheme, the codimension-one map induced by the identity contraction is the
identity. -/
theorem IsBirationalContraction.codimOneMap_id {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [X.IsSeparated] (y : CodimensionOnePoint X) :
    (IsBirationalContraction.id X).codimOneMap y = y :=
  CodimensionOnePoint.valuationSubring_injective <| by
    have h := (IsBirationalContraction.id X).codimOneMap_spec y
    rw [functionFieldRingEquiv_id] at h; exact h
end Scheme.RationalMap

namespace SchemeRealWeilDivisor
variable {X Y : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
  [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y] [Y.IsSeparated]

/-- Birational pushforward $\varphi_* D$ along a birational contraction $\varphi$. -/
def birationalPushforward (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) :
    SchemeRealWeilDivisor X →ₗ[ℝ] SchemeRealWeilDivisor Y where
  toFun D := Finsupp.comapDomain hφ.codimOneMap D hφ.codimOneMap_injective.injOn
  map_add' _ _ := by ext y; simp [Finsupp.comapDomain_apply]
  map_smul' _ _ := by ext y; simp [Finsupp.comapDomain_apply]

/-- Coefficient evaluation of `birationalPushforward` at `y : CodimensionOnePoint Y`. -/
@[simp, grind =] theorem birationalPushforward_apply (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) (D : SchemeRealWeilDivisor X)
    (y : CodimensionOnePoint Y) : birationalPushforward φ hφ D y = D (hφ.codimOneMap y) := rfl

/-- Birational pushforward along the identity contraction is the identity on divisors. -/
@[simp] theorem birationalPushforward_id [X.IsSeparated] (D : SchemeRealWeilDivisor X) :
    birationalPushforward (AlgebraicGeometry.Scheme.RationalMap.id X)
      (Scheme.RationalMap.IsBirationalContraction.id X) D = D := by
  ext y; rw [birationalPushforward_apply, Scheme.RationalMap.IsBirationalContraction.codimOneMap_id]
end SchemeRealWeilDivisor

namespace SchemeWeilDivisor
open SchemeRealWeilDivisor Scheme.RationalMap
variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
  [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y] [Y.IsSeparated]
  {K_X : SchemeWeilDivisor X} {Δ : SchemeRealWeilDivisor X} {K_Y : SchemeWeilDivisor Y}

/-- Weak negativity (nonpositivity) on common $k$-modifications $p : W \to X$, $q : W \to Y$
resolving a birational contraction $\varphi : X \dashrightarrow Y$: there exists at least one
common $k$-modification resolving $\varphi$, and on every common $k$-modification one has
$q^*(K_Y + \varphi_*\Delta) \le p^*(K_X + \Delta)$. -/
def IsNonpositivityOnCommonResolutions (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (φ : X ⤏ Y) [φ.IsBirational] (hφ : IsBirationalContraction φ)
    (K_Y : SchemeWeilDivisor Y) : Prop :=
  let D_X := WeilDivisor.toRealWeilDivisor K_X + Δ
  let D_Y := WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ
  ∃ (hRC_X : IsRCartier D_X) (hRC_Y : IsRCartier D_Y),
    (∃ (W : Scheme.{u}) (_ : Scheme.Over W (Spec (.of k))) (_ : IsIntegral W)
        (_ : IsNormalScheme W) (_ : IsNoetherian W) (_ : LocallyOfFiniteType (W ↘ Spec (.of k)))
        (p : W ⟶ X) (_ : p.IsOver (Spec (.of k))) (_ : IsModification p)
        (q : W ⟶ Y) (_ : q.IsOver (Spec (.of k))) (_ : IsModification q),
        p.toRationalMap.comp φ = q.toRationalMap) ∧
    ∀ (W : Scheme.{u}) [Scheme.Over W (Spec (.of k))] [IsIntegral W] [IsNormalScheme W]
      [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))] (p : W ⟶ X)
      [p.IsOver (Spec (.of k))] [IsModification p] (q : W ⟶ Y) [q.IsOver (Spec (.of k))]
      [IsModification q], p.toRationalMap.comp φ = q.toRationalMap →
        pullbackRCartier q D_Y hRC_Y ≤ pullbackRCartier p D_X hRC_X

/-- Definitional unfolding of `IsNonpositivityOnCommonResolutions`. -/
theorem isNonpositivityOnCommonResolutions_def (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational] (hφ : IsBirationalContraction φ)
    (K_Y : SchemeWeilDivisor Y) :
    IsNonpositivityOnCommonResolutions k K_X Δ φ hφ K_Y =
      (let D_X := WeilDivisor.toRealWeilDivisor K_X + Δ
       let D_Y := WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ
       ∃ (hRC_X : IsRCartier D_X) (hRC_Y : IsRCartier D_Y),
         (∃ (W : Scheme.{u}) (_ : Scheme.Over W (Spec (.of k))) (_ : IsIntegral W)
             (_ : IsNormalScheme W) (_ : IsNoetherian W)
             (_ : LocallyOfFiniteType (W ↘ Spec (.of k)))
             (p : W ⟶ X) (_ : p.IsOver (Spec (.of k))) (_ : IsModification p)
             (q : W ⟶ Y) (_ : q.IsOver (Spec (.of k))) (_ : IsModification q),
             p.toRationalMap.comp φ = q.toRationalMap) ∧
         ∀ (W : Scheme.{u}) [Scheme.Over W (Spec (.of k))] [IsIntegral W] [IsNormalScheme W]
           [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))] (p : W ⟶ X)
           [p.IsOver (Spec (.of k))] [IsModification p] (q : W ⟶ Y) [q.IsOver (Spec (.of k))]
           [IsModification q], p.toRationalMap.comp φ = q.toRationalMap →
             pullbackRCartier q D_Y hRC_Y ≤ pullbackRCartier p D_X hRC_X) := rfl

/-- Characterization of `IsNonpositivityOnCommonResolutions` over common $k$-modifications. -/
theorem isNonpositivityOnCommonResolutions_iff (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational] (hφ : IsBirationalContraction φ)
    (K_Y : SchemeWeilDivisor Y) :
    IsNonpositivityOnCommonResolutions k K_X Δ φ hφ K_Y ↔
      let D_X := WeilDivisor.toRealWeilDivisor K_X + Δ
      let D_Y := WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ
      ∃ (hRC_X : IsRCartier D_X) (hRC_Y : IsRCartier D_Y),
        (∃ (W : Scheme.{u}) (_ : Scheme.Over W (Spec (.of k))) (_ : IsIntegral W)
            (_ : IsNormalScheme W) (_ : IsNoetherian W)
            (_ : LocallyOfFiniteType (W ↘ Spec (.of k)))
            (p : W ⟶ X) (_ : p.IsOver (Spec (.of k))) (_ : IsModification p)
            (q : W ⟶ Y) (_ : q.IsOver (Spec (.of k))) (_ : IsModification q),
            p.toRationalMap.comp φ = q.toRationalMap) ∧
        ∀ (W : Scheme.{u}) [Scheme.Over W (Spec (.of k))] [IsIntegral W] [IsNormalScheme W]
          [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))] (p : W ⟶ X)
          [p.IsOver (Spec (.of k))] [IsModification p] (q : W ⟶ Y) [q.IsOver (Spec (.of k))]
          [IsModification q], p.toRationalMap.comp φ = q.toRationalMap →
            pullbackRCartier q D_Y hRC_Y ≤ pullbackRCartier p D_X hRC_X := Iff.rfl

/-- Strict negativity on common $k$-modifications $p : W \to X$, $q : W \to Y$ resolving a
birational contraction $\varphi : X \dashrightarrow Y$: there exists at least one common
$k$-modification resolving $\varphi$, and on every common $k$-modification one has
$q^*(K_Y + \varphi_*\Delta) \le p^*(K_X + \Delta)$ with strict inequality at every
non-$p$-exceptional prime divisor $w \in W^{(1)}$ whose image in $X^{(1)}$ is contracted by
$\varphi$. -/
def IsNegativityOnCommonResolutions (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (φ : X ⤏ Y) [φ.IsBirational] (hφ : IsBirationalContraction φ)
    (K_Y : SchemeWeilDivisor Y) : Prop :=
  let D_X := WeilDivisor.toRealWeilDivisor K_X + Δ
  let D_Y := WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ
  ∃ (hRC_X : IsRCartier D_X) (hRC_Y : IsRCartier D_Y),
    (∃ (W : Scheme.{u}) (_ : Scheme.Over W (Spec (.of k))) (_ : IsIntegral W)
        (_ : IsNormalScheme W) (_ : IsNoetherian W) (_ : LocallyOfFiniteType (W ↘ Spec (.of k)))
        (p : W ⟶ X) (_ : p.IsOver (Spec (.of k))) (_ : IsModification p)
        (q : W ⟶ Y) (_ : q.IsOver (Spec (.of k))) (_ : IsModification q),
        p.toRationalMap.comp φ = q.toRationalMap) ∧
    ∀ (W : Scheme.{u}) [Scheme.Over W (Spec (.of k))] [IsIntegral W] [IsNormalScheme W]
      [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))] (p : W ⟶ X)
      [p.IsOver (Spec (.of k))] [IsModification p] (q : W ⟶ Y) [q.IsOver (Spec (.of k))]
      [IsModification q], p.toRationalMap.comp φ = q.toRationalMap →
        pullbackRCartier q D_Y hRC_Y ≤ pullbackRCartier p D_X hRC_X ∧
        ∀ (w : CodimensionOnePoint W) (x : CodimensionOnePoint X),
          (w : W) ∉ p.exceptionalLocus → p (w : W) = (x : X) →
          (∀ y : CodimensionOnePoint Y, hφ.codimOneMap y ≠ x) →
          pullbackRCartier q D_Y hRC_Y w < pullbackRCartier p D_X hRC_X w

/-- Definitional unfolding of `IsNegativityOnCommonResolutions`. -/
theorem isNegativityOnCommonResolutions_def (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational] (hφ : IsBirationalContraction φ)
    (K_Y : SchemeWeilDivisor Y) :
    IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y =
      (let D_X := WeilDivisor.toRealWeilDivisor K_X + Δ
       let D_Y := WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ
       ∃ (hRC_X : IsRCartier D_X) (hRC_Y : IsRCartier D_Y),
         (∃ (W : Scheme.{u}) (_ : Scheme.Over W (Spec (.of k))) (_ : IsIntegral W)
             (_ : IsNormalScheme W) (_ : IsNoetherian W)
             (_ : LocallyOfFiniteType (W ↘ Spec (.of k)))
             (p : W ⟶ X) (_ : p.IsOver (Spec (.of k))) (_ : IsModification p)
             (q : W ⟶ Y) (_ : q.IsOver (Spec (.of k))) (_ : IsModification q),
             p.toRationalMap.comp φ = q.toRationalMap) ∧
         ∀ (W : Scheme.{u}) [Scheme.Over W (Spec (.of k))] [IsIntegral W] [IsNormalScheme W]
           [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))] (p : W ⟶ X)
           [p.IsOver (Spec (.of k))] [IsModification p] (q : W ⟶ Y) [q.IsOver (Spec (.of k))]
           [IsModification q], p.toRationalMap.comp φ = q.toRationalMap →
             pullbackRCartier q D_Y hRC_Y ≤ pullbackRCartier p D_X hRC_X ∧
             ∀ (w : CodimensionOnePoint W) (x : CodimensionOnePoint X),
               (w : W) ∉ p.exceptionalLocus → p (w : W) = (x : X) →
               (∀ y : CodimensionOnePoint Y, hφ.codimOneMap y ≠ x) →
               pullbackRCartier q D_Y hRC_Y w < pullbackRCartier p D_X hRC_X w) := rfl

/-- Characterization of `IsNegativityOnCommonResolutions` over common $k$-modifications. -/
theorem isNegativityOnCommonResolutions_iff (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational] (hφ : IsBirationalContraction φ)
    (K_Y : SchemeWeilDivisor Y) :
    IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y ↔
      let D_X := WeilDivisor.toRealWeilDivisor K_X + Δ
      let D_Y := WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ
      ∃ (hRC_X : IsRCartier D_X) (hRC_Y : IsRCartier D_Y),
        (∃ (W : Scheme.{u}) (_ : Scheme.Over W (Spec (.of k))) (_ : IsIntegral W)
            (_ : IsNormalScheme W) (_ : IsNoetherian W)
            (_ : LocallyOfFiniteType (W ↘ Spec (.of k)))
            (p : W ⟶ X) (_ : p.IsOver (Spec (.of k))) (_ : IsModification p)
            (q : W ⟶ Y) (_ : q.IsOver (Spec (.of k))) (_ : IsModification q),
            p.toRationalMap.comp φ = q.toRationalMap) ∧
        ∀ (W : Scheme.{u}) [Scheme.Over W (Spec (.of k))] [IsIntegral W] [IsNormalScheme W]
          [IsNoetherian W] [LocallyOfFiniteType (W ↘ Spec (.of k))] (p : W ⟶ X)
          [p.IsOver (Spec (.of k))] [IsModification p] (q : W ⟶ Y) [q.IsOver (Spec (.of k))]
          [IsModification q], p.toRationalMap.comp φ = q.toRationalMap →
            pullbackRCartier q D_Y hRC_Y ≤ pullbackRCartier p D_X hRC_X ∧
            ∀ (w : CodimensionOnePoint W) (x : CodimensionOnePoint X),
              (w : W) ∉ p.exceptionalLocus → p (w : W) = (x : X) →
              (∀ y : CodimensionOnePoint Y, hφ.codimOneMap y ≠ x) →
              pullbackRCartier q D_Y hRC_Y w < pullbackRCartier p D_X hRC_X w := Iff.rfl

/-- Strict negativity on common $k$-modifications implies weak nonpositivity. -/
theorem IsNegativityOnCommonResolutions.isNonpositivity {φ : X ⤏ Y} [φ.IsBirational]
    {hφ : IsBirationalContraction φ}
    (h : IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y) :
    IsNonpositivityOnCommonResolutions k K_X Δ φ hφ K_Y :=
  let ⟨hRC_X, hRC_Y, hex, hall⟩ := h
  ⟨hRC_X, hRC_Y, hex, fun W _ _ _ _ _ p _ _ q _ _ hcomp ↦ (hall W p q hcomp).1⟩

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- A birational contraction $\varphi : X \dashrightarrow Y$ over $k$ is a **log minimal model**
of $(X, \Delta)$ if $K_Y = \varphi_* K_X$ is canonical, $Y$ is $\mathbb{Q}$-factorial,
$K_Y + \varphi_*\Delta$ is $\mathbb{R}$-nef, and strict negativity holds on common
$k$-modifications. -/
def IsLogMinimalModel (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (φ : X ⤏ Y) [φ.IsBirational] (K_Y : SchemeWeilDivisor Y) : Prop :=
  φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ∧
    K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    Scheme.IsQFactorial Y ∧
    ∃ hφ : IsBirationalContraction φ,
      (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
      IsRNef (WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) ∧
      IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y

/-- Definitional unfolding of `IsLogMinimalModel`. -/
theorem isLogMinimalModel_def (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (φ : X ⤏ Y) [φ.IsBirational] (K_Y : SchemeWeilDivisor Y) :
    IsLogMinimalModel k K_X Δ φ K_Y =
      (φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ∧
        K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
        Scheme.IsQFactorial Y ∧
        ∃ hφ : IsBirationalContraction φ,
          (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
          IsRNef (WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) ∧
          IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y) := rfl

/-- Characterization of `IsLogMinimalModel`. -/
@[grind =] theorem isLogMinimalModel_iff (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational] (K_Y : SchemeWeilDivisor Y) :
    IsLogMinimalModel k K_X Δ φ K_Y ↔
      φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ∧
        K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
        Scheme.IsQFactorial Y ∧
        ∃ hφ : IsBirationalContraction φ,
          (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
          IsRNef (WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) ∧
          IsNegativityOnCommonResolutions k K_X Δ φ hφ K_Y := Iff.rfl

/-- The underlying rational map of a log minimal model is a morphism over `Spec k`. -/
theorem IsLogMinimalModel.isOver {φ : X ⤏ Y} [φ.IsBirational]
    (hm : IsLogMinimalModel k K_X Δ φ K_Y) :
    φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) := hm.1

/-- On a log minimal model, $K_Y + \varphi_*\Delta$ is $\mathbb{R}$-nef. -/
theorem IsLogMinimalModel.isRNef {φ : X ⤏ Y} [φ.IsBirational]
    (hφ : IsBirationalContraction φ) (hm : IsLogMinimalModel k K_X Δ φ K_Y) :
    IsRNef (WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) := by
  obtain ⟨_, _, _, _, _, _, _, hnef, _⟩ := hm; exact hnef

/-- A birational contraction $\varphi : X \dashrightarrow Y$ over $k$ is a **log canonical model**
of $(X, \Delta)$ if $K_Y = \varphi_* K_X$ is canonical, $K_Y + \varphi_*\Delta$ is
$\mathbb{R}$-ample, and weak negativity (nonpositivity) holds on common $k$-modifications. -/
def IsLogCanonicalModel (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (φ : X ⤏ Y) [φ.IsBirational] (K_Y : SchemeWeilDivisor Y) : Prop :=
  φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ∧
    K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    ∃ hφ : IsBirationalContraction φ,
      (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
      IsRAmple (WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) ∧
      IsNonpositivityOnCommonResolutions k K_X Δ φ hφ K_Y

/-- Definitional unfolding of `IsLogCanonicalModel`. -/
theorem isLogCanonicalModel_def (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (φ : X ⤏ Y) [φ.IsBirational] (K_Y : SchemeWeilDivisor Y) :
    IsLogCanonicalModel k K_X Δ φ K_Y =
      (φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ∧
        K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
        ∃ hφ : IsBirationalContraction φ,
          (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
          IsRAmple (WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) ∧
          IsNonpositivityOnCommonResolutions k K_X Δ φ hφ K_Y) := rfl

/-- Characterization of `IsLogCanonicalModel`. -/
@[grind =] theorem isLogCanonicalModel_iff (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRealWeilDivisor X) (φ : X ⤏ Y) [φ.IsBirational] (K_Y : SchemeWeilDivisor Y) :
    IsLogCanonicalModel k K_X Δ φ K_Y ↔
      φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) ∧
        K_X.IsCanonicalDivisor k ∧ K_Y.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
        ∃ hφ : IsBirationalContraction φ,
          (∀ y : CodimensionOnePoint Y, K_Y y = K_X (hφ.codimOneMap y)) ∧
          IsRAmple (WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) ∧
          IsNonpositivityOnCommonResolutions k K_X Δ φ hφ K_Y := Iff.rfl

/-- The underlying rational map of a log canonical model is a morphism over `Spec k`. -/
theorem IsLogCanonicalModel.isOver {φ : X ⤏ Y} [φ.IsBirational]
    (hlcm : IsLogCanonicalModel k K_X Δ φ K_Y) :
    φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)) := hlcm.1

/-- On a log canonical model, $K_Y + \varphi_*\Delta$ is $\mathbb{R}$-ample. -/
theorem IsLogCanonicalModel.isRAmple {φ : X ⤏ Y} [φ.IsBirational]
    (hφ : IsBirationalContraction φ) (hlcm : IsLogCanonicalModel k K_X Δ φ K_Y) :
    IsRAmple (WeilDivisor.toRealWeilDivisor K_Y + birationalPushforward φ hφ Δ) := by
  obtain ⟨_, _, _, _, _, _, hamp, _⟩ := hlcm; exact hamp

private lemma isNegativityOnCommonResolutions_id [X.IsSeparated]
    (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    IsNegativityOnCommonResolutions k K_X Δ (AlgebraicGeometry.Scheme.RationalMap.id X)
      (IsBirationalContraction.id X) K_X := by
  refine ⟨hRC, by rwa [birationalPushforward_id],
    ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      𝟙 X, inferInstance, inferInstance, 𝟙 X, inferInstance, inferInstance,
      AlgebraicGeometry.Scheme.RationalMap.comp_id _⟩,
    fun W _ _ _ _ _ p _ _ q _ _ hcomp ↦ ?_⟩
  rw [AlgebraicGeometry.Scheme.RationalMap.comp_id] at hcomp
  obtain rfl : q = p := AlgebraicGeometry.Scheme.Hom.toRationalMap_injective hcomp.symm
  exact ⟨le_of_eq <| by congr 1; rw [birationalPushforward_id],
    fun _ x _ _ hx ↦ (hx x (IsBirationalContraction.codimOneMap_id x)).elim⟩

/-- A separated $\mathbb{Q}$-factorial pair with $\mathbb{R}$-nef $K_X + \Delta$ is its own log
minimal model via the identity rational map. -/
theorem isLogMinimalModel_id_of_isRNef [X.IsSeparated] (hK : K_X.IsCanonicalDivisor k)
    (hΔ : 0 ≤ Δ) (hQ : Scheme.IsQFactorial X)
    (hnef : IsRNef (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    IsLogMinimalModel k K_X Δ (AlgebraicGeometry.Scheme.RationalMap.id X) K_X :=
  ⟨⟨⟨_, AlgebraicGeometry.Scheme.Hom.isOver_toPartialMap (Category.id_comp _), rfl⟩⟩,
    hK, hK, hΔ, hQ, IsBirationalContraction.id X,
    fun y ↦ by rw [IsBirationalContraction.codimOneMap_id],
    by rwa [birationalPushforward_id],
    isNegativityOnCommonResolutions_id k hnef.1⟩

/-- A separated pair with $\mathbb{R}$-ample $K_X + \Delta$ is its own log canonical model via the
identity rational map. -/
theorem isLogCanonicalModel_id_of_isRAmple [X.IsSeparated] (hK : K_X.IsCanonicalDivisor k)
    (hΔ : 0 ≤ Δ) (hamp : IsRAmple (WeilDivisor.toRealWeilDivisor K_X + Δ)) :
    IsLogCanonicalModel k K_X Δ (AlgebraicGeometry.Scheme.RationalMap.id X) K_X :=
  ⟨⟨⟨_, AlgebraicGeometry.Scheme.Hom.isOver_toPartialMap (Category.id_comp _), rfl⟩⟩,
    hK, hK, hΔ, IsBirationalContraction.id X,
    fun y ↦ by rw [IsBirationalContraction.codimOneMap_id],
    by rwa [birationalPushforward_id],
    (isNegativityOnCommonResolutions_id k hamp.isRCartier).isNonpositivity k⟩
end SchemeWeilDivisor

/-! ### Part 6: Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/
section Witnesses
open SchemeWeilDivisor SchemeRealWeilDivisor
open TauCeti.AlgebraicGeometry.Scheme (CartierDivisor RealCartierDivisor)

private noncomputable def ratPolyIsoMvPolyOne :
    Spec (.of ℚ[X]) ≅ Spec (.of (MvPolynomial (Fin 1) ℚ)) :=
  AlgebraicGeometry.Scheme.Spec.mapIso
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toCommRingCatIso.op

private instance ratPolyIsoMvPolyOne_hom_isOver :
    ratPolyIsoMvPolyOne.hom.IsOver (Spec (.of ℚ)) := ⟨by
  rw [specOverSpec_over, specOverSpec_over]; dsimp only [ratPolyIsoMvPolyOne]
  change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp]; congr 1; ext q; simp⟩

private instance instIsPrincipalIdealRingStalkSpecRatPoly (x : Spec (.of ℚ[X])) :
    IsPrincipalIdealRing ((Spec (.of ℚ[X])).presheaf.stalk x) :=
  have : x.asIdeal.IsPrime := x.isPrime
  let e := (Spec.stalkIso (.of ℚ[X]) x).commRingCatIsoToRingEquiv
  IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective

/-- $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$ is $\mathbb{Q}$-factorial. -/
theorem isQFactorial_spec_ratPoly : Scheme.IsQFactorial (Spec (.of ℚ[X])) :=
  Scheme.IsQFactorial.of_locallyFactorial

/-- The zero Weil divisor is a canonical divisor on $\mathrm{Spec}\,\mathbb{Q}[X]$. -/
theorem isCanonicalDivisor_zero_spec_ratPoly :
    (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))).IsCanonicalDivisor ℚ := by
  rw [isCanonicalDivisor_iff_of_smooth]
  have hκ : AlgebraicGeometry.canonicalClass ℚ (Spec (.of ℚ[X])) = 1 := by
    rw [← AlgebraicGeometry.pullback_canonicalClass_of_isOpenImmersion ℚ
        ratPolyIsoMvPolyOne.hom,
      AlgebraicGeometry.canonicalClass_mvPolynomial, LineBundleClass.pullback_one]
  rw [AlgebraicGeometry.canonicalClass_def, ← LineBundleClass.mk_trivial,
    LineBundleClass.mk_eq_mk_iff] at hκ
  exact ⟨unitIsoSheafZeroOfIsNormalScheme.symm ≪≫
    (InvertibleSheaf.trivialObjIsoUnit (Spec (.of ℚ[X]))).symm ≪≫ hκ.some.symm⟩

/-- Every modification onto $\mathrm{Spec}\,\mathbb{Q}[X]$ from an integral scheme is an
isomorphism. -/
theorem isIso_of_isModification_spec_ratPoly {Y : Scheme.{0}} [IsIntegral Y]
    (f : Y ⟶ Spec (.of ℚ[X])) [IsModification f] : IsIso f := by
  have hstalk : ∀ y : Y, IsIso (f.stalkMap y) := fun y ↦ by
    let R := (Spec (.of ℚ[X])).presheaf.stalk (f y); let S := Y.presheaf.stalk y
    have : IsRegularLocalRing R :=
      isRegularLocalRing_stalk_of_smooth (Spec (.of ℚ[X]) ↘ Spec (.of ℚ)) (f y)
    have : ValuationRing R := TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one
      (Ring.krullDimLE_iff.mp inferInstance)
    let _ : Algebra R S := (f.stalkMap y).hom.toAlgebra
    let _ : Algebra (Spec (.of ℚ[X])).functionField Y.functionField :=
      f.functionFieldMap.hom.toAlgebra
    have : IsLocalHom (algebraMap R S) := by rw [RingHom.algebraMap_toAlgebra]; infer_instance
    have hcomm : (algebraMap S Y.functionField).comp (algebraMap R S) =
        (algebraMap (Spec (.of ℚ[X])).functionField Y.functionField).comp
          (algebraMap R (Spec (.of ℚ[X])).functionField) :=
      RingHom.ext fun a ↦ (f.functionFieldMap_algebraMap_stalk y a).symm
    refine (ConcreteCategory.isIso_iff_bijective (f.stalkMap y)).mpr ⟨fun a b hab ↦
      IsFractionRing.injective R (Spec (.of ℚ[X])).functionField
        ((ConcreteCategory.bijective_of_isIso f.functionFieldMap).1
          ((f.functionFieldMap_algebraMap_stalk y a).trans
            (hab ▸ (f.functionFieldMap_algebraMap_stalk y b).symm))), fun b ↦ ?_⟩
    obtain ⟨a, ha⟩ := TauCeti.ValuationRing.isInteger_of_isInteger_algebraMap
      (IsFractionRing.injective S Y.functionField) hcomm
      ⟨b, (IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f _).symm⟩
    exact ⟨a, IsFractionRing.injective S Y.functionField <| by
      rw [← f.functionFieldMap_algebraMap_stalk y a, ha]
      exact IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f _⟩
  have hinj_base : Function.Injective f := fun y₁ y₂ hy ↦ by
    let P := (Spec (.of ℚ[X])).presheaf; let Q := Y.presheaf
    have : IsIso (f.stalkMap y₁) := hstalk y₁; have : IsIso (f.stalkMap y₂) := hstalk y₂
    let σ := P.stalkSpecializes (specializes_of_eq hy.symm)
    let σ' := P.stalkSpecializes (specializes_of_eq hy)
    let e : Q.stalk y₂ ⟶ Q.stalk y₁ := inv (f.stalkMap y₂) ≫ σ' ≫ f.stalkMap y₁
    have : IsIso σ' := ⟨⟨σ, by simp [σ, σ'], by simp [σ, σ']⟩⟩
    have : IsIso e := by dsimp [e]; infer_instance
    have : IsLocalHom e.hom := isLocalHom_of_isIso e
    have hl_over : Y.fromSpecStalk y₁ ≫ f = (Spec.map e ≫ Y.fromSpecStalk y₂) ≫ f := by
      have he : f.stalkMap y₂ ≫ e = σ' ≫ f.stalkMap y₁ := by
        dsimp [e]; rw [IsIso.hom_inv_id_assoc]
      rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
        ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc, he,
        Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    let g₁ := Q.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y₁))
    let g₂ := Q.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y₂))
    have : IsDominant (Spec.map g₁) := ⟨RingHom.denseRange_comap_of_injective _
      (IsFractionRing.injective (Q.stalk y₁) Y.functionField)⟩
    have hl_gen : Spec.map g₁ ≫ Y.fromSpecStalk y₁ =
        Spec.map g₁ ≫ (Spec.map e ≫ Y.fromSpecStalk y₂) := by
      have hgen_eq : e ≫ g₁ = g₂ := by
        dsimp only [e]; rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq]; ext a
        change (σ' ≫ f.stalkMap y₁ ≫ g₁) a = (f.stalkMap y₂ ≫ g₂) a
        have hc := TopCat.Presheaf.stalkSpecializes_comp P
          ((genericPoint_spec (Spec (.of ℚ[X]))).specializes (Set.mem_univ (f y₁)))
          (specializes_of_eq hy)
        exact (f.functionFieldMap_algebraMap_stalk y₁ (σ' a)).symm.trans
          ((congrArg f.functionFieldMap.hom congr($hc a)).trans
            (f.functionFieldMap_algebraMap_stalk y₂ a))
      rw [Y.SpecMap_stalkSpecializes_fromSpecStalk, ← Category.assoc, ← Spec.map_comp, hgen_eq,
        Y.SpecMap_stalkSpecializes_fromSpecStalk]
    have : IsReduced (Spec (Q.stalk y₁)) := by
      have : _root_.IsReduced (Q.stalk y₁) := inferInstance; infer_instance
    exact Scheme.eq_of_fromSpecStalk_eq_specMap_comp (CommRingCat.Hom.hom e)
      (ext_of_isDominant_of_isSeparated f hl_over (Spec.map g₁) hl_gen)
  exact (isIso_iff_isIso_stalkMap f).mpr ⟨(TopCat.isIso_iff_isHomeomorph f.base).mpr
    (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨f.continuous, f.isClosedMap, hinj_base, f.surjective⟩), hstalk⟩

/-- The origin $(X) \in (\mathrm{Spec}\,\mathbb{Q}[X])^{(1)}$. -/
def specRatPolyOrigin : CodimensionOnePoint (Spec (.of ℚ[X])) :=
  ⟨AlgebraicGeometry.Scheme.PrimeDivisorOver.affineLineRatPrime 0,
    AlgebraicGeometry.Scheme.PrimeDivisorOver.coheight_affineLineRatPrime 0⟩

private lemma toRealWeilDivisor_ofPoint {P : Type*} (x : P) :
    WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint x) = Finsupp.single x (1 : ℝ) := by
  rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
    WeilDivisor.toRatWeilDivisor_ofPoint]
  exact (RatWeilDivisor.toRealWeilDivisor_single x 1).trans (by simp)

/-- The pair $(\mathrm{Spec}\,\mathbb{Q}[X], 0)$ with $K = 0$ is $1$-log canonical. -/
theorem isEpsLogCanonical_zero_zero_spec_ratPoly :
    IsEpsLogCanonical ℚ 1 (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) 0 := by
  refine ⟨isCanonicalDivisor_zero_spec_ratPoly, le_rfl,
    isQFactorial_spec_ratPoly.isRCartier _, fun Y _ _ _ _ _ f _ _ K_Y hcomp y ↦ ?_⟩
  have : IsIso f := isIso_of_isModification_spec_ratPoly f
  have hKY : K_Y y = 0 :=
    (hcomp.2.2 y (by rw [f.exceptionalLocus_eq_empty_of_isIso]; simp)).choose_spec.2
  have hpull := pullbackRCartier_eq_of_eq f
    (D := WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) + 0)
    (isQFactorial_spec_ratPoly.isRCartier _) (C := 0) (by simp)
  rw [logDiscrepancy_def, hpull, map_zero, map_zero, sub_zero,
    WeilDivisor.toRealWeilDivisor_apply, hKY]; simp

/-- The pair $(\mathrm{Spec}\,\mathbb{Q}[X], 0)$ with $K = 0$ is klt. -/
theorem isKlt_zero_zero_spec_ratPoly : IsKlt ℚ (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) 0 :=
  isEpsLogCanonical_zero_zero_spec_ratPoly.isKlt_of_pos ℚ zero_lt_one

/-- The pair $(\mathrm{Spec}\,\mathbb{Q}[X], [0])$ with $K = 0$ is log canonical. -/
theorem isLogCanonical_zero_origin_spec_ratPoly :
    IsLogCanonical ℚ (0 : SchemeWeilDivisor (Spec (.of ℚ[X])))
      (Finsupp.single specRatPolyOrigin 1) := by
  refine ⟨isCanonicalDivisor_zero_spec_ratPoly, Finsupp.single_nonneg.mpr zero_le_one,
    isQFactorial_spec_ratPoly.isRCartier _, fun Y _ _ _ _ _ f _ _ K_Y hcomp y ↦ ?_⟩
  have : IsIso f := isIso_of_isModification_spec_ratPoly f
  have hKY : K_Y y = 0 :=
    (hcomp.2.2 y (by rw [f.exceptionalLocus_eq_empty_of_isIso]; simp)).choose_spec.2
  let hP := isLocallyPrincipal_of_locallyFactorial (WeilDivisor.ofPoint specRatPolyOrigin)
  let C := hP.cartierDivisorOfIsNormalScheme
  have hC : C.toWeilDivisor = WeilDivisor.ofPoint specRatPolyOrigin :=
    toWeilDivisor_cartierDivisorOfIsNormalScheme hP
  have hpull := pullbackRCartier_eq_of_eq f
    (D := WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) +
      Finsupp.single specRatPolyOrigin 1)
    (isQFactorial_spec_ratPoly.isRCartier _) (C := (1 : ℝ) ⊗ₜ[ℤ] C)
    (by rw [RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul, hC,
      toRealWeilDivisor_ofPoint, map_zero, zero_add])
  have hcoht : Order.coheight (f y.1) = 1 := (coheight_eq_of_isOpenImmersion f).trans y.2
  have hord : (CartierDivisor.pullback f C).toWeilDivisor y = C.toWeilDivisor ⟨f y.1, hcoht⟩ := by
    obtain ⟨g, hg⟩ := C.exists_isLocalEquationAt (f y.1)
    obtain ⟨U, hyU, hU⟩ := CartierDivisor.isLocalEquationAt_iff.mp hg
    obtain ⟨V, hyV, hV⟩ := CartierDivisor.isLocalEquationAt_iff.mp (hg.pullback f)
    have : Nonempty U := ⟨⟨f y.1, hyU⟩⟩; have : Nonempty V := ⟨⟨y.1, hyV⟩⟩
    change WeilDivisor.coeff _ y = WeilDivisor.coeff _ _
    rw [CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyV _ hV,
      CartierDivisor.coeff_toWeilDivisor_eq_ord _ ⟨f y.1, hcoht⟩ hyU _ hU]
    exact Scheme.ord_functionFieldMap f (g : (Spec (.of ℚ[X])).functionField) y.1
  rw [logDiscrepancy_def, hpull, RealCartierDivisor.pullback_tmul,
    RealCartierDivisor.toSchemeRealWeilDivisor_tmul, one_smul, Finsupp.coe_sub, Pi.sub_apply,
    WeilDivisor.toRealWeilDivisor_apply, hKY, Int.cast_zero, zero_sub,
    WeilDivisor.toRealWeilDivisor_apply, hord, hC, ← WeilDivisor.toRealWeilDivisor_apply,
    toRealWeilDivisor_ofPoint]
  dsimp only
  rcases eq_or_ne specRatPolyOrigin ⟨f y.1, hcoht⟩ with h | h
  · rw [h]; simp
  · rw [Finsupp.single_eq_of_ne h.symm]; norm_num

/-- The pair $(\mathrm{Spec}\,\mathbb{Q}[X], [0])$ with $K = 0$ is not klt. -/
theorem not_isKlt_zero_origin_spec_ratPoly :
    ¬ IsKlt ℚ (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) (Finsupp.single specRatPolyOrigin 1) :=
  not_isKlt_of_exists_coeff_ge_one ℚ ⟨specRatPolyOrigin, by simp⟩

/-- The pair $(\mathrm{Spec}\,\mathbb{Q}[X], 2[0])$ with $K = 0$ is not log canonical. -/
theorem not_isLogCanonical_zero_two_origin_spec_ratPoly :
    ¬ IsLogCanonical ℚ (0 : SchemeWeilDivisor (Spec (.of ℚ[X])))
      (Finsupp.single specRatPolyOrigin 2) :=
  not_isEpsLogCanonical_of_exists_coeff_gt ℚ ⟨specRatPolyOrigin, by norm_num⟩

/-- The zero $\mathbb{R}$-Weil divisor on $\mathrm{Spec}\,\mathbb{Q}[X]$ is $\mathbb{R}$-ample. -/
theorem isRAmple_zero_spec_ratPoly : IsRAmple (0 : SchemeRealWeilDivisor (Spec (.of ℚ[X]))) := by
  have hamp : ((0 : CartierDivisor (Spec (.of ℚ[X]))).toLineBundleClass).IsAmple := by
    rw [CartierDivisor.toLineBundleClass_zero]; exact LineBundleClass.isAmple_one
  have h0 : WeilDivisor.toRealWeilDivisor (0 : CartierDivisor (Spec (.of ℚ[X]))).toWeilDivisor =
      0 := by rw [← CartierDivisor.toWeilDivisorHom_apply, map_zero, map_zero]
  simpa [h0] using isRAmple_of_isAmple hamp

/-- The zero $\mathbb{R}$-Weil divisor on $\mathrm{Spec}\,\mathbb{Q}[X]$ is $\mathbb{R}$-nef. -/
theorem isRNef_zero_spec_ratPoly : IsRNef (0 : SchemeRealWeilDivisor (Spec (.of ℚ[X]))) :=
  isRAmple_zero_spec_ratPoly.isRNef

/-- The zero $\mathbb{R}$-Weil divisor on $\mathrm{Spec}\,\mathbb{Q}[X]$ is $\mathbb{R}$-big. -/
theorem isRBig_zero_spec_ratPoly : IsRBig (0 : SchemeRealWeilDivisor (Spec (.of ℚ[X]))) :=
  isRAmple_zero_spec_ratPoly.isRBig

/-- The zero $\mathbb{R}$-Weil divisor on $\mathrm{Spec}\,\mathbb{Q}[X]$ is
$\mathbb{R}$-pseudo-effective. -/
theorem isRPseudoEffective_zero_spec_ratPoly :
    IsRPseudoEffective (0 : SchemeRealWeilDivisor (Spec (.of ℚ[X]))) :=
  isRNef_zero_spec_ratPoly.isRPseudoEffective

/-! #### Positive and Negative Positivity Witnesses on $\mathbb{P}^1_{\mathbb{Q}}$ -/
private noncomputable def p1Deg : SchemeRealWeilDivisor (projectiveLine ℚ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x : CodimensionOnePoint (projectiveLine ℚ) ↦
    (relativeDegree (projectiveLine ℚ ↘ Spec (.of ℚ)) (WeilDivisor.ofPoint x) : ℝ)

private lemma p1Deg_toReal (D : SchemeWeilDivisor (projectiveLine ℚ)) :
    p1Deg (WeilDivisor.toRealWeilDivisor D) =
      (relativeDegree (projectiveLine ℚ ↘ Spec (.of ℚ)) D : ℝ) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single x n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul,
      zsmul_eq_mul, toRealWeilDivisor_ofPoint, p1Deg, Finsupp.linearCombination_single, one_smul]
    push_cast; rfl

private lemma p1Deg_eq {D₁ D₂ : SchemeRealWeilDivisor (projectiveLine ℚ)}
    (h : D₁.IsRLinearEquiv D₂) : p1Deg D₁ = p1Deg D₂ := by
  suffices h0 : p1Deg (D₁ - D₂) = 0 by rw [map_sub, sub_eq_zero] at h0; exact h0
  refine Submodule.span_induction (p := fun z _ ↦ p1Deg z = 0) ?_ (map_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun r _ _ hx ↦ by rw [map_smul, hx, smul_zero]) h
  rintro _ ⟨g, rfl⟩
  rw [p1Deg_toReal, ← CartierDivisor.toWeilDivisor_principalCartierDivisor g]
  have he := (CartierDivisor.eulerDegree_toLineBundleClass (k := ℚ)
    (Scheme.IsCurveOver.coheight_le_one (k := ℚ))
    (Scheme.principalCartierDivisorAddHom (projectiveLine ℚ) g)).symm
  rw [Scheme.principalCartierDivisorAddHom_apply,
    CartierDivisor.toLineBundleClass_principalCartierDivisor, LineBundleClass.eulerDegree_one,
    CartierDivisor.relativeDegree_apply] at he
  exact_mod_cast he

private lemma p1Deg_pos_ample {D : SchemeRealWeilDivisor (projectiveLine ℚ)} (hD : IsRAmple D) :
    0 < p1Deg D := by
  obtain ⟨n, hn, c, A, hc, hA, hl⟩ := hD; rw [p1Deg_eq hl, map_sum]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [map_smul, smul_eq_mul, p1Deg_toReal, ← CartierDivisor.relativeDegree_apply,
    ← CartierDivisor.eulerDegree_toLineBundleClass (k := ℚ)
      (Scheme.IsCurveOver.coheight_le_one (k := ℚ)) (A i)]
  exact mul_pos (hc i) (by exact_mod_cast
    AlgebraicGeometry.eulerDegree_pos_of_isAmple_curve ℚ (projectiveLine ℚ) (hA i))

private lemma p1Deg_pos_big {D : SchemeRealWeilDivisor (projectiveLine ℚ)}
    (hD : IsBigWeilDivisor D) : 0 < p1Deg D := by
  obtain ⟨A, E, hA, hE, hl⟩ := hD; rw [p1Deg_eq hl, map_add]
  refine add_pos_of_pos_of_nonneg (p1Deg_pos_ample hA) ?_
  rw [p1Deg, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hE x) (by
    exact_mod_cast (relativeDegree_nonneg (projectiveLine ℚ ↘ Spec (.of ℚ))
      (WeilDivisor.ofPoint_nonneg x)))

/-- Ample hyperplane $\mathbb{R}$-divisor on $\mathbb{P}^1_{\mathbb{Q}}$ for $\mathcal{O}(1)$. -/
def projectiveLineRatHyperplane : SchemeRealWeilDivisor (projectiveLine ℚ) :=
  WeilDivisor.toRealWeilDivisor
    ((CartierDivisor.toLineBundleClass_surjective (LineBundleClass.mk
      (⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
        inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)))).choose).toWeilDivisor

/-- The hyperplane $\mathbb{R}$-divisor on $\mathbb{P}^1_{\mathbb{Q}}$ is $\mathbb{R}$-ample. -/
theorem isRAmple_projectiveLineRatHyperplane : IsRAmple projectiveLineRatHyperplane :=
  isRAmple_of_isAmple <| by
    rw [(CartierDivisor.toLineBundleClass_surjective _).choose_spec]
    exact projectiveLine.isAmple_twistingSheaf_one ℚ

/-- The zero $\mathbb{R}$-divisor on $\mathbb{P}^1_{\mathbb{Q}}$ is not $\mathbb{R}$-ample. -/
theorem not_isRAmple_zero_projectiveLineRat :
    ¬ IsRAmple (0 : SchemeRealWeilDivisor (projectiveLine ℚ)) :=
  fun h ↦ lt_irrefl 0 (map_zero p1Deg ▸ p1Deg_pos_ample h)

/-- The zero $\mathbb{R}$-divisor on $\mathbb{P}^1_{\mathbb{Q}}$ is not $\mathbb{R}$-big. -/
theorem not_isRBig_zero_projectiveLineRat :
    ¬ IsRBig (0 : SchemeRealWeilDivisor (projectiveLine ℚ)) :=
  fun h ↦ lt_irrefl 0 (map_zero p1Deg ▸ p1Deg_pos_big h.isBigWeilDivisor)

/-- The negative hyperplane $\mathbb{R}$-divisor on $\mathbb{P}^1_{\mathbb{Q}}$ is not
$\mathbb{R}$-pseudo-effective. -/
theorem not_isRPseudoEffective_neg_projectiveLineRatHyperplane :
    ¬ IsRPseudoEffective (-projectiveLineRatHyperplane) := fun h ↦ by
  have hbig := p1Deg_pos_big
    (h.2 _ (isRAmple_projectiveLineRatHyperplane.smul (by positivity : (0 : ℝ) < 2⁻¹))).2
  rw [map_add, map_neg, map_smul, smul_eq_mul] at hbig
  linarith [p1Deg_pos_ample isRAmple_projectiveLineRatHyperplane]

/-- The negative hyperplane $\mathbb{R}$-divisor on $\mathbb{P}^1_{\mathbb{Q}}$ is not
$\mathbb{R}$-nef. -/
theorem not_isRNef_neg_projectiveLineRatHyperplane :
    ¬ IsRNef (-projectiveLineRatHyperplane) :=
  fun h ↦ not_isRPseudoEffective_neg_projectiveLineRatHyperplane h.isRPseudoEffective
end Witnesses
end
end TauCeti.AlgebraicGeometry
