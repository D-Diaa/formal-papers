module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ModuliNumerics
public import PaperLib.AlgebraicGeometry.VectorBundle.ElementaryModification
public import PaperLib.Meta.Megatheorem
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import PaperLib.AlgebraicGeometry.BrillNoetherModuli.LangtonExtension
import PaperLib.AlgebraicGeometry.BrillNoetherModuli.NodalSmoothingProof

/-!
# Grothendieck–Langton–Maruyama Quot Specialization and Hartshorne–Hirschowitz Nodal Smoothing

standard Lean axioms Grothendieck–Langton–Maruyama DVR subbundle specialization (proved via
`LangtonExtension`), the canonical Hartshorne–Hirschowitz nodal-smoothing megatheorem, their
derived corollaries, and (under standard Lean axioms) base-case witnesses and sharpness
counterexamples:

* **Langton–Maruyama DVR subbundle specialization** (`langton_dvr_subbundle_extension`, in Lean with
  standard axioms):
  flat degree invariance and Quot-scheme specialization/saturation for vector bundles on prestable
  curve families over a DVR with regular proper fibers, implying DVR openness of Mumford
  semistability/stability, contrapositive destabilizing specialization, slope inequalities, and
  equal-slope rigidity.
* **Hartshorne–Hirschowitz unobstructed nodal curve smoothing**
  (`hartshorneHirschowitz_nodal_smoothing`, canonical `megatheorem`): flat DVR smoothing of an
  unobstructed non-degenerate prestable curve $X \subset \mathbb{P}^r_k$ ($r \ge 3$, $k = \bar k$)
  to a smooth proper curve of the same degree and genus over $\mathrm{Frac}(R)$, plus two-component
  nodal-union and space-curve ($r = 3$) corollaries.
* **Witnesses and sharpness (under standard Lean axioms) counterexamples**: rank-$1$ stability
  openness
  (`langton_rank_one_trivial_baseCase`), equal-slope defect vanishing
  (`nodeDefect_eq_zero_of_equal_slope`), concrete $\mathbb{Q}[X]_{(X)}$ specialization and
  hyperplane-lift injectivity (`ratPolyLocX_nodalAdjustedSlope_baseCase`,
  `dvr_hyperplaneLift_baseCase`), strict jump $c = 1 > 0$
  (`ratPolyLocX_strict_jump_counterexample`), and two-sided sharpness of residue-field injectivity
  (`not_injective_of_degenerate_residue_lift`).

## Main declarations

* `TauCeti.AlgebraicGeometry.langton_dvr_subbundle_extension`,
  `TauCeti.AlgebraicGeometry.hartshorneHirschowitz_nodal_smoothing`
* `TauCeti.AlgebraicGeometry.langton_dvr_nodal_slope_ineq`,
  `TauCeti.AlgebraicGeometry.isMumfordSemistable_genericFiber_of_specialFiber`,
  `TauCeti.AlgebraicGeometry.isMumfordStable_genericFiber_of_specialFiber`,
  `TauCeti.AlgebraicGeometry.langton_dvr_equal_slope_rigidity`,
  `TauCeti.AlgebraicGeometry.hartshorneHirschowitz_nodal_union_smoothing`
* `TauCeti.AlgebraicGeometry.nodeDefect_eq_zero_of_equal_slope`,
  `TauCeti.AlgebraicGeometry.langton_rank_one_trivial_baseCase`,
  `TauCeti.AlgebraicGeometry.ratPolyLocX_nodalAdjustedSlope_baseCase`,
  `TauCeti.AlgebraicGeometry.dvr_hyperplaneLift_baseCase`,
  `TauCeti.AlgebraicGeometry.ratPolyLocX_strict_jump_counterexample`,
  `TauCeti.AlgebraicGeometry.not_injective_of_degenerate_residue_lift`
-/

@[expose] public section

open CategoryTheory Limits
open scoped _root_.AlgebraicGeometry PaperLib.AlgebraicGeometry.Curves

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

namespace PrestableFamily

/-- Canonical structure morphism making the generic fiber of
$\pi : \mathcal{X} \to \mathrm{Spec}(R)$ a scheme over $\mathrm{Spec}(\mathrm{Frac}(R))$. -/
noncomputable scoped instance instOverGenericFiber
    (R : Type u) [CommRing R] {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec (.of R)) :
    (genericFiber R (FractionRing R) π).left.Over (Spec (.of (FractionRing R))) :=
  ⟨(genericFiber R (FractionRing R) π).hom⟩

/-- Canonical structure morphism making the special fiber of
$\pi : \mathcal{X} \to \mathrm{Spec}(R)$ a scheme over $\mathrm{Spec}(\kappa(R))$. -/
noncomputable scoped instance instOverSpecialFiber
    (R : Type u) [CommRing R] [IsLocalRing R] {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec (.of R)) :
    (specialFiber R π).left.Over (Spec (.of (IsLocalRing.ResidueField R))) :=
  ⟨(specialFiber R π).hom⟩

end PrestableFamily

open scoped PrestableFamily

/-! ### Section 1: standard Lean axioms Langton Specialization and Hartshorne–Hirschowitz
Megatheorem -/

section SpecializationAndSmoothing

/-- **Grothendieck–Langton–Maruyama DVR subbundle extension** (Grothendieck 1961 *FGA*;
Langton 1975 *Ann. of Math.* 101; Maruyama 1977 *J. Math. Kyoto Univ.* 17):
for a rank-$r$ vector bundle $\mathcal{E}$ on a prestable curve family $\pi : \mathcal{X} \to
\mathrm{Spec}(R)$ over a discrete valuation ring $R$ with regular proper generic fiber
$\mathcal{X}_\eta$ over $K = \mathrm{Frac}(R)$ and regular proper special fiber $\mathcal{X}_0$
over $\kappa = \kappa(R)$:

1. **Flat degree invariance**: $\deg_K(\mathcal{E}_\eta) = \deg_\kappa(\mathcal{E}_0)$.
2. **Quot specialization and saturation**: every monomorphism $i_\eta : F_\eta \hookrightarrow
   \mathcal{E}_\eta$ from a rank-$s$ locally free sheaf ($0 < s < r$) specializes to a
   saturated special-fiber subbundle $i_0 : F_0 \hookrightarrow \mathcal{E}_0$ of rank $s$ with
   non-negative torsion saturation defect $c \in \mathbb{N}$ satisfying
   $\deg_K(F_\eta) = \deg_\kappa(F_0) - c$. -/
theorem langton_dvr_subbundle_extension
    (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
    [∀ y : CodimensionOnePoint (specialFiber R π).left,
      IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)]
    {r : ℕ} (ℰ : FixedRank 𝒳 r) :
    ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).vectorBundleDegree
        (FractionRing R) =
      ((FixedRank.pullback (specialFiberι R π)).obj ℰ).vectorBundleDegree
        (IsLocalRing.ResidueField R) ∧
    ∀ (s : ℕ), 0 < s → s < r →
      ∀ (Fη : FixedRank (genericFiber R (FractionRing R) π).left s)
        (iη : Fη.obj.obj ⟶
          ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).obj.obj)
        [Mono iη],
      ∃ (F0 : FixedRank (specialFiber R π).left s)
        (i0 : F0.obj.obj ⟶ ((FixedRank.pullback (specialFiberι R π)).obj ℰ).obj.obj)
        (c : ℕ),
        Mono i0 ∧
        Fη.vectorBundleDegree (FractionRing R) =
          F0.vectorBundleDegree (IsLocalRing.ResidueField R) - (c : ℤ) :=
  langton_dvr_subbundle_extension_aux R π rfl rfl ℰ

/-- **Hartshorne–Hirschowitz unobstructed nodal curve smoothing** (Hartshorne–Hirschowitz 1985
*Ann. Sci. ÉNS* 18; Sernesi 1984 *Invent. Math.* 75):
over an algebraically closed field $k$, every unobstructed non-degenerate prestable curve
$i : X \hookrightarrow \mathbb{P}^r_k$ ($r \ge 3$) of degree $d$ and arithmetic genus $g$ admits
a flat projective DVR smoothing $\pi : \mathcal{X} \to \mathrm{Spec}(R)$ with
$I : \mathcal{X} \hookrightarrow \mathbb{P}^r_R$ over $\mathrm{Spec}(R)$, residue field
$e_\kappa : \kappa(R) \simeq k$, special fiber $\mathcal{X}_0 \cong X$ compatibly with $e_\kappa$,
and smooth proper generic fiber $\mathcal{X}_\eta$ over $\mathrm{Frac}(R)$ of genus $g$ equipped
with an unobstructed non-degenerate degree-$d$ closed immersion
$i_\eta : \mathcal{X}_\eta \hookrightarrow \mathbb{P}^r_{\mathrm{Frac}(R)}$. -/
theorem hartshorneHirschowitz_nodal_smoothing
    (k : Type u) [Field k] [IsAlgClosed k]
    {r : ℕ} (hr : 3 ≤ r) (d : ℤ) (g : ℕ)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]
    (hg : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 = 1 - (g : ℤ))
    {i : X ⟶ projectiveSpace k r}
    (hnd : IsNonDegenerateProjectiveEmbedding k r d i)
    (hunob : IsUnobstructedInProjectiveSpace k r i) :
    ∃ (R : CommRingCat.{u}) (hDom : IsDomain R) (hDVR : IsDiscreteValuationRing R),
      have _ : IsDomain R := hDom
      have _ : IsDiscreteValuationRing R := hDVR
      ∃ (eκ : IsLocalRing.ResidueField R ≃+* k)
        (𝒳 : Scheme.{u}) (π : 𝒳 ⟶ Spec (.of R)),
        PrestableFamily π ∧
        let _ : 𝒳.Over (Spec (.of R)) := ⟨π⟩
        ∃ (I : 𝒳 ⟶ projectiveSpace R r),
          IsClosedImmersion I ∧ I.IsOver (Spec (.of R)) ∧
          (∃ e₀ : (specialFiber R π).left ≅ X,
            e₀.hom ≫ (X ↘ Spec (.of k)) =
              (specialFiber R π).hom ≫ Spec.map (CommRingCat.ofHom eκ.symm.toRingHom)) ∧
          ∃ (hη_curve : (genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)),
            have _ := hη_curve
            ∃ (hη_dvr : ∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
                IsDiscreteValuationRing
                  ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)),
              have _ := hη_dvr
              have _ := finiteDimensional_cohomology_one_trivial_of_isProper (FractionRing R)
                (Scheme.IsCurveOver.topologicalKrullDim_eq_one
                  (X := (genericFiber R (FractionRing R) π).left) (FractionRing R))
              (genericFiber R (FractionRing R) π).left.genus (FractionRing R) = g ∧
              ∃ (iη : (genericFiber R (FractionRing R) π).left ⟶
                  projectiveSpace (FractionRing R) r),
                IsNonDegenerateProjectiveEmbedding (FractionRing R) r d iη ∧
                IsUnobstructedInProjectiveSpace (FractionRing R) r iη :=
  BrillNoetherModuli.hartshorneHirschowitz_nodal_smoothing_proof k hr d g hg hnd hunob

end SpecializationAndSmoothing

/-! ### Section 2: Corollaries of Langton–Maruyama Quot Specialization -/

section LangtonCorollaries

variable (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
  {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R) [PrestableFamily π]
  [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
  [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
    IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
  [(specialFiber R π).left.IsCurveOver (IsLocalRing.ResidueField R)]
  [∀ y : CodimensionOnePoint (specialFiber R π).left,
    IsDiscreteValuationRing ((specialFiber R π).left.presheaf.stalk y.1)]
  {r : ℕ} (ℰ : FixedRank 𝒳 r)

/-- **Langton–Maruyama flat slope invariance and slope specialization inequality**: across a
prestable DVR family with regular proper fibers,
$\mu_K(\mathcal{E}_\eta) = \mu_\kappa(\mathcal{E}_0)$ and every proper non-zero subbundle
$F_\eta \hookrightarrow \mathcal{E}_\eta$ specializes to a special-fiber subbundle
$F_0 \hookrightarrow \mathcal{E}_0$ with saturation defect $c \in \mathbb{N}$ satisfying
$\mu_K(F_\eta) = \mu_\kappa(F_0) - c / s \le \mu_\kappa(F_0)$. -/
theorem langton_dvr_nodal_slope_ineq {s : ℕ} (hs : 0 < s) (hsr : s < r)
    (Fη : FixedRank (genericFiber R (FractionRing R) π).left s)
    (iη : Fη.obj.obj ⟶
      ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).obj.obj)
    [Mono iη] :
    ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).mumfordSlope
        (FractionRing R) =
      ((FixedRank.pullback (specialFiberι R π)).obj ℰ).mumfordSlope
        (IsLocalRing.ResidueField R) ∧
    ∃ (F0 : FixedRank (specialFiber R π).left s)
      (i0 : F0.obj.obj ⟶ ((FixedRank.pullback (specialFiberι R π)).obj ℰ).obj.obj)
      (c : ℕ),
      Mono i0 ∧
      Fη.mumfordSlope (FractionRing R) =
        F0.mumfordSlope (IsLocalRing.ResidueField R) - (c : ℚ) / (s : ℚ) ∧
      Fη.mumfordSlope (FractionRing R) ≤ F0.mumfordSlope (IsLocalRing.ResidueField R) := by
  obtain ⟨hdegE, hspec⟩ := langton_dvr_subbundle_extension R π ℰ
  obtain ⟨F0, i0, c, hi0, hdeg⟩ := hspec s hs hsr Fη iη
  refine ⟨by rw [FixedRank.mumfordSlope_def, FixedRank.mumfordSlope_def, hdegE],
    F0, i0, c, hi0, ?_, ?_⟩
  · rw [FixedRank.mumfordSlope_def, FixedRank.mumfordSlope_def, hdeg]; push_cast; rw [sub_div]
  · rw [FixedRank.mumfordSlope_def, FixedRank.mumfordSlope_def, hdeg]; push_cast
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℚ) c])
      (Nat.cast_nonneg s)

/-- **DVR openness of Mumford semistability**: if the special fiber $\mathcal{E}_0$ is Mumford
semistable, then the generic fiber $\mathcal{E}_\eta$ is Mumford semistable. -/
theorem isMumfordSemistable_genericFiber_of_specialFiber
    (h0_ss : ((FixedRank.pullback (specialFiberι R π)).obj ℰ).IsMumfordSemistable
      (IsLocalRing.ResidueField R)) :
    ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).IsMumfordSemistable
        (FractionRing R) := by
  obtain ⟨hdegE, hspec⟩ := langton_dvr_subbundle_extension R π ℰ
  refine ⟨h0_ss.1, fun s hs Fη iη _ ↦ ?_⟩
  rcases lt_or_eq_of_le (FixedRank.mono_rank_le iη) with hsr | rfl
  · obtain ⟨F0, i0, c, hi0, hdegF⟩ := hspec s hs hsr Fη iη
    have hdet0 := h0_ss.2 s hs F0 i0
    rw [FixedRank.mumfordSlopeDet_def] at hdet0 ⊢; rw [hdegE, hdegF]
    have : (0 : ℤ) ≤ (c : ℤ) * (r : ℤ) := mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg r)
    nlinarith
  · have hle := FixedRank.vectorBundleDegree_le_of_mono_of_isCurveOver (FractionRing R) iη
    rw [FixedRank.mumfordSlopeDet_def]; nlinarith

/-- **DVR openness of Mumford stability**: if the special fiber $\mathcal{E}_0$ is Mumford stable,
then the generic fiber $\mathcal{E}_\eta$ is Mumford stable. -/
theorem isMumfordStable_genericFiber_of_specialFiber
    (h0_st : ((FixedRank.pullback (specialFiberι R π)).obj ℰ).IsMumfordStable
      (IsLocalRing.ResidueField R)) :
    ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).IsMumfordStable
        (FractionRing R) := by
  refine ⟨isMumfordSemistable_genericFiber_of_specialFiber R π ℰ h0_st.1,
    fun s hs hsr Fη iη _ ↦ ?_⟩
  obtain ⟨hdegE, hspec⟩ := langton_dvr_subbundle_extension R π ℰ
  obtain ⟨F0, i0, c, hi0, hdegF⟩ := hspec s hs hsr Fη iη
  have hdet0 := h0_st.2 s hs hsr F0 i0
  rw [FixedRank.mumfordSlopeDet_def] at hdet0 ⊢; rw [hdegE, hdegF]
  have : (0 : ℤ) ≤ (c : ℤ) * (r : ℤ) := mul_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg r)
  nlinarith

/-- **Equal-slope saturation rigidity**: if the special fiber $\mathcal{E}_0$ is Mumford
semistable and a proper non-zero generic subbundle $F_\eta \hookrightarrow \mathcal{E}_\eta$
satisfies $\mu_K(\mathcal{E}_\eta) \le \mu_K(F_\eta)$, then $F_\eta$ specializes with zero
saturation defect ($c = 0$) to a special-fiber subbundle $F_0 \hookrightarrow \mathcal{E}_0$ with
$\deg_\kappa(F_0) = \deg_K(F_\eta)$ and $\mu_\kappa(F_0) = \mu_\kappa(\mathcal{E}_0)$. -/
theorem langton_dvr_equal_slope_rigidity
    (h0_ss : ((FixedRank.pullback (specialFiberι R π)).obj ℰ).IsMumfordSemistable
      (IsLocalRing.ResidueField R))
    {s : ℕ} (hs : 0 < s) (hsr : s < r)
    (Fη : FixedRank (genericFiber R (FractionRing R) π).left s)
    (iη : Fη.obj.obj ⟶
      ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).obj.obj) [Mono iη]
    (hge : ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).mumfordSlope
      (FractionRing R) ≤ Fη.mumfordSlope (FractionRing R)) :
    ∃ (F0 : FixedRank (specialFiber R π).left s)
      (i0 : F0.obj.obj ⟶ ((FixedRank.pullback (specialFiberι R π)).obj ℰ).obj.obj),
      Mono i0 ∧
      F0.vectorBundleDegree (IsLocalRing.ResidueField R) =
        Fη.vectorBundleDegree (FractionRing R) ∧
      F0.mumfordSlope (IsLocalRing.ResidueField R) =
        ((FixedRank.pullback (specialFiberι R π)).obj ℰ).mumfordSlope
          (IsLocalRing.ResidueField R) := by
  obtain ⟨hdegE, hspec⟩ := langton_dvr_subbundle_extension R π ℰ
  obtain ⟨F0, i0, c, hi0, hdegF⟩ := hspec s hs hsr Fη iη
  have hμE : ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).mumfordSlope
      (FractionRing R) =
      ((FixedRank.pullback (specialFiberι R π)).obj ℰ).mumfordSlope
        (IsLocalRing.ResidueField R) := by
    rw [FixedRank.mumfordSlope_def, FixedRank.mumfordSlope_def, hdegE]
  have hμF0_le := h0_ss.mumfordSlope_le_of_mono hs i0
  have hμFη_eq : Fη.mumfordSlope (FractionRing R) =
      F0.mumfordSlope (IsLocalRing.ResidueField R) - (c : ℚ) / (s : ℚ) := by
    rw [FixedRank.mumfordSlope_def, FixedRank.mumfordSlope_def, hdegF]; push_cast; rw [sub_div]
  have hcs_nonneg : (0 : ℚ) ≤ (c : ℚ) / (s : ℚ) :=
    div_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg s)
  have hc_zero : c = 0 := Nat.cast_eq_zero.mp <|
    (div_eq_zero_iff.mp (by linarith : (c : ℚ) / (s : ℚ) = 0)).resolve_right
      (Nat.cast_ne_zero.mpr hs.ne')
  exact ⟨F0, i0, hi0, by omega, by linarith⟩

end LangtonCorollaries

/-! ### Section 3: Corollaries of Hartshorne–Hirschowitz Nodal Curve Smoothing -/

section HartshorneHirschowitzCorollaries

variable (k : Type u) [Field k] [IsAlgClosed k]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [PrestableFamily (X ↘ Spec (.of k))]

/-- **Unobstructed nodal-union smoothing in $\mathbb{P}^r$ ($r \ge 3$)**: an unobstructed
non-degenerate nodal union of degree $d_1 + d_2$ and arithmetic genus $g_1 + g_2 + \delta - 1$
($\delta \ge 1$) in $\mathbb{P}^r_k$ smooths over a DVR $R$ with residue field $k$ to a regular
proper curve $C \in \mathrm{RegularProperCurveCat}(\mathrm{Frac}(R))$ of genus
$\mathrm{nodalUnionGenus}(g_1, g_2, \delta)$ and degree $d_1 + d_2$ in
$\mathbb{P}^r_{\mathrm{Frac}(R)}$, matching expected Hilbert dimension and normal degree
(in particular $4(d_1 + d_2)$ and $4(d_1 + d_2) + 2(g_1 + g_2 + \delta - 1) - 2$ for $r = 3$). -/
theorem hartshorneHirschowitz_nodal_union_smoothing
    {r : ℕ} (hr : 3 ≤ r) (g₁ g₂ : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) (d₁ d₂ : ℤ)
    (hg : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 =
      1 - nodalUnionGenus (g₁ : ℤ) (g₂ : ℤ) (δ : ℤ))
    {i : X ⟶ projectiveSpace k r} (hnd : IsNonDegenerateProjectiveEmbedding k r (d₁ + d₂) i)
    (hunob : IsUnobstructedInProjectiveSpace k r i) :
    ∃ (R : CommRingCat.{u}) (hDom : IsDomain R) (hDVR : IsDiscreteValuationRing R),
      have _ := hDom; have _ := hDVR
      Nonempty (IsLocalRing.ResidueField R ≃+* k) ∧
      ∃ (C : RegularProperCurveCat (FractionRing R))
        (iη : C.toScheme ⟶ projectiveSpace (FractionRing R) r),
        (C.toScheme.genus (FractionRing R) : ℤ) =
          nodalUnionGenus (g₁ : ℤ) (g₂ : ℤ) (δ : ℤ) ∧
        hilbertCurveExpectedDim (C.toScheme.genus (FractionRing R) : ℤ) (r : ℤ) (d₁ + d₂) =
          ((r : ℤ) + 1) * (d₁ + d₂) -
            ((r : ℤ) - 3) * (nodalUnionGenus (g₁ : ℤ) (g₂ : ℤ) (δ : ℤ) - 1) ∧
        normalBundleExpectedDeg (C.toScheme.genus (FractionRing R) : ℤ) (r : ℤ) (d₁ + d₂) =
          ((r : ℤ) + 1) * (d₁ + d₂) +
            2 * nodalUnionGenus (g₁ : ℤ) (g₂ : ℤ) (δ : ℤ) - 2 ∧
        IsNonDegenerateProjectiveEmbedding (FractionRing R) r (d₁ + d₂) iη ∧
        IsUnobstructedInProjectiveSpace (FractionRing R) r iη := by
  let g : ℕ := g₁ + g₂ + δ - 1
  have hg_cast : (g : ℤ) = nodalUnionGenus (g₁ : ℤ) (g₂ : ℤ) (δ : ℤ) := by
    rw [nodalUnionGenus_def]; dsimp [g]; omega
  obtain ⟨R, hDom, hDVR, eκ, _, π, _, _, _, _, _, hη_curve, hη_dvr,
      hC_g, iη, hi_nd, hi_unob⟩ :=
    hartshorneHirschowitz_nodal_smoothing k hr (d₁ + d₂) g (hg.trans (by rw [hg_cast])) hnd hunob
  have : IsDomain R := hDom; have : IsDiscreteValuationRing R := hDVR
  have : (genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R) := hη_curve
  have : ∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1) :=
    hη_dvr
  let C := RegularProperCurveCat.of (k := FractionRing R) (genericFiber R (FractionRing R) π).left
  have hC_int : (C.toScheme.genus (FractionRing R) : ℤ) =
      nodalUnionGenus (g₁ : ℤ) (g₂ : ℤ) (δ : ℤ) := by
    change ((genericFiber R (FractionRing R) π).left.genus (FractionRing R) : ℤ) = _
    rw [hC_g, hg_cast]
  exact ⟨R, hDom, hDVR, ⟨eκ⟩, C, iη, hC_int, by rw [hC_int, hilbertCurveExpectedDim_def],
    by rw [hC_int, normalBundleExpectedDeg_def], hi_nd, hi_unob⟩

end HartshorneHirschowitzCorollaries

/-! ### Section 4: Base-Case (under standard Lean axioms) Witnesses and Sharpness Counterexamples -/

section StandardAxiomsWitnessesAndCounterexamples

open scoped TensorProduct

/-- Nodal adjusted slope `μ - codim_U(U ⊓ V) / r ∈ ℚ` for `μ : ℚ`, `r : ℕ`, and `U, V ≤ E`. -/
noncomputable def nodalAdjustedSlope {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    (μ : ℚ) (r : ℕ) (U V : Submodule K E) : ℚ :=
  μ - (PaperLib.Submodule.relInterCodim U V : ℚ) / (r : ℚ)

private lemma nodalAdjustedSlope_def {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    (μ : ℚ) (r : ℕ) (U V : Submodule K E) :
    nodalAdjustedSlope μ r U V = μ - (PaperLib.Submodule.relInterCodim U V : ℚ) / (r : ℚ) := rfl

private lemma baseChange_injective_of_leftInverse {R F U M : Type*} [CommRing R] [CommRing F]
    [Algebra R F] [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
    {f : U →ₗ[R] M} (hf : ∃ f' : M →ₗ[R] U, f'.comp f = LinearMap.id) :
    Function.Injective (f.baseChange F) := by
  obtain ⟨f', hf'⟩ := hf; refine Function.LeftInverse.injective (g := f'.baseChange F) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hf', LinearMap.baseChange_id,
    LinearMap.id_apply]

private lemma baseChange_surjective_of_rightInverse {R F M Q : Type*} [CommRing R] [CommRing F]
    [Algebra R F] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    {g : M →ₗ[R] Q} (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id) :
    Function.Surjective (g.baseChange F) := by
  obtain ⟨g', hg'⟩ := hg
  refine Function.RightInverse.surjective (g := g'.baseChange F) fun y ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg', LinearMap.baseChange_id,
    LinearMap.id_apply]

private lemma relInterCodim_range_ker_baseChange_eq {R : Type*} [CommRing R] (F : Type*) [Field F]
    [Algebra R F] {U M Q : Type*} [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] (f : U →ₗ[R] M) {g : M →ₗ[R] Q}
    (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id) :
    PaperLib.Submodule.relInterCodim
        (LinearMap.range (f.baseChange F)) (LinearMap.ker (g.baseChange F)) =
      Module.finrank F (LinearMap.range ((g.comp f).baseChange F)) := by
  let fF := f.baseChange F; let gF := g.baseChange F
  let eQ : ((F ⊗[R] M) ⧸ LinearMap.ker gF) ≃ₗ[F] (F ⊗[R] Q) :=
    gF.quotKerEquivOfSurjective (baseChange_surjective_of_rightInverse hg)
  rw [PaperLib.Submodule.relInterCodim_eq_finrank_range]
  have hmap : Submodule.map (eQ : ((F ⊗[R] M) ⧸ LinearMap.ker gF) →ₗ[F] (F ⊗[R] Q))
      (LinearMap.range ((Submodule.mkQ (LinearMap.ker gF)).comp (LinearMap.range fF).subtype)) =
      LinearMap.range ((g.comp f).baseChange F) := by
    rw [LinearMap.baseChange_comp]; ext z; constructor
    · rintro ⟨_, ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨Submodule.Quotient.mk (fF u), ⟨⟨fF u, ⟨u, rfl⟩⟩, rfl⟩, rfl⟩
  exact (eQ.ofSubmodules _ _ hmap).finrank_eq

private lemma finrank_baseChange_eq_finrank (R F P : Type*) [CommRing R] [Nontrivial R]
    [Field F] [Algebra R F] [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P] :
    Module.finrank F (F ⊗[R] P) = Module.finrank R P := by
  let b := Module.Free.chooseBasis R P
  have : Fintype (Module.Free.ChooseBasisIndex R P) := Module.Free.ChooseBasisIndex.fintype R P
  rw [Module.finrank_eq_card_basis (b.baseChange F), Module.finrank_eq_card_basis b]

private lemma baseChange_mulLeft_apply {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (t : R) (z : F ⊗[R] R) : (LinearMap.mulLeft R t).baseChange F z = algebraMap R F t • z := by
  induction z using TensorProduct.inductionOn with
  | tmul c r =>
    simp only [LinearMap.baseChange_tmul, LinearMap.mulLeft_apply]
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul',
      smul_eq_mul]
  | add x y hx hy => rw [map_add, smul_add, hx, hy]

/-- **Upper semicontinuity of nodal adjusted slopes** for `μ ∈ ℚ` and `0 < r`. -/
theorem nodalAdjustedSlope_baseChange_fractionRing_le_residueField
    {R U M Q : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [Module.Free R Q] [Module.Finite R Q]
    (μ : ℚ) {r : ℕ} (hr : 0 < r)
    (f : U →ₗ[R] M) {g : M →ₗ[R] Q} (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id) :
    nodalAdjustedSlope μ r
        (LinearMap.range (f.baseChange (FractionRing R)))
        (LinearMap.ker (g.baseChange (FractionRing R))) ≤
      nodalAdjustedSlope μ r
        (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)))
        (LinearMap.ker (g.baseChange (IsLocalRing.ResidueField R))) := by
  rw [nodalAdjustedSlope_def, nodalAdjustedSlope_def, sub_le_sub_iff_left,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hr), Nat.cast_le]
  exact PaperLib.ValuationRing.relInterCodim_baseChange_residueField_le_fractionRing f hg

/-- The principal ideal `(X) ⊂ ℚ[X]` generated by the indeterminate `X` is prime. -/
local instance instPrimeSpanXRat :
    (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))).IsPrime :=
  Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr Polynomial.prime_X

/-- The local ring `ℚ[X]_{(X)}` at the prime ideal `(X) ⊂ ℚ[X]`. -/
abbrev RatPolyLocX : Type :=
  Localization.AtPrime (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))

/-- `ℚ[X]_{(X)}` is a discrete valuation ring (and hence a valuation domain). -/
local instance instIsDiscreteValuationRingRatPolyLocX : IsDiscreteValuationRing RatPolyLocX :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial ℚ)
    (fun h ↦ Polynomial.X_ne_zero (Ideal.span_singleton_eq_bot.mp h)) RatPolyLocX

/-- Split subbundle inclusion `R →ₗ[R] R × R` sending `r ↦ (r, X * r)` over `R = ℚ[X]_{(X)}`. -/
noncomputable def ratPolyLineMap : RatPolyLocX →ₗ[RatPolyLocX] RatPolyLocX × RatPolyLocX :=
  (LinearMap.id : RatPolyLocX →ₗ[RatPolyLocX] RatPolyLocX).prod
    (LinearMap.mulLeft RatPolyLocX (algebraMap (Polynomial ℚ) RatPolyLocX Polynomial.X))

/-- Evaluation of `ratPolyLineMap` on `r : RatPolyLocX`. -/
@[simp, grind =] lemma ratPolyLineMap_apply (r : RatPolyLocX) :
    ratPolyLineMap r = (r, algebraMap (Polynomial ℚ) RatPolyLocX Polynomial.X * r) := rfl

/-- Second-coordinate projection `R × R →ₗ[R] R`, `(x, y) ↦ y`, with kernel `R · (1, 0)`. -/
noncomputable def ratPolySndProj : RatPolyLocX × RatPolyLocX →ₗ[RatPolyLocX] RatPolyLocX :=
  LinearMap.snd RatPolyLocX RatPolyLocX RatPolyLocX

/-- Evaluation of `ratPolySndProj` on `(x, y)`. -/
@[simp, grind =] lemma ratPolySndProj_apply (p : RatPolyLocX × RatPolyLocX) :
    ratPolySndProj p = p.2 := rfl

private lemma finrank_inf_add_finrank_mulLeft_ratPolyLocX (F : Type*) [Field F]
    [Algebra RatPolyLocX F] :
    Module.finrank F ↥(LinearMap.range (ratPolyLineMap.baseChange F) ⊓
        LinearMap.ker (ratPolySndProj.baseChange F)) +
      Module.finrank F (LinearMap.range ((LinearMap.mulLeft RatPolyLocX
        (algebraMap (Polynomial ℚ) RatPolyLocX Polynomial.X)).baseChange F)) = 1 := by
  have hsplit₁ : ∃ f' : RatPolyLocX × RatPolyLocX →ₗ[RatPolyLocX] RatPolyLocX,
      f'.comp ratPolyLineMap = LinearMap.id :=
    ⟨LinearMap.fst _ _ _, by ext; simp⟩
  have hsplit₂ : ∃ g' : RatPolyLocX →ₗ[RatPolyLocX] RatPolyLocX × RatPolyLocX,
      ratPolySndProj.comp g' = LinearMap.id :=
    ⟨LinearMap.inr _ _ _, by ext; simp⟩
  have hcomp : ratPolySndProj.comp ratPolyLineMap =
      LinearMap.mulLeft RatPolyLocX (algebraMap (Polynomial ℚ) RatPolyLocX Polynomial.X) := by
    ext; simp
  have hsum := PaperLib.Submodule.finrank_inf_add_relInterCodim
    (LinearMap.range (ratPolyLineMap.baseChange F)) (LinearMap.ker (ratPolySndProj.baseChange F))
  rw [relInterCodim_range_ker_baseChange_eq F ratPolyLineMap hsplit₂, hcomp,
    LinearMap.finrank_range_of_inj (baseChange_injective_of_leftInverse hsplit₁),
    finrank_baseChange_eq_finrank RatPolyLocX F RatPolyLocX, Module.finrank_self] at hsum
  exact hsum

/-- Generic-fiber transversality over `Frac(ℚ[X]_{(X)})`: the generic lines spanned by `(1, X)` and
`(1, 0)` intersect in dimension `0`. -/
theorem finrank_inf_ratPolyLocX_fractionRing :
    Module.finrank (FractionRing RatPolyLocX)
      ↥(LinearMap.range (ratPolyLineMap.baseChange (FractionRing RatPolyLocX)) ⊓
        LinearMap.ker (ratPolySndProj.baseChange (FractionRing RatPolyLocX))) = 0 := by
  set t : RatPolyLocX := algebraMap (Polynomial ℚ) RatPolyLocX Polynomial.X
  have ht0 : t ≠ 0 := fun h ↦ Polynomial.X_ne_zero <| IsLocalization.injective _
    (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))).primeCompl_le_nonZeroDivisors
    (h.trans (map_zero _).symm)
  have htK : algebraMap RatPolyLocX (FractionRing RatPolyLocX) t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective RatPolyLocX (FractionRing RatPolyLocX))).mpr ht0
  have hsurj : Function.Surjective
      ((LinearMap.mulLeft RatPolyLocX t).baseChange (FractionRing RatPolyLocX)) := fun z ↦
    ⟨(algebraMap RatPolyLocX (FractionRing RatPolyLocX) t)⁻¹ • z, by
      rw [baseChange_mulLeft_apply, smul_smul, mul_inv_cancel₀ htK, one_smul]⟩
  have hsum := finrank_inf_add_finrank_mulLeft_ratPolyLocX (FractionRing RatPolyLocX)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    finrank_baseChange_eq_finrank RatPolyLocX (FractionRing RatPolyLocX) RatPolyLocX,
    Module.finrank_self] at hsum
  omega

/-- Special-fiber coincidence over `κ(ℚ[X]_{(X)}) ≅ ℚ`: at `X = 0`, the lines spanned by `(1, X)`
and `(1, 0)` coincide and intersect in dimension `1`. -/
theorem finrank_inf_ratPolyLocX_residueField :
    Module.finrank (IsLocalRing.ResidueField RatPolyLocX)
      ↥(LinearMap.range (ratPolyLineMap.baseChange (IsLocalRing.ResidueField RatPolyLocX)) ⊓
        LinearMap.ker (ratPolySndProj.baseChange (IsLocalRing.ResidueField RatPolyLocX))) = 1 := by
  set t : RatPolyLocX := algebraMap (Polynomial ℚ) RatPolyLocX Polynomial.X
  have hmem : t ∈ IsLocalRing.maximalIdeal RatPolyLocX := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  have ht0 : algebraMap RatPolyLocX (IsLocalRing.ResidueField RatPolyLocX) t = 0 := by
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]; exact hmem
  have hzero : (LinearMap.mulLeft RatPolyLocX t).baseChange
      (IsLocalRing.ResidueField RatPolyLocX) = 0 :=
    LinearMap.ext fun z ↦ by rw [baseChange_mulLeft_apply, ht0, zero_smul, LinearMap.zero_apply]
  have hsum := finrank_inf_add_finrank_mulLeft_ratPolyLocX (IsLocalRing.ResidueField RatPolyLocX)
  rw [hzero, LinearMap.range_zero, finrank_bot, add_zero] at hsum; exact hsum

/-- **Under standard Lean axioms, equal-slope defect vanishing**: if $d_\eta = d_0 - c$ ($c \in
\mathbb{N}$) and
$d_\eta / s = d_0 / s$ for positive rank $s > 0$, then $c = 0$ and $d_\eta = d_0$. -/
theorem nodeDefect_eq_zero_of_equal_slope {s : ℕ} (hs : 0 < s) {dη d0 : ℤ} {c : ℕ}
    (hdeg : dη = d0 - (c : ℤ)) (hslope : (dη : ℚ) / (s : ℚ) = (d0 : ℚ) / (s : ℚ)) :
    c = 0 ∧ dη = d0 := by
  have hd : dη = d0 := Int.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.mpr hs.ne')).mp hslope)
  exact ⟨by omega, hd⟩

/-- **Base case (under standard Lean axioms) 1 (rank $r = 1$ stability openness)**: for a rank-$1$
bundle $\mathcal{E}$
on any family $\pi : \mathcal{X} \to \mathrm{Spec}(R)$ over an integral domain $R$ whose
generic fiber $\mathcal{X}_\eta$ is a regular proper curve, the generic restriction
$\mathcal{E}_\eta$ is unconditionally Mumford stable under standard Lean axioms. -/
theorem langton_rank_one_trivial_baseCase
    (R : CommRingCat.{u}) [IsDomain R]
    {𝒳 : Scheme.{u}} (π : 𝒳 ⟶ Spec R)
    [(genericFiber R (FractionRing R) π).left.IsCurveOver (FractionRing R)]
    [∀ y : CodimensionOnePoint (genericFiber R (FractionRing R) π).left,
      IsDiscreteValuationRing ((genericFiber R (FractionRing R) π).left.presheaf.stalk y.1)]
    (ℰ : FixedRank 𝒳 1) :
    ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ).IsMumfordStable
        (FractionRing R) := by
  let Xη := (genericFiber R (FractionRing R) π).left
  have := TauCeti.AlgebraicGeometry.relativeDimensionLE_one_of_isCurveOver
    (FractionRing R) (X := Xη)
  have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver
    (FractionRing R) (X := Xη) 0
  have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver
    (FractionRing R) (X := Xη) 1
  exact FixedRank.isMumfordStable_one (FractionRing R)
    ((FixedRank.pullback (genericFiberι R (FractionRing R) π)).obj ℰ)

private lemma ratPolyLocX_uniformizer_ne_zero :
    algebraMap (Polynomial ℚ) RatPolyLocX Polynomial.X ≠ 0 :=
  fun h ↦ Polynomial.X_ne_zero <| IsLocalization.injective _
    (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))).primeCompl_le_nonZeroDivisors
    (h.trans (map_zero _).symm)

private lemma ratPolyLocX_residue_uniformizer :
    IsLocalRing.residue RatPolyLocX
      (algebraMap (Polynomial ℚ) RatPolyLocX Polynomial.X) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)

/-- **Base case (under standard Lean axioms) 2a (concrete DVR nodal-adjusted slope specialization
over
$\mathbb{Q}[X]_{(X)}$)**: for any rational slope $\mu$ and rank $r > 0$, the nodal-adjusted slope
of the moving line $(1, X)$ relative to $(1, 0)$ over $\mathbb{Q}[X]_{(X)}$ satisfies the
generic-to-special specialization inequality. -/
theorem ratPolyLocX_nodalAdjustedSlope_baseCase (μ : ℚ) {r : ℕ} (hr : 0 < r) :
    let R := RatPolyLocX
    nodalAdjustedSlope μ r
        (LinearMap.range (ratPolyLineMap.baseChange (FractionRing R)))
        (LinearMap.ker (ratPolySndProj.baseChange (FractionRing R))) ≤
      nodalAdjustedSlope μ r
        (LinearMap.range (ratPolyLineMap.baseChange (IsLocalRing.ResidueField R)))
        (LinearMap.ker (ratPolySndProj.baseChange (IsLocalRing.ResidueField R))) :=
  nodalAdjustedSlope_baseChange_fractionRing_le_residueField μ hr
    ratPolyLineMap ⟨LinearMap.inr _ _ _, by ext; simp⟩

/-- **Base case (under standard Lean axioms) 2b (concrete DVR hyperplane-lift injectivity over
$\mathbb{Q}[X]_{(X)}$)**:
the non-trivial unipotent shear $(a, b) \mapsto (a + X b, b)$ on $\mathbb{Q}[X]_{(X)}^2$ reduces
modulo $(X)$ to the identity on $\kappa^2$, hence is injective by
`IsDiscreteValuationRing.injective_of_residue_comp_injective`. -/
theorem dvr_hyperplaneLift_baseCase :
    let R := RatPolyLocX
    let t : R := algebraMap (Polynomial ℚ) R Polynomial.X
    let φ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
      { toFun := fun v i ↦ if i = 0 then v 0 + t * v 1 else v 1
        map_add' := fun u v ↦ by funext i; dsimp; split_ifs <;> ring
        map_smul' := fun c v ↦ by funext i; dsimp; split_ifs <;> ring }
    φ ≠ LinearMap.id ∧ Function.Injective φ := by
  intro R t φ
  refine ⟨fun hid ↦ ?_, ?_⟩
  · have h0 :=
      congr_fun (LinearMap.congr_fun hid (fun i : Fin 2 ↦ if i = 1 then (1 : R) else 0)) 0
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, ite_true,
      Fin.zero_ne_one, ite_false, zero_add, mul_one] at h0
    exact ratPolyLocX_uniformizer_ne_zero h0
  · let κ := IsLocalRing.ResidueField R
    refine IsDiscreteValuationRing.injective_of_residue_comp_injective
      (ψ := (LinearMap.id : (Fin 2 → κ) →ₗ[κ] (Fin 2 → κ))) ?_ Function.injective_id
    intro v i; fin_cases i
    · dsimp [φ]; rw [map_add, map_mul, ratPolyLocX_residue_uniformizer, zero_mul, add_zero]
    · rfl

private lemma finrank_range_ratPolyLineMap (F : Type*) [Field F]
    [Algebra RatPolyLocX F] :
    Module.finrank F (LinearMap.range (ratPolyLineMap.baseChange F)) = 1 := by
  have hinj : Function.Injective (ratPolyLineMap.baseChange F) := by
    refine Function.LeftInverse.injective (g := (LinearMap.fst _ _ _).baseChange F) fun x ↦ ?_
    have hcomp : (LinearMap.fst RatPolyLocX RatPolyLocX RatPolyLocX).comp ratPolyLineMap =
        LinearMap.id := by ext; simp [ratPolyLineMap_apply]
    change ((LinearMap.fst _ _ _).baseChange F).comp (ratPolyLineMap.baseChange F) x = x
    rw [← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_id, LinearMap.id_apply]
  rw [LinearMap.finrank_range_of_inj hinj,
    (TensorProduct.AlgebraTensorModule.rid RatPolyLocX F F).finrank_eq,
    Module.finrank_self]

/-- **Sharpness (under standard Lean axioms) counterexample 1 (strict jump $c = 1 > 0$ under DVR
specialization)**:
over $\mathbb{Q}[X]_{(X)}$, the lines spanned by $(1, X)$ and $(1, 0)$ have intersection dimension
$0$ on the generic fiber and $1$ on the special fiber, witnessing a strict jump $c = 1 > 0$ and
a strict drop $\mu - 1/r < \mu$ in nodal-adjusted slope for every $\mu \in \mathbb{Q}$ and $r > 0$.
-/
theorem ratPolyLocX_strict_jump_counterexample (μ : ℚ) {r : ℕ} (hr : 0 < r) :
    let R := RatPolyLocX
    let K := FractionRing R
    let κ := IsLocalRing.ResidueField R
    let U_K := LinearMap.range (ratPolyLineMap.baseChange K)
    let V_K := LinearMap.ker (ratPolySndProj.baseChange K)
    let U_κ := LinearMap.range (ratPolyLineMap.baseChange κ)
    let V_κ := LinearMap.ker (ratPolySndProj.baseChange κ)
    Module.finrank K ↥(U_K ⊓ V_K) = 0 ∧ Module.finrank κ ↥(U_κ ⊓ V_κ) = 1 ∧
    nodalAdjustedSlope μ r U_K V_K = μ - 1 / (r : ℚ) ∧
    nodalAdjustedSlope μ r U_κ V_κ = μ ∧
    nodalAdjustedSlope μ r U_K V_K < nodalAdjustedSlope μ r U_κ V_κ := by
  intro R K κ U_K V_K U_κ V_κ
  have hK0 : Module.finrank K ↥(U_K ⊓ V_K) = 0 :=
    finrank_inf_ratPolyLocX_fractionRing
  have hκ1 : Module.finrank κ ↥(U_κ ⊓ V_κ) = 1 :=
    finrank_inf_ratPolyLocX_residueField
  have hdimK : Module.finrank K U_K = 1 := finrank_range_ratPolyLineMap K
  have hdimκ : Module.finrank κ U_κ = 1 := finrank_range_ratPolyLineMap κ
  have hcodK : PaperLib.Submodule.relInterCodim U_K V_K = 1 := by
    have := PaperLib.Submodule.finrank_inf_add_relInterCodim U_K V_K; omega
  have hcodκ : PaperLib.Submodule.relInterCodim U_κ V_κ = 0 := by
    have := PaperLib.Submodule.finrank_inf_add_relInterCodim U_κ V_κ; omega
  have hslK : nodalAdjustedSlope μ r U_K V_K = μ - 1 / (r : ℚ) := by
    rw [nodalAdjustedSlope_def, hcodK, Nat.cast_one]
  have hslκ : nodalAdjustedSlope μ r U_κ V_κ = μ := by
    rw [nodalAdjustedSlope_def, hcodκ, Nat.cast_zero, zero_div, sub_zero]
  refine ⟨hK0, hκ1, hslK, hslκ, ?_⟩
  rw [hslK, hslκ]; linarith [one_div_pos.mpr (Nat.cast_pos (α := ℚ).mpr hr)]

private lemma not_injective_fstProj (S : Type*) [CommRing S] [Nontrivial S] :
    ¬ Function.Injective (fun (v : Fin 2 → S) (i : Fin 2) ↦ if i = 0 then v 0 else 0) := by
  intro hinj
  let e₁ : Fin 2 → S := fun i ↦ if i = 1 then 1 else 0
  have hEq : (fun (i : Fin 2) ↦ if i = 0 then e₁ 0 else (0 : S)) =
      (fun (i : Fin 2) ↦ if i = 0 then (0 : Fin 2 → S) 0 else 0) := by
    funext i; fin_cases i <;> simp [e₁]
  have h1 := congr_fun (hinj hEq) 1; simp [e₁] at h1

/-- **Sharpness (under standard Lean axioms) counterexample 2 (two-sided sharpness of residue-field
injectivity for
DVR hyperplane lifts)**: over $R = \mathbb{Q}[X]_{(X)}$ with residue field $\kappa$,
$\varphi_1(a, b) = (a, 0)$ reduces to non-injective $\psi(a, b) = (a, 0)$ and is non-injective,
while $\varphi_2(a, b) = (a, X b)$ also reduces to $\psi$ yet is injective over $R$. -/
theorem not_injective_of_degenerate_residue_lift :
    let R := RatPolyLocX
    let κ := IsLocalRing.ResidueField R
    let t : R := algebraMap (Polynomial ℚ) R Polynomial.X
    let φ₁ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
      { toFun := fun v i ↦ if i = 0 then v 0 else 0
        map_add' := fun u v ↦ by funext i; dsimp; split_ifs <;> ring
        map_smul' := fun c v ↦ by funext i; dsimp; split_ifs <;> ring }
    let φ₂ : (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
      { toFun := fun v i ↦ if i = 0 then v 0 else t * v 1
        map_add' := fun u v ↦ by funext i; dsimp; split_ifs <;> ring
        map_smul' := fun c v ↦ by funext i; dsimp; split_ifs <;> ring }
    let ψ : (Fin 2 → κ) →ₗ[κ] (Fin 2 → κ) :=
      { toFun := fun v i ↦ if i = 0 then v 0 else 0
        map_add' := fun u v ↦ by funext i; dsimp; split_ifs <;> ring
        map_smul' := fun c v ↦ by funext i; dsimp; split_ifs <;> ring }
    (∀ v i, IsLocalRing.residue R (φ₁ v i) = ψ (fun j ↦ IsLocalRing.residue R (v j)) i) ∧
    (∀ v i, IsLocalRing.residue R (φ₂ v i) = ψ (fun j ↦ IsLocalRing.residue R (v j)) i) ∧
    ¬ Function.Injective ψ ∧ ¬ Function.Injective φ₁ ∧ Function.Injective φ₂ := by
  intro R κ t φ₁ φ₂ ψ
  refine ⟨fun v i ↦ by fin_cases i <;> simp [φ₁, ψ], ?_,
    not_injective_fstProj κ, not_injective_fstProj R, ?_⟩
  · intro v i; fin_cases i
    · rfl
    · dsimp [φ₂, ψ]; rw [map_mul, ratPolyLocX_residue_uniformizer, zero_mul]
  · intro u v huv; funext i; fin_cases i
    · simpa [φ₂] using congr_fun huv 0
    · exact mul_left_cancel₀ ratPolyLocX_uniformizer_ne_zero
        (by simpa [φ₂] using congr_fun huv 1)

end StandardAxiomsWitnessesAndCounterexamples

end TauCeti.AlgebraicGeometry
