module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Models
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.SectionRing

import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
import TauCeti.RingTheory.Localization.PrincipalIdealRing
import TauCeti.RingTheory.Valuation.ValuationRing

/-!
# Projective Line Base Cases and Sharpness Counterexamples for BCHM

Under standard Lean axioms, geometry of the projective line $\mathbb{P}^1_k$ supporting the
Birkar–Cascini–Hacon–McKernan (BCHM) theorems: the canonical divisor
$K_{\mathbb{P}^1_k} = -2[\infty]$, $\mathbb{Q}$-factoriality and modification rigidity of
$\mathbb{P}^1_k$, $\varepsilon$-lc and klt criteria for boundaries on $\mathbb{P}^1_k$, finite
generation of rational log canonical rings $R(\mathbb{P}^1_k, K_{\mathbb{P}^1_k} + (p/q)[\infty])$
across all three degree regimes, and hypothesis-sharpness counterexamples on
$\mathbb{P}^1_{\mathbb{Q}}$ (irrational klt boundary failing finite generation, and non-nef
canonical divisor failing existence of a log minimal model without $\mathbb{R}$-pseudo-effectivity).

## Main declarations
- `TauCeti.AlgebraicGeometry.projectiveLineCanonicalDivisor`,
  `TauCeti.AlgebraicGeometry.projectiveLineCanonicalDivisor_def`,
  `TauCeti.AlgebraicGeometry.isQFactorial_projectiveLine`,
  `TauCeti.AlgebraicGeometry.isIso_of_isModification_projectiveLine`,
  `TauCeti.AlgebraicGeometry.isCanonicalDivisor_projectiveLineCanonicalDivisor`
- `TauCeti.AlgebraicGeometry.isEpsLogCanonical_projectiveLine_of_forall_le`,
  `TauCeti.AlgebraicGeometry.isKlt_projectiveLine_of_forall_lt`
- `TauCeti.AlgebraicGeometry.bchm_baseCase_projectiveLine_rat_canonicalRing`,
  `TauCeti.AlgebraicGeometry.bchm_sharpness_irrational_klt_canonicalRing_projectiveLine_rat`,
  `TauCeti.AlgebraicGeometry.bchm_sharpness_not_isRPseudoEffective_projectiveLine_rat`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Polynomial TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

noncomputable section

section ProjectiveLineGeometry

variable (k : Type u) [Field k]

/-- The canonical Weil divisor $K_{\mathbb{P}^1_k} = -2[\infty]$ on the projective line
$\mathbb{P}^1_k$. -/
def projectiveLineCanonicalDivisor : SchemeWeilDivisor (projectiveLine k) :=
  (-2 : ℤ) • WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k)

/-- Definitional unfolding of `projectiveLineCanonicalDivisor`. -/
theorem projectiveLineCanonicalDivisor_def :
    projectiveLineCanonicalDivisor k =
      (-2 : ℤ) • WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k) := rfl

private instance instUniqueFactorizationMonoidStalkProjectiveLine (x : projectiveLine k) :
    UniqueFactorizationMonoid ((projectiveLine k).presheaf.stalk x) := by
  have hx : x ∈ Set.range (projectiveLine.polynomialChartι k 0) ∪
      Set.range (projectiveLine.polynomialChartι k 1) := by
    rw [projectiveLine.range_polynomialChartι_union_range_polynomialChartι]; trivial
  have hpir : ∀ (i : Fin 2) (y : Spec (.of k[X])),
      projectiveLine.polynomialChartι k i y = x →
      IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := fun i y hy ↦ by
    subst hy
    have : y.asIdeal.IsPrime := y.isPrime
    let e₁ := (Spec.stalkIso (.of k[X]) y).commRingCatIsoToRingEquiv
    have hpir₀ : IsPrincipalIdealRing ((Spec (.of k[X])).presheaf.stalk y) :=
      IsPrincipalIdealRing.of_surjective e₁.symm.toRingHom e₁.symm.surjective
    let e₂ := (asIso ((projectiveLine.polynomialChartι k i).stalkMap y)).commRingCatIsoToRingEquiv
    exact IsPrincipalIdealRing.of_surjective e₂.symm.toRingHom e₂.symm.surjective
  have : IsPrincipalIdealRing ((projectiveLine k).presheaf.stalk x) := by
    rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact hpir 0 y hy
    · exact hpir 1 y hy
  infer_instance

/-- The projective line $\mathbb{P}^1_k$ is $\mathbb{Q}$-factorial over any field $k$. -/
theorem isQFactorial_projectiveLine : Scheme.IsQFactorial (projectiveLine k) :=
  Scheme.IsQFactorial.of_locallyFactorial

/-- Every modification $f : Y \to \mathbb{P}^1_k$ of the smooth curve $\mathbb{P}^1_k$ from an
integral scheme $Y$ is an isomorphism. -/
theorem isIso_of_isModification_projectiveLine {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ projectiveLine k) [IsModification f] : IsIso f := by
  have hstalk : ∀ y : Y, IsIso (f.stalkMap y) := fun y ↦ by
    let R := (projectiveLine k).presheaf.stalk (f y)
    let S := Y.presheaf.stalk y
    have : IsRegularLocalRing R :=
      isRegularLocalRing_stalk_of_smooth (projectiveLine k ↘ Spec (.of k)) (f y)
    have hdim : ringKrullDim R ≤ 1 := by
      rw [ringKrullDim_stalk_eq_coheight]
      exact_mod_cast Scheme.IsCurveOver.coheight_le_one (k := k) (f y)
    have : ValuationRing R := TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one hdim
    let _ : Algebra R S := (f.stalkMap y).hom.toAlgebra
    let _ : Algebra (projectiveLine k).functionField Y.functionField :=
      f.functionFieldMap.hom.toAlgebra
    have : IsLocalHom (algebraMap R S) := by rw [RingHom.algebraMap_toAlgebra]; infer_instance
    have hcomm : (algebraMap S Y.functionField).comp (algebraMap R S) =
        (algebraMap (projectiveLine k).functionField Y.functionField).comp
          (algebraMap R (projectiveLine k).functionField) :=
      RingHom.ext fun a ↦ (f.functionFieldMap_algebraMap_stalk y a).symm
    refine (ConcreteCategory.isIso_iff_bijective (f.stalkMap y)).mpr ⟨fun a b hab ↦
      IsFractionRing.injective R (projectiveLine k).functionField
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
    let P := (projectiveLine k).presheaf; let Q := Y.presheaf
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
    have : IsDominant (Spec.map g₁) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
        (f := g₁.hom)).mpr fun a ha ↦ by
      have ha0 : a = 0 := IsFractionRing.injective (Q.stalk y₁) Y.functionField
        (show algebraMap (Q.stalk y₁) Y.functionField a =
            algebraMap (Q.stalk y₁) Y.functionField 0 by rw [map_zero]; exact ha)
      simp [ha0]⟩
    have hl_gen : Spec.map g₁ ≫ Y.fromSpecStalk y₁ =
        Spec.map g₁ ≫ (Spec.map e ≫ Y.fromSpecStalk y₂) := by
      have hgen_eq : e ≫ g₁ = g₂ := by
        dsimp only [e]; rw [Category.assoc, Category.assoc, IsIso.inv_comp_eq]; ext a
        change (σ' ≫ f.stalkMap y₁ ≫ g₁) a = (f.stalkMap y₂ ≫ g₂) a
        have hc := TopCat.Presheaf.stalkSpecializes_comp P
          ((genericPoint_spec (projectiveLine k)).specializes (Set.mem_univ (f y₁)))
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

/-- On $\mathbb{P}^1_k$, the Weil divisor $K_{\mathbb{P}^1_k} = -2[\infty]$ is a canonical divisor:
$\mathcal{O}_{\mathbb{P}^1_k}(-2[\infty]) \cong \omega_{\mathbb{P}^1_k/k}$. -/
theorem isCanonicalDivisor_projectiveLineCanonicalDivisor :
    (projectiveLineCanonicalDivisor k).IsCanonicalDivisor k := by
  rw [SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth]
  have hP := SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial
    (projectiveLineCanonicalDivisor k)
  let C := hP.cartierDivisorOfIsNormalScheme
  have hC : C.toWeilDivisor = projectiveLineCanonicalDivisor k :=
    SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
  have hdeg_inf : (projectiveLine k ↘ Spec (.of k)).residueDegree
      (projectiveLineInfinityCodimOne k : projectiveLine k) = 1 := by
    have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
      (x := (projectiveLineInfinityCodimOne k : projectiveLine k))
    have h2 :
        (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree = 1 := by
      rw [projectiveLineCodimOneEquivPlace_infinity]; exact Place.degree_infty k
    have h3 : (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree =
        ((projectiveLine k).toPlace (k := k)
          (projectiveLineInfinityCodimOne k : projectiveLine k)).degree :=
      projectiveLineCodimOneEquivPlace_degree k (projectiveLineInfinityCodimOne k)
    omega
  have hdegC : C.toLineBundleClass.eulerDegree k = -2 := by
    rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
      (Scheme.IsCurveOver.coheight_le_one (k := k)) C,
      Scheme.CartierDivisor.relativeDegree_apply, hC, projectiveLineCanonicalDivisor_def,
      map_zsmul, SchemeWeilDivisor.relativeDegree_ofPoint, hdeg_inf]
    norm_num
  have hcls : C.toLineBundleClass = AlgebraicGeometry.canonicalClass k (projectiveLine k) := by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, hdegC,
      AlgebraicGeometry.canonicalClass_projectiveLine, LineBundleClass.eulerDegree_mk,
      projectiveLine.eulerDegree_twistingSheaf]
  rw [AlgebraicGeometry.canonicalClass_def, Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff]
    at hcls
  exact ⟨(eqToIso (congrArg SchemeWeilDivisor.sheaf hC)).symm ≪≫
    (Scheme.CartierDivisor.sheafIsoToWeilDivisorOfIsNormalScheme C).symm ≪≫ hcls.some⟩

/-- On $\mathbb{P}^1_k$, any effective boundary $\Delta \ge 0$ satisfying
$\Delta(x) \le 1 - \varepsilon$ for every $x \in (\mathbb{P}^1_k)^{(1)}$ makes
$(\mathbb{P}^1_k, \Delta)$ $\varepsilon$-lc. -/
theorem isEpsLogCanonical_projectiveLine_of_forall_le {ε : ℝ}
    {Δ : SchemeRealWeilDivisor (projectiveLine k)} (hΔ : 0 ≤ Δ)
    (hle : ∀ x : CodimensionOnePoint (projectiveLine k), Δ x ≤ 1 - ε) :
    SchemeWeilDivisor.IsEpsLogCanonical k ε (projectiveLineCanonicalDivisor k) Δ := by
  refine ⟨isCanonicalDivisor_projectiveLineCanonicalDivisor k, hΔ,
    (isQFactorial_projectiveLine k).isRCartier _, fun Y _ _ _ _ _ f _ _ K_Y hcomp y ↦ ?_⟩
  have : IsIso f := isIso_of_isModification_projectiveLine k f
  have hcoht : Order.coheight (f y.1) = 1 := (coheight_eq_of_isOpenImmersion f).trans y.2
  let fy : CodimensionOnePoint (projectiveLine k) := ⟨f y.1, hcoht⟩
  have hKY : K_Y y = projectiveLineCanonicalDivisor k fy := by
    obtain ⟨x, hx, hEq⟩ := hcomp.2.2 y (by rw [f.exceptionalLocus_eq_empty_of_isIso]; simp)
    have hxfy : x = fy := Subtype.ext hx.symm
    exact hEq.trans (congrArg _ hxfy)
  have hpull_coeff : ∀ D : SchemeRealWeilDivisor (projectiveLine k),
      SchemeRealWeilDivisor.pullbackRCartier f D ((isQFactorial_projectiveLine k).isRCartier D) y =
        D fy := fun D ↦ by
    induction D using Finsupp.induction_linear with
    | zero => rw [SchemeRealWeilDivisor.pullbackRCartier_zero]; simp
    | add D₁ D₂ h₁ h₂ =>
      rw [SchemeRealWeilDivisor.pullbackRCartier_add f
          ((isQFactorial_projectiveLine k).isRCartier D₁)
          ((isQFactorial_projectiveLine k).isRCartier D₂),
        Finsupp.coe_add, Pi.add_apply, h₁, h₂]
      rfl
    | single x r =>
      have hP := SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial (WeilDivisor.ofPoint x)
      let C := hP.cartierDivisorOfIsNormalScheme
      have hC : C.toWeilDivisor = WeilDivisor.ofPoint x :=
        SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
      have hreal : WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint x) =
          Finsupp.single x (1 : ℝ) := by
        rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
          WeilDivisor.toRatWeilDivisor_ofPoint]
        exact (RatWeilDivisor.toRealWeilDivisor_single x 1).trans (by simp)
      have hpull := SchemeRealWeilDivisor.pullbackRCartier_eq_of_eq f
        ((isQFactorial_projectiveLine k).isRCartier (Finsupp.single x r))
        (C := r ⊗ₜ[ℤ] C) (by
          rw [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, hC, hreal,
            Finsupp.smul_single, smul_eq_mul, mul_one])
      have hord : (Scheme.CartierDivisor.pullback f C).toWeilDivisor y = C.toWeilDivisor fy := by
        obtain ⟨g, hg⟩ := C.exists_isLocalEquationAt (f y.1)
        obtain ⟨U, hyU, hU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
        obtain ⟨V, hyV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp (hg.pullback f)
        have : Nonempty U := ⟨⟨f y.1, hyU⟩⟩; have : Nonempty V := ⟨⟨y.1, hyV⟩⟩
        change WeilDivisor.coeff _ y = WeilDivisor.coeff _ fy
        rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ y hyV _ hV,
          Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ fy hyU _ hU]
        exact Scheme.ord_functionFieldMap f (g : (projectiveLine k).functionField) y.1
      rw [hpull, Scheme.RealCartierDivisor.pullback_tmul,
        Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, WeilDivisor.toRealWeilDivisor_apply, hord, hC,
        ← WeilDivisor.toRealWeilDivisor_apply, hreal]
      by_cases hxfy : x = fy
      · subst hxfy; simp
      · simp [Finsupp.single_eq_of_ne (Ne.symm hxfy)]
  rw [SchemeWeilDivisor.logDiscrepancy_def, Finsupp.coe_sub, Pi.sub_apply, hpull_coeff,
    Finsupp.coe_add, Pi.add_apply, WeilDivisor.toRealWeilDivisor_apply,
    WeilDivisor.toRealWeilDivisor_apply, hKY]
  linarith [hle fy]

/-- On $\mathbb{P}^1_k$, any effective boundary $\Delta \ge 0$ with every coefficient strictly less
than $1$ makes $(\mathbb{P}^1_k, \Delta)$ Kawamata log terminal (klt). -/
theorem isKlt_projectiveLine_of_forall_lt {Δ : SchemeRealWeilDivisor (projectiveLine k)}
    (hΔ : 0 ≤ Δ) (hlt : ∀ x : CodimensionOnePoint (projectiveLine k), Δ x < 1) :
    SchemeWeilDivisor.IsKlt k (projectiveLineCanonicalDivisor k) Δ := by
  classical
  let ε : ℝ := if hne : Δ.support.Nonempty then
    (1 - (Δ.support.image fun x ↦ Δ x).max' (hne.image _)) / 2 else 1 / 2
  have hε_pos : 0 < ε := by
    by_cases hne : Δ.support.Nonempty
    · simp only [ε, dite_eq_left hne]
      have hmax : (Δ.support.image fun x ↦ Δ x).max' (hne.image _) < 1 :=
        (Finset.max'_lt_iff _ _).mpr fun r hr ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hr; exact hlt x
      linarith
    · simp only [ε, dite_eq_right hne]; norm_num
  have hle : ∀ x : CodimensionOnePoint (projectiveLine k), Δ x ≤ 1 - ε := fun x ↦ by
    by_cases hne : Δ.support.Nonempty
    · simp only [ε, dite_eq_left hne]
      by_cases hx : x ∈ Δ.support
      · have hle_max : Δ x ≤ (Δ.support.image fun y ↦ Δ y).max' (hne.image _) :=
          Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        have hmax : (Δ.support.image fun y ↦ Δ y).max' (hne.image _) < 1 :=
          (Finset.max'_lt_iff _ _).mpr fun r hr ↦ by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hr; exact hlt y
        linarith
      · have hx0 : Δ x = 0 := Finsupp.notMem_support_iff.mp hx
        have hmax : (Δ.support.image fun y ↦ Δ y).max' (hne.image _) < 1 :=
          (Finset.max'_lt_iff _ _).mpr fun r hr ↦ by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hr; exact hlt y
        have hmax0 : 0 ≤ (Δ.support.image fun y ↦ Δ y).max' (hne.image _) := by
          obtain ⟨y, hy⟩ := hne
          exact (hΔ y).trans (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
        linarith
    · simp only [ε, dite_eq_right hne]
      have hx0 : Δ x = 0 := Finsupp.notMem_support_iff.mp (fun hx ↦ hne ⟨x, hx⟩)
      linarith
  exact (isEpsLogCanonical_projectiveLine_of_forall_le k hΔ hle).isKlt_of_pos k hε_pos

/-- **Base Case (under standard Lean axioms) 2 (Rational Canonical Rings on $\mathbb{P}^1_k$)**: for
any field $k$ and
any rational number $p / q$ ($p, q \in \mathbb{N}$, $q > 0$), the log canonical ring
$R(\mathbb{P}^1_k, K_{\mathbb{P}^1_k} + (p / q)[\infty])$ is of finite type over $k$, covering
negative ($\kappa = -\infty$), zero ($\kappa = 0$), and positive ($\kappa = 1$) regimes. -/
theorem bchm_baseCase_projectiveLine_rat_canonicalRing (p q : ℕ) (hq : 0 < q) :
    Algebra.FiniteType k
      (divisorSectionRing k
        (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) +
          Finsupp.single (projectiveLineInfinityCodimOne k) ((p : ℝ) / (q : ℝ)))) := by
  have hreal : WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) +
      Finsupp.single (projectiveLineInfinityCodimOne k) ((p : ℝ) / (q : ℝ)) =
      Finsupp.single (projectiveLineInfinityCodimOne k) ((p : ℝ) / (q : ℝ) - 2) := by
    have hK_single : WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) =
        Finsupp.single (projectiveLineInfinityCodimOne k) (-2 : ℝ) := by
      rw [projectiveLineCanonicalDivisor_def, map_zsmul]
      have h1 : WeilDivisor.toRealWeilDivisor
          (WeilDivisor.ofPoint (projectiveLineInfinityCodimOne k)) =
          Finsupp.single (projectiveLineInfinityCodimOne k) (1 : ℝ) := by
        rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
          WeilDivisor.toRatWeilDivisor_ofPoint]
        exact (RatWeilDivisor.toRealWeilDivisor_single _ 1).trans (by simp)
      rw [h1, Finsupp.smul_single, zsmul_eq_mul]; norm_num
    rw [hK_single, ← Finsupp.single_add]; congr 1; ring
  rw [hreal]
  rcases lt_trichotomy p (2 * q) with hlt | heq | hgt
  · have hneg : (p : ℝ) / (q : ℝ) - 2 < 0 := by
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hltR : (p : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_zero, div_lt_iff₀ hqR]; linarith
    exact finiteType_divisorSectionRing_neg_projectiveLine k hneg
  · have hzero : (p : ℝ) / (q : ℝ) - 2 = 0 := by
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heqR : (p : ℝ) = 2 * (q : ℝ) := by exact_mod_cast heq
      rw [heqR, mul_div_cancel_right₀ 2 hqR, sub_self]
    rw [hzero, Finsupp.single_zero]
    exact finiteType_divisorSectionRing_zero_projectiveLine k
  · have hpos : (p : ℝ) / (q : ℝ) - 2 = (((p - 2 * q : ℕ) : ℝ) / (q : ℝ)) := by
      have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hle : 2 * q ≤ p := hgt.le
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, sub_div, mul_div_cancel_right₀ 2 hqR]
    rw [hpos]
    exact finiteType_divisorSectionRing_rat_projectiveLine k (p - 2 * q) q hq

private noncomputable def projectiveLineFinitePoint (c : k) :
    CodimensionOnePoint (projectiveLine k) :=
  (projectiveLineCodimOneEquivPlace k).symm
    (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C c))

private lemma projectiveLineFinitePoint_ne_infinity (c : k) :
    projectiveLineFinitePoint k c ≠ projectiveLineInfinityCodimOne k := by
  intro h
  have h1 := congrArg (projectiveLineCodimOneEquivPlace k) h
  rw [projectiveLineFinitePoint, Equiv.apply_symm_apply,
    projectiveLineCodimOneEquivPlace_infinity] at h1
  exact Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C c) h1

private lemma projectiveLineFinitePoint_injective :
    Function.Injective (projectiveLineFinitePoint k) := fun c₁ c₂ h ↦ by
  have h1 := congrArg (projectiveLineCodimOneEquivPlace k) h
  simp only [projectiveLineFinitePoint, Equiv.apply_symm_apply] at h1
  exact Place.adicOfIrreducible_X_sub_C_injective h1

private lemma residueDegree_projectiveLineFinitePoint (c : k) :
    (projectiveLine k ↘ Spec (.of k)).residueDegree
      (projectiveLineFinitePoint k c : projectiveLine k) = 1 := by
  have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
    (x := (projectiveLineFinitePoint k c : projectiveLine k))
  have h2 : (projectiveLineCodimOneEquivPlace k (projectiveLineFinitePoint k c)).degree = 1 := by
    rw [projectiveLineFinitePoint, Equiv.apply_symm_apply]
    exact Place.degree_adicOfIrreducible_X_sub_C c
  have h3 : (projectiveLineCodimOneEquivPlace k (projectiveLineFinitePoint k c)).degree =
      ((projectiveLine k).toPlace (k := k)
        (projectiveLineFinitePoint k c : projectiveLine k)).degree :=
    projectiveLineCodimOneEquivPlace_degree k (projectiveLineFinitePoint k c)
  omega

private lemma residueDegree_projectiveLineInfinity :
    (projectiveLine k ↘ Spec (.of k)).residueDegree
      (projectiveLineInfinityCodimOne k : projectiveLine k) = 1 := by
  have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k)
    (x := (projectiveLineInfinityCodimOne k : projectiveLine k))
  have h2 : (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree = 1 := by
    rw [projectiveLineCodimOneEquivPlace_infinity]; exact Place.degree_infty k
  have h3 : (projectiveLineCodimOneEquivPlace k (projectiveLineInfinityCodimOne k)).degree =
      ((projectiveLine k).toPlace (k := k)
        (projectiveLineInfinityCodimOne k : projectiveLine k)).degree :=
    projectiveLineCodimOneEquivPlace_degree k (projectiveLineInfinityCodimOne k)
  omega

end ProjectiveLineGeometry

section SharpnessCounterexamples

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (Irrational $\mathbb{R}$-boundary in
BCHM Canonical Ring
Finite Generation)**: dropping the $\mathbb{Q}$-divisor hypothesis on $\Delta$ in
`bchm_finiteType_canonicalRing` makes finite generation fail even for a genuine klt pair
$(\mathbb{P}^1_{\mathbb{Q}}, \Delta)$ with effective boundary
$\Delta = \frac{3}{4}[0] + \frac{3}{4}[1] + \frac{3}{4}[2] + \frac{1}{\sqrt{2}}[3]$ (all
coefficients strictly in $(0, 1)$): $(\mathbb{P}^1_{\mathbb{Q}}, \Delta)$ is klt, yet
$R(\mathbb{P}^1_{\mathbb{Q}}, K_{\mathbb{P}^1_{\mathbb{Q}}} + \Delta)$ is not a finitely generated
$\mathbb{Q}$-algebra. -/
theorem bchm_sharpness_irrational_klt_canonicalRing_projectiveLine_rat :
    ∃ Δ : SchemeRealWeilDivisor (projectiveLine ℚ),
      SchemeWeilDivisor.IsKlt ℚ (projectiveLineCanonicalDivisor ℚ) Δ ∧
      ¬ Algebra.FiniteType ℚ
        (divisorSectionRing ℚ
          (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + Δ)) := by
  let p₀ := projectiveLineFinitePoint ℚ 0
  let p₁ := projectiveLineFinitePoint ℚ 1
  let p₂ := projectiveLineFinitePoint ℚ 2
  let p₃ := projectiveLineFinitePoint ℚ 3
  let pinf := projectiveLineInfinityCodimOne ℚ
  have h01 : p₀ ≠ p₁ := fun h ↦ by
    have := projectiveLineFinitePoint_injective ℚ h; norm_num at this
  have h02 : p₀ ≠ p₂ := fun h ↦ by
    have := projectiveLineFinitePoint_injective ℚ h; norm_num at this
  have h03 : p₀ ≠ p₃ := fun h ↦ by
    have := projectiveLineFinitePoint_injective ℚ h; norm_num at this
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have := projectiveLineFinitePoint_injective ℚ h; norm_num at this
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have := projectiveLineFinitePoint_injective ℚ h; norm_num at this
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have := projectiveLineFinitePoint_injective ℚ h; norm_num at this
  have h0inf : p₀ ≠ pinf := projectiveLineFinitePoint_ne_infinity ℚ 0
  have h1inf : p₁ ≠ pinf := projectiveLineFinitePoint_ne_infinity ℚ 1
  have h2inf : p₂ ≠ pinf := projectiveLineFinitePoint_ne_infinity ℚ 2
  have h3inf : p₃ ≠ pinf := projectiveLineFinitePoint_ne_infinity ℚ 3
  let α : ℝ := (Real.sqrt 2)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hα_lt : α < 1 := by
    rw [inv_lt_one_iff₀]; right
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hα_gt : (7 : ℝ) / 10 < α := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 10)]
    have h1 : (7 : ℝ) * Real.sqrt 2 < 10 := by
      have hsq : ((7 : ℝ) * Real.sqrt 2) ^ 2 < 10 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have : 7 < 10 * (Real.sqrt 2)⁻¹ := (lt_mul_inv_iff₀ hpos).mpr h1
    simpa [α, mul_comm] using this
  have hα_irr : Irrational α := irrational_sqrt_two.inv
  let Δ : SchemeRealWeilDivisor (projectiveLine ℚ) :=
    Finsupp.single p₀ (3 / 4 : ℝ) + Finsupp.single p₁ (3 / 4 : ℝ) +
      Finsupp.single p₂ (3 / 4 : ℝ) + Finsupp.single p₃ α
  have hΔ_nonneg : 0 ≤ Δ := by
    intro x; simp only [Δ, Finsupp.coe_add, Pi.add_apply]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact Finsupp.single_nonneg.mpr (by norm_num) x
    · exact Finsupp.single_nonneg.mpr (by norm_num) x
    · exact Finsupp.single_nonneg.mpr (by norm_num) x
    · exact Finsupp.single_nonneg.mpr hα_pos.le x
  have hΔ_lt : ∀ x, Δ x < 1 := fun x ↦ by
    classical
    simp only [Δ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases hx0 : x = p₀
    · subst hx0
      simp only [ite_true, ite_eq_right h01.symm, ite_eq_right h02.symm, ite_eq_right h03.symm]
      norm_num
    · by_cases hx1 : x = p₁
      · subst hx1
        simp only [ite_eq_right h01, ite_true, ite_eq_right h12.symm, ite_eq_right h13.symm]
        norm_num
      · by_cases hx2 : x = p₂
        · subst hx2
          simp only [ite_eq_right h02, ite_eq_right h12, ite_true, ite_eq_right h23.symm]
          norm_num
        · by_cases hx3 : x = p₃
          · subst hx3
            simp only [ite_eq_right h03, ite_eq_right h13, ite_eq_right h23, ite_true]; linarith
          · simp only [ite_eq_right (Ne.symm hx0), ite_eq_right (Ne.symm hx1),
              ite_eq_right (Ne.symm hx2), ite_eq_right (Ne.symm hx3)]
            norm_num
  refine ⟨Δ, isKlt_projectiveLine_of_forall_lt ℚ hΔ_nonneg hΔ_lt, ?_⟩
  let D : SchemeRealWeilDivisor (projectiveLine ℚ) :=
    WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + Δ
  have hK_single : WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) =
      Finsupp.single pinf (-2 : ℝ) := by
    rw [projectiveLineCanonicalDivisor_def, map_zsmul]
    have h1 : WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint pinf) =
        Finsupp.single pinf (1 : ℝ) := by
      rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
        WeilDivisor.toRatWeilDivisor_ofPoint]
      exact (RatWeilDivisor.toRealWeilDivisor_single _ 1).trans (by simp)
    rw [h1, Finsupp.smul_single, zsmul_eq_mul]; norm_num
  have hDp3 : D p₃ = α := by
    classical
    simp only [D, hK_single, Δ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      ite_eq_right h3inf.symm, ite_eq_right h03, ite_eq_right h13, ite_eq_right h23, ite_true]
    ring
  refine not_finiteType_divisorSectionRing_of_irrational_deg_nonneg ℚ p₃ (hDp3 ▸ hα_irr) ⟨6, ?_⟩
  intro m hm
  have hfl_eq : RealWeilDivisor.floor ((m : ℝ) • D) =
      (-2 * (m : ℤ)) • WeilDivisor.ofPoint pinf +
        ⌊(m : ℝ) * (3 / 4 : ℝ)⌋ • WeilDivisor.ofPoint p₀ +
        ⌊(m : ℝ) * (3 / 4 : ℝ)⌋ • WeilDivisor.ofPoint p₁ +
        ⌊(m : ℝ) * (3 / 4 : ℝ)⌋ • WeilDivisor.ofPoint p₂ +
        ⌊(m : ℝ) * α⌋ • WeilDivisor.ofPoint p₃ := by
    classical
    ext x
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_add,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
    change (RealWeilDivisor.floor ((m : ℝ) • D)) x = _
    rw [RealWeilDivisor.floor_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [D, hK_single, Δ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases hxinf : x = pinf
    · subst hxinf
      rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne h0inf.symm,
        WeilDivisor.coeff_ofPoint_of_ne h1inf.symm, WeilDivisor.coeff_ofPoint_of_ne h2inf.symm,
        WeilDivisor.coeff_ofPoint_of_ne h3inf.symm]
      simp only [ite_true, ite_eq_right h0inf, ite_eq_right h1inf, ite_eq_right h2inf,
        ite_eq_right h3inf, add_zero, mul_zero, mul_one]
      rw [show (m : ℝ) * (-2 : ℝ) = ((-2 * (m : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    · by_cases hx0 : x = p₀
      · subst hx0
        rw [WeilDivisor.coeff_ofPoint_of_ne h0inf, WeilDivisor.coeff_ofPoint_self,
          WeilDivisor.coeff_ofPoint_of_ne h01, WeilDivisor.coeff_ofPoint_of_ne h02,
          WeilDivisor.coeff_ofPoint_of_ne h03]
        simp only [ite_eq_right h0inf.symm, ite_true, ite_eq_right h01.symm, ite_eq_right h02.symm,
          ite_eq_right h03.symm, zero_add, add_zero, mul_zero, mul_one]
      · by_cases hx1 : x = p₁
        · subst hx1
          rw [WeilDivisor.coeff_ofPoint_of_ne h1inf, WeilDivisor.coeff_ofPoint_of_ne h01.symm,
            WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne h12,
            WeilDivisor.coeff_ofPoint_of_ne h13]
          simp only [ite_eq_right h1inf.symm, ite_eq_right h01, ite_true, ite_eq_right h12.symm,
            ite_eq_right h13.symm, zero_add, add_zero, mul_zero, mul_one]
        · by_cases hx2 : x = p₂
          · subst hx2
            rw [WeilDivisor.coeff_ofPoint_of_ne h2inf, WeilDivisor.coeff_ofPoint_of_ne h02.symm,
              WeilDivisor.coeff_ofPoint_of_ne h12.symm, WeilDivisor.coeff_ofPoint_self,
              WeilDivisor.coeff_ofPoint_of_ne h23]
            simp only [ite_eq_right h2inf.symm, ite_eq_right h02, ite_eq_right h12, ite_true,
              ite_eq_right h23.symm, zero_add, add_zero, mul_zero, mul_one]
          · by_cases hx3 : x = p₃
            · subst hx3
              rw [WeilDivisor.coeff_ofPoint_of_ne h3inf, WeilDivisor.coeff_ofPoint_of_ne h03.symm,
                WeilDivisor.coeff_ofPoint_of_ne h13.symm, WeilDivisor.coeff_ofPoint_of_ne h23.symm,
                WeilDivisor.coeff_ofPoint_self]
              simp only [ite_eq_right h3inf.symm, ite_eq_right h03, ite_eq_right h13,
                ite_eq_right h23, ite_true, zero_add, mul_zero, mul_one]
            · rw [WeilDivisor.coeff_ofPoint_of_ne hxinf, WeilDivisor.coeff_ofPoint_of_ne hx0,
                WeilDivisor.coeff_ofPoint_of_ne hx1, WeilDivisor.coeff_ofPoint_of_ne hx2,
                WeilDivisor.coeff_ofPoint_of_ne hx3]
              simp only [ite_eq_right (Ne.symm hxinf), ite_eq_right (Ne.symm hx0),
                ite_eq_right (Ne.symm hx1), ite_eq_right (Ne.symm hx2),
                ite_eq_right (Ne.symm hx3), add_zero, mul_zero, Int.floor_zero]
  rw [hfl_eq, map_add, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, SchemeWeilDivisor.relativeDegree_ofPoint, SchemeWeilDivisor.relativeDegree_ofPoint,
    SchemeWeilDivisor.relativeDegree_ofPoint, SchemeWeilDivisor.relativeDegree_ofPoint,
    SchemeWeilDivisor.relativeDegree_ofPoint, residueDegree_projectiveLineInfinity ℚ,
    residueDegree_projectiveLineFinitePoint ℚ 0, residueDegree_projectiveLineFinitePoint ℚ 1,
    residueDegree_projectiveLineFinitePoint ℚ 2, residueDegree_projectiveLineFinitePoint ℚ 3]
  simp only [zsmul_eq_mul, Nat.cast_one, mul_one]
  have hmR : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hfl1 : (m : ℝ) * (3 / 4 : ℝ) - 1 < (⌊(m : ℝ) * (3 / 4 : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
  have hfl2 : (m : ℝ) * α - 1 < (⌊(m : ℝ) * α⌋ : ℝ) := Int.sub_one_lt_floor _
  have hreal_pos : (0 : ℝ) ≤ ((-2 * (m : ℤ) + ⌊(m : ℝ) * (3 / 4 : ℝ)⌋ +
      ⌊(m : ℝ) * (3 / 4 : ℝ)⌋ + ⌊(m : ℝ) * (3 / 4 : ℝ)⌋ + ⌊(m : ℝ) * α⌋ : ℤ) : ℝ) := by
    push_cast
    have hmul : (m : ℝ) * ((7 : ℝ) / 10) < (m : ℝ) * α :=
      mul_lt_mul_of_pos_left hα_gt (by linarith)
    linarith
  exact_mod_cast hreal_pos

/-- **Sharpness (under standard Lean axioms) Counterexample 2 (Failure without
$\mathbb{R}$-pseudo-effectivity)**:
on $\mathbb{P}^1_{\mathbb{Q}}$, the pair $(\mathbb{P}^1_{\mathbb{Q}}, 0)$ is $1$-lc (hence klt),
yet $K_{\mathbb{P}^1_{\mathbb{Q}}}$ is not $\mathbb{R}$-pseudo-effective and not $\mathbb{R}$-nef,
and $\mathrm{id}_{\mathbb{P}^1_{\mathbb{Q}}}$ is not a log minimal model of
$(\mathbb{P}^1_{\mathbb{Q}}, 0)$. -/
theorem bchm_sharpness_not_isRPseudoEffective_projectiveLine_rat :
    SchemeWeilDivisor.IsKlt ℚ (projectiveLineCanonicalDivisor ℚ) 0 ∧
    ¬ SchemeRealWeilDivisor.IsRPseudoEffective
        (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0) ∧
    ¬ SchemeRealWeilDivisor.IsRNef
        (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0) ∧
    ¬ SchemeWeilDivisor.IsLogMinimalModel ℚ (projectiveLineCanonicalDivisor ℚ) 0
        (AlgebraicGeometry.Scheme.RationalMap.id (projectiveLine ℚ))
        (projectiveLineCanonicalDivisor ℚ) := by
  have hklt : SchemeWeilDivisor.IsKlt ℚ (projectiveLineCanonicalDivisor ℚ) 0 :=
    isKlt_projectiveLine_of_forall_lt ℚ le_rfl (fun _ ↦ by simp)
  have hnot_pseff : ¬ SchemeRealWeilDivisor.IsRPseudoEffective
      (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0) := by
    intro hpseff
    have hlin : SchemeRealWeilDivisor.IsRLinearEquiv
        (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0)
        ((-2 : ℝ) • projectiveLineRatHyperplane) := by
      rw [add_zero]
      have hP := SchemeWeilDivisor.isLocallyPrincipal_of_locallyFactorial
        (projectiveLineCanonicalDivisor ℚ)
      let C := hP.cartierDivisorOfIsNormalScheme
      have hC : C.toWeilDivisor = projectiveLineCanonicalDivisor ℚ :=
        SchemeWeilDivisor.toWeilDivisor_cartierDivisorOfIsNormalScheme hP
      let H := (Scheme.CartierDivisor.toLineBundleClass_surjective (LineBundleClass.mk
        (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
          inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)))).choose
      have hH_cls : H.toLineBundleClass = LineBundleClass.mk
          (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1,
            inferInstance⟩ : InvertibleSheaf (projectiveLine ℚ)) :=
        (Scheme.CartierDivisor.toLineBundleClass_surjective _).choose_spec
      have hdegC : C.toLineBundleClass.eulerDegree ℚ = -2 := by
        rw [Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := ℚ)
          (Scheme.IsCurveOver.coheight_le_one (k := ℚ)) C,
          Scheme.CartierDivisor.relativeDegree_apply, hC, projectiveLineCanonicalDivisor_def,
          map_zsmul, SchemeWeilDivisor.relativeDegree_ofPoint,
          residueDegree_projectiveLineInfinity ℚ]; norm_num
      have hneg2H : ((-2 : ℤ) • H).toLineBundleClass = H.toLineBundleClass ^ (-2 : ℤ) := by
        have h := map_zsmul (Scheme.CartierDivisor.toLineBundleClassHom (X := projectiveLine ℚ))
          (-2 : ℤ) H
        simpa [Scheme.CartierDivisor.toLineBundleClassHom_apply] using
          congrArg Additive.toMul h
      have hcls_eq : C.toLineBundleClass = ((-2 : ℤ) • H).toLineBundleClass := by
        apply (projectiveLine.picardDegreeEquiv ℚ).injective.comp Additive.ofMul.injective
        have _ : ∀ y : CodimensionOnePoint (projectiveLine ℚ),
            IsDiscreteValuationRing ((projectiveLine ℚ).presheaf.stalk (y : projectiveLine ℚ)) :=
          isDiscreteValuationRing_stalk_of_smooth (X := projectiveLine ℚ) ℚ
        have _ : Fact (∀ y : projectiveLine ℚ, Order.coheight y ≤ 1) :=
          ⟨Scheme.IsCurveOver.coheight_le_one (k := ℚ)⟩
        simp only [Function.comp_apply, projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
          hdegC, hneg2H, LineBundleClass.eulerDegree_zpow, hH_cls,
          LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf]
        norm_num
      have hdiff0 : (C - (-2 : ℤ) • H).toLineBundleClass = 1 := by
        rw [sub_eq_add_neg, Scheme.CartierDivisor.toLineBundleClass_add,
          Scheme.CartierDivisor.toLineBundleClass_neg, hcls_eq, mul_inv_cancel]
      obtain ⟨g, hg⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_one_iff.mp hdiff0
      have hweil : C.toWeilDivisor - (-2 : ℤ) • H.toWeilDivisor =
          (WeilDivisor.OrderSystem.ofScheme (projectiveLine ℚ)).principalDivisor
            (Additive.ofMul g) := by
        rw [← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor (Additive.ofMul g),
          toMul_ofMul, hg, ← Scheme.CartierDivisor.toWeilDivisorHom_apply C,
          ← Scheme.CartierDivisor.toWeilDivisorHom_apply H,
          ← Scheme.CartierDivisor.toWeilDivisorHom_apply (C - (-2 : ℤ) • H), map_sub, map_zsmul]
      rw [SchemeRealWeilDivisor.isRLinearEquiv_iff, ← hC,
        show projectiveLineRatHyperplane = WeilDivisor.toRealWeilDivisor H.toWeilDivisor from rfl]
      have hsub_eq : WeilDivisor.toRealWeilDivisor C.toWeilDivisor -
          (-2 : ℝ) • WeilDivisor.toRealWeilDivisor H.toWeilDivisor =
          WeilDivisor.toRealWeilDivisor
            ((WeilDivisor.OrderSystem.ofScheme (projectiveLine ℚ)).principalDivisor
              (Additive.ofMul g)) := by
        rw [← hweil, map_sub, map_zsmul]; ext x; simp
      rw [hsub_eq]
      exact Submodule.subset_span ⟨Additive.ofMul g, rfl⟩
    have hpseff2 : SchemeRealWeilDivisor.IsRPseudoEffective
        ((-2 : ℝ) • projectiveLineRatHyperplane) :=
      hlin.isRPseudoEffective_iff.mp hpseff
    have hpseff1 : SchemeRealWeilDivisor.IsRPseudoEffective (-projectiveLineRatHyperplane) := by
      have hs := hpseff2.smul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      rwa [smul_smul, show (2 : ℝ)⁻¹ * (-2 : ℝ) = -1 by norm_num, neg_one_smul] at hs
    exact not_isRPseudoEffective_neg_projectiveLineRatHyperplane hpseff1
  have hnot_nef : ¬ SchemeRealWeilDivisor.IsRNef
      (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0) :=
    fun h ↦ hnot_pseff h.isRPseudoEffective
  refine ⟨hklt, hnot_pseff, hnot_nef, fun hm ↦ ?_⟩
  have hnef := hm.isRNef ℚ (Scheme.RationalMap.IsBirationalContraction.id (projectiveLine ℚ))
  rw [SchemeRealWeilDivisor.birationalPushforward_id] at hnef
  exact hnot_nef hnef

end SharpnessCounterexamples

end

end TauCeti.AlgebraicGeometry
