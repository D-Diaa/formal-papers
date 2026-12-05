module

public import PaperLib.AlgebraicGeometry.GIT.ConstructibleStability
public import PaperLib.AlgebraicGeometry.GIT.HilbertMumford
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Invertible Sheaf Section Strata, Piecewise-Linear Polarizations, and Polyhedral Ray Positivity

This module develops the scheme-theoretic and polyhedral-convex machinery connecting global
sections of invertible $\mathcal{O}_X$-modules, formal difference polarizations, and polyhedral ray
positivity in Geometric Invariant Theory (GIT):

1. **Invertible sheaf global section strata and pointwise Mumford weights**: basepoint-free global
   section families `AlgebraicGeometry.IsBasepointFreeFamily` on `L : X.Modules`, global generation
   upgrade on `TauCeti.AlgebraicGeometry.InvertibleSheaf X`, finite active supports
   `AlgebraicGeometry.sectionActiveSupport`, locally closed constructible support strata
   `AlgebraicGeometry.sectionSupportStratum`, Mumford's pointwise torus weight
   `AlgebraicGeometry.pointwiseMumfordWeight`, and $\mathcal{O}_{\mathbb{P}^1_K}(1)$ witnesses on
   `TauCeti.AlgebraicGeometry.projectiveLine K`.
2. **Formal difference weights and joint/product support strata**: difference linear forms
   `AlgebraicGeometry.diffLinearForm`, locally closed `AlgebraicGeometry.jointSupportStratum` and
   constructible `AlgebraicGeometry.productSupportStratum`, formal difference support weights
   `AlgebraicGeometry.diffSupportWeight`, and scheme-level `AlgebraicGeometry.pointwiseDiffWeight`.
3. **Polyhedral cone-linear ray positivity on `PointedCone`**: finite-ray hull characterization
   `PointedCone.mem_hull_image_finset_iff`, cone-linearity `PointedCone.IsLinearOn` with chamber
   linearity at common ray maximizers, cone nonnegativity and positivity reductions, and admissible
   polyhedral ray covers `AlgebraicGeometry.IsAdmissibleRayCover`.
4. **Stratified torus and group stability constructibility and Zariski openness**: constructible
   ray stratifications `AlgebraicGeometry.IsConstructibleRayStratification`, stratum-union formulas
   and constructibility of torus-stable and torus-semistable loci (instantiated on $\mathbb{P}^1_K$
   and $\mathbb{R}$), and end-to-end Chevalley constructibility and analytic-to-Zariski openness of
   the group-weight stable locus.

## Main declarations

* `AlgebraicGeometry.IsBasepointFreeFamily`, `AlgebraicGeometry.sectionActiveSupport`,
  `AlgebraicGeometry.sectionSupportStratum`, `AlgebraicGeometry.pointwiseMumfordWeight`,
  `AlgebraicGeometry.p1TwistingOneSection`, `AlgebraicGeometry.p1ChartZeroPoint`.
* `AlgebraicGeometry.diffLinearForm`, `AlgebraicGeometry.jointSupportStratum`,
  `AlgebraicGeometry.productSupportStratum`, `AlgebraicGeometry.diffSupportWeight`,
  `AlgebraicGeometry.pointwiseDiffWeight`.
* `PointedCone.mem_hull_image_finset_iff`, `PointedCone.IsLinearOn`,
  `AlgebraicGeometry.activeRaySet`, `AlgebraicGeometry.IsAdmissibleRayCover`,
  `AlgebraicGeometry.IsAdmissibleRayCover.forall_pos_iff`,
  `AlgebraicGeometry.IsAdmissibleRayCover.forall_nonneg_iff`.
* `AlgebraicGeometry.IsConstructibleRayStratification`,
  `AlgebraicGeometry.isTopConstructible_stratified_groupStableLocus`,
  `AlgebraicGeometry.isOpen_zariski_stratified_groupStableLocus`.
-/

@[expose] public section
open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
universe u
namespace AlgebraicGeometry

/-! ### Invertible sheaf global section strata and pointwise Mumford weights -/
section BasepointFreeAndStrata
variable {X : Scheme.{u}}
/-- A family $\sigma = (\sigma_i)_{i \in I}$ of global sections of an invertible sheaf $\mathcal{L}$
is **basepoint-free** if every $x \in X$ lies in $X_{\sigma_i}$ for some $i \in I$. -/
def IsBasepointFreeFamily {I : Type*} (L : X.Modules) [SheafOfModules.isInvertible X L]
    (σ : I → Γ(L, ⊤)) : Prop := ∀ x : X, ∃ i : I, x ∈ L.nonvanishingLocus (σ i)

/-- Definitional unfolding of `AlgebraicGeometry.IsBasepointFreeFamily`. -/
theorem isBasepointFreeFamily_def {I : Type*} (L : X.Modules) [SheafOfModules.isInvertible X L]
    (σ : I → Γ(L, ⊤)) :
    IsBasepointFreeFamily L σ = ∀ x : X, ∃ i : I, x ∈ L.nonvanishingLocus (σ i) := rfl

/-- Equivalence characterization of `AlgebraicGeometry.IsBasepointFreeFamily`. -/
@[grind =]
theorem isBasepointFreeFamily_iff {I : Type*} {L : X.Modules} [SheafOfModules.isInvertible X L]
    {σ : I → Γ(L, ⊤)} :
    IsBasepointFreeFamily L σ ↔ ∀ x : X, ∃ i : I, x ∈ L.nonvanishingLocus (σ i) := Iff.rfl

/-- A global section family $\sigma$ is basepoint-free iff $\bigsqcup_i X_{\sigma_i} = \top$. -/
theorem isBasepointFreeFamily_iff_iSup_eq_top {I : Type*} (L : X.Modules)
    [SheafOfModules.isInvertible X L] (σ : I → Γ(L, ⊤)) :
    IsBasepointFreeFamily L σ ↔ (⨆ i : I, L.nonvanishingLocus (σ i)) = ⊤ :=
  ⟨fun h ↦ top_unique fun x _ ↦ Opens.mem_iSup.mpr (h x),
   fun h x ↦ Opens.mem_iSup.mp (h.symm ▸ Opens.mem_top x)⟩

/-- Any `L : InvertibleSheaf X` with a basepoint-free global section family is globally generated.
-/
theorem IsBasepointFreeFamily.isGloballyGenerated {I : Type*} {L : InvertibleSheaf X}
    {σ : I → Γ(L.obj, ⊤)} (hbp : IsBasepointFreeFamily L.obj σ) : L.IsGloballyGenerated := by
  rw [InvertibleSheaf.isGloballyGenerated_iff]; intro x; obtain ⟨i, hi⟩ := hbp x; exact ⟨σ i, hi⟩
section FiniteIndex
variable {I : Type*} [Fintype I]
/-- Active section support $J_\sigma(x) = \{i \in I \mid x \in X_{\sigma_i}\}$ at $x \in X$. -/
noncomputable def sectionActiveSupport (L : X.Modules) [SheafOfModules.isInvertible X L]
    (σ : I → Γ(L, ⊤)) (x : X) : Finset I := by
  classical exact Finset.univ.filter fun i ↦ x ∈ L.nonvanishingLocus (σ i)

/-- Definitional formula expressing `AlgebraicGeometry.sectionActiveSupport` as the filter of
indices whose section does not vanish at $x$. -/
theorem sectionActiveSupport_def (L : X.Modules) [SheafOfModules.isInvertible X L]
    (σ : I → Γ(L, ⊤)) (x : X) [DecidablePred fun i ↦ x ∈ L.nonvanishingLocus (σ i)] :
    sectionActiveSupport L σ x = Finset.univ.filter fun i ↦ x ∈ L.nonvanishingLocus (σ i) := by
  dsimp only [sectionActiveSupport]; congr!

/-- Membership characterization of the active section support
`AlgebraicGeometry.sectionActiveSupport`. -/
@[simp, grind =]
theorem mem_sectionActiveSupport_iff {L : X.Modules} [SheafOfModules.isInvertible X L]
    {σ : I → Γ(L, ⊤)} {x : X} {i : I} :
    i ∈ sectionActiveSupport L σ x ↔ x ∈ L.nonvanishingLocus (σ i) := by
  classical simp [sectionActiveSupport]

/-- When $\sigma$ is basepoint-free on $X$, $J_\sigma(x)$ is nonempty at every $x \in X$. -/
theorem IsBasepointFreeFamily.sectionActiveSupport_nonempty {L : X.Modules}
    [SheafOfModules.isInvertible X L] {σ : I → Γ(L, ⊤)} (hbp : IsBasepointFreeFamily L σ)
    (x : X) : (sectionActiveSupport L σ x).Nonempty := by
  obtain ⟨i, hi⟩ := hbp x; exact ⟨i, mem_sectionActiveSupport_iff.mpr hi⟩

/-- Support level stratum $X_{\sigma, J} = \{x \in X \mid J_\sigma(x) = J\}$ for $J \subseteq I$. -/
def sectionSupportStratum (L : X.Modules) [SheafOfModules.isInvertible X L] (σ : I → Γ(L, ⊤))
    (J : Finset I) : Set X := {x : X | sectionActiveSupport L σ x = J}

/-- Definitional unfolding of `AlgebraicGeometry.sectionSupportStratum`. -/
theorem sectionSupportStratum_def (L : X.Modules) [SheafOfModules.isInvertible X L]
    (σ : I → Γ(L, ⊤)) (J : Finset I) :
    sectionSupportStratum L σ J = {x : X | sectionActiveSupport L σ x = J} := rfl

/-- Membership characterization of the support level stratum
`AlgebraicGeometry.sectionSupportStratum`. -/
@[simp, grind =]
theorem mem_sectionSupportStratum_iff {L : X.Modules} [SheafOfModules.isInvertible X L]
    {σ : I → Γ(L, ⊤)} {J : Finset I} {x : X} :
    x ∈ sectionSupportStratum L σ J ↔ sectionActiveSupport L σ x = J := Iff.rfl
section ExplicitStratumProps
variable (L : X.Modules) [SheafOfModules.isInvertible X L] (σ : I → Γ(L, ⊤))
/-- The support level strata $X_{\sigma, J}$ ($J \subseteq I$) cover the ambient scheme $X$. -/
theorem iUnion_sectionSupportStratum :
    (⋃ J : Finset I, sectionSupportStratum L σ J) = Set.univ := by ext x; simp

/-- Stratum decomposition into open nonvanishing loci and closed vanishing loci. -/
theorem sectionSupportStratum_eq_inter [DecidableEq I] (J : Finset I) :
    sectionSupportStratum L σ J = (⋂ i ∈ J, (L.nonvanishingLocus (σ i) : Set X)) ∩
        ⋂ i ∈ Jᶜ, (L.nonvanishingLocus (σ i) : Set X)ᶜ := by
  ext x
  simp only [mem_sectionSupportStratum_iff, Finset.ext_iff, mem_sectionActiveSupport_iff,
    Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl, Set.mem_compl_iff, SetLike.mem_coe]
  exact ⟨fun hJ ↦ ⟨fun i hi ↦ (hJ i).mpr hi, fun i hi hmem ↦ hi ((hJ i).mp hmem)⟩,
    fun ⟨ho, hc⟩ i ↦ ⟨fun hmem ↦ by_contradiction fun hi ↦ hc i hi hmem, ho i⟩⟩

/-- Every support level stratum $X_{\sigma, J}$ on a scheme $X$ is locally closed. -/
theorem isLocallyClosed_sectionSupportStratum (J : Finset I) :
    IsLocallyClosed (sectionSupportStratum L σ J) := by
  classical
  exact ⟨⋂ i ∈ J, (L.nonvanishingLocus (σ i) : Set X),
    ⋂ i ∈ Jᶜ, (L.nonvanishingLocus (σ i) : Set X)ᶜ,
    J.finite_toSet.isOpen_biInter fun i _ ↦ (L.nonvanishingLocus (σ i)).isOpen,
    isClosed_biInter fun i _ ↦ (L.nonvanishingLocus (σ i)).isOpen.isClosed_compl,
    sectionSupportStratum_eq_inter L σ J⟩

/-- Every support level stratum $X_{\sigma, J}$ on a scheme $X$ is topologically constructible. -/
theorem isTopConstructible_sectionSupportStratum (J : Finset I) :
    Topology.IsTopConstructible (sectionSupportStratum L σ J) :=
  (isLocallyClosed_sectionSupportStratum L σ J).isTopConstructible

/-- On a Noetherian scheme $X$, every support level stratum $X_{\sigma, J}$ is constructible. -/
theorem isConstructible_sectionSupportStratum [IsNoetherian X] (J : Finset I) :
    Topology.IsConstructible (sectionSupportStratum L σ J) :=
  Topology.isTopConstructible_iff_isConstructible.mp
    (isTopConstructible_sectionSupportStratum L σ J)
end ExplicitStratumProps
end FiniteIndex
section PointwiseMumfordWeight
variable {I V k : Type*} [Fintype I] {L : X.Modules} [SheafOfModules.isInvertible X L]
  {σ : I → Γ(L, ⊤)}
/-- Mumford's pointwise torus weight $\max_{j \in J_\sigma(x)} a_j(v)$ at $x \in X$. -/
noncomputable def pointwiseMumfordWeight [Semiring k] [LinearOrder k] [AddCommMonoid V]
    [Module k V] (hbp : IsBasepointFreeFamily L σ) (a : I → V →ₗ[k] k) (x : X) (v : V) : k :=
  mumfordMaxWeight (fun j w ↦ a j w) (sectionActiveSupport L σ x)
    (hbp.sectionActiveSupport_nonempty x) v

/-- Evaluation formula expressing `AlgebraicGeometry.pointwiseMumfordWeight` via
`AlgebraicGeometry.mumfordMaxWeight` on the active section support. -/
@[simp, grind =]
theorem pointwiseMumfordWeight_apply [Semiring k] [LinearOrder k] [AddCommMonoid V] [Module k V]
    (hbp : IsBasepointFreeFamily L σ) (a : I → V →ₗ[k] k) (x : X) (v : V) :
    pointwiseMumfordWeight hbp a x v = mumfordMaxWeight (fun j w ↦ a j w)
      (sectionActiveSupport L σ x) (hbp.sectionActiveSupport_nonempty x) v := rfl

/-- Mumford's pointwise torus weight depends on $x \in X$ only through $J_\sigma(x) \subseteq I$. -/
theorem pointwiseMumfordWeight_eq_of_sectionActiveSupport_eq [Semiring k] [LinearOrder k]
    [AddCommMonoid V] [Module k V] (hbp : IsBasepointFreeFamily L σ) (a : I → V →ₗ[k] k)
    {x₁ x₂ : X} (heq : sectionActiveSupport L σ x₁ = sectionActiveSupport L σ x₂) (v : V) :
    pointwiseMumfordWeight hbp a x₁ v = pointwiseMumfordWeight hbp a x₂ v := by
  rw [pointwiseMumfordWeight_apply, pointwiseMumfordWeight_apply]; congr 1

/-- Positive homogeneity of `pointwiseMumfordWeight` for $c \ge 0$. -/
theorem pointwiseMumfordWeight_smul_of_nonneg [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] (hbp : IsBasepointFreeFamily L σ) (a : I → V →ₗ[k] k) (x : X)
    {c : k} (hc : 0 ≤ c) (v : V) :
    pointwiseMumfordWeight hbp a x (c • v) = c * pointwiseMumfordWeight hbp a x v :=
  mumfordMaxWeight_smul_of_nonneg a (sectionActiveSupport L σ x)
    (hbp.sectionActiveSupport_nonempty x) hc v

/-- Global convexity of $v \mapsto \lambda_{\mathcal{L}, \sigma, a}(x, v)$ on $V$. -/
theorem convexOn_univ_pointwiseMumfordWeight [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] (hbp : IsBasepointFreeFamily L σ) (a : I → V →ₗ[k] k) (x : X) :
    ConvexOn k Set.univ (pointwiseMumfordWeight hbp a x) :=
  convexOn_univ_mumfordMaxWeight a (sectionActiveSupport L σ x)
    (hbp.sectionActiveSupport_nonempty x)
end PointwiseMumfordWeight

/-! ### Projective-line $\mathcal{O}_{\mathbb{P}^1_K}(1)$ coordinate section witnesses -/
section P1Witnesses
variable (K : Type u) [Field K]
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
/-- Global coordinate section $X_i \in \Gamma(\mathbb{P}^1_K, \mathcal{O}_{\mathbb{P}^1_K}(1))$. -/
noncomputable def p1TwistingOneSection (i : Fin 2) : Γ(Proj.twistingSheaf 𝒜 1, ⊤) :=
  Proj.toTwistingSheaf _ rfl ⊤ ⟨projectiveLine.coord K i, projectiveLine.coord_mem K i⟩

/-- Definitional formula for the global coordinate section
`AlgebraicGeometry.p1TwistingOneSection`. -/
theorem p1TwistingOneSection_def (i : Fin 2) : p1TwistingOneSection K i =
    Proj.toTwistingSheaf _ rfl ⊤ ⟨projectiveLine.coord K i, projectiveLine.coord_mem K i⟩ := rfl

/-- The nonvanishing locus of `p1TwistingOneSection K i` on $\mathbb{P}^1_K$ is $D_+(X_i)$. -/
@[simp, grind =]
theorem nonvanishingLocus_p1TwistingOneSection (i : Fin 2) :
    (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (p1TwistingOneSection K i) =
      Proj.basicOpen 𝒜 (projectiveLine.coord K i) :=
  Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
    (fun j : ULift.{u} (Fin 2) ↦ projectiveLine.coord K j.down)
    (fun j ↦ projectiveLine.coord_mem K j.down)
    (by simpa only [iSup_ulift] using projectiveLine.iSup_basicOpen_coord_eq_top K)
    1 ⟨projectiveLine.coord K i, projectiveLine.coord_mem K i⟩

/-- Coordinate sections $(X_0, X_1)$ of $\mathcal{O}_{\mathbb{P}^1_K}(1)$ are basepoint-free. -/
theorem isBasepointFreeFamily_p1TwistingOneSection :
    IsBasepointFreeFamily (Proj.twistingSheaf 𝒜 1) (p1TwistingOneSection K) := by
  rw [isBasepointFreeFamily_iff_iSup_eq_top]; simp_rw [nonvanishingLocus_p1TwistingOneSection]
  exact projectiveLine.iSup_basicOpen_coord_eq_top K

/-- $K$-rational point $[1 : t] \in D_+(X_0) \subseteq \mathbb{P}^1_K$ via $X \mapsto t$. -/
noncomputable def p1ChartZeroPoint (t : K) : projectiveLine K :=
  (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) ≫
    projectiveLine.polynomialChartι K 0) default

/-- Definitional formula for the chart point `AlgebraicGeometry.p1ChartZeroPoint`. -/
theorem p1ChartZeroPoint_def (t : K) : p1ChartZeroPoint K t =
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) ≫
      projectiveLine.polynomialChartι K 0) default := rfl

/-- Every chart point $[1 : t]$ (`p1ChartZeroPoint K t`) lies in $D_+(X_0)$. -/
theorem p1ChartZeroPoint_mem_basicOpen_zero (t : K) :
    p1ChartZeroPoint K t ∈ Proj.basicOpen 𝒜 (projectiveLine.coord K 0) := by
  rw [← projectiveLine.opensRange_polynomialChartι K 0]
  exact ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) default, rfl⟩

/-- The chart point $[1 : t]$ (`p1ChartZeroPoint K t`) lies in $D_+(X_1)$ iff $t \ne 0$. -/
theorem p1ChartZeroPoint_mem_basicOpen_one_iff {t : K} :
    p1ChartZeroPoint K t ∈ Proj.basicOpen 𝒜 (projectiveLine.coord K 1) ↔ t ≠ 0 := by
  rw [← projectiveLine.opensRange_polynomialChartι K 1]
  let p : Spec (.of K) := default
  have hmem := projectiveLine.polynomialChartι_mem_range_iff K 0
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) p)
  change p1ChartZeroPoint K t ∈
    Set.range (projectiveLine.polynomialChartι K (0 : Fin 2).rev) ↔ _ at hmem
  have hrev : (0 : Fin 2).rev = 1 := rfl
  rw [hrev] at hmem
  change p1ChartZeroPoint K t ∈
    ((projectiveLine.polynomialChartι K 1).opensRange : Set (projectiveLine K)) ↔ t ≠ 0
  rw [Scheme.Hom.coe_opensRange, hmem]
  have hid : (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) p).asIdeal =
      Ideal.comap (Polynomial.evalRingHom t) p.asIdeal := rfl
  rw [hid, Ideal.mem_comap, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  exact ⟨fun h ht ↦ h (ht ▸ zero_mem _), fun ht hmem' ↦
    p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hmem' (Ne.isUnit ht))⟩

/-- At $[1 : 0] \in \mathbb{P}^1_K$, the active section support of $(X_0, X_1)$ is $\{0\}$. -/
@[simp, grind =]
theorem sectionActiveSupport_p1TwistingOneSection_zero :
    sectionActiveSupport (Proj.twistingSheaf 𝒜 1) (p1TwistingOneSection K)
      (p1ChartZeroPoint K 0) = {0} := by
  ext i
  rw [mem_sectionActiveSupport_iff, nonvanishingLocus_p1TwistingOneSection, Finset.mem_singleton]
  fin_cases i
  · exact iff_of_true (p1ChartZeroPoint_mem_basicOpen_zero K 0) rfl
  · exact iff_of_false
      (mt (p1ChartZeroPoint_mem_basicOpen_one_iff K).mp (not_not.mpr rfl)) (by decide)

/-- At $[1 : 1] \in \mathbb{P}^1_K$, the active section support of $(X_0, X_1)$ is $\{0, 1\}$. -/
@[simp, grind =]
theorem sectionActiveSupport_p1TwistingOneSection_one :
    sectionActiveSupport (Proj.twistingSheaf 𝒜 1) (p1TwistingOneSection K)
      (p1ChartZeroPoint K 1) = {0, 1} := by
  ext i; rw [mem_sectionActiveSupport_iff, nonvanishingLocus_p1TwistingOneSection]
  fin_cases i
  · exact iff_of_true (p1ChartZeroPoint_mem_basicOpen_zero K 1) (by decide)
  · exact iff_of_true ((p1ChartZeroPoint_mem_basicOpen_one_iff K).mpr one_ne_zero) (by decide)
end P1Witnesses
/-- On any nonempty scheme $X$, the identically zero global section family is not basepoint-free. -/
theorem not_isBasepointFreeFamily_zero [Nonempty X] {I : Type*} (L : X.Modules)
    [SheafOfModules.isInvertible X L] :
    ¬ IsBasepointFreeFamily L (fun _ : I ↦ (0 : Γ(L, ⊤))) := by
  rw [isBasepointFreeFamily_iff]; rintro h
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨_, hi⟩ := h x
  rw [Scheme.Modules.nonvanishingLocus_zero] at hi; exact hi
end BasepointFreeAndStrata

/-! ### Formal difference weights and joint/product support strata -/
section FormalDifferenceWeights
variable {X : Scheme.{u}} {I₁ I₂ V k : Type*}
/-- Difference linear form $\delta_{a, b, l}(j, m) = a_j - l \cdot b_m$ on $I_1 \times I_2$. -/
def diffLinearForm [CommRing k] [AddCommGroup V] [Module k V] (a : I₁ → V →ₗ[k] k)
    (b : I₂ → V →ₗ[k] k) (l : k) (p : I₁ × I₂) : V →ₗ[k] k := a p.1 - l • b p.2

/-- Definitional formula for the difference linear form `AlgebraicGeometry.diffLinearForm`. -/
theorem diffLinearForm_def [CommRing k] [AddCommGroup V] [Module k V] (a : I₁ → V →ₗ[k] k)
    (b : I₂ → V →ₗ[k] k) (l : k) (p : I₁ × I₂) :
    diffLinearForm a b l p = a p.1 - l • b p.2 := rfl

/-- Evaluation formula for `AlgebraicGeometry.diffLinearForm` on a vector $v \in V$. -/
@[simp, grind =]
theorem diffLinearForm_apply [CommRing k] [AddCommGroup V] [Module k V] (a : I₁ → V →ₗ[k] k)
    (b : I₂ → V →ₗ[k] k) (l : k) (p : I₁ × I₂) (v : V) :
    diffLinearForm a b l p v = a p.1 v - l * b p.2 v := by simp [diffLinearForm]
section JointAndProductStrata
variable [Fintype I₁] [Fintype I₂]
/-- Joint support stratum $\{x \in X \mid J_{\sigma_1}(x) = J_1 \land J_{\sigma_2}(x) = J_2\}$. -/
def jointSupportStratum (L₁ : X.Modules) [SheafOfModules.isInvertible X L₁] (σ₁ : I₁ → Γ(L₁, ⊤))
    (L₂ : X.Modules) [SheafOfModules.isInvertible X L₂] (σ₂ : I₂ → Γ(L₂, ⊤)) (J₁ : Finset I₁)
    (J₂ : Finset I₂) : Set X :=
  {x : X | sectionActiveSupport L₁ σ₁ x = J₁ ∧ sectionActiveSupport L₂ σ₂ x = J₂}

/-- Membership characterization of the joint support stratum
`AlgebraicGeometry.jointSupportStratum`. -/
@[simp, grind =]
theorem mem_jointSupportStratum_iff {L₁ : X.Modules} [SheafOfModules.isInvertible X L₁]
    {σ₁ : I₁ → Γ(L₁, ⊤)} {L₂ : X.Modules} [SheafOfModules.isInvertible X L₂]
    {σ₂ : I₂ → Γ(L₂, ⊤)} {J₁ : Finset I₁} {J₂ : Finset I₂} {x : X} :
    x ∈ jointSupportStratum L₁ σ₁ L₂ σ₂ J₁ J₂ ↔
      sectionActiveSupport L₁ σ₁ x = J₁ ∧ sectionActiveSupport L₂ σ₂ x = J₂ := Iff.rfl

/-- Product support stratum $\{x \in X \mid J_{\sigma_1}(x) \times J_{\sigma_2}(x) = J'\}$. -/
def productSupportStratum (L₁ : X.Modules) [SheafOfModules.isInvertible X L₁] (σ₁ : I₁ → Γ(L₁, ⊤))
    (L₂ : X.Modules) [SheafOfModules.isInvertible X L₂] (σ₂ : I₂ → Γ(L₂, ⊤))
    (J' : Finset (I₁ × I₂)) : Set X :=
  {x : X | sectionActiveSupport L₁ σ₁ x ×ˢ sectionActiveSupport L₂ σ₂ x = J'}

/-- Membership characterization of the product support stratum
`AlgebraicGeometry.productSupportStratum`. -/
@[simp, grind =]
theorem mem_productSupportStratum_iff {L₁ : X.Modules} [SheafOfModules.isInvertible X L₁]
    {σ₁ : I₁ → Γ(L₁, ⊤)} {L₂ : X.Modules} [SheafOfModules.isInvertible X L₂]
    {σ₂ : I₂ → Γ(L₂, ⊤)} {J' : Finset (I₁ × I₂)} {x : X} :
    x ∈ productSupportStratum L₁ σ₁ L₂ σ₂ J' ↔
      sectionActiveSupport L₁ σ₁ x ×ˢ sectionActiveSupport L₂ σ₂ x = J' := Iff.rfl
section ExplicitJointProps
variable (L₁ : X.Modules) [SheafOfModules.isInvertible X L₁] (σ₁ : I₁ → Γ(L₁, ⊤))
  (L₂ : X.Modules) [SheafOfModules.isInvertible X L₂] (σ₂ : I₂ → Γ(L₂, ⊤))
/-- Definitional unfolding of `AlgebraicGeometry.jointSupportStratum`. -/
theorem jointSupportStratum_def (J₁ : Finset I₁) (J₂ : Finset I₂) :
    jointSupportStratum L₁ σ₁ L₂ σ₂ J₁ J₂ =
      {x : X | sectionActiveSupport L₁ σ₁ x = J₁ ∧ sectionActiveSupport L₂ σ₂ x = J₂} := rfl

/-- Definitional unfolding of `AlgebraicGeometry.productSupportStratum`. -/
theorem productSupportStratum_def (J' : Finset (I₁ × I₂)) :
    productSupportStratum L₁ σ₁ L₂ σ₂ J' =
      {x : X | sectionActiveSupport L₁ σ₁ x ×ˢ sectionActiveSupport L₂ σ₂ x = J'} := rfl

/-- Every joint support stratum $X_{J_1, J_2}$ equals $X_{\sigma_1, J_1} \cap X_{\sigma_2, J_2}$. -/
theorem jointSupportStratum_eq_inter (J₁ : Finset I₁) (J₂ : Finset I₂) :
    jointSupportStratum L₁ σ₁ L₂ σ₂ J₁ J₂ =
      sectionSupportStratum L₁ σ₁ J₁ ∩ sectionSupportStratum L₂ σ₂ J₂ := rfl

/-- Every joint support stratum $X_{J_1, J_2}$ on a scheme $X$ is locally closed. -/
theorem isLocallyClosed_jointSupportStratum (J₁ : Finset I₁) (J₂ : Finset I₂) :
    IsLocallyClosed (jointSupportStratum L₁ σ₁ L₂ σ₂ J₁ J₂) :=
  (isLocallyClosed_sectionSupportStratum L₁ σ₁ J₁).inter
    (isLocallyClosed_sectionSupportStratum L₂ σ₂ J₂)

/-- Every joint support stratum $X_{J_1, J_2}$ on a scheme $X$ is topologically constructible. -/
theorem isTopConstructible_jointSupportStratum (J₁ : Finset I₁) (J₂ : Finset I₂) :
    Topology.IsTopConstructible (jointSupportStratum L₁ σ₁ L₂ σ₂ J₁ J₂) :=
  (isLocallyClosed_jointSupportStratum L₁ σ₁ L₂ σ₂ J₁ J₂).isTopConstructible

/-- Every product support stratum $X^\times_{J'}$ on a scheme $X$ is topologically constructible. -/
theorem isTopConstructible_productSupportStratum (J' : Finset (I₁ × I₂)) :
    Topology.IsTopConstructible (productSupportStratum L₁ σ₁ L₂ σ₂ J') := by
  classical
  have heq : productSupportStratum L₁ σ₁ L₂ σ₂ J' =
      ⋃ p : {p : Finset I₁ × Finset I₂ // p.1 ×ˢ p.2 = J'},
        jointSupportStratum L₁ σ₁ L₂ σ₂ p.1.1 p.1.2 := by
    ext x
    simp only [mem_productSupportStratum_iff, Set.mem_iUnion, mem_jointSupportStratum_iff,
      Subtype.exists, Prod.exists]
    exact ⟨fun hx ↦ ⟨sectionActiveSupport L₁ σ₁ x, sectionActiveSupport L₂ σ₂ x, hx, rfl, rfl⟩,
      fun ⟨J₁, J₂, hprod, h₁, h₂⟩ ↦ by rw [h₁, h₂, hprod]⟩
  rw [heq]
  exact Topology.IsTopConstructible.iUnion fun p ↦
    isTopConstructible_jointSupportStratum L₁ σ₁ L₂ σ₂ p.1.1 p.1.2

/-- On a Noetherian scheme $X$, every product support stratum $X^\times_{J'}$ is constructible. -/
theorem isConstructible_productSupportStratum [IsNoetherian X] (J' : Finset (I₁ × I₂)) :
    Topology.IsConstructible (productSupportStratum L₁ σ₁ L₂ σ₂ J') :=
  Topology.isTopConstructible_iff_isConstructible.mp
    (isTopConstructible_productSupportStratum L₁ σ₁ L₂ σ₂ J')
end ExplicitJointProps
end JointAndProductStrata
section DiffWeights
variable [CommRing k] [LinearOrder k] [AddCommGroup V] [Module k V]
/-- Formal difference weight $\lambda_{\max, a}(J_1, v) - l \cdot \lambda_{\max, b}(J_2, v)$. -/
def diffSupportWeight (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k) (l : k)
    (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty) (J₂ : Finset I₂) (hJ₂ : J₂.Nonempty) (v : V) : k :=
  mumfordMaxWeight (fun j w ↦ a j w) J₁ hJ₁ v - l * mumfordMaxWeight (fun m w ↦ b m w) J₂ hJ₂ v

/-- Definitional formula for `AlgebraicGeometry.diffSupportWeight` in terms of
`AlgebraicGeometry.mumfordMaxWeight`. -/
theorem diffSupportWeight_def (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k) (l : k)
    (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty) (J₂ : Finset I₂) (hJ₂ : J₂.Nonempty) (v : V) :
    diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂ v =
      mumfordMaxWeight (fun j w ↦ a j w) J₁ hJ₁ v -
        l * mumfordMaxWeight (fun m w ↦ b m w) J₂ hJ₂ v := rfl

/-- At maximizers $(j_0, m_0) \in J_1 \times J_2$, `diffSupportWeight` equals `diffLinearForm`. -/
theorem diffSupportWeight_eq_diffLinearForm_of_maximizer (a : I₁ → V →ₗ[k] k)
    (b : I₂ → V →ₗ[k] k) (l : k) {J₁ : Finset I₁} (hJ₁ : J₁.Nonempty) {J₂ : Finset I₂}
    (hJ₂ : J₂.Nonempty) {v : V} {j₀ : I₁} (hj₀ : j₀ ∈ J₁)
    (hmax₁ : ∀ j ∈ J₁, a j v ≤ a j₀ v) {m₀ : I₂} (hm₀ : m₀ ∈ J₂)
    (hmax₂ : ∀ m ∈ J₂, b m v ≤ b m₀ v) :
    diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂ v = diffLinearForm a b l (j₀, m₀) v := by
  rw [diffSupportWeight_def,
    mumfordMaxWeight_eq_of_maximizer (fun j w ↦ a j w) hJ₁ hj₀ hmax₁,
    mumfordMaxWeight_eq_of_maximizer (fun m w ↦ b m w) hJ₂ hm₀ hmax₂, diffLinearForm_apply]

/-- Every $v \in V$ attains `diffSupportWeight` at some $p \in J_1 \times J_2$. -/
theorem exists_mem_product_diffSupportWeight_eq (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k)
    (l : k) (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty) (J₂ : Finset I₂) (hJ₂ : J₂.Nonempty) (v : V) :
    ∃ p ∈ J₁ ×ˢ J₂, diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂ v = diffLinearForm a b l p v := by
  obtain ⟨j₀, hj₀, heq₁⟩ := exists_mem_mumfordMaxWeight_eq (fun j w ↦ a j w) J₁ hJ₁ v
  obtain ⟨m₀, hm₀, heq₂⟩ := exists_mem_mumfordMaxWeight_eq (fun m w ↦ b m w) J₂ hJ₂ v
  refine ⟨(j₀, m₀), Finset.mem_product.mpr ⟨hj₀, hm₀⟩, ?_⟩
  rw [diffSupportWeight_def, heq₁, heq₂, diffLinearForm_apply]

/-- Positive homogeneity of `diffSupportWeight` for $c \ge 0$. -/
theorem diffSupportWeight_smul_of_nonneg [IsStrictOrderedRing k] (a : I₁ → V →ₗ[k] k)
    (b : I₂ → V →ₗ[k] k) (l : k) (J₁ : Finset I₁) (hJ₁ : J₁.Nonempty) (J₂ : Finset I₂)
    (hJ₂ : J₂.Nonempty) {c : k} (hc : 0 ≤ c) (v : V) :
    diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂ (c • v) =
      c * diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂ v := by
  rw [diffSupportWeight_def, diffSupportWeight_def, mumfordMaxWeight_smul_of_nonneg a J₁ hJ₁ hc v,
    mumfordMaxWeight_smul_of_nonneg b J₂ hJ₂ hc v]; ring
section PointwiseDiff
variable [Fintype I₁] [Fintype I₂] {L₁ : X.Modules} [SheafOfModules.isInvertible X L₁]
  {σ₁ : I₁ → Γ(L₁, ⊤)} {L₂ : X.Modules} [SheafOfModules.isInvertible X L₂] {σ₂ : I₂ → Γ(L₂, ⊤)}
/-- Pointwise formal difference weight $\Delta_l(J_{\sigma_1}(x), J_{\sigma_2}(x); v)$. -/
noncomputable def pointwiseDiffWeight (hbp₁ : IsBasepointFreeFamily L₁ σ₁)
    (hbp₂ : IsBasepointFreeFamily L₂ σ₂) (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k) (l : k)
    (x : X) (v : V) : k :=
  diffSupportWeight a b l (sectionActiveSupport L₁ σ₁ x) (hbp₁.sectionActiveSupport_nonempty x)
    (sectionActiveSupport L₂ σ₂ x) (hbp₂.sectionActiveSupport_nonempty x) v

/-- Evaluation formula expressing `AlgebraicGeometry.pointwiseDiffWeight` via
`AlgebraicGeometry.diffSupportWeight` on the active section supports. -/
@[simp, grind =]
theorem pointwiseDiffWeight_apply (hbp₁ : IsBasepointFreeFamily L₁ σ₁)
    (hbp₂ : IsBasepointFreeFamily L₂ σ₂) (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k) (l : k)
    (x : X) (v : V) :
    pointwiseDiffWeight hbp₁ hbp₂ a b l x v = diffSupportWeight a b l
      (sectionActiveSupport L₁ σ₁ x) (hbp₁.sectionActiveSupport_nonempty x)
      (sectionActiveSupport L₂ σ₂ x) (hbp₂.sectionActiveSupport_nonempty x) v := rfl

/-- `pointwiseDiffWeight` depends on $x \in X$ only through $(J_{\sigma_1}(x), J_{\sigma_2}(x))$. -/
theorem pointwiseDiffWeight_eq_of_sectionActiveSupport_eq (hbp₁ : IsBasepointFreeFamily L₁ σ₁)
    (hbp₂ : IsBasepointFreeFamily L₂ σ₂) (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k) (l : k)
    {x₁ x₂ : X} (heq₁ : sectionActiveSupport L₁ σ₁ x₁ = sectionActiveSupport L₁ σ₁ x₂)
    (heq₂ : sectionActiveSupport L₂ σ₂ x₁ = sectionActiveSupport L₂ σ₂ x₂) (v : V) :
    pointwiseDiffWeight hbp₁ hbp₂ a b l x₁ v = pointwiseDiffWeight hbp₁ hbp₂ a b l x₂ v := by
  rw [pointwiseDiffWeight_apply, pointwiseDiffWeight_apply]; congr 1

/-- Every $(x, v)$ attains `pointwiseDiffWeight` at some $p \in J_{\sigma_1}(x) \times
J_{\sigma_2}(x)$. -/
theorem exists_mem_product_pointwiseDiffWeight_eq (hbp₁ : IsBasepointFreeFamily L₁ σ₁)
    (hbp₂ : IsBasepointFreeFamily L₂ σ₂) (a : I₁ → V →ₗ[k] k) (b : I₂ → V →ₗ[k] k) (l : k)
    (x : X) (v : V) :
    ∃ p ∈ sectionActiveSupport L₁ σ₁ x ×ˢ sectionActiveSupport L₂ σ₂ x,
      pointwiseDiffWeight hbp₁ hbp₂ a b l x v = diffLinearForm a b l p v :=
  exists_mem_product_diffSupportWeight_eq a b l
    (sectionActiveSupport L₁ σ₁ x) (hbp₁.sectionActiveSupport_nonempty x)
    (sectionActiveSupport L₂ σ₂ x) (hbp₂.sectionActiveSupport_nonempty x) v
end PointwiseDiff
end DiffWeights
end FormalDifferenceWeights
end AlgebraicGeometry

/-! ### Finite-ray conical hulls and cone-linearity on `PointedCone` -/

namespace PointedCone
section HullAndLinearity
variable {k R V : Type*} [Semiring k] [PartialOrder k] [IsOrderedRing k]
  [AddCommMonoid V] [Module k V]
/-- Finite-ray conical hull characterization: $v \in \mathrm{cone}_k(\varphi(\sigma))$ iff
$v = \sum_{r \in \sigma} c_r \varphi_r$ for some scalars $c_r \ge 0$ ($r \in \sigma$). -/
theorem mem_hull_image_finset_iff (ray : R → V) (σ : Finset R) (v : V) :
    v ∈ PointedCone.hull k (ray '' (σ : Set R)) ↔
      ∃ c : R → k, (∀ r ∈ σ, 0 ≤ c r) ∧ ∑ r ∈ σ, c r • ray r = v := by
  classical
  refine ⟨fun hv ↦ ?_, ?_⟩
  · induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      exact ⟨fun j ↦ if j = r then 1 else 0,
        fun j _ ↦ by dsimp only; split_ifs <;> simp [zero_le_one],
        by simp [Finset.mem_coe.mp hr]⟩
    | zero => exact ⟨0, fun _ _ ↦ le_rfl, by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨c₁, hc₁, rfl⟩ := hx; obtain ⟨c₂, hc₂, rfl⟩ := hy
      exact ⟨fun r ↦ c₁ r + c₂ r, fun r hr ↦ add_nonneg (hc₁ r hr) (hc₂ r hr),
        by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul a _ _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨fun r ↦ a.1 * c r, fun r hr ↦ mul_nonneg a.2 (hc r hr),
        by simp [mul_smul, ← Finset.smul_sum]⟩
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ fun r hr ↦
      Submodule.smul_mem _ (⟨c r, hc r hr⟩ : {x : k // 0 ≤ x})
        (PointedCone.subset_hull ⟨r, hr, rfl⟩)

/-- Cone-linearity of $w : V \to k$ on a pointed cone $C \subseteq V$. -/
def IsLinearOn (C : PointedCone k V) (w : V → k) : Prop := ∃ ψ : V →ₗ[k] k, ∀ v ∈ C, w v = ψ v

/-- Definitional unfolding of `PointedCone.IsLinearOn`. -/
theorem isLinearOn_def (C : PointedCone k V) (w : V → k) :
    C.IsLinearOn w = ∃ ψ : V →ₗ[k] k, ∀ v ∈ C, w v = ψ v := rfl

/-- Equivalence characterization of `PointedCone.IsLinearOn`. -/
@[grind =]
theorem isLinearOn_iff {C : PointedCone k V} {w : V → k} :
    C.IsLinearOn w ↔ ∃ ψ : V →ₗ[k] k, ∀ v ∈ C, w v = ψ v := Iff.rfl

/-- Every global $k$-linear form $\psi : V \to_k k$ is cone-linear on every pointed cone $C$. -/
theorem isLinearOn_linearMap (C : PointedCone k V) (ψ : V →ₗ[k] k) :
    C.IsLinearOn (fun v ↦ ψ v) := ⟨ψ, fun _ _ ↦ rfl⟩
end HullAndLinearity
end PointedCone
namespace AlgebraicGeometry

/-! ### Chamber cone-linearity, ray positivity reductions, and admissible ray covers -/
section ConeRayPositivity
section OrderedRing
variable {R V k : Type*} [CommRing k] [LinearOrder k] [IsOrderedRing k]
  [AddCommGroup V] [Module k V]
/-- At a common ray maximizer $j_0 \in J$, `mumfordMaxWeight` is cone-linear on
$\mathrm{cone}_k(\varphi(\sigma))$. -/
theorem isLinearOn_hull_mumfordMaxWeight_of_maximizer {I : Type*} (a : I → V →ₗ[k] k)
    {J : Finset I} (hJ : J.Nonempty) {ray : R → V} {σ : Finset R} {j₀ : I} (hj₀ : j₀ ∈ J)
    (hmax : ∀ r ∈ σ, ∀ j ∈ J, a j (ray r) ≤ a j₀ (ray r)) :
    (PointedCone.hull k (ray '' (σ : Set R))).IsLinearOn
      (mumfordMaxWeight (fun j v ↦ a j v) J hJ) := by
  refine ⟨a j₀, fun v hv ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := (PointedCone.mem_hull_image_finset_iff ray σ v).mp hv
  refine mumfordMaxWeight_eq_of_maximizer (fun j w ↦ a j w) hJ hj₀ fun j hj ↦ ?_
  rw [map_sum, map_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hmax r hr j hj) (hc r hr)

/-- At simultaneous ray maximizers $(j_0, m_0)$, `diffSupportWeight` is cone-linear on
$\mathrm{cone}_k(\varphi(\sigma))$. -/
theorem isLinearOn_hull_diffSupportWeight_of_maximizer {I₁ I₂ : Type*} (a : I₁ → V →ₗ[k] k)
    (b : I₂ → V →ₗ[k] k) (l : k) {J₁ : Finset I₁} (hJ₁ : J₁.Nonempty) {J₂ : Finset I₂}
    (hJ₂ : J₂.Nonempty) {ray : R → V} {σ : Finset R} {j₀ : I₁} (hj₀ : j₀ ∈ J₁)
    (hmax₁ : ∀ r ∈ σ, ∀ j ∈ J₁, a j (ray r) ≤ a j₀ (ray r)) {m₀ : I₂} (hm₀ : m₀ ∈ J₂)
    (hmax₂ : ∀ r ∈ σ, ∀ m ∈ J₂, b m (ray r) ≤ b m₀ (ray r)) :
    (PointedCone.hull k (ray '' (σ : Set R))).IsLinearOn
      (diffSupportWeight a b l J₁ hJ₁ J₂ hJ₂) := by
  refine ⟨diffLinearForm a b l (j₀, m₀), fun v hv ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := (PointedCone.mem_hull_image_finset_iff ray σ v).mp hv
  refine diffSupportWeight_eq_diffLinearForm_of_maximizer a b l hJ₁ hJ₂ hj₀
    (fun j hj ↦ ?_) hm₀ (fun m hm ↦ ?_)
  · rw [map_sum, map_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmax₁ r hr j hj) (hc r hr)
  · rw [map_sum, map_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmax₂ r hr m hm) (hc r hr)

/-- Nonnegativity of a cone-linear weight $w$ on $\mathrm{cone}_k(\varphi(\sigma))$ reduces to $r
\in \sigma$. -/
theorem forall_hull_nonneg_iff {ray : R → V} {σ : Finset R} {w : V → k}
    (hw : (PointedCone.hull k (ray '' (σ : Set R))).IsLinearOn w) :
    (∀ v ∈ PointedCone.hull k (ray '' (σ : Set R)), 0 ≤ w v) ↔ ∀ r ∈ σ, 0 ≤ w (ray r) := by
  obtain ⟨ψ, hψ⟩ := hw
  refine ⟨fun hv r hr ↦ hv (ray r) (PointedCone.subset_hull ⟨r, hr, rfl⟩), fun hray v hv ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := (PointedCone.mem_hull_image_finset_iff ray σ v).mp hv
  rw [hψ _ hv, map_sum]; refine Finset.sum_nonneg fun r hr ↦ ?_
  rw [map_smul, smul_eq_mul, ← hψ (ray r) (PointedCone.subset_hull ⟨r, hr, rfl⟩)]
  exact mul_nonneg (hc r hr) (hray r hr)
end OrderedRing
/-- Negative witness: $x \mapsto x + 1$ on $\mathbb{R}$ is not cone-linear on
$\mathrm{cone}_{\mathbb{R}}(\{-1, 1\})$. -/
theorem not_isLinearOn_hull_add_one_real :
    ¬ (PointedCone.hull ℝ ({-1, 1} : Set ℝ)).IsLinearOn (fun x : ℝ ↦ x + 1) := by
  rw [PointedCone.isLinearOn_iff]; rintro ⟨ψ, hψ⟩
  have h0 := hψ 0 (Submodule.zero_mem _); rw [map_zero] at h0; linarith

/-- Strict positivity of a cone-linear weight $w$ on $\mathrm{cone}_k(\varphi(\sigma)) \setminus
\{0\}$ reduces to nonzero rays. -/
theorem forall_hull_pos_iff {R V k : Type*} [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]
    [AddCommGroup V] [Module k V] {ray : R → V} {σ : Finset R} {w : V → k}
    (hw : (PointedCone.hull k (ray '' (σ : Set R))).IsLinearOn w)
    (hray_ne : ∀ r ∈ σ, ray r ≠ 0) :
    (∀ v ∈ PointedCone.hull k (ray '' (σ : Set R)), v ≠ 0 → 0 < w v) ↔
      ∀ r ∈ σ, 0 < w (ray r) := by
  obtain ⟨ψ, hψ⟩ := hw
  refine ⟨fun hv r hr ↦ hv (ray r) (PointedCone.subset_hull ⟨r, hr, rfl⟩) (hray_ne r hr),
    fun hpos v hv hv_ne ↦ ?_⟩
  rw [hψ v hv]
  obtain ⟨c, hc, rfl⟩ := (PointedCone.mem_hull_image_finset_iff ray σ v).mp hv
  have hex : ∃ r₀ ∈ σ, c r₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (Finset.sum_eq_zero fun r hr ↦ by rw [hall r hr, zero_smul])
  obtain ⟨r₀, hr₀, hcr₀_ne⟩ := hex
  rw [map_sum]; refine Finset.sum_pos' (fun r hr ↦ ?_) ⟨r₀, hr₀, ?_⟩
  · rw [map_smul, smul_eq_mul, ← hψ (ray r) (PointedCone.subset_hull ⟨r, hr, rfl⟩)]
    exact mul_nonneg (hc r hr) (le_of_lt (hpos r hr))
  · rw [map_smul, smul_eq_mul, ← hψ (ray r₀) (PointedCone.subset_hull ⟨r₀, hr₀, rfl⟩)]
    exact mul_pos (lt_of_le_of_ne' (hc r₀ hr₀) hcr₀_ne) (hpos r₀ hr₀)

/-- Active ray set $J(\Sigma) = \bigcup_{\sigma \in \Sigma} \sigma \subseteq R$ of `cones`. -/
noncomputable def activeRaySet {R : Type*} (cones : Finset (Finset R)) : Finset R := by
  classical exact cones.biUnion id

/-- Definitional formula expressing `AlgebraicGeometry.activeRaySet` as the finite union of cones.
-/
theorem activeRaySet_def {R : Type*} [DecidableEq R] (cones : Finset (Finset R)) :
    activeRaySet cones = cones.biUnion id := by dsimp only [activeRaySet]; congr!

/-- Membership characterization of the active ray set `AlgebraicGeometry.activeRaySet`. -/
@[simp, grind =]
theorem mem_activeRaySet_iff {R : Type*} {cones : Finset (Finset R)} {r : R} :
    r ∈ activeRaySet cones ↔ ∃ σ ∈ cones, r ∈ σ := by classical simp [activeRaySet]

/-- Tuple $(\varphi, \Sigma, A_{\mathrm{adm}}, w)$ is an **admissible polyhedral ray cover** over
$k$. -/
def IsAdmissibleRayCover (k : Type*) {R V : Type*} [CommRing k] [LinearOrder k] [IsOrderedRing k]
    [AddCommGroup V] [Module k V] (ray : R → V) (cones : Finset (Finset R)) (adm : Set V)
    (w : V → k) : Prop :=
  (0 : V) ∉ adm ∧ (∀ v ∈ adm, ∃ σ ∈ cones, v ∈ PointedCone.hull k (ray '' (σ : Set R))) ∧
    (∀ σ ∈ cones, ∀ r ∈ σ, ray r ∈ adm) ∧
    ∀ σ ∈ cones, (PointedCone.hull k (ray '' (σ : Set R))).IsLinearOn w
section AdmissibleAPI
variable {R V : Type*} [AddCommGroup V]
/-- Definitional unfolding of `AlgebraicGeometry.IsAdmissibleRayCover`. -/
theorem isAdmissibleRayCover_def (k : Type*) [CommRing k] [LinearOrder k] [IsOrderedRing k]
    [Module k V] (ray : R → V) (cones : Finset (Finset R)) (adm : Set V)
    (w : V → k) : IsAdmissibleRayCover k ray cones adm w =
      ((0 : V) ∉ adm ∧ (∀ v ∈ adm, ∃ σ ∈ cones, v ∈ PointedCone.hull k (ray '' (σ : Set R))) ∧
        (∀ σ ∈ cones, ∀ r ∈ σ, ray r ∈ adm) ∧
        ∀ σ ∈ cones, (PointedCone.hull k (ray '' (σ : Set R))).IsLinearOn w) := rfl

/-- Equivalence characterization of `AlgebraicGeometry.IsAdmissibleRayCover`. -/
@[grind =]
theorem isAdmissibleRayCover_iff {k : Type*} [CommRing k] [LinearOrder k] [IsOrderedRing k]
    [Module k V] {ray : R → V} {cones : Finset (Finset R)} {adm : Set V}
    {w : V → k} : IsAdmissibleRayCover k ray cones adm w ↔
      (0 : V) ∉ adm ∧ (∀ v ∈ adm, ∃ σ ∈ cones, v ∈ PointedCone.hull k (ray '' (σ : Set R))) ∧
        (∀ σ ∈ cones, ∀ r ∈ σ, ray r ∈ adm) ∧
        ∀ σ ∈ cones, (PointedCone.hull k (ray '' (σ : Set R))).IsLinearOn w := Iff.rfl
end AdmissibleAPI
/-- Ray positivity reduction on an admissible polyhedral ray cover over a strictly ordered ring $k$.
-/
theorem IsAdmissibleRayCover.forall_pos_iff {k R V : Type*} [CommRing k] [LinearOrder k]
    [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] {ray : R → V}
    {cones : Finset (Finset R)} {adm : Set V} {w : V → k}
    (hadm : IsAdmissibleRayCover k ray cones adm w) :
    (∀ v ∈ adm, 0 < w v) ↔ ∀ r ∈ activeRaySet cones, 0 < w (ray r) := by
  rcases hadm with ⟨h0, hcov, hray, hlin⟩
  refine ⟨fun hv r hr ↦ ?_, fun hpos v hv ↦ ?_⟩
  · obtain ⟨σ, hσ, hrσ⟩ := mem_activeRaySet_iff.mp hr; exact hv (ray r) (hray σ hσ r hrσ)
  · obtain ⟨σ, hσ, hvσ⟩ := hcov v hv
    have hray_ne : ∀ r ∈ σ, ray r ≠ 0 := fun r hr heq ↦ h0 (heq ▸ hray σ hσ r hr)
    exact (forall_hull_pos_iff (hlin σ hσ) hray_ne).mpr
      (fun r hr ↦ hpos r (mem_activeRaySet_iff.mpr ⟨σ, hσ, hr⟩)) v hvσ (fun h ↦ h0 (h ▸ hv))

/-- Ray nonnegativity reduction on an admissible polyhedral ray cover. -/
theorem IsAdmissibleRayCover.forall_nonneg_iff {k R V : Type*} [CommRing k] [LinearOrder k]
    [IsOrderedRing k] [AddCommGroup V] [Module k V] {ray : R → V} {cones : Finset (Finset R)}
    {adm : Set V} {w : V → k} (hadm : IsAdmissibleRayCover k ray cones adm w) :
    (∀ v ∈ adm, 0 ≤ w v) ↔ ∀ r ∈ activeRaySet cones, 0 ≤ w (ray r) := by
  rcases hadm with ⟨_, hcov, hray, hlin⟩
  refine ⟨fun hv r hr ↦ ?_, fun hnn v hv ↦ ?_⟩
  · obtain ⟨σ, hσ, hrσ⟩ := mem_activeRaySet_iff.mp hr; exact hv (ray r) (hray σ hσ r hrσ)
  · obtain ⟨σ, hσ, hvσ⟩ := hcov v hv
    exact (forall_hull_nonneg_iff (hlin σ hσ)).mpr
      (fun r hr ↦ hnn r (mem_activeRaySet_iff.mpr ⟨σ, hσ, hr⟩)) v hvσ

private lemma isLinearOn_twoRay_scaled {k : Type*} [CommRing k] [LinearOrder k]
    [IsStrictOrderedRing k] (a : k) {σ : Finset (Fin 2)}
    (hσ : σ ∈ ({{0}, {1}} : Finset (Finset (Fin 2)))) :
    (PointedCone.hull k (![-1, (1 : k)] '' (σ : Set (Fin 2)))).IsLinearOn
      (fun v : k ↦ a * |v|) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · refine ⟨(-a) • (LinearMap.id : k →ₗ[k] k), fun v hv ↦ ?_⟩
    obtain ⟨c, hc, hv_eq⟩ := (PointedCone.mem_hull_image_finset_iff ![-1, (1 : k)] {0} v).mp hv
    have hv' : v = -c 0 := by simpa using hv_eq.symm
    simp [abs_of_nonpos (hv' ▸ neg_nonpos.mpr (hc 0 (Finset.mem_singleton_self 0)))]
  · refine ⟨a • (LinearMap.id : k →ₗ[k] k), fun v hv ↦ ?_⟩
    obtain ⟨c, hc, hv_eq⟩ := (PointedCone.mem_hull_image_finset_iff ![-1, (1 : k)] {1} v).mp hv
    have hv' : v = c 1 := by simpa using hv_eq.symm
    simp [abs_of_nonneg (hv' ▸ hc 1 (Finset.mem_singleton_self 1))]

private lemma exists_mem_twoRay_hull {k : Type*} [CommRing k] [LinearOrder k]
    [IsStrictOrderedRing k] {x : k} (hx : x ≠ 0) :
    ∃ σ ∈ ({{0}, {1}} : Finset (Finset (Fin 2))),
      x ∈ PointedCone.hull k (![-1, (1 : k)] '' (σ : Set (Fin 2))) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · exact ⟨{0}, by simp, (PointedCone.mem_hull_image_finset_iff ![-1, (1 : k)] {0} x).mpr
      ⟨fun _ ↦ -x, fun _ _ ↦ neg_nonneg.mpr hneg.le, by simp⟩⟩
  · exact ⟨{1}, by simp, (PointedCone.mem_hull_image_finset_iff ![-1, (1 : k)] {1} x).mpr
      ⟨fun _ ↦ x, fun _ _ ↦ hpos.le, by simp⟩⟩

private lemma twoRay_mem_ne_zero {k : Type*} [CommRing k] [LinearOrder k] [IsStrictOrderedRing k]
    {σ : Finset (Fin 2)} (hσ : σ ∈ ({{0}, {1}} : Finset (Finset (Fin 2)))) {r : Fin 2}
    (hr : r ∈ σ) : ![-1, (1 : k)] r ∈ {x : k | x ≠ 0} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl <;> (simp only [Finset.mem_singleton] at hr; subst hr; simp)

/-- Positive witness: `![-1, 1]` with `{{0}, {1}}` and `abs` is an admissible ray cover of $k
\setminus \{0\}$. -/
theorem isAdmissibleRayCover_twoRayAbs (k : Type*) [CommRing k] [LinearOrder k]
    [IsStrictOrderedRing k] :
    IsAdmissibleRayCover k ![-1, (1 : k)] ({{0}, {1}} : Finset (Finset (Fin 2)))
      {x : k | x ≠ 0} abs :=
  ⟨by simp, fun _ hx ↦ exists_mem_twoRay_hull hx, fun _ hσ _ hr ↦ twoRay_mem_ne_zero hσ hr,
    fun _ hσ ↦ by simpa using isLinearOn_twoRay_scaled (1 : k) hσ⟩

/-- Negative witness: taking $A_{\mathrm{adm}} = \mathbb{R}$ fails `IsAdmissibleRayCover` since $0
\in \mathbb{R}$. -/
theorem not_isAdmissibleRayCover_univ_real :
    ¬ IsAdmissibleRayCover ℝ ![-1, (1 : ℝ)] ({{0}, {1}} : Finset (Finset (Fin 2))) Set.univ id :=
  fun ⟨h0, _⟩ ↦ h0 (Set.mem_univ 0)
end ConeRayPositivity

/-! ### Stratified torus and group stability constructibility and Zariski openness -/
section StratifiedStability
section StratificationDefs
variable {H A R V k : Type*} [TopologicalSpace H] [CommRing k] [LinearOrder k] [IsOrderedRing k]
  [AddCommGroup V] [Module k V]
/-- Constructible ray stratification of `baseLocus` ($H_{\mathrm{normal}} \subseteq H$) with
stratum-constant active rays `raySupport α` and ray weights `stratumRayWeight α`. -/
def IsConstructibleRayStratification (baseLocus : Set H) (stratum : A → Set H)
    (raySupport : A → Finset R) (stratumRayWeight : A → R → k) (ray : H → R → V)
    (cones : H → Finset (Finset R)) (adm : H → Set V) (w : H → V → k) : Prop :=
  (∀ α : A, Topology.IsTopConstructible (stratum α)) ∧ (⋃ α : A, stratum α) = baseLocus ∧
    ∀ α : A, ∀ h ∈ stratum α, IsAdmissibleRayCover k (ray h) (cones h) (adm h) (w h) ∧
      activeRaySet (cones h) = raySupport α ∧
      ∀ r ∈ raySupport α, w h (ray h r) = stratumRayWeight α r

/-- Definitional unfolding of `AlgebraicGeometry.IsConstructibleRayStratification`. -/
theorem isConstructibleRayStratification_def (baseLocus : Set H) (stratum : A → Set H)
    (raySupport : A → Finset R) (stratumRayWeight : A → R → k) (ray : H → R → V)
    (cones : H → Finset (Finset R)) (adm : H → Set V) (w : H → V → k) :
    IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones adm w =
      ((∀ α : A, Topology.IsTopConstructible (stratum α)) ∧ (⋃ α : A, stratum α) = baseLocus ∧
        ∀ α : A, ∀ h ∈ stratum α, IsAdmissibleRayCover k (ray h) (cones h) (adm h) (w h) ∧
          activeRaySet (cones h) = raySupport α ∧
          ∀ r ∈ raySupport α, w h (ray h r) = stratumRayWeight α r) := rfl

/-- Equivalence characterization of `AlgebraicGeometry.IsConstructibleRayStratification`. -/
@[grind =]
theorem isConstructibleRayStratification_iff {baseLocus : Set H} {stratum : A → Set H}
    {raySupport : A → Finset R} {stratumRayWeight : A → R → k} {ray : H → R → V}
    {cones : H → Finset (Finset R)} {adm : H → Set V} {w : H → V → k} :
    IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones adm w ↔
      (∀ α : A, Topology.IsTopConstructible (stratum α)) ∧ (⋃ α : A, stratum α) = baseLocus ∧
        ∀ α : A, ∀ h ∈ stratum α, IsAdmissibleRayCover k (ray h) (cones h) (adm h) (w h) ∧
          activeRaySet (cones h) = raySupport α ∧
          ∀ r ∈ raySupport α, w h (ray h r) = stratumRayWeight α r := Iff.rfl

/-- For `[Finite A]`, the covered base locus `baseLocus` is topologically constructible in $H$. -/
theorem IsConstructibleRayStratification.isTopConstructible_baseLocus [Finite A] {baseLocus : Set H}
    {stratum : A → Set H} {raySupport : A → Finset R} {stratumRayWeight : A → R → k}
    {ray : H → R → V} {cones : H → Finset (Finset R)} {adm : H → Set V} {w : H → V → k}
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w) : Topology.IsTopConstructible baseLocus := by
  rw [← hS.2.1]; exact Topology.IsTopConstructible.iUnion hS.1
end StratificationDefs
section StrictOrderedStratification
variable {H A R V k : Type*} [TopologicalSpace H] [CommRing k] [LinearOrder k]
  [IsStrictOrderedRing k] [AddCommGroup V] [Module k V]
  {baseLocus : Set H} {stratum : A → Set H} {raySupport : A → Finset R}
  {stratumRayWeight : A → R → k} {ray : H → R → V} {cones : H → Finset (Finset R)}
  {adm : H → Set V} {w : H → V → k}
/-- Stratum-union formula for the torus-stable locus $\{h \in H_{\mathrm{normal}} \mid \forall v \in
A_{\mathrm{adm}, h},\; w_h(v) > 0\}$. -/
theorem IsConstructibleRayStratification.torusStableLocus_eq_iUnion
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w)
    [DecidablePred fun α : A ↦ ∀ r ∈ raySupport α, 0 < stratumRayWeight α r] :
    {h ∈ baseLocus | ∀ v ∈ adm h, 0 < w h v} =
      ⋃ α : A, if ∀ r ∈ raySupport α, 0 < stratumRayWeight α r then stratum α else ∅ := by
  rcases hS with ⟨_, hun, hpt⟩
  ext h; simp only [Set.mem_ofPred_eq, ← hun, Set.mem_iUnion]
  refine ⟨fun ⟨⟨α, hα⟩, hpos⟩ ↦ ?_, fun ⟨α, hmem⟩ ↦ ?_⟩
  · obtain ⟨hadm, hact, hwt⟩ := hpt α h hα
    have hray : ∀ r ∈ raySupport α, 0 < stratumRayWeight α r := fun r hr ↦
      hwt r hr ▸ hadm.forall_pos_iff.mp hpos r (hact ▸ hr)
    exact ⟨α, by rwa [ite_eq_left hray]⟩
  · by_cases hray : ∀ r ∈ raySupport α, 0 < stratumRayWeight α r
    · rw [ite_eq_left hray] at hmem; obtain ⟨hadm, hact, hwt⟩ := hpt α h hmem
      refine ⟨⟨α, hmem⟩, hadm.forall_pos_iff.mpr fun r hr ↦ ?_⟩
      exact hwt r (hact ▸ hr) ▸ hray r (hact ▸ hr)
    · rw [ite_eq_right hray] at hmem; exact False.elim hmem

/-- For `[Finite A]`, the torus-stable locus is topologically constructible in $H$. -/
theorem IsConstructibleRayStratification.isTopConstructible_torusStableLocus [Finite A]
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w) :
    Topology.IsTopConstructible {h ∈ baseLocus | ∀ v ∈ adm h, 0 < w h v} := by
  classical
  rw [hS.torusStableLocus_eq_iUnion]; refine Topology.IsTopConstructible.iUnion fun α ↦ ?_
  split_ifs
  · exact hS.1 α
  · exact Topology.IsTopConstructible.empty

/-- For `[Finite A]`, the complement of the torus-stable locus in `baseLocus` is constructible. -/
theorem IsConstructibleRayStratification.isTopConstructible_sdiff_torusStableLocus [Finite A]
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w) :
    Topology.IsTopConstructible (baseLocus \ {h ∈ baseLocus | ∀ v ∈ adm h, 0 < w h v}) :=
  hS.isTopConstructible_baseLocus.sdiff hS.isTopConstructible_torusStableLocus
end StrictOrderedStratification
/-- On a Noetherian scheme $X$, the torus-stable locus of a finite ray stratification is
constructible. -/
theorem IsConstructibleRayStratification.isConstructible_torusStableLocus {X : Scheme.{u}}
    {A R V k : Type*} [IsNoetherian X] [Finite A] [CommRing k] [LinearOrder k]
    [IsStrictOrderedRing k] [AddCommGroup V] [Module k V] {baseLocus : Set X} {stratum : A → Set X}
    {raySupport : A → Finset R} {stratumRayWeight : A → R → k} {ray : X → R → V}
    {cones : X → Finset (Finset R)} {adm : X → Set V} {w : X → V → k}
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w) :
    Topology.IsConstructible {x ∈ baseLocus | ∀ v ∈ adm x, 0 < w x v} :=
  Topology.isTopConstructible_iff_isConstructible.mp hS.isTopConstructible_torusStableLocus
section OrderedStratification
variable {H A R V k : Type*} [TopologicalSpace H] [CommRing k] [LinearOrder k] [IsOrderedRing k]
  [AddCommGroup V] [Module k V]
  {baseLocus : Set H} {stratum : A → Set H} {raySupport : A → Finset R}
  {stratumRayWeight : A → R → k} {ray : H → R → V} {cones : H → Finset (Finset R)}
  {adm : H → Set V} {w : H → V → k}
/-- Stratum-union formula for the torus-semistable locus $\{h \in H_{\mathrm{normal}} \mid \forall v
\in A_{\mathrm{adm}, h},\; w_h(v) \ge 0\}$. -/
theorem IsConstructibleRayStratification.torusSemistableLocus_eq_iUnion
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w)
    [DecidablePred fun α : A ↦ ∀ r ∈ raySupport α, 0 ≤ stratumRayWeight α r] :
    {h ∈ baseLocus | ∀ v ∈ adm h, 0 ≤ w h v} =
      ⋃ α : A, if ∀ r ∈ raySupport α, 0 ≤ stratumRayWeight α r then stratum α else ∅ := by
  rcases hS with ⟨_, hun, hpt⟩
  ext h; simp only [Set.mem_ofPred_eq, ← hun, Set.mem_iUnion]
  refine ⟨fun ⟨⟨α, hα⟩, hnn⟩ ↦ ?_, fun ⟨α, hmem⟩ ↦ ?_⟩
  · obtain ⟨hadm, hact, hwt⟩ := hpt α h hα
    have hray : ∀ r ∈ raySupport α, 0 ≤ stratumRayWeight α r := fun r hr ↦
      hwt r hr ▸ hadm.forall_nonneg_iff.mp hnn r (hact ▸ hr)
    exact ⟨α, by rwa [ite_eq_left hray]⟩
  · by_cases hray : ∀ r ∈ raySupport α, 0 ≤ stratumRayWeight α r
    · rw [ite_eq_left hray] at hmem; obtain ⟨hadm, hact, hwt⟩ := hpt α h hmem
      refine ⟨⟨α, hmem⟩, hadm.forall_nonneg_iff.mpr fun r hr ↦ ?_⟩
      exact hwt r (hact ▸ hr) ▸ hray r (hact ▸ hr)
    · rw [ite_eq_right hray] at hmem; exact False.elim hmem

/-- For `[Finite A]`, the torus-semistable locus is topologically constructible in $H$. -/
theorem IsConstructibleRayStratification.isTopConstructible_torusSemistableLocus [Finite A]
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w) :
    Topology.IsTopConstructible {h ∈ baseLocus | ∀ v ∈ adm h, 0 ≤ w h v} := by
  classical
  rw [hS.torusSemistableLocus_eq_iUnion]; refine Topology.IsTopConstructible.iUnion fun α ↦ ?_
  split_ifs
  · exact hS.1 α
  · exact Topology.IsTopConstructible.empty

/-- For `[Finite A]`, the complement of the torus-semistable locus in `baseLocus` is constructible.
-/
theorem IsConstructibleRayStratification.isTopConstructible_sdiff_torusSemistableLocus [Finite A]
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w) :
    Topology.IsTopConstructible (baseLocus \ {h ∈ baseLocus | ∀ v ∈ adm h, 0 ≤ w h v}) :=
  hS.isTopConstructible_baseLocus.sdiff hS.isTopConstructible_torusSemistableLocus
end OrderedStratification
/-- On a Noetherian scheme $X$, the torus-semistable locus of a finite ray stratification is
constructible. -/
theorem IsConstructibleRayStratification.isConstructible_torusSemistableLocus {X : Scheme.{u}}
    {A R V k : Type*} [IsNoetherian X] [Finite A] [CommRing k] [LinearOrder k] [IsOrderedRing k]
    [AddCommGroup V] [Module k V] {baseLocus : Set X} {stratum : A → Set X}
    {raySupport : A → Finset R} {stratumRayWeight : A → R → k} {ray : X → R → V}
    {cones : X → Finset (Finset R)} {adm : X → Set V} {w : X → V → k}
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      adm w) :
    Topology.IsConstructible {x ∈ baseLocus | ∀ v ∈ adm x, 0 ≤ w x v} :=
  Topology.isTopConstructible_iff_isConstructible.mp hS.isTopConstructible_torusSemistableLocus

/-! ### Concrete realizations on $\mathbb{P}^1_K$ and $\mathbb{R}$, and group stability openness -/
private def p1OppositeForms (k : Type*) [CommRing k] : Fin 2 → k →ₗ[k] k :=
  fun i ↦ if i = 0 then -LinearMap.id else LinearMap.id

private lemma isLinearOn_p1PointwiseMumfordWeight {K : Type u} [Field K]
    (x : projectiveLine K) {σ : Finset (Fin 2)}
    (hσ : σ ∈ ({{0}, {1}} : Finset (Finset (Fin 2)))) :
    (PointedCone.hull ℝ (![-1, (1 : ℝ)] '' (σ : Set (Fin 2)))).IsLinearOn
      (pointwiseMumfordWeight (isBasepointFreeFamily_p1TwistingOneSection K)
        (p1OppositeForms ℝ) x) := by
  have hbp := isBasepointFreeFamily_p1TwistingOneSection K
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl <;>
    · obtain ⟨j₀, hj₀, hmax⟩ := exists_mem_mumfordMaxWeight_eq
        (fun j w ↦ p1OppositeForms ℝ j w) (sectionActiveSupport _ (p1TwistingOneSection K) x)
        (hbp.sectionActiveSupport_nonempty x) (![-1, (1 : ℝ)] _)
      refine isLinearOn_hull_mumfordMaxWeight_of_maximizer (p1OppositeForms ℝ)
        (hbp.sectionActiveSupport_nonempty x) hj₀ fun r hr j hj ↦ ?_
      simp only [Finset.mem_singleton] at hr; subst hr; rw [← hmax]
      exact le_mumfordMaxWeight_of_mem (fun i w ↦ p1OppositeForms ℝ i w)
        (hbp.sectionActiveSupport_nonempty x) _ hj

/-- Positive instantiation on $\mathbb{P}^1_K$ via the four support strata of
$\mathcal{O}_{\mathbb{P}^1_K}(1)$. -/
theorem isConstructibleRayStratification_p1TwistingOne (K : Type u) [Field K] :
    IsConstructibleRayStratification (Set.univ : Set (projectiveLine K))
      (sectionSupportStratum
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1)
        (p1TwistingOneSection K))
      (fun _ : Finset (Fin 2) ↦ ({0, 1} : Finset (Fin 2)))
      (fun (J : Finset (Fin 2)) (r : Fin 2) ↦
        if hJ : J.Nonempty then
          mumfordMaxWeight
            (fun j w ↦ (if j = (0 : Fin 2) then (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) else LinearMap.id) w)
            J hJ (![-1, (1 : ℝ)] r)
        else 0)
      (fun _ ↦ ![-1, (1 : ℝ)])
      (fun _ ↦ ({{0}, {1}} : Finset (Finset (Fin 2))))
      (fun _ ↦ {v : ℝ | v ≠ 0})
      (pointwiseMumfordWeight (isBasepointFreeFamily_p1TwistingOneSection K)
        (fun j ↦ if j = 0 then (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) else LinearMap.id)) := by
  refine ⟨fun J ↦ isTopConstructible_sectionSupportStratum _ _ J,
    iUnion_sectionSupportStratum _ _, fun J x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ⟨by simp, fun _ hv ↦ exists_mem_twoRay_hull hv, fun _ hσ _ hr ↦ twoRay_mem_ne_zero hσ hr,
      fun _ hσ ↦ isLinearOn_p1PointwiseMumfordWeight x hσ⟩
  · ext r; fin_cases r <;> simp
  · intro r _
    have hJx : sectionActiveSupport _ (p1TwistingOneSection K) x = J := hx
    have hJ_ne : J.Nonempty :=
      hJx ▸ (isBasepointFreeFamily_p1TwistingOneSection K).sectionActiveSupport_nonempty x
    dsimp only; rw [dite_eq_left hJ_ne, pointwiseMumfordWeight_apply]; subst hJx; rfl

/-- Positive instantiation on $\mathbb{R} = (-\infty, 0] \cup (0, \infty)$ with opposite rays `![-1,
1]`. -/
theorem isConstructibleRayStratification_realSign :
    IsConstructibleRayStratification (Set.univ : Set ℝ)
      (fun i : Fin 2 ↦ if i = 0 then Set.Iic (0 : ℝ) else Set.Ioi 0)
      (fun _ : Fin 2 ↦ ({0, 1} : Finset (Fin 2)))
      (fun (i : Fin 2) (_ : Fin 2) ↦ if i = 0 then (-1 : ℝ) else 1)
      (fun _ ↦ ![-1, (1 : ℝ)])
      (fun _ ↦ ({{0}, {1}} : Finset (Finset (Fin 2))))
      (fun _ ↦ {v : ℝ | v ≠ 0})
      (fun x v ↦ (if x ≤ 0 then (-1 : ℝ) else 1) * |v|) := by
  refine ⟨fun i ↦ ?_, ?_, fun i x hx ↦ ⟨?_, ?_, ?_⟩⟩
  · fin_cases i
    · simpa using isClosed_Iic.isTopConstructible
    · simpa using isOpen_Ioi.isTopConstructible
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_or_gt x 0 with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by simpa using hx⟩
  · exact ⟨by simp, fun _ hv ↦ exists_mem_twoRay_hull hv, fun _ hσ _ hr ↦ twoRay_mem_ne_zero hσ hr,
      fun _ hσ ↦ isLinearOn_twoRay_scaled (if x ≤ 0 then (-1 : ℝ) else 1) hσ⟩
  · ext r; fin_cases r <;> simp
  · intro r _
    fin_cases i
    · have hx' : x ≤ 0 := by simpa using hx
      fin_cases r <;> simp [hx']
    · have hx' : ¬ x ≤ 0 := not_le.mpr (by simpa using hx)
      fin_cases r <;> simp [hx']

/-- Negative witness: partitioning $\mathbb{R}$ into $\mathbb{Q}$ and $\mathbb{R} \setminus
\mathbb{Q}$ fails constructibility. -/
theorem not_isConstructibleRayStratification_rat_real :
    ¬ IsConstructibleRayStratification (Set.univ : Set ℝ)
        (fun i : Fin 2 ↦
          if i = 0 then Set.range ((↑) : ℚ → ℝ) else (Set.range ((↑) : ℚ → ℝ))ᶜ)
        (fun _ : Fin 2 ↦ ({0, 1} : Finset (Fin 2)))
        (fun _ _ ↦ (1 : ℝ))
        (fun _ ↦ ![-1, (1 : ℝ)])
        (fun _ ↦ ({{0}, {1}} : Finset (Finset (Fin 2))))
        (fun _ ↦ {v : ℝ | v ≠ 0})
        (fun _ v ↦ |v|) := by
  rintro ⟨hstr, _⟩
  exact Topology.not_isTopConstructible_range_ratCast (by simpa using hstr 0)

private lemma not_torusStable_eq_sdiff {H V ΛG k : Type*} [Zero k] [LT k] (ι : V → ΛG)
    (adm : H → Set ΛG) (w : H → ΛG → k) (baseLocus : Set H) :
    {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} =
      baseLocus \ {h ∈ baseLocus | ∀ v ∈ (fun x ↦ ι ⁻¹' adm x) h, 0 < w h (ι v)} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_preimage, isTorusWeightStable_iff]; tauto
section GroupStability
variable {G H A R V ΛG k : Type*} [Group G] [MulAction G H] [MulAction G ΛG]
  [CommRing k] [LinearOrder k] [IsStrictOrderedRing k] [AddCommGroup V] [Module k V]
  [TopologicalSpace G] [Finite A]
/-- End-to-end constructibility of the $G$-weight stable locus inside a $G$-invariant `baseLocus`
carrying a finite constructible ray stratification for its maximal-torus restriction. -/
theorem isTopConstructible_stratified_groupStableLocus [TopologicalSpace H]
    (ι : V → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k)
    {baseLocus : Set H} {stratum : A → Set H} {raySupport : A → Finset R}
    {stratumRayWeight : A → R → k} {ray : H → R → V} {cones : H → Finset (Finset R)}
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      (fun h ↦ ι ⁻¹' adm h) (fun h v ↦ w h (ι v)))
    (hinv : PaperLib.MulAction.IsInvariantSet G baseLocus)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (v : V), g • φ = ι v)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ)
    (hact : Topology.IsConstructibleImageMap (fun p : G × H ↦ p.1 • p.2)) :
    Topology.IsTopConstructible {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} := by
  have hZT : Topology.IsTopConstructible
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} := by
    rw [not_torusStable_eq_sdiff]; exact hS.isTopConstructible_sdiff_torusStableLocus
  simpa only [Set.preimage_id] using
    isTopConstructible_preimage_groupStableLocus ι adm w hS.isTopConstructible_baseLocus hinv
      hconj hadm hw hZT hact continuous_id

/-- End-to-end Zariski openness of the $G$-weight stable locus inside a $G$-invariant `baseLocus`
under an analytic refinement $\tau_{\mathrm{an}}$ of $\tau_{\mathrm{Zar}}$. -/
theorem isOpen_zariski_stratified_groupStableLocus {tAn : TopologicalSpace H}
    [tZar : TopologicalSpace H] (href : Topology.IsAnalyticRefinement tZar tAn)
    (ι : V → ΛG) (adm : H → Set ΛG) (w : H → ΛG → k)
    {baseLocus : Set H} {stratum : A → Set H} {raySupport : A → Finset R}
    {stratumRayWeight : A → R → k} {ray : H → R → V} {cones : H → Finset (Finset R)}
    (hS : IsConstructibleRayStratification baseLocus stratum raySupport stratumRayWeight ray cones
      (fun h ↦ ι ⁻¹' adm h) (fun h v ↦ w h (ι v)))
    (hinv : PaperLib.MulAction.IsInvariantSet G baseLocus)
    (hconj : ∀ φ : ΛG, ∃ (g : G) (v : V), g • φ = ι v)
    (hadm : ∀ (g : G) (h : H) (φ : ΛG), g • φ ∈ adm (g • h) ↔ φ ∈ adm h)
    (hw : ∀ (g : G) (h : H) (φ : ΛG), w (g • h) (g • φ) = w h φ)
    (hact : @Topology.IsConstructibleImageMap (G × H) H _ tZar (fun p : G × H ↦ p.1 • p.2))
    (hopen_an : @IsOpen H tAn {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h}) :
    @IsOpen H tZar {h : H | h ∈ baseLocus ∧ IsGroupWeightStable adm w h} := by
  have hZT : @Topology.IsTopConstructible H tZar
      {z : H | z ∈ baseLocus ∧ ¬ IsTorusWeightStable ι adm w z} := by
    rw [not_torusStable_eq_sdiff]; exact hS.isTopConstructible_sdiff_torusStableLocus
  exact isOpen_zariski_groupStableLocus href ι adm w hS.isTopConstructible_baseLocus hinv hconj
    hadm hw hZT hact hopen_an
end GroupStability
end StratifiedStability
end AlgebraicGeometry
