module

public import PaperLib.Analysis.Fourier.DiscreteSpectralSet.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spectral Sets, Translational Tilings, and Fuglede's Conjecture on LCA Groups

Measure-theoretic formulation of spectral sets, translational tilings, and Fuglede's conjecture
on locally compact abelian (LCA) groups `G` with additive Haar measure `Measure.addHaar` and
Pontryagin dual `PontryaginDual (Multiplicative G)`, together with the bridge to finite discrete
abelian groups:

1. **Pontryagin characters in $L^2(\Omega)$ (`PaperLib.MeasureTheory.pontryaginCharFun`,
   `PaperLib.MeasureTheory.pontryaginCharLp`)**: unitary evaluation of $\chi \in \widehat{G}$ on
   $G$ and canonical $L^2(\mathrm{addHaar}|_\Omega)$ representatives on subsets of finite Haar
   measure.
2. **LCA spectral pairs, tilings, and Fuglede's conjecture
   (`PaperLib.MeasureTheory.IsLCASpectralPair`, `PaperLib.MeasureTheory.IsLCATilingPair`,
   `PaperLib.MeasureTheory.LCAFugledeConjectureAt`,
   `PaperLib.MeasureTheory.LCAFugledeConjecture`)**: total orthogonal character families in
   $L^2(\mathrm{addHaar}|_\Omega)$, almost-everywhere unique translational decompositions
   $x = \omega + t$, and reduction of Fuglede's conjecture to measurable subsets.
3. **Finite discrete bridge and concrete examples
   (`PaperLib.MeasureTheory.pontryaginEquivCircleAddChar`,
   `PaperLib.MeasureTheory.isLCASpectralPair_iff_isDiscreteSpectralPair`,
   `PaperLib.MeasureTheory.isLCATilingPair_iff_isComplement`)**: exact equivalence with discrete
   unitary character bases and additive complements on finite discrete abelian groups, yielding
   unconditional validity on subsingleton groups, full-group spectrality and tiling, and
   non-spectrality/non-tiling of `{0, 1}` in `ZMod 3`.

## Main definitions

* `PaperLib.MeasureTheory.pontryaginCharFun`: complex-valued evaluation of a Pontryagin character.
* `PaperLib.MeasureTheory.pontryaginCharLp`: $L^2(\mathrm{addHaar}|_\Omega)$ representative of a
  Pontryagin character on a set of finite Haar measure.
* `PaperLib.MeasureTheory.IsLCASpectralPair`, `PaperLib.MeasureTheory.IsLCASpectralSet`: total
  orthogonal Pontryagin character systems in $L^2(\mathrm{addHaar}|_\Omega)$.
* `PaperLib.MeasureTheory.IsLCATilingPair`, `PaperLib.MeasureTheory.IsLCATile`: almost-everywhere
  unique translational tilings by Haar-measurable sets of positive finite measure.
* `PaperLib.MeasureTheory.LCAFugledeConjectureAt`, `PaperLib.MeasureTheory.LCAFugledeConjecture`:
  Fuglede's spectral-tile conjecture on a fixed LCA group and across all LCA groups.
* `PaperLib.MeasureTheory.pontryaginEquivCircleAddChar`: multiplicative isomorphism between
  `PontryaginDual (Multiplicative G)` and `AddChar G Circle` for discrete abelian groups.

## Main results

* `PaperLib.MeasureTheory.pontryaginCharFun_def`, `PaperLib.MeasureTheory.pontryaginCharFun_apply`,
  `PaperLib.MeasureTheory.norm_pontryaginCharFun`, `PaperLib.MeasureTheory.pontryaginCharFun_zero`,
  `PaperLib.MeasureTheory.pontryaginCharFun_add`.
* `PaperLib.MeasureTheory.memLp_pontryaginCharFun`, `PaperLib.MeasureTheory.pontryaginCharLp_def`,
  `PaperLib.MeasureTheory.pontryaginCharLp_ae_eq`.
* `PaperLib.MeasureTheory.isLCASpectralPair_def`, `PaperLib.MeasureTheory.isLCASpectralPair_iff`,
  `PaperLib.MeasureTheory.isLCASpectralSet_def`, `PaperLib.MeasureTheory.isLCASpectralSet_iff`,
  `PaperLib.MeasureTheory.not_isLCASpectralSet_empty`.
* `PaperLib.MeasureTheory.isLCATilingPair_def`, `PaperLib.MeasureTheory.isLCATilingPair_iff`,
  `PaperLib.MeasureTheory.isLCATile_def`, `PaperLib.MeasureTheory.isLCATile_iff`,
  `PaperLib.MeasureTheory.not_isLCATile_empty`.
* `PaperLib.MeasureTheory.lcafugledeConjectureAt_def`,
  `PaperLib.MeasureTheory.lcafugledeConjectureAt_iff`,
  `PaperLib.MeasureTheory.lcafugledeConjectureAt_iff_measurable`,
  `PaperLib.MeasureTheory.lcafugledeConjecture_def`,
  `PaperLib.MeasureTheory.lcafugledeConjecture_iff`.
* `PaperLib.MeasureTheory.pontryaginEquivCircleAddChar_def`,
  `PaperLib.MeasureTheory.pontryaginEquivCircleAddChar_apply`,
  `PaperLib.MeasureTheory.pontryaginEquivCircleAddChar_symm_apply`.
* `PaperLib.MeasureTheory.isLCASpectralPair_iff_isDiscreteSpectralPair`,
  `PaperLib.MeasureTheory.isLCASpectralSet_iff_isDiscreteSpectralSet`,
  `PaperLib.MeasureTheory.isLCATilingPair_iff_isComplement`,
  `PaperLib.MeasureTheory.isLCATile_iff_exists_isComplement`,
  `PaperLib.MeasureTheory.lcafugledeConjectureAt_iff_discrete`.
* `PaperLib.MeasureTheory.lcafugledeConjectureAt_of_subsingleton`,
  `PaperLib.MeasureTheory.isLCASpectralSet_univ_of_finite`,
  `PaperLib.MeasureTheory.isLCATile_univ_of_finite`,
  `PaperLib.MeasureTheory.not_isLCASpectralSet_pair_zmod3`,
  `PaperLib.MeasureTheory.not_isLCATile_pair_zmod3`.

## Implementation notes

Mathlib's additive Haar measure `Measure.addHaar` does not require a `[T2Space G]` assumption.
Accordingly, the LCA definitions and statements in this file omit `[T2Space G]` for greater
generality; they specialize directly to all Hausdorff locally compact abelian groups.

## References

* B. Fuglede, *Commuting self-adjoint partial differential operators and a group theoretic
  problem*, Journal of Functional Analysis 16 (1974), 101–121,
  DOI: `10.1016/0022-1236(74)90072-X`.
* J. C. Lagarias and Y. Wang, *Spectral sets and factorizations of finite abelian groups*,
  Journal of Functional Analysis 145 (1997), 73–98, DOI: `10.1006/jfan.1996.3008`.
* I. Łaba, *Fuglede's conjecture for a union of two intervals*, Proceedings of the American
  Mathematical Society 129 (2001), 2965–2972, DOI: `10.1090/S0002-9939-01-06035-X`.
* A. Iosevich, N. Katz, and T. Tao, *The Fuglede spectral conjecture holds for convex planar
  domains*, Mathematical Research Letters 10 (2003), 559–569, DOI: `10.4310/MRL.2003.v10.n5.a1`.
* T. Tao, *Fuglede's conjecture is false in 5 and higher dimensions*, Mathematical Research
  Letters 11 (2004), 251–258, DOI: `10.4310/MRL.2004.v11.n2.a8`.
* M. Matolcsi, *Fuglede's conjecture fails in dimension 4*, Proceedings of the American
  Mathematical Society 133 (2005), 3021–3026, DOI: `10.1090/S0002-9939-05-07874-3`.
* A. Iosevich, A. Mayeli, and J. Pakianathan, *The Fuglede conjecture holds in
  $\mathbb{Z}_p \times \mathbb{Z}_p$*, Analysis & PDE 10 (2017), 757–764,
  DOI: `10.2140/apde.2017.10.757`.
* A. Fan, S. Fan, L. Liao, and R. Shi, *Fuglede's conjecture holds in $\mathbb{Q}_p$*,
  Mathematische Annalen 375 (2019), 315–341, DOI: `10.1007/s00208-019-01867-8`.
* N. Lev and M. Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  Acta Mathematica 228 (2022), DOI: `10.4310/ACTA.2022.v228.n2.a3`.
* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons (1990),
  DOI: `10.1002/9781118165621`, ISBN `978-0-471-52364-2`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press (2015),
  DOI: `10.1201/b19172`.
-/

public section

noncomputable section

open _root_.MeasureTheory Filter Function Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise

namespace PaperLib.MeasureTheory

/-! ### 1. Pontryagin character evaluation and $L^2(\Omega)$ representatives -/

section PontryaginChar

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Evaluation of $\chi \in \widehat{G}$ as $x \mapsto \chi(\mathrm{ofAdd}(x)) \in \mathbb{C}$. -/
def pontryaginCharFun (χ : PontryaginDual (Multiplicative G)) (x : G) : ℂ :=
  (χ (Multiplicative.ofAdd x) : ℂ)

theorem pontryaginCharFun_def (χ : PontryaginDual (Multiplicative G)) :
    pontryaginCharFun χ = fun x : G ↦ (χ (Multiplicative.ofAdd x) : ℂ) := by
  rfl

@[simp, grind =]
theorem pontryaginCharFun_apply (χ : PontryaginDual (Multiplicative G)) (x : G) :
    pontryaginCharFun χ x = (χ (Multiplicative.ofAdd x) : ℂ) := by
  rfl

theorem norm_pontryaginCharFun (χ : PontryaginDual (Multiplicative G)) (x : G) :
    ‖pontryaginCharFun χ x‖ = 1 := Circle.norm_coe _

theorem pontryaginCharFun_zero (χ : PontryaginDual (Multiplicative G)) :
    pontryaginCharFun χ 0 = 1 := by simp [pontryaginCharFun]

theorem pontryaginCharFun_add (χ : PontryaginDual (Multiplicative G)) (x y : G) :
    pontryaginCharFun χ (x + y) = pontryaginCharFun χ x * pontryaginCharFun χ y := by
  simp [pontryaginCharFun, ofAdd_add, map_mul, Circle.coe_mul]

private lemma continuous_pontryaginCharFun (χ : PontryaginDual (Multiplicative G)) :
    Continuous (pontryaginCharFun χ) :=
  continuous_subtype_val.comp (χ.continuous.comp continuous_ofAdd)

end PontryaginChar

/-! ### 2. LCA spectral pairs, translational tilings, and Fuglede's conjecture -/

section LCA

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Every Pontryagin character belongs to $L^2(\mathrm{addHaar}|_\Omega)$ when $\Omega$ has
finite Haar measure. -/
theorem memLp_pontryaginCharFun (Ω : Set G) (hfin : Measure.addHaar Ω < ⊤)
    (χ : PontryaginDual (Multiplicative G)) :
    MemLp (pontryaginCharFun χ) 2 (Measure.addHaar.restrict Ω) := by
  have : IsFiniteMeasure (Measure.addHaar.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  exact MemLp.of_bound (continuous_pontryaginCharFun χ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ (norm_pontryaginCharFun χ x).le)

/-- The $L^2(\mathrm{addHaar}|_\Omega)$ class of a Pontryagin character $\chi$ on $\Omega$. -/
def pontryaginCharLp (Ω : Set G) (hfin : Measure.addHaar Ω < ⊤)
    (χ : PontryaginDual (Multiplicative G)) : Lp ℂ 2 (Measure.addHaar.restrict Ω) :=
  (memLp_pontryaginCharFun Ω hfin χ).toLp (pontryaginCharFun χ)

theorem pontryaginCharLp_def (Ω : Set G) (hfin : Measure.addHaar Ω < ⊤)
    (χ : PontryaginDual (Multiplicative G)) :
    pontryaginCharLp Ω hfin χ =
      (memLp_pontryaginCharFun Ω hfin χ).toLp (pontryaginCharFun χ) := by
  rfl

theorem pontryaginCharLp_ae_eq (Ω : Set G) (hfin : Measure.addHaar Ω < ⊤)
    (χ : PontryaginDual (Multiplicative G)) :
    (pontryaginCharLp Ω hfin χ : G → ℂ) =ᵐ[Measure.addHaar.restrict Ω] pontryaginCharFun χ :=
  (memLp_pontryaginCharFun Ω hfin χ).coeFn_toLp

/-- $(\Omega, \Lambda)$ is an **LCA spectral pair** if $\Omega$ is measurable of positive finite
Haar measure and $\{\chi|_\Omega\}_{\chi \in \Lambda}$ is total orthogonal in
$L^2(\mathrm{addHaar}|_\Omega)$. -/
def IsLCASpectralPair (Ω : Set G) (Λ : Set (PontryaginDual (Multiplicative G))) : Prop :=
  MeasurableSet Ω ∧ 0 < Measure.addHaar Ω ∧ ∃ hfin : Measure.addHaar Ω < ⊤,
    Pairwise (fun χ₁ χ₂ : Λ ↦
      ⟪pontryaginCharLp Ω hfin χ₁.1, pontryaginCharLp Ω hfin χ₂.1⟫_ℂ = 0) ∧
    (Submodule.span ℂ
      (Set.range (fun χ : Λ ↦ pontryaginCharLp Ω hfin χ.1))).topologicalClosure = ⊤

theorem isLCASpectralPair_def (Ω : Set G) (Λ : Set (PontryaginDual (Multiplicative G))) :
    IsLCASpectralPair Ω Λ = (MeasurableSet Ω ∧ 0 < Measure.addHaar Ω ∧
      ∃ hfin : Measure.addHaar Ω < ⊤,
        Pairwise (fun χ₁ χ₂ : Λ ↦
          ⟪pontryaginCharLp Ω hfin χ₁.1, pontryaginCharLp Ω hfin χ₂.1⟫_ℂ = 0) ∧
        (Submodule.span ℂ
          (Set.range (fun χ : Λ ↦ pontryaginCharLp Ω hfin χ.1))).topologicalClosure = ⊤) := by
  rfl

theorem isLCASpectralPair_iff {Ω : Set G} {Λ : Set (PontryaginDual (Multiplicative G))} :
    IsLCASpectralPair Ω Λ ↔ MeasurableSet Ω ∧ 0 < Measure.addHaar Ω ∧
      ∃ hfin : Measure.addHaar Ω < ⊤,
        Pairwise (fun χ₁ χ₂ : Λ ↦
          ⟪pontryaginCharLp Ω hfin χ₁.1, pontryaginCharLp Ω hfin χ₂.1⟫_ℂ = 0) ∧
        (Submodule.span ℂ
          (Set.range (fun χ : Λ ↦ pontryaginCharLp Ω hfin χ.1))).topologicalClosure = ⊤ :=
  Iff.rfl

/-- $\Omega \subseteq G$ is an **LCA spectral set** if it admits a spectrum $\Lambda$ forming an
LCA spectral pair with $\Omega$. -/
def IsLCASpectralSet (Ω : Set G) : Prop :=
  ∃ Λ : Set (PontryaginDual (Multiplicative G)), IsLCASpectralPair Ω Λ

theorem isLCASpectralSet_def (Ω : Set G) :
    IsLCASpectralSet Ω =
      ∃ Λ : Set (PontryaginDual (Multiplicative G)), IsLCASpectralPair Ω Λ := by
  rfl

theorem isLCASpectralSet_iff {Ω : Set G} :
    IsLCASpectralSet Ω ↔
      ∃ Λ : Set (PontryaginDual (Multiplicative G)), IsLCASpectralPair Ω Λ :=
  Iff.rfl

/-- The empty set is never an LCA spectral set. -/
theorem not_isLCASpectralSet_empty : ¬ IsLCASpectralSet (∅ : Set G) := by
  rintro ⟨Λ, _, hpos, _⟩; rw [measure_empty] at hpos; exact lt_irrefl 0 hpos

/-- $(\Omega, T)$ is an **LCA tiling pair** if $\Omega$ is measurable of positive finite Haar
measure and Haar-almost every $x \in G$ decomposes uniquely as $x = \omega + t$
($\omega \in \Omega$, $t \in T$). -/
def IsLCATilingPair (Ω T : Set G) : Prop :=
  MeasurableSet Ω ∧ 0 < Measure.addHaar Ω ∧ Measure.addHaar Ω < ⊤ ∧
    ∀ᵐ x ∂(Measure.addHaar : Measure G), ∃! p : G × G, p.1 ∈ Ω ∧ p.2 ∈ T ∧ p.1 + p.2 = x

theorem isLCATilingPair_def (Ω T : Set G) :
    IsLCATilingPair Ω T = (MeasurableSet Ω ∧ 0 < Measure.addHaar Ω ∧ Measure.addHaar Ω < ⊤ ∧
      ∀ᵐ x ∂(Measure.addHaar : Measure G),
        ∃! p : G × G, p.1 ∈ Ω ∧ p.2 ∈ T ∧ p.1 + p.2 = x) := by
  rfl

theorem isLCATilingPair_iff {Ω T : Set G} :
    IsLCATilingPair Ω T ↔ MeasurableSet Ω ∧ 0 < Measure.addHaar Ω ∧ Measure.addHaar Ω < ⊤ ∧
      ∀ᵐ x ∂(Measure.addHaar : Measure G),
        ∃! p : G × G, p.1 ∈ Ω ∧ p.2 ∈ T ∧ p.1 + p.2 = x :=
  Iff.rfl

/-- $\Omega \subseteq G$ is an **LCA tile** if there exists $T \subseteq G$ forming an LCA tiling
pair with $\Omega$. -/
def IsLCATile (Ω : Set G) : Prop := ∃ T : Set G, IsLCATilingPair Ω T

theorem isLCATile_def (Ω : Set G) : IsLCATile Ω = ∃ T : Set G, IsLCATilingPair Ω T := by
  rfl

theorem isLCATile_iff {Ω : Set G} : IsLCATile Ω ↔ ∃ T : Set G, IsLCATilingPair Ω T :=
  Iff.rfl

/-- The empty set is never an LCA tile. -/
theorem not_isLCATile_empty : ¬ IsLCATile (∅ : Set G) := by
  rintro ⟨T, _, hpos, _⟩; rw [measure_empty] at hpos; exact lt_irrefl 0 hpos

end LCA

section Conjecture

/-- **Fuglede's conjecture on an LCA group $G$**: LCA spectral sets coincide with LCA tiles. -/
def LCAFugledeConjectureAt (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    Prop :=
  ∀ Ω : Set G, IsLCASpectralSet Ω ↔ IsLCATile Ω

theorem lcafugledeConjectureAt_def (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    LCAFugledeConjectureAt G = ∀ Ω : Set G, IsLCASpectralSet Ω ↔ IsLCATile Ω := by
  rfl

theorem lcafugledeConjectureAt_iff (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    LCAFugledeConjectureAt G ↔ ∀ Ω : Set G, IsLCASpectralSet Ω ↔ IsLCATile Ω :=
  Iff.rfl

/-- Fuglede's conjecture on $G$ is equivalent to its restriction to measurable subsets. -/
theorem lcafugledeConjectureAt_iff_measurable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    LCAFugledeConjectureAt G ↔
      ∀ Ω : Set G, MeasurableSet Ω → (IsLCASpectralSet Ω ↔ IsLCATile Ω) := by
  refine ⟨fun h Ω _ ↦ h Ω, fun h Ω ↦ ?_⟩
  by_cases hΩ : MeasurableSet Ω
  · exact h Ω hΩ
  · simp [isLCASpectralSet_iff, isLCASpectralPair_iff, isLCATile_iff, isLCATilingPair_iff, hΩ]

/-- **Fuglede's conjecture for locally compact abelian groups** (in universe `u`). -/
def LCAFugledeConjecture.{u} : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G], LCAFugledeConjectureAt G

theorem lcafugledeConjecture_def.{u} :
    LCAFugledeConjecture.{u} =
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
        [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
        LCAFugledeConjectureAt G := by
  rfl

theorem lcafugledeConjecture_iff.{u} :
    LCAFugledeConjecture.{u} ↔
      ∀ (G : Type u) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
        [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G],
        LCAFugledeConjectureAt G :=
  Iff.rfl

end Conjecture

/-! ### 3. Bridge to finite discrete abelian groups -/

section DiscreteBridge

/-- Multiplicative isomorphism between `PontryaginDual (Multiplicative G)` and
`AddChar G Circle` for a discrete additive commutative group `G`. -/
def pontryaginEquivCircleAddChar {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : PontryaginDual (Multiplicative G) ≃* AddChar G Circle where
  toFun χ := AddChar.toMonoidHomEquiv.symm χ.toMonoidHom
  invFun ψ := ⟨AddChar.toMonoidHomEquiv ψ, continuous_of_discreteTopology.comp continuous_toAdd⟩
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_mul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl

theorem pontryaginEquivCircleAddChar_def {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : PontryaginDual (Multiplicative G)) :
    pontryaginEquivCircleAddChar χ = AddChar.toMonoidHomEquiv.symm χ.toMonoidHom := by
  rfl

@[simp, grind =]
theorem pontryaginEquivCircleAddChar_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : PontryaginDual (Multiplicative G)) (x : G) :
    pontryaginEquivCircleAddChar χ x = χ (Multiplicative.ofAdd x) := by
  rfl

@[simp, grind =]
theorem pontryaginEquivCircleAddChar_symm_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (ψ : AddChar G Circle) (x : Multiplicative G) :
    pontryaginEquivCircleAddChar.symm ψ x = ψ (Multiplicative.toAdd x) := by
  rfl

section Helpers

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma addHaar_singleton_pos (x : G) : 0 < (Measure.addHaar : Measure G) {x} :=
  IsOpen.measure_pos Measure.addHaar (isOpen_discrete {x}) ⟨x, rfl⟩

private lemma addHaar_pos_iff_nonempty (Ω : Set G) :
    0 < (Measure.addHaar : Measure G) Ω ↔ Ω.Nonempty :=
  ⟨fun h ↦ by_contra fun he ↦ by
    rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty] at h; exact lt_irrefl 0 h,
   fun ⟨x, hx⟩ ↦
     (addHaar_singleton_pos x).trans_le (measure_mono (Set.singleton_subset_iff.mpr hx))⟩

private lemma ae_restrict_addHaar_iff_forall (Ω : Set G) (P : G → Prop) :
    (∀ᵐ x ∂(Measure.addHaar.restrict Ω), P x) ↔ ∀ x ∈ Ω, P x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnx
    have hr := ae_iff.mp h
    rw [Measure.restrict_apply (isOpen_discrete _).measurableSet] at hr
    exact (addHaar_singleton_pos x).ne' (measure_mono_null (fun y hy ↦ by
      rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨hnx, hx⟩) hr)
  · rw [ae_iff, Measure.restrict_apply (isOpen_discrete _).measurableSet]
    have he : {y | ¬ P y} ∩ Ω = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      exact fun hny hy ↦ hny (h y hy)
    rw [he, measure_empty]

private lemma ae_addHaar_iff_forall (P : G → Prop) :
    (∀ᵐ x ∂(Measure.addHaar : Measure G), P x) ↔ ∀ x : G, P x := by
  simpa using ae_restrict_addHaar_iff_forall (Set.univ : Set G) P

end Helpers

section FiniteHelpers

variable {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma inner_pontryaginCharLp_discrete (Ω : Set G) (hfin : Measure.addHaar Ω < ⊤)
    (χ₁ χ₂ : PontryaginDual (Multiplicative G)) :
    ⟪pontryaginCharLp Ω hfin χ₁, pontryaginCharLp Ω hfin χ₂⟫_ℂ =
      ((Measure.addHaar {(0 : G)}).toReal : ℂ) *
        ∑ x ∈ Ω.toFinite.toFinset, star (pontryaginCharFun χ₁ x) * pontryaginCharFun χ₂ x := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : IsFiniteMeasure (Measure.addHaar.restrict Ω) := ⟨by simp [hfin]⟩
  let f : G → ℂ := fun x ↦ star (pontryaginCharFun χ₁ x) * pontryaginCharFun χ₂ x
  have hcongr : (fun x ↦ ⟪(pontryaginCharLp Ω hfin χ₁ : G → ℂ) x,
        (pontryaginCharLp Ω hfin χ₂ : G → ℂ) x⟫_ℂ) =ᵐ[Measure.addHaar.restrict Ω] f := by
    filter_upwards [pontryaginCharLp_ae_eq Ω hfin χ₁, pontryaginCharLp_ae_eq Ω hfin χ₂] with
      x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, ← Complex.star_def, mul_comm]
  rw [L2.inner_def, integral_congr_ae hcongr, integral_fintype ((L2.integrable_inner
    (pontryaginCharLp Ω hfin χ₁) (pontryaginCharLp Ω hfin χ₂)).congr hcongr),
    ← Finset.sum_add_sum_compl Ω.toFinite.toFinset]
  simp only [Measure.real, Complex.real_smul, Measure.restrict_apply (measurableSet_singleton _)]
  have hin : ∀ x ∈ Ω.toFinite.toFinset, (Measure.addHaar ({x} ∩ Ω)).toReal * f x =
      ((Measure.addHaar {(0 : G)}).toReal : ℂ) * f x := fun x hx ↦ by
    rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr
      ((Set.Finite.mem_toFinset Ω.toFinite).mp hx)), Measure.addHaar_singleton]
  have hout : ∀ x ∈ Ω.toFinite.toFinsetᶜ, (Measure.addHaar ({x} ∩ Ω)).toReal * f x = 0 :=
    fun x hx ↦ by
      rw [Set.singleton_inter_eq_empty.mpr fun h ↦
        (Finset.mem_compl.mp hx) ((Set.Finite.mem_toFinset Ω.toFinite).mpr h),
        measure_empty, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]
  rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum]

private def discreteExt (Ω : Set G) (g : Ω → ℂ) (x : G) : ℂ := by
  classical exact if hx : x ∈ Ω then g ⟨x, hx⟩ else 0

private lemma memLp_discreteExt (Ω : Set G) (g : Ω → ℂ) :
    MemLp (discreteExt Ω g) 2 (Measure.addHaar.restrict Ω) := by
  have : Fintype G := Fintype.ofFinite G
  have : IsFiniteMeasure (Measure.addHaar.restrict Ω) :=
    ⟨by simp [Ω.toFinite.isCompact.measure_lt_top]⟩
  exact MemLp.of_bound continuous_of_discreteTopology.measurable.aestronglyMeasurable
    (∑ y : G, ‖discreteExt Ω g y‖) (Filter.Eventually.of_forall fun x ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ x))

private def lpDiscreteLinearEquiv (Ω : Set G) :
    Lp ℂ 2 (Measure.addHaar.restrict Ω) ≃ₗ[ℂ] (Ω → ℂ) where
  toFun f x := (f : G → ℂ) x.1
  invFun g := (memLp_discreteExt Ω g).toLp (discreteExt Ω g)
  map_add' f₁ f₂ := by
    ext x; exact (ae_restrict_addHaar_iff_forall Ω _).mp (Lp.coeFn_add f₁ f₂) x.1 x.2
  map_smul' c f := by
    ext x; exact (ae_restrict_addHaar_iff_forall Ω _).mp (Lp.coeFn_smul c f) x.1 x.2
  left_inv f := Lp.ext ((ae_restrict_addHaar_iff_forall Ω _).mpr fun x hx ↦ by
    have h1 := (ae_restrict_addHaar_iff_forall Ω _).mp
      (memLp_discreteExt Ω fun y ↦ (f : G → ℂ) y.1).coeFn_toLp x hx
    simpa [discreteExt, hx] using h1)
  right_inv g := by
    ext x
    have h1 := (ae_restrict_addHaar_iff_forall Ω _).mp
      (memLp_discreteExt Ω g).coeFn_toLp x.1 x.2
    simpa [discreteExt, x.2] using h1

private lemma lcaSpectral_span_iff_ncard {Ω : Set G} (hne : Ω.Nonempty)
    (hfin : Measure.addHaar Ω < ⊤) (Λ : Set (PontryaginDual (Multiplicative G)))
    (horth : Pairwise (fun χ₁ χ₂ : Λ ↦
      ⟪pontryaginCharLp Ω hfin χ₁.1, pontryaginCharLp Ω hfin χ₂.1⟫_ℂ = 0)) :
    (Submodule.span ℂ
      (Set.range (fun χ : Λ ↦ pontryaginCharLp Ω hfin χ.1))).topologicalClosure = ⊤ ↔
      Λ.ncard = Ω.ncard := by
  let H := Lp ℂ 2 (Measure.addHaar.restrict Ω)
  let v : Λ → H := fun χ ↦ pontryaginCharLp Ω hfin χ.1
  let e := lpDiscreteLinearEquiv Ω
  have : FiniteDimensional ℂ H := e.symm.finiteDimensional
  have : Finite Λ := Subtype.finite
  cases nonempty_fintype Λ; cases nonempty_fintype Ω
  have hfinrank : Module.finrank ℂ H = Ω.ncard := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  have hclosed : (Submodule.span ℂ (Set.range v)).topologicalClosure =
      Submodule.span ℂ (Set.range v) :=
    SetLike.coe_injective (Submodule.span ℂ (Set.range v)).isClosed_of_finiteDimensional.closure_eq
  have hv_ne : ∀ χ : Λ, v χ ≠ 0 := fun χ hzero ↦ by
    have hc_ne : ((Measure.addHaar {(0 : G)}).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (addHaar_singleton_pos (0 : G)).ne'
        isCompact_singleton.measure_lt_top.ne).ne'
    have hself : ⟪v χ, v χ⟫_ℂ = 0 := by rw [hzero, inner_zero_left]
    rw [inner_pontryaginCharLp_discrete, Finset.sum_congr rfl fun x _ ↦ by
          rw [pontryaginCharFun_apply, mul_comm, Complex.star_def, Complex.mul_conj,
            Circle.normSq_coe, Complex.ofReal_one],
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card Ω Ω.toFinite,
        mul_eq_zero] at hself
    exact hself.elim hc_ne (Nat.cast_ne_zero.mpr ((Set.ncard_pos Ω.toFinite).mpr hne).ne')
  have hv_indep : LinearIndependent ℂ v := linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne horth
  rw [hclosed]
  refine ⟨fun hspan ↦ ?_, fun hcard ↦ ?_⟩
  · have hfs := finrank_span_eq_card hv_indep
    rw [hspan, finrank_top, hfinrank, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hfs
    exact hfs.symm
  · obtain ⟨χ, hχ⟩ := (Set.ncard_pos Λ.toFinite).mp (hcard ▸ (Set.ncard_pos Ω.toFinite).mpr hne)
    have : Nonempty Λ := ⟨⟨χ, hχ⟩⟩
    exact hv_indep.span_eq_top_of_card_eq_finrank
      (by rw [hfinrank, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard])

end FiniteHelpers

variable {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- On a finite discrete abelian group, $(\Omega, \Lambda)$ is an LCA spectral pair iff
$(\Omega, \Lambda)$ (via `pontryaginEquivCircleAddChar`) is a discrete spectral pair. -/
theorem isLCASpectralPair_iff_isDiscreteSpectralPair
    (Ω : Set G) (Λ : Set (PontryaginDual (Multiplicative G))) :
    IsLCASpectralPair Ω Λ ↔
      AddChar.IsDiscreteSpectralPair Ω (pontryaginEquivCircleAddChar '' Λ) := by
  classical
  have hΩfin : Ω.Finite := Ω.toFinite
  by_cases hne : Ω.Nonempty
  · have hpos : 0 < (Measure.addHaar : Measure G) Ω := (addHaar_pos_iff_nonempty Ω).mpr hne
    have hfin : (Measure.addHaar : Measure G) Ω < ⊤ := hΩfin.isCompact.measure_lt_top
    have hc_ne : ((Measure.addHaar {(0 : G)}).toReal : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (addHaar_singleton_pos (0 : G)).ne'
        isCompact_singleton.measure_lt_top.ne).ne'
    rw [AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero hΩfin hne (Set.toFinite _)]
    have hinj : Injective (pontryaginEquivCircleAddChar (G := G)) :=
      pontryaginEquivCircleAddChar.injective
    have hncardΛ : (pontryaginEquivCircleAddChar '' Λ).ncard = Λ.ncard :=
      Set.ncard_image_of_injective Λ hinj
    have horth_iff :
        Pairwise (fun χ₁ χ₂ : Λ ↦
          ⟪pontryaginCharLp Ω hfin χ₁.1, pontryaginCharLp Ω hfin χ₂.1⟫_ℂ = 0) ↔
        ∀ ψ₁ ∈ pontryaginEquivCircleAddChar '' Λ,
          ∀ ψ₂ ∈ pontryaginEquivCircleAddChar '' Λ, ψ₁ ≠ ψ₂ →
            ∑ x ∈ hΩfin.toFinset, star (ψ₁ x : ℂ) * (ψ₂ x : ℂ) = 0 := by
      simp only [Pairwise, inner_pontryaginCharLp_discrete, mul_eq_zero, hc_ne, false_or]
      constructor
      · rintro h _ ⟨χ₁, hχ₁, rfl⟩ _ ⟨χ₂, hχ₂, rfl⟩ hneψ
        simpa [pontryaginCharFun] using h (show (⟨χ₁, hχ₁⟩ : Λ) ≠ ⟨χ₂, hχ₂⟩ from
          fun heq ↦ hneψ (congrArg (fun u : Λ ↦ pontryaginEquivCircleAddChar u.1) heq))
      · intro h ⟨χ₁, hχ₁⟩ ⟨χ₂, hχ₂⟩ hneχ
        simpa [pontryaginCharFun] using h _ ⟨χ₁, hχ₁, rfl⟩ _ ⟨χ₂, hχ₂, rfl⟩
          (fun heq ↦ hneχ (Subtype.ext (hinj heq)))
    refine ⟨fun ⟨_, _, _, horth, hspan⟩ ↦
        ⟨hncardΛ.trans ((lcaSpectral_span_iff_ncard hne hfin Λ horth).mp hspan),
          horth_iff.mp horth⟩,
      fun ⟨hncard, horth⟩ ↦ ?_⟩
    have horth' := horth_iff.mpr horth
    exact ⟨(isOpen_discrete _).measurableSet, hpos, hfin, horth',
      (lcaSpectral_span_iff_ncard hne hfin Λ horth').mpr (hncardΛ ▸ hncard)⟩
  · exact ⟨fun ⟨_, hpos, _⟩ ↦ False.elim (hne ((addHaar_pos_iff_nonempty Ω).mp hpos)),
      fun h ↦ False.elim (hne h.nonempty)⟩

/-- On a finite discrete abelian group, $\Omega \subseteq G$ is an LCA spectral set iff it is a
discrete spectral set. -/
theorem isLCASpectralSet_iff_isDiscreteSpectralSet (Ω : Set G) :
    IsLCASpectralSet Ω ↔ AddChar.IsDiscreteSpectralSet Ω := by
  rw [isLCASpectralSet_iff, AddChar.isDiscreteSpectralSet_iff]
  refine ⟨fun ⟨Λ, hΛ⟩ ↦ ⟨_, (isLCASpectralPair_iff_isDiscreteSpectralPair Ω Λ).mp hΛ⟩,
    fun ⟨Λ', hΛ'⟩ ↦ ⟨pontryaginEquivCircleAddChar ⁻¹' Λ',
      (isLCASpectralPair_iff_isDiscreteSpectralPair Ω _).mpr
        ((Set.image_preimage_eq Λ' pontryaginEquivCircleAddChar.surjective).symm ▸ hΛ')⟩⟩

/-- On a finite discrete abelian group, $(\Omega, T)$ is an LCA tiling pair iff
`AddSubgroup.IsComplement Ω T`. -/
theorem isLCATilingPair_iff_isComplement (Ω T : Set G) :
    IsLCATilingPair Ω T ↔ AddSubgroup.IsComplement Ω T := by
  by_cases hne : Ω.Nonempty
  · have hpos : 0 < (Measure.addHaar : Measure G) Ω := (addHaar_pos_iff_nonempty Ω).mpr hne
    have hfin : (Measure.addHaar : Measure G) Ω < ⊤ := Ω.toFinite.isCompact.measure_lt_top
    rw [isLCATilingPair_iff, AddSubgroup.IsComplement, Function.bijective_iff_existsUnique]
    simp only [(isOpen_discrete _).measurableSet, hpos, hfin, true_and, ae_addHaar_iff_forall]
    refine forall_congr' fun x ↦ ⟨fun ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, huniq⟩ ↦ ?_,
      fun ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩ ↦ ?_⟩
    · refine ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (a', b') ⟨ha', hb', hab'⟩); rfl
    · refine ⟨(a, b), ⟨ha, hb, hab⟩, fun ⟨a', b'⟩ ⟨ha', hb', hab'⟩ ↦ ?_⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (huniq ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab')
      exact Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2)
  · refine ⟨fun ⟨_, hpos, _⟩ ↦ False.elim (hne ((addHaar_pos_iff_nonempty Ω).mp hpos)),
      fun hcomp ↦ ?_⟩
    obtain ⟨⟨⟨a, ha⟩, _⟩, _⟩ := hcomp.surjective (0 : G)
    exact False.elim (hne ⟨a, ha⟩)

/-- On a finite discrete abelian group, $\Omega \subseteq G$ is an LCA tile iff there exists
$T \subseteq G$ with `AddSubgroup.IsComplement Ω T`. -/
theorem isLCATile_iff_exists_isComplement (Ω : Set G) :
    IsLCATile Ω ↔ ∃ T : Set G, AddSubgroup.IsComplement Ω T :=
  exists_congr fun T ↦ isLCATilingPair_iff_isComplement Ω T

/-- On a finite discrete abelian group, `LCAFugledeConjectureAt G` reduces to the discrete
Fuglede equivalence between `AddChar.IsDiscreteSpectralSet` and `AddSubgroup.IsComplement`. -/
theorem lcafugledeConjectureAt_iff_discrete :
    LCAFugledeConjectureAt G ↔
      ∀ Ω : Set G,
        AddChar.IsDiscreteSpectralSet Ω ↔ ∃ T : Set G, AddSubgroup.IsComplement Ω T := by
  simp only [LCAFugledeConjectureAt, isLCASpectralSet_iff_isDiscreteSpectralSet,
    isLCATile_iff_exists_isComplement]

/-- On a finite discrete abelian group, `Set.univ` is an LCA spectral set. -/
theorem isLCASpectralSet_univ_of_finite :
    IsLCASpectralSet (Set.univ : Set G) := by
  classical
  rw [isLCASpectralSet_iff_isDiscreteSpectralSet, AddChar.isDiscreteSpectralSet_iff]
  have : Fintype G := Fintype.ofFinite G
  have : Finite (AddChar G Circle) :=
    Finite.of_injective _ AddChar.circleEquivComplex.injective
  refine ⟨Set.univ, (AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero
    Set.finite_univ Set.univ_nonempty Set.finite_univ).mpr ⟨?_, ?_⟩⟩
  · rw [Set.ncard_univ, Set.ncard_univ, Nat.card_congr AddChar.circleEquivComplex.toEquiv,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    convert AddChar.card_eq
  · intro χ₁ _ χ₂ _ hne
    have htf : Set.finite_univ.toFinset = (Finset.univ : Finset G) := by ext x; simp
    rw [htf]
    let ψ : AddChar G ℂ := AddChar.circleEquivComplex (-χ₁ + χ₂)
    have hψ : ψ ≠ 1 := by
      change AddChar.circleEquivComplex (-χ₁ + χ₂) ≠ 0
      rw [map_ne_zero_iff AddChar.circleEquivComplex (AddEquiv.injective _)]
      exact fun h0 ↦ hne (neg_add_eq_zero.mp h0)
    have hstar : ∀ z : Circle, star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := fun z ↦
      mul_left_cancel₀ (Circle.coe_ne_zero z) (by
        rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one,
          ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one])
    have hsum : (∑ x : G, ψ x) = 0 := AddChar.sum_eq_zero_of_ne_one hψ
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change star (χ₁ x : ℂ) * (χ₂ x : ℂ) = (((-χ₁ + χ₂) x : Circle) : ℂ)
    rw [hstar (χ₁ x), AddChar.add_apply, AddChar.neg_apply, χ₁.map_neg_eq_inv, Circle.coe_mul]

/-- On a finite discrete abelian group, `Set.univ` is an LCA tile. -/
theorem isLCATile_univ_of_finite :
    IsLCATile (Set.univ : Set G) :=
  (isLCATile_iff_exists_isComplement _).mpr ⟨{0}, AddSubgroup.isComplement_univ_singleton⟩

end DiscreteBridge

section Witnesses

/-- Fuglede's conjecture holds unconditionally on any subsingleton LCA group. -/
theorem lcafugledeConjectureAt_of_subsingleton {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Subsingleton G] :
    LCAFugledeConjectureAt G := by
  rw [lcafugledeConjectureAt_iff_discrete]
  intro Ω
  rw [AddChar.isDiscreteSpectralSet_iff]
  induction Ω using Subsingleton.set_cases with
  | h0 =>
    refine ⟨fun ⟨_, hΛ⟩ ↦ False.elim (Set.not_nonempty_empty hΛ.nonempty), fun ⟨T, hcomp⟩ ↦ ?_⟩
    obtain ⟨⟨⟨a, ha⟩, _⟩, _⟩ := hcomp.surjective (0 : G)
    exact False.elim ha
  | h1 =>
    refine ⟨fun _ ↦ ⟨{(0 : G)}, ?_⟩, fun _ ↦ ⟨{(1 : AddChar G Circle)}, ?_⟩⟩
    · exact ⟨fun p q _ ↦ Subsingleton.elim p q,
        fun _ ↦ ⟨⟨⟨0, trivial⟩, ⟨0, rfl⟩⟩, Subsingleton.elim _ _⟩⟩
    · rw [AddChar.isDiscreteSpectralPair_iff_ncard_and_sum_eq_zero Set.finite_univ
        Set.univ_nonempty (Set.finite_singleton 1)]
      exact ⟨by rw [Set.ncard_singleton, Set.ncard_univ, Nat.card_unique],
        fun χ₁ hχ₁ χ₂ hχ₂ hne ↦ False.elim (hne (by simp_all))⟩

/-- `{0, 1}` is not an LCA spectral set in `ZMod 3`. -/
theorem not_isLCASpectralSet_pair_zmod3
    {t : TopologicalSpace (ZMod 3)} [DiscreteTopology (ZMod 3)]
    {m : MeasurableSpace (ZMod 3)} [BorelSpace (ZMod 3)] :
    ¬ IsLCASpectralSet ({0, 1} : Set (ZMod 3)) := by
  rw [isLCASpectralSet_iff_isDiscreteSpectralSet]
  exact ZMod.not_isDiscreteSpectralSet_pair_zmod3

/-- `{0, 1}` is not an LCA tile in `ZMod 3`. -/
theorem not_isLCATile_pair_zmod3
    {t : TopologicalSpace (ZMod 3)} [DiscreteTopology (ZMod 3)]
    {m : MeasurableSpace (ZMod 3)} [BorelSpace (ZMod 3)] :
    ¬ IsLCATile ({0, 1} : Set (ZMod 3)) := by
  rw [isLCATile_iff_exists_isComplement]
  rintro ⟨T, hinj, hsurj⟩
  refine ZMod.not_exists_isComplement_pair_zmod3 T
    ⟨fun a b hab ↦ Prod.swap_injective (hinj (by simpa [add_comm] using hab)),
     fun x ↦ let ⟨p, hp⟩ := hsurj x; ⟨p.swap, by simpa [add_comm] using hp⟩⟩

end Witnesses

end PaperLib.MeasureTheory
