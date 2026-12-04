/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.CoxeterPathAlgebra
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.BraidedFusionPivotal
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.BraidedFusionSplit
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.ConnesAmenableBridge
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.DiscretePlanarTower
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesBasicConstruction
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesTowerIteration
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.JonesTowerQuantization
public import PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation.PlanarTowerReconstruction

import PaperLib.Analysis.OperatorAlgebraClassification.ConnesHaagerup

/-!
# Unified Subfactor, Planar-Algebra, Connes Hyperfiniteness, and Braided Fusion Foundation

Synthesizes the unconditional standard-Lean-axiom foundations established across the submodules of
`PaperLib.Analysis.VonNeumannAlgebra.JonesFusionFoundation`:

1. **Connes amenable ICC hyperfiniteness bridge with Jones–Popa planar towers**
   (`PaperLib.VonNeumannAlgebra.amenable_icc_subfactor_planar_bridge`): every countable infinite
   discrete amenable ICC group $\Gamma$ realizes its group von Neumann algebra $L(\Gamma)$ as the
   ambient hyperfinite Type $\mathrm{II}_1$ factor of a concrete `JonesSubfactorTower` on
   $\ell^2(\mathbb{N})$ at every admissible Jones index
   $N \in \{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$, with non-vanishing Jones projections,
   genuine subfactor index $[T_1 : T_0] = N$, and compatible Temperley–Lieb $*$-homomorphisms
   into the higher relative commutants $A_0' \cap A_k$.
2. **Subfactor index quantization to AFD planar tower and free-group non-hyperfiniteness**
   (`PaperLib.VonNeumannAlgebra.subfactorIndex_quantization_planar_bridge`): every finite-index
   inclusion $A_0 \le A_1$ of separable Type $\mathrm{II}_1$ factors has index
   $\beta = [A_1 : A_0] \in \{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$, yields an explicit
   separable `JonesSubfactorTower` with non-vanishing projections, index $[T_1 : T_0] = \beta$,
   and a pair-preserving $*$-isomorphism $(T_0 \le T_1) \simeq (A_0 \le A_1)$, admits a
   hyperfinite AFD Type $\mathrm{II}_1$ planar tower realization of index $\beta$ on
   $\ell^2(\mathbb{N})$ with non-vanishing projections and index $[T_1 : T_0] = \beta$, and
   contrasts with the non-AFD Type $\mathrm{II}_1$ free group factor $L(\mathbb{F}_\infty)$.
3. **Unified ENO positive spherical pivotal structure and DGNO prime-primary splitting**
   (`PaperLib.CategoryTheory.pointedBraided_positive_pivotal_and_prime_split`): every pointed
   braided complex fusion category $\mathcal{C}$ of global Frobenius–Perron dimension $p^a M$
   ($p$ prime, $\gcd(p, M) = 1$) unconditionally carries a unique positive spherical pivotal
   structure (without ambient pivotal or modularity hypotheses) and splits via
   `deligneTensorFunctor` as a braided $\mathbb{C}$-linear strong monoidal Deligne product
   $\mathcal{C}_p \boxtimes \mathcal{C}_{\mathrm{cop}} \simeq \mathcal{C}$ whose factors each
   carry their canonical positive spherical pivotal structures.

## Main declarations

* `PaperLib.VonNeumannAlgebra.amenable_icc_subfactor_planar_bridge`
* `PaperLib.VonNeumannAlgebra.subfactorIndex_quantization_planar_bridge`
* `PaperLib.CategoryTheory.pointedBraided_positive_pivotal_and_prime_split`

## Formalization notes

None.
-/

public section

open scoped ENNReal TauCeti.TemperleyLieb
open VonNeumannAlgebra

namespace PaperLib.VonNeumannAlgebra

/-- **Connes amenable ICC and Jones–Popa planar-tower bridge**: for every countable infinite
discrete amenable ICC group $\Gamma$ and every admissible Jones index
$N \in \{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$, $L(\Gamma)$ is injective and AFD, and
there exists a hyperfinite Type $\mathrm{II}_1$ `JonesSubfactorTower` of index $N$ on
$\ell^2(\mathbb{N})$ with non-vanishing Jones projections, genuine subfactor index
$[T_1 : T_0] = N$, level-$1$ factor $*$-isomorphic to $L(\Gamma)$, and a strand-compatible family
of Temperley–Lieb $*$-algebra homomorphisms from $\mathrm{TL}_k(\sqrt{N})$ into the higher
relative commutants $A_0' \cap A_k$. -/
theorem amenable_icc_subfactor_planar_bridge.{u}
    {Γ : Type u} [Group Γ] [Countable Γ] [Infinite Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (hamen : TauCeti.Amenable Γ)
    (hicc : ∀ g : Γ, g ≠ 1 → Set.Infinite {h * g * h⁻¹ | h : Γ})
    {N : ℝ} (hN : N ∈ TauCeti.TemperleyLieb.jonesIndexValues) :
    (groupVonNeumannAlgebra Γ).IsInjective ∧
    (groupVonNeumannAlgebra Γ).IsAFD ∧
    ∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) N)
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal N ∧
      Nonempty (groupVonNeumannAlgebra Γ ≃⋆ₐ[ℂ] T.alg 1) ∧
      ∃ Φ : ∀ k : ℕ,
          TauCeti.TemperleyLieb ℂ (Real.sqrt N : ℂ) k →⋆ₐ[ℂ] higherRelCommutant T k,
        (∀ (k : ℕ) (i : Fin (k - 1)),
          Φ k (TauCeti.TemperleyLieb.e (Real.sqrt N : ℂ) i) =
            (Real.sqrt N : ℂ) •
              (⟨T.proj i.1, jonesProj_mem_higherRelCommutant T (by omega)⟩ :
                higherRelCommutant T k)) ∧
        (∀ (k : ℕ) (x : TauCeti.TemperleyLieb ℂ (Real.sqrt N : ℂ) (k + 1)),
          Φ (k + 2) (TauCeti.TemperleyLieb.strandIncl x) =
            inclusion (higherRelCommutant_mono T (Nat.le_succ (k + 1))) (Φ (k + 1) x)) := by
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨hinj, hafd, -, huniq⟩ :=
    isInjective_isAFD_and_starAlgEquiv_of_amenable_icc.{u, 0} hamen hicc
  obtain ⟨T, D₀, D₁, hT1_afd, hD₀, hD₁, hproj, hidx, Φ, hΦe, hΦincl⟩ :=
    exists_afd_jonesSubfactorTower_with_tlHom hN
  have hT1_inj : (T.alg 1).IsInjective :=
    (connes_haagerup_isInjective_iff_isAFD (T.alg 1)).mpr hT1_afd
  exact ⟨hinj, hafd, T, D₀, D₁, hT1_afd, hD₀, hD₁, hproj, hidx,
    huniq (T.alg 1) D₁ hT1_inj hD₁, Φ, hΦe, hΦincl⟩

/-- **Subfactor index quantization to AFD planar-tower bridge**: for every finite-index inclusion
$A_0 \le A_1$ of separable Type $\mathrm{II}_1$ factors with $\beta = [A_1 : A_0] < \infty$, the
index $\beta$ belongs to $\{4\cos^2(\pi/m) : m \ge 3\} \cup [4, \infty)$, $(A_0, A_1)$ embeds via
a pair-preserving $*$-isomorphism as the base step of a separable `JonesSubfactorTower` of index
$\beta$ with non-vanishing projections and index $[T_1 : T_0] = \beta$, $\beta$ is realized by an
AFD Type $\mathrm{II}_1$ tower on $\ell^2(\mathbb{N})$ with non-vanishing projections and index
$[T_1 : T_0] = \beta$, and $L(\mathbb{F}_\infty)$ provides a contrasting non-AFD Type
$\mathrm{II}_1$ factor. -/
theorem subfactorIndex_quantization_planar_bridge.{u} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A₀ A₁ : VonNeumannAlgebra H} {D₀ : A₀ → ℝ≥0∞} {D₁ : A₁ → ℝ≥0∞}
    (hLe : A₀ ≤ A₁) (hT₀ : StarProjection.IsTypeII1Factor A₀ D₀)
    (hT₁ : StarProjection.IsTypeII1Factor A₁ D₁)
    (hfin : subfactorIndex A₀ A₁ < ⊤) :
    let β := (subfactorIndex A₀ A₁).toReal
    β ∈ TauCeti.TemperleyLieb.jonesIndexValues ∧
      (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (_ : TopologicalSpace.SeparableSpace K) (T : JonesSubfactorTower K β),
        (∀ i : ℕ, T.proj i ≠ 0) ∧
        subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal β ∧
        (∃ e : T.alg 1 ≃⋆ₐ[ℂ] A₁,
          ∀ x : T.alg 1, (e x : H →L[ℂ] H) ∈ A₀ ↔ (x : K →L[ℂ] K) ∈ T.alg 0)) ∧
      (∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) β)
        (E₀ : T.alg 0 → ℝ≥0∞) (E₁ : T.alg 1 → ℝ≥0∞),
        (T.alg 1).IsAFD ∧
        StarProjection.IsTypeII1Factor (T.alg 0) E₀ ∧
        StarProjection.IsTypeII1Factor (T.alg 1) E₁ ∧
        (∀ i : ℕ, T.proj i ≠ 0) ∧
        subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal β) ∧
      ((∃ D : groupVonNeumannAlgebra (FreeGroup ℕ) → ℝ≥0∞,
          StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra (FreeGroup ℕ)) D) ∧
        ¬ (groupVonNeumannAlgebra (FreeGroup ℕ)).IsAFD) := by
  obtain ⟨hβ, K, i1, i2, i3, i4, T, hproj, hidx, e, he⟩ :=
    subfactorIndex_quantization_and_tower hLe hT₀ hT₁ hfin
  exact ⟨hβ, ⟨K, i1, i2, i3, i4, T, hproj, hidx, e, he⟩,
    jones_popa_subfactor_planar_reconstruction_proved.1 hβ,
    jones_popa_subfactor_planar_reconstruction_proved.2⟩

/-- **Concrete cross-pillar non-vacuity witness**: instantiates the Connes hyperfiniteness and
Jones–Popa planar-tower bridge for $\Gamma = S_\infty$ (`TauCeti.FinitaryPerm`) at both the
discrete-series index $N = 2 = 4\cos^2(\pi/4)$ and the continuous-series boundary $N = 4$ (with
non-vanishing projections and exact initial subfactor indices), together with the non-AFD Type
$\mathrm{II}_1$ free group factor $L(\mathbb{F}_\infty)$. -/
private theorem jonesFusionFoundation_witness :
    (groupVonNeumannAlgebra TauCeti.FinitaryPerm).IsInjective ∧
    (groupVonNeumannAlgebra TauCeti.FinitaryPerm).IsAFD ∧
    (∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) 2)
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal 2 ∧
      Nonempty (groupVonNeumannAlgebra TauCeti.FinitaryPerm ≃⋆ₐ[ℂ] T.alg 1)) ∧
    (∃ (T : JonesSubfactorTower (lp (fun _ : ℕ ↦ ℂ) 2) 4)
      (D₀ : T.alg 0 → ℝ≥0∞) (D₁ : T.alg 1 → ℝ≥0∞),
      (T.alg 1).IsAFD ∧
      StarProjection.IsTypeII1Factor (T.alg 0) D₀ ∧
      StarProjection.IsTypeII1Factor (T.alg 1) D₁ ∧
      (∀ i : ℕ, T.proj i ≠ 0) ∧
      subfactorIndex (T.alg 0) (T.alg 1) = ENNReal.ofReal 4 ∧
      Nonempty (groupVonNeumannAlgebra TauCeti.FinitaryPerm ≃⋆ₐ[ℂ] T.alg 1)) ∧
    ((∃ D : groupVonNeumannAlgebra (FreeGroup ℕ) → ℝ≥0∞,
        StarProjection.IsTypeII1Factor (groupVonNeumannAlgebra (FreeGroup ℕ)) D) ∧
      ¬ (groupVonNeumannAlgebra (FreeGroup ℕ)).IsAFD) := by
  let _ : TopologicalSpace TauCeti.FinitaryPerm := ⊥
  let _ : DiscreteTopology TauCeti.FinitaryPerm := ⟨rfl⟩
  have _ : Infinite TauCeti.FinitaryPerm := infinite_finitaryPerm
  have hamen : TauCeti.Amenable TauCeti.FinitaryPerm :=
    amenable_finitaryPerm ⊥ ⟨rfl⟩ inferInstance
  have h2 : (2 : ℝ) ∈ TauCeti.TemperleyLieb.jonesIndexValues :=
    TauCeti.TemperleyLieb.two_mem_and_three_halves_notMem_jonesIndexValues.1
  have h4 : (4 : ℝ) ∈ TauCeti.TemperleyLieb.jonesIndexValues :=
    TauCeti.TemperleyLieb.mem_jonesIndexValues_iff.mpr (Or.inr le_rfl)
  obtain ⟨hinj, hafd, T2, D20, D21, h2afd, h20, h21, h2proj, h2idx, h2eq, -⟩ :=
    amenable_icc_subfactor_planar_bridge hamen infinite_conjClass_finitaryPerm h2
  obtain ⟨-, -, T4, D40, D41, h4afd, h40, h41, h4proj, h4idx, h4eq, -⟩ :=
    amenable_icc_subfactor_planar_bridge hamen infinite_conjClass_finitaryPerm h4
  exact ⟨hinj, hafd, ⟨T2, D20, D21, h2afd, h20, h21, h2proj, h2idx, h2eq⟩,
    ⟨T4, D40, D41, h4afd, h40, h41, h4proj, h4idx, h4eq⟩,
    isTypeII1Factor_and_not_isAFD_groupVonNeumannAlgebra_freeGroup_nat⟩

end PaperLib.VonNeumannAlgebra

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory BraidedCategory TauCeti

namespace PaperLib.CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

universe w v u

/-- **Unified ENO positive spherical pivotal and DGNO prime-primary splitting theorem**: for every
pointed braided complex fusion category $\mathcal{C}$ of global Frobenius–Perron dimension
$p^a M$ ($p$ prime, $\gcd(p, M) = 1$), without any ambient pivotal or modularity hypothesis,
$\mathcal{C}$ and both primary factors $\mathcal{C}_p$, $\mathcal{C}_{\mathrm{cop}}$ each admit a
unique positive spherical pivotal structure matching Frobenius–Perron dimensions, the factors
Müger-centralize one another, `deligneTensorFunctor` gives a braided $\mathbb{C}$-linear strong
monoidal equivalence $\mathcal{C}_p \boxtimes \mathcal{C}_{\mathrm{cop}} \simeq \mathcal{C}$,
$\mathcal{C}_p$ is a $p$-fusion category of dimension $p^a$, and $\mathcal{C}_{\mathrm{cop}}$ and
$\mathcal{C}$ are nilpotent fusion categories of dimensions $M$ and $p^a M$. -/
theorem pointedBraided_positive_pivotal_and_prime_split
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RigidCategory C]
    [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [Simple (𝟙_ C)] [EssentiallySmall.{w} C] [Fintype (SimpleClasses C)]
    {p a M : ℕ} (hPt : IsPointedFusion.{w} ℂ C) (hp : Nat.Prime p) (hcop : Nat.Coprime p M)
    (hFP : frobeniusPerronGlobalDim.{w} ℂ C = ((p ^ a * M : ℕ) : ℝ)) :
    let Gp := pPrimaryInvertibleSubgroup.{w} C p a
    let Gm := coprimeOrderInvertibleSubgroup.{w} C M
    let Pp := pointedSubgroupProp.{w} ℂ Gp
    let Pm := pointedSubgroupProp.{w} ℂ Gm
    let _ := fullSubcategoryRigidCategory Pp
    let _ := fullSubcategoryRigidCategory Pm
    (∃! P : PivotalCategory C,
        (∀ X : C, @leftDim C _ _ _ P X = (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C)) ∧
          (let _ := P; SphericalCategory C)) ∧
      (∃! P : PivotalCategory Pp.FullSubcategory,
        (∀ X : Pp.FullSubcategory,
          @leftDim Pp.FullSubcategory _ _ _ P X =
            (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ Pp.FullSubcategory)) ∧
          (let _ := P; SphericalCategory Pp.FullSubcategory)) ∧
      (∃! P : PivotalCategory Pm.FullSubcategory,
        (∀ X : Pm.FullSubcategory,
          @leftDim Pm.FullSubcategory _ _ _ P X =
            (frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ Pm.FullSubcategory)) ∧
          (let _ := P; SphericalCategory Pm.FullSubcategory)) ∧
      (∀ (X : Pp.FullSubcategory) (Y : Pm.FullSubcategory), BraidedCentralizes X.obj Y.obj) ∧
      (deligneTensorFunctor (k := ℂ) Pp.ι Pm.ι).IsEquivalence ∧
      IsPFusion.{w} ℂ Pp.FullSubcategory p ∧
      IsPointedFusion.{w} ℂ Pm.FullSubcategory ∧
      IsNilpotentFusion Pm.FullSubcategory ∧
      IsNilpotentFusion C ∧
      frobeniusPerronGlobalDim.{w} ℂ Pp.FullSubcategory = ((p ^ a : ℕ) : ℝ) ∧
      frobeniusPerronGlobalDim.{w} ℂ Pm.FullSubcategory = (M : ℝ) := by
  let Gp := pPrimaryInvertibleSubgroup.{w} C p a
  let Gm := coprimeOrderInvertibleSubgroup.{w} C M
  let Pp := pointedSubgroupProp.{w} ℂ Gp
  let Pm := pointedSubgroupProp.{w} ℂ Gm
  let _ := fullSubcategoryRigidCategory Pp
  let _ := fullSubcategoryRigidCategory Pm
  have hPt_p : IsPointedFusion.{w} ℂ Pp.FullSubcategory := by
    rw [isPointedFusion_iff]
    intro S
    have _ : Simple S.repr.obj := (simple_iff_simple_obj S.repr).mp inferInstance
    rw [isInvertibleSimpleClass_iff, frobeniusPerronDim_fullSubcategory_eq]
    have hinv : IsInvertibleSimpleClass.{w} ℂ (SimpleClasses.classOf S.repr.obj) :=
      hPt (SimpleClasses.classOf S.repr.obj)
    rw [isInvertibleSimpleClass_iff] at hinv
    rwa [← frobeniusPerronDim_eq_of_iso ℂ (SimpleClasses.classOfReprIso S.repr.obj)]
  obtain ⟨hcent, heq, hPF, hPt_m, hNil_m, hdim_p, hdim_m⟩ :=
    pointedBraided_prime_split (C := C) hPt hp hcop hFP
  refine ⟨existsUnique_positive_spherical_pivotalCategory_of_pointed_braided hPt,
    existsUnique_positive_spherical_pivotalCategory_of_pointed_braided hPt_p,
    existsUnique_positive_spherical_pivotalCategory_of_pointed_braided hPt_m,
    hcent, heq, hPF, hPt_m, hNil_m, isNilpotentFusion_of_isPointedFusion hPt, hdim_p, hdim_m⟩

end PaperLib.CategoryTheory
