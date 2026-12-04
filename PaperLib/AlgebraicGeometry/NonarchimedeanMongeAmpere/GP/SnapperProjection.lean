module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperInvariant
public import PaperLib.AlgebraicGeometry.Variety.Basic

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sheaves.Stalks
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.KrullDimension.Irreducible
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectiveCoherence

/-!
# Snapper–Kleiman Projection Formula (under standard Lean axioms)

Building on the cohomological and generic-rank infrastructure in `SnapperInvariant`, this module
proves the (under standard Lean axioms) Snapper–Kleiman vanishing, degree-proportionality, and
projection formulas for
`snapperIntersection` via simultaneous induction on `n : ℕ`:

- `P₁(n)`: On any proper `k`-scheme `X` with `topologicalKrullDim X ≤ m`, `snapperSheaf k m n F Ls`
  vanishes whenever `F` is coherent and supported on a closed subset `Z` of Krull dimension `< n`.
- `P₂(n)`: On any integral proper `k`-scheme `X` of dimension `n` with `topologicalKrullDim X ≤ m`,
  `snapperSheaf k m n F Ls = (genericRank F : ℤ) * snapperSheaf k m n (𝟙_ X.Modules) Ls` for every
  coherent `F : X.Modules`.

## Main exports

- `snapperSheaf_eq_zero_of_isSupportedOn` (`P₁(n)`)
- `snapperSheaf_eq_genericRank_mul` (`P₂(n)`)
- `snapperIntersection_eq_zero_of_varietyDim_lt`
- `snapperIntersection_pullback_eq_zero_of_target_varietyDim_lt`
- `snapperIntersection_pullback_eq_zero_of_not_dominant`
- `snapperIntersection_pullback_eq_degree_mul`
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry PaperLib.AlgebraicGeometry
open scoped Topology

namespace AlgebraicGeometry

/-! ### Private Algebraic and Topological Helpers -/

private lemma isFinitePresentation_of_invertible {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property.2

private lemma isCoherent_of_invertible {X : Scheme.{u}} [IsLocallyNoetherian X]
    (L : InvertibleSheaf X) : L.obj.IsCoherent := by
  have _ : L.obj.IsFinitePresentation := isFinitePresentation_of_invertible L
  have _ : (L.obj ⊗ 𝟙_ X.Modules).IsCoherent := inferInstance
  exact Scheme.Modules.IsCoherent.of_iso (ρ_ L.obj)

private lemma isCoherent_tensor_invertible {X : Scheme.{u}} (L : InvertibleSheaf X)
    (F : X.Modules) [F.IsCoherent] : (L.obj ⊗ F).IsCoherent := by
  have _ : L.obj.IsFinitePresentation := isFinitePresentation_of_invertible L
  exact inferInstance

private lemma isZero_of_forall_subsingleton_stalk {X : Scheme.{u}} (F : X.Modules)
    (h : ∀ x : X, Subsingleton (F.presheaf.stalk x)) : IsZero F := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U s
  change s = 0
  refine TopCat.Presheaf.section_ext (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U s 0 fun x hx ↦ ?_
  have _ := h x
  exact Subsingleton.elim _ _

private lemma isEmpty_of_topologicalKrullDim_lt_zero {T : Type*} [TopologicalSpace T]
    (h : topologicalKrullDim T < (0 : WithBot ℕ∞)) : IsEmpty T := by
  refine ⟨fun t ↦ ?_⟩
  have hne : Nonempty (IrreducibleCloseds T) :=
    ⟨⟨closure {t}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim T := Order.krullDim_nonneg_iff.mpr hne
  exact not_lt_of_ge h0 h

private lemma shortExact_mono_cokernel {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) [Mono φ] :
    (ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  exact ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
    (fun {T} k hk ↦ cokernel.desc φ k hk)
    (fun k hk ↦ cokernel.π_desc _ _ _)
    (fun k hk m hm ↦ by rw [← cancel_epi (cokernel.π φ), hm, cokernel.π_desc]))

private lemma shortExact_kernel_factorThruImage {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) :
    (ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ) (by
      rw [← cancel_mono (Abelian.image.ι φ), Category.assoc, Abelian.image.fac,
        kernel.condition, Limits.zero_comp])).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun {T} k hk ↦ kernel.lift φ k (by rw [← Abelian.image.fac φ, ← Category.assoc, hk,
      Limits.zero_comp]))
    (fun k hk ↦ kernel.lift_ι _ _ _)
    (fun k hk m hm ↦ by rw [← cancel_mono (kernel.ι φ), hm, kernel.lift_ι]))

private lemma shortExact_image_cokernel {C : Type*} [Category C] [Abelian C]
    {A B : C} (φ : A ⟶ B) :
    (ShortComplex.mk (Abelian.image.ι φ) (cokernel.π φ) (by
      rw [← cancel_epi (Abelian.factorThruImage φ), ← Category.assoc, Abelian.image.fac,
        cokernel.condition, Limits.comp_zero])).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  refine ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ _ _
    (fun {T} k hk ↦ cokernel.desc φ k (by rw [← Abelian.image.fac φ, Category.assoc, hk,
      Limits.comp_zero]))
    (fun k hk ↦ cokernel.π_desc _ _ _)
    (fun k hk m hm ↦ by rw [← cancel_epi (cokernel.π φ), hm, cokernel.π_desc]))

private lemma isCoherent_image {X : Scheme.{u}} {A B : X.Modules}
    [A.IsCoherent] [B.IsCoherent] (φ : A ⟶ B) : (Abelian.image φ).IsCoherent := by
  have _ : (cokernel (kernel.ι φ)).IsCoherent := by
    have _ : (kernel φ).IsCoherent := Scheme.Modules.instIsCoherentKernel φ
    exact Scheme.Modules.instIsCoherentCokernel (kernel.ι φ)
  exact Scheme.Modules.IsCoherent.of_iso (asIso (Abelian.coimageImageComparison φ))

/-! ### Section 4 — Simultaneous Induction on Dimension -/

section MutualInduction

private def VanishStmt (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (m : ℕ), topologicalKrullDim X ≤ (m : WithBot ℕ∞) →
    ∀ (Z : Closeds X), topologicalKrullDim (Z : Set X) < (n : WithBot ℕ∞) →
    ∀ (F : X.Modules) [F.IsCoherent], IsSupportedOn F Z →
    ∀ (Ls : Fin n → InvertibleSheaf X), snapperSheaf k m n F Ls = 0

private def RankStmt (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))]
    (m : ℕ), topologicalKrullDim X ≤ (m : WithBot ℕ∞) → X.varietyDim k = n →
    ∀ (F : X.Modules) [F.IsCoherent] (Ls : Fin n → InvertibleSheaf X),
      snapperSheaf k m n F Ls = (genericRank F : ℤ) * snapperSheaf k m n (𝟙_ X.Modules) Ls

private lemma vanishStmt_zero (k : Type u) [Field k] : VanishStmt k 0 := by
  intro X _ _ m _ Z hZ F _ hsupp Ls
  have hZ_emp : IsEmpty (Z : Set X) := isEmpty_of_topologicalKrullDim_lt_zero (by simpa using hZ)
  have hFzero : IsZero F := isZero_of_forall_subsingleton_stalk F fun x ↦
    (isSupportedOn_iff F Z).mp hsupp x fun hxZ ↦ hZ_emp.false ⟨x, hxZ⟩
  exact snapperSheaf_isZero k m 0 hFzero Ls

private lemma snapperSheaf_zero_eq_finrank_cohomology (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] (F : X.Modules) (Ls : Fin 0 → InvertibleSheaf X) :
    snapperSheaf k 0 0 F Ls =
      (Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0) : ℤ) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S; simp [Finset.eq_empty_of_isEmpty]
  rw [snapperSheaf_def, huniv]
  simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty]
  rw [← LineBundleClass.mk_trivial, eulerCharTensorClass_mk]
  have e : (InvertibleSheaf.trivial X).obj ⊗ F ≅ F :=
    whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) F ≪≫ λ_ F
  rw [Scheme.Modules.eulerCharBelow_congr k e 1, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_zero, zero_add, pow_zero, one_mul]

private lemma rankStmt_zero (k : Type u) [Field k] : RankStmt k 0 := by
  intro X _ _ _ m hm h0 F _ Ls
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  have hdimX : topologicalKrullDim X = (0 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k, h0]; rfl
  rw [snapperSheaf_cutoff_eq k (m₂ := 0) hm (by rw [hdimX]; exact le_rfl) 0 F Ls,
    snapperSheaf_cutoff_eq k (m₂ := 0) hm (by rw [hdimX]; exact le_rfl) 0 (𝟙_ X.Modules) Ls,
    snapperSheaf_zero_eq_finrank_cohomology k F Ls,
    snapperSheaf_zero_eq_finrank_cohomology k (𝟙_ X.Modules) Ls]
  have hsubX : Subsingleton X := (Scheme.varietyDim_eq_zero_iff_subsingleton k).mp h0
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  have hUtop : U = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim z (genericPoint X) ▸ hxU
  have htop_aff : IsAffineOpen (⊤ : X.Opens) := hUtop ▸ hU
  let _ : IsAffine (⊤ : X.Opens).toScheme := htop_aff
  let _ : IsAffine X := IsAffine.of_isIso X.topIso.inv
  have hsub_spec : Subsingleton (PrimeSpectrum Γ(X, ⊤)) :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso X.isoSpec)).surjective.subsingleton
  have hfieldΓ : IsField Γ(X, ⊤) := by
    refine ⟨exists_pair_ne Γ(X, ⊤), mul_comm, fun {a} ha ↦ ?_⟩
    by_contra hnu
    obtain ⟨𝔪, h𝔪_max, ha𝔪⟩ := Ideal.exists_le_maximal (Ideal.span {a})
      (Ideal.span_singleton_ne_top (isUnit_iff_exists_inv.not.mpr hnu))
    have hbot_prime : (⊥ : Ideal Γ(X, ⊤)).IsPrime := Ideal.isPrime_bot
    have heq_p : (⟨𝔪, h𝔪_max.isPrime⟩ : PrimeSpectrum Γ(X, ⊤)) = ⟨⊥, hbot_prime⟩ :=
      Subsingleton.elim _ _
    have h𝔪_bot : 𝔪 = ⊥ := congrArg PrimeSpectrum.asIdeal heq_p
    exact ha (by simpa [h𝔪_bot] using ha𝔪 (Ideal.subset_span (Set.mem_singleton a)))
  let _ : Field Γ(X, ⊤) := hfieldΓ.toField
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let η : (⊤ : X.Opens) := ⟨genericPoint X, trivial⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf η
  let _ := F.moduleSectionStalk η
  have _ := F.isScalarTower_sectionStalk η
  have _ := htop_aff.isLocalization_stalk η
  have _ := F.isLocalizedModule_germₗ η htop_aff
  have hp : (htop_aff.primeIdealOf η).asIdeal.primeCompl ≤ nonZeroDivisors Γ(X, ⊤) := fun r hr ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hr (h0 ▸ (htop_aff.primeIdealOf η).asIdeal.zero_mem)
  have hrank : genericRank F = Module.finrank Γ(X, ⊤) Γ(F, ⊤) := by
    rw [genericRank_def,
      IsLocalization.finrank_eq X.functionField (htop_aff.primeIdealOf η).asIdeal.primeCompl hp,
      IsLocalizedModule.finrank_eq (htop_aff.primeIdealOf η).asIdeal.primeCompl (F.germₗ η) hp]
  let _ : Algebra k Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections k X).toAlgebra
  have _ : IsScalarTower k Γ(X, ⊤) Γ(F, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun r x ↦
      (Scheme.Modules.base_smul_globalSections k X F r x).symm
  have _ : FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0) :=
    finiteDimensional_cohomology_of_isProper k F 0
  have _ : FiniteDimensional k
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (𝟙_ X.Modules) 0) :=
    finiteDimensional_cohomology_of_isProper k (𝟙_ X.Modules) 0
  have eF : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0 ≃ₗ[k] Γ(F, ⊤) :=
    Scheme.Modules.cohomologyZeroBaseLinearEquiv k X F
  let eSec : Γ(𝟙_ X.Modules, ⊤) ≃ₗ[k] Γ(X, ⊤) :=
    { toFun := fun s ↦ s
      invFun := fun s ↦ s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r s ↦ by
        rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
        rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eO : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (𝟙_ X.Modules) 0 ≃ₗ[k] Γ(X, ⊤) :=
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X (𝟙_ X.Modules)).trans eSec
  have _ : FiniteDimensional k Γ(X, ⊤) := Module.Finite.equiv eO
  have _ : FiniteDimensional Γ(X, ⊤) Γ(F, ⊤) := F.finite_sections_of_isAffineOpen ⊤ htop_aff
  have hmul : Module.finrank k Γ(X, ⊤) * Module.finrank Γ(X, ⊤) Γ(F, ⊤) =
      Module.finrank k Γ(F, ⊤) :=
    Module.finrank_mul_finrank k Γ(X, ⊤) Γ(F, ⊤)
  rw [eF.finrank_eq, eO.finrank_eq, hrank, ← hmul]
  push_cast
  ring

private lemma vanishStmt_succ (k : Type u) [Field k] (n : ℕ)
    (hv : VanishStmt k n) (hr : RankStmt k n) : VanishStmt k (n + 1) := by
  intro X _ _ m hm Z hZ F _ hF Ls
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : NoetherianSpace X := inferInstance
  revert F
  refine WellFoundedLT.induction
    (motive := fun Z : Closeds X ↦ topologicalKrullDim (Z : Set X) < ((n + 1 : ℕ) : WithBot ℕ∞) →
      ∀ (F : X.Modules) [F.IsCoherent], IsSupportedOn F Z →
        snapperSheaf k m (n + 1) F Ls = 0)
    Z (fun Z ih hZ F _ hF ↦ ?_) hZ
  let iZ := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  let Z_red := (Scheme.IdealSheafData.vanishingIdeal Z).subscheme
  let _ : Z_red.Over (Spec (.of k)) := ⟨iZ ≫ (X ↘ Spec (.of k))⟩
  have _ : iZ.IsOver (Spec (.of k)) := ⟨rfl⟩
  have _ : IsLocallyNoetherian Z_red := LocallyOfFiniteType.isLocallyNoetherian iZ
  have _ : IsProper (Z_red ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (iZ ≫ (X ↘ Spec (.of k))))
  have hdimZ_le_m : topologicalKrullDim Z_red ≤ (m : WithBot ℕ∞) :=
    iZ.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hm
  suffices hred : ∀ (G : Z_red.Modules) [G.IsCoherent],
      snapperSheaf k m (n + 1) G (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)) = 0 by
    obtain ⟨N, hN⟩ := exists_iterUnitKer_isZero_of_isSupportedOn F Z hF
    have hback : ∀ d : ℕ, d ≤ N →
        snapperSheaf k m (n + 1) (iterUnitKer iZ F (N - d)) Ls = 0 := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero]
        exact snapperSheaf_isZero k m (n + 1) hN Ls
      | succ d ihd =>
        intro hd
        have hstep : N - (d + 1) + 1 = N - d := by omega
        have _ : (iterUnitKer iZ F (N - (d + 1))).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (d + 1))
        have _ : ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1)))).IsCoherent :=
          Scheme.Modules.instIsCoherentPullbackObj iZ _
        have _ : ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1))))).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        have _ : (iterUnitKer iZ F (N - (d + 1) + 1)).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (d + 1) + 1)
        have _ : (kernel ((Scheme.Modules.pullbackPushforwardAdjunction iZ).unit.app
            (iterUnitKer iZ F (N - (d + 1))))).IsCoherent :=
          isCoherent_iterUnitKer iZ F (N - (d + 1) + 1)
        have _ : ((𝟭 X.Modules).obj (iterUnitKer iZ F (N - (d + 1)))).IsCoherent := ‹_›
        have _ : ((Scheme.Modules.pullback iZ ⋙ Scheme.Modules.pushforward iZ).obj
            (iterUnitKer iZ F (N - (d + 1)))).IsCoherent := ‹_›
        have hS := shortExact_iterUnitKer iZ F (N - (d + 1))
        have hX₁ : snapperSheaf k m (n + 1) (iterUnitKer iZ F (N - (d + 1) + 1)) Ls = 0 := by
          rw [hstep]; exact ihd (by omega)
        have hX₃ : snapperSheaf k m (n + 1) ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1))))) Ls = 0 := by
          rw [snapperSheaf_pushforward_of_isClosedImmersion k iZ]
          exact hred _
        have hadd := snapperSheaf_eq_add_of_shortExact k hm (n + 1) hS Ls
        change snapperSheaf k m (n + 1) (iterUnitKer iZ F (N - (d + 1))) Ls =
          snapperSheaf k m (n + 1) (iterUnitKer iZ F (N - (d + 1) + 1)) Ls +
          snapperSheaf k m (n + 1) ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pullback iZ).obj (iterUnitKer iZ F (N - (d + 1))))) Ls at hadd
        rw [hadd, hX₁, hX₃, add_zero]
    have h0 := hback N le_rfl
    rwa [Nat.sub_self, iterUnitKer_zero] at h0
  intro G _
  have hiZ_mem (z : Z_red) : iZ z ∈ (Z : Set X) := by
    rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  by_cases hZne : (Z : Set X).Nonempty
  · by_cases hZirr : IsIrreducible (Z : Set X)
    · have _ : IsIntegral Z_red :=
        Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal hZirr
      have hdim_le : topologicalKrullDim Z_red ≤ topologicalKrullDim (Z : Set X) := by
        let f : Z_red → (Z : Set X) := fun z ↦ ⟨iZ z, hiZ_mem z⟩
        have hind : Topology.IsInducing f :=
          Topology.IsInducing.of_comp (iZ.continuous.subtype_mk hiZ_mem)
            continuous_subtype_val iZ.isClosedEmbedding.isInducing
        exact hind.topologicalKrullDim_le
      have hdim_lt : (Z_red.varietyDim k : WithBot ℕ∞) < ((n + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← Scheme.topologicalKrullDim_eq_varietyDim k]
        exact lt_of_le_of_lt hdim_le hZ
      have hdim_le_n : Z_red.varietyDim k ≤ n := by
        have hlt : Z_red.varietyDim k < n + 1 := by exact_mod_cast hdim_lt
        omega
      let Ls' : Fin (n + 1) → InvertibleSheaf Z_red :=
        fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)
      change snapperSheaf k m (n + 1) G Ls' = 0
      rw [snapperSheaf_succ k m n G Ls']
      have _ : ((Ls' 0).dual.obj ⊗ G).IsCoherent := isCoherent_tensor_invertible (Ls' 0).dual G
      rcases lt_or_eq_of_le hdim_le_n with hlt | heq
      · have htop_lt : topologicalKrullDim ((⊤ : Closeds Z_red) : Set Z_red) <
            (n : WithBot ℕ∞) := by
          have h1 : topologicalKrullDim ((⊤ : Closeds Z_red) : Set Z_red) ≤
              topologicalKrullDim Z_red :=
            topologicalKrullDim_subspace_le Z_red _
          refine lt_of_le_of_lt h1 ?_
          rw [Scheme.topologicalKrullDim_eq_varietyDim k]
          exact_mod_cast hlt
        rw [hv m hdimZ_le_m ⊤ htop_lt G (isSupportedOn_top G) (Ls' ∘ Fin.succ),
          hv m hdimZ_le_m ⊤ htop_lt ((Ls' 0).dual.obj ⊗ G) (isSupportedOn_top _) (Ls' ∘ Fin.succ),
          sub_self]
      · rw [hr m hdimZ_le_m heq G (Ls' ∘ Fin.succ),
          hr m hdimZ_le_m heq ((Ls' 0).dual.obj ⊗ G) (Ls' ∘ Fin.succ),
          genericRank_tensor_invertible (Ls' 0).dual G, sub_self]
    · have hnotpre : ¬ IsPreirreducible (Z : Set X) := fun hp ↦ hZirr ⟨hZne, hp⟩
      unfold IsPreirreducible at hnotpre
      push Not at hnotpre
      obtain ⟨u, v, hu, hv_open, hZu, hZv, huv⟩ := hnotpre
      let Z₁ : Closeds X := ⟨(Z : Set X) \ u, Z.isClosed.sdiff hu⟩
      let Z₂ : Closeds X := ⟨(Z : Set X) \ v, Z.isClosed.sdiff hv_open⟩
      have hZ₁_lt : Z₁ < Z := by
        refine lt_of_le_of_ne Set.sdiff_subset fun heq ↦ ?_
        obtain ⟨x, hxZ, hxu⟩ := hZu
        exact ((by rw [heq]; exact hxZ : x ∈ (Z₁ : Set X))).2 hxu
      have hZ₂_lt : Z₂ < Z := by
        refine lt_of_le_of_ne Set.sdiff_subset fun heq ↦ ?_
        obtain ⟨x, hxZ, hxv⟩ := hZv
        exact ((by rw [heq]; exact hxZ : x ∈ (Z₂ : Set X))).2 hxv
      have hZ₁_dim : topologicalKrullDim (Z₁ : Set X) < ((n + 1 : ℕ) : WithBot ℕ∞) :=
        lt_of_le_of_lt
          (Topology.IsEmbedding.inclusion Set.sdiff_subset).isInducing.topologicalKrullDim_le hZ
      have hZ₂_dim : topologicalKrullDim (Z₂ : Set X) < ((n + 1 : ℕ) : WithBot ℕ∞) :=
        lt_of_le_of_lt
          (Topology.IsEmbedding.inclusion Set.sdiff_subset).isInducing.topologicalKrullDim_le hZ
      let W₁ : Closeds Z_red := ⟨iZ ⁻¹' (Z₁ : Set X), Z₁.isClosed.preimage iZ.continuous⟩
      let W₂ : Closeds Z_red := ⟨iZ ⁻¹' (Z₂ : Set X), Z₂.isClosed.preimage iZ.continuous⟩
      have hW_union : W₁ ⊔ W₂ = ⊤ := eq_top_iff.mpr fun z _ ↦ by
        have hzZ : iZ z ∈ (Z : Set X) := hiZ_mem z
        by_cases hzu : iZ z ∈ u
        · right
          refine ⟨hzZ, fun hzv ↦ ?_⟩
          exact Set.notMem_empty (iZ z) (huv ▸ ⟨hzZ, hzu, hzv⟩)
        · left; exact ⟨hzZ, hzu⟩
      let i₁ := (Scheme.IdealSheafData.vanishingIdeal W₁).subschemeι
      let η₁ := (Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app G
      have _ : Epi η₁ := epi_unit_app_of_isClosedImmersion i₁ G
      have hS₁ : (ShortComplex.mk (kernel.ι η₁) η₁ (kernel.condition η₁)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel η₁) inferInstance inferInstance
      have _ : IsLocallyNoetherian (Scheme.IdealSheafData.vanishingIdeal W₁).subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian i₁
      have _ : ((Scheme.Modules.pullback i₁).obj G).IsCoherent :=
        Scheme.Modules.instIsCoherentPullbackObj i₁ G
      have _ : ((Scheme.Modules.pushforward i₁).obj
          ((Scheme.Modules.pullback i₁).obj G)).IsCoherent :=
        Scheme.Modules.isCoherent_pushforward_of_isFinite i₁ _
      have _ : ((𝟭 Z_red.Modules).obj G).IsCoherent := ‹_›
      have _ : ((Scheme.Modules.pullback i₁ ⋙ Scheme.Modules.pushforward i₁).obj G).IsCoherent :=
        ‹_›
      have _ : (kernel η₁).IsCoherent := Scheme.Modules.instIsCoherentKernel η₁
      have hK_zero : snapperSheaf k m (n + 1) (kernel η₁)
          (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)) = 0 := by
        have hK_W₂ : IsSupportedOn (kernel η₁) W₂ := isSupportedOn_kernel_unit_of_union hW_union G
        have hK_Z₂ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) Z₂ :=
          isSupportedOn_pushforward_of_isSupportedOn iZ hK_W₂ (Set.image_preimage_subset _ _)
        have _ : ((Scheme.Modules.pushforward iZ).obj (kernel η₁)).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        rw [← snapperSheaf_pushforward_of_isClosedImmersion k iZ]
        exact ih Z₂ hZ₂_lt hZ₂_dim ((Scheme.Modules.pushforward iZ).obj (kernel η₁)) hK_Z₂
      have hQ_zero : snapperSheaf k m (n + 1)
          ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))
          (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j)) = 0 := by
        have hQ_W₁ : IsSupportedOn
            ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G)) W₁ :=
          isSupportedOn_pushforward_of_isClosedImmersion i₁ _ W₁ (by
            rw [Scheme.IdealSheafData.range_subschemeι,
              Scheme.IdealSheafData.coe_support_vanishingIdeal])
        have hQ_Z₁ : IsSupportedOn ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G))) Z₁ :=
          isSupportedOn_pushforward_of_isSupportedOn iZ hQ_W₁ (Set.image_preimage_subset _ _)
        have _ : ((Scheme.Modules.pushforward iZ).obj
            ((Scheme.Modules.pushforward i₁).obj
              ((Scheme.Modules.pullback i₁).obj G))).IsCoherent :=
          Scheme.Modules.isCoherent_pushforward_of_isFinite iZ _
        rw [← snapperSheaf_pushforward_of_isClosedImmersion k iZ]
        exact ih Z₁ hZ₁_lt hZ₁_dim _ hQ_Z₁
      have hadd := snapperSheaf_eq_add_of_shortExact k hdimZ_le_m (n + 1) hS₁
        (fun j ↦ (InvertibleSheaf.pullback iZ).obj (Ls j))
      change snapperSheaf k m (n + 1) G _ =
        snapperSheaf k m (n + 1) (kernel η₁) _ +
        snapperSheaf k m (n + 1)
          ((Scheme.Modules.pushforward i₁).obj ((Scheme.Modules.pullback i₁).obj G)) _ at hadd
      rw [hadd, hK_zero, hQ_zero, add_zero]
  · have hemp : IsEmpty Z_red := ⟨fun z ↦ hZne ⟨iZ z, hiZ_mem z⟩⟩
    have hGzero : IsZero G := isZero_of_forall_subsingleton_stalk G fun z ↦ hemp.elim z
    exact snapperSheaf_isZero k m (n + 1) hGzero _

private lemma snapperSheaf_eq_zero_of_genericRank_zero (k : Type u) [Field k] {n : ℕ}
    (hv : VanishStmt k n) {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))] {m : ℕ} (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞))
    (hdim : X.varietyDim k = n) (F : X.Modules) [F.IsCoherent] (hr0 : genericRank F = 0)
    (Ls : Fin n → InvertibleSheaf X) : snapperSheaf k m n F Ls = 0 := by
  have _ : FiniteDimensional X.functionField (F.presheaf.stalk (genericPoint X)) := by
    have _ : F.IsFiniteType := inferInstance
    obtain ⟨U, hU, hη⟩ := exists_isAffineOpen_mem_genericPoint X
    let η : U := ⟨genericPoint X, hη⟩
    let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf η
    let _ := F.moduleSectionStalk η
    have _ := F.isScalarTower_sectionStalk η
    have _ := hU.isLocalization_stalk η
    have _ := F.isLocalizedModule_germₗ η hU
    have _ := F.finite_sections_of_isAffineOpen U hU
    exact Module.Finite.of_isLocalizedModule (hU.primeIdealOf η).asIdeal.primeCompl (F.germₗ η)
  have hsub : Subsingleton (F.presheaf.stalk (genericPoint X)) := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    have hpos : 0 < Module.finrank X.functionField (F.presheaf.stalk (genericPoint X)) :=
      Module.finrank_pos
    rw [← genericRank_def] at hpos
    omega
  obtain ⟨U, hηU, hUzero⟩ := exists_open_isZero_restrict_of_subsingleton_stalk F (genericPoint X)
    hsub
  let C : Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  have hsupp : IsSupportedOn F C := isSupportedOn_of_isZero_restrict U F hUzero
  have hC_ne : (C : Set X) ≠ Set.univ := fun heq ↦ by
    have : genericPoint X ∈ (C : Set X) := by rw [heq]; trivial
    exact this hηU
  have hX_fin : topologicalKrullDim X ≠ ⊤ := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    exact fun h ↦ ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
  have hC_lt : topologicalKrullDim (C : Set X) < (n : WithBot ℕ∞) := by
    have hlt := C.isClosed.topologicalKrullDim_lt hC_ne hX_fin
    rwa [Scheme.topologicalKrullDim_eq_varietyDim k, hdim] at hlt
  exact hv m hm C hC_lt F hsupp Ls
where
  exists_isAffineOpen_mem_genericPoint (X : Scheme.{u}) [IsIntegral X] :
      ∃ U : X.Opens, IsAffineOpen U ∧ genericPoint X ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hη, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
    exact ⟨U, hU, hη⟩

private lemma rankStmt_of_isProjectiveOver (k : Type u) [Field k] {n : ℕ} (hv : VanishStmt k n)
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [IsIntegral X]
    [IsProper (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (m : ℕ) (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞)) (hdim : X.varietyDim k = n)
    (Ls : Fin n → InvertibleSheaf X) :
    ∀ (r : ℕ) (F : X.Modules) [F.IsCoherent], genericRank F = r →
      snapperSheaf k m n F Ls = (r : ℤ) * snapperSheaf k m n (𝟙_ X.Modules) Ls := by
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  intro r
  induction r with
  | zero =>
    intro F _ hr0
    simp only [Nat.cast_zero, zero_mul]
    exact snapperSheaf_eq_zero_of_genericRank_zero k hv hm hdim F hr0 Ls
  | succ r' ih =>
    intro F _ hr
    have hntF : Nontrivial (F.presheaf.stalk (genericPoint X)) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have h0 : genericRank F = 0 := by
        rw [genericRank_def]
        exact Module.finrank_zero_of_subsingleton
      omega
    have hntO : Nontrivial ((𝟙_ X.Modules).presheaf.stalk (genericPoint X)) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have h0 : genericRank (𝟙_ X.Modules) = 0 := by
        rw [genericRank_def]
        exact Module.finrank_zero_of_subsingleton
      rw [genericRank_unit] at h0
      omega
    obtain ⟨L, φ₁, φ₂, U, hηU, s, hs₁, hs₂⟩ :=
      exists_hom_common_invertibleSheaf_nonzero_germ_of_isProjectiveOver (R := k) F (𝟙_ X.Modules)
        hntF hntO
    have _ : Mono φ₁ := mono_of_invertible_nonzero_germ L F φ₁ U hηU s hs₁
    have _ : Mono φ₂ := mono_of_invertible_nonzero_germ L (𝟙_ X.Modules) φ₂ U hηU s hs₂
    have _ : L.obj.IsCoherent := isCoherent_of_invertible L
    have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
    have _ : (cokernel φ₁).IsCoherent := Scheme.Modules.instIsCoherentCokernel φ₁
    have _ : (cokernel φ₂).IsCoherent := Scheme.Modules.instIsCoherentCokernel φ₂
    have hS₁ := shortExact_mono_cokernel φ₁
    have hS₂ := shortExact_mono_cokernel φ₂
    have hrankL : genericRank L.obj = 1 := by
      rw [← genericRank_congr_iso (ρ_ L.obj), genericRank_tensor_invertible L (𝟙_ X.Modules),
        genericRank_unit]
    have hadd_r1 := genericRank_add_of_shortExact hS₁
    have hadd_r2 := genericRank_add_of_shortExact hS₂
    change genericRank F = genericRank L.obj + genericRank (cokernel φ₁) at hadd_r1
    change genericRank (𝟙_ X.Modules) = genericRank L.obj + genericRank (cokernel φ₂) at hadd_r2
    rw [genericRank_unit] at hadd_r2
    have hrc2 : genericRank (cokernel φ₂) = 0 := by omega
    have hrc1 : genericRank (cokernel φ₁) = r' := by omega
    have hsnap_c2 : snapperSheaf k m n (cokernel φ₂) Ls = 0 :=
      snapperSheaf_eq_zero_of_genericRank_zero k hv hm hdim (cokernel φ₂) hrc2 Ls
    have hsnap_c1 : snapperSheaf k m n (cokernel φ₁) Ls =
        (r' : ℤ) * snapperSheaf k m n (𝟙_ X.Modules) Ls :=
      ih (cokernel φ₁) hrc1
    have hadd_s2 := snapperSheaf_eq_add_of_shortExact k hm n hS₂ Ls
    have hadd_s1 := snapperSheaf_eq_add_of_shortExact k hm n hS₁ Ls
    change snapperSheaf k m n (𝟙_ X.Modules) Ls =
      snapperSheaf k m n L.obj Ls + snapperSheaf k m n (cokernel φ₂) Ls at hadd_s2
    change snapperSheaf k m n F Ls =
      snapperSheaf k m n L.obj Ls + snapperSheaf k m n (cokernel φ₁) Ls at hadd_s1
    rw [hsnap_c2, add_zero] at hadd_s2
    rw [hadd_s1, ← hadd_s2, hsnap_c1]
    push_cast
    ring

private lemma rankStmt_of_vanishStmt (k : Type u) [Field k] (n : ℕ)
    (hv : VanishStmt k n) : RankStmt k n := by
  intro X _ _ _ m hm hdim F _ Ls
  have _ : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have _ : IsLocallyNoetherian X := inferInstance
  obtain ⟨Y, _, _, hYproj, g, _, hgOver, U₀, hU₀ne, hgU₀_iso⟩ :=
    exists_projective_birational_of_isProper_isIntegral k (X := X)
  have _ : IsNoetherian Y := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have _ : IsLocallyNoetherian Y := inferInstance
  have hYdim : Y.varietyDim k = n := by
    have _ : Nonempty U₀ := hU₀ne.to_subtype
    have hpre_ne : (g ⁻¹ᵁ U₀ : Set Y).Nonempty := by
      obtain ⟨x, hx⟩ := hU₀ne
      exact ⟨((inv (g ∣_ U₀)) ⟨x, hx⟩).1, ((inv (g ∣_ U₀)) ⟨x, hx⟩).2⟩
    have _ : Nonempty (g ⁻¹ᵁ U₀) := hpre_ne.to_subtype
    let _ : U₀.toScheme.Over (Spec (.of k)) := ⟨U₀.ι ≫ (X ↘ Spec (.of k))⟩
    let _ : (g ⁻¹ᵁ U₀).toScheme.Over (Spec (.of k)) := ⟨(g ⁻¹ᵁ U₀).ι ≫ (Y ↘ Spec (.of k))⟩
    have _ : U₀.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
    have _ : (g ⁻¹ᵁ U₀).ι.IsOver (Spec (.of k)) := ⟨rfl⟩
    have _ : (g ∣_ U₀).IsOver (Spec (.of k)) := ⟨by
      change ((g ∣_ U₀) ≫ U₀.ι) ≫ (X ↘ Spec (.of k)) = (g ⁻¹ᵁ U₀).ι ≫ (Y ↘ Spec (.of k))
      rw [morphismRestrict_ι, Category.assoc,
        HomIsOver.comp_over (f := g) (S := Spec (.of k))]⟩
    have _ : IsIntegral U₀.toScheme := isIntegral_of_isOpenImmersion U₀.ι
    have _ : IsIntegral (g ⁻¹ᵁ U₀).toScheme := isIntegral_of_isOpenImmersion (g ⁻¹ᵁ U₀).ι
    have h1 := Scheme.varietyDim_eq_of_isOpenImmersion k (g ⁻¹ᵁ U₀).ι
    have h2 := Scheme.varietyDim_eq_of_iso k (asIso (g ∣_ U₀))
    have h3 := Scheme.varietyDim_eq_of_isOpenImmersion k U₀.ι
    rw [← h1, h2, h3, hdim]
  have hYdim_le : topologicalKrullDim Y ≤ (m : WithBot ℕ∞) := by
    have hEq : topologicalKrullDim Y = topologicalKrullDim X := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim k, Scheme.topologicalKrullDim_eq_varietyDim k,
        hYdim, hdim]
    rw [hEq]
    exact hm
  let C : Closeds X := ⟨(U₀ : Set X)ᶜ, U₀.isOpen.isClosed_compl⟩
  have hC_ne : (C : Set X) ≠ Set.univ := fun heq ↦ by
    obtain ⟨x, hx⟩ := hU₀ne
    have : x ∈ (C : Set X) := by rw [heq]; trivial
    exact this hx
  have hX_fin : topologicalKrullDim X ≠ ⊤ := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    exact fun h ↦ ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
  have hC_lt : topologicalKrullDim (C : Set X) < (n : WithBot ℕ∞) := by
    have hlt := C.isClosed.topologicalKrullDim_lt hC_ne hX_fin
    rwa [Scheme.topologicalKrullDim_eq_varietyDim k, hdim] at hlt
  have hpull_eq : ∀ (M : X.Modules) [M.IsCoherent],
      snapperSheaf k m n M Ls =
        snapperSheaf k m n ((Scheme.Modules.pullback g).obj M)
          (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j)) := by
    intro M _
    have _ : ((Scheme.Modules.pullback g).obj M).IsCoherent :=
      Scheme.Modules.instIsCoherentPullbackObj g M
    rw [snapperSheaf_pullback_eq_sum_higherDirectImage k g hYdim_le hm n _ Ls]
    have hzero_pos : ∀ q ∈ Finset.range (m + 1), q ≠ 0 →
        (-1 : ℤ) ^ q * snapperSheaf k m n
          ((g.higherDirectImage q).obj ((Scheme.Modules.pullback g).obj M)) Ls = 0 := by
      intro q _ hq
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
      have _ :
          ((g.higherDirectImage (q' + 1)).obj ((Scheme.Modules.pullback g).obj M)).IsCoherent :=
        isCoherent_higherDirectImage_of_isProper g _ (q' + 1)
      have _ : IsAffineHom (g ∣_ U₀) := inferInstance
      have hz_res : IsZero
          (((g.higherDirectImage (q' + 1)).obj ((Scheme.Modules.pullback g).obj M)).restrict
            U₀.ι) := by
        have hz := (g ∣_ U₀).isZero_higherDirectImage_succ_of_isAffineHom
          (((Scheme.Modules.pullback g).obj M).restrict (g ⁻¹ᵁ U₀).ι) q'
        exact IsZero.of_iso hz ((g.higherDirectImageRestrictIso U₀ (q' + 1)).app _)
      have hvan := hv m hm C hC_lt _ (isSupportedOn_of_isZero_restrict U₀ _ hz_res) Ls
      rw [hvan, mul_zero]
    rw [Finset.sum_eq_single 0 hzero_pos (by simp), pow_zero, one_mul,
      snapperSheaf_congr_iso k m n ((g.higherDirectImageZeroIso).app _) Ls]
    let η := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M
    have _ : ((Scheme.Modules.pushforward g).obj
        ((Scheme.Modules.pullback g).obj M)).IsCoherent := by
      have h0 : ((g.higherDirectImage 0).obj ((Scheme.Modules.pullback g).obj M)).IsCoherent :=
        isCoherent_higherDirectImage_of_isProper g _ 0
      exact Scheme.Modules.IsCoherent.of_iso ((g.higherDirectImageZeroIso).app _) (hM := h0)
    have _ : ((𝟭 X.Modules).obj M).IsCoherent := ‹_›
    have _ : ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pushforward g).obj M).IsCoherent := ‹_›
    have _ : (kernel η).IsCoherent := Scheme.Modules.instIsCoherentKernel η
    have _ : (cokernel η).IsCoherent := Scheme.Modules.instIsCoherentCokernel η
    have _ : (Abelian.image η).IsCoherent := isCoherent_image η
    obtain ⟨hK_supp, hQ_supp⟩ := isSupportedOn_kernel_cokernel_unit_of_isIso_restrict g U₀ M
    have hK_zero : snapperSheaf k m n (kernel η) Ls = 0 := hv m hm C hC_lt _ hK_supp Ls
    have hQ_zero : snapperSheaf k m n (cokernel η) Ls = 0 := hv m hm C hC_lt _ hQ_supp Ls
    have h1 := snapperSheaf_eq_add_of_shortExact k hm n (shortExact_kernel_factorThruImage η) Ls
    have h2 := snapperSheaf_eq_add_of_shortExact k hm n (shortExact_image_cokernel η) Ls
    change snapperSheaf k m n M Ls =
      snapperSheaf k m n (kernel η) Ls + snapperSheaf k m n (Abelian.image η) Ls at h1
    change snapperSheaf k m n ((Scheme.Modules.pushforward g).obj
        ((Scheme.Modules.pullback g).obj M)) Ls =
      snapperSheaf k m n (Abelian.image η) Ls + snapperSheaf k m n (cokernel η) Ls at h2
    rw [h1, h2, hK_zero, hQ_zero, zero_add, add_zero]
  have _ : (𝟙_ X.Modules).IsCoherent := inferInstance
  have _ : ((Scheme.Modules.pullback g).obj F).IsCoherent :=
    Scheme.Modules.instIsCoherentPullbackObj g F
  rw [hpull_eq F, hpull_eq (𝟙_ X.Modules),
    snapperSheaf_congr_iso k m n (Scheme.Modules.pullbackObjUnitIso g) _]
  have hproj := rankStmt_of_isProjectiveOver k hv m hYdim_le hYdim
    (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j))
    (genericRank ((Scheme.Modules.pullback g).obj F))
    ((Scheme.Modules.pullback g).obj F) rfl
  rw [hproj, genericRank_pullback_eq_of_isIso_restrict g U₀ hU₀ne hgU₀_iso F]

private lemma vanish_and_rank (k : Type u) [Field k] :
    ∀ n : ℕ, VanishStmt k n ∧ RankStmt k n := by
  intro n
  induction n with
  | zero => exact ⟨vanishStmt_zero k, rankStmt_zero k⟩
  | succ n ih =>
    obtain ⟨hvn, hrn⟩ := ih
    have hv : VanishStmt k (n + 1) := vanishStmt_succ k n hvn hrn
    exact ⟨hv, rankStmt_of_vanishStmt k (n + 1) hv⟩

end MutualInduction

/-! ### Section 5 — Main Snapper–Kleiman Vanishing and Projection Theorems -/

section PublicTheorems

/-- On any proper `k`-scheme `X` with `topologicalKrullDim X ≤ m`, `snapperSheaf k m n F Ls = 0`
whenever `F` is coherent and supported on a closed subset `Z` with `topologicalKrullDim Z < n`. -/
theorem snapperSheaf_eq_zero_of_isSupportedOn (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {m n : ℕ} (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞))
    (Z : Closeds X) (hZ : topologicalKrullDim (Z : Set X) < (n : WithBot ℕ∞))
    (F : X.Modules) [F.IsCoherent] (hF : IsSupportedOn F Z)
    (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n F Ls = 0 :=
  (vanish_and_rank k n).1 m hm Z hZ F hF Ls

/-- On any integral proper `k`-scheme `X` of dimension `n` with `topologicalKrullDim X ≤ m`,
`snapperSheaf k m n F Ls = (genericRank F : ℤ) * snapperSheaf k m n (𝟙_ X.Modules) Ls` for every
coherent sheaf `F`. -/
theorem snapperSheaf_eq_genericRank_mul (k : Type u) [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    {m n : ℕ} (hm : topologicalKrullDim X ≤ (m : WithBot ℕ∞)) (hdim : X.varietyDim k = n)
    (F : X.Modules) [F.IsCoherent] (Ls : Fin n → InvertibleSheaf X) :
    snapperSheaf k m n F Ls =
      (genericRank F : ℤ) * snapperSheaf k m n (𝟙_ X.Modules) Ls :=
  (vanish_and_rank k n).2 m hm hdim F Ls

/-- If `W` is an integral proper `k`-variety with `W.varietyDim k < d`, then the `d`-fold
Snapper–Kleiman intersection number vanishes identically on `W`. -/
theorem snapperIntersection_eq_zero_of_varietyDim_lt (k : Type u) [Field k] {W : Scheme.{u}}
    [Scheme.Over W (Spec (.of k))] [IsIntegral W] [IsProper (W ↘ Spec (.of k))]
    {d : ℕ} (hdim : W.varietyDim k < d) (Ls : Fin d → InvertibleSheaf W) :
    snapperIntersection k d Ls = 0 := by
  have _ : IsNoetherian W := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : (𝟙_ W.Modules).IsCoherent := inferInstance
  have hle : topologicalKrullDim W ≤ (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    exact_mod_cast hdim.le
  have htop_lt : topologicalKrullDim ((⊤ : Closeds W) : Set W) < (d : WithBot ℕ∞) := by
    refine lt_of_le_of_lt (topologicalKrullDim_subspace_le W _) ?_
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    exact_mod_cast hdim
  rw [← snapperSheaf_unit_eq_snapperIntersection]
  exact snapperSheaf_eq_zero_of_isSupportedOn k hle ⊤ htop_lt (𝟙_ W.Modules)
    (isSupportedOn_top _) Ls

private lemma isProper_of_isOver (k : Type u) [Field k] {W V : Scheme.{u}}
    [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] : IsProper g := by
  have _ : IsSeparated (V ↘ Spec (.of k)) := inferInstance
  have hg : g ≫ (V ↘ Spec (.of k)) = W ↘ Spec (.of k) :=
    HomIsOver.comp_over (f := g) (S := Spec (.of k))
  have _ : IsProper (g ≫ (V ↘ Spec (.of k))) := by rw [hg]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsProper) (W' := @IsSeparated) g
    (V ↘ Spec (.of k)) ‹_› ‹_›

private lemma snapperIntersection_pullback_eq_sum_higherDirectImage (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] {d : ℕ}
    (hW : W.varietyDim k ≤ d) (hV : V.varietyDim k ≤ d)
    (Ls : Fin d → InvertibleSheaf V) :
    snapperIntersection k d (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j)) =
      ∑ q ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ q * snapperSheaf k d d ((g.higherDirectImage q).obj (𝟙_ W.Modules)) Ls := by
  have _ : IsNoetherian W := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : IsNoetherian V := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of k))
  have _ : (𝟙_ W.Modules).IsCoherent := inferInstance
  have _ : IsProper g := isProper_of_isOver k g
  have hWle : topologicalKrullDim W ≤ (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]; exact_mod_cast hW
  have hVle : topologicalKrullDim V ≤ (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]; exact_mod_cast hV
  rw [← snapperSheaf_unit_eq_snapperIntersection,
    snapperSheaf_pullback_eq_sum_higherDirectImage k g hWle hVle d (𝟙_ W.Modules) Ls]

/-- If `g : W ⟶ V` is a `k`-morphism between integral proper `k`-varieties with
`W.varietyDim k ≤ d` and `V.varietyDim k < d`, then the `d`-fold Snapper–Kleiman intersection of
pulled-back invertible sheaves vanishes. -/
theorem snapperIntersection_pullback_eq_zero_of_target_varietyDim_lt (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] {d : ℕ}
    (hW : W.varietyDim k ≤ d) (hV : V.varietyDim k < d)
    (Ls : Fin d → InvertibleSheaf V) :
    snapperIntersection k d (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j)) = 0 := by
  have _ : IsNoetherian W := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : IsNoetherian V := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of k))
  have _ : (𝟙_ W.Modules).IsCoherent := inferInstance
  have _ : IsProper g := isProper_of_isOver k g
  have hVle : topologicalKrullDim V ≤ (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]; exact_mod_cast hV.le
  have htop_lt : topologicalKrullDim ((⊤ : Closeds V) : Set V) < (d : WithBot ℕ∞) := by
    refine lt_of_le_of_lt (topologicalKrullDim_subspace_le V _) ?_
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    exact_mod_cast hV
  rw [snapperIntersection_pullback_eq_sum_higherDirectImage k g hW hV.le Ls]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have _ : ((g.higherDirectImage q).obj (𝟙_ W.Modules)).IsCoherent :=
    isCoherent_higherDirectImage_of_isProper g (𝟙_ W.Modules) q
  rw [snapperSheaf_eq_zero_of_isSupportedOn k hVle ⊤ htop_lt _ (isSupportedOn_top _) Ls, mul_zero]

/-- If `g : W ⟶ V` is a non-dominant `k`-morphism between integral proper `k`-varieties with
`W.varietyDim k ≤ d` and `V.varietyDim k = d`, then the `d`-fold Snapper–Kleiman intersection of
pulled-back invertible sheaves vanishes. -/
theorem snapperIntersection_pullback_eq_zero_of_not_dominant (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] (hnd : ¬ IsDominant g) {d : ℕ}
    (hW : W.varietyDim k ≤ d) (hV : V.varietyDim k = d)
    (Ls : Fin d → InvertibleSheaf V) :
    snapperIntersection k d (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j)) = 0 := by
  have _ : IsNoetherian W := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : IsNoetherian V := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of k))
  have _ : (𝟙_ W.Modules).IsCoherent := inferInstance
  have _ : IsProper g := isProper_of_isOver k g
  have hVle : topologicalKrullDim V ≤ (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]; exact_mod_cast hV.le
  let C : Closeds V := ⟨closure (Set.range g), isClosed_closure⟩
  have hC_ne : (C : Set V) ≠ Set.univ := fun heq ↦ hnd ⟨dense_iff_closure_eq.mpr heq⟩
  have hV_fin : topologicalKrullDim V ≠ ⊤ := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    exact fun h ↦ ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
  have hC_lt : topologicalKrullDim (C : Set V) < (d : WithBot ℕ∞) := by
    have hlt := C.isClosed.topologicalKrullDim_lt hC_ne hV_fin
    rwa [Scheme.topologicalKrullDim_eq_varietyDim k, hV] at hlt
  let U : V.Opens := ⟨(C : Set V)ᶜ, C.isClosed.isOpen_compl⟩
  have hpre_emp : IsEmpty (g ⁻¹ᵁ U).toScheme := ⟨fun w ↦ w.2 (subset_closure ⟨w.1, rfl⟩)⟩
  rw [snapperIntersection_pullback_eq_sum_higherDirectImage k g hW hV.le Ls]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have _ : ((g.higherDirectImage q).obj (𝟙_ W.Modules)).IsCoherent :=
    isCoherent_higherDirectImage_of_isProper g (𝟙_ W.Modules) q
  have hres0 : IsZero (((g.higherDirectImage q).obj (𝟙_ W.Modules)).restrict U.ι) := by
    have hM0 : IsZero ((𝟙_ W.Modules).restrict (g ⁻¹ᵁ U).ι) :=
      isZero_of_forall_subsingleton_stalk _ fun w ↦ hpre_emp.elim w
    have hF0 : IsZero (((g ∣_ U).higherDirectImage q).obj ((𝟙_ W.Modules).restrict (g ⁻¹ᵁ U).ι)) :=
      ((g ∣_ U).higherDirectImage q).map_isZero hM0
    exact IsZero.of_iso hF0 ((g.higherDirectImageRestrictIso U q).app (𝟙_ W.Modules))
  have hsupp : IsSupportedOn ((g.higherDirectImage q).obj (𝟙_ W.Modules)) C := by
    have hCeq : (⟨(U : Set V)ᶜ, U.isOpen.isClosed_compl⟩ : Closeds V) = C := by
      ext x; simp [U]
    rw [← hCeq]
    exact isSupportedOn_of_isZero_restrict U _ hres0
  rw [snapperSheaf_eq_zero_of_isSupportedOn k hVle C hC_lt _ hsupp Ls, mul_zero]

/-- **Snapper–Kleiman Projection Formula (under standard Lean axioms)**: for any dominant
`k`-morphism `g : W ⟶ V`
between integral proper `k`-varieties of equal dimension `d`, pulling back `d` invertible sheaves
scales their Snapper–Kleiman top intersection number by `deg(g) = [k(W) : g^* k(V)]`. -/
theorem snapperIntersection_pullback_eq_degree_mul (k : Type u) [Field k]
    {W V : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over V (Spec (.of k))]
    [IsIntegral W] [IsIntegral V]
    [IsProper (W ↘ Spec (.of k))] [IsProper (V ↘ Spec (.of k))]
    (g : W ⟶ V) [g.IsOver (Spec (.of k))] [IsDominant g] {d : ℕ}
    (hW : W.varietyDim k = d) (hV : V.varietyDim k = d)
    (Ls : Fin d → InvertibleSheaf V) :
    snapperIntersection k d (fun j ↦ (InvertibleSheaf.pullback g).obj (Ls j)) =
      (SchemeWeilDivisor.functionFieldDegree g : ℤ) * snapperIntersection k d Ls := by
  have _ : IsProper g := isProper_of_isOver k g
  have _ : IsNoetherian W := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (W ↘ Spec (.of k))
  have _ : IsNoetherian V := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (V ↘ Spec (.of k))
  have _ : (𝟙_ W.Modules).IsCoherent := inferInstance
  have hVle : topologicalKrullDim V ≤ (d : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]; exact_mod_cast hV.le
  obtain ⟨U₀, hηU₀, hfin₀⟩ :=
    exists_open_isFinite_restrict_of_equal_dim k g (hW.trans hV.symm)
  let C : Closeds V := ⟨(U₀ : Set V)ᶜ, U₀.isOpen.isClosed_compl⟩
  have hC_ne : (C : Set V) ≠ Set.univ := fun heq ↦ by
    have : genericPoint V ∈ (C : Set V) := by rw [heq]; trivial
    exact this hηU₀
  have hV_fin : topologicalKrullDim V ≠ ⊤ := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim k]
    exact fun h ↦ ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)
  have hC_lt : topologicalKrullDim (C : Set V) < (d : WithBot ℕ∞) := by
    have hlt := C.isClosed.topologicalKrullDim_lt hC_ne hV_fin
    rwa [Scheme.topologicalKrullDim_eq_varietyDim k, hV] at hlt
  rw [snapperIntersection_pullback_eq_sum_higherDirectImage k g hW.le hV.le Ls]
  have hzero_pos : ∀ q ∈ Finset.range (d + 1), q ≠ 0 →
      (-1 : ℤ) ^ q * snapperSheaf k d d ((g.higherDirectImage q).obj (𝟙_ W.Modules)) Ls = 0 := by
    intro q _ hq
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
    have _ : ((g.higherDirectImage (q' + 1)).obj (𝟙_ W.Modules)).IsCoherent :=
      isCoherent_higherDirectImage_of_isProper g (𝟙_ W.Modules) (q' + 1)
    have _ : IsAffineHom (g ∣_ U₀) := inferInstance
    have hz_res : IsZero (((g.higherDirectImage (q' + 1)).obj (𝟙_ W.Modules)).restrict U₀.ι) := by
      have hz := (g ∣_ U₀).isZero_higherDirectImage_succ_of_isAffineHom
        ((𝟙_ W.Modules).restrict (g ⁻¹ᵁ U₀).ι) q'
      exact IsZero.of_iso hz ((g.higherDirectImageRestrictIso U₀ (q' + 1)).app (𝟙_ W.Modules))
    rw [snapperSheaf_eq_zero_of_isSupportedOn k hVle C hC_lt _
      (isSupportedOn_of_isZero_restrict U₀ _ hz_res) Ls, mul_zero]
  rw [Finset.sum_eq_single 0 hzero_pos (by simp), pow_zero, one_mul,
    snapperSheaf_congr_iso k d d ((g.higherDirectImageZeroIso).app (𝟙_ W.Modules)) Ls]
  have _ : ((Scheme.Modules.pushforward g).obj (𝟙_ W.Modules)).IsCoherent := by
    have h0 : ((g.higherDirectImage 0).obj (𝟙_ W.Modules)).IsCoherent :=
      isCoherent_higherDirectImage_of_isProper g (𝟙_ W.Modules) 0
    exact Scheme.Modules.IsCoherent.of_iso ((g.higherDirectImageZeroIso).app _) (hM := h0)
  rw [snapperSheaf_eq_genericRank_mul k hVle hV ((Scheme.Modules.pushforward g).obj (𝟙_ W.Modules))
      Ls,
    snapperSheaf_unit_eq_snapperIntersection,
    genericRank_pushforward_unit_eq_functionFieldDegree k g (hW.trans hV.symm)]

end PublicTheorems

end AlgebraicGeometry
