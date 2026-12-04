/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.RingTheory.FormalGlueing.Subalgebra
public import TauCeti.RingTheory.FormalGlueing.Torsion

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Data.Nat.Prime.Int
import PaperLib.RingTheory.Flat.FormalGlueing.ExtDescent
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.Algebra.Module.LocalizedModule.Pullback
import TauCeti.RingTheory.FormalGlueing.Cokernel
import TauCeti.RingTheory.FormalGlueing.Injectivity
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Multi-Generator Formal Reconstruction of Modules and Algebraization

Let $R \to S$ be a flat homomorphism of commutative rings, let $G \subseteq R$ be a finite subset
generating $I = (G)$, and suppose $R / I \to S / I S$ is bijective (Stacks Project, Tags 05ER,
05EU), with neither Noetherianity nor faithful flatness assumed.

1. **Compatible-pairs localization and torsion cokernel**: for finite-cover compatible-pairs data
   $(M_{\mathrm{open}}, N, P, f, g)$ across $(R \to S, G)$, the projection $\pi_1 : K \to
   M_{\mathrm{open}}$ becomes bijective on every $D(r)$ ($r \in G$) and $\tilde{\pi}_2 : S
   \otimes_R K \to N$ is globally injective with $(G)S$-power torsion cokernel $Q$.
2. **Multi-generator module reconstruction (Tag 05ER)**: $\mathrm{Ext}^1$ short-exact descent
   upgrades $K = M_{\mathrm{open}} \times_P N$ to an $R$-module $E_0$ with $S \otimes_R E_0
   \simeq N$ and compatible $R[1/r]$-linear isomorphisms $(E_0)_r \simeq (M_{\mathrm{open}})_r$
   for all $r \in G$.
3. **Formal-glueing algebraization (Tag 05EU)**: for any (not necessarily commutative) $S$-algebra
   $B$, local unit and multiplication closure at each $g \in G$ promote any `IsBaseChange`
   $R$-submodule $P_0 \subseteq B$ to a bundled $R$-subalgebra
   (`PaperLib.Submodule.formalGlueingSubalgebra`) with $S \otimes_R P_0 \simeq B$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Submodule.formalGlueingSubalgebra`: bundled `R`-subalgebra structure on an
  `IsBaseChange` `R`-submodule `P₀ ⊆ B` closed under `1` and multiplication after inverting each
  `g ∈ G`.
* `PaperLib.Submodule.formalGlueingSubalgebraBaseChangeAlgEquiv`: canonical `S`-algebra
  isomorphism `S ⊗[R] P₀.formalGlueingSubalgebra ≃ₐ[S] B`.

## Main results

* `PaperLib.LinearMap.bijective_localizedModule_map_powers_algebraMap_iff`,
  `PaperLib.LinearMap.bijective_localizedModule_map_fst_ker_coprod`,
  `PaperLib.LinearMap.bijective_localizedModule_map_liftBaseChange_snd_ker_coprod`,
  `PaperLib.LinearMap.primaryComponent_coker_liftBaseChange_snd_ker_coprod_eq_top`,
  `PaperLib.LinearMap.isBaseChange_coker_liftBaseChange_snd_ker_coprod`: localized bijectivity and
  torsion cokernel properties of finite-cover compatible-pairs submodules.
* `PaperLib.FormalGlueing.exists_formalGlueing_module_reconstruction`: Stacks Project Tag 05ER
  multi-generator module reconstruction across `(R → S, G)`.
* `PaperLib.Submodule.formalGlueingSubalgebra_def`,
  `PaperLib.Submodule.mem_formalGlueingSubalgebra`,
  `PaperLib.Submodule.toSubmodule_formalGlueingSubalgebra`,
  `PaperLib.Submodule.isBaseChange_formalGlueingSubalgebra_val`,
  `PaperLib.Submodule.formalGlueingSubalgebraBaseChangeAlgEquiv_def`,
  `PaperLib.Submodule.formalGlueingSubalgebraBaseChangeAlgEquiv_tmul`,
  `PaperLib.Submodule.formalGlueingSubalgebraBaseChangeAlgEquiv_symm_coe`: Stacks Project Tag 05EU
  subalgebra promotion API and base-change algebra equivalence.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  doi:10.1017/cbo9781139171762.
* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France **131** (2003),
  553--585, doi:10.24033/bsmf.2455.
* The Stacks Project Authors, *The Stacks Project*, Tags 05ER and 05EU.

## Tags

formal glueing, flat base change, module reconstruction, subalgebra descent, primary torsion
-/

public section
noncomputable section

open Function TensorProduct

namespace PaperLib

/-! ### Section 1: Multi-generator formal reconstruction of modules and algebraization -/

namespace LinearMap

section MultiGeneratorCompatiblePairs
section ScalarLocalizationEquiv
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private lemma mk_eq_mk'_restrictScalars_powers {r : R}
    {M : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (m : M) (t : Submonoid.powers (algebraMap R S r)) (k : ℕ)
    (hk : algebraMap R S r ^ k = (t : S)) :
    let _ := IsLocalizedModule.restrictScalars_powers r
      (LocalizedModule.mkLinearMap (.powers (algebraMap R S r)) M)
    LocalizedModule.mk m t =
      IsLocalizedModule.mk'
        ((LocalizedModule.mkLinearMap (.powers (algebraMap R S r)) M).restrictScalars R)
        m ⟨r ^ k, (Submonoid.mem_powers_iff _ r).mpr ⟨k, rfl⟩⟩ := by
  intro _
  let tr : Submonoid.powers r := ⟨r ^ k, (Submonoid.mem_powers_iff _ r).mpr ⟨k, rfl⟩⟩
  symm; rw [IsLocalizedModule.mk'_eq_iff, Submonoid.smul_def, show (tr : R) = r ^ k from rfl,
    ← algebraMap_smul S, map_pow, hk, ← Submonoid.smul_def, Submonoid.smul_def,
    LocalizedModule.smul'_mk, ← Submonoid.smul_def, LocalizedModule.mk_cancel]; rfl

private lemma isLocalizedModule_lTensor_mkLinearMap (r : R)
    (M : Type*) [AddCommGroup M] [Module R M] :
    IsLocalizedModule (.powers r) ((LocalizedModule.mkLinearMap (.powers r) M).lTensor S) := by
  let cM := TensorProduct.comm R S M
  let gM := AlgebraTensorModule.rTensor R S (LocalizedModule.mkLinearMap (.powers r) M)
  let cLocM := TensorProduct.comm R (LocalizedModule (.powers r) M) S
  rw [show (LocalizedModule.mkLinearMap (.powers r) M).lTensor S =
      cLocM.toLinearMap ∘ₗ gM ∘ₗ cM.toLinearMap by ext s m; simp [cM, cLocM, gM]]
  exact (IsLocalizedModule.comp_iff_of_bijective_left (.powers r)
    cLocM.toLinearMap cLocM.bijective).mpr
    ((IsLocalizedModule.comp_iff_of_bijective_right (.powers r) cM.toLinearMap cM.bijective).mpr
      inferInstance)

/-- Localizing an `S`-linear map `φ : M →ₗ[S] N` at `Submonoid.powers (algebraMap R S r)` is
bijective iff localizing `φ.restrictScalars R` at `Submonoid.powers r` is bijective. -/
theorem bijective_localizedModule_map_powers_algebraMap_iff {r : R}
    {M N : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] (φ : M →ₗ[S] N) :
    Bijective (LocalizedModule.map (.powers (algebraMap R S r)) φ) ↔
      Bijective (LocalizedModule.map (.powers r) (φ.restrictScalars R)) := by
  have hm := IsLocalizedModule.restrictScalars_powers r
    (LocalizedModule.mkLinearMap (.powers (algebraMap R S r)) M)
  have hn := IsLocalizedModule.restrictScalars_powers r
    (LocalizedModule.mkLinearMap (.powers (algebraMap R S r)) N)
  rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    ((LocalizedModule.mkLinearMap (.powers (algebraMap R S r)) M).restrictScalars R)
    ((LocalizedModule.mkLinearMap (.powers (algebraMap R S r)) N).restrictScalars R)
    (S := .powers r) (l := φ.restrictScalars R)]
  suffices h : ⇑(IsLocalizedModule.map (.powers r)
      ((LocalizedModule.mkLinearMap (.powers (algebraMap R S r)) M).restrictScalars R)
      ((LocalizedModule.mkLinearMap (.powers (algebraMap R S r)) N).restrictScalars R)
      (φ.restrictScalars R)) = ⇑(LocalizedModule.map (.powers (algebraMap R S r)) φ) by rw [h]
  ext z; induction z using LocalizedModule.induction_on with | h m t =>
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (t : S) (algebraMap R S r)).mp t.2
  rw [LocalizedModule.map_mk, mk_eq_mk'_restrictScalars_powers m t k hk,
    IsLocalizedModule.map_mk', LinearMap.coe_restrictScalars,
    ← mk_eq_mk'_restrictScalars_powers (φ m) t k hk]

/-- If `g : N →ₗ[R] P` becomes bijective after inverting `r`, then so does the first projection
`π₁ : ker(f.coprod (-g)) →ₗ[R] M_open`. -/
theorem bijective_localizedModule_map_fst_ker_coprod {r : R}
    {M_open N P : Type*} [AddCommGroup M_open] [Module R M_open]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (f : M_open →ₗ[R] P) (g : N →ₗ[R] P) (hg_loc : Bijective (LocalizedModule.map (.powers r) g)) :
    Bijective (LocalizedModule.map (.powers r)
      ((LinearMap.fst R M_open N).domRestrict (LinearMap.ker (f.coprod (-g))))) := by
  let K := LinearMap.ker (f.coprod (-g))
  let π₁ : K →ₗ[R] M_open := (LinearMap.fst R M_open N).domRestrict K
  have hfst := LinearMap.isLocalizedModule_fst_ker_coprod f g (.powers r)
    (LocalizedModule.mkLinearMap (.powers r) M_open) (LocalizedModule.mkLinearMap (.powers r) N)
    (LocalizedModule.mkLinearMap (.powers r) P) hg_loc
  rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (LocalizedModule.mkLinearMap (.powers r) K) (LocalizedModule.mkLinearMap (.powers r) M_open)]
  have hcomp_loc : IsLocalizedModule (.powers r)
      (IsLocalizedModule.map (.powers r) (LocalizedModule.mkLinearMap (.powers r) K)
        (LocalizedModule.mkLinearMap (.powers r) M_open) π₁ ∘ₗ
        LocalizedModule.mkLinearMap (.powers r) K) := by rwa [IsLocalizedModule.map_comp]
  rw [← IsLocalizedModule.linearEquiv_of_isLocalizedModule_comp (.powers r)
    (LocalizedModule.mkLinearMap (.powers r) K)
    (IsLocalizedModule.map (.powers r) (LocalizedModule.mkLinearMap (.powers r) K)
      (LocalizedModule.mkLinearMap (.powers r) M_open) π₁)]
  exact LinearEquiv.bijective _

/-- If both `f.liftBaseChange S` and `g` become bijective after inverting `r`, then so does
`π₂.liftBaseChange S : S ⊗[R] K →ₗ[S] N`. -/
theorem bijective_localizedModule_map_liftBaseChange_snd_ker_coprod {r : R}
    {M_open N P : Type*} [AddCommGroup M_open] [Module R M_open]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    (f : M_open →ₗ[R] P) (g : N →ₗ[S] P)
    (hf_loc : Bijective (LocalizedModule.map (.powers (algebraMap R S r)) (f.liftBaseChange S)))
    (hg_loc : Bijective (LocalizedModule.map (.powers r) (g.restrictScalars R))) :
    Bijective (LocalizedModule.map (.powers (algebraMap R S r))
      (((LinearMap.snd R M_open N).domRestrict
        (LinearMap.ker (f.coprod (-g.restrictScalars R)))).liftBaseChange S)) := by
  let K := LinearMap.ker (f.coprod (-g.restrictScalars R))
  let π₁ : K →ₗ[R] M_open := (LinearMap.fst R M_open N).domRestrict K
  let π₂ : K →ₗ[R] N := (LinearMap.snd R M_open N).domRestrict K
  rw [bijective_localizedModule_map_powers_algebraMap_iff]
  have hf_loc_r :=
    (bijective_localizedModule_map_powers_algebraMap_iff (f.liftBaseChange S)).mp hf_loc
  have hπ₁_loc := bijective_localizedModule_map_fst_ker_coprod f (g.restrictScalars R) hg_loc
  have hcomm_K : f ∘ₗ π₁ = g.restrictScalars R ∘ₗ π₂ := by
    ext k
    have hk : f k.1.1 - g k.1.2 = 0 := by
      simpa [sub_eq_add_neg] using (show f k.1.1 + -(g k.1.2) = 0 from k.2)
    exact sub_eq_zero.mp hk
  have hcomm_R : g.restrictScalars R ∘ₗ (π₂.liftBaseChange S).restrictScalars R =
      (f.liftBaseChange S).restrictScalars R ∘ₗ (π₁.baseChange S).restrictScalars R :=
    congrArg (LinearMap.restrictScalars R) (LinearMap.liftBaseChange_comp_baseChange S hcomm_K).symm
  have hcomm_loc : LocalizedModule.map (.powers r) (g.restrictScalars R) ∘ₗ
      LocalizedModule.map (.powers r) ((π₂.liftBaseChange S).restrictScalars R) =
      LocalizedModule.map (.powers r) ((f.liftBaseChange S).restrictScalars R) ∘ₗ
      LocalizedModule.map (.powers r) ((π₁.baseChange S).restrictScalars R) := by
    ext x; induction x using LocalizedModule.induction_on with | h u t =>
    simp only [LinearMap.comp_apply, LocalizedModule.map_mk]
    exact congrArg (fun p ↦ LocalizedModule.mk p t) (LinearMap.congr_fun hcomm_R u)
  have hlK := isLocalizedModule_lTensor_mkLinearMap (S := S) r K
  have hlM := isLocalizedModule_lTensor_mkLinearMap (S := S) r M_open
  have hπ₁S_bij : Bijective (LocalizedModule.map (.powers r)
      ((π₁.baseChange S).restrictScalars R)) := by
    rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
      ((LocalizedModule.mkLinearMap (.powers r) K).lTensor S)
      ((LocalizedModule.mkLinearMap (.powers r) M_open).lTensor S)]
    have hmap_eq : IsLocalizedModule.map (.powers r)
        ((LocalizedModule.mkLinearMap (.powers r) K).lTensor S)
        ((LocalizedModule.mkLinearMap (.powers r) M_open).lTensor S)
        ((π₁.baseChange S).restrictScalars R) =
        ((LocalizedModule.map (.powers r) π₁).restrictScalars R).lTensor S := by
      apply IsLocalizedModule.linearMap_ext (.powers r)
        ((LocalizedModule.mkLinearMap (.powers r) K).lTensor S)
        ((LocalizedModule.mkLinearMap (.powers r) M_open).lTensor S)
      rw [IsLocalizedModule.map_comp]; exact TensorProduct.ext' fun s k ↦ by simp
    rw [hmap_eq]
    exact ((LinearEquiv.ofBijective ((LocalizedModule.map (.powers r) π₁).restrictScalars R)
      hπ₁_loc).lTensor S).bijective
  have hcomp_bij : Bijective (⇑(LocalizedModule.map (.powers r) (g.restrictScalars R)) ∘
      ⇑(LocalizedModule.map (.powers r) ((π₂.liftBaseChange S).restrictScalars R))) := by
    rw [← LinearMap.coe_comp, hcomm_loc, LinearMap.coe_comp]; exact hf_loc_r.comp hπ₁S_bij
  exact ⟨hcomp_bij.1.of_comp, fun y ↦
    (hcomp_bij.2 (LocalizedModule.map (.powers r) (g.restrictScalars R) y)).imp
      fun _ hx ↦ hg_loc.1 hx⟩

/-- The cokernel `N ⧸ range(π₂.liftBaseChange S)` of the compatible-pairs comparison map is
`(G)S`-power torsion (`primaryComponent = ⊤`). -/
theorem primaryComponent_coker_liftBaseChange_snd_ker_coprod_eq_top {G : Finset R}
    {M_open N P : Type*} [AddCommGroup M_open] [Module R M_open]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    (f : M_open →ₗ[R] P) (g : N →ₗ[S] P)
    (hf_loc : ∀ r ∈ G,
      Bijective (LocalizedModule.map (.powers (algebraMap R S r)) (f.liftBaseChange S)))
    (hg_loc : ∀ r ∈ G, Bijective (LocalizedModule.map (.powers r) (g.restrictScalars R))) :
    ((Ideal.span (G : Set R)).map (algebraMap R S)).primaryComponent
      (N ⧸ LinearMap.range
        (((LinearMap.snd R M_open N).domRestrict
          (LinearMap.ker (f.coprod (-g.restrictScalars R)))).liftBaseChange S)) = ⊤ := by
  classical
  let π₂ := (LinearMap.snd R M_open N).domRestrict (LinearMap.ker (f.coprod (-g.restrictScalars R)))
  rw [Ideal.map_span, ← Finset.coe_image,
    Ideal.primaryComponent_span_eq_top_iff_subsingleton_localized]
  intro s hs; obtain ⟨r, hrG, rfl⟩ := Finset.mem_image.mp hs
  exact ((π₂.liftBaseChange S).localizedMap_surjective_iff_subsingleton_localized_coker _).mp
    (bijective_localizedModule_map_liftBaseChange_snd_ker_coprod f g
      (hf_loc r hrG) (hg_loc r hrG)).2
end ScalarLocalizationEquiv

section FlatCokernel
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- For compatible-pairs data across `(R → S, G)`, the cokernel `Q = N ⧸ range(π₂.liftBaseChange S)`
is canonically the base change of its underlying `R`-module via scalar multiplication. -/
theorem isBaseChange_coker_liftBaseChange_snd_ker_coprod {G : Finset R}
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map))
    {M_open N P : Type*} [AddCommGroup M_open] [Module R M_open]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    (f : M_open →ₗ[R] P) (g : N →ₗ[S] P)
    (hf_loc : ∀ r ∈ G,
      Bijective (LocalizedModule.map (.powers (algebraMap R S r)) (f.liftBaseChange S)))
    (hg_loc : ∀ r ∈ G, Bijective (LocalizedModule.map (.powers r) (g.restrictScalars R))) :
    let Q := N ⧸ LinearMap.range
      (((LinearMap.snd R M_open N).domRestrict
        (LinearMap.ker (f.coprod (-g.restrictScalars R)))).liftBaseChange S)
    IsBaseChange S ((LinearMap.id : Q →ₗ[S] Q).restrictScalars R) :=
  LinearMap.isBaseChange_coker_of_localized_surjective _ G hG fun r hrG ↦
    (bijective_localizedModule_map_liftBaseChange_snd_ker_coprod f g
      (hf_loc r hrG) (hg_loc r hrG)).2
end FlatCokernel
end MultiGeneratorCompatiblePairs

end LinearMap

namespace FormalGlueing

section ModuleReconstruction
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- **Multi-generator formal reconstruction of modules (Stacks Project Tag 05ER).** Descending
`0 → S ⊗[R] K → N → Q → 0` via `Ext¹` produces an `R`-module `E₀`, a map `h : E₀ →ₗ[R] N` with
`IsBaseChange S h`, and compatible `Localization.Away r`-linear equivalences
`LocalizedModule (.powers r) E₀ ≃ₗ[Localization.Away r] LocalizedModule (.powers r) M_open` for all
`r ∈ G`, with no Noetherianity, faithful flatness, or module-finiteness hypotheses. -/
theorem exists_formalGlueing_module_reconstruction {G : Finset R}
    (hG : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map))
    {M_open N P : Type u} [AddCommGroup M_open] [Module R M_open]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    (f : M_open →ₗ[R] P) (g : N →ₗ[S] P) (hf_inj : Injective (f.liftBaseChange S))
    (hf_loc : ∀ r ∈ G,
      Bijective (LocalizedModule.map (.powers (algebraMap R S r)) (f.liftBaseChange S)))
    (hg_loc : ∀ r ∈ G, Bijective (LocalizedModule.map (.powers r) (g.restrictScalars R))) :
    ∃ (E₀ : Type u) (_ : AddCommGroup E₀) (_ : Module R E₀) (h : E₀ →ₗ[R] N),
      IsBaseChange S h ∧
        ∀ r ∈ G, ∃ α : LocalizedModule (.powers r) E₀ ≃ₗ[Localization.Away r]
            LocalizedModule (.powers r) M_open,
          LocalizedModule.map (.powers r) f ∘ₗ α.toLinearMap =
            LocalizedModule.map (.powers r) (g.restrictScalars R ∘ₗ h) := by
  let K := LinearMap.ker (f.coprod (-g.restrictScalars R))
  let π₁ : K →ₗ[R] M_open := (LinearMap.fst R M_open N).domRestrict K
  let π₂ : K →ₗ[R] N := (LinearMap.snd R M_open N).domRestrict K
  have hπ₁_loc := fun r hrG ↦
    LinearMap.bijective_localizedModule_map_fst_ker_coprod f (g.restrictScalars R) (hg_loc r hrG)
  have hπ₂_inj := LinearMap.injective_liftBaseChange_snd_ker_coprod_of_formalGlueing f g hf_inj G
    hG fun r hrG ↦ ((LinearMap.bijective_localizedModule_map_powers_algebraMap_iff g).mpr
      (hg_loc r hrG)).1
  have hπ₂_loc := fun r hrG ↦ LinearMap.bijective_localizedModule_map_liftBaseChange_snd_ker_coprod
    f g (hf_loc r hrG) (hg_loc r hrG)
  have hQ_prim :=
    LinearMap.primaryComponent_coker_liftBaseChange_snd_ker_coprod_eq_top f g hf_loc hg_loc
  obtain ⟨E₀, instAdd, instMod, i₀, p₀, h, hi₀_inj, _, hexact, hh_bc, hhi₀, _⟩ :=
    FormalGlueing.exists_shortExact_isBaseChange_of_primaryComponent_coker_eq_top
      (Submodule.fg_span G.finite_toSet) hG π₂ hπ₂_inj hQ_prim
  refine ⟨E₀, instAdd, instMod, h, hh_bc, fun r hrG ↦ ?_⟩
  have hQ_sub : Subsingleton
      (LocalizedModule (.powers r) (N ⧸ LinearMap.range (π₂.liftBaseChange S))) := by
    have hsurj_R := ((LinearMap.bijective_localizedModule_map_powers_algebraMap_iff
      (π₂.liftBaseChange S)).mp (hπ₂_loc r hrG)).2
    let eCoker : (N ⧸ LinearMap.range ((π₂.liftBaseChange S).restrictScalars R)) ≃ₗ[R]
        (N ⧸ LinearMap.range (π₂.liftBaseChange S)) := LinearEquiv.refl R _
    exact (IsLocalizedModule.mapEquiv (.powers r) (LocalizedModule.mkLinearMap (.powers r) _)
      (LocalizedModule.mkLinearMap (.powers r) _) (Localization (.powers r))
      eCoker).symm.subsingleton_congr.mp
      ((((π₂.liftBaseChange S).restrictScalars
        R).localizedMap_surjective_iff_subsingleton_localized_coker (.powers r)).mp hsurj_R)
  have hexact_loc := LocalizedModule.map_exact (.powers r) i₀ p₀ hexact
  let ei₀ : LocalizedModule (.powers r) K ≃ₗ[Localization.Away r] LocalizedModule (.powers r) E₀ :=
    LinearEquiv.ofBijective (LocalizedModule.map (.powers r) i₀)
      ⟨LocalizedModule.map_injective (.powers r) i₀ hi₀_inj,
        fun z ↦ (hexact_loc z).mp (Subsingleton.elim _ 0)⟩
  let eπ₁ := LinearEquiv.ofBijective (LocalizedModule.map (.powers r) π₁) (hπ₁_loc r hrG)
  refine ⟨ei₀.symm.trans eπ₁, ?_⟩
  have hcomm_K : f ∘ₗ π₁ = (g.restrictScalars R ∘ₗ h) ∘ₗ i₀ := by
    rw [LinearMap.comp_assoc, hhi₀]; ext k
    have hk : f k.1.1 - g k.1.2 = 0 := by
      simpa [sub_eq_add_neg] using (show f k.1.1 + -(g k.1.2) = 0 from k.2)
    exact sub_eq_zero.mp hk
  have hcomm_loc : ∀ x : LocalizedModule (.powers r) K,
      LocalizedModule.map (.powers r) f (eπ₁ x) =
        LocalizedModule.map (.powers r) (g.restrictScalars R ∘ₗ h) (ei₀ x) := fun x ↦ by
    induction x using LocalizedModule.induction_on with | h k t =>
    change LocalizedModule.map (.powers r) f (LocalizedModule.map (.powers r) π₁
        (LocalizedModule.mk k t)) =
      LocalizedModule.map (.powers r) (g.restrictScalars R ∘ₗ h)
        (LocalizedModule.map (.powers r) i₀ (LocalizedModule.mk k t))
    simp only [LocalizedModule.map_mk]
    exact congrArg (fun p ↦ LocalizedModule.mk p t) (LinearMap.congr_fun hcomm_K k)
  ext z; simpa using hcomm_loc (ei₀.symm z)
end ModuleReconstruction

end FormalGlueing

namespace Submodule

section Algebraization
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {G : Finset R}

section RingAlgebraization
variable {B : Type*} [Ring B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  (P₀ : Submodule R B) (hP₀ : IsBaseChange S P₀.subtype)
  (hI : Bijective (Ideal.quotientMap ((Ideal.span (G : Set R)).map (algebraMap R S))
    (algebraMap R S) Ideal.le_comap_map))
  (hone : ∀ g ∈ G, LocalizedModule.mkLinearMap (.powers g) B 1 ∈
    LinearMap.range (IsLocalizedModule.map (.powers g)
      (LocalizedModule.mkLinearMap (.powers g) P₀)
      (LocalizedModule.mkLinearMap (.powers g) B) P₀.subtype))
  (hmul : ∀ (x y : P₀) (g : R), g ∈ G →
    LocalizedModule.mkLinearMap (.powers g) B ((x : B) * y) ∈
      LinearMap.range (IsLocalizedModule.map (.powers g)
        (LocalizedModule.mkLinearMap (.powers g) P₀)
        (LocalizedModule.mkLinearMap (.powers g) B) P₀.subtype))

/-- **Bundled formal-glueing subalgebra (Stacks Project Tag 05EU).** Given a (not necessarily
commutative) `S`-algebra `B` and an `R`-submodule `P₀ : Submodule R B` with `IsBaseChange S
P₀.subtype` and local `1`- and `*`-closure at every `g ∈ G`, `P₀` forms an `R`-subalgebra of `B`. -/
def formalGlueingSubalgebra : Subalgebra R B :=
  P₀.toSubalgebra (P₀.one_mem_of_formalGlueing hP₀ hI hone)
    (P₀.mul_mem_of_formalGlueing hP₀ hI hmul)

/-- Definitional unfolding of `PaperLib.Submodule.formalGlueingSubalgebra` via
`Submodule.toSubalgebra`. -/
theorem formalGlueingSubalgebra_def :
    formalGlueingSubalgebra P₀ hP₀ hI hone hmul =
      P₀.toSubalgebra (P₀.one_mem_of_formalGlueing hP₀ hI hone)
        (P₀.mul_mem_of_formalGlueing hP₀ hI hmul) := by rw [formalGlueingSubalgebra]

/-- Membership in `PaperLib.Submodule.formalGlueingSubalgebra` agrees with membership in `P₀`. -/
@[simp, grind =]
theorem mem_formalGlueingSubalgebra {x : B} :
    x ∈ formalGlueingSubalgebra P₀ hP₀ hI hone hmul ↔ x ∈ P₀ := by
  rw [formalGlueingSubalgebra_def, Submodule.mem_toSubalgebra]

/-- The underlying `R`-submodule of `PaperLib.Submodule.formalGlueingSubalgebra` is `P₀`. -/
@[simp, grind =]
theorem toSubmodule_formalGlueingSubalgebra :
    Subalgebra.toSubmodule (formalGlueingSubalgebra P₀ hP₀ hI hone hmul) = P₀ := by
  rw [formalGlueingSubalgebra_def, Submodule.toSubalgebra_toSubmodule]

/-- The inclusion of `PaperLib.Submodule.formalGlueingSubalgebra` into `B` continues to exhibit
`B` as the flat base change `S ⊗[R] P₀.formalGlueingSubalgebra`. -/
theorem isBaseChange_formalGlueingSubalgebra_val :
    IsBaseChange S (formalGlueingSubalgebra P₀ hP₀ hI hone hmul).val.toLinearMap := by
  rwa [show (formalGlueingSubalgebra P₀ hP₀ hI hone hmul).val.toLinearMap = P₀.subtype from
    LinearMap.ext fun _ ↦ rfl]

/-- Scalar extension of `PaperLib.Submodule.formalGlueingSubalgebra` yields the canonical
`S`-algebra isomorphism `S ⊗[R] P₀.formalGlueingSubalgebra ≃ₐ[S] B` for any associative
`S`-algebra `B`. -/
def formalGlueingSubalgebraBaseChangeAlgEquiv :
    S ⊗[R] formalGlueingSubalgebra P₀ hP₀ hI hone hmul ≃ₐ[S] B :=
  let A := formalGlueingSubalgebra P₀ hP₀ hI hone hmul
  AlgEquiv.ofBijective
    (Algebra.TensorProduct.lift (Algebra.ofId S B) A.val (fun s a ↦ Algebra.commutes s (A.val a)))
    (by
      let φ := Algebra.TensorProduct.lift (Algebra.ofId S B) A.val
        (fun s a ↦ Algebra.commutes s (A.val a))
      have hφ_eq : φ.toLinearMap = A.val.toLinearMap.liftBaseChange S := by
        apply TensorProduct.AlgebraTensorModule.ext; intro s a
        exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId S B) A.val
          (fun s a ↦ Algebra.commutes s (A.val a)) s a).trans (Algebra.smul_def s (a : B)).symm
      change Bijective φ.toLinearMap; rw [hφ_eq]
      exact (isBaseChange_formalGlueingSubalgebra_val P₀ hP₀ hI hone hmul).liftBaseChange_bijective)

/-- Definitional unfolding of `PaperLib.Submodule.formalGlueingSubalgebraBaseChangeAlgEquiv`. -/
theorem formalGlueingSubalgebraBaseChangeAlgEquiv_def :
    (formalGlueingSubalgebraBaseChangeAlgEquiv P₀ hP₀ hI hone hmul).toAlgHom =
      Algebra.TensorProduct.lift (Algebra.ofId S B)
        (formalGlueingSubalgebra P₀ hP₀ hI hone hmul).val
        (fun s a ↦
          Algebra.commutes s ((formalGlueingSubalgebra P₀ hP₀ hI hone hmul).val a)) :=
  AlgHom.ext fun x ↦ by
    rw [AlgEquiv.coe_toAlgHom, formalGlueingSubalgebraBaseChangeAlgEquiv,
      AlgEquiv.ofBijective_apply]

/-- Evaluation of `PaperLib.Submodule.formalGlueingSubalgebraBaseChangeAlgEquiv` on a pure tensor
`s ⊗ₜ x`. -/
@[simp, grind =]
theorem formalGlueingSubalgebraBaseChangeAlgEquiv_tmul
    (s : S) (x : formalGlueingSubalgebra P₀ hP₀ hI hone hmul) :
    formalGlueingSubalgebraBaseChangeAlgEquiv P₀ hP₀ hI hone hmul (s ⊗ₜ[R] x) = s • (x : B) := by
  have h := AlgHom.congr_fun
    (formalGlueingSubalgebraBaseChangeAlgEquiv_def P₀ hP₀ hI hone hmul) (s ⊗ₜ[R] x)
  exact h.trans ((Algebra.TensorProduct.lift_tmul (Algebra.ofId S B)
    (formalGlueingSubalgebra P₀ hP₀ hI hone hmul).val
    (fun s a ↦
      Algebra.commutes s ((formalGlueingSubalgebra P₀ hP₀ hI hone hmul).val a)) s x).trans
    (Algebra.smul_def s (x : B)).symm)

/-- Action of `(formalGlueingSubalgebraBaseChangeAlgEquiv).symm` on an element of the subalgebra. -/
@[simp, grind =]
theorem formalGlueingSubalgebraBaseChangeAlgEquiv_symm_coe
    (x : formalGlueingSubalgebra P₀ hP₀ hI hone hmul) :
    (formalGlueingSubalgebraBaseChangeAlgEquiv P₀ hP₀ hI hone hmul).symm (x : B) =
      (1 : S) ⊗ₜ[R] x :=
  (formalGlueingSubalgebraBaseChangeAlgEquiv P₀ hP₀ hI hone hmul).symm_apply_eq.mpr
    ((one_smul S (x : B)).symm.trans
      (formalGlueingSubalgebraBaseChangeAlgEquiv_tmul P₀ hP₀ hI hone hmul 1 x).symm)
end RingAlgebraization
end Algebraization

end Submodule

/-! ### Non-vacuity witness for formal-glueing subalgebra promotion -/

namespace FormalGlueing

section SubalgebraWitness

-- Non-vacuity witness for `PaperLib.Submodule.formalGlueingSubalgebra` and
-- `PaperLib.Submodule.formalGlueingSubalgebraBaseChangeAlgEquiv` over `R = ℤ` and
-- `S = Localization.AtPrime (Ideal.span {(2 : ℤ)})`, reconstructing a `[Nontrivial]` proper
-- `ℤ`-subalgebra `A ⊆ S` with `S ⊗[ℤ] A ≃ₐ[S] S` alongside a strict non-member `1 / 3 ∈ S \ A`.
example :
    let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
    let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let _ : Algebra ℤ S := Algebra.ofModule
      (fun r s t ↦ by simp [zsmul_eq_mul, mul_assoc])
      (fun r s t ↦ by simp [zsmul_eq_mul, mul_left_comm])
    ∃ (A : Subalgebra ℤ S) (_ : Nonempty (S ⊗[ℤ] A ≃ₐ[S] S)) (s : S),
      Nontrivial A ∧ s ∉ A := by
  let _ : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  let P2 := Ideal.span {(2 : ℤ)}
  let S := Localization.AtPrime P2
  let algLoc : Algebra ℤ S := inferInstance
  have hflat_loc : @Module.Flat ℤ S _ _ algLoc.toModule := IsLocalization.flat S P2.primeCompl
  have hbij_loc : Bijective (Ideal.quotientMap (P2.map (@algebraMap ℤ S _ _ algLoc))
      (@algebraMap ℤ S _ _ algLoc) Ideal.le_comap_map) := by
    let _ : P2.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
    exact Ideal.quotientMap_atPrime_bijective_of_isMaximal P2
  let algZ : Algebra ℤ S := Algebra.ofModule
    (fun r s t ↦ by simp [zsmul_eq_mul, mul_assoc])
    (fun r s t ↦ by simp [zsmul_eq_mul, mul_left_comm])
  have halg_eq : algZ = algLoc := Subsingleton.elim algZ algLoc
  let _ : Algebra ℤ S := algZ
  have : Module.Flat ℤ S := by rwa [Subsingleton.elim (AddCommGroup.toIntModule S) algLoc.toModule]
  have hbij₀ : Bijective (Ideal.quotientMap (P2.map (algebraMap ℤ S))
      (algebraMap ℤ S) Ideal.le_comap_map) := by
    have hmap : (@algebraMap ℤ S _ _ algZ) = (@algebraMap ℤ S _ _ algLoc) := by rw [halg_eq]
    have key : ∀ (g : ℤ →+* S), g = (@algebraMap ℤ S _ _ algLoc) →
        Bijective (Ideal.quotientMap (P2.map g) g Ideal.le_comap_map) := by
      rintro g rfl; exact hbij_loc
    exact key _ hmap
  have hbij : Bijective (Ideal.quotientMap
      ((Ideal.span (({(2 : ℤ)} : Finset ℤ) : Set ℤ)).map (algebraMap ℤ S))
      (algebraMap ℤ S) Ideal.le_comap_map) := by rwa [Finset.coe_singleton]
  let P₀ : Submodule ℤ S := 1
  let oneP₀ : P₀ := ⟨1, Submodule.mem_one.mpr ⟨1, map_one (algebraMap ℤ S)⟩⟩
  have htmul_zsmul (n : ℤ) (s : S) : s ⊗ₜ[ℤ] (n • oneP₀) = (n • s) ⊗ₜ[ℤ] oneP₀ := by
    induction n with
    | zero => simp
    | succ k ih => rw [add_smul, add_smul, one_smul, one_smul, tmul_add, add_tmul, ih]
    | pred k ih => rw [sub_smul, sub_smul, one_smul, one_smul, tmul_sub, sub_tmul, ih]
  have hP₀_bc : IsBaseChange S P₀.subtype := by
    refine IsBaseChange.iff_liftBaseChange_bijective.mpr
      ⟨?_, fun s ↦ ⟨s ⊗ₜ[ℤ] oneP₀, by simp [oneP₀]⟩⟩
    let inv : S →ₗ[S] S ⊗[ℤ] P₀ := LinearMap.toSpanSingleton S (S ⊗[ℤ] P₀) ((1 : S) ⊗ₜ[ℤ] oneP₀)
    have hleft : LeftInverse inv (P₀.subtype.liftBaseChange S) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul s p =>
        obtain ⟨n, hn⟩ := Submodule.mem_one.mp p.2
        have htmul : s ⊗ₜ[ℤ] p = (n • s) ⊗ₜ[ℤ] oneP₀ := by
          have hp_eq : p = n • oneP₀ :=
            Subtype.ext (hn.symm.trans (Algebra.algebraMap_eq_smul_one (A := S) n))
          rw [hp_eq, htmul_zsmul]
        have happ : (P₀.subtype.liftBaseChange S) (s ⊗ₜ[ℤ] p) = n • s := by
          rw [htmul, LinearMap.liftBaseChange_tmul]; change (n • s) • (1 : S) = n • s; simp
        rw [happ, htmul]; change (n • s) • ((1 : S) ⊗ₜ[ℤ] oneP₀) = (n • s) ⊗ₜ[ℤ] oneP₀
        rw [smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    exact hleft.injective
  have hnd : P2.primeCompl ≤ nonZeroDivisors ℤ :=
    fun x hx ↦ mem_nonZeroDivisors_of_ne_zero fun hx0 ↦ hx (hx0 ▸ P2.zero_mem)
  have hinj_loc := @IsLocalization.injective ℤ _ P2.primeCompl S _ algLoc _ hnd
  let A := Submodule.formalGlueingSubalgebra P₀ hP₀_bc hbij
    (fun g hg ↦ (hP₀_bc.mem_range_iff_locally_mem_range hbij 1).mp ⟨oneP₀, rfl⟩ g hg)
    (fun x y g hg ↦ by
      obtain ⟨a, ha⟩ := Submodule.mem_one.mp x.2; obtain ⟨b, hb⟩ := Submodule.mem_one.mp y.2
      exact (hP₀_bc.mem_range_iff_locally_mem_range hbij ((x : S) * y)).mp
        ⟨⟨(x : S) * y, Submodule.mem_one.mpr ⟨a * b, by rw [map_mul, ha, hb]⟩⟩, rfl⟩ g hg)
  have h3 : (3 : ℤ) ∈ P2.primeCompl := fun hm ↦ by
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hm; omega
  let s3 : S := @IsLocalization.mk' ℤ _ P2.primeCompl S _ algLoc _ 1 ⟨3, h3⟩
  refine ⟨A, ⟨Submodule.formalGlueingSubalgebraBaseChangeAlgEquiv P₀ hP₀_bc hbij _ _⟩, s3,
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩, ?_⟩
  rw [Submodule.mem_formalGlueingSubalgebra]; rintro ⟨n, hn⟩
  have hspec := @IsLocalization.mk'_spec ℤ _ P2.primeCompl S _ algLoc _ 1 ⟨3, h3⟩
  have hn' : (@algebraMap ℤ S _ _ algLoc) n = s3 := by
    rwa [show (@algebraMap ℤ S _ _ algLoc) = (@algebraMap ℤ S _ _ algZ) by rw [halg_eq]]
  have hs3_eq : @IsLocalization.mk' ℤ _ P2.primeCompl S _ algLoc _ 1 ⟨3, h3⟩ = s3 := rfl
  rw [hs3_eq, ← hn', ← map_mul] at hspec
  have h3n : n * 3 = 1 := hinj_loc hspec
  omega

end SubalgebraWitness

end FormalGlueing

end PaperLib
