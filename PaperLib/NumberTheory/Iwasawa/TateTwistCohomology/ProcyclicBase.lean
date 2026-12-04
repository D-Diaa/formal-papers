/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.ZpExtension
public import Mathlib.Algebra.Module.SnakeLemma
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.EulerCharacteristic.Basic

import Mathlib.GroupTheory.QuotientGroup.Finite
import TauCeti.NumberTheory.ClassFieldTheory.Local.CohomologicalDimension.AbsoluteGaloisGroup
import TauCeti.Topology.Algebra.Group.Profinite.Free.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Free.PadicInt
import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomFp

/-!
# Procyclic Invariants, Coinvariants, and Continuous $\mathbb{Z}_p$-Group Cohomology

This module develops the homological algebra of topological generator invariants and coinvariants
together with the low-degree continuous cohomology and $p$-cohomological dimension of procyclic
pro-$p$ and $\mathbb{Z}_p$-groups from standard Lean axioms:

1. **Invariants, Coinvariants, Six-Term Snake Sequence, and Herbrand Quotients**:
   For an $R$-linear endomorphism $\gamma : M \to_R M$, we define `augMap γ = γ - id`,
   `invariants γ = ker(γ - id)`, `coinvariants γ = M ⧸ range(γ - id)`, and `herbrandQuotient γ`.
   Along any short exact sequence $0 \to A \to B \to C \to 0$ of compatible $\gamma$-modules, the
   snake lemma produces the exact six-term sequence
   $0 \to A^\gamma \to B^\gamma \to C^\gamma \xrightarrow{\delta} A_\gamma \to B_\gamma \to
   C_\gamma \to 0$, alternating `Nat.card` multiplicativity, Herbrand multiplicativity, the
   equivalence `Finite (invariants γ) ↔ Finite (coinvariants γ)` when `range(γ - id)` is finite,
   and `Nat.card (invariants γ) = Nat.card (coinvariants γ)` when $M$ is finite, contrasted with
   the infinite module $M = \mathbb{Z}_p$ under $\gamma(x) = (1 + p)x$.
2. **Topological Generators and Continuous Cohomology of Procyclic / $\mathbb{Z}_p$-Groups**:
   When $\gamma$ topologically generates $\Gamma$, $\Gamma$-invariants on $T_1$ modules and
   $\Gamma$-coinvariants on discrete continuous modules agree with $M^\gamma$ and $M_\gamma$. We
   establish $H^0_{\mathrm{cont}}(\Gamma, M) \simeq M^\gamma$, injectivity of cocycle evaluation
   `evalH1 : H1 Γ M →+ coinvariants (intSmulEnd γ M)`, bijectivity `H1 Γ M ≃+ M_γ` on discrete
   $p$-primary torsion modules for torsion-free procyclic pro-$p$ groups (including
   `Multiplicative ℤ_[p]`), exact cohomological dimension $\mathrm{cd}_p(\Gamma) = 1$, and
   vanishing $H^2_{\mathrm{cont}}(\Gamma, M) = 0$.

## Main declarations

* `Iwasawa.ProcyclicBase.augMap`, `Iwasawa.ProcyclicBase.invariants`,
  `Iwasawa.ProcyclicBase.coinvariants`, `Iwasawa.ProcyclicBase.herbrandQuotient`.
* `Iwasawa.ProcyclicBase.connectingHom`, `Iwasawa.ProcyclicBase.exact_invariantsMap_connectingHom`,
  `Iwasawa.ProcyclicBase.exact_connectingHom_coinvariantsMap`,
  `Iwasawa.ProcyclicBase.natCard_sixTerm_mul_eq`, `Iwasawa.ProcyclicBase.herbrandQuotient_mul_eq`,
  `Iwasawa.ProcyclicBase.finite_invariants_iff_finite_coinvariants`,
  `Iwasawa.ProcyclicBase.natCard_invariants_eq_natCard_coinvariants`.
* `Iwasawa.ProcyclicBase.padicIntOneAddPEnd`,
  `Iwasawa.ProcyclicBase.padicInt_infinite_counterexample`.
* `Iwasawa.ProcyclicBase.forall_smul_eq_self_iff_topGen`,
  `Iwasawa.ProcyclicBase.groupAugSubmodule_eq_range_augMap`.
* `Iwasawa.ProcyclicBase.H0TopGenAddEquiv`, `Iwasawa.ProcyclicBase.evalH1`,
  `Iwasawa.ProcyclicBase.H1PadicIntAddEquiv`, `Iwasawa.ProcyclicBase.H1ProPProcyclicAddEquiv`,
  `Iwasawa.ProcyclicBase.cohomologicalDimensionAt_eq_one_of_isProP_procyclic`,
  `Iwasawa.ProcyclicBase.cohomologicalDimensionAt_multiplicative_padicInt`,
  `Iwasawa.ProcyclicBase.subsingleton_H2_multiplicative_padicInt`.
-/

public section

open Function Iwasawa Submodule TauCeti TauCeti.ContCohomology

universe u v

namespace PaperLib.Iwasawa.ProcyclicBase

/-! ### 1. Shifted Augmentation Maps, Invariants, Coinvariants, and the Six-Term Snake Sequence -/

section AugmentationAndCoinvariants

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The shifted augmentation endomorphism `Δ_γ = γ - id_M` of `γ : M →ₗ[R] M`. -/
@[expose] def augMap (γ : M →ₗ[R] M) : M →ₗ[R] M := γ - LinearMap.id

@[simp]
theorem augMap_apply (γ : M →ₗ[R] M) (m : M) : augMap γ m = γ m - m := rfl

/-- The `γ`-invariant submodule `M^γ = ker(γ - id_M)`. -/
@[expose] def invariants (γ : M →ₗ[R] M) : Submodule R M := LinearMap.ker (augMap γ)

@[simp]
theorem mem_invariants_iff {γ : M →ₗ[R] M} {m : M} : m ∈ invariants γ ↔ γ m = m := by
  rw [invariants, LinearMap.mem_ker, augMap_apply, sub_eq_zero]

/-- The `γ`-coinvariant quotient module `M_γ = M ⧸ range(γ - id_M)`. -/
abbrev coinvariants (γ : M →ₗ[R] M) : Type _ := M ⧸ LinearMap.range (augMap γ)

/-- Canonical surjective `R`-linear projection `M →ₗ[R] coinvariants γ`. -/
@[expose]
def coinvariantsMk (γ : M →ₗ[R] M) : M →ₗ[R] coinvariants γ := (LinearMap.range (augMap γ)).mkQ

theorem coinvariantsMk_surjective (γ : M →ₗ[R] M) : Surjective (coinvariantsMk γ) :=
  Submodule.mkQ_surjective _

theorem coinvariantsMk_eq_zero_iff {γ : M →ₗ[R] M} {m : M} :
    coinvariantsMk γ m = 0 ↔ ∃ x : M, γ x - x = m := by
  rw [coinvariantsMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  simp only [augMap_apply]

theorem coinvariantsMk_augMap (γ : M →ₗ[R] M) (m : M) : coinvariantsMk γ (augMap γ m) = 0 :=
  coinvariantsMk_eq_zero_iff.mpr ⟨m, rfl⟩

@[simp]
theorem coinvariantsMk_gamma_eq (γ : M →ₗ[R] M) (m : M) :
    coinvariantsMk γ (γ m) = coinvariantsMk γ m := by
  rw [← sub_eq_zero, ← map_sub, ← augMap_apply, coinvariantsMk_augMap]

theorem exact_subtype_augMap (γ : M →ₗ[R] M) : Exact (invariants γ).subtype (augMap γ) := by
  rw [LinearMap.exact_iff, Submodule.range_subtype]
  rfl

theorem exact_augMap_coinvariantsMk (γ : M →ₗ[R] M) : Exact (augMap γ) (coinvariantsMk γ) := by
  rw [LinearMap.exact_iff, coinvariantsMk, Submodule.ker_mkQ]

/-- The multiplicative Herbrand quotient `|M^γ| / |M_γ| ∈ ℚ`. -/
@[expose] noncomputable def herbrandQuotient (γ : M →ₗ[R] M) : ℚ :=
  (Nat.card (invariants γ) : ℚ) / (Nat.card (coinvariants γ) : ℚ)

/-- Induced `R`-linear map on `γ`-invariants for `f ∘ₗ γ_M = γ_N ∘ₗ f`. -/
@[expose] def invariantsMap {γM : M →ₗ[R] M} {γN : N →ₗ[R] N} (f : M →ₗ[R] N)
    (hfγ : f ∘ₗ γM = γN ∘ₗ f) : invariants γM →ₗ[R] invariants γN :=
  f.restrict fun x hx ↦ by
    rw [mem_invariants_iff] at hx ⊢
    have h := LinearMap.congr_fun hfγ x
    simp only [LinearMap.comp_apply, hx] at h
    exact h.symm

@[simp]
theorem coe_invariantsMap_apply {γM : M →ₗ[R] M} {γN : N →ₗ[R] N} (f : M →ₗ[R] N)
    (hfγ : f ∘ₗ γM = γN ∘ₗ f) (x : invariants γM) : (invariantsMap f hfγ x : N) = f x := rfl

/-- Induced `R`-linear map on `γ`-coinvariants for `f ∘ₗ γ_M = γ_N ∘ₗ f`. -/
@[expose] def coinvariantsMap {γM : M →ₗ[R] M} {γN : N →ₗ[R] N} (f : M →ₗ[R] N)
    (hfγ : f ∘ₗ γM = γN ∘ₗ f) : coinvariants γM →ₗ[R] coinvariants γN :=
  Submodule.mapQ (LinearMap.range (augMap γM)) (LinearMap.range (augMap γN)) f <| by
    rintro _ ⟨x, rfl⟩
    have h := LinearMap.congr_fun hfγ x
    exact ⟨f x, by simp only [LinearMap.comp_apply] at h; simp only [augMap_apply, map_sub, h]⟩

@[simp]
theorem coinvariantsMap_mk {γM : M →ₗ[R] M} {γN : N →ₗ[R] N} (f : M →ₗ[R] N)
    (hfγ : f ∘ₗ γM = γN ∘ₗ f) (m : M) :
    coinvariantsMap f hfγ (coinvariantsMk γM m) = coinvariantsMk γN (f m) := rfl

theorem invariantsMap_injective {γM : M →ₗ[R] M} {γN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hfγ : f ∘ₗ γM = γN ∘ₗ f) (hf : Injective f) : Injective (invariantsMap f hfγ) :=
  fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))

theorem exact_invariantsMap {γM : M →ₗ[R] M} {γN : N →ₗ[R] N} {γP : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γM = γN ∘ₗ f) (hgγ : g ∘ₗ γN = γP ∘ₗ g)
    (hfg : Exact f g) (hf : Injective f) :
    Exact (invariantsMap f hfγ) (invariantsMap g hgγ) := by
  intro y
  refine ⟨fun hy ↦ ?_, by rintro ⟨x, rfl⟩; exact Subtype.ext (hfg.apply_apply_eq_zero x.1)⟩
  obtain ⟨x, hx⟩ := (hfg y.1).mp (congrArg Subtype.val hy)
  refine ⟨⟨x, mem_invariants_iff.mpr (hf ?_)⟩, Subtype.ext hx⟩
  have h := LinearMap.congr_fun hfγ x
  simp only [LinearMap.comp_apply] at h
  rw [h, hx, mem_invariants_iff.mp y.2]

theorem coinvariantsMap_surjective {γN : N →ₗ[R] N} {γP : P →ₗ[R] P} {g : N →ₗ[R] P}
    (hgγ : g ∘ₗ γN = γP ∘ₗ g) (hg : Surjective g) : Surjective (coinvariantsMap g hgγ) := by
  intro q
  obtain ⟨p, rfl⟩ := coinvariantsMk_surjective γP q
  obtain ⟨n, rfl⟩ := hg p
  exact ⟨coinvariantsMk γN n, rfl⟩

theorem exact_coinvariantsMap {γM : M →ₗ[R] M} {γN : N →ₗ[R] N} {γP : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γM = γN ∘ₗ f) (hgγ : g ∘ₗ γN = γP ∘ₗ g)
    (hfg : Exact f g) (hg : Surjective g) :
    Exact (coinvariantsMap f hfγ) (coinvariantsMap g hgγ) := by
  intro q
  obtain ⟨n, rfl⟩ := coinvariantsMk_surjective γN q
  refine ⟨fun hq ↦ ?_, ?_⟩
  · rw [coinvariantsMap_mk, coinvariantsMk_eq_zero_iff] at hq
    obtain ⟨p, hp⟩ := hq
    obtain ⟨b, rfl⟩ := hg p
    have hb := LinearMap.congr_fun hgγ b
    simp only [LinearMap.comp_apply] at hb
    have hgn : g (n - augMap γN b) = 0 := by
      rw [map_sub, augMap_apply, map_sub, hb, hp, sub_self]
    obtain ⟨a, ha⟩ := (hfg (n - augMap γN b)).mp hgn
    refine ⟨coinvariantsMk γM a, ?_⟩
    rw [coinvariantsMap_mk, ha, map_sub, coinvariantsMk_augMap, sub_zero]
  · rintro ⟨q₀, hq₀⟩
    obtain ⟨a, rfl⟩ := coinvariantsMk_surjective γM q₀
    rw [← hq₀, coinvariantsMap_mk, coinvariantsMap_mk, hfg.apply_apply_eq_zero, map_zero]

theorem augMap_comm {γM : M →ₗ[R] M} {γN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hfγ : f ∘ₗ γM = γN ∘ₗ f) : f ∘ₗ augMap γM = augMap γN ∘ₗ f := by
  ext x
  have h := LinearMap.congr_fun hfγ x
  simp only [LinearMap.comp_apply, augMap_apply, map_sub] at h ⊢
  rw [h]

/-- **Snake-lemma connecting homomorphism** `δ_γ : C^{γ_C} →ₗ[R] A_{γ_A}`. -/
@[expose] noncomputable def connectingHom {γA : M →ₗ[R] M} {γB : N →ₗ[R] N} {γC : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γA = γB ∘ₗ f) (hgγ : g ∘ₗ γB = γC ∘ₗ g)
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    invariants γC →ₗ[R] coinvariants γA :=
  SnakeLemma.δ' (augMap γA) (augMap γB) (augMap γC) f g hfg f g hfg
    (augMap_comm hfγ) (augMap_comm hgγ) (invariants γC).subtype (exact_subtype_augMap γC)
    (coinvariantsMk γA) (exact_augMap_coinvariantsMk γA) hg hf

theorem connectingHom_eq {γA : M →ₗ[R] M} {γB : N →ₗ[R] N} {γC : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γA = γB ∘ₗ f) (hgγ : g ∘ₗ γB = γC ∘ₗ g)
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) (c : invariants γC)
    {b : N} (hb : g b = c.1) {a : M} (ha : f a = γB b - b) :
    connectingHom hfγ hgγ hfg hf hg c = coinvariantsMk γA a :=
  SnakeLemma.δ'_eq (augMap γA) (augMap γB) (augMap γC) f g hfg f g hfg
    (augMap_comm hfγ) (augMap_comm hgγ) (invariants γC).subtype (exact_subtype_augMap γC)
    (coinvariantsMk γA) (exact_augMap_coinvariantsMk γA) hg hf c b hb a ha

/-- **Exactness of the six-term sequence at `C^{γ_C}`.** -/
theorem exact_invariantsMap_connectingHom {γA : M →ₗ[R] M} {γB : N →ₗ[R] N} {γC : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γA = γB ∘ₗ f) (hgγ : g ∘ₗ γB = γC ∘ₗ g)
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    Exact (invariantsMap g hgγ) (connectingHom hfγ hgγ hfg hf hg) :=
  SnakeLemma.exact_δ'_right (augMap γA) (augMap γB) (augMap γC) f g hfg f g hfg
    (augMap_comm hfγ) (augMap_comm hgγ) (invariants γB).subtype (exact_subtype_augMap γB)
    (invariants γC).subtype (exact_subtype_augMap γC) (coinvariantsMk γA)
    (exact_augMap_coinvariantsMk γA) hg hf (invariantsMap g hgγ) rfl
    (invariants γC).injective_subtype

/-- **Exactness of the six-term sequence at `A_{γ_A}`.** -/
theorem exact_connectingHom_coinvariantsMap {γA : M →ₗ[R] M} {γB : N →ₗ[R] N} {γC : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γA = γB ∘ₗ f) (hgγ : g ∘ₗ γB = γC ∘ₗ g)
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    Exact (connectingHom hfγ hgγ hfg hf hg) (coinvariantsMap f hfγ) :=
  SnakeLemma.exact_δ'_left (augMap γA) (augMap γB) (augMap γC) f g hfg f g hfg
    (augMap_comm hfγ) (augMap_comm hgγ) (invariants γC).subtype (exact_subtype_augMap γC)
    (coinvariantsMk γA) (exact_augMap_coinvariantsMk γA) (coinvariantsMk γB)
    (exact_augMap_coinvariantsMk γB) hg hf (coinvariantsMap f hfγ) rfl
    (coinvariantsMk_surjective γA)

theorem finite_invariants_middle {γA : M →ₗ[R] M} {γB : N →ₗ[R] N} {γC : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γA = γB ∘ₗ f) (hgγ : g ∘ₗ γB = γC ∘ₗ g)
    (hfg : Exact f g) (hf : Injective f) [Finite (invariants γA)] [Finite (invariants γC)] :
    Finite (invariants γB) := by
  let _ := Fintype.ofFinite (invariants γA)
  let _ := Fintype.ofFinite (invariants γC)
  have hex := exact_invariantsMap hfγ hgγ hfg hf
  exact (AddGroup.fintypeOfKerLeRange (invariantsMap f hfγ).toAddMonoidHom
    (invariantsMap g hgγ).toAddMonoidHom fun x hx ↦ (hex x).mp hx).finite

theorem finite_coinvariants_middle {γA : M →ₗ[R] M} {γB : N →ₗ[R] N} {γC : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γA = γB ∘ₗ f) (hgγ : g ∘ₗ γB = γC ∘ₗ g)
    (hfg : Exact f g) (hg : Surjective g) [Finite (coinvariants γA)] [Finite (coinvariants γC)] :
    Finite (coinvariants γB) := by
  let _ := Fintype.ofFinite (coinvariants γA)
  let _ := Fintype.ofFinite (coinvariants γC)
  have hex := exact_coinvariantsMap hfγ hgγ hfg hg
  exact (AddGroup.fintypeOfKerLeRange (coinvariantsMap f hfγ).toAddMonoidHom
    (coinvariantsMap g hgγ).toAddMonoidHom fun x hx ↦ (hex x).mp hx).finite

/-- **Alternating `Nat.card` identity along the six-term exact sequence**:
`|B^γ| * |A_γ| * |C_γ| = |A^γ| * |C^γ| * |B_γ|`. -/
theorem natCard_sixTerm_mul_eq {γA : M →ₗ[R] M} {γB : N →ₗ[R] N} {γC : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γA = γB ∘ₗ f) (hgγ : g ∘ₗ γB = γC ∘ₗ g)
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    Nat.card (invariants γB) * Nat.card (coinvariants γA) * Nat.card (coinvariants γC) =
      Nat.card (invariants γA) * Nat.card (invariants γC) * Nat.card (coinvariants γB) := by
  let fI := (invariantsMap f hfγ).toAddMonoidHom
  let gI := (invariantsMap g hgγ).toAddMonoidHom
  let δ := (connectingHom hfγ hgγ hfg hf hg).toAddMonoidHom
  let fC := (coinvariantsMap f hfγ).toAddMonoidHom
  let gC := (coinvariantsMap g hgγ).toAddMonoidHom
  have hex1 : Exact fI gI := exact_invariantsMap hfγ hgγ hfg hf
  have hex2 : Exact gI δ := exact_invariantsMap_connectingHom hfγ hgγ hfg hf hg
  have hex3 : Exact δ fC := exact_connectingHom_coinvariantsMap hfγ hgγ hfg hf hg
  have hex4 : Exact fC gC := exact_coinvariantsMap hfγ hgγ hfg hg
  have h1 : Nat.card (invariants γB) = Nat.card (invariants γA) * Nat.card gI.range := by
    rw [← AddSubgroup.card_ker_mul_card_range gI, AddMonoidHom.exact_iff.mp hex1]
    change Nat.card (Set.range fI) * Nat.card gI.range = _
    rw [Nat.card_congr (Equiv.ofInjective fI (invariantsMap_injective hfγ hf)).symm]
  have h2 : Nat.card (invariants γC) = Nat.card gI.range * Nat.card δ.range := by
    rw [← AddSubgroup.card_ker_mul_card_range δ, AddMonoidHom.exact_iff.mp hex2]
  have h3 : Nat.card (coinvariants γA) = Nat.card δ.range * Nat.card fC.range := by
    rw [← AddSubgroup.card_ker_mul_card_range fC, AddMonoidHom.exact_iff.mp hex3]
  have h4 : Nat.card (coinvariants γB) = Nat.card fC.range * Nat.card (coinvariants γC) := by
    rw [← AddSubgroup.card_ker_mul_card_of_surjective (f := gC) (coinvariantsMap_surjective hgγ hg),
      AddMonoidHom.exact_iff.mp hex4]
  rw [h1, h2, h3, h4]
  ring

/-- **Multiplicativity of finite Herbrand quotients**: `h(γ_B, B) = h(γ_A, A) * h(γ_C, C)`. -/
theorem herbrandQuotient_mul_eq {γA : M →ₗ[R] M} {γB : N →ₗ[R] N} {γC : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfγ : f ∘ₗ γA = γB ∘ₗ f) (hgγ : g ∘ₗ γB = γC ∘ₗ g)
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    [Finite (coinvariants γA)] [Finite (coinvariants γB)] [Finite (coinvariants γC)] :
    herbrandQuotient γB = herbrandQuotient γA * herbrandQuotient γC := by
  have hcA : (Nat.card (coinvariants γA) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcB : (Nat.card (coinvariants γB) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcC : (Nat.card (coinvariants γC) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul : (Nat.card (invariants γB) : ℚ) * Nat.card (coinvariants γA) *
      Nat.card (coinvariants γC) =
      (Nat.card (invariants γA) : ℚ) * Nat.card (invariants γC) * Nat.card (coinvariants γB) := by
    exact_mod_cast natCard_sixTerm_mul_eq hfγ hgγ hfg hf hg
  rw [herbrandQuotient, herbrandQuotient, herbrandQuotient, div_mul_div_comm,
    div_eq_div_iff hcB (mul_ne_zero hcA hcC)]
  linear_combination hmul

theorem finite_invariants_iff_finite_of_finite_range (γ : M →ₗ[R] M)
    [Finite (LinearMap.range (augMap γ))] : Finite (invariants γ) ↔ Finite M := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  let _ := Fintype.ofFinite (invariants γ)
  let _ := Fintype.ofFinite (LinearMap.range (augMap γ))
  exact (AddGroup.fintypeOfKerLeRange (invariants γ).subtype.toAddMonoidHom
    (augMap γ).rangeRestrict.toAddMonoidHom fun m hm ↦ ⟨⟨m, congrArg Subtype.val hm⟩, rfl⟩).finite

theorem finite_coinvariants_iff_finite_of_finite_range (γ : M →ₗ[R] M)
    [Finite (LinearMap.range (augMap γ))] : Finite (coinvariants γ) ↔ Finite M := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ Finite.of_surjective _ (coinvariantsMk_surjective γ)⟩
  let _ := Fintype.ofFinite (LinearMap.range (augMap γ))
  let _ := Fintype.ofFinite (coinvariants γ)
  exact (AddGroup.fintypeOfKerLeRange (LinearMap.range (augMap γ)).subtype.toAddMonoidHom
    (coinvariantsMk γ).toAddMonoidHom fun m hm ↦ by
      rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe, coinvariantsMk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hm
      exact ⟨⟨m, hm⟩, rfl⟩).finite

/-- **Equivalence `Finite (invariants γ) ↔ Finite (coinvariants γ)`** when `range(γ - id_M)` is
finite (in particular whenever `M` is finite). -/
theorem finite_invariants_iff_finite_coinvariants (γ : M →ₗ[R] M)
    [Finite (LinearMap.range (augMap γ))] : Finite (invariants γ) ↔ Finite (coinvariants γ) :=
  (finite_invariants_iff_finite_of_finite_range γ).trans
    (finite_coinvariants_iff_finite_of_finite_range γ).symm

/-- **Exact cardinality equality `|M^γ| = |M_γ|` for every finite module `M`.** -/
theorem natCard_invariants_eq_natCard_coinvariants (γ : M →ₗ[R] M) [Finite M] :
    Nat.card (invariants γ) = Nat.card (coinvariants γ) := by
  have h1 : Nat.card (invariants γ) * Nat.card (LinearMap.range (augMap γ)) = Nat.card M :=
    AddSubgroup.card_ker_mul_card_range (augMap γ).toAddMonoidHom
  have h2 : Nat.card (coinvariantsMk γ).toAddMonoidHom.ker * Nat.card (coinvariants γ) =
      Nat.card M :=
    AddSubgroup.card_ker_mul_card_of_surjective (f := (coinvariantsMk γ).toAddMonoidHom)
      (coinvariantsMk_surjective γ)
  have hker : (coinvariantsMk γ).toAddMonoidHom.ker = (LinearMap.range (augMap γ)).toAddSubgroup :=
    congrArg Submodule.toAddSubgroup (Submodule.ker_mkQ (LinearMap.range (augMap γ)))
  have h2' : Nat.card (coinvariants γ) * Nat.card (LinearMap.range (augMap γ)) = Nat.card M := by
    rw [mul_comm, ← h2, hker]
    rfl
  exact Nat.mul_right_cancel Nat.card_pos (h1.trans h2'.symm)

@[simp]
theorem herbrandQuotient_eq_one_of_finite (γ : M →ₗ[R] M) [Finite M] :
    herbrandQuotient γ = 1 := by
  have : Finite (coinvariants γ) := Finite.of_surjective _ (coinvariantsMk_surjective γ)
  rw [herbrandQuotient, natCard_invariants_eq_natCard_coinvariants γ]
  exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end AugmentationAndCoinvariants

/-! ### 2. Infinite-Module Sharpness Witness on `ℤ_p` -/

section InfinitePadicSharpness

/-- The `ℤ_p`-linear endomorphism `x ↦ (1 + p) * x` on the infinite module `M = ℤ_[p]`. -/
@[expose] noncomputable def padicIntOneAddPEnd (p : ℕ) [Fact p.Prime] : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p] :=
  DistribSMul.toLinearMap ℤ_[p] ℤ_[p] (1 + (p : ℤ_[p]))

theorem augMap_padicIntOneAddPEnd_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    augMap (padicIntOneAddPEnd p) x = (p : ℤ_[p]) * x := by
  change (1 + (p : ℤ_[p])) * x - x = (p : ℤ_[p]) * x
  ring

/-- **Infinite-module sharpness counterexample** on `M = ℤ_[p]` with `γ(x) = (1 + p)x`:
`M^γ = ⊥` (`|M^γ| = 1`), while `M_γ ≃+ ZMod p` is finite of cardinality `p ≠ 1`. -/
theorem padicInt_infinite_counterexample (p : ℕ) [hp : Fact p.Prime] :
    Infinite ℤ_[p] ∧
    invariants (padicIntOneAddPEnd p) = ⊥ ∧
    Finite (invariants (padicIntOneAddPEnd p)) ∧
    Finite (coinvariants (padicIntOneAddPEnd p)) ∧
    Nat.card (invariants (padicIntOneAddPEnd p)) = 1 ∧
    Nat.card (coinvariants (padicIntOneAddPEnd p)) = p ∧
    Nat.card (invariants (padicIntOneAddPEnd p)) ≠
      Nat.card (coinvariants (padicIntOneAddPEnd p)) := by
  have hinf : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hinv_bot : invariants (padicIntOneAddPEnd p) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    rw [invariants, LinearMap.mem_ker, augMap_padicIntOneAddPEnd_apply, mul_eq_zero] at hx
    rw [Submodule.mem_bot]
    exact hx.resolve_left hp0
  have hcard_inv : Nat.card (invariants (padicIntOneAddPEnd p)) = 1 := by
    rw [hinv_bot]
    exact Nat.card_unique
  have hrange :
      LinearMap.range (augMap (padicIntOneAddPEnd p)) = Ideal.span {(p : ℤ_[p]) ^ 1} := by
    ext x
    rw [pow_one, LinearMap.mem_range, Ideal.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, augMap_padicIntOneAddPEnd_apply p y⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, augMap_padicIntOneAddPEnd_apply p y⟩
  have hker : (LinearMap.range (augMap (padicIntOneAddPEnd p))).toAddSubgroup =
      (PadicInt.toZModPow (p := p) 1).toAddMonoidHom.ker := by
    rw [hrange, ← PadicInt.ker_toZModPow]
    rfl
  let ecoinv : coinvariants (padicIntOneAddPEnd p) ≃+ ZMod (p ^ 1) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (PadicInt.toZModPow (p := p) 1).toAddMonoidHom
        (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) 1)))
  have hfin_inv : Finite (invariants (padicIntOneAddPEnd p)) := by
    rw [hinv_bot]
    infer_instance
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
  have hcard_coinv : Nat.card (coinvariants (padicIntOneAddPEnd p)) = p := by
    rw [Nat.card_congr ecoinv.toEquiv, Nat.card_zmod, pow_one]
  refine ⟨hinf, hinv_bot, hfin_inv, Finite.of_equiv (ZMod (p ^ 1)) ecoinv.symm.toEquiv,
    hcard_inv, hcard_coinv, ?_⟩
  rw [hcard_inv, hcard_coinv]
  exact hp.out.one_lt.ne

@[simp]
theorem herbrandQuotient_padicIntOneAddPEnd (p : ℕ) [Fact p.Prime] :
    herbrandQuotient (padicIntOneAddPEnd p) = 1 / (p : ℚ) := by
  obtain ⟨-, -, -, -, hI, hC, -⟩ := padicInt_infinite_counterexample p
  rw [herbrandQuotient, hI, hC, Nat.cast_one]

end InfinitePadicSharpness

/-! ### 3. Topological Generator Invariants & Coinvariants on Procyclic Group Modules -/

section TopologicalGenerator

/-- The `R`-linear endomorphism `m ↦ γ • m` induced by `γ ∈ Γ`. -/
@[expose] def smulEnd (R : Type*) [CommRing R] {Γ : Type*} [Monoid Γ] (γ : Γ) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M] : M →ₗ[R] M where
  toFun m := γ • m
  map_add' := smul_add γ
  map_smul' r m := smul_comm γ r m

@[simp]
theorem smulEnd_apply (R : Type*) [CommRing R] {Γ : Type*} [Monoid Γ] (γ : Γ) (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M] (m : M) :
    smulEnd R γ M m = γ • m := rfl

/-- The `ℤ`-linear endomorphism `m ↦ γ • m` on an additive commutative `Γ`-module `M`. -/
abbrev intSmulEnd {Γ : Type*} [Monoid Γ] (γ : Γ) (M : Type*) [AddCommGroup M]
    [DistribMulAction Γ M] : M →ₗ[ℤ] M := smulEnd ℤ γ M

/-- The full `Γ`-augmentation `R`-submodule spanned by `{g • m - m | g ∈ Γ, m ∈ M}`. -/
@[expose] def groupAugSubmodule (R : Type*) [CommRing R] (Γ : Type*) [Monoid Γ] (M : Type*)
    [AddCommGroup M] [Module R M] [DistribMulAction Γ M] : Submodule R M :=
  Submodule.span R {x : M | ∃ (g : Γ) (m : M), g • m - m = x}

/-- **Topological-generator invariance principle**: on any `T₁` continuous `Γ`-module `M`, an
element is fixed by `Γ` if and only if it is fixed by a topological generator `γ`. -/
theorem forall_smul_eq_self_iff_topGen {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [T1Space M] [DistribMulAction Γ M] [ContinuousSMul Γ M] (m : M) :
    (∀ g : Γ, g • m = m) ↔ γ • m = m := by
  refine ⟨fun h ↦ h γ, fun hγm g ↦ ?_⟩
  let S : Subgroup Γ := MulAction.stabilizer Γ m
  have hS_closed : IsClosed (S : Set Γ) :=
    isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have hle : Subgroup.closure ({γ} : Set Γ) ≤ S :=
    (Subgroup.closure_le S).mpr (Set.singleton_subset_iff.mpr hγm)
  exact (hγ ▸ Subgroup.topologicalClosure_minimal _ hle hS_closed) (Subgroup.mem_top g)

/-- On a discrete continuous `Γ`-module `M`, every `g • m - m` lies in `range(γ - id)`. -/
theorem smul_sub_self_mem_range_augMap (R : Type*) [CommRing R] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) {M : Type*} [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction Γ M]
    [SMulCommClass Γ R M] [ContinuousSMul Γ M] (g : Γ) (m : M) :
    g • m - m ∈ LinearMap.range (augMap (smulEnd R γ M)) := by
  let I := LinearMap.range (augMap (smulEnd R γ M))
  have hcl : ∀ h ∈ Subgroup.closure ({γ} : Set Γ), ∀ x : M, h • x - x ∈ I := by
    intro h hh
    refine Subgroup.closure_induction (fun y hy x ↦ ?_) (fun x ↦ ?_)
      (fun y z _ _ ihy ihz x ↦ ?_) (fun y _ ihy x ↦ ?_) hh
    · rw [Set.mem_singleton_iff.mp hy]
      exact ⟨x, rfl⟩
    · rw [one_smul, sub_self]
      exact I.zero_mem
    · have hd : (y * z) • x - x = (y • (z • x) - z • x) + (z • x - x) := by
        rw [mul_smul]
        abel
      rw [hd]
      exact I.add_mem (ihy (z • x)) (ihz x)
    · have hi : y⁻¹ • x - x = -(y • (y⁻¹ • x) - y⁻¹ • x) := by rw [smul_inv_smul, neg_sub]
      rw [hi]
      exact I.neg_mem (ihy (y⁻¹ • x))
  let Cm : Set Γ := {x : Γ | x • m - m ∈ I}
  have hCm_closed : IsClosed Cm :=
    (isClosed_discrete (I : Set M)).preimage
      ((continuous_id.smul continuous_const).sub continuous_const)
  have hmem : g ∈ (Subgroup.closure ({γ} : Set Γ)).topologicalClosure := hγ ▸ Subgroup.mem_top g
  exact closure_minimal (fun h hh ↦ hcl h hh m) hCm_closed hmem

/-- **Equality of full `Γ`-augmentation submodule and `(γ - 1)M`** on discrete continuous
modules. -/
theorem groupAugSubmodule_eq_range_augMap (R : Type*) [CommRing R] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (M : Type*) [AddCommGroup M]
    [Module R M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction Γ M]
    [SMulCommClass Γ R M] [ContinuousSMul Γ M] :
    groupAugSubmodule R Γ M = LinearMap.range (augMap (smulEnd R γ M)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨g, m, rfl⟩
    exact smul_sub_self_mem_range_augMap R hγ g m
  · obtain ⟨m, rfl⟩ := hx
    exact Submodule.subset_span ⟨γ, m, rfl⟩

end TopologicalGenerator

/-! ### 4. Continuous Cohomology of Procyclic and `ℤ_p`-Groups -/

section ProcyclicCohomology

/-- **Identification `H⁰(Γ, M) ≃+ M^γ`** for any topological group `Γ` topologically generated by
`γ` and any `T₁` continuous `Γ`-module `M`. -/
@[expose]
def H0TopGenAddEquiv {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [T1Space M] [DistribMulAction Γ M] [ContinuousSMul Γ M] :
    H0 Γ M ≃+ invariants (intSmulEnd γ M) where
  toFun x := ⟨x.1, mem_invariants_iff.mpr ((FixedPoints.mem_addSubgroup Γ M x.1).mp x.2 γ)⟩
  invFun y := ⟨y.1, (FixedPoints.mem_addSubgroup Γ M y.1).mpr
    ((forall_smul_eq_self_iff_topGen hγ y.1).mpr (mem_invariants_iff.mp y.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_H0TopGenAddEquiv_apply {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {γ : Γ} (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (M : Type*)
    [AddCommGroup M] [TopologicalSpace M] [T1Space M] [DistribMulAction Γ M] [ContinuousSMul Γ M]
    (x : H0 Γ M) : (H0TopGenAddEquiv hγ M x : M) = x.1 := rfl

/-- Evaluation of continuous `1`-cocycles at `γ` into `coinvariants (intSmulEnd γ M)`. -/
@[expose] def evalZ1 {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (γ : Γ) (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction Γ M] :
    Z1 Γ M →+ coinvariants (intSmulEnd γ M) where
  toFun c := coinvariantsMk (intSmulEnd γ M) ((c : Γ → M) γ)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

/-- **Evaluation homomorphism `H¹_cont(Γ, M) →+ M_γ`** sending `[c]` to `[c(γ)]`. -/
@[expose] def evalH1 {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (γ : Γ) (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction Γ M] [ContinuousSMul Γ M] :
    H1 Γ M →+ coinvariants (intSmulEnd γ M) :=
  QuotientAddGroup.lift ((B1 Γ M).addSubgroupOf (Z1 Γ M)) (evalZ1 γ M) fun c hc ↦ by
    rw [AddSubgroup.mem_addSubgroupOf, mem_B1_iff] at hc
    obtain ⟨m, hm⟩ := hc
    exact coinvariantsMk_eq_zero_iff.mpr ⟨m, hm γ⟩

@[simp]
theorem evalH1_mk {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (γ : Γ) (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction Γ M] [ContinuousSMul Γ M]
    (c : Z1 Γ M) :
    evalH1 γ M (c : H1 Γ M) = coinvariantsMk (intSmulEnd γ M) ((c : Γ → M) γ) := rfl

/-- **Injectivity of `evalH1 : H¹_cont(Γ, M) →+ M_γ`** on `T₁` continuous `Γ`-modules. -/
theorem evalH1_injective {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M] [DistribMulAction Γ M]
    [ContinuousSMul Γ M] : Injective (evalH1 γ M) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [AddMonoidHom.mem_ker, evalH1_mk, coinvariantsMk_eq_zero_iff] at hx
    obtain ⟨m, hm⟩ := hx
    have hd0 : d0 Γ M m ∈ Z1 Γ M :=
      mem_Z1_iff.mpr ⟨continuous_d0_apply m, d1_apply_eq_zero_iff.mp (d1_comp_d0_apply m)⟩
    have hc : (c : Γ → M) = d0 Γ M m :=
      eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top c.2 hd0 hγ
        (Set.eqOn_singleton.mpr ((d0_apply m γ).trans hm).symm)
    rw [AddSubgroup.mem_bot, H1pi_eq_zero_iff, hc]
    exact d0_mem_B1 m

/-- Explicit continuous `1`-cocycle lift on `Multiplicative ℤ_[p]` with prescribed value at `1`. -/
theorem exists_mem_Z1_padicInt_apply_ofAdd_one (p : ℕ) [hp : Fact p.Prime] {M : Type*}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (Multiplicative ℤ_[p]) M] [ContinuousSMul (Multiplicative ℤ_[p]) M]
    (hM : IsAddPGroup p M) (m₀ : M) :
    ∃ c : Z1 (Multiplicative ℤ_[p]) M,
      (c : Multiplicative ℤ_[p] → M) (Multiplicative.ofAdd 1) = m₀ := by
  let γ : Multiplicative ℤ_[p] := Multiplicative.ofAdd 1
  have hstab_open : IsOpen ((MulAction.stabilizer (Multiplicative ℤ_[p]) m₀ : Subgroup _) :
      Set (Multiplicative ℤ_[p])) :=
    (isOpen_discrete ({m₀} : Set M)).preimage (continuous_id.smul continuous_const)
  obtain ⟨k₁, hk₁⟩ := exists_padicIntLevel_le (p := p) ⟨_, hstab_open⟩
  obtain ⟨k₂, hk₂⟩ := hM m₀
  let N : ℕ := k₁ + k₂ + 1
  let S : ℕ → M := fun n ↦ ∑ i ∈ Finset.range n, γ ^ i • m₀
  have hS_add (a b : ℕ) : S (a + b) = S a + γ ^ a • S b := by
    simp only [S, Finset.sum_range_add, Finset.smul_sum, pow_add, mul_smul]
  have hfix_S (g : Multiplicative ℤ_[p]) (hg : g ∈ padicIntLevel p k₁) (b : ℕ) :
      g • S b = S b := by
    simp only [S, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_smul, mul_comm, mul_smul, show g • m₀ = m₀ from hk₁ hg]
  have hpow_mem (t : ℕ) : γ ^ (t * p ^ k₁) ∈ padicIntLevel p k₁ := by
    rw [mem_padicIntLevel_iff]
    have hto : (γ ^ (t * p ^ k₁)).toAdd = ((t * p ^ k₁ : ℕ) : ℤ_[p]) := by simp [γ]
    rw [hto, Nat.cast_mul, Nat.cast_pow]
    exact dvd_mul_left _ _
  have hS_mul (t : ℕ) : S (t * p ^ k₁) = t • S (p ^ k₁) := by
    induction t with
    | zero => simp [S]
    | succ t ih => rw [Nat.succ_mul, hS_add, ih, hfix_S _ (hpow_mem t), succ_nsmul]
  have hS_pN : S (p ^ N) = 0 := by
    have hN : p ^ N = p ^ (k₂ + 1) * p ^ k₁ := by
      rw [show N = (k₂ + 1) + k₁ by omega, pow_add]
    rw [hN, hS_mul, pow_succ', mul_nsmul]
    simp only [S, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [smul_comm (p ^ k₂) p, ← smul_comm (γ ^ i) (p ^ k₂), hk₂, smul_zero, smul_zero]
  have hS_mod (q r : ℕ) : S (p ^ N * q + r) = S r := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hN : p ^ N = p ^ (k₂ + 1) * p ^ k₁ := by
        rw [show N = (k₂ + 1) + k₁ by omega, pow_add]
      rw [show p ^ N * (q + 1) + r = p ^ N + (p ^ N * q + r) by ring, hS_add, hS_pN, zero_add,
        hfix_S _ (hN ▸ hpow_mem (p ^ (k₂ + 1))), ih]
  let r : Multiplicative ℤ_[p] → ℕ := fun x ↦ (PadicInt.toZModPow N x.toAdd).val
  let f : Multiplicative ℤ_[p] → M := fun x ↦ S (r x)
  have hf_cont : Continuous f := by
    have hstep : Continuous (fun z : ZMod (p ^ N) ↦ S z.val) := continuous_of_discreteTopology
    exact hstep.comp ((PadicInt.continuous_toZModPow N).comp continuous_toAdd)
  have hx_smul (x : Multiplicative ℤ_[p]) (b : ℕ) : x • S b = γ ^ r x • S b := by
    have hmem : x * (γ ^ r x)⁻¹ ∈ padicIntLevel p k₁ := by
      rw [mem_padicIntLevel_iff]
      have hker : PadicInt.toZModPow N (x * (γ ^ r x)⁻¹).toAdd = 0 := by
        have hto : (x * (γ ^ r x)⁻¹).toAdd = x.toAdd - (r x : ℤ_[p]) := by
          simp [γ, sub_eq_add_neg]
        rw [hto, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      have hdvdN : (p : ℤ_[p]) ^ N ∣ (x * (γ ^ r x)⁻¹).toAdd := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
        exact hker
      exact (pow_dvd_pow (p : ℤ_[p]) (by omega : k₁ ≤ N)).trans hdvdN
    calc x • S b = (γ ^ r x * (x * (γ ^ r x)⁻¹)) • S b := by rw [mul_comm, inv_mul_cancel_right]
      _ = γ ^ r x • ((x * (γ ^ r x)⁻¹) • S b) := mul_smul _ _ _
      _ = γ ^ r x • S b := by rw [hfix_S _ hmem b]
  have hf_coc : groupCohomology.IsCocycle₁ f := fun x y ↦ by
    have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
    have hr_mul : r (x * y) = (r x + r y) % p ^ N := by
      simp only [r, toAdd_mul, map_add, ZMod.val_add]
    calc f (x * y) = S ((r x + r y) % p ^ N) := congrArg S hr_mul
      _ = S (p ^ N * ((r x + r y) / p ^ N) + (r x + r y) % p ^ N) := (hS_mod _ _).symm
      _ = S (r x + r y) := congrArg S (Nat.div_add_mod (r x + r y) (p ^ N))
      _ = S (r x) + γ ^ r x • S (r y) := hS_add (r x) (r y)
      _ = x • f y + f x := by rw [← hx_smul x (r y), add_comm]
  refine ⟨⟨f, mem_Z1_iff.mpr ⟨hf_cont, hf_coc⟩⟩, ?_⟩
  have hr1 : r γ = 1 := by
    simp only [r, γ, toAdd_ofAdd, map_one]
    exact ZMod.val_one'' (Nat.one_lt_pow (by omega : N ≠ 0) hp.out.one_lt).ne'
  change S (r γ) = m₀
  rw [hr1]
  simp [S]

/-- **Canonical coinvariant isomorphism `H¹_cont(ℤ_p, M) ≃+ M_γ`** for discrete `p`-primary `M`. -/
@[expose] noncomputable def H1PadicIntAddEquiv (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Multiplicative ℤ_[p]) M]
    [ContinuousSMul (Multiplicative ℤ_[p]) M] (hM : IsAddPGroup p M) :
    H1 (Multiplicative ℤ_[p]) M ≃+
      coinvariants (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p])) M) :=
  AddEquiv.ofBijective (evalH1 (Multiplicative.ofAdd (1 : ℤ_[p])) M)
    ⟨evalH1_injective (topologicallyGenerates_ofAdd_one_padicInt p) M, fun q ↦ by
      obtain ⟨m₀, rfl⟩ := coinvariantsMk_surjective _ q
      obtain ⟨c, hc⟩ := exists_mem_Z1_padicInt_apply_ofAdd_one p hM m₀
      exact ⟨(c : H1 (Multiplicative ℤ_[p]) M), by rw [evalH1_mk, hc]⟩⟩

@[simp]
theorem H1PadicIntAddEquiv_mk (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Multiplicative ℤ_[p]) M]
    [ContinuousSMul (Multiplicative ℤ_[p]) M] (hM : IsAddPGroup p M)
    (c : Z1 (Multiplicative ℤ_[p]) M) :
    H1PadicIntAddEquiv p M hM (c : H1 (Multiplicative ℤ_[p]) M) =
      coinvariantsMk (intSmulEnd (Multiplicative.ofAdd (1 : ℤ_[p])) M)
        ((c : Multiplicative ℤ_[p] → M) (Multiplicative.ofAdd 1)) := by
  change evalH1 (Multiplicative.ofAdd (1 : ℤ_[p])) M (c : H1 (Multiplicative ℤ_[p]) M) = _
  exact evalH1_mk _ _ c

/-- **Canonical coinvariant isomorphism `H¹_cont(Γ, M) ≃+ M_γ`** for any profinite pro-`p` group
`Γ` topologically generated by a non-torsion element `γ` and discrete `p`-primary `M`. -/
@[expose] noncomputable def H1ProPProcyclicAddEquiv {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    (hΓ : IsProP p Γ) {γ : Γ}
    (hgen : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (hfin : ¬ IsOfFinOrder γ)
    (M : Type*) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (hM : IsAddPGroup p M) :
    H1 Γ M ≃+ coinvariants (intSmulEnd γ M) :=
  AddEquiv.ofBijective (evalH1 γ M) ⟨evalH1_injective hgen M, fun q ↦ by
    obtain ⟨m₀, rfl⟩ := coinvariantsMk_surjective _ q
    let e : Multiplicative ℤ_[p] ≃ₜ* Γ := hΓ.padicPowEquiv hgen hfin
    have he1 : e (Multiplicative.ofAdd 1) = γ := by
      rw [IsProP.padicPowEquiv_apply, toAdd_ofAdd]
      simp
    let actZ : DistribMulAction (Multiplicative ℤ_[p]) M :=
      DistribMulAction.compHom M (e : Multiplicative ℤ_[p] →* Γ)
    have hcontZ : @ContinuousSMul (Multiplicative ℤ_[p]) M actZ.toSMul _ _ :=
      ⟨(continuous_smul (M := Γ) (X := M)).comp
        ((e.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    obtain ⟨cZ, hcZ⟩ := @exists_mem_Z1_padicInt_apply_ofAdd_one p _ M _ _ _ actZ hcontZ hM m₀
    let fΓ : Γ → M := fun g ↦ (cZ : Multiplicative ℤ_[p] → M) (e.symm g)
    have hfΓ_cont : Continuous fΓ := (mem_Z1_iff.mp cZ.2).1.comp e.symm.continuous
    have hfΓ_coc : groupCohomology.IsCocycle₁ fΓ := fun g k ↦ by
      dsimp only [fΓ]
      rw [map_mul, (mem_Z1_iff.mp cZ.2).2 (e.symm g) (e.symm k)]
      change e (e.symm g) • fΓ k + fΓ g = g • fΓ k + fΓ g
      rw [e.apply_symm_apply]
    let cΓ : Z1 Γ M := ⟨fΓ, mem_Z1_iff.mpr ⟨hfΓ_cont, hfΓ_coc⟩⟩
    refine ⟨(cΓ : H1 Γ M), ?_⟩
    rw [evalH1_mk]
    have hval : (cΓ : Γ → M) γ = m₀ := by
      change (cZ : Multiplicative ℤ_[p] → M) (e.symm γ) = m₀
      rw [e.symm_apply_eq.mpr he1.symm, hcZ]
    rw [hval]⟩

/-- **Exact `p`-cohomological dimension `cd_p(Γ) = 1`** for every profinite pro-`p` group `Γ`
topologically generated by an element of infinite order. -/
theorem cohomologicalDimensionAt_eq_one_of_isProP_procyclic {p : ℕ} [hp : Fact p.Prime]
    {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] (hΓ : IsProP p Γ) {γ : Γ}
    (hgen : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (hfin : ¬ IsOfFinOrder γ) :
    cohomologicalDimensionAt.{u} p Γ = 1 := by
  obtain ⟨e⟩ := freeProP.nonempty_continuousMulEquiv_of_not_isOfFinOrder
    (X := PUnit.{u + 1}) hΓ hgen hfin
  have hle : cohomologicalDimensionAt.{u} p Γ ≤ 1 := by
    rw [cohomologicalDimensionAt_congr e]
    exact freeProP.cohomologicalDimensionAt_le_one hp.out.ne_zero
  have hge : (1 : ℕ∞) ≤ cohomologicalDimensionAt.{u} p Γ := by
    rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) from rfl,
      hΓ.le_cohomologicalDimensionAt_iff_nontrivial_cohomFp 0]
    refine (rank_pos_iff_nontrivial (R := ZMod p)).mp (pos_iff_ne_zero.mpr ?_)
    rw [hΓ.rank_cohomFp_one]
    intro h0
    have hsub : Subsingleton Γ := topologicalGeneratorRank_eq_zero_iff.mp h0
    have hone : IsOfFinOrder (1 : Γ) := isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩
    exact hfin (hsub.elim γ 1 ▸ hone)
  exact le_antisymm hle hge

/-- **Exact `p`-cohomological dimension `cd_p(ℤ_p) = 1`** of `Multiplicative ℤ_[p]`. -/
@[simp]
theorem cohomologicalDimensionAt_multiplicative_padicInt (p : ℕ) [Fact p.Prime] :
    cohomologicalDimensionAt.{0} p (Multiplicative ℤ_[p]) = 1 := by
  refine cohomologicalDimensionAt_eq_one_of_isProP_procyclic (isProP_multiplicative_padicInt p)
    (topologicallyGenerates_ofAdd_one_padicInt p) fun hfin ↦ ?_
  obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hcast : ((n : ℕ) : ℤ_[p]) = 0 := by
    simpa using congrArg Multiplicative.toAdd hn
  exact hn_pos.ne' (Nat.cast_injective (R := ℤ_[p]) hcast)

/-- Transporting pro-`p` structure and topological generation along
`κ : Γ ≃ₜ* Multiplicative ℤ_[p]`. -/
theorem proP_topGen_of_equiv_padicInt {p : ℕ} [Fact p.Prime] {Γ : Type u}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (κ : Γ ≃ₜ* Multiplicative ℤ_[p]) :
    IsProP p Γ ∧
      (Subgroup.closure ({κ.symm (Multiplicative.ofAdd 1)} : Set Γ)).topologicalClosure = ⊤ ∧
      ¬ IsOfFinOrder (κ.symm (Multiplicative.ofAdd 1)) := by
  let γ : Γ := κ.symm (Multiplicative.ofAdd 1)
  refine ⟨(isProP_multiplicative_padicInt p).of_surjective κ.symm.toMonoidHom κ.symm.continuous
    κ.symm.surjective, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    let K : Subgroup (Multiplicative ℤ_[p]) :=
      ((Subgroup.closure ({γ} : Set Γ)).topologicalClosure).comap κ.symm.toMonoidHom
    have hK_closed : IsClosed (K : Set (Multiplicative ℤ_[p])) :=
      ((Subgroup.closure ({γ} : Set Γ)).isClosed_topologicalClosure).preimage κ.symm.continuous
    have h1K : Multiplicative.ofAdd (1 : ℤ_[p]) ∈ K :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_singleton γ))
    have htop_le :
        (Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ_[p])} : Set _)).topologicalClosure ≤ K :=
      Subgroup.topologicalClosure_minimal _
        ((Subgroup.closure_le K).mpr (Set.singleton_subset_iff.mpr h1K)) hK_closed
    have hx : κ x ∈ K :=
      htop_le ((topologicallyGenerates_ofAdd_one_padicInt p) ▸ Subgroup.mem_top (κ x))
    simpa [K] using hx
  · intro hf
    have hf' : IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ_[p])) := by
      simpa [γ] using κ.toMonoidHom.isOfFinOrder hf
    obtain ⟨n, hn_pos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp hf'
    have hcast : ((n : ℕ) : ℤ_[p]) = 0 := by
      simpa using congrArg Multiplicative.toAdd hn
    exact hn_pos.ne' (Nat.cast_injective (R := ℤ_[p]) hcast)

/-- Any topological group isomorphic to `Multiplicative ℤ_[p]` has `cd_p(Γ) = 1`. -/
theorem cohomologicalDimensionAt_eq_one_of_equiv_padicInt {p : ℕ} [Fact p.Prime] {Γ : Type u}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (κ : Γ ≃ₜ* Multiplicative ℤ_[p]) : cohomologicalDimensionAt.{u} p Γ = 1 := by
  have : CompactSpace Γ := κ.toHomeomorph.symm.compactSpace
  have : TotallyDisconnectedSpace Γ := ⟨fun s _ hs x hx y hy ↦
    κ.injective ((TotallyDisconnectedSpace.isTotallyDisconnected_univ (κ '' s)
      (Set.subset_univ _) (hs.image κ κ.continuous.continuousOn)) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩
  obtain ⟨hΓ, hgen, hfin⟩ := proP_topGen_of_equiv_padicInt κ
  exact cohomologicalDimensionAt_eq_one_of_isProP_procyclic hΓ hgen hfin

theorem cohomologicalDimensionLE_one_of_equiv_padicInt {p : ℕ} [Fact p.Prime] {Γ : Type u}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (κ : Γ ≃ₜ* Multiplicative ℤ_[p]) : CohomologicalDimensionLE.{u} p Γ 1 :=
  (cohomologicalDimensionAt_le_iff p Γ 1).mp
    (cohomologicalDimensionAt_eq_one_of_equiv_padicInt κ).le

/-- **Vanishing `H²_cont(Γ, M) = 0`** for torsion-free procyclic pro-`p` `Γ` and discrete
`p`-primary `M`. -/
theorem subsingleton_H2_of_isProP_procyclic {p : ℕ} [Fact p.Prime] {Γ : Type u} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    (hΓ : IsProP p Γ) {γ : Γ}
    (hgen : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (hfin : ¬ IsOfFinOrder γ)
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (hM : IsAddPGroup p M) :
    Subsingleton (H2 Γ M) :=
  ((cohomologicalDimensionAt_le_iff p Γ 1).mp
    (cohomologicalDimensionAt_eq_one_of_isProP_procyclic hΓ hgen hfin).le).subsingleton_H2 M hM

/-- **All-degree vanishing `Hⁱ_cont(Γ, M) = 0` for `i ≥ 2`** on discrete `p`-primary modules. -/
theorem subsingleton_continuousCohomology_of_isProP_procyclic {p : ℕ} [Fact p.Prime] {Γ : Type u}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] (hΓ : IsProP p Γ) {γ : Γ}
    (hgen : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤) (hfin : ¬ IsOfFinOrder γ)
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction Γ M] [ContinuousSMul Γ M] (hM : IsAddPGroup p M) {i : ℕ} (hi : 1 < i) :
    Subsingleton (continuousCohomology i (ofDiscreteModule ℤ Γ M)) :=
  cohomologicalDimensionLE_iff.mp
    ((cohomologicalDimensionAt_le_iff p Γ 1).mp
      (cohomologicalDimensionAt_eq_one_of_isProP_procyclic hΓ hgen hfin).le) M hM i hi

/-- **Vanishing `H²_cont(ℤ_p, M) = 0`** for every discrete `p`-primary `Multiplicative ℤ_[p]`-module
`M`. -/
theorem subsingleton_H2_multiplicative_padicInt (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (Multiplicative ℤ_[p]) M]
    [ContinuousSMul (Multiplicative ℤ_[p]) M] (hM : IsAddPGroup p M) :
    Subsingleton (H2 (Multiplicative ℤ_[p]) M) :=
  (cohomologicalDimensionLE_one_of_equiv_padicInt (ContinuousMulEquiv.refl _)).subsingleton_H2 M hM

/-- For any `ℤ_p`-extension `L / K` (`[IsZpExtension p K L]`), `cd_p(Gal(L/K)) = 1`. -/
theorem cohomologicalDimensionAt_galois_of_isZpExtension (p : ℕ) [Fact p.Prime] (K L : Type u)
    [Field K] [Field L] [Algebra K L] [IsZpExtension p K L] :
    cohomologicalDimensionAt.{u} p Gal(L/K) = 1 :=
  cohomologicalDimensionAt_eq_one_of_equiv_padicInt
    (IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)).some

end ProcyclicCohomology

end PaperLib.Iwasawa.ProcyclicBase

end
