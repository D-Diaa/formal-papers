/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Satake

/-!
# Endoscopic Coroot-Kernel Subsystems and Restriction of Root Involutions

Given a root pairing `P : RootPairing ι R M N` and an additive group homomorphism
`χ : P.corootSpan ℤ →+ A` on the integral coroot lattice `Q^∨` valued in an arbitrary abelian group
`A` (including torsion groups such as `ℤ / mℤ` or `ℚ / ℤ` modeling semisimple torus elements), the
kernel subset of root indices `P.endoscopicSet χ := {i : ι | χ (P.corootLatticeMem i) = 0}` is
always symmetric and, whenever `P` is crystallographic, reflection-closed
(`RootPairing.isReflectionClosed_endoscopicSet`). Over a linearly ordered field, `P.endoscopicSet χ`
canonically carries an induced root system `P.endoscopicSubsystem χ` with an injective Weyl group
homomorphism into `P.weylGroup`.

We further establish the restriction theory of root involutions (`RootPairing.IsRootInvolution`)
and normal involutions (`RootPairing.IsNormalInvolution`) to arbitrary `σ`-stable reflection-closed
subsystems `P.subsystem hΨ hCompl`, prove compatibility of restricted roots and restricted-root
`ℤ`-lattices, show that both `σ`-fixed (`χ ∘ σ^∨ = χ`) and `σ`-anti-fixed (`χ ∘ σ^∨ = -χ`) coroot
characters cut out `σ`-stable endoscopic root sets, and prove that split involutions whose compact
simple roots lie in `P.endoscopicSet χ` have all `σ`-fixed roots inside `P.endoscopicSet χ`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `RootPairing.corootLatticeMem`: embeds `P.coroot i` into the integral coroot lattice
  `P.corootSpan ℤ`.
- `RootPairing.corootLatticeAut`: additive automorphism of `P.corootSpan ℤ` induced by
  `g : P.Aut`.
- `RootPairing.endoscopicSet`: endoscopic coroot-kernel root subset `{i : ι | χ (αᵢ^∨) = 0}`.
- `RootPairing.endoscopicSubsystem`, `RootPairing.endoscopicWeylGroupHom`: induced endoscopic root
  system and canonical Weyl group homomorphism over a linearly ordered field.
- `RootPairing.restrictInvolutionToSubsystem`: restriction of a root involution `σ : P.Aut` to a
  `σ`-stable closed subsystem `P.subsystem hΨ hCompl`.
- `RootPairing.a2EndoscopicChar`: explicit rational coroot-lattice character on type `A₂` cutting
  out a proper nonempty endoscopic subsystem.

## Main results

- `RootPairing.coweightEquiv_mem_corootSpan`, `RootPairing.corootLatticeAut_corootLatticeMem`:
  invariance of `P.corootSpan ℤ` under `P.Aut` and root-involution action on `corootLatticeMem`.
- `RootPairing.isSymmetricSet_endoscopicSet`, `RootPairing.isReflectionClosed_endoscopicSet`,
  `RootPairing.endoscopicWeylGroupHom_injective`: symmetry, crystallographic reflection-closure,
  and Weyl group injectivity of endoscopic subsystems.
- `RootPairing.endoscopicSet_invariant_of_corootLatticeAut_eq`,
  `RootPairing.endoscopicSet_invariant_of_corootLatticeAut_neg`,
  `RootPairing.Base.fixedRoots_subset_endoscopicSet_of_isSplitInvolution`: `σ`-stability under fixed
  or anti-fixed characters and containment of `σ`-fixed roots for split involutions.
- `RootPairing.isRootInvolution_restrictInvolutionToSubsystem`,
  `RootPairing.isNormalInvolution_restrictInvolutionToSubsystem`,
  `RootPairing.coe_subsystem_restrictedRoot`, `RootPairing.subsystem_mem_fixedRoots_iff`,
  `RootPairing.map_subsystem_restrictedRootSpan_le`: preservation of root/normal involutions and
  compatibility of restricted roots and their `ℤ`-lattices under subsystem restriction.
- `RootPairing.isRootInvolution_negAut`, `RootPairing.isNormalInvolution_negAut`,
  `RootPairing.nonempty_and_ne_univ_a2EndoscopicSet`: universal normality of `-id_P` (when `2 ≠ 0`)
  and concrete type-`A₂` proper nonempty endoscopic subsystem with normal restricted involution.

## References

- Robert E. Kottwitz, *Stable trace formula: Cuspidal tempered terms*, Duke Mathematical Journal
  (1984), `doi:10.1215/s0012-7094-84-05129-9`.
- Robert P. Langlands and Diana Shelstad, *On the definition of transfer factors*, Mathematische
  Annalen (1987), `doi:10.1007/bf01458070`.
- Armand Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer,
  1991, `doi:10.1007/978-1-4612-0941-6`.
- Nicolas Bourbaki, *Lie Groups and Lie Algebras: Chapters 4–6*, Springer, 2002,
  `doi:10.1007/978-3-540-89394-3`.

## Tags

root system, endoscopic subsystem, coroot lattice, root involution, normal involution,
restricted roots
-/

public section

namespace RootPairing

open Function Module Set Submodule

noncomputable section

/-! ### 1. Coroot-lattice characters and endoscopic root subsets -/

section EndoscopicSet

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The `i`-th coroot `P.coroot i` viewed inside the integral coroot lattice `P.corootSpan ℤ`. -/
@[expose] def corootLatticeMem (i : ι) : P.corootSpan ℤ :=
  ⟨P.coroot i, subset_span ⟨i, rfl⟩⟩

@[simp, grind =]
theorem coe_corootLatticeMem (i : ι) : (P.corootLatticeMem i : N) = P.coroot i :=
  rfl

/-- Every automorphism `g : P.Aut` preserves `P.corootSpan ℤ` via `g.coweightEquiv`. -/
theorem coweightEquiv_mem_corootSpan (g : P.Aut) {y : N} (hy : y ∈ P.corootSpan ℤ) :
    g.coweightEquiv y ∈ P.corootSpan ℤ := by
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun n u _ hu ↦ by rw [map_zsmul]; exact zsmul_mem hu n) hy
  obtain ⟨i, rfl⟩ := hz
  change g.toHom.coweightMap (P.coroot i) ∈ P.corootSpan ℤ
  rw [Hom.coroot_coweightMap_apply P P i g.toHom]
  exact subset_span ⟨g.indexEquiv.symm i, rfl⟩

/-- Additive automorphism of `P.corootSpan ℤ` induced by `g : P.Aut`. -/
@[expose] def corootLatticeAut (g : P.Aut) : P.corootSpan ℤ ≃+ P.corootSpan ℤ where
  toFun y := ⟨g.coweightEquiv y.1, P.coweightEquiv_mem_corootSpan g y.2⟩
  invFun y := ⟨g⁻¹.coweightEquiv y.1, P.coweightEquiv_mem_corootSpan g⁻¹ y.2⟩
  left_inv y := Subtype.ext <| by
    change (g * g⁻¹).coweightEquiv y.1 = y.1
    simp
  right_inv y := Subtype.ext <| by
    change (g⁻¹ * g).coweightEquiv y.1 = y.1
    simp
  map_add' x y := Subtype.ext (map_add g.coweightEquiv x.1 y.1)

@[simp, grind =]
theorem coe_corootLatticeAut_apply (g : P.Aut) (y : P.corootSpan ℤ) :
    (P.corootLatticeAut g y : N) = g.coweightEquiv y.1 :=
  rfl

/-- For a root involution `σ`, `P.corootLatticeAut σ` sends `corootLatticeMem i` to
`corootLatticeMem (σ i)`. -/
theorem corootLatticeAut_corootLatticeMem {σ : P.Aut} (hσ : P.IsRootInvolution σ) (i : ι) :
    P.corootLatticeAut σ (P.corootLatticeMem i) = P.corootLatticeMem (σ.indexEquiv i) :=
  Subtype.ext (hσ.coweightEquiv_coroot i)

/-- The **endoscopic root subset** `{i : ι | χ (αᵢ^∨) = 0}` cut out by an additive character
`χ : P.corootSpan ℤ →+ A` into an abelian group `A`. -/
@[expose] def endoscopicSet {A : Type*} [AddCommGroup A] (χ : P.corootSpan ℤ →+ A) : Set ι :=
  {i : ι | χ (P.corootLatticeMem i) = 0}

@[simp, grind =]
theorem mem_endoscopicSet_iff {A : Type*} [AddCommGroup A] {χ : P.corootSpan ℤ →+ A} {i : ι} :
    i ∈ P.endoscopicSet χ ↔ χ (P.corootLatticeMem i) = 0 :=
  Iff.rfl

@[simp]
theorem endoscopicSet_zero (A : Type*) [AddCommGroup A] :
    P.endoscopicSet (0 : P.corootSpan ℤ →+ A) = univ := by
  ext
  simp

@[simp]
theorem endoscopicSet_neg {A : Type*} [AddCommGroup A] (χ : P.corootSpan ℤ →+ A) :
    P.endoscopicSet (-χ) = P.endoscopicSet χ := by
  ext i
  simp [mem_endoscopicSet_iff]

/-- Every endoscopic coroot-kernel subset `P.endoscopicSet χ` is symmetric (`-i ∈ Ψ` when
`i ∈ Ψ`). -/
theorem isSymmetricSet_endoscopicSet {A : Type*} [AddCommGroup A] (χ : P.corootSpan ℤ →+ A) :
    P.IsSymmetricSet (P.endoscopicSet χ) :=
  isSymmetricSet_iff.mpr fun i hi ↦ by
    rw [mem_endoscopicSet_iff] at hi ⊢
    have hneg : P.corootLatticeMem (P.reflectionPerm i i) = -P.corootLatticeMem i :=
      Subtype.ext <| by
        rw [coe_corootLatticeMem, P.coroot_reflectionPerm, P.coreflection_apply_self,
          Submodule.coe_neg, coe_corootLatticeMem]
    rw [hneg, map_neg, hi, neg_zero]

/-- **Crystallographic reflection-closure of endoscopic root sets**: in any crystallographic root
pairing `P`, `P.endoscopicSet χ` is closed under root reflections for every additive character
`χ : P.corootSpan ℤ →+ A`. -/
theorem isReflectionClosed_endoscopicSet [P.IsCrystallographic] {A : Type*} [AddCommGroup A]
    (χ : P.corootSpan ℤ →+ A) : P.IsReflectionClosed (P.endoscopicSet χ) := by
  have : P.flip.IsValuedIn ℤ := ⟨fun i j ↦ P.exists_value j i⟩
  refine isReflectionClosed_iff.mpr fun i hi j hj ↦ ?_
  rw [mem_endoscopicSet_iff] at hi hj ⊢
  have hrefl : P.corootLatticeMem (P.reflectionPerm i j) =
      P.corootLatticeMem j - P.flip.pairingIn ℤ j i • P.corootLatticeMem i :=
    Subtype.ext <| by
      change P.coroot (P.reflectionPerm i j) = P.coroot j - P.flip.pairingIn ℤ j i • P.coroot i
      rw [P.coroot_reflectionPerm]
      exact P.flip.reflection_apply_root' ℤ
  rw [hrefl, map_sub, map_zsmul, hi, hj, smul_zero, sub_zero]

/-- If `χ` is invariant under `P.corootLatticeAut σ` for a root involution `σ`, then
`P.endoscopicSet χ` is `σ`-stable. -/
theorem endoscopicSet_invariant_of_corootLatticeAut_eq {A : Type*} [AddCommGroup A]
    {σ : P.Aut} (hσ : P.IsRootInvolution σ) {χ : P.corootSpan ℤ →+ A}
    (hχ : ∀ y : P.corootSpan ℤ, χ (P.corootLatticeAut σ y) = χ y) :
    ∀ ⦃i : ι⦄, i ∈ P.endoscopicSet χ → σ.indexEquiv i ∈ P.endoscopicSet χ := fun i hi ↦ by
  rw [mem_endoscopicSet_iff, ← P.corootLatticeAut_corootLatticeMem hσ i, hχ]
  exact hi

/-- If `χ` is anti-invariant (`χ (σ^∨ y) = -χ y`) under a root involution `σ`, then
`P.endoscopicSet χ` is `σ`-stable. -/
theorem endoscopicSet_invariant_of_corootLatticeAut_neg {A : Type*} [AddCommGroup A]
    {σ : P.Aut} (hσ : P.IsRootInvolution σ) {χ : P.corootSpan ℤ →+ A}
    (hχ : ∀ y : P.corootSpan ℤ, χ (P.corootLatticeAut σ y) = -χ y) :
    ∀ ⦃i : ι⦄, i ∈ P.endoscopicSet χ → σ.indexEquiv i ∈ P.endoscopicSet χ := fun i hi ↦ by
  rw [mem_endoscopicSet_iff, ← P.corootLatticeAut_corootLatticeMem hσ i, hχ, hi, neg_zero]

end EndoscopicSet

section OrderedFieldSubsystem

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [Finite ι] [P.IsCrystallographic]

/-- **Endoscopic root subsystem** induced on `(P.subrootSpan K Ψ, P.subcorootSpan K Ψ)` for
`Ψ = P.endoscopicSet χ` over a linearly ordered field `K`. -/
@[expose] def endoscopicSubsystem {A : Type*} [AddCommGroup A] (χ : P.corootSpan ℤ →+ A) :
    RootPairing (P.endoscopicSet χ) K
      (P.subrootSpan K (P.endoscopicSet χ)) (P.subcorootSpan K (P.endoscopicSet χ)) :=
  P.subsystem (P.isReflectionClosed_endoscopicSet χ)
    (P.isPerfectCompl_subrootSpan_subcorootSpan_of_linearOrder (P.endoscopicSet χ))

/-- Canonical Weyl group embedding `(P.endoscopicSubsystem χ).weylGroup →* P.weylGroup`. -/
@[expose] def endoscopicWeylGroupHom {A : Type*} [AddCommGroup A] (χ : P.corootSpan ℤ →+ A) :
    (P.endoscopicSubsystem χ).weylGroup →* P.weylGroup :=
  P.subsystemWeylGroupHom (P.isReflectionClosed_endoscopicSet χ)
    (P.isPerfectCompl_subrootSpan_subcorootSpan_of_linearOrder (P.endoscopicSet χ))

/-- Injectivity of `P.endoscopicWeylGroupHom χ`. -/
theorem endoscopicWeylGroupHom_injective {A : Type*} [AddCommGroup A] (χ : P.corootSpan ℤ →+ A) :
    Injective (P.endoscopicWeylGroupHom χ) :=
  P.subsystemWeylGroupHom_injective (P.isReflectionClosed_endoscopicSet χ)
    (P.isPerfectCompl_subrootSpan_subcorootSpan_of_linearOrder (P.endoscopicSet χ))

end OrderedFieldSubsystem

/-! ### 2. Compact/fixed root containment for split involutions -/

namespace Base

/-- If `σ` is a split involution relative to `b` whose compact simple roots `b.compactSimpleSet σ`
lie in `P.endoscopicSet χ`, then every `σ`-fixed root lies in `P.endoscopicSet χ`. -/
theorem fixedRoots_subset_endoscopicSet_of_isSplitInvolution
    {ι R M N A : Type*} [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup A]
    {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] (b : P.Base)
    {σ : P.Aut} (hsplit : b.IsSplitInvolution σ) {χ : P.corootSpan ℤ →+ A}
    (hcompact : b.compactSimpleSet σ ⊆ P.endoscopicSet χ) :
    P.fixedRoots σ ⊆ P.endoscopicSet χ := by
  intro j hj
  rw [(b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit).1] at hj
  have hsub : b.compactSimpleSet σ ⊆ (b.support : Set ι) :=
    fun _ hk ↦ (b.mem_compactSimpleSet.mp hk).1
  have hcor : P.coroot j ∈ span ℤ (P.coroot '' b.compactSimpleSet σ) :=
    (b.coroot_mem_span_int_iff_mem_leviSet hsub).mpr hj
  have hmono : span ℤ (P.coroot '' b.compactSimpleSet σ) ≤ P.corootSpan ℤ :=
    span_mono (image_subset_range P.coroot _)
  let ιSub : span ℤ (P.coroot '' b.compactSimpleSet σ) →+ P.corootSpan ℤ :=
    (Submodule.inclusion hmono).toAddMonoidHom
  refine Submodule.span_induction
    (p := fun z hz ↦ (χ.comp ιSub) ⟨z, hz⟩ = 0)
    (fun z hz ↦ ?_) (map_zero (χ.comp ιSub))
    (fun u v hu hv ihu ihv ↦ by
      change (χ.comp ιSub) (⟨u, hu⟩ + ⟨v, hv⟩) = 0
      rw [map_add, ihu, ihv, add_zero])
    (fun n u hu ihu ↦ by
      change (χ.comp ιSub) (n • ⟨u, hu⟩) = 0
      rw [map_zsmul, ihu, smul_zero])
    hcor
  obtain ⟨k, hk, rfl⟩ := hz
  exact hcompact hk

end Base

/-! ### 3. Restriction of root and normal involutions to closed subsystems -/

section SubsystemInvolution

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
  {Ψ : Set ι} (hΨ : P.IsReflectionClosed Ψ)
  (hCompl : P.toLinearMap.IsPerfectCompl (P.subrootSpan R Ψ) (P.subcorootSpan R Ψ))

/-- **Restriction of a root involution `σ : P.Aut` to a `σ`-stable closed subsystem**
`P.subsystem hΨ hCompl`. -/
@[expose] def restrictInvolutionToSubsystem {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) :
    (P.subsystem hΨ hCompl).Aut :=
  have hroot : ∀ {x : M}, x ∈ P.subrootSpan R Ψ → σ.weightEquiv x ∈ P.subrootSpan R Ψ := by
    intro x hx
    rw [subrootSpan_def] at hx ⊢
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact smul_mem _ c hu) hx
    obtain ⟨i, hi, rfl⟩ := hz
    rw [Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P i σ.toHom]
    exact subset_span ⟨σ.indexEquiv i, hσΨ hi, rfl⟩
  have hcoroot : ∀ {y : N}, y ∈ P.subcorootSpan R Ψ → σ.coweightEquiv y ∈ P.subcorootSpan R Ψ := by
    intro y hy
    rw [subcorootSpan_def] at hy ⊢
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact smul_mem _ c hu) hy
    obtain ⟨i, hi, rfl⟩ := hz
    rw [hσ.coweightEquiv_coroot i]
    exact subset_span ⟨σ.indexEquiv i, hσΨ hi, rfl⟩
  { weightMap := σ.weightEquiv.toLinearMap.restrict (fun _ hx ↦ hroot hx)
    coweightMap := σ.coweightEquiv.toLinearMap.restrict (fun _ hy ↦ hcoroot hy)
    indexEquiv :=
      { toFun i := ⟨σ.indexEquiv i.1, hσΨ i.2⟩
        invFun i := ⟨σ.indexEquiv i.1, hσΨ i.2⟩
        left_inv i := Subtype.ext (hσ.indexEquiv_apply_self i.1)
        right_inv i := Subtype.ext (hσ.indexEquiv_apply_self i.1) }
    weight_coweight_transpose := by
      ext ⟨y, hy⟩ ⟨x, hx⟩
      change (P.subsystem hΨ hCompl).toLinearMap
          ⟨σ.weightEquiv x, hroot hx⟩ ⟨y, hy⟩ =
        (P.subsystem hΨ hCompl).toLinearMap ⟨x, hx⟩
          ⟨σ.coweightEquiv y, hcoroot hy⟩
      rw [subsystem_toLinearMap_apply, subsystem_toLinearMap_apply]
      exact σ.toLinearMap_weightEquiv x y
    root_weightMap := by
      ext i
      change σ.weightEquiv ((P.subsystem hΨ hCompl).root i : M) =
        ((P.subsystem hΨ hCompl).root ⟨σ.indexEquiv i.1, hσΨ i.2⟩ : M)
      rw [coe_subsystem_root, coe_subsystem_root, Equiv.weightEquiv_apply]
      exact Hom.root_weightMap_apply P P i.1 σ.toHom
    coroot_coweightMap := by
      ext i
      change σ.coweightEquiv ((P.subsystem hΨ hCompl).coroot i : N) =
        ((P.subsystem hΨ hCompl).coroot ⟨σ.indexEquiv i.1, hσΨ i.2⟩ : N)
      rw [coe_subsystem_coroot, coe_subsystem_coroot]
      exact hσ.coweightEquiv_coroot i.1
    bijective_weightMap := Involutive.bijective fun x ↦ Subtype.ext (hσ.weightEquiv_apply_self x.1)
    bijective_coweightMap :=
      Involutive.bijective fun y ↦ Subtype.ext (hσ.coweightEquiv_apply_self y.1) }

@[simp, grind =]
theorem coe_restrictInvolutionToSubsystem_indexEquiv {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) (i : Ψ) :
    ((P.restrictInvolutionToSubsystem hΨ hCompl hσ hσΨ).indexEquiv i : ι) = σ.indexEquiv i.1 :=
  rfl

@[grind =]
theorem coe_restrictInvolutionToSubsystem_weightEquiv {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) (x : P.subrootSpan R Ψ) :
    ((P.restrictInvolutionToSubsystem hΨ hCompl hσ hσΨ).weightEquiv x : M) = σ.weightEquiv x.1 :=
  rfl

@[grind =]
theorem coe_restrictInvolutionToSubsystem_coweightEquiv {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) (y : P.subcorootSpan R Ψ) :
    ((P.restrictInvolutionToSubsystem hΨ hCompl hσ hσΨ).coweightEquiv y : N) =
      σ.coweightEquiv y.1 :=
  rfl

/-- The restricted automorphism `P.restrictInvolutionToSubsystem` is a root involution on
`P.subsystem hΨ hCompl`. -/
theorem isRootInvolution_restrictInvolutionToSubsystem {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) :
    (P.subsystem hΨ hCompl).IsRootInvolution
      (P.restrictInvolutionToSubsystem hΨ hCompl hσ hσΨ) := by
  rw [isRootInvolution_iff, sq]
  refine Equiv.weightHom_injective (P.subsystem hΨ hCompl) <| LinearEquiv.ext fun x ↦ Subtype.ext ?_
  let θΨ := P.restrictInvolutionToSubsystem hΨ hCompl hσ hσΨ
  change (θΨ.weightEquiv (θΨ.weightEquiv x) : M) = x.1
  rw [coe_restrictInvolutionToSubsystem_weightEquiv,
    coe_restrictInvolutionToSubsystem_weightEquiv, hσ.weightEquiv_apply_self]

/-- **Normality preservation under subsystem restriction**: if `σ` is a normal root involution on
`P`, then its restriction to any `σ`-stable closed subsystem `P.subsystem hΨ hCompl` is normal. -/
theorem isNormalInvolution_restrictInvolutionToSubsystem {σ : P.Aut} (hσ : P.IsNormalInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) :
    (P.subsystem hΨ hCompl).IsNormalInvolution
      (P.restrictInvolutionToSubsystem hΨ hCompl ((P.isNormalInvolution_def σ).mp hσ).1 hσΨ) := by
  obtain ⟨hσ_inv, hσ_norm⟩ := (P.isNormalInvolution_def σ).mp hσ
  rw [isNormalInvolution_def]
  refine ⟨P.isRootInvolution_restrictInvolutionToSubsystem hΨ hCompl hσ_inv hσΨ, fun i ⟨k, hk⟩ ↦ ?_⟩
  have hkM := congrArg Subtype.val hk
  rw [Submodule.coe_add, coe_subsystem_root, coe_subsystem_root,
    coe_subsystem_root, coe_restrictInvolutionToSubsystem_indexEquiv] at hkM
  exact hσ_norm i.1 ⟨k.1, hkM⟩

/-- Restricted roots of `(P.subsystem hΨ hCompl, θ_Ψ)` coerce in `M` to `P.restrictedRoot σ i.1`. -/
@[simp, grind =]
theorem coe_subsystem_restrictedRoot {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) (i : Ψ) :
    ((P.subsystem hΨ hCompl).restrictedRoot
      (P.restrictInvolutionToSubsystem hΨ hCompl hσ hσΨ) i : M) = P.restrictedRoot σ i.1 := by
  rw [restrictedRoot_def, restrictedRoot_def, Submodule.coe_sub,
    coe_subsystem_root, coe_subsystem_root, coe_restrictInvolutionToSubsystem_indexEquiv]

/-- Fixed-root membership in `P.subsystem hΨ hCompl` agrees with `P.fixedRoots σ`. -/
theorem subsystem_mem_fixedRoots_iff {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) (i : Ψ) :
    i ∈ (P.subsystem hΨ hCompl).fixedRoots
      (P.restrictInvolutionToSubsystem hΨ hCompl hσ hσΨ) ↔ i.1 ∈ P.fixedRoots σ := by
  rw [mem_fixedRoots, mem_fixedRoots, Subtype.ext_iff,
    coe_restrictInvolutionToSubsystem_indexEquiv]

/-- The `ℤ`-lattice spanned by restricted roots of `(P.subsystem hΨ hCompl, θ_Ψ)` embeds into the
`ℤ`-lattice spanned by restricted roots of `(P, σ)`. -/
theorem map_subsystem_restrictedRootSpan_le {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (hσΨ : ∀ ⦃i : ι⦄, i ∈ Ψ → σ.indexEquiv i ∈ Ψ) :
    Submodule.map ((P.subrootSpan R Ψ).subtype.restrictScalars ℤ)
      (span ℤ (range ((P.subsystem hΨ hCompl).restrictedRoot
        (P.restrictInvolutionToSubsystem hΨ hCompl hσ hσΨ)))) ≤
      span ℤ (range (P.restrictedRoot σ)) := by
  rw [Submodule.map_span_le]
  rintro _ ⟨i, rfl⟩
  exact subset_span ⟨i.1, (P.coe_subsystem_restrictedRoot hΨ hCompl hσ hσΨ i).symm⟩

end SubsystemInvolution

/-! ### 4. Universal normality of `-id_P` and type `A₂` endoscopic involution witness -/

section NegAutAndWitness

/-- The central negation automorphism `P.negAut = -id_P` is a root involution on `P`. -/
theorem isRootInvolution_negAut {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) :
    P.IsRootInvolution P.negAut :=
  P.isRootInvolution_iff.mpr P.negAut_sq

/-- Whenever `2 ≠ 0` in `R`, the central negation automorphism `P.negAut = -id_P` is a normal root
involution on `P`. -/
theorem isNormalInvolution_negAut {ι R M N : Type*} [CommRing R] [NeZero (2 : R)]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) :
    P.IsNormalInvolution P.negAut := by
  rw [isNormalInvolution_def]
  refine ⟨P.isRootInvolution_negAut, fun i ⟨k, hk⟩ ↦ P.ne_zero k ?_⟩
  rw [negAut_indexEquiv_apply, root_reflectionPerm, reflection_apply_self, add_neg_cancel] at hk
  exact hk

open TauCeti

/-- Explicit coroot-lattice character on the rational root system of type `A₂` pairing coroots with
`α₁ + 2 α₂`, vanishing on `α₁^∨` while taking value `3` on `α₂^∨`. -/
@[expose] def a2EndoscopicChar :
    ((DynkinType.A 2).rationalRootSystem (by decide)).corootSpan ℤ →+ ℚ :=
  let ht : (DynkinType.A 2).Valid := by decide
  let P := (DynkinType.A 2).rationalRootSystem ht
  let α₁ := (DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  let α₂ := (DynkinType.A 2).simpleIndex ht ⟨1, by decide⟩
  (P.toLinearMap (P.root α₁ + (2 : ℚ) • P.root α₂)).toAddMonoidHom.comp
    (P.corootSpan ℤ).subtype.toAddMonoidHom

/-- In type `A₂`, `P.endoscopicSet a2EndoscopicChar` is a proper nonempty endoscopic root subset
stabilized by `P.negAut`, whose induced endoscopic subsystem inherits a normal root involution. -/
theorem nonempty_and_ne_univ_a2EndoscopicSet :
    let P := (DynkinType.A 2).rationalRootSystem (by decide)
    let Ψ := P.endoscopicSet a2EndoscopicChar
    let hΨ := P.isReflectionClosed_endoscopicSet a2EndoscopicChar
    let hCompl := P.isPerfectCompl_subrootSpan_subcorootSpan_of_linearOrder Ψ
    let hinv := P.endoscopicSet_invariant_of_corootLatticeAut_neg P.isRootInvolution_negAut
      (χ := a2EndoscopicChar) (fun y ↦ by
        change a2EndoscopicChar ⟨P.negAut.coweightEquiv y.1, _⟩ = -a2EndoscopicChar y
        have hneg : (⟨P.negAut.coweightEquiv y.1,
            P.coweightEquiv_mem_corootSpan P.negAut y.2⟩ : P.corootSpan ℤ) = -y :=
          Subtype.ext (P.negAut_coweightEquiv_apply y.1)
        rw [hneg, map_neg])
    Ψ.Nonempty ∧ Ψ ≠ univ ∧
      (P.subsystem hΨ hCompl).IsNormalInvolution
        (P.restrictInvolutionToSubsystem hΨ hCompl P.isRootInvolution_negAut hinv) := by
  let ht : (DynkinType.A 2).Valid := by decide
  let P := (DynkinType.A 2).rationalRootSystem ht
  let b := (DynkinType.A 2).rationalBase ht
  let i₀ : Fin (DynkinType.A 2).rank := ⟨0, by decide⟩
  let i₁ : Fin (DynkinType.A 2).rank := ⟨1, by decide⟩
  let α₁ := (DynkinType.A 2).simpleIndex ht i₀
  let α₂ := (DynkinType.A 2).simpleIndex ht i₁
  have hpair (a bIdx : Fin (DynkinType.A 2).rank) :
      P.pairing ((DynkinType.A 2).simpleIndex ht a) ((DynkinType.A 2).simpleIndex ht bIdx) =
        algebraMap ℤ ℚ (CartanMatrix.A 2 a bIdx) := by
    have h := (b.algebraMap_cartanMatrixIn_apply (S := ℤ)
      ((DynkinType.A 2).simpleSupportEquiv ht a)
      ((DynkinType.A 2).simpleSupportEquiv ht bIdx)).symm
    change P.pairing (((DynkinType.A 2).simpleSupportEquiv ht a : b.support) : _)
      (((DynkinType.A 2).simpleSupportEquiv ht bIdx : b.support) : _) =
      algebraMap ℤ ℚ (b.cartanMatrix ((DynkinType.A 2).simpleSupportEquiv ht a)
        ((DynkinType.A 2).simpleSupportEquiv ht bIdx)) at h
    rw [(DynkinType.A 2).cartanMatrix_rationalBase ht a bIdx, DynkinType.cartanMatrix_A 2] at h
    simpa only [DynkinType.coe_simpleSupportEquiv] using h
  have hp00 : P.pairing α₁ α₁ = 2 := P.pairing_same α₁
  have hp10 : P.pairing α₂ α₁ = -1 := by
    rw [hpair i₁ i₀, show CartanMatrix.A 2 i₁ i₀ = -1 by decide]
    norm_num
  have hp01 : P.pairing α₁ α₂ = -1 := by
    rw [hpair i₀ i₁, show CartanMatrix.A 2 i₀ i₁ = -1 by decide]
    norm_num
  have hp11 : P.pairing α₂ α₂ = 2 := P.pairing_same α₂
  have hα₁_mem : α₁ ∈ P.endoscopicSet a2EndoscopicChar := by
    rw [mem_endoscopicSet_iff]
    change P.toLinearMap (P.root α₁ + (2 : ℚ) • P.root α₂) (P.coroot α₁) = 0
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      P.root_coroot_eq_pairing, P.root_coroot_eq_pairing, hp00, hp10]
    norm_num
  have hα₂_notMem : α₂ ∉ P.endoscopicSet a2EndoscopicChar := by
    rw [mem_endoscopicSet_iff]
    change P.toLinearMap (P.root α₁ + (2 : ℚ) • P.root α₂) (P.coroot α₂) ≠ 0
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      P.root_coroot_eq_pairing, P.root_coroot_eq_pairing, hp01, hp11]
    norm_num
  refine ⟨⟨α₁, hα₁_mem⟩, fun huniv ↦ hα₂_notMem (huniv ▸ mem_univ α₂),
    P.isNormalInvolution_restrictInvolutionToSubsystem _ _ P.isNormalInvolution_negAut _⟩

end NegAutAndWitness

end

end RootPairing
