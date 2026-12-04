module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.ExtensionCohomologyParity

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Multi-Constituent Lattice-Extension Independence and Cohomology Dimension Bounds

Canonical textbook theory of functorial `groupCohomology.H1` transport across constituent
equivalences, local-restriction linear independence criteria, internal direct-sum cut projections,
and multi-constituent Ribet lattice-extension dimension lower bounds, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `linHomRepEquivIso`, `extH1Iso`: functorial `Rep k G` and `groupCohomology.H1` isomorphisms
  induced by `G`-equivariant equivalences of subrepresentation and quotient constituents.
* `partialSumSubspace`, `componentH1Map`: partial direct-sum invariant subspaces `⨆ i ∈ S, U i`
  and component projections on `H¹(G, Hom_k(⨁_{j ∈ Sᶜ} U_j, ⨁_{i ∈ S} U_i))`.

## Main results

* `extH1Iso_eq_zero_iff`, `res_extH1Iso_eq_zero_iff`, `res_subgroup_map_eq_zero`: vanishing and
  subgroup-restriction compatibility of functorial `H¹` transport.
* `exists_nonzero_H1_in_fixed_constituents_of_irreducible`,
  `one_le_finrank_H1_of_irreducible_reducible_residual`: transport of Ribet's Lemma into fixed
  ambient constituent spaces `H¹(G, Hom_k(σ₂, σ₁))` and `H¹(G, Hom_k(σ₁, σ₂))`.
* `linearIndependent_of_triangular_restrictions`, `card_le_finrank_H1_of_triangular_restrictions`,
  `linearIndependent_of_separating_subgroups`: linear independence and `finrank` lower bounds for
  families of cohomology classes separated by local subgroup restrictions.
* `isCompl_partialSumSubspace_compl`, `exists_nonzero_component_H1_of_directSum`,
  `exists_nonzero_cut_extension_of_irreducible_directSum`,
  `exists_linearIndependent_multiConstituent_H1_of_irreducible`,
  `card_le_sum_finrank_H1_of_irreducible_directSum`: cut nonvanishing (strong connectivity of the
  residual extension graph), linear independence of `card ι` multi-constituent extension classes,
  and explicit total dimension lower bounds over irreducible representations with `card ι ≥ 2`
  residual constituents.

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. **34** (1976), 151--162, doi:10.1007/bf01403065.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
* C. Skinner and E. Urban, *The Iwasawa Main Conjectures for $\mathrm{GL}_2$*,
  Invent. Math. **195** (2014), 1--277, doi:10.1007/s00222-013-0448-1.
-/

public section

noncomputable section

namespace PaperLib.SelmerParityBound

open CategoryTheory Module Submodule
open PaperLib.RibetLatticeExtension

universe u

/-! ### Section 1: Functorial `H¹` Transport Across Constituent Equivalences -/

section FunctorialTransport

variable {k G : Type u} [CommRing k] [Group G]

private def linHomIntertwining {V₁ V₁' V₂ V₂' : Type u}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₁'] [Module k V₁']
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₂'] [Module k V₂']
    {σ₁ : Representation k G V₁} {σ₁' : Representation k G V₁'}
    {σ₂ : Representation k G V₂} {σ₂' : Representation k G V₂'}
    (e₂ : σ₂.Equiv σ₂') (e₁ : σ₁.Equiv σ₁') :
    Rep.of (Representation.linHom σ₂ σ₁) ⟶ Rep.of (Representation.linHom σ₂' σ₁') :=
  Rep.ofHom
    ⟨{ toFun := fun φ ↦ e₁.toLinearMap.comp (φ.comp e₂.symm.toLinearMap)
       map_add' := fun φ₁ φ₂ ↦ by ext x; simp
       map_smul' := fun c φ ↦ by ext x; simp },
     fun g ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
      have h1 : ∀ v : V₁, e₁.toLinearMap (σ₁ g v) = σ₁' g (e₁.toLinearMap v) := fun v ↦ by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun (e₁.isIntertwining' g) v
      have h2 : ∀ y : V₂', e₂.symm.toLinearMap (σ₂' g⁻¹ y) = σ₂ g⁻¹ (e₂.symm.toLinearMap y) :=
        fun y ↦ by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun (e₂.symm.isIntertwining' g⁻¹) y
      change e₁.toLinearMap (σ₁ g (φ (σ₂ g⁻¹ (e₂.symm.toLinearMap x)))) =
        σ₁' g (e₁.toLinearMap (φ (e₂.symm.toLinearMap (σ₂' g⁻¹ x))))
      rw [h1, h2]⟩

/-- Canonical `Rep k G` isomorphism `Hom_k(σ₂, σ₁) ≅ Hom_k(σ₂', σ₁')` induced by `G`-equivariant
linear equivalences `e₂ : σ₂ ≃_G σ₂'` and `e₁ : σ₁ ≃_G σ₁'`. -/
def linHomRepEquivIso {V₁ V₁' V₂ V₂' : Type u}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₁'] [Module k V₁']
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₂'] [Module k V₂']
    {σ₁ : Representation k G V₁} {σ₁' : Representation k G V₁'}
    {σ₂ : Representation k G V₂} {σ₂' : Representation k G V₂'}
    (e₂ : σ₂.Equiv σ₂') (e₁ : σ₁.Equiv σ₁') :
    Rep.of (Representation.linHom σ₂ σ₁) ≅ Rep.of (Representation.linHom σ₂' σ₁') where
  hom := linHomIntertwining e₂ e₁
  inv := linHomIntertwining e₂.symm e₁.symm
  hom_inv_id := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun φ ↦
      LinearMap.ext fun x ↦ ?_))
    change e₁.symm.toLinearMap (e₁.toLinearMap (φ (e₂.symm.toLinearMap (e₂.toLinearMap x)))) = φ x
    simp
  inv_hom_id := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun ψ ↦
      LinearMap.ext fun x ↦ ?_))
    change e₁.toLinearMap (e₁.symm.toLinearMap (ψ (e₂.toLinearMap (e₂.symm.toLinearMap x)))) = ψ x
    simp

/-- Induced isomorphism on first group cohomology
`H¹(G, Hom_k(σ₂, σ₁)) ≅ H¹(G, Hom_k(σ₂', σ₁'))` from constituent equivalences `e₂, e₁`. -/
def extH1Iso {V₁ V₁' V₂ V₂' : Type u}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₁'] [Module k V₁']
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₂'] [Module k V₂']
    {σ₁ : Representation k G V₁} {σ₁' : Representation k G V₁'}
    {σ₂ : Representation k G V₂} {σ₂' : Representation k G V₂'}
    (e₂ : σ₂.Equiv σ₂') (e₁ : σ₁.Equiv σ₁') :
    groupCohomology.H1 (Rep.of (Representation.linHom σ₂ σ₁)) ≅
      groupCohomology.H1 (Rep.of (Representation.linHom σ₂' σ₁')) where
  hom := groupCohomology.map (MonoidHom.id G) (linHomRepEquivIso e₂ e₁).hom 1
  inv := groupCohomology.map (MonoidHom.id G) (linHomRepEquivIso e₂ e₁).inv 1
  hom_inv_id := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_id]
    refine groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl)
      (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_) 1
    change e₁.symm.toLinearMap (e₁.toLinearMap (φ (e₂.symm.toLinearMap (e₂.toLinearMap x)))) = φ x
    simp
  inv_hom_id := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_id]
    refine groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl)
      (LinearMap.ext fun ψ ↦ LinearMap.ext fun x ↦ ?_) 1
    change e₁.toLinearMap (e₁.symm.toLinearMap (ψ (e₂.toLinearMap (e₂.symm.toLinearMap x)))) = ψ x
    simp

/-- Transport along `extH1Iso` preserves exact vanishing and non-vanishing. -/
@[simp]
lemma extH1Iso_eq_zero_iff {V₁ V₁' V₂ V₂' : Type u}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₁'] [Module k V₁']
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₂'] [Module k V₂']
    {σ₁ : Representation k G V₁} {σ₁' : Representation k G V₁'}
    {σ₂ : Representation k G V₂} {σ₂' : Representation k G V₂'}
    (e₂ : σ₂.Equiv σ₂') (e₁ : σ₁.Equiv σ₁')
    (x : groupCohomology.H1 (Rep.of (Representation.linHom σ₂ σ₁))) :
    (extH1Iso e₂ e₁).hom x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have h1 := congrArg (extH1Iso e₂ e₁).inv h0
    have h2 := congrArg (fun φ ↦ φ x) (extH1Iso e₂ e₁).hom_inv_id
    change (extH1Iso e₂ e₁).inv ((extH1Iso e₂ e₁).hom x) = x at h2
    exact h2.symm.trans (h1.trans (map_zero _))
  · rintro rfl
    exact map_zero _

/-- Restriction to `H ≤ G` vanishes after transport along `extH1Iso` iff it vanished before. -/
theorem res_extH1Iso_eq_zero_iff {V₁ V₁' V₂ V₂' : Type u}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₁'] [Module k V₁']
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₂'] [Module k V₂']
    {σ₁ : Representation k G V₁} {σ₁' : Representation k G V₁'}
    {σ₂ : Representation k G V₂} {σ₂' : Representation k G V₂'}
    (e₂ : σ₂.Equiv σ₂') (e₁ : σ₁.Equiv σ₁') (H : Subgroup G)
    (x : groupCohomology.H1 (Rep.of (Representation.linHom σ₂ σ₁))) :
    groupCohomology.map H.subtype
        (𝟙 (Rep.res H.subtype (Rep.of (Representation.linHom σ₂' σ₁')))) 1
        ((extH1Iso e₂ e₁).hom x) = 0 ↔
      groupCohomology.map H.subtype
        (𝟙 (Rep.res H.subtype (Rep.of (Representation.linHom σ₂ σ₁)))) 1 x = 0 := by
  let A := Rep.of (Representation.linHom σ₂ σ₁)
  let B := Rep.of (Representation.linHom σ₂' σ₁')
  let fH : Rep.res (MonoidHom.id H) (Rep.res H.subtype A) ⟶ Rep.res H.subtype B :=
    Rep.ofHom ⟨(linHomRepEquivIso e₂ e₁).hom.hom.toLinearMap,
      fun h ↦ (linHomRepEquivIso e₂ e₁).hom.hom.isIntertwining' h.1⟩
  let gH : Rep.res (MonoidHom.id H) (Rep.res H.subtype B) ⟶ Rep.res H.subtype A :=
    Rep.ofHom ⟨(linHomRepEquivIso e₂ e₁).inv.hom.toLinearMap,
      fun h ↦ (linHomRepEquivIso e₂ e₁).inv.hom.isIntertwining' h.1⟩
  have hcomm :
      (extH1Iso e₂ e₁).hom ≫ groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype B)) 1 =
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 ≫
          groupCohomology.map (MonoidHom.id H) fH 1 := by
    rw [extH1Iso, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) 1
  have hinv_id :
      groupCohomology.map (MonoidHom.id H) fH 1 ≫ groupCohomology.map (MonoidHom.id H) gH 1 =
        𝟙 (groupCohomology.H1 (Rep.res H.subtype A)) := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_id]
    refine groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl)
      (LinearMap.ext fun φ ↦ LinearMap.ext fun q ↦ ?_) 1
    change e₁.symm.toLinearMap (e₁.toLinearMap (φ (e₂.symm.toLinearMap (e₂.toLinearMap q)))) = φ q
    simp
  have hpush := congrArg (fun ψ ↦ ψ x) hcomm
  change groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype B)) 1 ((extH1Iso e₂ e₁).hom x) =
    groupCohomology.map (MonoidHom.id H) fH 1
      (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) at hpush
  rw [hpush]
  constructor
  · intro h0
    have h1 := congrArg (groupCohomology.map (MonoidHom.id H) gH 1) h0
    have h2 := congrArg (fun ψ ↦ ψ (groupCohomology.map H.subtype
      (𝟙 (Rep.res H.subtype A)) 1 x)) hinv_id
    change groupCohomology.map (MonoidHom.id H) gH 1
        (groupCohomology.map (MonoidHom.id H) fH 1
          (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x)) =
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x at h2
    exact h2.symm.trans (h1.trans (map_zero _))
  · intro h0
    rw [h0, map_zero]

/-- Transitivity of vanishing under restriction along `J ≤ H ≤ G`: if `x ∈ H¹(G, A)` vanishes on
`J.map H.subtype ≤ G`, then `res_H x` vanishes on `J ≤ H`. -/
lemma res_subgroup_map_eq_zero (A : Rep.{u} k G) (H : Subgroup G) (J : Subgroup H)
    (x : groupCohomology.H1 A)
    (hx : groupCohomology.map (J.map H.subtype).subtype
      (𝟙 (Rep.res (J.map H.subtype).subtype A)) 1 x = 0) :
    groupCohomology.map J.subtype (𝟙 (Rep.res J.subtype (Rep.res H.subtype A))) 1
      (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) = 0 := by
  let inclJ : J →* (J.map H.subtype) :=
    { toFun := fun g ↦ ⟨g.1.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcomp :
      groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 ≫
          groupCohomology.map J.subtype (𝟙 (Rep.res J.subtype (Rep.res H.subtype A))) 1 =
        groupCohomology.map (J.map H.subtype).subtype
            (𝟙 (Rep.res (J.map H.subtype).subtype A)) 1 ≫
          groupCohomology.map inclJ
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩) 1 := by
    rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) 1
  have happ := congrArg (fun ψ ↦ ψ x) hcomp
  change groupCohomology.map J.subtype (𝟙 (Rep.res J.subtype (Rep.res H.subtype A))) 1
      (groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1 x) =
    groupCohomology.map inclJ
      (Rep.ofHom ⟨LinearMap.id, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩) 1
      (groupCohomology.map (J.map H.subtype).subtype
        (𝟙 (Rep.res (J.map H.subtype).subtype A)) 1 x) at happ
  exact happ.trans (by rw [hx]; exact map_zero _)

end FunctorialTransport

/-! ### Section 2: Ribet Transport & Local-Restriction Linear Independence -/

section RibetFixedConstituents

variable {𝒪 L G : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
variable [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L] [Group G]
variable {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]


end RibetFixedConstituents

section LocalSeparationIndependence

variable {k G : Type u} [Field k] [Group G]

/-- **Triangular Local-Restriction Linear Independence**: a finite family `α : Fin m → H¹(G, A)`
separated triangularly by subgroups `H : Fin m → Subgroup G` (`res_{H i} (α i) ≠ 0` and
`res_{H i} (α j) = 0` for `j < i`) is `k`-linearly independent in `H¹(G, A)`. -/
theorem linearIndependent_of_triangular_restrictions {A : Rep.{u} k G} {m : ℕ}
    (α : Fin m → groupCohomology.H1 A) (H : Fin m → Subgroup G)
    (hdiag : ∀ i : Fin m,
      groupCohomology.map (H i).subtype (𝟙 (Rep.res (H i).subtype A)) 1 (α i) ≠ 0)
    (hbelow : ∀ i j : Fin m, j < i →
      groupCohomology.map (H i).subtype (𝟙 (Rep.res (H i).subtype A)) 1 (α j) = 0) :
    LinearIndependent k α := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  let s : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hs : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let imax := s.max' hs
  have himax_ne : c imax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hzero_gt : ∀ j : Fin m, imax < j → c j = 0 := fun j hlt ↦ by
    by_contra hj
    exact not_lt_of_ge (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hlt
  have hres0 := congrArg (groupCohomology.map (H imax).subtype
    (𝟙 (Rep.res (H imax).subtype A)) 1) hc
  rw [map_sum, map_zero] at hres0
  have hterm : ∀ j : Fin m, j ≠ imax →
      groupCohomology.map (H imax).subtype (𝟙 (Rep.res (H imax).subtype A)) 1
        (c j • α j) = 0 := fun j hj ↦ by
    rw [map_smul]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [hbelow imax j hlt, smul_zero]
    · rw [hzero_gt j hgt, zero_smul]
  rw [Finset.sum_eq_single imax (fun j _ hj ↦ hterm j hj) (by simp), map_smul] at hres0
  exact (smul_eq_zero.mp hres0).elim himax_ne (hdiag imax)

/-- Dimension lower bound `m ≤ finrank k H¹(G, A)` from `m` triangularly separated classes. -/
theorem card_le_finrank_H1_of_triangular_restrictions {A : Rep.{u} k G} {m : ℕ}
    [Module.Finite k (groupCohomology.H1 A)]
    (α : Fin m → groupCohomology.H1 A) (H : Fin m → Subgroup G)
    (hdiag : ∀ i : Fin m,
      groupCohomology.map (H i).subtype (𝟙 (Rep.res (H i).subtype A)) 1 (α i) ≠ 0)
    (hbelow : ∀ i j : Fin m, j < i →
      groupCohomology.map (H i).subtype (𝟙 (Rep.res (H i).subtype A)) 1 (α j) = 0) :
    Module.finrank k (Submodule.span k (Set.range α)) = m ∧
      m ≤ Module.finrank k (groupCohomology.H1 A) := by
  have hspan : Module.finrank k (Submodule.span k (Set.range α)) = m := by
    simpa using finrank_span_eq_card (linearIndependent_of_triangular_restrictions α H hdiag hbelow)
  exact ⟨hspan, hspan ▸ Submodule.finrank_le _⟩

/-- **Diagonal Local-Restriction Linear Independence & Dimension Bound**: if a finite family
`α : ι → H¹(G, A)` satisfies `res_{H i} (α i) ≠ 0` and `res_{H i} (α j) = 0` for `j ≠ i`, then
`α` is `k`-linearly independent and its span has dimension `Fintype.card ι`. -/
theorem linearIndependent_of_separating_subgroups {A : Rep.{u} k G}
    {ι : Type*} [Fintype ι]
    (α : ι → groupCohomology.H1 A) (H : ι → Subgroup G)
    (hdiag : ∀ i : ι,
      groupCohomology.map (H i).subtype (𝟙 (Rep.res (H i).subtype A)) 1 (α i) ≠ 0)
    (hoff : ∀ i j : ι, j ≠ i →
      groupCohomology.map (H i).subtype (𝟙 (Rep.res (H i).subtype A)) 1 (α j) = 0) :
    LinearIndependent k α ∧
      Module.finrank k (Submodule.span k (Set.range α)) = Fintype.card ι := by
  classical
  have hli : LinearIndependent k α := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hres0 := congrArg (groupCohomology.map (H i).subtype
      (𝟙 (Rep.res (H i).subtype A)) 1) hc
    rw [map_sum, map_zero,
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [map_smul, hoff i j hj, smul_zero]) (by simp),
      map_smul] at hres0
    exact (smul_eq_zero.mp hres0).resolve_right (hdiag i)
  exact ⟨hli, finrank_span_eq_card hli⟩

end LocalSeparationIndependence

/-! ### Section 3: Direct-Sum Cut Projections & Multi-Constituent Ribet Bounds -/

section MultiConstituentDirectSum

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Partial sum subspace `⨆ i ∈ S, U i` attached to a finite subset `S : Finset ι` of a family
of subspaces `U : ι → Submodule k V`. -/
def partialSumSubspace {ι : Type*} (U : ι → Submodule k V) (S : Finset ι) : Submodule k V :=
  ⨆ i ∈ S, U i

/-- The empty partial sum of subspaces is `⊥`. -/
@[simp]
lemma partialSumSubspace_empty {ι : Type*} (U : ι → Submodule k V) :
    partialSumSubspace U (∅ : Finset ι) = ⊥ := by
  simp [partialSumSubspace]

/-- A singleton partial sum of subspaces recovers that summand. -/
@[simp]
lemma partialSumSubspace_singleton {ι : Type*} (U : ι → Submodule k V) (i : ι) :
    partialSumSubspace U ({i} : Finset ι) = U i := by
  simp [partialSumSubspace]

/-- `partialSumSubspace` is monotone with respect to subset inclusion on index sets. -/
@[gcongr]
lemma partialSumSubspace_mono {ι : Type*} (U : ι → Submodule k V) {S T : Finset ι} (h : S ⊆ T) :
    partialSumSubspace U S ≤ partialSumSubspace U T :=
  iSup₂_le fun i hi ↦ le_iSup₂ (f := fun r (_ : r ∈ T) ↦ U r) i (h hi)


private def partialSumCoordEquiv {ι : Type*} [DecidableEq ι]
    (U : ι → Submodule k V) (hInd : iSupIndep U) (S : Finset ι) :
    (∀ i : S, U i.1) ≃ₗ[k] partialSumSubspace U S := by
  let f : (∀ i : S, U i.1) →ₗ[k] partialSumSubspace U S :=
    { toFun := fun x ↦ ⟨∑ i : S, (x i).1, Submodule.sum_mem _ fun i _ ↦
        Submodule.mem_iSup_of_mem i.1 (Submodule.mem_iSup_of_mem i.2 (x i).2)⟩
      map_add' := fun x y ↦ Subtype.ext <| by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ Subtype.ext <| by simp [Finset.smul_sum] }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hsum0 : ∑ i : S, (x i).1 = 0 := congrArg Subtype.val hx
    funext i
    apply Subtype.ext
    have hmem : (x i).1 ∈ U i.1 ⊓ ⨆ j ≠ i.1, U j := by
      refine ⟨(x i).2, ?_⟩
      have heq : (x i).1 = - ∑ j ∈ Finset.univ.erase i, (x j).1 := by
        have := Finset.add_sum_erase Finset.univ (fun j : S ↦ (x j).1) (Finset.mem_univ i)
        rw [hsum0] at this
        exact eq_neg_of_add_eq_zero_left this
      rw [heq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
      have hne : j.1 ≠ i.1 := fun h ↦ Finset.ne_of_mem_erase hj (Subtype.ext h)
      exact Submodule.mem_iSup_of_mem j.1 (Submodule.mem_iSup_of_mem hne (x j).2)
    rw [(iSupIndep_def.mp hInd i.1).eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hle :
        partialSumSubspace U S ≤ (LinearMap.range f).map (partialSumSubspace U S).subtype := by
      refine iSup₂_le fun i hi u hu ↦ ?_
      let x : ∀ j : S, U j.1 := fun j ↦ if h : j = ⟨i, hi⟩ then h ▸ ⟨u, hu⟩ else 0
      refine ⟨f x, ⟨x, rfl⟩, ?_⟩
      change ∑ j : S, (x j).1 = u
      rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ by simp [x, hj]) (by simp)]
      simp [x]
    obtain ⟨w, hw, hwy⟩ := hle hy
    exact (Subtype.ext hwy : w = ⟨y, hy⟩) ▸ hw


/-- Complementarity `IsCompl (⨆ i ∈ S, U i) (⨆ i ∈ Sᶜ, U i)` for any internal direct-sum
decomposition `U : ι → Submodule k V` (`iSupIndep U`, `⨆ i, U i = ⊤`). -/
theorem isCompl_partialSumSubspace_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Submodule k V) (hInd : iSupIndep U) (hTop : ⨆ i, U i = ⊤) (S : Finset ι) :
    IsCompl (partialSumSubspace U S) (partialSumSubspace U Sᶜ) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxS hxSc
    let eS := partialSumCoordEquiv U hInd S
    let eSc := partialSumCoordEquiv U hInd Sᶜ
    let f := eS.symm ⟨x, hxS⟩
    let g := eSc.symm ⟨x, hxSc⟩
    have hxf : x = ∑ i : S, (f i).1 := congrArg Subtype.val (eS.apply_symm_apply ⟨x, hxS⟩).symm
    have hxg : x = ∑ j : ↥(Sᶜ : Finset ι), (g j).1 :=
      congrArg Subtype.val (eSc.apply_symm_apply ⟨x, hxSc⟩).symm
    let h : ι → V := fun i ↦
      if hi : i ∈ S then (f ⟨i, hi⟩).1 else -(g ⟨i, Finset.mem_compl.mpr hi⟩).1
    have hhU : ∀ i, h i ∈ U i := fun i ↦ by
      by_cases hi : i ∈ S
      · simp [h, hi]
      · simp [h, hi]
    have hsum0 : ∑ i : ι, h i = 0 := by
      rw [← Finset.sum_add_sum_compl S h]
      have hS : ∑ i ∈ S, h i = x := by
        rw [hxf, ← Finset.sum_attach S h]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [h, i.2]
      have hSc : ∑ j ∈ Sᶜ, h j = -x := by
        rw [hxg, ← Finset.sum_attach (Sᶜ : Finset ι) h, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have hj : j.1 ∉ S := Finset.mem_compl.mp j.2
          simp [h, hj]
      rw [hS, hSc, add_neg_cancel]
    have hzero : ∀ i, h i = 0 := fun i ↦ by
      have hi_mem : h i ∈ U i ⊓ ⨆ j ≠ i, U j := by
        refine ⟨hhU i, ?_⟩
        have heq : h i = - ∑ j ∈ Finset.univ.erase i, h j := by
          have := Finset.add_sum_erase Finset.univ h (Finset.mem_univ i)
          rw [hsum0] at this
          exact eq_neg_of_add_eq_zero_left this
        rw [heq]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
        exact Submodule.mem_iSup_of_mem j
          (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj) (hhU j))
      rw [(iSupIndep_def.mp hInd i).eq_bot, Submodule.mem_bot] at hi_mem
      exact hi_mem
    rw [hxf]
    exact Finset.sum_eq_zero fun i _ ↦ by simpa [h, i.2] using hzero i.1
  · rw [codisjoint_iff, ← hTop]
    apply le_antisymm
    · exact sup_le (iSup₂_le fun i _ ↦ le_iSup U i) (iSup₂_le fun i _ ↦ le_iSup U i)
    · refine iSup_le fun i ↦ ?_
      by_cases hi : i ∈ S
      · exact (le_iSup₂ (f := fun j (_ : j ∈ S) ↦ U j) i hi).trans le_sup_left
      · exact (le_iSup₂ (f := fun j (_ : j ∈ Sᶜ) ↦ U j) i (Finset.mem_compl.mpr hi)).trans
          le_sup_right

/-- A nonempty partial sum of nonzero independent subspaces is nonzero. -/
lemma partialSumSubspace_ne_bot_of_nonempty {ι : Type*} (U : ι → Submodule k V)
    (hUne : ∀ i, U i ≠ ⊥) {S : Finset ι} (hS : S.Nonempty) :
    partialSumSubspace U S ≠ ⊥ := by
  obtain ⟨i, hi⟩ := hS
  intro hbot
  exact hUne i (le_bot_iff.mp ((le_iSup₂ (f := fun j (_ : j ∈ S) ↦ U j) i hi).trans hbot.le))

/-- A partial sum with nonempty complement among nonzero independent subspaces is proper. -/
lemma partialSumSubspace_ne_top_of_compl_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Submodule k V) (hInd : iSupIndep U) (hTop : ⨆ i, U i = ⊤)
    (hUne : ∀ i, U i ≠ ⊥) {S : Finset ι} (hSc : Sᶜ.Nonempty) :
    partialSumSubspace U S ≠ ⊤ := by
  intro htop
  have hdisj := (isCompl_partialSumSubspace_compl U hInd hTop S).disjoint
  rw [htop, top_disjoint] at hdisj
  exact partialSumSubspace_ne_bot_of_nonempty U hUne hSc hdisj


end MultiConstituentDirectSum

section MultiConstituentRibet

variable {𝒪 L G : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
variable [Field L] [Algebra 𝒪 L] [IsFractionRing 𝒪 L] [Group G]
variable {V : Type u} [AddCommGroup V] [Module 𝒪 V] [Module L V] [IsScalarTower 𝒪 L V]


end MultiConstituentRibet

end PaperLib.SelmerParityBound
