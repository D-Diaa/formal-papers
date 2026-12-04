/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Rat

/-!
# Topological Diagonal Conjugation Quotients and Subgroup Orbit Embeddings

Given a group `G`, a subgroup `H ≤ G`, and an index type `ι`, this module constructs the diagonal
`H`-conjugation setoid on `ι → G` and the intrinsic conjugation setoid on `ι → H`, together with
the induced orbit comparison map
`subgroupOrbitMap ι H : ConjOrbitQuotient ι H → SubgroupConjQuotient ι H`.

Purely algebraically, `subgroupOrbitMap ι H` is always injective and the preimage of its range
under the quotient projection `ι → G → SubgroupConjQuotient ι H` is precisely `{w | ∀ i, w i ∈ H}`.
When `G` is equipped with an arbitrary topology (with no topological-group axiom required),
`subgroupOrbitMap ι H` and its product pairing `q ↦ (QuotientGroup.mk 1, subgroupOrbitMap ι H q)`
are topological closed embeddings whenever `H` is closed in `G`; when `ι` is nonempty, closedness
of `H` is also necessary.

## Main definitions

* `PaperLib.TopologicalGroup.subgroupConjSetoid`: the diagonal `H`-conjugation setoid on `ι → G`.
* `PaperLib.TopologicalGroup.conjOrbitSetoid`: the intrinsic diagonal conjugation setoid on `ι → H`.
* `PaperLib.TopologicalGroup.SubgroupConjQuotient`: the quotient `(ι → G)` modulo diagonal
  `H`-conjugation.
* `PaperLib.TopologicalGroup.ConjOrbitQuotient`: the quotient `(ι → H)` modulo diagonal
  `H`-conjugation.
* `PaperLib.TopologicalGroup.subgroupOrbitMap`: the canonical map
  `ConjOrbitQuotient ι H → SubgroupConjQuotient ι H` induced by `(w : ι → H) ↦ (fun i ↦ (w i : G))`.

## Main results

* `PaperLib.TopologicalGroup.injective_subgroupOrbitMap`: unconditional injectivity of
  `subgroupOrbitMap ι H`.
* `PaperLib.TopologicalGroup.preimage_range_subgroupOrbitMap`: saturation of
  `{w : ι → G | ∀ i, w i ∈ H}` as the quotient preimage of `Set.range (subgroupOrbitMap ι H)`.
* `PaperLib.TopologicalGroup.isClosedEmbedding_subgroupOrbitMap`: if `IsClosed (H : Set G)`, then
  `subgroupOrbitMap ι H` is a closed embedding.
* `PaperLib.TopologicalGroup.isClosedEmbedding_subgroupOrbitMap_iff`: for nonempty `ι`,
  `Topology.IsClosedEmbedding (subgroupOrbitMap ι H) ↔ IsClosed (H : Set G)`.
* `PaperLib.TopologicalGroup.isClosedEmbedding_subgroupOrbitMap_bot`: for `T1Space G` (in
  particular Hausdorff `G`), `subgroupOrbitMap ι (⊥ : Subgroup G)` is a closed embedding.
* `PaperLib.TopologicalGroup.isClosed_singleton_quotientGroup_one_iff`:
  `IsClosed ({(QuotientGroup.mk 1 : G ⧸ H)} : Set (G ⧸ H)) ↔ IsClosed (H : Set G)`.
* `PaperLib.TopologicalGroup.injective_quotientGroupOne_prod_subgroupOrbitMap`,
  `PaperLib.TopologicalGroup.isClosedEmbedding_quotientGroupOne_prod_subgroupOrbitMap`:
  unconditional injectivity and, when `IsClosed (H : Set G)`, closed embedding of
  `fun q ↦ (QuotientGroup.mk (1 : G), subgroupOrbitMap ι H q)` into
  `(G ⧸ H) × SubgroupConjQuotient ι H`.

## References

* N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann, Paris;
  Addison-Wesley, Reading, MA, 1966, Chapter I & Chapter III.
* R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989 (ISBN 3-88538-006-4).
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000
  (ISBN 0-13-181629-2).
* A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis Press,
  2008 (DOI: `10.2991/978-94-91216-35-0`).
-/

public section

open Set Topology

universe u v

namespace PaperLib.TopologicalGroup

section ConjugationQuotients

variable {G : Type u} [Group G]

/-- The diagonal `H`-conjugation setoid on `ι → G`: `w₁` and `w₂` are equivalent iff there exists
`h : H` conjugating `w₁ i` to `w₂ i` simultaneously for all `i : ι`. -/
@[expose]
def subgroupConjSetoid (ι : Type v) (H : Subgroup G) : Setoid (ι → G) where
  r w₁ w₂ := ∃ h : H, (fun i ↦ (h : G) * w₁ i * (h : G)⁻¹) = w₂
  iseqv :=
    ⟨fun _ ↦ ⟨1, by ext i; simp⟩,
     fun ⟨h, hw⟩ ↦ ⟨h⁻¹, by
       ext i
       have hi := congrFun hw i
       simp [← hi, mul_assoc]⟩,
     fun ⟨h₁, hw₁⟩ ⟨h₂, hw₂⟩ ↦ ⟨h₂ * h₁, by
       ext i
       have h1i := congrFun hw₁ i
       have h2i := congrFun hw₂ i
       simp [← h2i, ← h1i, mul_assoc]⟩⟩

/-- Equivalence characterization for `subgroupConjSetoid ι H`. -/
theorem subgroupConjSetoid_r_iff (ι : Type v) (H : Subgroup G) (w₁ w₂ : ι → G) :
    (subgroupConjSetoid ι H).r w₁ w₂ ↔ ∃ h : H, (fun i ↦ (h : G) * w₁ i * (h : G)⁻¹) = w₂ :=
  Iff.rfl

/-- The intrinsic diagonal conjugation setoid on `ι → H` for an arbitrary group `H`. -/
@[expose]
def conjOrbitSetoid (ι : Type v) (H : Type u) [Group H] : Setoid (ι → H) where
  r w₁ w₂ := ∃ h : H, (fun i ↦ h * w₁ i * h⁻¹) = w₂
  iseqv :=
    ⟨fun _ ↦ ⟨1, by ext i; simp⟩,
     fun ⟨h, hw⟩ ↦ ⟨h⁻¹, by
       ext i
       have hi := congrFun hw i
       simp [← hi, mul_assoc]⟩,
     fun ⟨h₁, hw₁⟩ ⟨h₂, hw₂⟩ ↦ ⟨h₂ * h₁, by
       ext i
       have h1i := congrFun hw₁ i
       have h2i := congrFun hw₂ i
       simp [← h2i, ← h1i, mul_assoc]⟩⟩

/-- Equivalence characterization for `conjOrbitSetoid ι H`. -/
theorem conjOrbitSetoid_r_iff (ι : Type v) (H : Type u) [Group H] (w₁ w₂ : ι → H) :
    (conjOrbitSetoid ι H).r w₁ w₂ ↔ ∃ h : H, (fun i ↦ h * w₁ i * h⁻¹) = w₂ :=
  Iff.rfl

/-- Quotient of `ι → G` by diagonal conjugation by elements of `H ≤ G`. -/
abbrev SubgroupConjQuotient (ι : Type v) (H : Subgroup G) : Type (max u v) :=
  Quotient (subgroupConjSetoid ι H)

/-- Quotient of `ι → H` by diagonal conjugation by elements of `H`. -/
abbrev ConjOrbitQuotient (ι : Type v) (H : Type u) [Group H] : Type (max u v) :=
  Quotient (conjOrbitSetoid ι H)

/-- Canonical comparison map `ConjOrbitQuotient ι H → SubgroupConjQuotient ι H` induced by the
subtype inclusion `(w : ι → H) ↦ (fun i ↦ (w i : G))`. -/
@[expose]
def subgroupOrbitMap (ι : Type v) (H : Subgroup G) :
    ConjOrbitQuotient ι H → SubgroupConjQuotient ι H :=
  Quotient.map (fun (w : ι → H) (i : ι) ↦ (w i : G)) fun _ _ ⟨h, hw⟩ ↦
    ⟨h, by
      ext i
      have hi := congrFun hw i
      rw [← hi]
      simp⟩

/-- Evaluation of `subgroupOrbitMap ι H` on a quotient representative. -/
@[simp, grind =]
theorem subgroupOrbitMap_mk (ι : Type v) (H : Subgroup G) (w : ι → H) :
    subgroupOrbitMap ι H (Quotient.mk (conjOrbitSetoid ι H) w) =
      Quotient.mk (subgroupConjSetoid ι H) (fun i ↦ (w i : G)) :=
  rfl

/-- `subgroupOrbitMap ι H` is unconditionally injective. -/
theorem injective_subgroupOrbitMap (ι : Type v) (H : Subgroup G) :
    Function.Injective (subgroupOrbitMap ι H) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with
  | h w₁ =>
    induction q₂ using Quotient.inductionOn with
    | h w₂ =>
      obtain ⟨h, hw⟩ := Quotient.exact hq
      apply Quotient.sound
      refine ⟨h, funext fun i ↦ ?_⟩
      apply Subtype.ext
      simpa using congrFun hw i

/-- The preimage of `Set.range (subgroupOrbitMap ι H)` under the quotient projection
`Quotient.mk (subgroupConjSetoid ι H)` is the saturated set `{w : ι → G | ∀ i, w i ∈ H}`. -/
theorem preimage_range_subgroupOrbitMap (ι : Type v) (H : Subgroup G) :
    (Quotient.mk (subgroupConjSetoid ι H)) ⁻¹' Set.range (subgroupOrbitMap ι H) =
      {w : ι → G | ∀ i, w i ∈ H} := by
  ext w
  constructor
  · rintro ⟨q, hq⟩ i
    induction q using Quotient.inductionOn with
    | h w' =>
      obtain ⟨h, hw⟩ := Quotient.exact hq
      have hi : (h : G) * (w' i : G) * (h : G)⁻¹ = w i := congrFun hw i
      rw [← hi]
      exact H.mul_mem (H.mul_mem h.property (w' i).property) (H.inv_mem h.property)
  · intro hw
    refine ⟨Quotient.mk (conjOrbitSetoid ι H) (fun i ↦ ⟨w i, hw i⟩), rfl⟩

/-- The quotient preimage of the image of `C` under `subgroupOrbitMap ι H` equals the image of
the quotient preimage of `C` under the coordinatewise inclusion `(ι → H) → (ι → G)`. -/
private theorem preimage_image_subgroupOrbitMap (ι : Type v) (H : Subgroup G)
    (C : Set (ConjOrbitQuotient ι H)) :
    (Quotient.mk (subgroupConjSetoid ι H)) ⁻¹' (subgroupOrbitMap ι H '' C) =
      (fun (w : ι → H) (i : ι) ↦ (w i : G)) ''
        ((Quotient.mk (conjOrbitSetoid ι H)) ⁻¹' C) := by
  ext w
  constructor
  · rintro ⟨q, hqC, hqeq⟩
    have hwmem :
        w ∈ (Quotient.mk (subgroupConjSetoid ι H)) ⁻¹' Set.range (subgroupOrbitMap ι H) :=
      ⟨q, hqeq⟩
    rw [preimage_range_subgroupOrbitMap] at hwmem
    refine ⟨fun i ↦ ⟨w i, hwmem i⟩, ?_, rfl⟩
    change Quotient.mk (conjOrbitSetoid ι H) (fun i ↦ ⟨w i, hwmem i⟩) ∈ C
    have hinj :
        subgroupOrbitMap ι H (Quotient.mk (conjOrbitSetoid ι H) (fun i ↦ ⟨w i, hwmem i⟩)) =
          subgroupOrbitMap ι H q := by
      simpa [subgroupOrbitMap_mk] using hqeq.symm
    rwa [injective_subgroupOrbitMap ι H hinj]
  · rintro ⟨w', hw'C, rfl⟩
    exact ⟨Quotient.mk (conjOrbitSetoid ι H) w', hw'C, rfl⟩

/-- The paired map `q ↦ (QuotientGroup.mk 1, subgroupOrbitMap ι H q)` into
`(G ⧸ H) × SubgroupConjQuotient ι H` is unconditionally injective. -/
theorem injective_quotientGroupOne_prod_subgroupOrbitMap (ι : Type v) (H : Subgroup G) :
    Function.Injective
      (fun q : ConjOrbitQuotient ι H ↦
        ((QuotientGroup.mk (1 : G) : G ⧸ H), subgroupOrbitMap ι H q)) := by
  intro q₁ q₂ hq
  exact injective_subgroupOrbitMap ι H (congrArg Prod.snd hq)

end ConjugationQuotients

section TopologicalEmbeddings

variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem isClosedEmbedding_piSubtypeVal (ι : Type v) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    Topology.IsClosedEmbedding (fun (w : ι → H) (i : ι) ↦ (w i : G)) := by
  have hpi :
      (fun (w : ι → H) (i : ι) ↦ (w i : G)) =
        Pi.map (fun (_ : ι) ↦ (Subtype.val : H → G)) :=
    rfl
  rw [hpi]
  exact Topology.IsClosedEmbedding.piMap fun _ ↦ hH.isClosedEmbedding_subtypeVal

/-- When `H` is closed in `G`, the orbit comparison map
`subgroupOrbitMap ι H : ConjOrbitQuotient ι H → SubgroupConjQuotient ι H` is a closed topological
embedding. -/
theorem isClosedEmbedding_subgroupOrbitMap (ι : Type v) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    Topology.IsClosedEmbedding (subgroupOrbitMap ι H) := by
  have hι_cont : Continuous (fun (w : ι → H) (i : ι) ↦ (w i : G)) :=
    continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  have hqH :
      IsQuotientMap (Quotient.mk (conjOrbitSetoid ι H) : (ι → H) → ConjOrbitQuotient ι H) :=
    @isQuotientMap_quotient_mk' (ι → H) _ (conjOrbitSetoid ι H)
  have hqG :
      IsQuotientMap (Quotient.mk (subgroupConjSetoid ι H) : (ι → G) → SubgroupConjQuotient ι H) :=
    @isQuotientMap_quotient_mk' (ι → G) _ (subgroupConjSetoid ι H)
  have hcont : Continuous (subgroupOrbitMap ι H) := by
    rw [hqH.continuous_iff]
    exact hqG.continuous.comp hι_cont
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont
    (injective_subgroupOrbitMap ι H) fun C hC ↦ ?_
  rw [← hqG.isCoinducing.isClosed_preimage]
  change IsClosed ((Quotient.mk (subgroupConjSetoid ι H)) ⁻¹' (subgroupOrbitMap ι H '' C))
  rw [preimage_image_subgroupOrbitMap]
  exact (isClosedEmbedding_piSubtypeVal ι hH).isClosedMap _
    (hC.preimage hqH.continuous)

/-- For nonempty index type `ι`, `subgroupOrbitMap ι H` is a closed embedding if and only if
`H` is closed in `G`. -/
theorem isClosedEmbedding_subgroupOrbitMap_iff (ι : Type v) [Nonempty ι] (H : Subgroup G) :
    Topology.IsClosedEmbedding (subgroupOrbitMap ι H) ↔ IsClosed (H : Set G) := by
  refine ⟨fun hEmb ↦ ?_, isClosedEmbedding_subgroupOrbitMap ι⟩
  have hqG :
      IsQuotientMap (Quotient.mk (subgroupConjSetoid ι H) : (ι → G) → SubgroupConjQuotient ι H) :=
    @isQuotientMap_quotient_mk' (ι → G) _ (subgroupConjSetoid ι H)
  have hS : IsClosed {w : ι → G | ∀ i, w i ∈ H} := by
    rw [← preimage_range_subgroupOrbitMap ι H]
    exact hEmb.isClosed_range.preimage hqG.continuous
  have hΔ : Continuous (fun g : G ↦ fun _ : ι ↦ g) :=
    continuous_pi fun _ ↦ continuous_id
  have hpre : (fun g : G ↦ fun _ : ι ↦ g) ⁻¹' {w : ι → G | ∀ i, w i ∈ H} = (H : Set G) := by
    ext g
    simp
  rw [← hpre]
  exact hS.preimage hΔ

/-- When `G` is $T_1$ (in particular Hausdorff), the orbit comparison map for the trivial subgroup
`⊥` is a closed embedding. -/
theorem isClosedEmbedding_subgroupOrbitMap_bot (ι : Type v) [T1Space G] :
    Topology.IsClosedEmbedding (subgroupOrbitMap ι (⊥ : Subgroup G)) :=
  isClosedEmbedding_subgroupOrbitMap ι (by simp)

/-- In `G ⧸ H`, the singleton `{QuotientGroup.mk 1}` is closed if and only if `H` is closed in
`G`. -/
theorem isClosed_singleton_quotientGroup_one_iff (H : Subgroup G) :
    IsClosed ({(QuotientGroup.mk 1 : G ⧸ H)} : Set (G ⧸ H)) ↔ IsClosed (H : Set G) := by
  have hpre :
      (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {(QuotientGroup.mk 1 : G ⧸ H)} = (H : Set G) := by
    ext g
    simp [QuotientGroup.eq]
  rw [← hpre]
  exact (QuotientGroup.isQuotientMap_mk H).isCoinducing.isClosed_preimage.symm

/-- When `H` is closed in `G`, the paired map
`q ↦ (QuotientGroup.mk 1, subgroupOrbitMap ι H q)` into `(G ⧸ H) × SubgroupConjQuotient ι H` is a
closed topological embedding. -/
theorem isClosedEmbedding_quotientGroupOne_prod_subgroupOrbitMap (ι : Type v) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    Topology.IsClosedEmbedding
      (fun q : ConjOrbitQuotient ι H ↦
        ((QuotientGroup.mk (1 : G) : G ⧸ H), subgroupOrbitMap ι H q)) := by
  have h1 : IsClosed ({(QuotientGroup.mk 1 : G ⧸ H)} : Set (G ⧸ H)) :=
    (isClosed_singleton_quotientGroup_one_iff H).2 hH
  have hrange :
      Set.range (Prod.mk (QuotientGroup.mk (1 : G) : G ⧸ H) :
        SubgroupConjQuotient ι H → (G ⧸ H) × SubgroupConjQuotient ι H) =
        ({(QuotientGroup.mk 1 : G ⧸ H)} : Set (G ⧸ H)) ×ˢ Set.univ := by
    ext ⟨x, y⟩
    simp [eq_comm]
  have hslice :
      Topology.IsClosedEmbedding (Prod.mk (QuotientGroup.mk (1 : G) : G ⧸ H) :
        SubgroupConjQuotient ι H → (G ⧸ H) × SubgroupConjQuotient ι H) := by
    refine ⟨isEmbedding_prodMkRight (QuotientGroup.mk (1 : G) : G ⧸ H), ?_⟩
    rw [hrange]
    exact h1.prod isClosed_univ
  exact hslice.comp (isClosedEmbedding_subgroupOrbitMap ι hH)

end TopologicalEmbeddings

section Witnesses

private noncomputable def ratMultiplicativeSubgroup : Subgroup (Multiplicative ℝ) where
  carrier := Set.range (fun q : ℚ ↦ Multiplicative.ofAdd (q : ℝ))
  mul_mem' := by
    rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
    exact ⟨q₁ + q₂, by simp [← ofAdd_add]⟩
  one_mem' := ⟨0, by simp [ofAdd_zero]⟩
  inv_mem' := by
    rintro _ ⟨q, rfl⟩
    exact ⟨-q, by simp [ofAdd_neg]⟩

/-- Positive discrete nonabelian witness on `Equiv.Perm (Fin 3)`. -/
private theorem isClosedEmbedding_subgroupOrbitMap_perm3 :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let H : Subgroup (Equiv.Perm (Fin 3)) := MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
    Nontrivial H ∧
      H ≠ ⊤ ∧
      Nontrivial (ConjOrbitQuotient Unit H) ∧
      Nontrivial (SubgroupConjQuotient Unit H) ∧
      Topology.IsClosedEmbedding (subgroupOrbitMap Unit H) ∧
      Topology.IsClosedEmbedding
        (fun q : ConjOrbitQuotient Unit H ↦
          ((QuotientGroup.mk (1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H),
            subgroupOrbitMap Unit H q)) ∧
      ((QuotientGroup.mk (Equiv.swap (0 : Fin 3) 2) : Equiv.Perm (Fin 3) ⧸ H),
        Quotient.mk (subgroupConjSetoid Unit H) (fun _ ↦ 1)) ∉
        Set.range
          (fun q : ConjOrbitQuotient Unit H ↦
            ((QuotientGroup.mk (1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H),
              subgroupOrbitMap Unit H q)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let H : Subgroup (Equiv.Perm (Fin 3)) := MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
  have hs01_mem : Equiv.swap (0 : Fin 3) 1 ∈ H := by
    change Equiv.swap (0 : Fin 3) 1 2 = 2
    decide
  have hs01_ne : (⟨Equiv.swap (0 : Fin 3) 1, hs01_mem⟩ : H) ≠ 1 := by
    intro h
    have h0 := congrArg (fun x : H ↦ (x : Equiv.Perm (Fin 3)) 0) h
    simp at h0
  have hs02_nmem : Equiv.swap (0 : Fin 3) 2 ∉ H := by
    change Equiv.swap (0 : Fin 3) 2 2 ≠ 2
    decide
  refine ⟨⟨⟨1, ⟨Equiv.swap 0 1, hs01_mem⟩, hs01_ne.symm⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro htop
    have hmem : Equiv.swap (0 : Fin 3) 2 ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := Subgroup.mem_top _
    rw [← htop] at hmem
    exact hs02_nmem hmem
  · refine ⟨⟨Quotient.mk (conjOrbitSetoid Unit H) (fun _ ↦ 1),
        Quotient.mk (conjOrbitSetoid Unit H) (fun _ ↦ ⟨Equiv.swap 0 1, hs01_mem⟩), ?_⟩⟩
    intro heq
    obtain ⟨h, hw⟩ := Quotient.exact heq
    have h0 := congrFun hw ()
    simp only [mul_one, mul_inv_cancel] at h0
    exact hs01_ne h0.symm
  · refine ⟨⟨Quotient.mk (subgroupConjSetoid Unit H) (fun _ ↦ 1),
        Quotient.mk (subgroupConjSetoid Unit H) (fun _ ↦ Equiv.swap 0 1), ?_⟩⟩
    intro heq
    obtain ⟨h, hw⟩ := Quotient.exact heq
    have h0 := congrFun hw ()
    simp only [mul_one, mul_inv_cancel] at h0
    exact hs01_ne (Subtype.ext h0.symm)
  · exact isClosedEmbedding_subgroupOrbitMap Unit (isClosed_discrete _)
  · exact isClosedEmbedding_quotientGroupOne_prod_subgroupOrbitMap Unit (isClosed_discrete _)
  · rintro ⟨q, hq⟩
    have hq1 : (QuotientGroup.mk (1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ H) =
        QuotientGroup.mk (Equiv.swap (0 : Fin 3) 2) :=
      congrArg Prod.fst hq
    rw [QuotientGroup.eq] at hq1
    simp only [inv_one, one_mul] at hq1
    exact hs02_nmem hq1

/-- Positive connected nondiscrete witness on `Multiplicative ℝ`. -/
private theorem isClosedEmbedding_subgroupOrbitMap_multiplicative_zpowers :
    let H : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
    Nontrivial H ∧
      H ≠ ⊤ ∧
      Nontrivial (ConjOrbitQuotient Unit H) ∧
      Topology.IsClosedEmbedding (subgroupOrbitMap Unit H) ∧
      Topology.IsClosedEmbedding
        (fun q : ConjOrbitQuotient Unit H ↦
          ((QuotientGroup.mk (1 : Multiplicative ℝ) : Multiplicative ℝ ⧸ H),
            subgroupOrbitMap Unit H q)) := by
  let H : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  have h1_mem : Multiplicative.ofAdd (1 : ℝ) ∈ H := Subgroup.mem_zpowers _
  have h1_ne : (⟨Multiplicative.ofAdd (1 : ℝ), h1_mem⟩ : H) ≠ 1 := by
    intro h
    have h0 : (Multiplicative.ofAdd (1 : ℝ)).toAdd = (1 : Multiplicative ℝ).toAdd :=
      congrArg (fun x : H ↦ (x : Multiplicative ℝ).toAdd) h
    norm_num at h0
  have hset : (H : Set (Multiplicative ℝ)) =
      Homeomorph.ofAdd '' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    constructor
    · intro hx
      rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hx
      obtain ⟨n, hn⟩ := hx
      refine ⟨(n : ℝ), ⟨n, rfl⟩, ?_⟩
      simpa [Homeomorph.ofAdd, ← ofAdd_zsmul] using hn
    · rintro ⟨y, ⟨n, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff]
      exact ⟨n, by simp [Homeomorph.ofAdd, ← ofAdd_zsmul]⟩
  have hH_closed : IsClosed (H : Set (Multiplicative ℝ)) := by
    rw [hset]
    exact (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).isClosedEmbedding.isClosedMap _
      Int.isClosedEmbedding_coe_real.isClosed_range
  refine ⟨⟨⟨1, ⟨Multiplicative.ofAdd 1, h1_mem⟩, h1_ne.symm⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro htop
    have hhalf : Multiplicative.ofAdd (1 / 2 : ℝ) ∈ (⊤ : Subgroup (Multiplicative ℝ)) :=
      Subgroup.mem_top _
    rw [← htop, Subgroup.mem_zpowers_iff] at hhalf
    obtain ⟨n, hn⟩ := hhalf
    have hadd : (n : ℝ) = 1 / 2 := by
      have := congrArg Multiplicative.toAdd hn
      simpa [← ofAdd_zsmul] using this
    have hn_int : (2 : ℝ) * (n : ℝ) = 1 := by linarith
    have h_even : (2 : ℤ) * n = 1 := by exact_mod_cast hn_int
    omega
  · refine ⟨⟨Quotient.mk (conjOrbitSetoid Unit H) (fun _ ↦ 1),
        Quotient.mk (conjOrbitSetoid Unit H) (fun _ ↦ ⟨Multiplicative.ofAdd 1, h1_mem⟩), ?_⟩⟩
    intro heq
    obtain ⟨h, hw⟩ := Quotient.exact heq
    have h0 := congrFun hw ()
    simp only [mul_one, mul_inv_cancel] at h0
    exact h1_ne h0.symm
  · exact isClosedEmbedding_subgroupOrbitMap Unit hH_closed
  · exact isClosedEmbedding_quotientGroupOne_prod_subgroupOrbitMap Unit hH_closed

private theorem not_isClosed_ratSubgroup_multiplicative :
    ¬ IsClosed (ratMultiplicativeSubgroup : Set (Multiplicative ℝ)) := by
  intro hclosed
  have himg :
      IsClosed ((Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ) ⁻¹'
        (ratMultiplicativeSubgroup : Set (Multiplicative ℝ))) :=
    hclosed.preimage Homeomorph.ofAdd.continuous
  have hpre :
      (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ) ⁻¹'
        (ratMultiplicativeSubgroup : Set (Multiplicative ℝ)) =
        Set.range ((↑) : ℚ → ℝ) := by
    ext x
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, congrArg Multiplicative.toAdd hq⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, rfl⟩
  rw [hpre] at himg
  have hclosure : closure (Set.range ((↑) : ℚ → ℝ)) = Set.univ :=
    Rat.isDenseEmbedding_coe_real.dense.closure_eq
  rw [himg.closure_eq] at hclosure
  have hsqrt : Real.sqrt 2 ∈ Set.range ((↑) : ℚ → ℝ) := by
    rw [hclosure]
    trivial
  obtain ⟨q, hq⟩ := hsqrt
  exact irrational_sqrt_two ⟨q, hq⟩

private theorem not_isClosed_singleton_quotientGroup_one_rat :
    ¬ IsClosed
      ({(QuotientGroup.mk 1 : Multiplicative ℝ ⧸ ratMultiplicativeSubgroup)} :
        Set (Multiplicative ℝ ⧸ ratMultiplicativeSubgroup)) := by
  rw [isClosed_singleton_quotientGroup_one_iff]
  exact not_isClosed_ratSubgroup_multiplicative

private theorem not_isClosedEmbedding_subgroupOrbitMap_rat :
    ¬ Topology.IsClosedEmbedding (subgroupOrbitMap Unit ratMultiplicativeSubgroup) := by
  rw [isClosedEmbedding_subgroupOrbitMap_iff]
  exact not_isClosed_ratSubgroup_multiplicative

private theorem not_isClosedEmbedding_quotientGroupOne_prod_subgroupOrbitMap_rat :
    ¬ Topology.IsClosedEmbedding
      (fun q : ConjOrbitQuotient Unit ratMultiplicativeSubgroup ↦
        ((QuotientGroup.mk (1 : Multiplicative ℝ) :
          Multiplicative ℝ ⧸ ratMultiplicativeSubgroup),
          subgroupOrbitMap Unit ratMultiplicativeSubgroup q)) := by
  intro hEmb
  have hclosed_range :
      IsClosed
        (Set.range
          (fun q : ConjOrbitQuotient Unit ratMultiplicativeSubgroup ↦
            ((QuotientGroup.mk (1 : Multiplicative ℝ) :
              Multiplicative ℝ ⧸ ratMultiplicativeSubgroup),
              subgroupOrbitMap Unit ratMultiplicativeSubgroup q))) :=
    hEmb.isClosed_range
  let f :
      Multiplicative ℝ →
        (Multiplicative ℝ ⧸ ratMultiplicativeSubgroup) ×
          SubgroupConjQuotient Unit ratMultiplicativeSubgroup :=
    fun g ↦
      ((QuotientGroup.mk (1 : Multiplicative ℝ) :
        Multiplicative ℝ ⧸ ratMultiplicativeSubgroup),
        Quotient.mk (subgroupConjSetoid Unit ratMultiplicativeSubgroup) (fun _ ↦ g))
  have hf_cont : Continuous f :=
    continuous_const.prodMk
      (isQuotientMap_quot_mk.continuous.comp (continuous_pi fun _ ↦ continuous_id))
  have hpre :
      f ⁻¹'
        Set.range
          (fun q : ConjOrbitQuotient Unit ratMultiplicativeSubgroup ↦
            ((QuotientGroup.mk (1 : Multiplicative ℝ) :
              Multiplicative ℝ ⧸ ratMultiplicativeSubgroup),
              subgroupOrbitMap Unit ratMultiplicativeSubgroup q)) =
        (ratMultiplicativeSubgroup : Set (Multiplicative ℝ)) := by
    ext g
    constructor
    · rintro ⟨q, hq⟩
      have hmem :
          (fun _ : Unit ↦ g) ∈
            (Quotient.mk (subgroupConjSetoid Unit ratMultiplicativeSubgroup)) ⁻¹'
              Set.range (subgroupOrbitMap Unit ratMultiplicativeSubgroup) :=
        ⟨q, congrArg Prod.snd hq⟩
      rw [preimage_range_subgroupOrbitMap] at hmem
      exact hmem ()
    · intro hg
      refine ⟨Quotient.mk (conjOrbitSetoid Unit ratMultiplicativeSubgroup) (fun _ ↦ ⟨g, hg⟩), rfl⟩
  have hclosed : IsClosed (ratMultiplicativeSubgroup : Set (Multiplicative ℝ)) := by
    rw [← hpre]
    exact hclosed_range.preimage hf_cont
  exact not_isClosed_ratSubgroup_multiplicative hclosed

/-- Positive witness: there exist a nontrivial discrete nonabelian topological group `G`, a
nontrivial proper closed subgroup `H`, and a nonempty index `ι` for which both
`subgroupOrbitMap ι H` and `q ↦ (QuotientGroup.mk 1, subgroupOrbitMap ι H q)` are closed
embeddings into nontrivial quotients with a point outside the paired range. -/
example :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (H : Subgroup G) (ι : Type),
      Nontrivial H ∧ H ≠ ⊤ ∧ Nonempty ι ∧
        Nontrivial (ConjOrbitQuotient ι H) ∧ Nontrivial (SubgroupConjQuotient ι H) ∧
        Topology.IsClosedEmbedding (subgroupOrbitMap ι H) ∧
        Topology.IsClosedEmbedding
          (fun q : ConjOrbitQuotient ι H ↦
            ((QuotientGroup.mk (1 : G) : G ⧸ H), subgroupOrbitMap ι H q)) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  obtain ⟨hH, htop, hC, hS, h1, h2, _⟩ := isClosedEmbedding_subgroupOrbitMap_perm3
  exact ⟨Equiv.Perm (Fin 3), inferInstance, ⊥,
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3), Unit,
    hH, htop, ⟨()⟩, hC, hS, h1, h2⟩

/-- Positive connected witness: there exist a connected nontrivial topological group `G` and a
proper nontrivial closed subgroup `H` for which both `subgroupOrbitMap` and its coset-paired map
are closed embeddings. -/
example :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (H : Subgroup G) (ι : Type),
      Nontrivial H ∧ H ≠ ⊤ ∧ Nonempty ι ∧ Nontrivial (ConjOrbitQuotient ι H) ∧
        Topology.IsClosedEmbedding (subgroupOrbitMap ι H) ∧
        Topology.IsClosedEmbedding
          (fun q : ConjOrbitQuotient ι H ↦
            ((QuotientGroup.mk (1 : G) : G ⧸ H), subgroupOrbitMap ι H q)) := by
  obtain ⟨hH, htop, hC, h1, h2⟩ := isClosedEmbedding_subgroupOrbitMap_multiplicative_zpowers
  exact ⟨Multiplicative ℝ, inferInstance, inferInstance,
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)), Unit, hH, htop, ⟨()⟩, hC, h1, h2⟩

/-- Negative sharpness witness: without `IsClosed (H : Set G)`, both `subgroupOrbitMap` and its
coset-paired map fail to be closed embeddings and `{QuotientGroup.mk 1}` fails to be closed in
`G ⧸ H`. -/
example :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (H : Subgroup G) (ι : Type),
      Nonempty ι ∧ ¬ IsClosed (H : Set G) ∧
        ¬ IsClosed ({(QuotientGroup.mk (1 : G) : G ⧸ H)} : Set (G ⧸ H)) ∧
        ¬ Topology.IsClosedEmbedding (subgroupOrbitMap ι H) ∧
        ¬ Topology.IsClosedEmbedding
          (fun q : ConjOrbitQuotient ι H ↦
            ((QuotientGroup.mk (1 : G) : G ⧸ H), subgroupOrbitMap ι H q)) :=
  ⟨Multiplicative ℝ, inferInstance, inferInstance, ratMultiplicativeSubgroup, Unit,
    ⟨()⟩, not_isClosed_ratSubgroup_multiplicative, not_isClosed_singleton_quotientGroup_one_rat,
    not_isClosedEmbedding_subgroupOrbitMap_rat,
    not_isClosedEmbedding_quotientGroupOne_prod_subgroupOrbitMap_rat⟩

end Witnesses

end PaperLib.TopologicalGroup
