module

public import PaperLib.ModelTheory.Classification.Nip

/-!
# The Baldwin–Saxl Theorem and Definable Connected Components

Uniform finite-intersection bounds for indexed subgroup families in dependent (`NIP`) groups and
model-theoretic connected components:
1. Set-family shattering `Set.ShattersFamily`, irredundant finite index subsets
   `Subgroup.IsIrredundantFamily`, uniform intersection bounds `Subgroup.HasBaldwinSaxlBound`, and
   `𝒟`-connected components `Subgroup.connectedComponent` under conjugation invariance
   `Subgroup.IsConjInvariantFamily`.
2. Normality of `Subgroup.connectedComponent 𝒟` for conjugation-invariant families, extraction of
   irredundant finite subfamilies preserving intersections, and equivalence between
   `Subgroup.HasBaldwinSaxlBound H N` and the cardinality bound `I.card ≤ N` on irredundant sets.
3. Ordered complement witness products `Subgroup.irredundantProd` ($g_S \in H_k \iff k \in S$),
   the linear dual Baldwin–Saxl bound `Subgroup.HasBaldwinSaxlBound H d` from
   `Subgroup.dualEvalFamily`,
   and the exponential primal/coset Baldwin–Saxl bound
   `Subgroup.HasBaldwinSaxlBound H (2 ^ (d + 1) - 1)` from `Subgroup.carrierFamily` and
   `Subgroup.leftCosetFamily`.
4. Direct bridge to `FirstOrder.Language.Formula.IsNIPIn` yielding Baldwin–Saxl uniformity for
   uniformly `NIP`-definable subgroup families, together with the coordinate-kernel witness on
   `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` refuting the linear bound `1` at `d = 1`
   and `[Nontrivial]` witnesses.

## Main declarations

* `Set.ShattersFamily`: set-system shattering predicate on `Set X`.
* `Subgroup.IsIrredundantFamily`, `Subgroup.HasBaldwinSaxlBound`: irredundant finite subgroup index
  sets and uniform Baldwin–Saxl intersection bounds.
* `Subgroup.connectedComponent`, `Subgroup.IsConjInvariantFamily`,
  `Subgroup.IsConjInvariantFamily.normal_connectedComponent`: the `𝒟`-connected component `sInf 𝒟`,
  conjugation-invariant subgroup families, and normality of `G^𝒟`.
* `Subgroup.exists_isIrredundantFamily_subset_iInf_eq`,
  `Subgroup.hasBaldwinSaxlBound_iff_forall_isIrredundantFamily_card_le`: irredundant subfamily
  extraction and characterization of `HasBaldwinSaxlBound`.
* `Subgroup.irredundantProd`, `Subgroup.irredundantProd_mem_iff`: ordered complement witness
  products and exact membership separation $g_S \in H_k \iff k \in S$.
* `Subgroup.dualEvalFamily`, `Subgroup.carrierFamily`, `Subgroup.leftCosetFamily`: dual evaluation,
  primal carrier, and left coset set families of `H : Y → Subgroup G`.
* `Subgroup.hasBaldwinSaxlBound_of_not_shattersFamily_dualEvalFamily`,
  `Subgroup.hasBaldwinSaxlBound_of_not_shattersFamily_carrierFamily`,
  `Subgroup.hasBaldwinSaxlBound_of_not_shattersFamily_leftCosetFamily`: dual, primal, and left coset
  Baldwin–Saxl theorems.
* `FirstOrder.Language.Formula.IsNIPIn.exists_hasBaldwinSaxlBound`: first-order Baldwin–Saxl theorem
  for subgroup families uniformly defined by an `NIP` formula `φ(x; y)`.
* `Subgroup.coordKer`, `Subgroup.not_shattersFamily_carrierFamily_coordKer_two`,
  `Subgroup.not_hasBaldwinSaxlBound_coordKer_one`, `Subgroup.hasBaldwinSaxlBound_coordKer_three`:
  coordinate-kernel witness at `d = 1` on `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`
  refuting the linear bound `1` while satisfying the primal bound `3 = 2 ^ (1 + 1) - 1`.
-/

@[expose] public section

universe u v w u₁ u₂

/-! ### 1. Set Shattering, Irredundant Subgroup Families, and Connected Components -/

namespace Set

section Shattering

variable {X : Type u}

/-- A family `ℱ : Set (Set X)` shatters a subset `A : Set X` if every subset `S ⊆ A` is cut out as
`A ∩ F = S` by some member `F ∈ ℱ`. -/
def ShattersFamily (ℱ : Set (Set X)) (A : Set X) : Prop :=
  ∀ S ⊆ A, ∃ F ∈ ℱ, A ∩ F = S

/-- Definitional equality for `Set.ShattersFamily`. -/
theorem shattersFamily_def (ℱ : Set (Set X)) (A : Set X) :
    ShattersFamily ℱ A = ∀ S ⊆ A, ∃ F ∈ ℱ, A ∩ F = S := rfl

/-- Unfolding characterization of `Set.ShattersFamily`. -/
theorem shattersFamily_iff {ℱ : Set (Set X)} {A : Set X} :
    ShattersFamily ℱ A ↔ ∀ S ⊆ A, ∃ F ∈ ℱ, A ∩ F = S := Iff.rfl

/-- Upward monotonicity of `Set.ShattersFamily` in the ambient set family `ℱ`. -/
theorem ShattersFamily.mono_family {ℱ₁ ℱ₂ : Set (Set X)} {A : Set X} (hℱ : ℱ₁ ⊆ ℱ₂)
    (h : ShattersFamily ℱ₁ A) : ShattersFamily ℱ₂ A :=
  fun S hSA ↦ let ⟨F, hF, hEq⟩ := h S hSA; ⟨F, hℱ hF, hEq⟩

/-- Downward monotonicity of `Set.ShattersFamily` in the shattered subset `A`. -/
theorem ShattersFamily.mono_set {ℱ : Set (Set X)} {A₁ A₂ : Set X} (hA : A₁ ⊆ A₂)
    (h : ShattersFamily ℱ A₂) : ShattersFamily ℱ A₁ :=
  fun S hSA₁ ↦ let ⟨F, hF, hEq⟩ := h S (hSA₁.trans hA)
    ⟨F, hF, Set.ext fun _ ↦
      ⟨fun ⟨hxA₁, hxF⟩ ↦ hEq ▸ ⟨hA hxA₁, hxF⟩, fun hxS ↦ ⟨hSA₁ hxS, (hEq.symm ▸ hxS).2⟩⟩⟩

end Shattering

end Set

namespace Subgroup

section Defs

variable {G : Type u} {Y : Type v} [Group G]

/-- A finite index set `I : Finset Y` is irredundant for an indexed subgroup family
`H : Y → Subgroup G` if for every `i ∈ I`, the intersection over `I \ {i}` is not contained in
`H i`. -/
def IsIrredundantFamily (H : Y → Subgroup G) (I : Finset Y) : Prop :=
  ∀ i ∈ I, ¬ (⨅ (j ∈ I) (_ : j ≠ i), H j ≤ H i)

/-- Definitional equality for `Subgroup.IsIrredundantFamily`. -/
theorem isIrredundantFamily_def (H : Y → Subgroup G) (I : Finset Y) :
    IsIrredundantFamily H I = ∀ i ∈ I, ¬ (⨅ (j ∈ I) (_ : j ≠ i), H j ≤ H i) := rfl

/-- Unfolding characterization of `Subgroup.IsIrredundantFamily` with a `[DecidableEq Y]`
instance. -/
theorem isIrredundantFamily_iff [DecidableEq Y] {H : Y → Subgroup G} {I : Finset Y} :
    IsIrredundantFamily H I ↔ ∀ i ∈ I, ¬ (⨅ j ∈ I.erase i, H j ≤ H i) := by
  have hEq (i : Y) : (⨅ j ∈ I.erase i, H j) = ⨅ (j ∈ I) (_ : j ≠ i), H j := by
    ext g
    simp only [Subgroup.mem_iInf, Finset.mem_erase, and_imp]
    exact ⟨fun h j hj hne ↦ h j hne hj, fun h j hne hj ↦ h j hj hne⟩
  simp only [isIrredundantFamily_def, hEq]

/-- Decidable-equality-free characterization of `Subgroup.IsIrredundantFamily` via `j ≠ i`. -/
theorem isIrredundantFamily_iff_ne {H : Y → Subgroup G} {I : Finset Y} :
    IsIrredundantFamily H I ↔ ∀ i ∈ I, ¬ (⨅ (j ∈ I) (_ : j ≠ i), H j ≤ H i) := Iff.rfl

/-- Pointwise element-witness characterization of `Subgroup.IsIrredundantFamily`. -/
theorem isIrredundantFamily_iff_exists {H : Y → Subgroup G} {I : Finset Y} :
    IsIrredundantFamily H I ↔
      ∀ i ∈ I, ∃ g : G, (∀ j ∈ I, j ≠ i → g ∈ H j) ∧ g ∉ H i := by
  simp only [isIrredundantFamily_iff_ne, IsConcreteLE.le_iff, not_forall, Subgroup.mem_iInf,
    exists_prop]

/-- The empty index set is irredundant for every subgroup family. -/
@[simp]
theorem isIrredundantFamily_empty (H : Y → Subgroup G) : IsIrredundantFamily H ∅ := by
  rw [isIrredundantFamily_iff_ne]
  simp

/-- Downward subset monotonicity of `Subgroup.IsIrredundantFamily`. -/
@[gcongr]
theorem IsIrredundantFamily.subset {H : Y → Subgroup G} {I J : Finset Y} (hIJ : I ⊆ J)
    (hJ : IsIrredundantFamily H J) : IsIrredundantFamily H I := by
  rw [isIrredundantFamily_iff_exists] at hJ ⊢
  intro i hi
  obtain ⟨g, hg_mem, hg_notMem⟩ := hJ i (hIJ hi)
  exact ⟨g, fun j hj hne ↦ hg_mem j (hIJ hj) hne, hg_notMem⟩

/-- An indexed subgroup family `H : Y → Subgroup G` has Baldwin–Saxl bound `N : ℕ` if every finite
intersection `⨅ j ∈ J, H j` coincides with `⨅ i ∈ I, H i` for some subset `I ⊆ J` of cardinality
at most `N`. -/
def HasBaldwinSaxlBound (H : Y → Subgroup G) (N : ℕ) : Prop :=
  ∀ J : Finset Y, ∃ I ⊆ J, I.card ≤ N ∧ (⨅ j ∈ J, H j) = ⨅ i ∈ I, H i

/-- Definitional equality for `Subgroup.HasBaldwinSaxlBound`. -/
theorem hasBaldwinSaxlBound_def (H : Y → Subgroup G) (N : ℕ) :
    HasBaldwinSaxlBound H N =
      ∀ J : Finset Y, ∃ I ⊆ J, I.card ≤ N ∧ (⨅ j ∈ J, H j) = ⨅ i ∈ I, H i := rfl

/-- Unfolding characterization of `Subgroup.HasBaldwinSaxlBound`. -/
theorem hasBaldwinSaxlBound_iff {H : Y → Subgroup G} {N : ℕ} :
    HasBaldwinSaxlBound H N ↔
      ∀ J : Finset Y, ∃ I ⊆ J, I.card ≤ N ∧ (⨅ j ∈ J, H j) = ⨅ i ∈ I, H i := Iff.rfl

/-- Upward monotonicity of `Subgroup.HasBaldwinSaxlBound` in the bound `N`. -/
@[gcongr]
theorem HasBaldwinSaxlBound.mono {H : Y → Subgroup G} {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂)
    (h : HasBaldwinSaxlBound H N₁) : HasBaldwinSaxlBound H N₂ := by
  intro J
  obtain ⟨I, hIJ, hcard, hEq⟩ := h J
  exact ⟨I, hIJ, hcard.trans hle, hEq⟩

/-- The `𝒟`-connected component `G^𝒟 = ⋂_{K ∈ 𝒟} K` of a group `G` with respect to a set of
subgroups `𝒟 : Set (Subgroup G)`. -/
def connectedComponent (𝒟 : Set (Subgroup G)) : Subgroup G :=
  sInf 𝒟

/-- Definitional equality for `Subgroup.connectedComponent`. -/
theorem connectedComponent_def (𝒟 : Set (Subgroup G)) : connectedComponent 𝒟 = sInf 𝒟 := rfl

/-- Membership in `Subgroup.connectedComponent 𝒟` is equivalent to membership in every subgroup
`K ∈ 𝒟`. -/
@[simp]
theorem mem_connectedComponent_iff {𝒟 : Set (Subgroup G)} {g : G} :
    g ∈ connectedComponent 𝒟 ↔ ∀ K ∈ 𝒟, g ∈ K :=
  Subgroup.mem_sInf

/-- Inclusion of `Subgroup.connectedComponent 𝒟` in any member `K ∈ 𝒟`. -/
theorem connectedComponent_le {𝒟 : Set (Subgroup G)} {K : Subgroup G} (hK : K ∈ 𝒟) :
    connectedComponent 𝒟 ≤ K :=
  sInf_le hK

/-- Antitonicity of `Subgroup.connectedComponent` in the family `𝒟`. -/
@[gcongr]
theorem connectedComponent_anti {𝒟₁ 𝒟₂ : Set (Subgroup G)} (h : 𝒟₁ ⊆ 𝒟₂) :
    connectedComponent 𝒟₂ ≤ connectedComponent 𝒟₁ :=
  sInf_le_sInf h

/-- A set of subgroups `𝒟 : Set (Subgroup G)` is conjugation-invariant if `g K g⁻¹ ∈ 𝒟` for all
`g : G` and `K ∈ 𝒟`. -/
def IsConjInvariantFamily (𝒟 : Set (Subgroup G)) : Prop :=
  ∀ (g : G), ∀ K ∈ 𝒟, K.map (MulAut.conj g).toMonoidHom ∈ 𝒟

/-- Definitional equality for `Subgroup.IsConjInvariantFamily`. -/
theorem isConjInvariantFamily_def (𝒟 : Set (Subgroup G)) :
    IsConjInvariantFamily 𝒟 = ∀ (g : G), ∀ K ∈ 𝒟, K.map (MulAut.conj g).toMonoidHom ∈ 𝒟 := rfl

/-- Unfolding characterization of `Subgroup.IsConjInvariantFamily`. -/
theorem isConjInvariantFamily_iff {𝒟 : Set (Subgroup G)} :
    IsConjInvariantFamily 𝒟 ↔ ∀ (g : G), ∀ K ∈ 𝒟, K.map (MulAut.conj g).toMonoidHom ∈ 𝒟 :=
  Iff.rfl

end Defs

/-! ### 2. Normality of Connected Components and Irredundant Subfamily Extraction -/

section NormalityAndIrredundant

variable {G : Type u} {Y : Type v} [Group G]

/-- Every set of normal subgroups of `G` is conjugation-invariant. -/
theorem isConjInvariantFamily_of_forall_normal {𝒟 : Set (Subgroup G)}
    (hN : ∀ K ∈ 𝒟, K.Normal) : IsConjInvariantFamily 𝒟 := fun g K hK ↦ by
  have _ : K.Normal := hN K hK
  simpa [Subgroup.Normal.map_conj_eq K g] using hK

/-- If `𝒟 : Set (Subgroup G)` is conjugation-invariant, then `connectedComponent 𝒟` is a normal
subgroup of `G`. -/
theorem IsConjInvariantFamily.normal_connectedComponent {𝒟 : Set (Subgroup G)}
    (hConj : IsConjInvariantFamily 𝒟) : (connectedComponent 𝒟).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_connectedComponent_iff] at hn ⊢
  intro K hK
  obtain ⟨k, hkK, hEq⟩ := Subgroup.mem_map.mp (hn _ (hConj g⁻¹ K hK))
  simpa [← hEq, mul_assoc] using hkK

/-- If every subgroup `K ∈ 𝒟` is normal in `G`, then `connectedComponent 𝒟` is normal in `G`. -/
theorem normal_connectedComponent_of_forall_normal {𝒟 : Set (Subgroup G)}
    (hN : ∀ K ∈ 𝒟, K.Normal) : (connectedComponent 𝒟).Normal :=
  (isConjInvariantFamily_of_forall_normal hN).normal_connectedComponent

/-- Every finite subset `J : Finset Y` contains an irredundant subset `I ⊆ J` with the same
subgroup intersection `⨅ j ∈ J, H j = ⨅ i ∈ I, H i`. -/
theorem exists_isIrredundantFamily_subset_iInf_eq (H : Y → Subgroup G) (J : Finset Y) :
    ∃ I ⊆ J, IsIrredundantFamily H I ∧ (⨅ j ∈ J, H j) = ⨅ i ∈ I, H i := by
  classical
  induction J using Finset.strongInduction with
  | H J ih =>
    by_cases hIrr : IsIrredundantFamily H J
    · exact ⟨J, Finset.Subset.rfl, hIrr, rfl⟩
    · rw [isIrredundantFamily_iff] at hIrr
      push Not at hIrr
      obtain ⟨i₀, hi₀, hle⟩ := hIrr
      obtain ⟨I, hIJ', hIrrI, hEqI⟩ := ih (J.erase i₀) (Finset.erase_ssubset hi₀)
      refine ⟨I, hIJ'.trans (Finset.erase_subset i₀ J), hIrrI, ?_⟩
      rw [← hEqI]
      refine le_antisymm (biInf_mono (Finset.erase_subset i₀ J)) (le_iInf₂ fun j hj ↦ ?_)
      rcases eq_or_ne j i₀ with rfl | hne
      · exact hle
      · exact biInf_le H (Finset.mem_erase.mpr ⟨hne, hj⟩)

/-- If `H` has Baldwin–Saxl bound `N`, then every irredundant finite subset `I : Finset Y` has
cardinality at most `N`. -/
theorem HasBaldwinSaxlBound.card_le_of_isIrredundantFamily {H : Y → Subgroup G} {N : ℕ}
    (hBS : HasBaldwinSaxlBound H N) {I : Finset Y} (hIrr : IsIrredundantFamily H I) :
    I.card ≤ N := by
  classical
  obtain ⟨I₀, hI₀I, hcard, hEq⟩ := hBS I
  have hsub : I ⊆ I₀ := fun i hi ↦ by
    by_contra hi₀
    refine (isIrredundantFamily_iff.mp hIrr) i hi ?_
    calc
      (⨅ j ∈ I.erase i, H j) ≤ ⨅ j ∈ I₀, H j :=
        biInf_mono fun j hj ↦ Finset.mem_erase.mpr ⟨fun hji ↦ hi₀ (hji ▸ hj), hI₀I hj⟩
      _ = ⨅ j ∈ I, H j := hEq.symm
      _ ≤ H i := biInf_le H hi
  exact (Finset.card_le_card hsub).trans hcard

/-- A subgroup family `H` has Baldwin–Saxl bound `N` if and only if every irredundant finite
subset `I : Finset Y` satisfies `I.card ≤ N`. -/
theorem hasBaldwinSaxlBound_iff_forall_isIrredundantFamily_card_le {H : Y → Subgroup G} {N : ℕ} :
    HasBaldwinSaxlBound H N ↔ ∀ I : Finset Y, IsIrredundantFamily H I → I.card ≤ N :=
  ⟨fun h _ hIrr ↦ h.card_le_of_isIrredundantFamily hIrr,
    fun h J ↦ let ⟨I, hIJ, hIrr, hEq⟩ := exists_isIrredundantFamily_subset_iInf_eq H J
      ⟨I, hIJ, h I hIrr, hEq⟩⟩

end NormalityAndIrredundant

/-! ### 3. Ordered Product Separation and Dual, Primal, and Coset Baldwin–Saxl Bounds -/

section ProductAndBounds

variable {G : Type u} {Y : Type v} [Group G]

/-- Every irredundant finite index set `I : Finset Y` admits a witness map `g : Y → G` satisfying
`g i ∈ H j` for all `j ∈ I` with `j ≠ i` and `g i ∉ H i` for all `i ∈ I`. -/
theorem IsIrredundantFamily.exists_witness_map {H : Y → Subgroup G} {I : Finset Y}
    (hIrr : IsIrredundantFamily H I) :
    ∃ g : Y → G, (∀ i ∈ I, ∀ j ∈ I, j ≠ i → g i ∈ H j) ∧ ∀ i ∈ I, g i ∉ H i := by
  classical
  rw [isIrredundantFamily_iff_exists] at hIrr
  have hex : ∀ i : Y, ∃ g : G, i ∈ I → (∀ j ∈ I, j ≠ i → g ∈ H j) ∧ g ∉ H i := fun i ↦
    if hi : i ∈ I then let ⟨g, hg⟩ := hIrr i hi; ⟨g, fun _ ↦ hg⟩
    else ⟨1, fun h ↦ (hi h).elim⟩
  choose g hg using hex
  exact ⟨g, fun i hi ↦ (hg i hi).1, fun i hi ↦ (hg i hi).2⟩

/-- Ordered product separation for duplicate-free lists of irredundant witnesses: for any
duplicate-free list `l` of elements of `I` and any `k ∈ I`, `(l.map g).prod ∈ H k ↔ k ∉ l`. -/
theorem list_prod_map_mem_iff_notMem {H : Y → Subgroup G} {I : Finset Y} {g : Y → G}
    (hg_mem : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → g i ∈ H j) (hg_notMem : ∀ i ∈ I, g i ∉ H i)
    {l : List Y} (hl : l.Nodup) (hlI : ∀ i ∈ l, i ∈ I) {k : Y} (hk : k ∈ I) :
    (l.map g).prod ∈ H k ↔ k ∉ l := by
  induction l with
  | nil => simp [(H k).one_mem]
  | cons a tail ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha_notMem, htail_nodup⟩ := hl
    have haI : a ∈ I := hlI a List.mem_cons_self
    have ih_tail := ih htail_nodup fun i hi ↦ hlI i (List.mem_cons_of_mem a hi)
    simp only [List.map_cons, List.prod_cons, List.mem_cons, not_or]
    rcases eq_or_ne k a with rfl | hne
    · have hprod_mem : (tail.map g).prod ∈ H k := ih_tail.mpr ha_notMem
      simp only [not_true_eq_false, false_and, iff_false]
      exact fun hmul ↦ hg_notMem k hk (((H k).mul_mem_cancel_right hprod_mem).mp hmul)
    · rw [(H k).mul_mem_cancel_left (hg_mem a haI k hk hne), ih_tail, and_iff_right hne]

/-- The ordered complement witness product `g_S = ∏_{i ∈ I \ S} g_i` attached to a finite index
set `I : Finset Y`, a witness map `g : Y → G`, and a subset `S : Set Y`. -/
noncomputable def irredundantProd (I : Finset Y) (g : Y → G) (S : Set Y) : G := by
  classical exact ((I.toList.filter (· ∉ S)).map g).prod

/-- Definitional equality for `Subgroup.irredundantProd`. -/
theorem irredundantProd_def (I : Finset Y) (g : Y → G) (S : Set Y) :
    irredundantProd I g S = by classical exact ((I.toList.filter (· ∉ S)).map g).prod := rfl

/-- Subset separation law for `Subgroup.irredundantProd`: for any `S : Set Y` and `k ∈ I`,
`irredundantProd I g S ∈ H k ↔ k ∈ S`. -/
theorem irredundantProd_mem_iff {H : Y → Subgroup G} {I : Finset Y} {g : Y → G}
    (hg_mem : ∀ i ∈ I, ∀ j ∈ I, j ≠ i → g i ∈ H j) (hg_notMem : ∀ i ∈ I, g i ∉ H i)
    (S : Set Y) {k : Y} (hk : k ∈ I) :
    irredundantProd I g S ∈ H k ↔ k ∈ S := by
  classical
  rw [irredundantProd_def]
  have hl_nodup : (I.toList.filter (· ∉ S)).Nodup := I.nodup_toList.filter _
  have hlI : ∀ i ∈ I.toList.filter (· ∉ S), i ∈ I :=
    fun i hi ↦ Finset.mem_toList.mp (List.mem_filter.mp hi).1
  rw [list_prod_map_mem_iff_notMem hg_mem hg_notMem hl_nodup hlI hk]
  simp [List.mem_filter, hk]

/-- The dual evaluation family `{{y : Y | g ∈ H y} | g : G}` on `Y` cut out by group elements. -/
def dualEvalFamily (H : Y → Subgroup G) : Set (Set Y) :=
  Set.range fun g : G ↦ {y : Y | g ∈ H y}

/-- Definitional equality for `Subgroup.dualEvalFamily`. -/
theorem dualEvalFamily_def (H : Y → Subgroup G) :
    dualEvalFamily H = Set.range fun g : G ↦ {y : Y | g ∈ H y} := rfl

/-- Membership in `Subgroup.dualEvalFamily H` is equivalent to being the evaluation fiber
`{y : Y | g ∈ H y}` of some group element `g : G`. -/
@[simp]
theorem mem_dualEvalFamily_iff {H : Y → Subgroup G} {F : Set Y} :
    F ∈ dualEvalFamily H ↔ ∃ g : G, {y : Y | g ∈ H y} = F := Iff.rfl

/-- Every irredundant finite subset `I : Finset Y` is shattered by `Subgroup.dualEvalFamily H`. -/
theorem shattersFamily_dualEvalFamily_of_isIrredundantFamily {H : Y → Subgroup G} {I : Finset Y}
    (hIrr : IsIrredundantFamily H I) :
    Set.ShattersFamily (dualEvalFamily H) (I : Set Y) := by
  obtain ⟨g, hg_mem, hg_notMem⟩ := hIrr.exists_witness_map
  intro S hSI
  refine ⟨{y : Y | irredundantProd I g S ∈ H y}, ⟨irredundantProd I g S, rfl⟩, Set.ext fun k ↦ ?_⟩
  simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred]
  exact ⟨fun ⟨hkI, hkH⟩ ↦ (irredundantProd_mem_iff hg_mem hg_notMem S hkI).mp hkH,
    fun hkS ↦ ⟨hSI hkS, (irredundantProd_mem_iff hg_mem hg_notMem S (hSI hkS)).mpr hkS⟩⟩

/-- Dual Baldwin–Saxl cardinality bound: if no `(d + 1)`-element `Finset Y` is shattered by
`dualEvalFamily H`, then every irredundant `I : Finset Y` satisfies `I.card ≤ d`. -/
theorem card_le_of_not_shattersFamily_dualEvalFamily {H : Y → Subgroup G} {d : ℕ}
    (hd : ∀ A : Finset Y, A.card = d + 1 → ¬ Set.ShattersFamily (dualEvalFamily H) (A : Set Y))
    {I : Finset Y} (hIrr : IsIrredundantFamily H I) :
    I.card ≤ d := by
  by_contra! hgt
  obtain ⟨A, hAI, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact hd A hcard ((shattersFamily_dualEvalFamily_of_isIrredundantFamily hIrr).mono_set
    (Finset.coe_subset.mpr hAI))

/-- Dual Baldwin–Saxl theorem: if `dualEvalFamily H` shatters no `(d + 1)`-element `Finset Y`,
then `H` has Baldwin–Saxl bound `d`. -/
theorem hasBaldwinSaxlBound_of_not_shattersFamily_dualEvalFamily {H : Y → Subgroup G} {d : ℕ}
    (hd : ∀ A : Finset Y, A.card = d + 1 → ¬ Set.ShattersFamily (dualEvalFamily H) (A : Set Y)) :
    HasBaldwinSaxlBound H d :=
  hasBaldwinSaxlBound_iff_forall_isIrredundantFamily_card_le.mpr
    fun _ hIrr ↦ card_le_of_not_shattersFamily_dualEvalFamily hd hIrr

/-- The primal subgroup carrier family `{(H y : Set G) | y : Y}` of subsets of `G`. -/
def carrierFamily (H : Y → Subgroup G) : Set (Set G) :=
  Set.range fun y : Y ↦ (H y : Set G)

/-- Definitional equality for `Subgroup.carrierFamily`. -/
theorem carrierFamily_def (H : Y → Subgroup G) :
    carrierFamily H = Set.range fun y : Y ↦ (H y : Set G) := rfl

/-- Membership in `Subgroup.carrierFamily H` is equivalent to being the underlying set
`(H y : Set G)` for some index `y : Y`. -/
@[simp]
theorem mem_carrierFamily_iff {H : Y → Subgroup G} {F : Set G} :
    F ∈ carrierFamily H ↔ ∃ y : Y, (H y : Set G) = F := Iff.rfl

/-- The left coset family `{g • (H y : Set G) | g : G, y : Y}` of `H : Y → Subgroup G`. -/
def leftCosetFamily (H : Y → Subgroup G) : Set (Set G) :=
  {C : Set G | ∃ (g : G) (y : Y), C = (fun h ↦ g * h) '' (H y : Set G)}

/-- Definitional equality for `Subgroup.leftCosetFamily`. -/
theorem leftCosetFamily_def (H : Y → Subgroup G) :
    leftCosetFamily H = {C : Set G | ∃ (g : G) (y : Y), C = (fun h ↦ g * h) '' (H y : Set G)} :=
  rfl

/-- Membership in `Subgroup.leftCosetFamily H` is equivalent to being a left coset
`(fun h ↦ g * h) '' (H y : Set G)` for some `g : G` and `y : Y`. -/
@[simp]
theorem mem_leftCosetFamily_iff {H : Y → Subgroup G} {C : Set G} :
    C ∈ leftCosetFamily H ↔ ∃ (g : G) (y : Y), C = (fun h ↦ g * h) '' (H y : Set G) := Iff.rfl

/-- Every subgroup carrier `H y` is a left coset `1 * H y`, so
`carrierFamily H ⊆ leftCosetFamily H`. -/
theorem carrierFamily_subset_leftCosetFamily (H : Y → Subgroup G) :
    carrierFamily H ⊆ leftCosetFamily H := by
  rintro _ ⟨y, rfl⟩
  refine ⟨1, y, ?_⟩
  ext x
  simp

/-- If `I : Finset Y` is irredundant for `H` and `2 ^ m ≤ I.card`, then `carrierFamily H` shatters
an `m`-element `Finset G` constructed from `Subgroup.irredundantProd`. -/
theorem exists_shattersFamily_carrierFamily_of_two_pow_le_card {H : Y → Subgroup G} {I : Finset Y}
    (hIrr : IsIrredundantFamily H I) {m : ℕ} (hm : 2 ^ m ≤ I.card) :
    ∃ B : Finset G, B.card = m ∧ Set.ShattersFamily (carrierFamily H) (B : Set G) := by
  classical
  obtain ⟨g, hg_mem, hg_notMem⟩ := hIrr.exists_witness_map
  have hcard_pow : Fintype.card (Finset (Fin m)) ≤ Fintype.card I := by
    simpa [Fintype.card_finset, Fintype.card_fin, Fintype.card_coe] using hm
  let ePow : Finset (Fin m) ≃ Fin (Fintype.card (Finset (Fin m))) := Fintype.equivFin _
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let η : Finset (Fin m) → I := fun T ↦ eI (Fin.castLE hcard_pow (ePow T))
  have hη_inj : Function.Injective η :=
    eI.injective.comp ((Fin.castLE_injective hcard_pow).comp ePow.injective)
  let S : Fin m → Set Y := fun r ↦ {y : Y | ∃ T : Finset (Fin m), r ∈ T ∧ (η T).1 = y}
  let b : Fin m → G := fun r ↦ irredundantProd I g (S r)
  have hb_mem_iff : ∀ (r : Fin m) (T : Finset (Fin m)), b r ∈ H (η T).1 ↔ r ∈ T := fun r T ↦ by
    rw [irredundantProd_mem_iff hg_mem hg_notMem (S r) (η T).2]
    refine ⟨fun ⟨T', hrT', hEq⟩ ↦ hη_inj (Subtype.ext hEq) ▸ hrT', fun hrT ↦ ⟨T, hrT, rfl⟩⟩
  have hb_inj : Function.Injective b := fun r₁ r₂ hEq ↦ by
    by_contra hne
    have h1 : b r₁ ∈ H (η {r₁}).1 := (hb_mem_iff r₁ {r₁}).mpr (Finset.mem_singleton_self r₁)
    have h2 : b r₂ ∉ H (η {r₁}).1 := by
      rw [hb_mem_iff r₂ {r₁}, Finset.mem_singleton]
      exact Ne.symm hne
    exact h2 (hEq ▸ h1)
  refine ⟨Finset.univ.image b, ?_, fun U hUB ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  · let T : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ b r ∈ U
    refine ⟨(H (η T).1 : Set G), ⟨(η T).1, rfl⟩, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_inter_iff, Finset.mem_image, Finset.mem_univ, true_and, SetLike.mem_coe]
    refine ⟨?_, fun hxU ↦ ?_⟩
    · rintro ⟨⟨r, rfl⟩, hxH⟩
      exact (Finset.mem_filter.mp ((hb_mem_iff r T).mp hxH)).2
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp (hUB hxU)) with ⟨r, -, rfl⟩
      exact ⟨⟨r, rfl⟩, (hb_mem_iff r T).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxU⟩)⟩

/-- Primal Baldwin–Saxl cardinality bound: if `carrierFamily H` shatters no `(d + 1)`-element
`Finset G`, then every irredundant `I : Finset Y` satisfies `I.card ≤ 2 ^ (d + 1) - 1`. -/
theorem card_le_of_not_shattersFamily_carrierFamily {H : Y → Subgroup G} {d : ℕ}
    (hd : ∀ B : Finset G, B.card = d + 1 → ¬ Set.ShattersFamily (carrierFamily H) (B : Set G))
    {I : Finset Y} (hIrr : IsIrredundantFamily H I) :
    I.card ≤ 2 ^ (d + 1) - 1 := by
  have hlt : I.card < 2 ^ (d + 1) := by
    by_contra! hge
    obtain ⟨B, hcard, hshat⟩ := exists_shattersFamily_carrierFamily_of_two_pow_le_card hIrr hge
    exact hd B hcard hshat
  omega

/-- Primal Baldwin–Saxl theorem: if `carrierFamily H` shatters no `(d + 1)`-element `Finset G`,
then `H` has Baldwin–Saxl bound `2 ^ (d + 1) - 1`. -/
theorem hasBaldwinSaxlBound_of_not_shattersFamily_carrierFamily {H : Y → Subgroup G} {d : ℕ}
    (hd : ∀ B : Finset G, B.card = d + 1 → ¬ Set.ShattersFamily (carrierFamily H) (B : Set G)) :
    HasBaldwinSaxlBound H (2 ^ (d + 1) - 1) :=
  hasBaldwinSaxlBound_iff_forall_isIrredundantFamily_card_le.mpr
    fun _ hIrr ↦ card_le_of_not_shattersFamily_carrierFamily hd hIrr

/-- Coset Baldwin–Saxl cardinality bound: if `leftCosetFamily H` shatters no `(d + 1)`-element
`Finset G`, then every irredundant `I : Finset Y` satisfies `I.card ≤ 2 ^ (d + 1) - 1`. -/
theorem card_le_of_not_shattersFamily_leftCosetFamily {H : Y → Subgroup G} {d : ℕ}
    (hd : ∀ B : Finset G, B.card = d + 1 → ¬ Set.ShattersFamily (leftCosetFamily H) (B : Set G))
    {I : Finset Y} (hIrr : IsIrredundantFamily H I) :
    I.card ≤ 2 ^ (d + 1) - 1 :=
  card_le_of_not_shattersFamily_carrierFamily
    (fun B hB hshat ↦ hd B hB (hshat.mono_family (carrierFamily_subset_leftCosetFamily H))) hIrr

/-- Left coset Baldwin–Saxl theorem: if `leftCosetFamily H` shatters no `(d + 1)`-element
`Finset G`, then `H` has Baldwin–Saxl bound `2 ^ (d + 1) - 1`. -/
theorem hasBaldwinSaxlBound_of_not_shattersFamily_leftCosetFamily {H : Y → Subgroup G} {d : ℕ}
    (hd : ∀ B : Finset G, B.card = d + 1 → ¬ Set.ShattersFamily (leftCosetFamily H) (B : Set G)) :
    HasBaldwinSaxlBound H (2 ^ (d + 1) - 1) :=
  hasBaldwinSaxlBound_of_not_shattersFamily_carrierFamily
    fun B hB hshat ↦ hd B hB (hshat.mono_family (carrierFamily_subset_leftCosetFamily H))

end ProductAndBounds

end Subgroup

/-! ### 4. First-Order NIP Baldwin–Saxl Theorem and Coordinate-Kernel Witness -/

namespace FirstOrder.Language

open FirstOrder

section NIPBaldwinSaxl

variable {L : Language.{u, v}} {β : Type u₂} {G : Type w} {Y : Type u₁}
variable [Group G] [L.Structure G]

private lemma not_shattersFamily_carrierFamily_of_not_hasShatteredSetOfCard
    {φ : L.Formula (Fin 1 ⊕ β)} {d : ℕ} (hd : ¬ φ.HasShatteredSetOfCard G d)
    (H : Y → Subgroup G) (b : Y → β → G)
    (hb : ∀ (g : G) (y : Y), g ∈ H y ↔ φ.Realize (Sum.elim (fun _ ↦ g) (b y)))
    (B : Finset G) (hB : B.card = d + 1) :
    ¬ Set.ShattersFamily (Subgroup.carrierFamily H) (B : Set G) := by
  classical
  intro hshat
  have hd_succ : ¬ φ.HasShatteredSetOfCard G (d + 1) :=
    fun h ↦ hd (h.mono (Nat.le_succ d))
  apply hd_succ
  let e : G → (Fin 1 → G) := fun g _ ↦ g
  have he : Function.Injective e := fun g₁ g₂ h ↦ congrFun h 0
  rw [Formula.hasShatteredSetOfCard_iff]
  refine ⟨B.image e, by rw [Finset.card_image_of_injective _ he, hB], ?_⟩
  rw [Formula.shatters_iff]
  intro U hU
  let S : Set G := e ⁻¹' U
  have hSB : S ⊆ (B : Set G) := fun g hg ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hU hg)) with ⟨g', hg', hEq⟩
    exact he hEq ▸ Finset.mem_coe.mpr hg'
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hshat S hSB
  refine ⟨b y, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Formula.mem_fiber_iff]
  refine ⟨?_, fun hxU ↦ ?_⟩
  · rintro ⟨⟨g, hgB, rfl⟩, hxφ⟩
    have hgB_mem : g ∈ (B : Set G) ∩ (H y : Set G) := ⟨hgB, (hb g y).mpr hxφ⟩
    rwa [hy] at hgB_mem
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp (hU hxU)) with ⟨g, hgB, rfl⟩
    have hgBH : g ∈ (B : Set G) ∩ (H y : Set G) := hy.symm ▸ (hxU : g ∈ S)
    exact ⟨⟨g, hgB, rfl⟩, (hb g y).mp hgBH.2⟩

/-- **Baldwin–Saxl theorem for `NIP` formulas**: if `φ : L.Formula (Fin 1 ⊕ β)` fails to shatter a
`d`-element subset in `G` and parameterizes a subgroup family `H : Y → Subgroup G` via
`b : Y → β → G`, then `H` has Baldwin–Saxl bound `2 ^ (d + 1) - 1`. -/
theorem hasBaldwinSaxlBound_of_not_hasShatteredSetOfCard
    {φ : L.Formula (Fin 1 ⊕ β)} {d : ℕ} (hd : ¬ φ.HasShatteredSetOfCard G d)
    (H : Y → Subgroup G) (b : Y → β → G)
    (hb : ∀ (g : G) (y : Y), g ∈ H y ↔ φ.Realize (Sum.elim (fun _ ↦ g) (b y))) :
    Subgroup.HasBaldwinSaxlBound H (2 ^ (d + 1) - 1) :=
  Subgroup.hasBaldwinSaxlBound_of_not_shattersFamily_carrierFamily
    (not_shattersFamily_carrierFamily_of_not_hasShatteredSetOfCard hd H b hb)

/-- **First-order Baldwin–Saxl theorem**: if `φ : L.Formula (Fin 1 ⊕ β)` is `NIP` in an
`L`-structure group `G`, then any subgroup family `H : Y → Subgroup G` uniformly defined by
instances `φ(x; b y)` admits a uniform Baldwin–Saxl bound `N : ℕ`. -/
theorem Formula.IsNIPIn.exists_hasBaldwinSaxlBound
    {φ : L.Formula (Fin 1 ⊕ β)} (hφ : φ.IsNIPIn G)
    (H : Y → Subgroup G) (b : Y → β → G)
    (hb : ∀ (g : G) (y : Y), g ∈ H y ↔ φ.Realize (Sum.elim (fun _ ↦ g) (b y))) :
    ∃ N : ℕ, Subgroup.HasBaldwinSaxlBound H N := by
  obtain ⟨d, hd⟩ := Formula.isNIPIn_iff.mp hφ
  exact ⟨2 ^ (d + 1) - 1, hasBaldwinSaxlBound_of_not_hasShatteredSetOfCard hd H b hb⟩

end NIPBaldwinSaxl

end FirstOrder.Language

namespace Subgroup

section SharpnessAndWitnesses

/-- The coordinate-projection kernel family on `G × G` indexed by `Fin 2`:
`coordKer 0 = ker fst` and `coordKer 1 = ker snd`. -/
def coordKer {G : Type u} [Group G] : Fin 2 → Subgroup (G × G)
  | 0 => (MonoidHom.fst G G).ker
  | 1 => (MonoidHom.snd G G).ker

/-- Definitional evaluation of `Subgroup.coordKer` at `0`. -/
@[simp, grind =]
theorem coordKer_zero {G : Type u} [Group G] :
    coordKer (G := G) 0 = (MonoidHom.fst G G).ker := rfl

/-- Definitional evaluation of `Subgroup.coordKer` at `1`. -/
@[simp, grind =]
theorem coordKer_one {G : Type u} [Group G] :
    coordKer (G := G) 1 = (MonoidHom.snd G G).ker := rfl

/-- For any nontrivial group `G`, `Finset.univ : Finset (Fin 2)` is irredundant for `coordKer`. -/
theorem isIrredundantFamily_univ_coordKer {G : Type u} [Group G] [Nontrivial G] :
    IsIrredundantFamily (coordKer (G := G)) Finset.univ := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  rw [isIrredundantFamily_iff_exists]
  intro i _
  fin_cases i
  · refine ⟨(g, 1), fun j _ hne ↦ ?_, hg⟩
    fin_cases j
    · exact (hne rfl).elim
    · rfl
  · refine ⟨(1, g), fun j _ hne ↦ ?_, hg⟩
    fin_cases j
    · rfl
    · exact (hne rfl).elim

private lemma zmod_two_eq_one_of_ne_zero : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide

private lemma multiplicative_zmod_two_eq_of_ne_one {x : Multiplicative (ZMod 2)} (hx : x ≠ 1) :
    x = Multiplicative.ofAdd 1 := by
  have hz : x.toAdd ≠ 0 := fun h ↦ hx (Multiplicative.toAdd.injective h)
  exact Multiplicative.toAdd.injective (zmod_two_eq_one_of_ne_zero x.toAdd hz)

/-- On `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`, the coordinate-kernel family
`coordKer` shatters no `2`-element subset (witnessing `d = 1` in the primal Baldwin–Saxl bound). -/
theorem not_shattersFamily_carrierFamily_coordKer_two
    (A : Finset (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) (hcard : A.card = 2) :
    ¬ Set.ShattersFamily
      (carrierFamily (coordKer (G := Multiplicative (ZMod 2)))) (A : Set _) := by
  intro hshat
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  let P := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  by_cases h1 : (1 : P) ∈ ({u, v} : Finset P)
  · obtain ⟨F, hF_mem, hF⟩ := hshat ∅ (Set.empty_subset _)
    rcases mem_carrierFamily_iff.mp hF_mem with ⟨y, rfl⟩
    have hmem : (1 : P) ∈ (({u, v} : Finset P) : Set P) ∩
        (coordKer (G := Multiplicative (ZMod 2)) y : Set P) :=
      ⟨Finset.mem_coe.mpr h1, (coordKer (G := Multiplicative (ZMod 2)) y).one_mem⟩
    rw [hF] at hmem
    exact hmem
  · obtain ⟨F, hF_mem, hF⟩ := hshat (({u, v} : Finset P) : Set P) Set.Subset.rfl
    rcases mem_carrierFamily_iff.mp hF_mem with ⟨y, rfl⟩
    have hu_in : u ∈ (({u, v} : Finset P) : Set P) := by simp
    have hv_in : v ∈ (({u, v} : Finset P) : Set P) := by simp
    rw [← hF] at hu_in hv_in
    have hu : u ∈ coordKer y := hu_in.2
    have hv : v ∈ coordKer y := hv_in.2
    have hu1 : u ≠ 1 := fun h ↦ h1 (h ▸ by simp)
    have hv1 : v ≠ 1 := fun h ↦ h1 (h ▸ by simp)
    fin_cases y
    · have hu_fst : u.1 = 1 := hu
      have hv_fst : v.1 = 1 := hv
      have hu_snd : u.2 ≠ 1 := fun h ↦ hu1 (Prod.ext hu_fst h)
      have hv_snd : v.2 ≠ 1 := fun h ↦ hv1 (Prod.ext hv_fst h)
      exact huv (Prod.ext (hu_fst.trans hv_fst.symm)
        ((multiplicative_zmod_two_eq_of_ne_one hu_snd).trans
          (multiplicative_zmod_two_eq_of_ne_one hv_snd).symm))
    · have hu_snd : u.2 = 1 := hu
      have hv_snd : v.2 = 1 := hv
      have hu_fst : u.1 ≠ 1 := fun h ↦ hu1 (Prod.ext h hu_snd)
      have hv_fst : v.1 ≠ 1 := fun h ↦ hv1 (Prod.ext h hv_snd)
      exact huv (Prod.ext ((multiplicative_zmod_two_eq_of_ne_one hu_fst).trans
        (multiplicative_zmod_two_eq_of_ne_one hv_fst).symm)
        (hu_snd.trans hv_snd.symm))

/-- Failure of the linear bound `d = 1` in the primal Baldwin–Saxl setting: `coordKer` on
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` does not have Baldwin–Saxl bound `1`. -/
theorem not_hasBaldwinSaxlBound_coordKer_one :
    ¬ HasBaldwinSaxlBound (coordKer (G := Multiplicative (ZMod 2))) 1 := fun h ↦ by
  have hle := h.card_le_of_isIrredundantFamily
    (isIrredundantFamily_univ_coordKer (G := Multiplicative (ZMod 2)))
  exact absurd hle (by decide)

/-- Primal Baldwin–Saxl bound `2 ^ (1 + 1) - 1 = 3` for `coordKer` on
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
theorem hasBaldwinSaxlBound_coordKer_three :
    HasBaldwinSaxlBound (coordKer (G := Multiplicative (ZMod 2))) 3 :=
  hasBaldwinSaxlBound_of_not_shattersFamily_carrierFamily (d := 1)
    not_shattersFamily_carrierFamily_coordKer_two

/-- Positive `[Nontrivial]` witness for `Subgroup.IsIrredundantFamily` on a `2`-element set. -/
theorem exists_nontrivial_isIrredundantFamily :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Fin 2 → Subgroup G) (I : Finset (Fin 2)),
      I.Nonempty ∧ IsIrredundantFamily H I :=
  ⟨Multiplicative (ZMod 2) × Multiplicative (ZMod 2), inferInstance, inferInstance,
    coordKer, Finset.univ, Finset.univ_nonempty, isIrredundantFamily_univ_coordKer⟩

/-- Negative `[Nontrivial]` witness for `Subgroup.IsIrredundantFamily`. -/
theorem exists_nontrivial_not_isIrredundantFamily :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Fin 2 → Subgroup G) (I : Finset (Fin 2)),
      ¬ IsIrredundantFamily H I :=
  ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, fun _ ↦ ⊤, Finset.univ,
    fun h ↦ (isIrredundantFamily_iff.mp h) 0 (Finset.mem_univ 0) le_top⟩

/-- Positive `[Nontrivial]` witness for `Subgroup.HasBaldwinSaxlBound`. -/
theorem exists_nontrivial_hasBaldwinSaxlBound :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Fin 2 → Subgroup G),
      HasBaldwinSaxlBound H 3 :=
  ⟨Multiplicative (ZMod 2) × Multiplicative (ZMod 2), inferInstance, inferInstance,
    coordKer, hasBaldwinSaxlBound_coordKer_three⟩

/-- Negative `[Nontrivial]` witness for `Subgroup.HasBaldwinSaxlBound`. -/
theorem exists_nontrivial_not_hasBaldwinSaxlBound :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Fin 2 → Subgroup G),
      ¬ HasBaldwinSaxlBound H 1 :=
  ⟨Multiplicative (ZMod 2) × Multiplicative (ZMod 2), inferInstance, inferInstance,
    coordKer, not_hasBaldwinSaxlBound_coordKer_one⟩

/-- Positive `[Nontrivial]` witness for `Subgroup.IsConjInvariantFamily`. -/
theorem exists_nontrivial_isConjInvariantFamily :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (𝒟 : Set (Subgroup G)),
      𝒟.Nonempty ∧ IsConjInvariantFamily 𝒟 :=
  ⟨Multiplicative (ZMod 2) × Multiplicative (ZMod 2), inferInstance, inferInstance,
    Set.range (coordKer (G := Multiplicative (ZMod 2))), Set.range_nonempty _,
    isConjInvariantFamily_of_forall_normal (by rintro _ ⟨i, rfl⟩; fin_cases i <;> infer_instance)⟩

/-- Negative `[Nontrivial]` witness for `Subgroup.IsConjInvariantFamily` on `Equiv.Perm (Fin 3)`. -/
theorem not_isConjInvariantFamily_singleton_centralizer_swap :
    ¬ IsConjInvariantFamily
      ({Subgroup.centralizer ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))} :
        Set (Subgroup (Equiv.Perm (Fin 3)))) := by
  intro h
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hmem := Set.mem_singleton_iff.mp (h s12 _ (Set.mem_singleton _))
  have hx : s02 ∈ Subgroup.map (MulAut.conj s12).toMonoidHom (Subgroup.centralizer {s01}) :=
    Subgroup.mem_map.mpr ⟨s01, Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; rfl), by decide⟩
  rw [hmem, Subgroup.mem_centralizer_iff] at hx
  exact absurd (hx s01 (Set.mem_singleton _)) (by decide)

/-- Existential negative `[Nontrivial]` witness for `Subgroup.IsConjInvariantFamily`. -/
theorem exists_nontrivial_not_isConjInvariantFamily :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (𝒟 : Set (Subgroup G)),
      𝒟.Nonempty ∧ ¬ IsConjInvariantFamily 𝒟 :=
  ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance,
    {Subgroup.centralizer {Equiv.swap (0 : Fin 3) 1}}, Set.singleton_nonempty _,
    not_isConjInvariantFamily_singleton_centralizer_swap⟩

end SharpnessAndWitnesses

end Subgroup
