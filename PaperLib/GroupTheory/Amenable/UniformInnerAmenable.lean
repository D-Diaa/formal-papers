/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Amenable.InnerAmenable
public import PaperLib.ModelTheory.Saturation.Frayne

/-!
# Uniformly Amenable and Uniformly Inner-Amenable Groups

This module develops uniform amenability (`Group.IsUniformlyAmenable`), uniform inner amenability
(`Group.IsUniformlyInnerAmenable`), and uniform diffuse inner amenability
(`Group.IsUniformlyDiffuseInnerAmenable`) in the first-order language of groups `Language.group`,
following Isaac Goldbring (*A non-uniformly inner amenable group*) and Kerr–Tucker-Drob's
conjugation Følner characterization. All results are proved under standard Lean axioms.

## Main definitions

* `Group.IsUniformlyAmenable`: uniform `(S, 1/n)`-Følner sets with cardinality bounded by `f n`.
* `Group.IsUniformlyInnerAmenable`: uniform `(S, 1/n)`-c-Følner sets in `G \ {1}` with
  cardinality bounded by `f n`.
* `Group.IsUniformlyDiffuseInnerAmenable`: uniform `(S, 1/n)`-c-Følner sets in `G \ {1}` with
  cardinality in `[n, f n]`.
* `Group.cFolnerMatrix`, `Group.cFolnerFormula`, `Group.uniformCFolnerSentence`: quantifier-free
  matrix, existential formula, and first-order sentence encoding finite c-Følner sets in
  `Language.group`.

## Main results

* `Group.isUniformlyAmenable_iff`, `Group.isUniformlyInnerAmenable_iff`,
  `Group.isUniformlyDiffuseInnerAmenable_iff`, `Group.IsCFolnerSet.mono`,
  `Group.IsCFolnerSet.erase_one`: characterizations, monotonicity, and identity removal.
* `Group.IsUniformlyAmenable.hasFoelnerSets`, `Group.IsUniformlyInnerAmenable.isInnerAmenable`,
  `Group.IsUniformlyDiffuseInnerAmenable.isUniformlyInnerAmenable`,
  `Group.IsUniformlyDiffuseInnerAmenable.isDiffuseInnerAmenable`,
  `MulEquiv.isUniformlyAmenable_iff`, `MulEquiv.isUniformlyInnerAmenable_iff`,
  `MulEquiv.isUniformlyDiffuseInnerAmenable_iff`, `Group.IsUniformlyInnerAmenable.prod_of_left`,
  `Group.IsUniformlyInnerAmenable.prod_of_right`: implications, isomorphism invariance, and
  direct products.
* `Group.exists_cFolner_of_realize_cFolnerFormula`, `Group.realize_cFolnerFormula_div_iff`,
  `Group.realize_uniformCFolnerSentence_iff`: semantic equivalence of the first-order c-Følner
  encoding.
* `Subgroup.IsExistentiallyClosed.isInnerAmenable`,
  `Subgroup.IsExistentiallyClosed.isDiffuseInnerAmenable`,
  `Group.IsInnerAmenable.of_elementaryEmbedding`,
  `Group.IsDiffuseInnerAmenable.of_elementaryEmbedding`: descent along existentially closed
  subgroups and elementary embeddings.
* `Group.tfae_isUniformlyInnerAmenable`, `Group.tfae_isUniformlyDiffuseInnerAmenable`,
  `Group.IsUniformlyInnerAmenable.of_elementarilyEquivalent`,
  `FirstOrder.Language.ElementarilyEquivalent.isUniformlyInnerAmenable_iff`,
  `Group.IsUniformlyDiffuseInnerAmenable.of_elementarilyEquivalent`,
  `FirstOrder.Language.ElementarilyEquivalent.isUniformlyDiffuseInnerAmenable_iff`,
  `Group.isInnerAmenable_of_elementarilyEquivalent_of_ultrapower`,
  `Group.isDiffuseInnerAmenable_of_elementarilyEquivalent_of_ultrapower`: model-theoretic `TFAE`
  characterizations and elementary-equivalence invariance.
* `Group.IsICC.of_elementarilyEquivalent`,
  `Group.IsICC.tfae_isUniformlyDiffuseInnerAmenable_isInnerAmenable`: elementary-equivalence
  invariance of ICC and the ICC specialization.
* Separation and non-vacuity witnesses on `Multiplicative ℤ`, `FreeGroup (Fin 2)`,
  `Multiplicative (ZMod 2)`, and `FreeGroup (Fin 2) × Multiplicative (ZMod 2)`.

## References

* E. G. Effros, *Property $\Gamma$ and inner amenability*, Proc. Amer. Math. Soc. **47** (1975),
  483–486, `doi:10.1090/s0002-9939-1975-0355626-6`.
* A. L. T. Paterson, *Amenability*, Math. Surveys Monogr. **29**, Amer. Math. Soc., 1988,
  `doi:10.1090/surv/029`.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer-Verlag, Berlin, 2010, `doi:10.1007/978-3-642-14034-1`.
* S. Vaes, *An inner amenable group whose von Neumann algebra does not have property Gamma*,
  Acta Math. **208** (2012), 389–394, `doi:10.1007/s11511-012-0079-1`.
* U. Haagerup and K. K. Olesen, *Non-inner amenability of the Thompson groups $T$ and $V$*,
  J. Funct. Anal. **272** (2017), 4838–4852, `doi:10.1016/j.jfa.2017.02.003`.
* I. Goldbring, *A non-uniformly inner amenable group*, Bull. Lond. Math. Soc. **52** (2020),
  855–861.
-/

public section

noncomputable section

open Filter FirstOrder FirstOrder.Language
open scoped Finset Pointwise symmDiff

/-! ### 1. Definitions, basic implications, and isomorphism invariance -/

namespace Group

section Defs

variable (G : Type*) [Group G]

/-- A group `G` is **uniformly amenable** if there is a bound `f : ℕ → ℕ` such that for every
`n ≥ 1` and every finite `S ⊆ G` with `#S ≤ n`, there exists a nonempty finite `(S, 1/n)`-
Følner set `T ⊆ G` with `#T ≤ f n`. -/
@[expose] def IsUniformlyAmenable : Prop :=
  let _ := Classical.decEq G
  ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
    T.Nonempty ∧ #T ≤ f n ∧ ∀ s ∈ S, (#((s • T) ∆ T) : ℝ) < (1 / (n : ℝ)) * #T

/-- Definitional unfolding of `Group.IsUniformlyAmenable`. -/
theorem isUniformlyAmenable_def : IsUniformlyAmenable G =
    (let _ := Classical.decEq G
    ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
      T.Nonempty ∧ #T ≤ f n ∧
        ∀ s ∈ S, (#((s • T) ∆ T) : ℝ) < (1 / (n : ℝ)) * #T) := rfl

/-- A group `G` is **uniformly inner amenable** if there is a bound `f : ℕ → ℕ` such that for
every `n ≥ 1` and every finite `S ⊆ G` with `#S ≤ n`, there exists a nonempty finite
`(S, 1/n)`-c-Følner set `T ⊆ G \ {1}` with `#T ≤ f n`. -/
@[expose] def IsUniformlyInnerAmenable : Prop :=
  let _ := Classical.decEq G
  ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
    T.Nonempty ∧ (1 : G) ∉ T ∧ #T ≤ f n ∧ IsCFolnerSet S (1 / (n : ℝ)) T

/-- Definitional unfolding of `Group.IsUniformlyInnerAmenable`. -/
theorem isUniformlyInnerAmenable_def : IsUniformlyInnerAmenable G =
    (let _ := Classical.decEq G
    ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
      T.Nonempty ∧ (1 : G) ∉ T ∧ #T ≤ f n ∧ IsCFolnerSet S (1 / (n : ℝ)) T) := rfl

/-- A group `G` is **uniformly diffusely inner amenable** if there is a bound `f : ℕ → ℕ` such
that for every `n ≥ 1` and every finite `S ⊆ G` with `#S ≤ n`, there exists a finite
`(S, 1/n)`-c-Følner set `T ⊆ G \ {1}` with `n ≤ #T ≤ f n`. -/
@[expose] def IsUniformlyDiffuseInnerAmenable : Prop :=
  let _ := Classical.decEq G
  ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
    (1 : G) ∉ T ∧ n ≤ #T ∧ #T ≤ f n ∧ IsCFolnerSet S (1 / (n : ℝ)) T

/-- Definitional unfolding of `Group.IsUniformlyDiffuseInnerAmenable`. -/
theorem isUniformlyDiffuseInnerAmenable_def : IsUniformlyDiffuseInnerAmenable G =
    (let _ := Classical.decEq G
    ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
      (1 : G) ∉ T ∧ n ≤ #T ∧ #T ≤ f n ∧ IsCFolnerSet S (1 / (n : ℝ)) T) := rfl

end Defs

section Basic

variable {G : Type*} [Group G]

/-- Characterization of `Group.IsUniformlyAmenable` for an arbitrary `DecidableEq G` instance. -/
theorem isUniformlyAmenable_iff [DecidableEq G] : IsUniformlyAmenable G ↔
    ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
      T.Nonempty ∧ #T ≤ f n ∧
        ∀ s ∈ S, (#((s • T) ∆ T) : ℝ) < (1 / (n : ℝ)) * #T := by
  rw [isUniformlyAmenable_def]; convert Iff.rfl

/-- Characterization of `Group.IsUniformlyInnerAmenable` for an arbitrary `DecidableEq G`
instance. -/
theorem isUniformlyInnerAmenable_iff [DecidableEq G] : IsUniformlyInnerAmenable G ↔
    ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
      T.Nonempty ∧ (1 : G) ∉ T ∧ #T ≤ f n ∧ IsCFolnerSet S (1 / (n : ℝ)) T := by
  rw [isUniformlyInnerAmenable_def]; convert Iff.rfl

/-- Characterization of `Group.IsUniformlyDiffuseInnerAmenable` for an arbitrary `DecidableEq G`
instance. -/
theorem isUniformlyDiffuseInnerAmenable_iff [DecidableEq G] : IsUniformlyDiffuseInnerAmenable G ↔
    ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ S : Finset G, #S ≤ n → ∃ T : Finset G,
      (1 : G) ∉ T ∧ n ≤ #T ∧ #T ≤ f n ∧ IsCFolnerSet S (1 / (n : ℝ)) T := by
  rw [isUniformlyDiffuseInnerAmenable_def]; convert Iff.rfl

/-- Monotonicity of `Group.IsCFolnerSet` in `S` and `ε`. -/
theorem IsCFolnerSet.mono [DecidableEq G] {S S' : Finset G} {ε ε' : ℝ} {T : Finset G}
    (hT : IsCFolnerSet S ε T) (hS : S' ⊆ S) (hε : ε ≤ ε') : IsCFolnerSet S' ε' T := by
  rw [isCFolnerSet_iff] at hT ⊢
  exact ⟨hT.1, fun g hg ↦ (hT.2 g (hS hg)).trans_le
    (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))⟩

/-- Removing `1` from a sufficiently large `(S, ε/2)`-c-Følner set preserves the
`(S, ε)`-c-Følner property without losing more than one element. -/
theorem IsCFolnerSet.erase_one [DecidableEq G] {S : Finset G} {ε : ℝ} {T : Finset G}
    (hε : 0 < ε) (hcard : 2 ≤ #T) (hT : IsCFolnerSet S (ε / 2) T) :
    (1 : G) ∉ T.erase 1 ∧ #T - 1 ≤ #(T.erase 1) ∧ IsCFolnerSet S ε (T.erase 1) := by
  rw [isCFolnerSet_iff] at hT
  have h1 : (1 : G) ∉ T.erase 1 := Finset.notMem_erase 1 T
  have hsub_card : #T - 1 ≤ #(T.erase 1) := Finset.pred_card_le_card_erase
  have hne : (T.erase 1).Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨h1, hsub_card, isCFolnerSet_iff.2 ⟨hne, fun g hg ↦ ?_⟩⟩
  let φ : G → G := fun t ↦ g * t * g⁻¹
  have hφ_one : ∀ t : G, φ t = 1 ↔ t = 1 := fun t ↦ by simp [φ, mul_eq_one_iff_eq_inv]
  have him : (T.erase 1).image φ = (T.image φ).erase 1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨t, ⟨ht1, ht⟩, rfl⟩
      exact ⟨(hφ_one t).not.2 ht1, t, ht, rfl⟩
    · rintro ⟨hx1, t, ht, rfl⟩
      exact ⟨t, ⟨fun ht1 ↦ hx1 ((hφ_one t).2 ht1), ht⟩, rfl⟩
  have hsd : ((T.erase 1).image φ) ∆ (T.erase 1) ⊆ (T.image φ) ∆ T := by
    rw [him]
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_erase] at hx ⊢
    tauto
  have hle_sd :
      (#(((T.erase 1).image φ) ∆ (T.erase 1)) : ℝ) ≤ (#((T.image φ) ∆ T) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsd
  have hle_T : (#T : ℝ) ≤ 2 * (#(T.erase 1) : ℝ) := by
    exact_mod_cast (show #T ≤ 2 * #(T.erase 1) by omega)
  calc (#(((T.erase 1).image φ) ∆ (T.erase 1)) : ℝ)
      ≤ (#((T.image φ) ∆ T) : ℝ) := hle_sd
    _ < (ε / 2) * #T := hT.2 g hg
    _ ≤ (ε / 2) * (2 * #(T.erase 1)) := mul_le_mul_of_nonneg_left hle_T (by positivity)
    _ = ε * #(T.erase 1) := by ring

private lemma one_div_le_of_ceil_le {ε : ℝ} {n : ℕ} (hε : 0 < ε)
    (hle : Nat.ceil (1 / ε) ≤ n) : 1 / (n : ℝ) ≤ ε :=
  (one_div_le (by exact_mod_cast (Nat.ceil_pos.2 (one_div_pos.2 hε)).trans_le hle) hε).2
    ((Nat.le_ceil _).trans (by exact_mod_cast hle))

/-- Every uniformly diffusely inner amenable group is uniformly inner amenable. -/
theorem IsUniformlyDiffuseInnerAmenable.isUniformlyInnerAmenable
    (h : IsUniformlyDiffuseInnerAmenable G) : IsUniformlyInnerAmenable G := by
  classical
  obtain ⟨f, hf⟩ := isUniformlyDiffuseInnerAmenable_iff.1 h
  refine isUniformlyInnerAmenable_iff.2 ⟨f, fun n hn S hS ↦ ?_⟩
  obtain ⟨T, h1, -, hTf, hcf⟩ := hf n hn S hS
  exact ⟨T, (isCFolnerSet_iff.1 hcf).1, h1, hTf, hcf⟩

/-- Every uniformly inner amenable group is inner amenable. -/
theorem IsUniformlyInnerAmenable.isInnerAmenable (h : IsUniformlyInnerAmenable G) :
    IsInnerAmenable G := by
  classical
  rw [isInnerAmenable_iff_cFolner]
  obtain ⟨f, hf⟩ := isUniformlyInnerAmenable_iff.1 h
  intro S ε hε
  let n : ℕ := max 1 (max #S (Nat.ceil (1 / ε)))
  obtain ⟨T, hTne, hT1, -, hTcf⟩ :=
    hf n (le_max_left _ _) S ((le_max_left _ _).trans (le_max_right _ _))
  exact ⟨T, hTne, hT1,
    hTcf.mono Finset.Subset.rfl
      (one_div_le_of_ceil_le hε ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- Every uniformly diffusely inner amenable group is diffusely inner amenable. -/
theorem IsUniformlyDiffuseInnerAmenable.isDiffuseInnerAmenable
    (h : IsUniformlyDiffuseInnerAmenable G) : IsDiffuseInnerAmenable G := by
  classical
  rw [isDiffuseInnerAmenable_iff_arbitrarily_large_cFolner]
  obtain ⟨f, hf⟩ := isUniformlyDiffuseInnerAmenable_iff.1 h
  intro S ε hε m
  let n : ℕ := max 1 (max m (max #S (Nat.ceil (1 / ε))))
  obtain ⟨T, -, hnT, -, hTcf⟩ :=
    hf n (le_max_left _ _) S (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  exact ⟨T, ((le_max_left _ _).trans (le_max_right _ _)).trans hnT,
    hTcf.mono Finset.Subset.rfl (one_div_le_of_ceil_le hε
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))⟩

/-- Every uniformly amenable group admits counting-measure Følner sets. -/
theorem IsUniformlyAmenable.hasFoelnerSets (h : IsUniformlyAmenable G) :
    TauCeti.HasFoelnerSets G := by
  classical
  rw [TauCeti.hasFoelnerSets_iff]
  obtain ⟨f, hf⟩ := isUniformlyAmenable_iff.1 h
  intro S ε hε
  let n : ℕ := max 1 (max #S (Nat.ceil (1 / ε)))
  obtain ⟨T, hTne, -, hT⟩ :=
    hf n (le_max_left _ _) S ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨T, hTne, fun g hg ↦ (hT g hg).trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right
    (one_div_le_of_ceil_le hε ((le_max_right _ _).trans (le_max_right _ _))) (Nat.cast_nonneg _)

/-- No subsingleton (trivial) group is uniformly inner amenable. -/
@[simp]
theorem not_isUniformlyInnerAmenable_of_subsingleton [Subsingleton G] :
    ¬ IsUniformlyInnerAmenable G :=
  fun h ↦ not_isInnerAmenable_of_subsingleton h.isInnerAmenable

/-- No finite group is uniformly diffusely inner amenable. -/
@[simp]
theorem not_isUniformlyDiffuseInnerAmenable_of_finite [Finite G] :
    ¬ IsUniformlyDiffuseInnerAmenable G :=
  fun h ↦ not_isDiffuseInnerAmenable_of_finite h.isDiffuseInnerAmenable

/-- Uniform amenability transfers along group isomorphisms. -/
theorem IsUniformlyAmenable.of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (h : IsUniformlyAmenable G) : IsUniformlyAmenable H := by
  classical
  obtain ⟨f, hf⟩ := isUniformlyAmenable_iff.1 h
  refine isUniformlyAmenable_iff.2 ⟨f, fun n hn S hS ↦ ?_⟩
  obtain ⟨T, hTne, hTf, hT⟩ := hf n hn (S.image e.symm) (Finset.card_image_le.trans hS)
  refine ⟨T.image e, hTne.image _, Finset.card_image_le.trans hTf, fun g hg ↦ ?_⟩
  have heq : (g • T.image e) ∆ T.image e = ((e.symm g • T) ∆ T).image e := by
    rw [Finset.image_symmDiff _ _ e.injective, Finset.image_smul_distrib, e.apply_symm_apply]
  rw [heq, Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective]
  exact hT (e.symm g) (Finset.mem_image_of_mem _ hg)

private lemma cFolnerSet_image_conjMap {H : Type*} [Group H] [DecidableEq G] [DecidableEq H]
    (ι : G → H) (π : H → G) (hι : Function.Injective ι) (hι1 : ∀ t, ι t = 1 → t = 1)
    (hconj : ∀ s t, s * ι t * s⁻¹ = ι (π s * t * (π s)⁻¹)) {S : Finset H} {ε : ℝ}
    {T : Finset G} (hT1 : (1 : G) ∉ T) (hcf : IsCFolnerSet (S.image π) ε T) :
    (1 : H) ∉ T.image ι ∧ #(T.image ι) = #T ∧ IsCFolnerSet S ε (T.image ι) := by
  obtain ⟨hTne, hTcf⟩ := isCFolnerSet_iff.1 hcf
  have hcard : #(T.image ι) = #T := Finset.card_image_of_injective _ hι
  refine ⟨fun h1 ↦ ?_, hcard, isCFolnerSet_iff.2 ⟨hTne.image _, fun g hg ↦ ?_⟩⟩
  · obtain ⟨t, ht, hte⟩ := Finset.mem_image.1 h1; exact hT1 (hι1 t hte ▸ ht)
  · have him : (T.image ι).image (fun t ↦ g * t * g⁻¹) =
        (T.image (fun t ↦ π g * t * (π g)⁻¹)).image ι := by
      ext y; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨π g * t * (π g)⁻¹, ⟨t, ht, rfl⟩, (hconj g t).symm⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨ι t, ⟨t, ht, rfl⟩, hconj g t⟩
    rw [him, ← Finset.image_symmDiff _ _ hι, Finset.card_image_of_injective _ hι, hcard]
    exact hTcf (π g) (Finset.mem_image_of_mem _ hg)

/-- Uniform inner amenability transfers along group isomorphisms. -/
theorem IsUniformlyInnerAmenable.of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (h : IsUniformlyInnerAmenable G) : IsUniformlyInnerAmenable H := by
  classical
  obtain ⟨f, hf⟩ := isUniformlyInnerAmenable_iff.1 h
  refine isUniformlyInnerAmenable_iff.2 ⟨f, fun n hn S hS ↦ ?_⟩
  obtain ⟨T, hTne, hT1, hTf, hcf⟩ := hf n hn (S.image e.symm) (Finset.card_image_le.trans hS)
  obtain ⟨h1, hcard, hcf'⟩ := cFolnerSet_image_conjMap e e.symm e.injective
    (fun _ ht ↦ e.map_eq_one_iff.1 ht) (fun s t ↦ by simp) hT1 hcf
  exact ⟨T.image e, hTne.image _, h1, hcard.le.trans hTf, hcf'⟩

/-- Uniform diffuse inner amenability transfers along group isomorphisms. -/
theorem IsUniformlyDiffuseInnerAmenable.of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (h : IsUniformlyDiffuseInnerAmenable G) : IsUniformlyDiffuseInnerAmenable H := by
  classical
  obtain ⟨f, hf⟩ := isUniformlyDiffuseInnerAmenable_iff.1 h
  refine isUniformlyDiffuseInnerAmenable_iff.2 ⟨f, fun n hn S hS ↦ ?_⟩
  obtain ⟨T, hT1, hnT, hTf, hcf⟩ := hf n hn (S.image e.symm) (Finset.card_image_le.trans hS)
  obtain ⟨h1, hcard, hcf'⟩ := cFolnerSet_image_conjMap e e.symm e.injective
    (fun _ ht ↦ e.map_eq_one_iff.1 ht) (fun s t ↦ by simp) hT1 hcf
  exact ⟨T.image e, h1, hcard ▸ hnT, hcard ▸ hTf, hcf'⟩

/-- Direct product with an arbitrary group on the right preserves uniform inner amenability. -/
theorem IsUniformlyInnerAmenable.prod_of_left {H : Type*} [Group H]
    (h : IsUniformlyInnerAmenable G) : IsUniformlyInnerAmenable (G × H) := by
  classical
  obtain ⟨f, hf⟩ := isUniformlyInnerAmenable_iff.1 h
  refine isUniformlyInnerAmenable_iff.2 ⟨f, fun n hn S hS ↦ ?_⟩
  obtain ⟨T, hTne, hT1, hTf, hcf⟩ := hf n hn (S.image Prod.fst) (Finset.card_image_le.trans hS)
  let ι : G → G × H := fun g ↦ (g, 1)
  obtain ⟨h1, hcard, hcf'⟩ := cFolnerSet_image_conjMap ι Prod.fst
    (fun _ _ ht ↦ congrArg Prod.fst ht) (fun _ ht ↦ congrArg Prod.fst ht)
    (fun s t ↦ Prod.ext rfl (by simp [ι])) hT1 hcf
  exact ⟨T.image ι, hTne.image _, h1, hcard.le.trans hTf, hcf'⟩

/-- Direct product with an arbitrary group on the left preserves uniform inner amenability. -/
theorem IsUniformlyInnerAmenable.prod_of_right {H : Type*} [Group H]
    (h : IsUniformlyInnerAmenable H) : IsUniformlyInnerAmenable (G × H) :=
  (h.prod_of_left (H := G)).of_mulEquiv MulEquiv.prodComm

end Basic

end Group

namespace MulEquiv

/-- Uniform amenability is invariant under group isomorphisms. -/
theorem isUniformlyAmenable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsUniformlyAmenable G ↔ Group.IsUniformlyAmenable H :=
  ⟨Group.IsUniformlyAmenable.of_mulEquiv e, Group.IsUniformlyAmenable.of_mulEquiv e.symm⟩

/-- Uniform inner amenability is invariant under group isomorphisms. -/
theorem isUniformlyInnerAmenable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsUniformlyInnerAmenable G ↔ Group.IsUniformlyInnerAmenable H :=
  ⟨Group.IsUniformlyInnerAmenable.of_mulEquiv e,
    Group.IsUniformlyInnerAmenable.of_mulEquiv e.symm⟩

/-- Uniform diffuse inner amenability is invariant under group isomorphisms. -/
theorem isUniformlyDiffuseInnerAmenable_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsUniformlyDiffuseInnerAmenable G ↔ Group.IsUniformlyDiffuseInnerAmenable H :=
  ⟨Group.IsUniformlyDiffuseInnerAmenable.of_mulEquiv e,
    Group.IsUniformlyDiffuseInnerAmenable.of_mulEquiv e.symm⟩

end MulEquiv

/-! ### 2. First-order existential encoding of finite `c`-Følner sets and descent -/

section ExistentialEncoding

private def finEquivFinset {α : Type*} (S : Finset α) {k : ℕ} (hk : #S = k) : Fin k ≃ S :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hk)).symm

private lemma image_finEquivFinset {α : Type*} [DecidableEq α] (S : Finset α) {k : ℕ}
    (hk : #S = k) : Finset.univ.image (fun i : Fin k ↦ (finEquivFinset S hk i).1) = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (finEquivFinset S hk i).2,
    fun hx ↦ ⟨(finEquivFinset S hk).symm ⟨x, hx⟩, by simp⟩⟩

private lemma card_conj_symmDiff_eq {G : Type*} [Group G] [DecidableEq G]
    {m : ℕ} {t : Fin m → G} (ht : Function.Injective t) (g : G) :
    #(((Finset.univ.image t).image (fun x ↦ g * x * g⁻¹)) ∆ (Finset.univ.image t)) =
      2 * #(Finset.univ.filter fun j : Fin m ↦ ∀ l : Fin m, g * t j * g⁻¹ ≠ t l) := by
  let T : Finset G := Finset.univ.image t
  let φ : G → G := fun x ↦ g * x * g⁻¹
  have hφ : Function.Injective φ := fun x y h ↦ by
    have := congrArg (fun z ↦ g⁻¹ * z * g) h; simpa [φ, mul_assoc] using this
  have hcard_eq : #(T.image φ) = #T := Finset.card_image_of_injective _ hφ
  have h1 := Finset.card_inter_add_card_sdiff (T.image φ) T
  have h2 := Finset.card_inter_add_card_sdiff T (T.image φ)
  rw [Finset.inter_comm T (T.image φ)] at h2
  have hdisj : Disjoint (T.image φ \ T) (T \ T.image φ) :=
    Finset.disjoint_left.2 fun _ h₁ h₂ ↦
      (Finset.mem_sdiff.1 h₁).2 (Finset.mem_sdiff.1 h₂).1
  have hsymm : #((T.image φ) ∆ T) = #(T.image φ \ T) + #(T \ T.image φ) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  have him :
      (Finset.univ.filter fun j : Fin m ↦ ∀ l : Fin m, φ (t j) ≠ t l).image (φ ∘ t) =
        T.image φ \ T := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Function.comp_apply, T]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨t j, ⟨j, rfl⟩, rfl⟩, fun ⟨l, hl⟩ ↦ hj l hl.symm⟩
    · rintro ⟨⟨_, ⟨j, rfl⟩, rfl⟩, hyT⟩
      exact ⟨j, fun l hl ↦ hyT ⟨l, hl.symm⟩, rfl⟩
  have hcard_im :
      #(Finset.univ.filter fun j : Fin m ↦ ∀ l : Fin m, φ (t j) ≠ t l) =
        #(T.image φ \ T) := by
    rw [← him, Finset.card_image_of_injective _ (hφ.comp ht)]
  change #((T.image φ) ∆ T) =
    2 * #(Finset.univ.filter fun j : Fin m ↦ ∀ l : Fin m, φ (t j) ≠ t l)
  omega

end ExistentialEncoding

namespace Group

open TauCeti.Group

/-- Quantifier-free `Language.group`-matrix asserting that a tuple `t : Fin m → G` consists of
`m` pairwise distinct non-identity elements and that for each `i : Fin k` at most `b` indices
`j : Fin m` satisfy `s i * t j * (s i)⁻¹ ∉ range t`. -/
@[expose] def cFolnerMatrix (k m b : ℕ) : Language.group.BoundedFormula (Fin k) m :=
  let sVar : Fin k → Language.group.Term (Fin k ⊕ Fin m) := fun i ↦ Term.var (Sum.inl i)
  let tVar : Fin m → Language.group.Term (Fin k ⊕ Fin m) := fun j ↦ Term.var (Sum.inr j)
  let nonOne : Language.group.BoundedFormula (Fin k) m :=
    BoundedFormula.iInf fun j : Fin m ↦ ∼((tVar j) =' 1)
  let inj : Language.group.BoundedFormula (Fin k) m :=
    BoundedFormula.iInf fun p : {p : Fin m × Fin m // p.1 ≠ p.2} ↦
      ∼((tVar p.1.1) =' (tVar p.1.2))
  let approx (i : Fin k) : Language.group.BoundedFormula (Fin k) m :=
    BoundedFormula.iSup fun E : {E : Finset (Fin m) // #E ≤ b} ↦
      BoundedFormula.iInf fun j : {j : Fin m // j ∉ E.1} ↦
        BoundedFormula.iSup fun l : Fin m ↦ (sVar i * tVar j.1 * (sVar i)⁻¹) =' (tVar l)
  nonOne ⊓ inj ⊓ BoundedFormula.iInf approx

/-- Definitional unfolding of `Group.cFolnerMatrix`. -/
theorem cFolnerMatrix_def (k m b : ℕ) :
    cFolnerMatrix k m b =
      let sVar : Fin k → Language.group.Term (Fin k ⊕ Fin m) := fun i ↦ Term.var (Sum.inl i)
      let tVar : Fin m → Language.group.Term (Fin k ⊕ Fin m) := fun j ↦ Term.var (Sum.inr j)
      let nonOne : Language.group.BoundedFormula (Fin k) m :=
        BoundedFormula.iInf fun j : Fin m ↦ ∼((tVar j) =' 1)
      let inj : Language.group.BoundedFormula (Fin k) m :=
        BoundedFormula.iInf fun p : {p : Fin m × Fin m // p.1 ≠ p.2} ↦
          ∼((tVar p.1.1) =' (tVar p.1.2))
      let approx (i : Fin k) : Language.group.BoundedFormula (Fin k) m :=
        BoundedFormula.iSup fun E : {E : Finset (Fin m) // #E ≤ b} ↦
          BoundedFormula.iInf fun j : {j : Fin m // j ∉ E.1} ↦
            BoundedFormula.iSup fun l : Fin m ↦ (sVar i * tVar j.1 * (sVar i)⁻¹) =' (tVar l)
      nonOne ⊓ inj ⊓ BoundedFormula.iInf approx := rfl

/-- `Group.cFolnerMatrix k m b` is quantifier-free. -/
@[simp]
theorem cFolnerMatrix_isQF (k m b : ℕ) : (cFolnerMatrix k m b).IsQF := by
  refine ((BoundedFormula.IsQF.iInf fun _ ↦ (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
    (BoundedFormula.IsQF.iInf fun _ ↦ (BoundedFormula.IsAtomic.equal _ _).isQF.not)).inf
    (BoundedFormula.IsQF.iInf fun _ ↦ BoundedFormula.IsQF.iSup fun _ ↦
      BoundedFormula.IsQF.iInf fun _ ↦ BoundedFormula.IsQF.iSup fun _ ↦
      (BoundedFormula.IsAtomic.equal _ _).isQF)

/-- Existential `Language.group`-formula expressing the existence of a `c`-Følner witness tuple
of size `m` with exception threshold `b` relative to `k` parameters. -/
@[expose] def cFolnerFormula (k m b : ℕ) : Language.group.Formula (Fin k) :=
  (cFolnerMatrix k m b).exs

/-- Definitional unfolding of `Group.cFolnerFormula`. -/
theorem cFolnerFormula_def (k m b : ℕ) : cFolnerFormula k m b = (cFolnerMatrix k m b).exs := rfl

/-- `Group.cFolnerFormula k m b` is an existential formula. -/
@[simp]
theorem cFolnerFormula_isExistential (k m b : ℕ) : (cFolnerFormula k m b).IsExistential :=
  (cFolnerMatrix_isQF k m b).isExistential.isExistential_exs

section CFolnerRealize

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Realization of `Group.cFolnerMatrix k m b`. -/
theorem realize_cFolnerMatrix_iff {G : Type*} [Group G] [DecidableEq G] (k m b : ℕ)
    (s : Fin k → G) (t : Fin m → G) :
    (cFolnerMatrix k m b).Realize s t ↔
      (∀ j, t j ≠ 1) ∧ Function.Injective t ∧
        ∀ i : Fin k, #{j : Fin m | ∀ l : Fin m, s i * t j * (s i)⁻¹ ≠ t l} ≤ b := by
  simp only [cFolnerMatrix, BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
    BoundedFormula.realize_iSup, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr, realize_one, realize_mul, realize_inv, Sum.elim_inl,
    and_assoc]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · exact ⟨fun h j₁ j₂ heq ↦ by_contra fun hne ↦ h ⟨(j₁, j₂), hne⟩ heq,
      fun ht ⟨⟨j₁, j₂⟩, hne⟩ heq ↦ hne (ht heq)⟩
  · refine forall_congr' fun i ↦ ⟨fun ⟨⟨E, hEb⟩, hE⟩ ↦ ?_, fun hbad ↦ ?_⟩
    · refine (Finset.card_le_card fun j hj ↦ ?_).trans hEb
      by_contra hjE
      obtain ⟨l, hl⟩ := hE ⟨j, hjE⟩
      exact (Finset.mem_filter.1 hj).2 l hl
    · let E : Finset (Fin m) :=
        Finset.univ.filter fun j ↦ ∀ l : Fin m, s i * t j * (s i)⁻¹ ≠ t l
      refine ⟨⟨E, hbad⟩, fun ⟨j, hjE⟩ ↦ ?_⟩
      by_contra! hall
      exact hjE (Finset.mem_filter.2 ⟨Finset.mem_univ j, hall⟩)

/-- Semantic implication from `Group.cFolnerFormula k m b` for real tolerance `ε` when
`1 ≤ m` and `2 * b < ε * m`. -/
theorem exists_cFolner_of_realize_cFolnerFormula {G : Type*} [Group G] [DecidableEq G] {k m b : ℕ}
    {ε : ℝ} (hm : 1 ≤ m) (hb : (2 * b : ℝ) < ε * m) (s : Fin k → G) :
    (cFolnerFormula k m b).Realize s →
      ∃ T : Finset G, T.Nonempty ∧ (1 : G) ∉ T ∧ #T = m ∧
        IsCFolnerSet (Finset.univ.image s) ε T := by
  intro h
  rw [cFolnerFormula, BoundedFormula.realize_exs] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨ht1, htinj, hbad⟩ := (realize_cFolnerMatrix_iff k m b s t).1 ht
  let T : Finset G := Finset.univ.image t
  have hTcard : #T = m := by rw [Finset.card_image_of_injective _ htinj, Finset.card_fin]
  have hTne : T.Nonempty := Finset.card_pos.1 (hTcard ▸ hm)
  refine ⟨T, hTne, fun h1 ↦ ?_, hTcard, isCFolnerSet_iff.2 ⟨hTne, fun g hg ↦ ?_⟩⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h1
    exact ht1 j hj
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    rw [card_conj_symmDiff_eq htinj (s i), hTcard]
    have hle : ((2 * #{j : Fin m | ∀ l : Fin m, s i * t j * (s i)⁻¹ ≠ t l} : ℕ) : ℝ) ≤
        (2 * b : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (hbad i)
    exact hle.trans_lt hb

/-- Exact semantic equivalence of `Group.cFolnerFormula k m ((m - 1) / (2 * n))` with the
existence of an `(image s, 1/n)`-c-Følner set of cardinality `m` inside `G \ {1}`. -/
theorem realize_cFolnerFormula_div_iff {G : Type*} [Group G] [DecidableEq G] {k m n : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (s : Fin k → G) :
    (cFolnerFormula k m ((m - 1) / (2 * n))).Realize s ↔
      ∃ T : Finset G, (1 : G) ∉ T ∧ #T = m ∧
        IsCFolnerSet (Finset.univ.image s) (1 / (n : ℝ)) T := by
  let b : ℕ := (m - 1) / (2 * n)
  have hb_lt : (2 * (b : ℝ)) < (1 / (n : ℝ)) * m := by
    have hnat : 2 * n * b ≤ m - 1 := by
      simpa [b, mul_comm, mul_left_comm, mul_assoc] using Nat.div_mul_le_self (m - 1) (2 * n)
    have hlt : ((2 * n * b : ℕ) : ℝ) < m := by exact_mod_cast (by omega : 2 * n * b < m)
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
    push_cast at hlt
    linarith
  constructor
  · intro h
    obtain ⟨T, -, hT1, hTm, hcf⟩ := exists_cFolner_of_realize_cFolnerFormula hm hb_lt s h
    exact ⟨T, hT1, hTm, hcf⟩
  · rintro ⟨T, hT1, hTm, hcf⟩
    have hTcf := (isCFolnerSet_iff.1 hcf).2
    rw [cFolnerFormula, BoundedFormula.realize_exs]
    let e := finEquivFinset T hTm
    let t : Fin m → G := fun j ↦ (e j).1
    have htinj : Function.Injective t := Subtype.val_injective.comp e.injective
    have himT : Finset.univ.image t = T := image_finEquivFinset T hTm
    refine ⟨t, (realize_cFolnerMatrix_iff k m b s t).2
      ⟨fun j hj ↦ hT1 (hj ▸ (e j).2), htinj, fun i ↦ ?_⟩⟩
    have hcf_i := hTcf (s i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hTm, ← himT, card_conj_symmDiff_eq htinj (s i)] at hcf_i
    rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)] at hcf_i
    have hnat : #{j : Fin m | ∀ l : Fin m, s i * t j * (s i)⁻¹ ≠ t l} * (2 * n) < m := by
      exact_mod_cast (by push_cast at hcf_i ⊢; linarith :
        ((#{j : Fin m | ∀ l : Fin m, s i * t j * (s i)⁻¹ ≠ t l} * (2 * n) : ℕ) : ℝ) < m)
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * n)).2 (by omega)

end CFolnerRealize

end Group

section DescentLemma

attribute [local instance] TauCeti.Group.structureOfGroup

private lemma exists_cFolner_of_EC_formula {H G : Type*} [Group H] [Group G]
    [DecidableEq H] [DecidableEq G] (f : H ↪[Language.group] G)
    (hEC : ∀ {k : ℕ} (φ : Language.group.BoundedFormula (Fin k) 0), φ.IsExistential →
      ∀ (v : Fin k → H), φ.Realize (f ∘ v) default → φ.Realize v default)
    {S : Finset H} {ε : ℝ} (hε : 0 < ε) (T : Finset G) (hTne : T.Nonempty)
    (hT1 : (1 : G) ∉ T) (hcf : Group.IsCFolnerSet (S.image f) ε T) :
    ∃ T' : Finset H,
      T'.Nonempty ∧ (1 : H) ∉ T' ∧ #T' = #T ∧ Group.IsCFolnerSet S ε T' := by
  let eS := finEquivFinset S rfl
  let s : Fin #S → H := fun i ↦ (eS i).1
  let eT := finEquivFinset T rfl
  let t : Fin #T → G := fun j ↦ (eT j).1
  have htinj : Function.Injective t := Subtype.val_injective.comp eT.injective
  have himT : Finset.univ.image t = T := image_finEquivFinset T rfl
  let bad (i : Fin #S) : ℕ :=
    #(Finset.univ.filter fun j : Fin #T ↦ ∀ l : Fin #T, f (s i) * t j * (f (s i))⁻¹ ≠ t l)
  let b : ℕ := Finset.univ.sup bad
  have hG : (Group.cFolnerFormula #S #T b).Realize (f ∘ s) := by
    rw [Group.cFolnerFormula, BoundedFormula.realize_exs]
    exact ⟨t, (Group.realize_cFolnerMatrix_iff #S #T b (f ∘ s) t).2
      ⟨fun j hj ↦ hT1 (hj ▸ (eT j).2), htinj,
        fun i ↦ Finset.le_sup (f := bad) (Finset.mem_univ i)⟩⟩
  have hb_lt : (2 * b : ℝ) < ε * #T := by
    by_cases hk : #S = 0
    · have hb0 : b = 0 := by simp [b, hk]
      rw [hb0, Nat.cast_zero, mul_zero]
      exact mul_pos hε (by exact_mod_cast hTne.card_pos)
    · have hkne : (Finset.univ : Finset (Fin #S)).Nonempty :=
        Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hk))
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup _ hkne bad
      have hcf_i := (Group.isCFolnerSet_iff.1 hcf).2 (f (s i₀))
        (Finset.mem_image_of_mem f (eS i₀).2)
      rw [← himT, card_conj_symmDiff_eq htinj (f (s i₀)), himT] at hcf_i
      dsimp only [b]; rw [hi₀]; push_cast at hcf_i; exact hcf_i
  have hH : (Group.cFolnerFormula #S #T b).Realize s :=
    hEC (Group.cFolnerFormula #S #T b) (Group.cFolnerFormula_isExistential #S #T b) s hG
  obtain ⟨T', hT'ne, hT'1, hT'm, hT'cf⟩ :=
    Group.exists_cFolner_of_realize_cFolnerFormula hTne.card_pos hb_lt s hH
  rw [image_finEquivFinset S rfl] at hT'cf
  exact ⟨T', hT'ne, hT'1, hT'm, hT'cf⟩

private lemma exists_diffuse_cFolner_of_EC_formula {H G : Type*} [Group H] [Group G]
    (f : H ↪[Language.group] G)
    (hEC : ∀ {k : ℕ} (φ : Language.group.BoundedFormula (Fin k) 0), φ.IsExistential →
      ∀ (v : Fin k → H), φ.Realize (f ∘ v) default → φ.Realize v default)
    (hG : Group.IsDiffuseInnerAmenable G) : Group.IsDiffuseInnerAmenable H := by
  classical
  rw [Group.isDiffuseInnerAmenable_iff_arbitrarily_large_cFolner]
  intro S ε hε n
  obtain ⟨T₀, hT₀card, hT₀cf⟩ :=
    (Group.isDiffuseInnerAmenable_iff_arbitrarily_large_cFolner.1 hG)
      (S.image f) (ε / 2) (by positivity) (max 2 (n + 1))
  obtain ⟨hT₁1, hT₁sub, hT₁cf⟩ :=
    Group.IsCFolnerSet.erase_one hε ((le_max_left 2 (n + 1)).trans hT₀card) hT₀cf
  obtain ⟨T', -, -, hT'card, hT'cf⟩ := exists_cFolner_of_EC_formula f hEC hε
    (T₀.erase 1) (Group.isCFolnerSet_iff.1 hT₁cf).1 hT₁1 hT₁cf
  exact ⟨T', by omega, hT'cf⟩

end DescentLemma

namespace Subgroup

open TauCeti.Group

attribute [local instance] TauCeti.Group.structureOfGroup

/-- If `G` is inner amenable and `H ≤ G` is an existentially closed subgroup, then `H` is inner
amenable. -/
theorem IsExistentiallyClosed.isInnerAmenable {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.IsExistentiallyClosed) (hG : Group.IsInnerAmenable G) : Group.IsInnerAmenable H := by
  classical
  rw [Group.isInnerAmenable_iff_cFolner] at hG ⊢
  intro S ε hε
  obtain ⟨T, hTne, hT1, hcf⟩ := hG (S.image (↑)) ε hε
  let fEmb : H ↪[Language.group] G :=
    (substructureOfSubgroup H).subtype.comp (substructureOfSubgroupEquiv H).toEmbedding
  obtain ⟨T', hT'ne, hT'1, -, hT'cf⟩ := exists_cFolner_of_EC_formula fEmb
    (fun φ hφ v hv ↦ (Subgroup.isExistentiallyClosed_iff H).1 hH φ hφ v hv) hε T hTne hT1 hcf
  exact ⟨T', hT'ne, hT'1, hT'cf⟩

/-- If `G` is diffusely inner amenable and `H ≤ G` is an existentially closed subgroup, then `H` is
diffusely inner amenable. -/
theorem IsExistentiallyClosed.isDiffuseInnerAmenable {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.IsExistentiallyClosed) (hG : Group.IsDiffuseInnerAmenable G) :
    Group.IsDiffuseInnerAmenable H := by
  classical
  let fEmb : H ↪[Language.group] G :=
    (substructureOfSubgroup H).subtype.comp (substructureOfSubgroupEquiv H).toEmbedding
  exact exists_diffuse_cFolner_of_EC_formula fEmb
    (fun φ hφ v hv ↦ (Subgroup.isExistentiallyClosed_iff H).1 hH φ hφ v hv) hG

end Subgroup

namespace Group

section ElementaryDescent

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Inner amenability descends along elementary `Language.group`-embeddings. -/
theorem IsInnerAmenable.of_elementaryEmbedding {H G : Type*} [Group H] [Group G]
    (f : H ↪ₑ[Language.group] G) (hG : IsInnerAmenable G) : IsInnerAmenable H := by
  classical
  rw [isInnerAmenable_iff_cFolner] at hG ⊢
  intro S ε hε
  obtain ⟨T, hTne, hT1, hcf⟩ := hG (S.image f) ε hε
  obtain ⟨T', hT'ne, hT'1, -, hT'cf⟩ := exists_cFolner_of_EC_formula f.toEmbedding
    (fun φ _ v hv ↦ (f.map_formula φ v).1 hv) hε T hTne hT1 hcf
  exact ⟨T', hT'ne, hT'1, hT'cf⟩

/-- Diffuse inner amenability descends along elementary `Language.group`-embeddings. -/
theorem IsDiffuseInnerAmenable.of_elementaryEmbedding {H G : Type*} [Group H] [Group G]
    (f : H ↪ₑ[Language.group] G) (hG : IsDiffuseInnerAmenable G) :
    IsDiffuseInnerAmenable H := by
  classical
  exact exists_diffuse_cFolner_of_EC_formula f.toEmbedding
    (fun φ _ v hv ↦ (f.map_formula φ v).1 hv) hG

end ElementaryDescent

/-! ### 3. Elementary equivalence, ultrapowers, and model-theoretic characterizations -/

section UniformTFAE

open TauCeti.Group

private lemma exists_fun_image_eq_of_nonempty_card_le {G : Type*} [DecidableEq G]
    {n : ℕ} {S : Finset G} (hSne : S.Nonempty) (hSn : #S ≤ n) :
    ∃ s : Fin n → G, Finset.univ.image s = S := by
  obtain ⟨x₀, hx₀⟩ := hSne
  let e := finEquivFinset S rfl
  let s : Fin n → G := fun i ↦ if h : i.1 < #S then (e ⟨i.1, h⟩).1 else x₀
  refine ⟨s, ?_⟩
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, s]
  constructor
  · rintro ⟨i, rfl⟩
    split_ifs with hi
    · exact (e ⟨i.1, hi⟩).2
    · exact hx₀
  · intro hy; let j := e.symm ⟨y, hy⟩; exact ⟨⟨j.1, j.2.trans_le hSn⟩, by simp [j]⟩

/-- First-order sentence asserting that every `n`-tuple `s : Fin n → G` admits a
`(range s, 1/n)`-c-Følner set `T ⊆ G \ {1}` of cardinality `a ≤ #T ≤ b`. -/
@[expose] def uniformCFolnerSentence (n a b : ℕ) : Language.group.Sentence :=
  let φ : Language.group.Formula (Fin n) :=
    BoundedFormula.iSup fun m : ↥(Finset.Icc a b) ↦ cFolnerFormula n m.1 ((m.1 - 1) / (2 * n))
  (φ.relabel Sum.inr).iAlls (Fin n)

/-- Definitional unfolding of `Group.uniformCFolnerSentence`. -/
theorem uniformCFolnerSentence_def (n a b : ℕ) :
    uniformCFolnerSentence n a b =
      let φ : Language.group.Formula (Fin n) :=
        BoundedFormula.iSup fun m : ↥(Finset.Icc a b) ↦
          cFolnerFormula n m.1 ((m.1 - 1) / (2 * n))
      (φ.relabel Sum.inr).iAlls (Fin n) := rfl

section SentenceRealize

attribute [local instance] TauCeti.Group.structureOfGroup

private lemma realize_uniformCFolnerSentence_raw_iff {G : Type*} [Group G] (n a b : ℕ) :
    G ⊨ uniformCFolnerSentence n a b ↔
      ∀ s : Fin n → G, ∃ m ∈ Finset.Icc a b,
        (cFolnerFormula n m ((m - 1) / (2 * n))).Realize s := by
  simp only [uniformCFolnerSentence, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_relabel]
  refine forall_congr' fun s ↦ ?_
  have hcomp : ((Sum.elim (default : Empty → G) s) ∘ Sum.inr : Fin n → G) = s := rfl
  rw [hcomp]
  simp only [Formula.Realize, BoundedFormula.realize_iSup, Subtype.exists, Finset.mem_Icc,
    exists_prop]

/-- Semantic characterization of `Group.uniformCFolnerSentence n a b` for `1 ≤ n` and `1 ≤ a`. -/
theorem realize_uniformCFolnerSentence_iff {G : Type*} [Group G] [DecidableEq G]
    {n a b : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    G ⊨ uniformCFolnerSentence n a b ↔
      ∀ S : Finset G, #S ≤ n →
        ∃ T : Finset G,
          (1 : G) ∉ T ∧ a ≤ #T ∧ #T ≤ b ∧ IsCFolnerSet S (1 / (n : ℝ)) T := by
  rw [realize_uniformCFolnerSentence_raw_iff]
  constructor
  · intro h S hSn
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · obtain ⟨m, hm, hr⟩ := h (fun _ ↦ (1 : G))
      have hm' := Finset.mem_Icc.1 hm
      obtain ⟨T, hT1, hTm, hcf⟩ :=
        (realize_cFolnerFormula_div_iff hn (ha.trans hm'.1) (fun _ ↦ (1 : G))).1 hr
      exact ⟨T, hT1, hTm ▸ hm'.1, hTm ▸ hm'.2, hcf.mono (Finset.empty_subset _) le_rfl⟩
    · obtain ⟨s, rfl⟩ := exists_fun_image_eq_of_nonempty_card_le hSne hSn
      obtain ⟨m, hm, hr⟩ := h s
      have hm' := Finset.mem_Icc.1 hm
      obtain ⟨T, hT1, hTm, hcf⟩ := (realize_cFolnerFormula_div_iff hn (ha.trans hm'.1) s).1 hr
      exact ⟨T, hT1, hTm ▸ hm'.1, hTm ▸ hm'.2, hcf⟩
  · intro h s
    obtain ⟨T, hT1, haT, hTb, hcf⟩ :=
      h (Finset.univ.image s) (Finset.card_image_le.trans (by simp))
    exact ⟨#T, Finset.mem_Icc.2 ⟨haT, hTb⟩,
      (realize_cFolnerFormula_div_iff hn (ha.trans haT) s).2 ⟨T, hT1, rfl, hcf⟩⟩

/-- Uniform inner amenability is preserved under elementary equivalence in `Language.group`. -/
theorem IsUniformlyInnerAmenable.of_elementarilyEquivalent {G H : Type*} [Group G] [Group H]
    (heq : G ≅[Language.group] H) (h : IsUniformlyInnerAmenable G) :
    IsUniformlyInnerAmenable H := by
  classical
  obtain ⟨f, hf⟩ := isUniformlyInnerAmenable_iff.1 h
  refine isUniformlyInnerAmenable_iff.2 ⟨f, fun n hn S hS ↦ ?_⟩
  have hG : G ⊨ uniformCFolnerSentence n 1 (f n) :=
    (realize_uniformCFolnerSentence_iff hn le_rfl).2 fun S' hS' ↦ by
      obtain ⟨T, -, hT1, hTf, hcf⟩ := hf n hn S' hS'
      exact ⟨T, hT1, (isCFolnerSet_iff.1 hcf).1.card_pos, hTf, hcf⟩
  have hH := (heq.realize_sentence (uniformCFolnerSentence n 1 (f n))).1 hG
  obtain ⟨T, hT1, h1T, hTf, hcf⟩ := (realize_uniformCFolnerSentence_iff hn le_rfl).1 hH S hS
  exact ⟨T, Finset.card_pos.1 h1T, hT1, hTf, hcf⟩

/-- Uniform diffuse inner amenability is preserved under elementary equivalence in
`Language.group`. -/
theorem IsUniformlyDiffuseInnerAmenable.of_elementarilyEquivalent {G H : Type*} [Group G] [Group H]
    (heq : G ≅[Language.group] H) (h : IsUniformlyDiffuseInnerAmenable G) :
    IsUniformlyDiffuseInnerAmenable H := by
  classical
  obtain ⟨f, hf⟩ := isUniformlyDiffuseInnerAmenable_iff.1 h
  refine isUniformlyDiffuseInnerAmenable_iff.2 ⟨f, fun n hn S hS ↦ ?_⟩
  have hG : G ⊨ uniformCFolnerSentence n n (f n) :=
    (realize_uniformCFolnerSentence_iff hn hn).2 fun S' hS' ↦ hf n hn S' hS'
  have hH := (heq.realize_sentence (uniformCFolnerSentence n n (f n))).1 hG
  exact (realize_uniformCFolnerSentence_iff hn hn).1 hH S hS

private lemma ultrapower_elementarilyEquivalent {G : Type*} [Group G]
    {I : Type*} (U : Ultrafilter I) :
    G ≅[Language.group] Ultrapower U G :=
  (ultrapowerElementaryEmbedding U G).elementarilyEquivalent

universe w

private lemma exists_ultrapower_elementaryEmbedding_group {G : Type*} {H : Type w}
    [Group G] [Group H] (heq : G ≅[Language.group] H) :
    ∃ (I : Type w) (U : Ultrafilter I),
      Nonempty (@Language.ElementaryEmbedding Language.group H (Ultrapower U G)
        (TauCeti.Group.structureOfGroup H) (TauCeti.Group.structureOfGroup (Ultrapower U G))) := by
  obtain ⟨I, U, ⟨f⟩⟩ :=
    ElementarilyEquivalent.exists_ultrapower_elementaryEmbedding heq.symm
  exact ⟨I, U, ⟨(ultraproduct_structure_eq_structureOfGroup U G) ▸ f⟩⟩

/-- If `G ≅[Language.group] H` and every ultrapower of `G` over `Type w` is inner amenable,
then `H` is inner amenable (by Frayne's theorem and elementary descent). -/
theorem isInnerAmenable_of_elementarilyEquivalent_of_ultrapower
    {G : Type*} {H : Type w} [Group G] [Group H]
    (heq : G ≅[Language.group] H)
    (hU : ∀ (I : Type w) (U : Ultrafilter I), IsInnerAmenable (Ultrapower U G)) :
    IsInnerAmenable H := by
  obtain ⟨I, U, ⟨f⟩⟩ := exists_ultrapower_elementaryEmbedding_group heq
  exact IsInnerAmenable.of_elementaryEmbedding f (hU I U)

/-- If `G ≅[Language.group] H` and every ultrapower of `G` over `Type w` is diffusely inner
amenable, then `H` is diffusely inner amenable (by Frayne's theorem and elementary descent). -/
theorem isDiffuseInnerAmenable_of_elementarilyEquivalent_of_ultrapower
    {G : Type*} {H : Type w} [Group G] [Group H]
    (heq : G ≅[Language.group] H)
    (hU : ∀ (I : Type w) (U : Ultrafilter I), IsDiffuseInnerAmenable (Ultrapower U G)) :
    IsDiffuseInnerAmenable H := by
  obtain ⟨I, U, ⟨f⟩⟩ := exists_ultrapower_elementaryEmbedding_group heq
  exact IsDiffuseInnerAmenable.of_elementaryEmbedding f (hU I U)

private instance atTopFilter_neBot :
    (Filter.comap (ULift.down : ULift.{w} ℕ → ℕ) Filter.atTop).NeBot :=
  Filter.comap_neBot fun _ hs ↦ by
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 hs
    exact ⟨ULift.up k, hk k le_rfl⟩

private def atTopUltrafilter : Ultrafilter (ULift.{w} ℕ) :=
  Ultrafilter.of (Filter.comap (ULift.down : ULift.{w} ℕ → ℕ) Filter.atTop)

private lemma not_uniformCFolner_ultrapower_witness {G : Type w} [Group G]
    [DecidableEq (Ultrapower (atTopUltrafilter.{w}) G)] (a : ℕ → ℕ)
    (ha : ∀ n, 1 ≤ n → 1 ≤ a n)
    (hfail : ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, ¬ (G ⊨ uniformCFolnerSentence n (a n) k)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin n → Ultrapower (atTopUltrafilter.{w}) G,
      ∀ T : Finset (Ultrapower (atTopUltrafilter.{w}) G),
        (1 : Ultrapower (atTopUltrafilter.{w}) G) ∉ T → a n ≤ #T →
          ¬ IsCFolnerSet (Finset.univ.image s) (1 / (n : ℝ)) T := by
  classical
  obtain ⟨n, hn, hfail_n⟩ := hfail
  choose s_fn hs_fn using fun k : ℕ ↦ by
    have hk := hfail_n k
    rw [realize_uniformCFolnerSentence_raw_iff] at hk
    push Not at hk
    exact hk
  let U : Ultrafilter (ULift.{w} ℕ) := atTopUltrafilter.{w}
  let s : Fin n → Ultrapower U G :=
    fun i ↦ ((fun idx : ULift.{w} ℕ ↦ s_fn idx.down i) : Ultrapower U G)
  refine ⟨n, hn, s, fun T hT1 hTa hcf ↦ ?_⟩
  have hU_real : (cFolnerFormula n #T ((#T - 1) / (2 * n))).Realize s :=
    (realize_cFolnerFormula_div_iff hn ((ha n hn).trans hTa) s).2 ⟨T, hT1, rfl, hcf⟩
  have hstr : @Ultraproduct.structure (ULift.{w} ℕ) (fun _ ↦ G) U Language.group
      (fun _ ↦ TauCeti.Group.structureOfGroup G) =
      TauCeti.Group.structureOfGroup (Ultrapower U G) :=
    ultraproduct_structure_eq_structureOfGroup U G
  have hU_prod : @Formula.Realize Language.group (Ultrapower U G)
      (@Ultraproduct.structure (ULift.{w} ℕ) (fun _ ↦ G) U Language.group
        (fun _ ↦ TauCeti.Group.structureOfGroup G)) (Fin n)
      (cFolnerFormula n #T ((#T - 1) / (2 * n))) s := by
    rw [hstr]; exact hU_real
  have hU_ev : ∀ᶠ idx : ULift.{w} ℕ in U,
      (cFolnerFormula n #T ((#T - 1) / (2 * n))).Realize (s_fn idx.down) :=
    (Ultraproduct.realize_formula_cast (L := Language.group)
      (M := fun _ : ULift.{w} ℕ ↦ G) (u := U)
      (cFolnerFormula n #T ((#T - 1) / (2 * n))) (fun i idx ↦ s_fn idx.down i)).1 hU_prod
  have hU_ge : ∀ᶠ idx : ULift.{w} ℕ in U, #T ≤ idx.down :=
    (Ultrafilter.of_le _) ((Filter.eventually_atTop.2 ⟨#T, fun _ hb ↦ hb⟩).comap ULift.down)
  obtain ⟨idx, hidx_ge, hidx_real⟩ := (hU_ge.and hU_ev).exists
  exact hs_fn idx.down #T (Finset.mem_Icc.2 ⟨hTa, hidx_ge⟩) hidx_real

private lemma isUniformlyInnerAmenable_of_ultrapowers (G : Type w) [Group G]
    (hU : ∀ (I : Type w) (U : Ultrafilter I), IsInnerAmenable (Ultrapower U G)) :
    IsUniformlyInnerAmenable G := by
  classical
  by_contra hnot
  have hfail : ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, ¬ (G ⊨ uniformCFolnerSentence n 1 k) := by
    by_contra hok; push Not at hok; choose f hf using hok
    refine hnot (isUniformlyInnerAmenable_iff.2 ⟨fun n ↦ if hn : 1 ≤ n then f n hn else 0,
      fun n hn S hS ↦ ?_⟩)
    simp only [dite_eq_left hn]
    obtain ⟨T, hT1, h1T, hTf, hcf⟩ :=
      (realize_uniformCFolnerSentence_iff hn le_rfl).1 (hf n hn) S hS
    exact ⟨T, Finset.card_pos.1 h1T, hT1, hTf, hcf⟩
  obtain ⟨n, hn, s, hs⟩ :=
    not_uniformCFolner_ultrapower_witness (fun _ ↦ 1) (fun _ _ ↦ le_rfl) hfail
  obtain ⟨T, hTne, hT1, hcf⟩ :=
    (isInnerAmenable_iff_cFolner.1 (hU (ULift.{w} ℕ) atTopUltrafilter))
      (Finset.univ.image s) (1 / (n : ℝ)) (by positivity)
  exact hs T hT1 hTne.card_pos hcf

private lemma isUniformlyDiffuseInnerAmenable_of_ultrapowers (G : Type w) [Group G]
    (hU : ∀ (I : Type w) (U : Ultrafilter I), IsDiffuseInnerAmenable (Ultrapower U G)) :
    IsUniformlyDiffuseInnerAmenable G := by
  classical
  by_contra hnot
  have hfail : ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, ¬ (G ⊨ uniformCFolnerSentence n n k) := by
    by_contra hok; push Not at hok; choose f hf using hok
    refine hnot (isUniformlyDiffuseInnerAmenable_iff.2
      ⟨fun n ↦ if hn : 1 ≤ n then f n hn else 0, fun n hn S hS ↦ ?_⟩)
    simp only [dite_eq_left hn]
    exact (realize_uniformCFolnerSentence_iff hn hn).1 (hf n hn) S hS
  obtain ⟨n, hn, s, hs⟩ := not_uniformCFolner_ultrapower_witness id (fun _ h ↦ h) hfail
  obtain ⟨T₀, hT₀card, hT₀cf⟩ :=
    (isDiffuseInnerAmenable_iff_arbitrarily_large_cFolner.1
      (hU (ULift.{w} ℕ) atTopUltrafilter)) (Finset.univ.image s) (1 / (n : ℝ) / 2)
      (by positivity) (max 2 (n + 1))
  obtain ⟨hT₁1, hT₁sub, hT₁cf⟩ :=
    IsCFolnerSet.erase_one (by positivity) ((le_max_left 2 (n + 1)).trans hT₀card) hT₀cf
  have hT₁n : id n ≤ #(T₀.erase 1) :=
    (Nat.le_sub_one_of_lt ((le_max_right 2 (n + 1)).trans hT₀card)).trans hT₁sub
  exact hs (T₀.erase 1) hT₁1 hT₁n hT₁cf

/-- **Model-theoretic TFAE for uniform inner amenability (all groups)**: `G` is uniformly inner
amenable iff every group elementarily equivalent to `G` is inner amenable iff every ultrapower of
`G` is inner amenable. -/
theorem tfae_isUniformlyInnerAmenable (G : Type w) [Group G] :
    [ IsUniformlyInnerAmenable G,
      ∀ (H : Type w) [Group H], G ≅[Language.group] H → IsInnerAmenable H,
      ∀ (I : Type w) (U : Ultrafilter I), IsInnerAmenable (Ultrapower U G) ].TFAE := by
  tfae_have 1 → 2 := fun hG H _ heq ↦ (hG.of_elementarilyEquivalent heq).isInnerAmenable
  tfae_have 2 → 3 := fun hH I U ↦ hH (Ultrapower U G) (ultrapower_elementarilyEquivalent U)
  tfae_have 3 → 1 := isUniformlyInnerAmenable_of_ultrapowers G
  tfae_finish

/-- **Model-theoretic TFAE for uniform diffuse inner amenability**: `G` is uniformly diffusely
inner amenable iff every group elementarily equivalent to `G` is diffusely inner amenable iff every
ultrapower of `G` is diffusely inner amenable. -/
theorem tfae_isUniformlyDiffuseInnerAmenable (G : Type w) [Group G] :
    [ IsUniformlyDiffuseInnerAmenable G,
      ∀ (H : Type w) [Group H], G ≅[Language.group] H → IsDiffuseInnerAmenable H,
      ∀ (I : Type w) (U : Ultrafilter I), IsDiffuseInnerAmenable (Ultrapower U G) ].TFAE := by
  tfae_have 1 → 2 := fun hG H _ heq ↦ (hG.of_elementarilyEquivalent heq).isDiffuseInnerAmenable
  tfae_have 2 → 3 := fun hH I U ↦ hH (Ultrapower U G) (ultrapower_elementarilyEquivalent U)
  tfae_have 3 → 1 := isUniformlyDiffuseInnerAmenable_of_ultrapowers G
  tfae_finish

private def nontrivialSentence : Language.group.Sentence :=
  (∼((&0 : Language.group.Term (Empty ⊕ Fin 1)) =' 1)).ex

private lemma realize_nontrivialSentence_iff {G : Type*} [Group G] :
    G ⊨ nontrivialSentence ↔ Nontrivial G := by
  simp only [nontrivialSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_one, Fin.snoc_zero]
  exact (nontrivial_iff_exists_ne (1 : G)).symm

private def conjCardGeSentence (m : ℕ) : Language.group.Sentence :=
  let xVar : Language.group.Term (Fin 1 ⊕ Fin m) := Term.var (Sum.inl 0)
  let gVar : Fin m → Language.group.Term (Fin 1 ⊕ Fin m) := fun j ↦ Term.var (Sum.inr j)
  let distinct : Language.group.BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : {p : Fin m × Fin m // p.1 ≠ p.2} ↦
      ∼((gVar p.1.1 * xVar * (gVar p.1.1)⁻¹) =' (gVar p.1.2 * xVar * (gVar p.1.2)⁻¹))
  let body : Language.group.Formula (Fin 1) :=
    (∼((Term.var (Sum.inl 0) : Language.group.Term (Fin 1 ⊕ Fin 0)) =' 1)) ⟹ distinct.exs
  (body.relabel Sum.inr).iAlls (Fin 1)

private lemma realize_conjCardGeSentence_iff {G : Type*} [Group G] (m : ℕ) :
    G ⊨ conjCardGeSentence m ↔
      ∀ x : G, x ≠ 1 → ∃ g : Fin m → G,
        Function.Injective fun j : Fin m ↦ g j * x * (g j)⁻¹ := by
  simp only [conjCardGeSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
  have hrw :
      ∀ f : Fin 1 → G, ((Sum.elim (default : Empty → G) f) ∘ Sum.inr : Fin 1 → G) = f :=
    fun _ ↦ rfl
  refine ⟨fun h x hx ↦ ?_, fun h f ↦ ?_⟩
  · have hf := h (fun _ ↦ x)
    rw [hrw, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, realize_one,
      ← Formula.Realize, BoundedFormula.realize_exs] at hf
    obtain ⟨g, hg⟩ := hf hx
    simp only [BoundedFormula.realize_iInf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_var, realize_mul, realize_inv,
      Sum.elim_inl, Sum.elim_inr] at hg
    exact ⟨g, fun j₁ j₂ heq ↦ by_contra fun hne ↦ hg ⟨(j₁, j₂), hne⟩ heq⟩
  · rw [hrw, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, realize_one,
      ← Formula.Realize, BoundedFormula.realize_exs]
    intro hx
    obtain ⟨g, hginj⟩ := h (f 0) hx
    refine ⟨g, ?_⟩
    simp only [BoundedFormula.realize_iInf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Term.realize_var, realize_mul, realize_inv,
      Sum.elim_inl, Sum.elim_inr]
    exact fun ⟨⟨_, _⟩, hne⟩ heq ↦ hne (hginj heq)

/-- Being an ICC group (`Group.IsICC`) is preserved under elementary equivalence in
`Language.group`. -/
theorem IsICC.of_elementarilyEquivalent {G H : Type*} [Group G] [Group H]
    (heq : G ≅[Language.group] H) (hG : IsICC G) : IsICC H := by
  classical
  rw [isICC_iff] at hG ⊢
  refine ⟨realize_nontrivialSentence_iff.1
    ((heq.realize_sentence nontrivialSentence).1 (realize_nontrivialSentence_iff.2 hG.1)),
    fun x hx ↦ ?_⟩
  by_contra hnot
  have hfin : (conjugatesOf x).Finite := Set.not_infinite.1 hnot
  let m : ℕ := hfin.toFinset.card + 1
  have hmG : G ⊨ conjCardGeSentence m :=
    (realize_conjCardGeSentence_iff m).2 fun y hy ↦ by
      obtain ⟨S, hSsub, hScard⟩ := (hG.2 y hy).exists_subset_card_eq m
      let e := finEquivFinset S hScard
      choose g hg using fun j : Fin m ↦ isConj_iff.1 (hSsub (e j).2 : (e j).1 ∈ conjugatesOf y)
      exact ⟨g, fun j₁ j₂ heq_j ↦ e.injective (Subtype.ext (by
        dsimp only at heq_j; rw [← hg j₁, ← hg j₂, heq_j]))⟩
  have hmH := (heq.realize_sentence (conjCardGeSentence m)).1 hmG
  obtain ⟨g, hginj⟩ := (realize_conjCardGeSentence_iff m).1 hmH x hx
  let φ : Fin m → hfin.toFinset := fun j ↦
    ⟨g j * x * (g j)⁻¹, hfin.mem_toFinset.2 (isConj_iff.2 ⟨g j, rfl⟩)⟩
  have hle := Fintype.card_le_of_injective φ fun _ _ h ↦ hginj (congrArg Subtype.val h)
  simp only [Fintype.card_fin, Fintype.card_coe, m] at hle; omega

/-- For an ICC group `G`, uniform diffuse inner amenability (with the `n ≤ #T ≤ f n` cardinality
window) is equivalent to every group elementarily equivalent to `G` being inner amenable and to
every ultrapower of `G` being inner amenable. -/
theorem IsICC.tfae_isUniformlyDiffuseInnerAmenable_isInnerAmenable (G : Type w) [Group G]
    [IsICC G] :
    [ IsUniformlyDiffuseInnerAmenable G,
      ∀ (H : Type w) [Group H], G ≅[Language.group] H → IsInnerAmenable H,
      ∀ (I : Type w) (U : Ultrafilter I), IsInnerAmenable (Ultrapower U G) ].TFAE := by
  have hicc_eq : ∀ (H : Type w) [Group H], G ≅[Language.group] H →
      (IsInnerAmenable H ↔ IsDiffuseInnerAmenable H) := fun H _ heq ↦ by
    have : IsICC H := IsICC.of_elementarilyEquivalent heq ‹IsICC G›
    exact IsICC.isInnerAmenable_iff_isDiffuseInnerAmenable
  tfae_have 1 → 2 := fun hG H _ heq ↦
    (hicc_eq H heq).2 (hG.of_elementarilyEquivalent heq).isDiffuseInnerAmenable
  tfae_have 2 → 3 := fun hH I U ↦ hH (Ultrapower U G) (ultrapower_elementarilyEquivalent U)
  tfae_have 3 → 1 := fun hU ↦ isUniformlyDiffuseInnerAmenable_of_ultrapowers G fun I U ↦
    (hicc_eq (Ultrapower U G) (ultrapower_elementarilyEquivalent U)).1 (hU I U)
  tfae_finish

end SentenceRealize

end UniformTFAE

end Group

namespace FirstOrder.Language

section ElementaryEquivalenceIff

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Uniform inner amenability is invariant under elementary equivalence in `Language.group`. -/
theorem ElementarilyEquivalent.isUniformlyInnerAmenable_iff {G H : Type*} [Group G] [Group H]
    (heq : G ≅[Language.group] H) :
    Group.IsUniformlyInnerAmenable G ↔ Group.IsUniformlyInnerAmenable H :=
  ⟨Group.IsUniformlyInnerAmenable.of_elementarilyEquivalent heq,
    Group.IsUniformlyInnerAmenable.of_elementarilyEquivalent heq.symm⟩

/-- Uniform diffuse inner amenability is invariant under elementary equivalence in
`Language.group`. -/
theorem ElementarilyEquivalent.isUniformlyDiffuseInnerAmenable_iff {G H : Type*}
    [Group G] [Group H] (heq : G ≅[Language.group] H) :
    Group.IsUniformlyDiffuseInnerAmenable G ↔ Group.IsUniformlyDiffuseInnerAmenable H :=
  ⟨Group.IsUniformlyDiffuseInnerAmenable.of_elementarilyEquivalent heq,
    Group.IsUniformlyDiffuseInnerAmenable.of_elementarilyEquivalent heq.symm⟩

end ElementaryEquivalenceIff

end FirstOrder.Language

/-! ### 4. Non-vacuity and sharpness/separation witnesses -/

namespace Group

section Witnesses

/-- Every finite group is uniformly amenable, witnessed by the entire group `Finset.univ`. -/
theorem IsUniformlyAmenable.of_finite {G : Type*} [Group G] [Finite G] :
    IsUniformlyAmenable G := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  refine isUniformlyAmenable_iff.2 ⟨fun _ ↦ Fintype.card G, fun n hn _ _ ↦ ?_⟩
  refine ⟨Finset.univ, Finset.univ_nonempty, le_rfl, fun s _ ↦ ?_⟩
  have hmul : s • (Finset.univ : Finset G) = Finset.univ := by
    ext x
    simp only [Finset.mem_smul_finset, Finset.mem_univ, smul_eq_mul, true_and, iff_true]
    exact ⟨s⁻¹ * x, mul_inv_cancel_left s x⟩
  rw [hmul, symmDiff_self]
  simp only [Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero, Finset.card_univ]
  exact mul_pos (by positivity) (Nat.cast_pos.2 Fintype.card_pos)

/-- `[Nontrivial]` positive witness: `Multiplicative (ZMod 2)` is uniformly amenable. -/
theorem isUniformlyAmenable_multiplicative_zmod_two :
    IsUniformlyAmenable (Multiplicative (ZMod 2)) :=
  IsUniformlyAmenable.of_finite

/-- `[Nontrivial]` negative witness: `FreeGroup (Fin 2)` is not uniformly amenable. -/
theorem not_isUniformlyAmenable_freeGroup_fin_two :
    ¬ IsUniformlyAmenable (FreeGroup (Fin 2)) := fun h ↦ by
  have _ : Nontrivial (FreeGroup (Fin 2)) :=
    ⟨⟨FreeGroup.of 0, 1, fun h0 ↦ by
      have := congrArg (FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ℤ))) h0
      simp at this⟩⟩
  exact not_isInnerAmenable_freeGroup_fin_two (IsInnerAmenable.of_hasFoelnerSets h.hasFoelnerSets)

/-- Every infinite commutative group is uniformly diffusely inner amenable (with `f := id`). -/
theorem IsUniformlyDiffuseInnerAmenable.of_commGroup_infinite {G : Type*} [CommGroup G]
    [Infinite G] : IsUniformlyDiffuseInnerAmenable G := by
  classical
  refine isUniformlyDiffuseInnerAmenable_iff.2 ⟨id, fun n hn S _ ↦ ?_⟩
  obtain ⟨T, hT1, hTn⟩ :=
    (Set.infinite_univ.sdiff (Set.finite_singleton (1 : G))).exists_subset_card_eq n
  refine ⟨T, fun h1 ↦ (hT1 h1).2 rfl, hTn.ge, hTn.le, isCFolnerSet_iff.2
    ⟨Finset.card_pos.1 (hTn ▸ hn), fun g _ ↦ ?_⟩⟩
  have him : T.image (fun t ↦ g * t * g⁻¹) = T := by ext t; simp
  rw [him, symmDiff_self]
  simp only [Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  have hpos : (0 : ℝ) < #T := by exact_mod_cast (hTn ▸ hn : 0 < #T)
  positivity

/-- `[Nontrivial]` positive witness: `Multiplicative ℤ` is uniformly diffusely inner amenable. -/
theorem isUniformlyDiffuseInnerAmenable_multiplicative_int :
    IsUniformlyDiffuseInnerAmenable (Multiplicative ℤ) :=
  IsUniformlyDiffuseInnerAmenable.of_commGroup_infinite

/-- `[Nontrivial]` positive witness: `Multiplicative ℤ` is uniformly inner amenable. -/
theorem isUniformlyInnerAmenable_multiplicative_int :
    IsUniformlyInnerAmenable (Multiplicative ℤ) :=
  isUniformlyDiffuseInnerAmenable_multiplicative_int.isUniformlyInnerAmenable

/-- `[Nontrivial]` negative witness: `FreeGroup (Fin 2)` is not uniformly inner amenable. -/
theorem not_isUniformlyInnerAmenable_freeGroup_fin_two :
    ¬ IsUniformlyInnerAmenable (FreeGroup (Fin 2)) :=
  mt IsUniformlyInnerAmenable.isInnerAmenable not_isInnerAmenable_freeGroup_fin_two

/-- `[Nontrivial]` finite positive witness: `Multiplicative (ZMod 2)` is uniformly inner
amenable. -/
theorem isUniformlyInnerAmenable_multiplicative_zmod_two :
    IsUniformlyInnerAmenable (Multiplicative (ZMod 2)) := by
  classical
  refine isUniformlyInnerAmenable_iff.2 ⟨fun _ ↦ 1, fun n hn _ _ ↦ ?_⟩
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hx1 : x ≠ 1 := by decide
  refine ⟨{x}, Finset.singleton_nonempty x, by simp [hx1.symm], le_rfl,
    isCFolnerSet_iff.2 ⟨Finset.singleton_nonempty x, fun g _ ↦ ?_⟩⟩
  have him : ({x} : Finset (Multiplicative (ZMod 2))).image (fun t ↦ g * t * g⁻¹) = {x} := by
    ext t; simp
  rw [him, symmDiff_self]
  simp only [Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero, Finset.card_singleton,
    Nat.cast_one, mul_one]
  positivity

/-- `[Nontrivial]` negative witness for uniform diffuse inner amenability:
`Multiplicative (ZMod 2)` is finite and hence not uniformly diffusely inner amenable. -/
theorem not_isUniformlyDiffuseInnerAmenable_multiplicative_zmod_two :
    ¬ IsUniformlyDiffuseInnerAmenable (Multiplicative (ZMod 2)) :=
  mt IsUniformlyDiffuseInnerAmenable.isDiffuseInnerAmenable
    not_isDiffuseInnerAmenable_multiplicative_zmod_two

/-- `[Nontrivial]` infinite separating witness: `FreeGroup (Fin 2) × Multiplicative (ZMod 2)` is
uniformly inner amenable. -/
theorem isUniformlyInnerAmenable_freeGroup_prod_zmod_two :
    IsUniformlyInnerAmenable (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) :=
  isUniformlyInnerAmenable_multiplicative_zmod_two.prod_of_right

/-- `[Nontrivial]` infinite separating witness: `FreeGroup (Fin 2) × Multiplicative (ZMod 2)` is
not uniformly diffusely inner amenable. -/
theorem not_isUniformlyDiffuseInnerAmenable_freeGroup_prod_zmod_two :
    ¬ IsUniformlyDiffuseInnerAmenable (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) :=
  mt IsUniformlyDiffuseInnerAmenable.isDiffuseInnerAmenable
    not_isDiffuseInnerAmenable_freeGroup_prod_zmod_two

section Separation

attribute [local instance] TauCeti.Group.structureOfGroup

/-- Sharpness separation witness: every group elementarily equivalent to
`FreeGroup (Fin 2) × Multiplicative (ZMod 2)` is inner amenable, even though this group is not
uniformly diffusely inner amenable (nor ICC). -/
theorem forall_isInnerAmenable_of_elementarilyEquivalent_freeGroup_prod_zmod_two :
    (∀ (H : Type*) [Group H],
      (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) ≅[Language.group] H →
        IsInnerAmenable H) ∧
      ¬ IsUniformlyDiffuseInnerAmenable (FreeGroup (Fin 2) × Multiplicative (ZMod 2)) :=
  ⟨fun _ _ heq ↦ (isUniformlyInnerAmenable_freeGroup_prod_zmod_two.of_elementarilyEquivalent
      heq).isInnerAmenable,
    not_isUniformlyDiffuseInnerAmenable_freeGroup_prod_zmod_two⟩

end Separation

end Witnesses

end Group
