module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension

import PaperLib.Combinatorics.SetFamily.HausslerPacking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# VC-Subgraph $L^2(\hat{P}_x)$ Covering Numbers and Global Maximal Inequalities

Distribution-free empirical process theory for VC-subgraph (bounded pseudo-dimension) function
classes over arbitrary measurable spaces $(\alpha, \mathcal{A})$:

1. **Closed subgraphs and affine invariance**: equivalence of VC dimension between strict and
   closed subgraph classes, complementation and coordinate-equivalence invariance of VC dimension,
   and invariance of `HasPseudoDimLe` under additive translation, negation, and real scaling.
2. **Van der Vaart–Wellner $n$-free $L^2(\hat{P}_x)$ covering bound**: unconditional sample-size
   free covering and packing bounds via weighted vertical-grid discretization and Haussler's
   packing lemma.
3. **Global VC-subgraph maximal inequality**: Dudley chaining in $L^2(\hat{P}_x)$ for arbitrary
   zero-containing VC-subgraph classes (no separability assumption empirically) and population
   expectation bounds under `MemLp F 2 P` envelopes.
4. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` and `IsProbabilityMeasure`
   witnesses separating `d = 0`, `d = 1`, `d = 2`, and non-VC indicator classes.

## Main declarations

- `ProbabilityTheory.closedSubgraphSet`, `ProbabilityTheory.closedSubgraphClass`,
  `ProbabilityTheory.hasVCDimLe_closedSubgraphClass_iff`,
  `ProbabilityTheory.hasPseudoDimLe_iff_hasVCDimLe_closedSubgraphClass`,
  `ProbabilityTheory.shattersSet_compl_iff`, `ProbabilityTheory.hasVCDimLe_compl`,
  `ProbabilityTheory.hasVCDimLe_preimage_equiv`, `ProbabilityTheory.HasPseudoDimLe.sub_fun`,
  `ProbabilityTheory.HasPseudoDimLe.add_fun`, `ProbabilityTheory.HasPseudoDimLe.neg`,
  `ProbabilityTheory.HasPseudoDimLe.const_smul`.
- `ProbabilityTheory.HasPseudoDimLe.packingNumber_toEmpiricalL2_ne_top`,
  `ProbabilityTheory.HasPseudoDimLe.packingNumber_toEmpiricalL2_le`,
  `ProbabilityTheory.HasPseudoDimLe.coveringNumber_toEmpiricalL2_ne_top`,
  `ProbabilityTheory.HasPseudoDimLe.coveringNumber_toEmpiricalL2_le`,
  `ProbabilityTheory.HasPseudoDimLe.coveringNumber_toEmpiricalL2_le_of_le`.
- `ProbabilityTheory.empiricalSupDiscrepancy_eq_of_pointwiseDense_of_integrable`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_eq_of_pointwiseDense_of_envelope`,
  `ProbabilityTheory.absPopulationRademacherComplexity_eq_of_pointwiseDense_of_integrable`,
  `ProbabilityTheory.integral_empiricalSupDiscrepancy_le_two_mul_of_integrable`,
  `ProbabilityTheory.HasPseudoDimLe.absEmpiricalRademacherComplexity_le`,
  `ProbabilityTheory.HasPseudoDimLe.integral_empiricalSupDiscrepancy_le`,
  `ProbabilityTheory.HasPseudoDimLe.integral_empiricalSupDiscrepancy_le_of_countable`,
  `ProbabilityTheory.HasPseudoDimLe.integral_empiricalSupDiscrepancy_le_of_pos_dim`,
  `ProbabilityTheory.HasPseudoDimLe.integral_empiricalSupDiscrepancy_le_of_bdd`.
- `ProbabilityTheory.boundedAffineUnit`,
  `ProbabilityTheory.exists_vcSubgraph_covering_and_maximal_witness`,
  `ProbabilityTheory.exists_vcSubgraph_posDim_and_sharpness_witness`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Closed Subgraphs and Pseudo-Dimension Affine Invariance -/

section ClosedSubgraphsAndInvariance
variable {α β γ : Type*}

/-- Closed subgraph set $\{(a, t) \in \alpha \times \mathbb{R} \mid t \le f(a)\}$ of $f$. -/
def closedSubgraphSet (f : α → ℝ) : Set (α × ℝ) := { p | p.2 ≤ f p.1 }

lemma closedSubgraphSet_def (f : α → ℝ) : closedSubgraphSet f = { p : α × ℝ | p.2 ≤ f p.1 } := rfl

@[simp, grind =] theorem mem_closedSubgraphSet_iff {f : α → ℝ} {p : α × ℝ} :
    p ∈ closedSubgraphSet f ↔ p.2 ≤ f p.1 := Iff.rfl

/-- Closed subgraph set family $\{\mathrm{closedSubgraphSet}(f) : f \in \mathcal{F}\}$. -/
def closedSubgraphClass (ℱ : Set (α → ℝ)) : Set (Set (α × ℝ)) := closedSubgraphSet '' ℱ

lemma closedSubgraphClass_def (ℱ : Set (α → ℝ)) :
    closedSubgraphClass ℱ = closedSubgraphSet '' ℱ := rfl

@[simp, grind =] theorem mem_closedSubgraphClass_iff {ℱ : Set (α → ℝ)} {C : Set (α × ℝ)} :
    C ∈ closedSubgraphClass ℱ ↔ ∃ f ∈ ℱ, closedSubgraphSet f = C := Iff.rfl

/-- Every $f \in \mathcal{F}$ contributes `closedSubgraphSet f` to `closedSubgraphClass ℱ`. -/
theorem closedSubgraphSet_mem_closedSubgraphClass {ℱ : Set (α → ℝ)} {f : α → ℝ} (hf : f ∈ ℱ) :
    closedSubgraphSet f ∈ closedSubgraphClass ℱ := ⟨f, hf, rfl⟩

@[simp, grind =] theorem closedSubgraphClass_empty :
    closedSubgraphClass (∅ : Set (α → ℝ)) = ∅ := image_empty closedSubgraphSet

@[simp, grind =] theorem closedSubgraphClass_singleton (f : α → ℝ) :
    closedSubgraphClass ({f} : Set (α → ℝ)) = {closedSubgraphSet f} := by
  simp [closedSubgraphClass_def]

@[simp] theorem closedSubgraphClass_nonempty_iff {ℱ : Set (α → ℝ)} :
    (closedSubgraphClass ℱ).Nonempty ↔ ℱ.Nonempty := image_nonempty

/-- Monotonicity of `closedSubgraphClass` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem closedSubgraphClass_mono {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    closedSubgraphClass ℱ ⊆ closedSubgraphClass 𝒢 := image_mono hsub

private lemma hasVCDimLe_subgraph_of_closed {ℱ : Set (α → ℝ)} {d : ℕ}
    (hclosed : HasVCDimLe (closedSubgraphClass ℱ) d) : HasVCDimLe (subgraphClass ℱ) d := by
  classical
  intro S hS hshat
  have hex : ∀ T : S.powerset, ∃ f ∈ ℱ, (S : Set (α × ℝ)) ∩ subgraphSet f = (T.1 : Set _) :=
    fun T ↦ by
      obtain ⟨C, hC, hEq⟩ := hshat (Finset.coe_subset.mpr (Finset.mem_powerset.mp T.2))
      obtain ⟨f, hf, rfl⟩ := mem_subgraphClass_iff.mp hC
      exact ⟨f, hf, hEq⟩
  choose f hf hEq using hex
  let D : Finset ℝ :=
    insert 1 (S.powerset.attach.biUnion fun T ↦ T.1.image fun p ↦ f T p.1 - p.2)
  let δ : ℝ := D.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨T, _, hp⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hp
      exact sub_pos.mpr ((hEq T ▸ hpT : p ∈ (S : Set (α × ℝ)) ∩ subgraphSet (f T)).2)
  have hδ_le : ∀ (T : S.powerset) (p : α × ℝ), p ∈ T.1 → δ ≤ f T p.1 - p.2 := fun T p hpT ↦
    Finset.min'_le D _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨T, Finset.mem_attach _ T, Finset.mem_image_of_mem _ hpT⟩))
  let shift : α × ℝ → α × ℝ := fun p ↦ (p.1, p.2 + δ / 2)
  have hinj : Function.Injective shift := fun p q h ↦
    Prod.ext (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2)
  refine hclosed (S.image shift) ((Finset.card_image_of_injective S hinj).trans hS) fun U hU ↦ ?_
  let T : S.powerset :=
    ⟨S.filter fun p ↦ shift p ∈ U, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  refine ⟨closedSubgraphSet (f T), closedSubgraphSet_mem_closedSubgraphClass (hf T),
    Subset.antisymm ?_ ?_⟩
  · rintro q ⟨hqS, hqC⟩
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hqS)
    have hq_val : shift p ∈ closedSubgraphSet (f T) := hqC
    change p.2 + δ / 2 ≤ f T p.1 at hq_val
    have hp_mem : p ∈ (S : Set (α × ℝ)) ∩ subgraphSet (f T) :=
      ⟨hpS, show p.2 < f T p.1 by linarith⟩
    rw [hEq T] at hp_mem; exact (Finset.mem_filter.mp hp_mem).2
  · intro q hqU
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hU hqU))
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem shift hpS), ?_⟩
    change p.2 + δ / 2 ≤ f T p.1; linarith [hδ_le T p (Finset.mem_filter.mpr ⟨hpS, hqU⟩)]

private lemma hasVCDimLe_closed_of_subgraph {ℱ : Set (α → ℝ)} {d : ℕ}
    (hsub : HasVCDimLe (subgraphClass ℱ) d) : HasVCDimLe (closedSubgraphClass ℱ) d := by
  classical
  intro S hS hshat
  have hex : ∀ T : S.powerset, ∃ f ∈ ℱ, (S : Set (α × ℝ)) ∩ closedSubgraphSet f = (T.1 : Set _) :=
    fun T ↦ by
      obtain ⟨C, hC, hEq⟩ := hshat (Finset.coe_subset.mpr (Finset.mem_powerset.mp T.2))
      obtain ⟨f, hf, rfl⟩ := mem_closedSubgraphClass_iff.mp hC
      exact ⟨f, hf, hEq⟩
  choose f hf hEq using hex
  let D : Finset ℝ :=
    insert 1 (S.powerset.attach.biUnion fun T ↦ (S \ T.1).image fun p ↦ p.2 - f T p.1)
  let δ : ℝ := D.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨T, _, hp⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨p, hpST, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hpS, hpnotT⟩ := Finset.mem_sdiff.mp hpST
      have hnot : p ∉ (S : Set (α × ℝ)) ∩ closedSubgraphSet (f T) := by rw [hEq T]; exact hpnotT
      exact sub_pos.mpr (not_le.mp fun hle ↦ hnot ⟨hpS, hle⟩)
  have hδ_le : ∀ (T : S.powerset) (p : α × ℝ), p ∈ S \ T.1 → δ ≤ p.2 - f T p.1 := fun T p hp ↦
    Finset.min'_le D _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨T, Finset.mem_attach _ T, Finset.mem_image_of_mem _ hp⟩))
  let shift : α × ℝ → α × ℝ := fun p ↦ (p.1, p.2 - δ / 2)
  have hinj : Function.Injective shift := fun p q h ↦
    Prod.ext (Prod.mk.inj h).1 (sub_left_inj.mp (Prod.mk.inj h).2)
  refine hsub (S.image shift) ((Finset.card_image_of_injective S hinj).trans hS) fun U hU ↦ ?_
  let T : S.powerset :=
    ⟨S.filter fun p ↦ shift p ∈ U, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  refine ⟨subgraphSet (f T), subgraphSet_mem_subgraphClass (hf T), Subset.antisymm ?_ ?_⟩
  · rintro q ⟨hqS, hqC⟩
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hqS)
    have hpT : p ∈ T.1 := by
      by_contra hpnotT
      have hlt := hδ_le T p (Finset.mem_sdiff.mpr ⟨hpS, hpnotT⟩)
      change p.2 - δ / 2 < f T p.1 at hqC; linarith
    exact (Finset.mem_filter.mp hpT).2
  · intro q hqU
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hU hqU))
    have hp_sub : p ∈ (S : Set (α × ℝ)) ∩ closedSubgraphSet (f T) :=
      hEq T ▸ (Finset.mem_filter.mpr ⟨hpS, hqU⟩ : p ∈ T.1)
    have hp_le : p.2 ≤ f T p.1 := hp_sub.2
    refine ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem shift hpS), ?_⟩
    change p.2 - δ / 2 < f T p.1; linarith

/-- Exact equivalence of bounded VC dimension between closed and strict subgraph classes. -/
theorem hasVCDimLe_closedSubgraphClass_iff {ℱ : Set (α → ℝ)} {d : ℕ} :
    HasVCDimLe (closedSubgraphClass ℱ) d ↔ HasVCDimLe (subgraphClass ℱ) d :=
  ⟨hasVCDimLe_subgraph_of_closed, hasVCDimLe_closed_of_subgraph⟩

/-- Characterization of `HasPseudoDimLe ℱ d` via VC dimension of closed subgraphs. -/
theorem hasPseudoDimLe_iff_hasVCDimLe_closedSubgraphClass {ℱ : Set (α → ℝ)} {d : ℕ} :
    HasPseudoDimLe ℱ d ↔ HasVCDimLe (closedSubgraphClass ℱ) d :=
  (hasPseudoDimLe_def ℱ d).symm ▸ hasVCDimLe_closedSubgraphClass_iff.symm

/-- Complementing every set in a family preserves `ShattersSet`. -/
theorem shattersSet_compl_iff {𝒞 : Set (Set β)} {S : Set β} :
    ShattersSet (compl '' 𝒞) S ↔ ShattersSet 𝒞 S := by
  have haux : ∀ (𝒜 : Set (Set β)), ShattersSet 𝒜 S → ShattersSet (compl '' 𝒜) S := by
    intro 𝒜 hA T hT
    obtain ⟨C, hC, hEq⟩ := hA (sdiff_subset : S \ T ⊆ S)
    refine ⟨Cᶜ, mem_image_of_mem compl hC, ?_⟩
    ext x; simp only [mem_inter_iff, mem_compl_iff]
    refine ⟨fun ⟨hxS, hxC⟩ ↦ ?_, fun hxT ↦ ?_⟩
    · by_cases hxT : x ∈ T
      · exact hxT
      · exfalso; have hxST : x ∈ S \ T := ⟨hxS, hxT⟩; rw [← hEq] at hxST; exact hxC hxST.2
    · refine ⟨hT hxT, fun hxC ↦ ?_⟩
      have hxST : x ∈ S ∩ C := ⟨hT hxT, hxC⟩; rw [hEq] at hxST; exact hxST.2 hxT
  refine ⟨fun h ↦ ?_, haux 𝒞⟩
  have hcc : compl '' (compl '' 𝒞) = 𝒞 := by rw [← image_comp]; simp
  exact hcc ▸ haux (compl '' 𝒞) h

/-- Complementing every set in a family preserves `HasVCDimLe`. -/
theorem hasVCDimLe_compl {𝒞 : Set (Set β)} {d : ℕ} :
    HasVCDimLe (compl '' 𝒞) d ↔ HasVCDimLe 𝒞 d := by
  simp_rw [hasVCDimLe_def, shattersSet_compl_iff]

private lemma hasVCDimLe_preimage_equiv_mp {β γ : Type*} (e : β ≃ γ) (𝒞 : Set (Set γ)) (d : ℕ)
    (hA : HasVCDimLe 𝒞 d) : HasVCDimLe ((fun C ↦ e ⁻¹' C) '' 𝒞) d := by
  intro S hS hshat
  refine hA (S.map e.toEmbedding) (by simpa using hS) fun T hT ↦ ?_
  have hsub_S : e ⁻¹' T ⊆ (S : Set _) := fun b hb ↦ by
    obtain ⟨b', hb'S, hbb'⟩ := Finset.mem_map.mp (Finset.mem_coe.mp (hT hb))
    exact e.injective hbb' ▸ hb'S
  obtain ⟨_, ⟨D, hD, rfl⟩, hEq⟩ := hshat hsub_S
  refine ⟨D, hD, Subset.antisymm ?_ ?_⟩
  · rintro c ⟨hcS, hcD⟩
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hcS)
    have hb : b ∈ (S : Set _) ∩ (e ⁻¹' D) := ⟨hbS, hcD⟩
    rw [hEq] at hb; exact hb
  · intro c hcT
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp (hT hcT))
    have hb : b ∈ e ⁻¹' T := hcT
    rw [← hEq] at hb
    exact ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hb.1, rfl⟩), hb.2⟩

/-- Pulling back a set family along a bijection `e : β ≃ γ` preserves `HasVCDimLe`. -/
theorem hasVCDimLe_preimage_equiv (e : β ≃ γ) (𝒞 : Set (Set γ)) (d : ℕ) :
    HasVCDimLe ((fun C ↦ e ⁻¹' C) '' 𝒞) d ↔ HasVCDimLe 𝒞 d := by
  refine ⟨fun h ↦ ?_, hasVCDimLe_preimage_equiv_mp e 𝒞 d⟩
  have hcomp : (fun C : Set β ↦ e.symm ⁻¹' C) '' ((fun C : Set γ ↦ e ⁻¹' C) '' 𝒞) = 𝒞 := by
    ext D; simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨C, hC, hEq⟩ ↦ by convert hC; ext x; simpa using congrArg (x ∈ ·) hEq.symm,
      fun hD ↦ ⟨D, hD, by ext x; simp⟩⟩
  exact hcomp ▸ hasVCDimLe_preimage_equiv_mp e.symm ((fun C ↦ e ⁻¹' C) '' 𝒞) d h

private lemma hasPseudoDimLe_of_subgraph_equiv {ℱ : Set (α → ℝ)} {d : ℕ} (hp : HasPseudoDimLe ℱ d)
    (φ : (α → ℝ) → (α → ℝ)) (e : α × ℝ ≃ α × ℝ)
    (hset : ∀ f, subgraphSet (φ f) = e ⁻¹' subgraphSet f) :
    HasPseudoDimLe (φ '' ℱ) d := by
  have heq : subgraphClass (φ '' ℱ) = (fun C ↦ e ⁻¹' C) '' subgraphClass ℱ := by
    ext C; simp only [subgraphClass_def, mem_image, exists_exists_and_eq_and]
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ by rw [hset f]
  rw [hasPseudoDimLe_def, heq, hasVCDimLe_preimage_equiv]; exact hp

/-- Subtracting a fixed function $g : \alpha \to \mathbb{R}$ preserves `HasPseudoDimLe`. -/
theorem HasPseudoDimLe.sub_fun {ℱ : Set (α → ℝ)} {d : ℕ} (hp : HasPseudoDimLe ℱ d)
    (g : α → ℝ) : HasPseudoDimLe ((fun f a ↦ f a - g a) '' ℱ) d :=
  hasPseudoDimLe_of_subgraph_equiv hp _
    { toFun := fun p ↦ (p.1, p.2 + g p.1), invFun := fun p ↦ (p.1, p.2 - g p.1),
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun p ↦ by ext <;> simp }
    fun f ↦ by ext p; simp [lt_sub_iff_add_lt]

/-- Adding a fixed function $g : \alpha \to \mathbb{R}$ preserves `HasPseudoDimLe`. -/
theorem HasPseudoDimLe.add_fun {ℱ : Set (α → ℝ)} {d : ℕ} (hp : HasPseudoDimLe ℱ d)
    (g : α → ℝ) : HasPseudoDimLe ((fun f a ↦ f a + g a) '' ℱ) d := by
  simpa [sub_neg_eq_add] using hp.sub_fun (-g)

/-- Negation $\mathcal{F} \mapsto -\mathcal{F}$ preserves `HasPseudoDimLe`. -/
theorem HasPseudoDimLe.neg {ℱ : Set (α → ℝ)} {d : ℕ} (hp : HasPseudoDimLe ℱ d) :
    HasPseudoDimLe ((-·) '' ℱ) d := by
  let e : α × ℝ ≃ α × ℝ :=
    { toFun := fun p ↦ (p.1, -p.2), invFun := fun p ↦ (p.1, -p.2),
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun p ↦ by ext <;> simp }
  have heq : subgraphClass ((-·) '' ℱ) =
      (fun C ↦ e ⁻¹' C) '' (compl '' closedSubgraphClass ℱ) := by
    ext C
    simp only [subgraphClass_def, closedSubgraphClass_def, mem_image, exists_exists_and_eq_and]
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ by
      rw [show subgraphSet (-f) = e ⁻¹' (closedSubgraphSet f)ᶜ by ext p; simp [e, lt_neg]]
  rw [hasPseudoDimLe_def, heq, hasVCDimLe_preimage_equiv, hasVCDimLe_compl,
    hasVCDimLe_closedSubgraphClass_iff]; exact hp

/-- Scalar multiplication $\mathcal{F} \mapsto c \cdot \mathcal{F}$ preserves `HasPseudoDimLe`. -/
theorem HasPseudoDimLe.const_smul {ℱ : Set (α → ℝ)} {d : ℕ} (hp : HasPseudoDimLe ℱ d) (c : ℝ) :
    HasPseudoDimLe ((c • ·) '' ℱ) d := by
  have hpos : ∀ {r : ℝ}, 0 < r → ∀ {𝒢 : Set (α → ℝ)}, HasPseudoDimLe 𝒢 d →
      HasPseudoDimLe ((r • ·) '' 𝒢) d := fun {r} hr {𝒢} h𝒢 ↦
    hasPseudoDimLe_of_subgraph_equiv h𝒢 _
      { toFun := fun p ↦ (p.1, r⁻¹ * p.2), invFun := fun p ↦ (p.1, r * p.2),
        left_inv := fun p ↦ Prod.ext rfl (by dsimp only; exact mul_inv_cancel_left₀ hr.ne' p.2),
        right_inv := fun p ↦ Prod.ext rfl (by dsimp only; exact inv_mul_cancel_left₀ hr.ne' p.2) }
      fun f ↦ by ext p; simp [inv_mul_lt_iff₀ hr, mul_comm r]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have heq : (c • ·) '' ℱ = ((-c) • ·) '' ((-·) '' ℱ) := by
      ext g; simp only [mem_image, exists_exists_and_eq_and]
      exact exists_congr fun f ↦ and_congr_right fun _ ↦ by
        simp [funext_iff, Pi.smul_apply, smul_eq_mul]
    rw [heq]; exact hpos (neg_pos.mpr hc) hp.neg
  · exact (hasPseudoDimLe_singleton 0 d).mono_left <| by rintro _ ⟨f, _, rfl⟩; simp
  · exact hpos hc hp

end ClosedSubgraphsAndInvariance

/-! ### 2. Van der Vaart–Wellner $n$-Free $L^2(\hat{P}_x)$ Covering and Packing Bounds -/

section VWCoveringBound

private lemma vertical_grid_symmDiff_card_ge {α : Type*} [DecidableEq α] (a : α)
    {F_a u_a v_a M W_a : ℝ} (hFa : 0 < F_a) (hu : |u_a| ≤ F_a) (hv : |v_a| ≤ F_a)
    (hM : 0 ≤ M) (hW : 0 ≤ W_a) {m_a : ℕ} (hm_eq : m_a = ⌊M * W_a⌋₊)
    {X_M A_u A_v : Finset (α × ℝ)}
    (hgrid : ∀ j < m_a, (a, -F_a + (2 * (j : ℝ) + 1) / (m_a : ℝ) * F_a) ∈ X_M)
    (hAu : ∀ p ∈ X_M, p.1 = a → (p ∈ A_u ↔ p.2 < u_a))
    (hAv : ∀ p ∈ X_M, p.1 = a → (p ∈ A_v ↔ p.2 < v_a)) :
    M * W_a * (|u_a - v_a| / (2 * F_a)) - 2 ≤
      (((symmDiff A_u A_v).filter fun p : α × ℝ ↦ p.1 = a).card : ℝ) := by
  have hratio_le : |u_a - v_a| / (2 * F_a) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact (abs_sub _ _).trans (by linarith)
  rcases Nat.eq_zero_or_pos m_a with hm0 | hm_pos
  · have hMW_lt : M * W_a < 1 := by
      by_contra! h1; have : 1 ≤ m_a := hm_eq ▸ Nat.le_floor (by exact_mod_cast h1); omega
    have hprod_le : M * W_a * (|u_a - v_a| / (2 * F_a)) ≤ 1 :=
      (mul_le_of_le_one_right (mul_nonneg hM hW) hratio_le).trans hMW_lt.le
    exact (by linarith : M * W_a * (|u_a - v_a| / (2 * F_a)) - 2 ≤ 0).trans (Nat.cast_nonneg _)
  let lo : ℝ := min u_a v_a
  let hi : ℝ := max u_a v_a
  have hlo_ge : -F_a ≤ lo := le_min (neg_le_of_abs_le hu) (neg_le_of_abs_le hv)
  have hhi_le : hi ≤ F_a := max_le (le_of_abs_le hu) (le_of_abs_le hv)
  let A_a : ℝ := (m_a : ℝ) * (lo + F_a) / (2 * F_a) - 1 / 2
  let B_a : ℝ := (m_a : ℝ) * (hi + F_a) / (2 * F_a) - 1 / 2
  have hm_pos_r : (0 : ℝ) < m_a := Nat.cast_pos.mpr hm_pos
  have hAa_ge : (-1 : ℝ) / 2 ≤ A_a := by
    have : 0 ≤ (m_a : ℝ) * (lo + F_a) / (2 * F_a) :=
      div_nonneg (mul_nonneg hm_pos_r.le (by linarith)) (by positivity)
    dsimp [A_a]; linarith
  have hAB_le : A_a ≤ B_a := by
    dsimp [A_a, B_a]; have hle : lo ≤ hi := min_le_max
    have : (m_a : ℝ) * (lo + F_a) / (2 * F_a) ≤ (m_a : ℝ) * (hi + F_a) / (2 * F_a) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hm_pos_r.le) (by positivity)
    linarith
  have hceil_nn : 0 ≤ Int.ceil A_a := by
    have : (-1 : ℤ) < Int.ceil A_a := Int.lt_ceil.mpr (by push_cast; linarith); omega
  let K_a : Finset ℤ := Finset.Ico (Int.ceil A_a) (Int.ceil B_a)
  let t : ℕ → ℝ := fun j ↦ -F_a + (2 * (j : ℝ) + 1) / (m_a : ℝ) * F_a
  let φ : ℤ → α × ℝ := fun k ↦ (a, t k.toNat)
  have hφ_inj : Set.InjOn φ (K_a : Set ℤ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have hk₁_ge : 0 ≤ k₁ := hceil_nn.trans (Finset.mem_Ico.mp (Finset.mem_coe.mp hk₁)).1
    have hk₂_ge : 0 ≤ k₂ := hceil_nn.trans (Finset.mem_Ico.mp (Finset.mem_coe.mp hk₂)).1
    have ht_eq : t k₁.toNat = t k₂.toNat := (Prod.mk.inj heq).2
    dsimp [t] at ht_eq
    have h1 : (2 * (k₁.toNat : ℝ) + 1) / (m_a : ℝ) * F_a =
        (2 * (k₂.toNat : ℝ) + 1) / (m_a : ℝ) * F_a := by linarith
    have h2 : 2 * (k₁.toNat : ℝ) + 1 = 2 * (k₂.toNat : ℝ) + 1 :=
      (div_left_inj₀ hm_pos_r.ne').mp (mul_right_cancel₀ hFa.ne' h1)
    have hk_eq : k₁.toNat = k₂.toNat := by
      exact_mod_cast (by linarith : (k₁.toNat : ℝ) = k₂.toNat)
    omega
  have hφ_mem : ∀ k ∈ K_a, φ k ∈ (symmDiff A_u A_v).filter fun p : α × ℝ ↦ p.1 = a := by
    intro k hk
    have hk_ge : 0 ≤ k := hceil_nn.trans (Finset.mem_Ico.mp hk).1
    have hk_A : A_a ≤ (k : ℝ) := Int.ceil_le.mp (Finset.mem_Ico.mp hk).1
    have hk_B : (k : ℝ) < B_a := Int.lt_ceil.mp (Finset.mem_Ico.mp hk).2
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_toNat, max_eq_left hk_ge]
    have hlo_le_t : lo ≤ t k.toNat := by
      dsimp [t, A_a] at hk_A ⊢; rw [hcast, le_neg_add_iff_add_le, ← div_le_iff₀ hFa]
      have : (m_a : ℝ) * (lo + F_a) / (2 * F_a) ≤ (k : ℝ) + 1 / 2 := by linarith
      rw [div_le_iff₀ (by positivity)] at this; rw [div_le_div_iff₀ hFa hm_pos_r]; linarith
    have ht_lt_hi : t k.toNat < hi := by
      dsimp [t, B_a] at hk_B ⊢; rw [hcast, neg_add_lt_iff_lt_add, ← lt_div_iff₀ hFa]
      have : (k : ℝ) + 1 / 2 < (m_a : ℝ) * (hi + F_a) / (2 * F_a) := by linarith
      rw [lt_div_iff₀ (by positivity)] at this; rw [div_lt_div_iff₀ hm_pos_r hFa]; linarith
    have hj_lt_m : k.toNat < m_a := by
      have hlt_Fa : t k.toNat < F_a := ht_lt_hi.trans_le hhi_le; dsimp [t] at hlt_Fa
      have h1 : (2 * (k.toNat : ℝ) + 1) / (m_a : ℝ) < 2 := by
        rw [← mul_lt_mul_iff_left₀ hFa]; nlinarith
      rw [div_lt_iff₀ hm_pos_r] at h1
      have h2 : 2 * k.toNat + 1 < 2 * m_a := by exact_mod_cast h1
      omega
    have hp_X : φ k ∈ X_M := hgrid k.toNat hj_lt_m
    refine Finset.mem_filter.mpr ⟨Finset.mem_symmDiff.mpr ?_, rfl⟩
    rcases le_total u_a v_a with huv_a | hvu_a
    · have hlo_eq : lo = u_a := min_eq_left huv_a
      have hhi_eq : hi = v_a := max_eq_right huv_a
      right; refine ⟨(hAv (φ k) hp_X rfl).mpr (by linarith),
        fun hmem ↦ by have := (hAu (φ k) hp_X rfl).mp hmem; linarith⟩
    · have hlo_eq : lo = v_a := min_eq_right hvu_a
      have hhi_eq : hi = u_a := max_eq_left hvu_a
      left; refine ⟨(hAu (φ k) hp_X rfl).mpr (by linarith),
        fun hmem ↦ by have := (hAv (φ k) hp_X rfl).mp hmem; linarith⟩
  have hKa_eq : (K_a.card : ℝ) = (Int.ceil B_a : ℝ) - (Int.ceil A_a : ℝ) := by
    rw [Int.card_Ico, ← Int.cast_natCast, Int.ofNat_toNat,
      max_eq_left (sub_nonneg.mpr (Int.ceil_le_ceil hAB_le)), Int.cast_sub]
  have hBA_eq : B_a - A_a = (m_a : ℝ) * (|u_a - v_a| / (2 * F_a)) := by
    have hdiff : hi - lo = |u_a - v_a| := by rw [max_sub_min_eq_abs, abs_sub_comm]
    dsimp [B_a, A_a]
    rw [show (m_a : ℝ) * (hi + F_a) / (2 * F_a) - 1 / 2 -
      ((m_a : ℝ) * (lo + F_a) / (2 * F_a) - 1 / 2) =
      (m_a : ℝ) * ((hi - lo) / (2 * F_a)) by ring, hdiff]
  have hm_mul : M * W_a * (|u_a - v_a| / (2 * F_a)) - 1 ≤
      (m_a : ℝ) * (|u_a - v_a| / (2 * F_a)) := by
    have hm_gt : M * W_a - 1 ≤ (m_a : ℝ) := by
      have := Nat.lt_floor_add_one (M * W_a); rw [← hm_eq] at this; linarith
    have := mul_le_mul_of_nonneg_right hm_gt (by positivity : 0 ≤ |u_a - v_a| / (2 * F_a))
    nlinarith
  have hcast_le : (K_a.card : ℝ) ≤ (((symmDiff A_u A_v).filter fun p ↦ p.1 = a).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card_of_injOn φ hφ_mem hφ_inj)
  linarith [Int.le_ceil B_a, Int.ceil_lt_add_one A_a]

private lemma empiricalL2Dist_le_of_env {α κ : Type*} [Fintype κ] (x : κ → α)
    {f F : α → ℝ} (hf : ∀ i : κ, |f (x i)| ≤ F (x i)) :
    empiricalL2Dist x f 0 ≤ empiricalL2Dist x F 0 := by
  refine (sq_le_sq₀ (empiricalL2Dist_nonneg _ _ _) (empiricalL2Dist_nonneg _ _ _)).mp ?_
  rw [empiricalL2Dist_sq, empiricalL2Dist_sq]
  simp_rw [empiricalExpectation_def, Pi.zero_apply, sub_zero]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← sq_abs (f (x i))]; exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2

private lemma empiricalL2Dist_le_two_mul_of_env {α κ : Type*} [Fintype κ] (x : κ → α)
    {f g F : α → ℝ} (hf : ∀ i : κ, |f (x i)| ≤ F (x i)) (hg : ∀ i : κ, |g (x i)| ≤ F (x i)) :
    empiricalL2Dist x f g ≤ 2 * empiricalL2Dist x F 0 := by
  refine (sq_le_sq₀ (empiricalL2Dist_nonneg _ _ _)
    (mul_nonneg zero_le_two (empiricalL2Dist_nonneg x F 0))).mp ?_
  rw [empiricalL2Dist_sq, mul_pow, empiricalL2Dist_sq]
  simp_rw [empiricalExpectation_def, Pi.zero_apply, sub_zero]
  rw [← mul_assoc, mul_comm (2 ^ 2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (Finset.mul_sum _ _ _).symm) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h1 : |f (x i) - g (x i)| ≤ 2 * F (x i) := (abs_sub _ _).trans (by linarith [hf i, hg i])
  rw [← sq_abs (f (x i) - g (x i))]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)

private lemma card_separated_toEmpiricalL2_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (x : κ → α)
    {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i)) {ε : ℝ} (hε : 0 < ε)
    {C : Finset (EmpiricalL2 x)} (hC_sub : (C : Set (EmpiricalL2 x)) ⊆ toEmpiricalL2 x '' ℱ)
    (hC_sep : (C : Set (EmpiricalL2 x)).Pairwise fun u v ↦
      (Real.toNNReal ε : ℝ≥0∞) < edist u v) :
    (C.card : ℝ) ≤ max 1 (Real.exp 1 * ((d : ℝ) + 1) *
      (8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / ε ^ 2) ^ d) := by
  classical
  by_cases hcard1 : C.card ≤ 1
  · exact (by exact_mod_cast hcard1 : (C.card : ℝ) ≤ 1).trans (le_max_left _ _)
  obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have heps_lt_dist : ∀ {u v : EmpiricalL2 x}, u ∈ C → v ∈ C → u ≠ v → ε < dist u v := by
    intro u v hu hv hne
    have hed : (Real.toNNReal ε : ℝ≥0∞) < edist u v := hC_sep hu hv hne
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le] at hed
    exact lt_of_not_ge fun hle ↦ hed.not_ge (ENNReal.ofReal_le_ofReal hle)
  obtain ⟨f₀, hf₀, hf₀_eq⟩ := hC_sub hu₀
  obtain ⟨g₀, hg₀, hg₀_eq⟩ := hC_sub hv₀
  have hne_κ : Nonempty κ := by
    by_contra hemp; have : IsEmpty κ := not_nonempty_iff.mp hemp
    have hd0 : dist u₀ v₀ = 0 := by
      rw [← hf₀_eq, ← hg₀_eq, dist_toEmpiricalL2, empiricalL2Dist_of_isEmpty]
    linarith [heps_lt_dist hu₀ hv₀ huv]
  have hF_nn : ∀ i : κ, 0 ≤ F (x i) := fun i ↦ (abs_nonneg _).trans (henv f₀ hf₀ i)
  let R : ℝ := empiricalL2Dist x F 0
  have hR_nn : 0 ≤ R := empiricalL2Dist_nonneg x F 0
  have hdist_le_2R : dist u₀ v₀ ≤ 2 * R := by
    rw [← hf₀_eq, ← hg₀_eq, dist_toEmpiricalL2]
    exact empiricalL2Dist_le_two_mul_of_env x (henv f₀ hf₀) (henv g₀ hg₀)
  have hR_pos : 0 < R := by linarith [heps_lt_dist hu₀ hv₀ huv]
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let S_sq : ℝ := ∑ i : κ, F (x i) ^ 2
  have hS_sq_eq : S_sq = (Fintype.card κ : ℝ) * R ^ 2 := by
    simp only [R, empiricalL2Dist_sq, empiricalExpectation_def, Pi.zero_apply, sub_zero, S_sq]
    rw [mul_inv_cancel_left₀ hn_pos.ne']
  have hS_sq_pos : 0 < S_sq := by rw [hS_sq_eq]; positivity
  choose rep hrep_mem hrep_eq using fun u : C ↦ hC_sub u.2
  let fn : EmpiricalL2 x → α → ℝ := fun u ↦ if hu : u ∈ C then rep ⟨u, hu⟩ else 0
  have hfn_mem : ∀ u ∈ C, fn u ∈ ℱ := fun u hu ↦ by
    dsimp [fn]; rw [dite_eq_left hu]; exact hrep_mem ⟨u, hu⟩
  have hfn_dist : ∀ u ∈ C, ∀ v ∈ C, dist u v = empiricalL2Dist x (fn u) (fn v) := fun u hu v hv ↦ by
    dsimp [fn]; rw [dite_eq_left hu, dite_eq_left hv, ← dist_toEmpiricalL2,
      hrep_eq ⟨u, hu⟩, hrep_eq ⟨v, hv⟩]
  let U : Finset α := (Finset.univ.image x).filter fun a ↦ 0 < F a
  let c : α → ℕ := fun a ↦ (Finset.univ.filter fun i : κ ↦ x i = a).card
  have hU_pos : ∀ a ∈ U, 0 < F a := fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hU_env : ∀ a ∈ U, ∀ u ∈ C, |fn u a| ≤ F a := fun a ha u hu ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
    exact henv (fn u) (hfn_mem u hu) i
  have hsum_fiber : ∀ φ : α → ℝ, (∀ i : κ, x i ∉ U → φ (x i) = 0) →
      ∑ i : κ, φ (x i) = ∑ a ∈ U, (c a : ℝ) * φ a := fun φ h0 ↦ by
    have hsplit : ∑ i : κ, φ (x i) = ∑ i ∈ Finset.univ.filter (fun i : κ ↦ x i ∈ U), φ (x i) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦
        h0 i fun hU ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hU⟩)).symm
    rw [hsplit, ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun i : κ ↦ x i ∈ U) (t := U) (g := x)
      fun i hi ↦ (Finset.mem_filter.mp hi).2]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hfilt : (Finset.univ.filter fun i : κ ↦ x i ∈ U).filter (fun i ↦ x i = a) =
        Finset.univ.filter (fun i ↦ x i = a) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩
    rw [Finset.sum_congr hfilt fun _ hi ↦ by rw [(Finset.mem_filter.mp hi).2],
      Finset.sum_const, nsmul_eq_mul]
  have hF0_notU : ∀ i : κ, x i ∉ U → F (x i) = 0 := fun i hi ↦ le_antisymm
    (not_lt.mp fun hpos ↦ hi
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hpos⟩))
    (hF_nn i)
  have hS_sq_U : ∑ a ∈ U, (c a : ℝ) * F a ^ 2 = S_sq :=
    (hsum_fiber (fun a ↦ F a ^ 2) fun i hi ↦ by rw [hF0_notU i hi, sq, mul_zero]).symm
  have hsep_U : ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      ε ^ 2 / (4 * R ^ 2) ≤
        ∑ a ∈ U, ((c a : ℝ) * F a ^ 2 / S_sq) * (|fn u a - fn v a| / (2 * F a)) := by
    intro u hu v hv huv
    have h1 : ε ^ 2 ≤ empiricalL2Dist x (fn u) (fn v) ^ 2 :=
      pow_le_pow_left₀ hε.le (hfn_dist u hu v hv ▸ heps_lt_dist hu hv huv).le 2
    rw [empiricalL2Dist_sq, empiricalExpectation_def] at h1
    have hsq : (Fintype.card κ : ℝ) * ε ^ 2 ≤ ∑ i : κ, (fn u (x i) - fn v (x i)) ^ 2 := by
      calc (Fintype.card κ : ℝ) * ε ^ 2
          ≤ (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹ * ∑ i, (fn u (x i) - fn v (x i)) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = ∑ i, (fn u (x i) - fn v (x i)) ^ 2 := mul_inv_cancel_left₀ hn_pos.ne' _
    have h2F : ∑ i : κ, (fn u (x i) - fn v (x i)) ^ 2 ≤
        ∑ a ∈ U, (c a : ℝ) * (2 * F a * |fn u a - fn v a|) :=
      (Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (fn u (x i) - fn v (x i)), sq]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
          (by linarith [henv (fn u) (hfn_mem u hu) i, henv (fn v) (hfn_mem v hv) i]))
          (abs_nonneg _)).trans_eq
        (hsum_fiber (fun a ↦ 2 * F a * |fn u a - fn v a|) fun i hi ↦ by rw [hF0_notU i hi]; ring)
    have hterm : ∑ a ∈ U, ((c a : ℝ) * F a ^ 2 / S_sq) * (|fn u a - fn v a| / (2 * F a)) =
        (∑ a ∈ U, (c a : ℝ) * (2 * F a * |fn u a - fn v a|)) / (4 * S_sq) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hFa : F a ≠ 0 := (hU_pos a ha).ne'; field_simp [hS_sq_pos.ne', hFa]; ring
    rw [hterm, hS_sq_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (hsq.trans h2F) (show 0 ≤ 4 * R ^ 2 by positivity)]
  let seq : ℕ → ℝ := fun M ↦ max 1 (Real.exp 1 * ((d : ℝ) + 1) *
    (2 * Real.exp 1 * (M : ℝ) / ((M : ℝ) * (ε ^ 2 / (4 * R ^ 2)) - 2 * (U.card : ℝ))) ^ d)
  have hstep : ∀ M : ℕ, 2 * (U.card : ℝ) < (M : ℝ) * (ε ^ 2 / (4 * R ^ 2)) →
      (C.card : ℝ) ≤ seq M := by
    intro M hM_pos
    let W : α → ℝ := fun a ↦ (c a : ℝ) * F a ^ 2 / S_sq
    let m : α → ℕ := fun a ↦ ⌊(M : ℝ) * W a⌋₊
    let t : α → ℕ → ℝ := fun a j ↦ -F a + (2 * (j : ℝ) + 1) / (m a : ℝ) * F a
    let X_M : Finset (α × ℝ) := U.biUnion fun a ↦ (Finset.range (m a)).image fun j ↦ (a, t a j)
    let A : EmpiricalL2 x → Finset (α × ℝ) := fun u ↦ X_M.filter fun p ↦ p.2 < fn u p.1
    let 𝒜 : Finset (Finset (α × ℝ)) := C.image A
    have h𝒜_sub : 𝒜 ⊆ X_M.powerset := fun B hB ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have h𝒜_vc : 𝒜.vcDim ≤ d := by
      refine Nat.le_of_not_lt fun hlt ↦ ?_
      obtain ⟨S, hS_card, hS_shat⟩ :=
        Finset.exists_shatters_card_eq_vcDim ⟨A u₀, Finset.mem_image_of_mem A hu₀⟩
      have hS_sub_X : S ⊆ X_M := by
        obtain ⟨B, hB, hEq⟩ := hS_shat (Finset.Subset.refl S)
        exact fun p hp ↦
          (Finset.mem_powerset.mp (h𝒜_sub hB)) (Finset.mem_inter.mp (hEq.symm ▸ hp)).2
      have hshat_sub : ShattersSet (subgraphClass ℱ) (S : Set (α × ℝ)) := fun T hT ↦ by
        obtain ⟨B, hB, hEq⟩ := hS_shat (Finset.filter_subset (fun p ↦ p ∈ T) S)
        obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hB
        refine ⟨subgraphSet (fn u), subgraphSet_mem_subgraphClass (hfn_mem u huC), ?_⟩
        ext p; constructor
        · rintro ⟨hpS, hp_lt⟩
          have hpST : p ∈ S ∩ A u :=
            Finset.mem_inter.mpr ⟨hpS, Finset.mem_filter.mpr ⟨hS_sub_X hpS, hp_lt⟩⟩
          rw [hEq] at hpST; exact (Finset.mem_filter.mp hpST).2
        · intro hpT
          have hpTfin : p ∈ S.filter (fun q ↦ q ∈ T) := Finset.mem_filter.mpr ⟨hT hpT, hpT⟩
          rw [← hEq] at hpTfin
          exact ⟨hT hpT, (Finset.mem_filter.mp (Finset.mem_inter.mp hpTfin).2).2⟩
      exact hasVCDimLe_iff_forall_card_gt.mp hpdim S (hS_card ▸ hlt) hshat_sub
    have hX_card : X_M.card ≤ M := by
      have hsum_cast : ((∑ a ∈ U, m a : ℕ) : ℝ) ≤ (M : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ a ∈ U, (m a : ℝ)
            ≤ ∑ a ∈ U, (M : ℝ) * W a := Finset.sum_le_sum fun a _ ↦
              Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (by dsimp [W]; positivity))
          _ = (M : ℝ) * ∑ a ∈ U, W a := (Finset.mul_sum _ _ _).symm
          _ = (M : ℝ) := by
              rw [show ∑ a ∈ U, W a = 1 by
                dsimp [W]; rw [← Finset.sum_div, hS_sq_U, div_self hS_sq_pos.ne'], mul_one]
      exact (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by simp))).trans
        (Nat.cast_le.mp hsum_cast)
    let s_M : ℝ := (M : ℝ) * (ε ^ 2 / (4 * R ^ 2)) - 2 * (U.card : ℝ)
    have hs_M_pos : 0 < s_M := sub_pos.mpr hM_pos
    have hsymm_lb : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → s_M ≤ ((symmDiff (A u) (A v)).card : ℝ) := by
      intro u hu v hv huv
      have hcol_disj : (U : Set α).PairwiseDisjoint
          (fun a ↦ (symmDiff (A u) (A v)).filter fun p : α × ℝ ↦ p.1 = a) := fun a _ b _ hab ↦
        Finset.disjoint_left.mpr fun p hpa hpb ↦
          hab ((Finset.mem_filter.mp hpa).2.symm.trans (Finset.mem_filter.mp hpb).2)
      have hpart_le : (∑ a ∈ U, ((symmDiff (A u) (A v)).filter fun p ↦ p.1 = a).card : ℕ) ≤
          (symmDiff (A u) (A v)).card := by
        rw [← Finset.card_biUnion hcol_disj]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
      have hcol_lb : ∀ a ∈ U, (M : ℝ) * W a * (|fn u a - fn v a| / (2 * F a)) - 2 ≤
          (((symmDiff (A u) (A v)).filter fun p : α × ℝ ↦ p.1 = a).card : ℝ) := fun a ha ↦
        vertical_grid_symmDiff_card_ge a (hU_pos a ha) (hU_env a ha u hu) (hU_env a ha v hv)
          (Nat.cast_nonneg M) (by dsimp [W]; positivity) rfl
          (fun j hj ↦ Finset.mem_biUnion.mpr
            ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)⟩)
          (fun p hpX hpa ↦ ⟨fun h ↦ hpa ▸ (Finset.mem_filter.mp h).2,
            fun h ↦ Finset.mem_filter.mpr ⟨hpX, hpa ▸ h⟩⟩)
          (fun p hpX hpa ↦ ⟨fun h ↦ hpa ▸ (Finset.mem_filter.mp h).2,
            fun h ↦ Finset.mem_filter.mpr ⟨hpX, hpa ▸ h⟩⟩)
      calc s_M ≤ (M : ℝ) * (∑ a ∈ U, W a * (|fn u a - fn v a| / (2 * F a))) - 2 * (U.card : ℝ) := by
            have := mul_le_mul_of_nonneg_left (hsep_U u hu v hv huv) (Nat.cast_nonneg M); linarith
        _ = ∑ a ∈ U, ((M : ℝ) * W a * (|fn u a - fn v a| / (2 * F a)) - 2) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            simp only [mul_assoc, mul_comm (2 : ℝ) (U.card : ℝ)]
        _ ≤ ∑ a ∈ U, (((symmDiff (A u) (A v)).filter fun p : α × ℝ ↦ p.1 = a).card : ℝ) :=
            Finset.sum_le_sum hcol_lb
        _ ≤ ((symmDiff (A u) (A v)).card : ℝ) := by exact_mod_cast hpart_le
    have hA_inj : Set.InjOn A (C : Set (EmpiricalL2 x)) := fun u hu v hv hEq ↦ by
      by_contra hne; have hlb := hsymm_lb u hu v hv hne
      rw [hEq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero] at hlb
      linarith
    have h𝒜_sep : (𝒜 : Set (Finset (α × ℝ))).Pairwise fun S₁ S₂ ↦
        s_M ≤ ((symmDiff S₁ S₂).card : ℝ) := fun S₁ hS₁ S₂ hS₂ hne ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
      exact hsymm_lb u hu v hv fun heq ↦ hne (congrArg A heq)
    have hhaus := Finset.card_le_max_one_haussler_of_pairwise_le_card_symmDiff
      h𝒜_sub h𝒜_vc hs_M_pos h𝒜_sep
    rw [Finset.card_image_of_injOn hA_inj] at hhaus
    refine hhaus.trans (max_le_max le_rfl ?_)
    have hdiv : 2 * Real.exp 1 * (X_M.card : ℝ) / s_M ≤ 2 * Real.exp 1 * (M : ℝ) / s_M :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX_card) (by positivity)) hs_M_pos.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv d) (by positivity)
  have hlim_ratio : Tendsto (fun M : ℕ ↦
      2 * Real.exp 1 * (M : ℝ) / ((M : ℝ) * (ε ^ 2 / (4 * R ^ 2)) - 2 * (U.card : ℝ)))
      atTop (𝓝 (8 * Real.exp 1 * R ^ 2 / ε ^ 2)) := by
    let α₀ : ℝ := ε ^ 2 / (4 * R ^ 2); have hα₀_pos : 0 < α₀ := by positivity
    have hrewrite : ∀ᶠ M : ℕ in atTop,
        2 * Real.exp 1 * (M : ℝ) / ((M : ℝ) * α₀ - 2 * (U.card : ℝ)) =
          (2 * Real.exp 1) / (α₀ - 2 * (U.card : ℝ) / (M : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; field_simp [hM_pos.ne']
    refine Tendsto.congr' (EventuallyEq.symm hrewrite) ?_
    have hsub_tend : Tendsto (fun M : ℕ ↦ α₀ - 2 * (U.card : ℝ) / (M : ℝ)) atTop (𝓝 (α₀ - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub_tend
    have hdiv_tend : Tendsto (fun M : ℕ ↦ (2 * Real.exp 1) / (α₀ - 2 * (U.card : ℝ) / (M : ℝ)))
        atTop (𝓝 (2 * Real.exp 1 / α₀)) :=
      (tendsto_const_nhds (x := 2 * Real.exp 1)).div hsub_tend hα₀_pos.ne'
    convert hdiv_tend using 2; dsimp [α₀]; field_simp [hε.ne', hR_pos.ne']; ring
  have hev_le : ∀ᶠ M : ℕ in atTop, (C.card : ℝ) ≤
      max 1 (Real.exp 1 * ((d : ℝ) + 1) * (2 * Real.exp 1 * (M : ℝ) /
        ((M : ℝ) * (ε ^ 2 / (4 * R ^ 2)) - 2 * (U.card : ℝ))) ^ d) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (U.card : ℝ) / (ε ^ 2 / (4 * R ^ 2)))
    filter_upwards [eventually_ge_atTop M₀] with M hM
    exact hstep M ((div_lt_iff₀ (by positivity : 0 < ε ^ 2 / (4 * R ^ 2))).mp
      (hM₀.trans_le (Nat.cast_le.mpr hM)))
  simp only [R] at hlim_ratio hev_le
  exact ge_of_tendsto (tendsto_const_nhds.max (tendsto_const_nhds.mul (hlim_ratio.pow d))) hev_le

/-- Finiteness of the empirical $L^2(\hat{P}_x)$ packing number under bounded pseudo-dimension
and finite empirical $L^2$ envelope norm. -/
theorem HasPseudoDimLe.packingNumber_toEmpiricalL2_ne_top {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (x : κ → α)
    {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i)) {ε : ℝ} (hε : 0 < ε) :
    Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≠ ⊤ := by
  classical
  let B : ℝ := max 1 (Real.exp 1 * ((d : ℝ) + 1) *
    (8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / ε ^ 2) ^ d)
  have hB_le : Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≤ (⌊B⌋₊ : ℕ∞) := by
    refine iSup_le fun C ↦ iSup_le fun hC_sub ↦ iSup_le fun hC_sep ↦ ?_
    have hC_fin : C.Finite := by
      by_contra hinf
      obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (⌊B⌋₊ + 1)
      have hcard_le := card_separated_toEmpiricalL2_le hpdim x henv hε
        (hC₀_sub.trans hC_sub) (hC_sep.mono hC₀_sub)
      have hlt : B < (C₀.card : ℝ) := by
        rw [hC₀_card, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one B
      linarith
    have hle := card_separated_toEmpiricalL2_le hpdim x henv hε
      (hC_fin.coe_toFinset.symm ▸ hC_sub) (hC_fin.coe_toFinset.symm ▸ hC_sep)
    rw [← hC_fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.mpr (Nat.le_floor hle)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top ⌊B⌋₊) hB_le

/-- **Van der Vaart–Wellner $n$-free $L^2(\hat{P}_x)$ packing bound** under bounded
pseudo-dimension: for every $\varepsilon > 0$ and envelope $F$,
$D(\varepsilon, \mathcal{F}, L^2(\hat{P}_x)) \le
\max\bigl(1,\, e(d+1)(8e \|F\|_{L^2(\hat{P}_x)}^2 / \varepsilon^2)^d\bigr)$. -/
theorem HasPseudoDimLe.packingNumber_toEmpiricalL2_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (x : κ → α)
    {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i)) {ε : ℝ} (hε : 0 < ε) :
    ((Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ) ≤
      max 1 (Real.exp 1 * ((d : ℝ) + 1) *
        (8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / ε ^ 2) ^ d) := by
  classical
  have hne_top := hpdim.packingNumber_toEmpiricalL2_ne_top x henv hε
  obtain ⟨C, hC_sub, hC_fin, hC_sep, hC_enc⟩ := Metric.exists_set_encard_eq_packingNumber hne_top
  have hle := card_separated_toEmpiricalL2_le hpdim x henv hε
    (hC_fin.coe_toFinset.symm ▸ hC_sub) (hC_fin.coe_toFinset.symm ▸ hC_sep)
  have hcard : hC_fin.toFinset.card =
      (Metric.packingNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [← Set.encard_coe_eq_coe_finsetCard, hC_fin.coe_toFinset, hC_enc, ENat.natCast_toNat hne_top]
  exact hcard ▸ hle

/-- Finiteness of the empirical $L^2(\hat{P}_x)$ covering number under bounded pseudo-dimension. -/
theorem HasPseudoDimLe.coveringNumber_toEmpiricalL2_ne_top {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (x : κ → α)
    {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i)) {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≠ ⊤ :=
  ne_top_of_le_ne_top (hpdim.packingNumber_toEmpiricalL2_ne_top x henv hε)
    (Metric.coveringNumber_le_packingNumber _ _)

/-- **Van der Vaart–Wellner $n$-free $L^2(\hat{P}_x)$ covering bound** under bounded
pseudo-dimension (general $\max(1, \cdot)$ form for all $\varepsilon > 0$). -/
theorem HasPseudoDimLe.coveringNumber_toEmpiricalL2_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (x : κ → α)
    {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i)) {ε : ℝ} (hε : 0 < ε) :
    ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ) ≤
      max 1 (Real.exp 1 * ((d : ℝ) + 1) *
        (8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / ε ^ 2) ^ d) :=
  (Nat.cast_le.mpr (ENat.toNat_le_toNat (Metric.coveringNumber_le_packingNumber _ _)
    (hpdim.packingNumber_toEmpiricalL2_ne_top x henv hε))).trans
    (hpdim.packingNumber_toEmpiricalL2_le x henv hε)

/-- **Van der Vaart–Wellner $n$-free $L^2(\hat{P}_x)$ covering bound** when
$0 < \varepsilon \le 2 \|F\|_{L^2(\hat{P}_x)}$ (dropping the `max 1` floor). -/
theorem HasPseudoDimLe.coveringNumber_toEmpiricalL2_le_of_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (x : κ → α)
    {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i)) {ε : ℝ} (hε : 0 < ε)
    (hεF : ε ≤ 2 * empiricalL2Dist x F 0) :
    ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ) ≤
      Real.exp 1 * ((d : ℝ) + 1) *
        (8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / ε ^ 2) ^ d := by
  have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hratio_ge : (1 : ℝ) ≤ 8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / ε ^ 2 := by
    have hsq : ε ^ 2 ≤ 4 * empiricalL2Dist x F 0 ^ 2 :=
      (pow_le_pow_left₀ hε.le hεF 2).trans_eq (by ring)
    rw [one_le_div (sq_pos_of_pos hε)]; nlinarith [sq_nonneg (empiricalL2Dist x F 0)]
  have hge1 : 1 ≤ Real.exp 1 * ((d : ℝ) + 1) *
      (8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / ε ^ 2) ^ d := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hpow : (1 : ℝ) ≤ (8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / ε ^ 2) ^ d :=
      one_le_pow₀ hratio_ge
    nlinarith [mul_le_mul hexp_ge hd1 zero_le_one (by positivity)]
  exact (hpdim.coveringNumber_toEmpiricalL2_le x henv hε).trans_eq (max_eq_right hge1)

end VWCoveringBound

/-! ### 3. Global VC-Subgraph Maximal Inequality -/

section GlobalVCMaximal

private lemma sSup_eq_of_approx {α : Type*} {ℱ₀ ℱ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (q : (α → ℝ) → ℝ) (hbdd : BddAbove (q '' ℱ))
    (happrox : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      Tendsto (fun k ↦ q (u k)) atTop (𝓝 (q f))) :
    sSup (q '' ℱ) = sSup (q '' ℱ₀) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp [subset_empty_iff.mp hsub]
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := happrox f hf; ⟨u 0, hu 0⟩
  have hbdd₀ : BddAbove (q '' ℱ₀) := hbdd.mono (image_mono hsub)
  refine le_antisymm (csSup_le (hne.image q) ?_)
    (csSup_le_csSup hbdd (hne₀.image q) (image_mono hsub))
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, hlim⟩ := happrox f hf
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ le_csSup hbdd₀ (mem_image_of_mem q (hu k)))

private lemma integrable_of_abs_le_env {α : Type*} [MeasurableSpace α] {P : Measure α}
    {F g : α → ℝ} (hF : Integrable F P) (hg : Measurable g) (henv : ∀ z, |g z| ≤ F z) :
    Integrable g P :=
  hF.mono' hg.aestronglyMeasurable (ae_of_all P fun z ↦ by simpa [Real.norm_eq_abs] using henv z)

private lemma abs_emp_sub_int_le_env {α κ : Type*} [MeasurableSpace α] {P : Measure α}
    [Fintype κ] {F g : α → ℝ} (hF : Integrable F P)
    (hg : Measurable g) (henv : ∀ z, |g z| ≤ F z) (x : κ → α) :
    |empiricalExpectation x g - ∫ z, g z ∂P| ≤ empiricalExpectation x F + ∫ z, F z ∂P := by
  have hint := integrable_of_abs_le_env hF hg henv
  have h1 : |empiricalExpectation x g| ≤ empiricalExpectation x F := by
    rcases isEmpty_or_nonempty κ with hκ | hκ
    · simp
    · rw [empiricalExpectation_def, empiricalExpectation_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ henv (x i))) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h2 : |∫ z, g z ∂P| ≤ ∫ z, F z ∂P := (norm_integral_le_integral_norm g).trans
    (integral_mono hint.norm hF fun z ↦ by simpa [Real.norm_eq_abs] using henv z)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma abs_rademacher_avg_le_env {α κ : Type*} [Fintype κ] (x : κ → α)
    {F g : α → ℝ} (henv : ∀ i : κ, |g (x i)| ≤ F (x i)) (ε : κ → ℤˣ) :
    |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x i)| ≤
      empiricalExpectation x F := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  rw [empiricalExpectation_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, henv i]

private lemma absEmpiricalRademacherComplexity_le_empiricalExpectation {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty) (x : κ → α) {F : α → ℝ}
    (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i)) :
    absEmpiricalRademacherComplexity ℱ x ≤ empiricalExpectation x F := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  rw [absEmpiricalRademacherComplexity_def]
  refine (Finset.expect_le_expect fun ε (_ : ε ∈ Finset.univ) ↦ csSup_le (hne.image _) ?_).trans
    (by rw [Finset.expect_const Finset.univ_nonempty])
  rintro _ ⟨f, hf, rfl⟩; exact abs_rademacher_avg_le_env x (henv f hf) ε

/-- Two-sided empirical supremum discrepancy agrees on any pointwise-dense subclass under an
integrable envelope $F \in L^1(P)$. -/
theorem empiricalSupDiscrepancy_eq_of_pointwiseDense_of_integrable {α κ : Type*}
    [MeasurableSpace α] (P : Measure α) [Fintype κ]
    {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {F : α → ℝ} (hF : Integrable F P) (henv : ∀ f ∈ ℱ, ∀ z, |f z| ≤ F z)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (x : κ → α) :
    empiricalSupDiscrepancy P ℱ x = empiricalSupDiscrepancy P ℱ₀ x := by
  rw [empiricalSupDiscrepancy_def, empiricalSupDiscrepancy_def]
  refine sSup_eq_of_approx hsub _ ⟨empiricalExpectation x F + ∫ z, F z ∂P,
    fun _ ⟨g, hg, h⟩ ↦ h ▸ abs_emp_sub_int_le_env hF (hmeas g hg) (henv g hg) x⟩ fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  have hemp_lim : Tendsto (fun k ↦ empiricalExpectation x (u k)) atTop
      (𝓝 (empiricalExpectation x f)) := by
    simp_rw [empiricalExpectation_def]
    exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hlim (x i))
  have hint_lim : Tendsto (fun k ↦ ∫ z, u k z ∂P) atTop (𝓝 (∫ z, f z ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ F z)
      (fun k ↦ (hmeas _ (hsub (hu k))).aestronglyMeasurable) hF
      (fun k ↦ ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (henv _ (hsub (hu k)) z))
      (ae_of_all P hlim)
  exact ⟨u, hu, (hemp_lim.sub hint_lim).abs⟩

/-- Two-sided empirical Rademacher complexity agrees on any pointwise-dense subclass under a
sample envelope. -/
theorem absEmpiricalRademacherComplexity_eq_of_pointwiseDense_of_envelope {α κ : Type*}
    [Fintype κ] {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) (x : κ → α)
    {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i))
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    absEmpiricalRademacherComplexity ℱ x = absEmpiricalRademacherComplexity ℱ₀ x := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  simp_rw [absEmpiricalRademacherComplexity_def]
  refine Finset.expect_congr rfl fun ε _ ↦ sSup_eq_of_approx hsub _
    ⟨empiricalExpectation x F, fun _ ⟨g, hg, h⟩ ↦ h ▸ abs_rademacher_avg_le_env x (henv g hg) ε⟩
    fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  exact ⟨u, hu, (tendsto_const_nhds.mul
    (tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul (hlim (x i)))).abs⟩

/-- Two-sided population Rademacher complexity agrees on any pointwise-dense subclass under an
integrable envelope. -/
theorem absPopulationRademacherComplexity_eq_of_pointwiseDense_of_integrable {α : Type*}
    [MeasurableSpace α] (P : Measure α) (κ : Type*) [Fintype κ]
    {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ z, |f z| ≤ F z)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) :
    absPopulationRademacherComplexity κ P ℱ = absPopulationRademacherComplexity κ P ℱ₀ := by
  rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
  congr 1; ext x
  exact absEmpiricalRademacherComplexity_eq_of_pointwiseDense_of_envelope hsub x
    (fun f hf i ↦ henv f hf _) hdense

/-- **Gini–Vapnik–Chervonenkis two-sided symmetrization** for countable classes dominated by an
integrable envelope $F \in L^1(P)$. -/
theorem integral_empiricalSupDiscrepancy_le_two_mul_of_integrable {α κ : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ]
    {ℱ : Set (α → ℝ)} (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {F : α → ℝ} (hF : Integrable F P) (henv : ∀ f ∈ ℱ, ∀ z, |f z| ≤ F z) :
    ∫ x : κ → α, empiricalSupDiscrepancy P ℱ x ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 * absPopulationRademacherComplexity κ P ℱ := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  let Pn : Measure (κ → α) := Measure.pi (fun _ : κ ↦ P)
  obtain ⟨g, rfl⟩ := hcount.exists_eq_range hne
  have hempF_int : Integrable (fun x : κ → α ↦ empiricalExpectation x F) Pn :=
    integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hF
  have hrad_int : Integrable (fun x : κ → α ↦ absEmpiricalRademacherComplexity (range g) x) Pn :=
    Integrable.mono' hempF_int
      (measurable_absEmpiricalRademacherComplexity hcount hmeas).aestronglyMeasurable
      (ae_of_all Pn fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)]
        exact absEmpiricalRademacherComplexity_le_empiricalExpectation (range_nonempty g) x
          (fun f hf i ↦ henv f hf _))
  let S (m : ℕ) : Finset (α → ℝ) := (Finset.range (m + 1)).image g
  have hS_ne : ∀ m, (S m).Nonempty := fun _ ↦ Finset.Nonempty.image Finset.nonempty_range_add_one g
  have hS_sub : ∀ m, (S m : Set (α → ℝ)) ⊆ range g := fun _ _ hf ↦
    let ⟨k, _, hk⟩ := Finset.mem_image.mp hf; hk ▸ mem_range_self k
  have hmS (m) : ∀ f ∈ S m, Measurable f := fun f hf ↦ hmeas f (hS_sub m hf)
  have hstep : ∀ m : ℕ, ∫ x : κ → α, empiricalSupDiscrepancy P ↑(S m) x ∂Pn ≤
      2 * absPopulationRademacherComplexity κ P (range g) := fun m ↦ by
    have hrad_mono : absPopulationRademacherComplexity κ P ↑(S m) ≤
        absPopulationRademacherComplexity κ P (range g) := by
      rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def]
      refine integral_mono
        (Integrable.mono' hempF_int
          (measurable_absEmpiricalRademacherComplexity
            (S m).finite_toSet.countable (hmS m)).aestronglyMeasurable
          (ae_of_all Pn fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)]
            exact absEmpiricalRademacherComplexity_le_empiricalExpectation
              (Finset.coe_nonempty.mpr (hS_ne m)) x (fun f hf i ↦ henv f (hS_sub m hf) _)))
        hrad_int fun x ↦ ?_
      simp_rw [absEmpiricalRademacherComplexity_def]
      refine Finset.expect_le_expect fun ε _ ↦
        csSup_le_csSup ⟨empiricalExpectation x F, fun _ ⟨f, hf, h⟩ ↦
          h ▸ abs_rademacher_avg_le_env x (fun i ↦ henv f hf (x i)) ε⟩
          ((Finset.coe_nonempty.mpr (hS_ne m)).image _) (image_mono (hS_sub m))
    linarith [integral_empiricalSupDiscrepancy_finset_le (κ := κ) P (hS_ne m) (hmS m)
      fun f hf ↦ integrable_of_abs_le_env hF (hmS m f hf) (henv f (hS_sub m hf))]
  have htend : Tendsto (fun m : ℕ ↦ ∫ x : κ → α, empiricalSupDiscrepancy P ↑(S m) x ∂Pn) atTop
      (𝓝 (∫ x : κ → α, empiricalSupDiscrepancy P (range g) x ∂Pn)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ empiricalExpectation x F + ∫ z, F z ∂P)
      (fun m ↦ (measurable_empiricalSupDiscrepancy
        P (S m).finite_toSet.countable (hmS m)).aestronglyMeasurable)
      (hempF_int.add (integrable_const _))
      (fun m ↦ ae_of_all Pn fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (empiricalSupDiscrepancy_nonneg _ _ _),
          empiricalSupDiscrepancy_def]
        exact csSup_le ((Finset.coe_nonempty.mpr (hS_ne m)).image _) fun _ ⟨f, hf, hEq⟩ ↦
          hEq ▸ abs_emp_sub_int_le_env hF (hmS m f hf) (henv f (hS_sub m hf)) x)
      (ae_of_all Pn fun x ↦ ?_)
    have hsup_eq : (fun m : ℕ ↦ empiricalSupDiscrepancy P ↑(S m) x) = fun m ↦
        (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun k ↦
          |empiricalExpectation x (g k) - ∫ z, g k z ∂P| := funext fun m ↦ by
      rw [empiricalSupDiscrepancy_coe_finset_eq_sup' P (hS_ne m), Finset.sup'_image]; rfl
    rw [hsup_eq, empiricalSupDiscrepancy_def, ← range_comp]
    refine tendsto_atTop_isLUB (fun _ _ hmn ↦ Finset.sup'_mono _
      (Finset.range_mono (Nat.add_le_add_right hmn 1)) Finset.nonempty_range_add_one) ?_
    have hbd_rng : BddAbove (range fun k : ℕ ↦ |empiricalExpectation x (g k) - ∫ z, g k z ∂P|) :=
      ⟨empiricalExpectation x F + ∫ z, F z ∂P, fun _ ⟨k, h⟩ ↦
        h ▸ abs_emp_sub_int_le_env hF (hmeas _ (mem_range_self k)) (henv _ (mem_range_self k)) x⟩
    refine ⟨by rintro _ ⟨m, rfl⟩; exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦
        le_csSup hbd_rng ⟨k, rfl⟩,
      fun _ hb ↦ csSup_le (range_nonempty _) fun _ ⟨k, h⟩ ↦ h ▸
        (Finset.le_sup' (fun m ↦ |empiricalExpectation x (g m) - ∫ z, g m z ∂P|)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (hb ⟨k, rfl⟩)⟩
  exact le_of_tendsto htend (Eventually.of_forall hstep)

private lemma abs_rademacher_avg_le_empiricalL2Dist {α κ : Type*} [Fintype κ]
    (x : κ → α) (h : α → ℝ) (ε : κ → ℤˣ) :
    |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * h (x i)| ≤ empiricalL2Dist x h 0 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  let m : ℝ := empiricalExpectation x (fun a ↦ |h a|)
  have hm_le : m ≤ empiricalL2Dist x h 0 := by
    refine (sq_le_sq₀ (by dsimp [m, empiricalExpectation_def]; positivity)
      (empiricalL2Dist_nonneg _ _ _)).mp ?_
    rw [empiricalL2Dist_sq, empiricalExpectation_def]
    have hvar : 0 ≤ ∑ i : κ, (|h (x i)| - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : κ, (|h (x i)| - m) ^ 2 =
        (∑ i : κ, (h (x i)) ^ 2) - (Fintype.card κ : ℝ) * m ^ 2 := by
      simp_rw [sub_sq, sq_abs, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [show ∑ i : κ, |h (x i)| = (Fintype.card κ : ℝ) * m by
        dsimp [m, empiricalExpectation_def]; rw [mul_inv_cancel_left₀ hn_pos.ne']]; ring
    rw [hexp] at hvar; simp only [Pi.zero_apply, sub_zero]; rw [le_inv_mul_iff₀ hn_pos]; linarith
  exact (abs_rademacher_avg_le_env x (fun _ ↦ le_rfl) ε).trans hm_le

private lemma absDudleyEntropyIntegral_toEmpiricalL2_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (x : κ → α)
    {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i))
    {S : Finset (α → ℝ)} (hS_sub : (S : Set (α → ℝ)) ⊆ ℱ) :
    absDudleyEntropyIntegral (2 * empiricalL2Dist x F 0)
        (toEmpiricalL2 x '' (S : Set (α → ℝ))) ≤
      20 * √((d : ℝ) + 1) * empiricalL2Dist x F 0 := by
  let R : ℝ := empiricalL2Dist x F 0
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hemp : (toEmpiricalL2 x '' ((∅ : Finset (α → ℝ)) : Set (α → ℝ))) = ∅ := by simp
    rw [hemp, absDudleyEntropyIntegral_def]
    simp only [Metric.coveringNumber_empty, ENat.toNat_zero, CharP.cast_eq_zero, mul_zero,
      log_zero, sqrt_zero, integral_zero]
    exact mul_nonneg (by positivity) (empiricalL2Dist_nonneg x F 0)
  rcases eq_or_lt_of_le (empiricalL2Dist_nonneg x F 0) with hR0 | hR_pos
  · rw [show empiricalL2Dist x F 0 = 0 from hR0.symm, mul_zero,
      absDudleyEntropyIntegral_of_nonpos le_rfl]; norm_num
  let D : ℝ := 2 * R
  have hD_pos : 0 < D := by positivity
  let A : Set (EmpiricalL2 x) := toEmpiricalL2 x '' (S : Set (α → ℝ))
  have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  let g : ℝ → ℝ := fun ε ↦ √((d : ℝ) + 1) * (6 + 2 * (ε / D) ^ (-1 / 2 : ℝ))
  have hint_lhs : IntervalIntegrable
      (fun ε ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))))
      volume 0 D :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hD_pos.le).mpr
      (integrableOn_absDudleyEntropyIntegrand_of_finite (S.finite_toSet.image _) D)
  have hint_rpow : IntervalIntegrable (fun ε : ℝ ↦ ε ^ (-1 / 2 : ℝ)) volume 0 D :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_comp : IntervalIntegrable (fun ε : ℝ ↦ (ε / D) ^ (-1 / 2 : ℝ)) volume 0 D := by
    refine (hint_rpow.const_mul (D ^ (1 / 2 : ℝ))).congr ?_
    intro ε hε; dsimp only
    rw [Set.uIoc_of_le hD_pos.le] at hε
    rw [Real.div_rpow hε.1.le hD_pos.le, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg hD_pos.le, div_inv_eq_mul, mul_comm]
  have hint_rhs : IntervalIntegrable g volume 0 D :=
    ((intervalIntegrable_const (c := (6 : ℝ))).add (hint_comp.const_mul 2)).const_mul _
  have hpt : ∀ ε ∈ Set.Ioo 0 D,
      √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))) ≤ g ε := by
    intro ε hε
    let u : ℝ := ε / D
    have hu_pos : 0 < u := div_pos hε.1 hD_pos
    have hu_le1 : u ≤ 1 := (div_le_one hD_pos).mpr hε.2.le
    have hε2_pos : 0 < ε / 2 := half_pos hε.1
    have htop := hpdim.coveringNumber_toEmpiricalL2_ne_top x henv hε2_pos
    have hcov_sub : Metric.coveringNumber (Real.toNNReal ε) A ≤
        Metric.coveringNumber (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' ℱ) := by
      have hr : Real.toNNReal ε = 2 * Real.toNNReal (ε / 2) := by
        ext; push_cast; rw [Real.coe_toNNReal ε hε.1.le, Real.coe_toNNReal (ε / 2) hε2_pos.le]; ring
      rw [hr]
      refine (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ A).trans
        (le_trans ?_ (Metric.externalCoveringNumber_le_coveringNumber _ _))
      unfold Metric.externalCoveringNumber
      exact iInf₂_mono' fun C hC ↦ ⟨C, fun a ha ↦ hC ((image_mono hS_sub) ha), le_rfl⟩
    have hvw := (Nat.cast_le.mpr (ENat.toNat_le_toNat hcov_sub htop)).trans
      (hpdim.coveringNumber_toEmpiricalL2_le_of_le x henv hε2_pos
        (by change ε / 2 ≤ 2 * R; linarith [hε.2]))
    have hratio_eq : 8 * Real.exp 1 * empiricalL2Dist x F 0 ^ 2 / (ε / 2) ^ 2 =
        8 * Real.exp 1 / u ^ 2 := by
      have hε_eq : ε = 2 * R * u := by dsimp [u, D]; rw [mul_div_cancel₀ _ hD_pos.ne']
      change 8 * Real.exp 1 * R ^ 2 / (ε / 2) ^ 2 = 8 * Real.exp 1 / u ^ 2
      rw [hε_eq]; field_simp [hR_pos.ne', hu_pos.ne']; exact div_self hR_pos.ne'
    rw [hratio_eq] at hvw
    have h2N_pos : 0 < 2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ) := by
      have hAne : A.Nonempty := (Finset.coe_nonempty.mpr hSne).image _
      have hpos_cov : 0 < Metric.coveringNumber (Real.toNNReal ε) A :=
        Metric.coveringNumber_pos_iff.mpr hAne
      have hnat_pos : 0 < (Metric.coveringNumber (Real.toNNReal ε) A).toNat :=
        Nat.pos_of_ne_zero fun h0 ↦ hpos_cov.ne'
          ((ENat.natCast_toNat (ne_top_of_le_ne_top htop hcov_sub)).symm.trans (by simp [h0]))
      positivity
    have hlog1 : Real.log (2 * Real.exp 1 * ((d : ℝ) + 1)) ≤ 6 * ((d : ℝ) + 1) := by
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
      exact (Real.log_le_log (by positivity) (by nlinarith : 2 * Real.exp 1 * ((d : ℝ) + 1) ≤
        6 * ((d : ℝ) + 1))).trans ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have hlog2 : Real.log (8 * Real.exp 1 / u ^ 2) ≤ 24 + 2 * Real.log (1 / u) := by
      rw [show 8 * Real.exp 1 / u ^ 2 = (8 * Real.exp 1) * (1 / u) ^ 2 by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h2 : Real.log (8 * Real.exp 1) ≤ 24 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      push_cast; linarith
    have hlog2_nn : 0 ≤ Real.log (8 * Real.exp 1 / u ^ 2) :=
      Real.log_nonneg (by
        have : 1 ≤ 8 * Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
        have : 1 ≤ (1 / u) ^ 2 := one_le_pow₀ ((one_le_div hu_pos).mpr hu_le1)
        nlinarith [show 8 * Real.exp 1 / u ^ 2 = (8 * Real.exp 1) * (1 / u) ^ 2 by ring])
    have hlog_tot : Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)) ≤
        ((d : ℝ) + 1) * (30 + 2 * Real.log (1 / u)) := by
      calc Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ))
          ≤ Real.log ((2 * Real.exp 1 * ((d : ℝ) + 1)) * (8 * Real.exp 1 / u ^ 2) ^ d) :=
            Real.log_le_log h2N_pos (by linarith)
        _ = Real.log (2 * Real.exp 1 * ((d : ℝ) + 1)) +
              (d : ℝ) * Real.log (8 * Real.exp 1 / u ^ 2) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        _ ≤ 6 * ((d : ℝ) + 1) + ((d : ℝ) + 1) * (24 + 2 * Real.log (1 / u)) := by
            have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
            nlinarith
        _ = ((d : ℝ) + 1) * (30 + 2 * Real.log (1 / u)) := by ring
    have hlog_nn : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((one_le_div hu_pos).mpr hu_le1)
    have hsqrt_sum : √(30 + 2 * Real.log (1 / u)) ≤ 6 + 2 * √(Real.log (1 / u)) := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [Real.sq_sqrt hlog_nn, Real.sqrt_nonneg (Real.log (1 / u)),
        sq_nonneg (√(Real.log (1 / u)) - 1)]
    have hlog_rpow : √(Real.log (1 / u)) ≤ u ^ (-1 / 2 : ℝ) := by
      have hlg : Real.log (1 / u) ≤ 1 / u :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      calc √(Real.log (1 / u)) ≤ √(1 / u) := Real.sqrt_le_sqrt hlg
        _ = (1 / u) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = u ^ (-1 / 2 : ℝ) := by
            rw [one_div, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]; norm_num
    calc √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) A).toNat : ℝ)))
        ≤ √(((d : ℝ) + 1) * (30 + 2 * Real.log (1 / u))) := Real.sqrt_le_sqrt hlog_tot
      _ = √((d : ℝ) + 1) * √(30 + 2 * Real.log (1 / u)) := Real.sqrt_mul (by positivity) _
      _ ≤ √((d : ℝ) + 1) * (6 + 2 * √(Real.log (1 / u))) :=
          mul_le_mul_of_nonneg_left hsqrt_sum (Real.sqrt_nonneg _)
      _ ≤ √((d : ℝ) + 1) * (6 + 2 * u ^ (-1 / 2 : ℝ)) := by gcongr
  have hint_g : ∫ ε in (0 : ℝ)..D, g ε = 20 * √((d : ℝ) + 1) * R := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hint_comp.const_mul 2),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
    have hch : ∫ ε in (0 : ℝ)..D, (ε / D) ^ (-1 / 2 : ℝ) = D * 2 := by
      have hc := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := D)
        (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) hD_pos.ne'
      rw [zero_div, div_self hD_pos.ne',
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))] at hc
      norm_num at hc; linarith
    rw [hch]; dsimp [D]; ring
  rw [absDudleyEntropyIntegral_eq_intervalIntegral hD_pos.le]
  exact (intervalIntegral.integral_mono_on_of_le_Ioo hD_pos.le hint_lhs hint_rhs hpt).trans_eq
    hint_g

/-- **Global empirical VC-subgraph maximal inequality**: for any zero-containing class
$\mathcal{F}$ with `HasPseudoDimLe ℱ d` and sample envelope $F$, the two-sided empirical
Rademacher complexity satisfies
$\widehat{\mathfrak{R}}_x^{\mathrm{abs}}(\mathcal{F}) \le
240 \sqrt{(d + 1) / |\kappa|} \, \|F\|_{L^2(\hat{P}_x)}$ without any separability assumption. -/
theorem HasPseudoDimLe.absEmpiricalRademacherComplexity_le {α κ : Type*} [Fintype κ] [Nonempty κ]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (h0 : (0 : α → ℝ) ∈ ℱ)
    (x : κ → α) {F : α → ℝ} (henv : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ F (x i)) :
    absEmpiricalRademacherComplexity ℱ x ≤
      240 * √(((d : ℝ) + 1) / (Fintype.card κ : ℝ)) * empiricalL2Dist x F 0 := by
  classical
  let R : ℝ := empiricalL2Dist x F 0
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le (empiricalL2Dist_nonneg x F 0) with hR0 | hR_pos
  · have hrad0 : absEmpiricalRademacherComplexity ℱ x = 0 := by
      refine le_antisymm ?_ (absEmpiricalRademacherComplexity_nonneg ℱ x)
      rw [absEmpiricalRademacherComplexity_def]
      refine (Finset.expect_le_expect fun ε _ ↦
        csSup_le (Set.Nonempty.image _ (⟨0, h0⟩ : Set.Nonempty ℱ)) ?_).trans
        (by rw [Finset.expect_const Finset.univ_nonempty])
      rintro _ ⟨f, hf, rfl⟩
      exact (abs_rademacher_avg_le_empiricalL2Dist x f ε).trans
        ((empiricalL2Dist_le_of_env x (henv f hf)).trans_eq hR0.symm)
    rw [hrad0]; positivity
  let S_set : Set (EmpiricalL2 x) := toEmpiricalL2 x '' ℱ
  have hcov_fin : ∀ m : ℕ, Metric.coveringNumber (Real.toNNReal (1 / ((m : ℝ) + 1))) S_set ≠ ⊤ :=
    fun m ↦ hpdim.coveringNumber_toEmpiricalL2_ne_top x henv (by positivity)
  let C_net : ℕ → Finset (EmpiricalL2 x) := fun m ↦
    (Metric.finite_minimalCover (ε := Real.toNNReal (1 / ((m : ℝ) + 1))) (A := S_set)).toFinset
  have hC_coe : ∀ m : ℕ, (C_net m : Set (EmpiricalL2 x)) =
      Metric.minimalCover (Real.toNNReal (1 / ((m : ℝ) + 1))) S_set :=
    fun _ ↦ Set.Finite.coe_toFinset _
  choose rep hrep_mem hrep_eq using fun (m : ℕ) (u : C_net m) ↦
    (Metric.minimalCover_subset (by rw [← hC_coe m]; exact u.2) :
      ∃ f ∈ ℱ, toEmpiricalL2 x f = u.1)
  let S : ℕ → Finset (α → ℝ) := fun m ↦
    (Finset.range (m + 1)).biUnion fun k ↦ insert 0 ((C_net k).attach.image (rep k))
  have hS0 : ∀ m, (0 : α → ℝ) ∈ S m := fun m ↦
    Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), Finset.mem_insert_self _ _⟩
  have hS_sub : ∀ m, (S m : Set (α → ℝ)) ⊆ ℱ := by
    intro m f hf
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hf)
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact h0
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hk'; exact hrep_mem k u
  have hS_mono : Monotone S := fun _ _ hmn ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hfin_bound : ∀ m : ℕ, absEmpiricalRademacherComplexity (S m : Set (α → ℝ)) x ≤
      240 * √(((d : ℝ) + 1) / (Fintype.card κ : ℝ)) * R := fun m ↦ by
    refine ((absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral x (hS0 m)
      (by positivity : 0 ≤ 2 * R) fun f hf g hg ↦
        empiricalL2Dist_le_two_mul_of_env x (henv f (hS_sub m hf)) (henv g (hS_sub m hg))).trans
      (mul_le_mul_of_nonneg_left
        (absDudleyEntropyIntegral_toEmpiricalL2_le hpdim x henv (hS_sub m))
        (by positivity))).trans_eq ?_
    rw [Real.sqrt_div (by positivity), div_eq_mul_inv]; ring
  let rad : (κ → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε f ↦ |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|
  have hrad_le_R : ∀ f ∈ ℱ, ∀ ε : κ → ℤˣ, rad ε f ≤ R := fun f hf ε ↦
    (abs_rademacher_avg_le_empiricalL2Dist x f ε).trans (empiricalL2Dist_le_of_env x (henv f hf))
  have hrad_bdd : ∀ ε : κ → ℤˣ, BddAbove (rad ε '' ℱ) := fun ε ↦
    ⟨R, by rintro _ ⟨f, hf, rfl⟩; exact hrad_le_R f hf ε⟩
  have hbdd_sup : ∀ ε : κ → ℤˣ, BddAbove (range fun m : ℕ ↦ sSup (rad ε '' (S m : Set (α → ℝ)))) :=
    fun ε ↦ ⟨R, by
      rintro _ ⟨m, rfl⟩
      exact csSup_le ((Finset.coe_nonempty.mpr ⟨0, hS0 m⟩).image _)
        fun _ ⟨f, hf, h⟩ ↦ h ▸ hrad_le_R f (hS_sub m hf) ε⟩
  have happrox : ∀ ε : κ → ℤˣ, sSup (rad ε '' ℱ) ≤
      ⨆ m : ℕ, sSup (rad ε '' (S m : Set (α → ℝ))) := by
    intro ε
    refine csSup_le (Set.Nonempty.image _ (⟨0, h0⟩ : Set.Nonempty ℱ)) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hstep_m : ∀ m : ℕ, rad ε f ≤
        (⨆ k : ℕ, sSup (rad ε '' (S k : Set (α → ℝ)))) + 1 / ((m : ℝ) + 1) := fun m ↦ by
      obtain ⟨u, hu_cov, hdist_u⟩ :=
        Metric.isCover_minimalCover (hcov_fin m) (mem_image_of_mem _ hf)
      have hu_mem : u ∈ C_net m := by rw [← hC_coe m] at hu_cov; exact Finset.mem_coe.mp hu_cov
      let gm : α → ℝ := rep m ⟨u, hu_mem⟩
      have hgm_mem : gm ∈ S m :=
        Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m),
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨u, hu_mem⟩, Finset.mem_attach _ _, rfl⟩)⟩
      have hdist_gm : empiricalL2Dist x f gm ≤ 1 / ((m : ℝ) + 1) := by
        change edist (toEmpiricalL2 x f) ((⟨u, hu_mem⟩ : ↥(C_net m)) : EmpiricalL2 x) ≤ _ at hdist_u
        rw [edist_dist, ← hrep_eq m ⟨u, hu_mem⟩, dist_toEmpiricalL2,
          ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)] at hdist_u
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdist_u
      have hdiff_rad : rad ε f ≤ rad ε gm + empiricalL2Dist x f gm := by
        have hlin : ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i) =
            ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * gm (x i) +
            ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * (f (x i) - gm (x i)) := by
          rw [← mul_add, ← Finset.sum_add_distrib]; congr 2; ext i; ring
        calc rad ε f ≤ rad ε gm + rad ε (fun a ↦ f a - gm a) := by
              dsimp [rad]; rw [hlin]; exact abs_add_le _ _
          _ ≤ rad ε gm + empiricalL2Dist x f gm :=
              add_le_add le_rfl
                ((abs_rademacher_avg_le_empiricalL2Dist x (fun a ↦ f a - gm a) ε).trans_eq
                  (by simp [empiricalL2Dist_def, empiricalExpectation_def]))
      have hgm_le : rad ε gm ≤ ⨆ k : ℕ, sSup (rad ε '' (S k : Set (α → ℝ))) :=
        (le_csSup (hrad_bdd ε |>.mono (image_mono (hS_sub m))) (mem_image_of_mem _ hgm_mem)).trans
          (le_ciSup (hbdd_sup ε) m)
      linarith
    have ht0 : Tendsto (fun m : ℕ ↦
        (⨆ k : ℕ, sSup (rad ε '' (S k : Set (α → ℝ)))) + 1 / ((m : ℝ) + 1)) atTop
        (𝓝 ((⨆ k : ℕ, sSup (rad ε '' (S k : Set (α → ℝ)))) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at ht0; exact ge_of_tendsto ht0 (Eventually.of_forall hstep_m)
  rw [absEmpiricalRademacherComplexity_def]
  refine (Finset.expect_le_expect fun ε _ ↦ happrox ε).trans ?_
  have hlim_exp : Tendsto (fun m : ℕ ↦
      𝔼 ε : κ → ℤˣ, sSup (rad ε '' (S m : Set (α → ℝ)))) atTop
      (𝓝 (𝔼 ε : κ → ℤˣ, ⨆ m : ℕ, sSup (rad ε '' (S m : Set (α → ℝ))))) := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    refine (tendsto_finsetSum Finset.univ fun ε _ ↦ tendsto_atTop_ciSup
      (fun _ _ hmn ↦ csSup_le_csSup (hrad_bdd ε |>.mono (image_mono (hS_sub _)))
        ((Finset.coe_nonempty.mpr (⟨0, hS0 _⟩ : (S _).Nonempty)).image _)
        (image_mono (Finset.coe_subset.mpr (hS_mono hmn)))) (hbdd_sup ε)).div_const _
  exact le_of_tendsto hlim_exp (Eventually.of_forall hfin_bound)

/-- **Global population VC-subgraph maximal inequality**: for a zero-containing pointwise-separable
class $\mathcal{F}$ of measurable functions with `HasPseudoDimLe ℱ d` and square-integrable
envelope $F \in L^2(P)$,
$\mathbb{E}\|\hat{P}_X - P\|_{\mathcal{F}} \le 480 \sqrt{(d + 1) / n} \, \|F\|_{L^2(P)}$. -/
theorem HasPseudoDimLe.integral_empiricalSupDiscrepancy_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ℱ : Set (α → ℝ)}
    {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (h0 : (0 : α → ℝ) ∈ ℱ)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {F : α → ℝ} (hF : MemLp F 2 P) (henv : ∀ f ∈ ℱ, ∀ z, |f z| ≤ F z) :
    ∫ x : Fin n → α, empiricalSupDiscrepancy P ℱ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      480 * √(((d : ℝ) + 1) / (n : ℝ)) * (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Pn : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ P)
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hF_int : Integrable F P := hF.integrable one_le_two
  have hF2_int : Integrable (fun z ↦ (F z) ^ 2) P := hF.integrable_sq
  simp_rw [empiricalSupDiscrepancy_eq_of_pointwiseDense_of_integrable P hsub hmeas hF_int henv hlim]
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_integrable (κ := Fin n) P hcnt
    (fun f hf ↦ hmeas f (hsub hf)) hF_int (fun f hf ↦ henv f (hsub hf))
  rw [(absPopulationRademacherComplexity_eq_of_pointwiseDense_of_integrable P (Fin n)
    hsub henv hlim).symm, absPopulationRademacherComplexity_def] at hsym
  let R_fn : (Fin n → α) → ℝ := fun x ↦ empiricalL2Dist x F 0
  have hR2_eq : (fun x : Fin n → α ↦ R_fn x ^ 2) =
      fun x ↦ empiricalExpectation x (fun z ↦ (F z) ^ 2) := funext fun x ↦ by
    rw [empiricalL2Dist_sq]; congr 1; ext z; simp
  have hR2_int : Integrable (fun x : Fin n → α ↦ R_fn x ^ 2) Pn := by
    rw [hR2_eq]; exact integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq) hF2_int
  have hR_int : Integrable R_fn Pn :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add hR2_int)
      (by rw [show R_fn = fun x ↦ √(R_fn x ^ 2) from
            funext fun x ↦ (Real.sqrt_sq (empiricalL2Dist_nonneg x F 0)).symm]
          exact continuous_sqrt.comp_aestronglyMeasurable hR2_int.aestronglyMeasurable)
      (ae_of_all Pn fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (empiricalL2Dist_nonneg _ _ _)]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (R_fn x - 1)])
  have hrad_int : Integrable (fun x : Fin n → α ↦ absEmpiricalRademacherComplexity ℱ x) Pn :=
    Integrable.mono' (hR_int.const_mul (240 * √(((d : ℝ) + 1) / (n : ℝ))))
      ((measurable_absEmpiricalRademacherComplexity hcnt
        (fun f hf ↦ hmeas f (hsub hf))).aestronglyMeasurable.congr
          (ae_of_all Pn fun x ↦ (absEmpiricalRademacherComplexity_eq_of_pointwiseDense_of_envelope
            hsub x (fun f hf i ↦ henv f hf _) hlim).symm))
      (ae_of_all Pn fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (absEmpiricalRademacherComplexity_nonneg _ _)]
        simpa only [Fintype.card_fin] using hpdim.absEmpiricalRademacherComplexity_le h0 x
          (fun f hf i ↦ henv f hf _))
  have hrad_bound : ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℱ x ∂Pn ≤
      240 * √(((d : ℝ) + 1) / (n : ℝ)) * ∫ x : Fin n → α, R_fn x ∂Pn := by
    rw [← integral_const_mul]; refine integral_mono hrad_int (hR_int.const_mul _) fun x ↦ ?_
    simpa only [Fintype.card_fin] using hpdim.absEmpiricalRademacherComplexity_le h0 x
      (fun f hf i ↦ henv f hf _)
  have hjensen : ∫ x : Fin n → α, R_fn x ∂Pn ≤ (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
    let m : ℝ := ∫ x : Fin n → α, R_fn x ∂Pn
    have hm_nn : 0 ≤ m := integral_nonneg fun x ↦ empiricalL2Dist_nonneg x F 0
    have hvar_nn : 0 ≤ ∫ x : Fin n → α, (R_fn x - m) ^ 2 ∂Pn := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x : Fin n → α ↦ (R_fn x - m) ^ 2) =
        fun x ↦ (R_fn x ^ 2 - 2 * m * R_fn x) + m ^ 2 := funext fun x ↦ by ring
    rw [hexp, integral_add (f := fun x ↦ R_fn x ^ 2 - 2 * m * R_fn x) (g := fun _ ↦ m ^ 2)
        (hR2_int.sub (hR_int.const_mul (2 * m))) (integrable_const (m ^ 2)),
      integral_sub (f := fun x ↦ R_fn x ^ 2) (g := fun x ↦ 2 * m * R_fn x)
        hR2_int (hR_int.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hvar_nn
    change (∫ x, R_fn x ^ 2 ∂Pn) - 2 * m * m + m ^ 2 ≥ 0 at hvar_nn
    have hR2_int_eq : ∫ x : Fin n → α, R_fn x ^ 2 ∂Pn = ∫ z, (F z) ^ 2 ∂P := by
      rw [hR2_eq, integral_empiricalExpectation_pi hF2_int]
    rw [← Real.sqrt_eq_rpow]; refine (sq_le_sq₀ hm_nn (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← hR2_int_eq]; linarith
  calc ∫ x : Fin n → α, empiricalSupDiscrepancy P ℱ₀ x ∂Pn
      ≤ 2 * ∫ x : Fin n → α, absEmpiricalRademacherComplexity ℱ x ∂Pn := hsym
    _ ≤ 2 * (240 * √(((d : ℝ) + 1) / (n : ℝ)) * ∫ x : Fin n → α, R_fn x ∂Pn) :=
        mul_le_mul_of_nonneg_left hrad_bound zero_le_two
    _ ≤ 2 * (240 * √(((d : ℝ) + 1) / (n : ℝ)) * (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjensen (by positivity)) zero_le_two
    _ = 480 * √(((d : ℝ) + 1) / (n : ℝ)) * (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by ring

/-- Countable-class specialization of `HasPseudoDimLe.integral_empiricalSupDiscrepancy_le`. -/
theorem HasPseudoDimLe.integral_empiricalSupDiscrepancy_le_of_countable {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (h0 : (0 : α → ℝ) ∈ ℱ)
    (hcount : ℱ.Countable) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {F : α → ℝ} (hF : MemLp F 2 P) (henv : ∀ f ∈ ℱ, ∀ z, |f z| ≤ F z) :
    ∫ x : Fin n → α, empiricalSupDiscrepancy P ℱ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      480 * √(((d : ℝ) + 1) / (n : ℝ)) * (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ) :=
  hpdim.integral_empiricalSupDiscrepancy_le P hn h0
    (HasCountablePointwiseDense.of_countable hcount) hmeas hF henv

/-- Positive-dimension ($d \ge 1$) global VC-subgraph maximal inequality replacing $d + 1$ with
$d$ up to $\sqrt{2}$. -/
theorem HasPseudoDimLe.integral_empiricalSupDiscrepancy_le_of_pos_dim {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hd : 1 ≤ d) (hpdim : HasPseudoDimLe ℱ d)
    (h0 : (0 : α → ℝ) ∈ ℱ) (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {F : α → ℝ} (hF : MemLp F 2 P)
    (henv : ∀ f ∈ ℱ, ∀ z, |f z| ≤ F z) :
    ∫ x : Fin n → α, empiricalSupDiscrepancy P ℱ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      480 * √2 * √((d : ℝ) / (n : ℝ)) * (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have hd1 : ((d : ℝ) + 1) / (n : ℝ) ≤ 2 * ((d : ℝ) / (n : ℝ)) := by
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    rw [show 2 * ((d : ℝ) / (n : ℝ)) = (2 * (d : ℝ)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  have hsqrt : √(((d : ℝ) + 1) / (n : ℝ)) ≤ √2 * √((d : ℝ) / (n : ℝ)) :=
    (Real.sqrt_le_sqrt hd1).trans_eq (Real.sqrt_mul zero_le_two _)
  refine (hpdim.integral_empiricalSupDiscrepancy_le P hn h0 hsep hmeas hF henv).trans ?_
  calc 480 * √(((d : ℝ) + 1) / (n : ℝ)) * (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ)
      ≤ 480 * (√2 * √((d : ℝ) / (n : ℝ))) * (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
    _ = 480 * √2 * √((d : ℝ) / (n : ℝ)) * (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ) := by ring

/-- Uniformly bounded specialization of `HasPseudoDimLe.integral_empiricalSupDiscrepancy_le` for
$|f(z)| \le M$ ($M \ge 0$). -/
theorem HasPseudoDimLe.integral_empiricalSupDiscrepancy_le_of_bdd {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) (h0 : (0 : α → ℝ) ∈ ℱ)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ M) :
    ∫ x : Fin n → α, empiricalSupDiscrepancy P ℱ x ∂Measure.pi (fun _ : Fin n ↦ P) ≤
      480 * √(((d : ℝ) + 1) / (n : ℝ)) * M := by
  have hint : (∫ _ : α, M ^ 2 ∂P) ^ (1 / 2 : ℝ) = M := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq hM]
  simpa only [hint] using hpdim.integral_empiricalSupDiscrepancy_le P hn h0 hsep hmeas
    (memLp_const M) hbdd

end GlobalVCMaximal

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Bounded affine functions $z \mapsto a z + b$ on $\mathbb{R}$ with $a, b \in [-1, 1]$. -/
def boundedAffineUnit : Set (ℝ → ℝ) :=
  { f : ℝ → ℝ | ∃ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 ∧ b ∈ Icc (-1 : ℝ) 1 ∧ f = fun z ↦ a * z + b }

lemma boundedAffineUnit_def :
    boundedAffineUnit =
      { f : ℝ → ℝ | ∃ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 ∧ b ∈ Icc (-1 : ℝ) 1 ∧ f = fun z ↦ a * z + b } :=
  rfl

@[simp] theorem mem_boundedAffineUnit_iff {f : ℝ → ℝ} :
    f ∈ boundedAffineUnit ↔
      ∃ a b : ℝ, a ∈ Icc (-1 : ℝ) 1 ∧ b ∈ Icc (-1 : ℝ) 1 ∧ f = fun z ↦ a * z + b := Iff.rfl

/-- `[Nontrivial]` non-vacuity witness on $(\mathbb{R}, \mu_{\mathrm{rad}})$ for
`boundedAffineUnit`: finite $L^2(\hat{P}_x)$ covering number bound and global VC-subgraph
maximal inequality with envelope $F(z) = |z| + 1$ ($\|F\|_{L^2(P)} = 2$). -/
theorem exists_vcSubgraph_covering_and_maximal_witness :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      HasPseudoDimLe boundedAffineUnit 2 ∧ (0 : ℝ → ℝ) ∈ boundedAffineUnit ∧
      HasCountablePointwiseDense boundedAffineUnit ∧
      (∀ (n : ℕ) (_hn : 0 < n),
        ∫ x : Fin n → ℝ, empiricalSupDiscrepancy TauCeti.Probability.rademacherMeasure
          boundedAffineUnit x ∂Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
        480 * √((3 : ℝ) / (n : ℝ)) * 2) := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let F : ℝ → ℝ := fun z ↦ |z| + 1
  have h0 : (0 : ℝ → ℝ) ∈ boundedAffineUnit :=
    ⟨0, 0, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by ext z; simp⟩
  have hp2 : HasPseudoDimLe boundedAffineUnit 2 :=
    hasPseudoDimLe_affineRealClass_two.mono_left <| by rintro _ ⟨a, b, _, _, rfl⟩; exact ⟨a, b, rfl⟩
  have hsep : HasCountablePointwiseDense boundedAffineUnit := by
    have heq : (fun p : ℝ × ℝ ↦ fun z ↦ p.1 * z + p.2) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
        boundedAffineUnit := by
      ext f; simp only [mem_image, mem_prod, mem_boundedAffineUnit_iff]
      exact ⟨by rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, b, ha, hb, rfl⟩,
        by rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩⟩
    rw [← heq]
    exact hasCountablePointwiseDense_image_of_continuous _ _ fun _ ↦
      (continuous_fst.mul continuous_const).add continuous_snd
  have henv : ∀ f ∈ boundedAffineUnit, ∀ z : ℝ, |f z| ≤ F z := by
    rintro _ ⟨a, b, ha, hb, rfl⟩ z
    calc |a * z + b| ≤ |a| * |z| + |b| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ 1 * |z| + 1 := add_le_add
          (mul_le_mul_of_nonneg_right (abs_le.mpr ha) (abs_nonneg z)) (abs_le.mpr hb)
      _ = F z := by dsimp [F]; ring
  have hF_memLp : MemLp F 2 P :=
    MemLp.of_bound (continuous_abs.measurable.add measurable_const).aestronglyMeasurable 2 <| by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := P) (ε := id) Measure.map_id] with z hz
      rcases hz with rfl | rfl <;> norm_num [F]
  have hF2_int : (∫ z, (F z) ^ 2 ∂P) ^ (1 / 2 : ℝ) = 2 := by
    have h1 : ∫ z, (F z) ^ 2 ∂P = 4 := by
      rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num [F]
    rw [h1, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine ⟨inferInstance, inferInstance, hp2, h0, hsep, fun n hn ↦ ?_⟩
  have hmax := hp2.integral_empiricalSupDiscrepancy_le P hn h0 hsep
    (by rintro _ ⟨a, b, _, _, rfl⟩; exact (measurable_const.mul measurable_id).add measurable_const)
    hF_memLp henv
  dsimp [P] at hmax; rw [hF2_int] at hmax; norm_num at hmax ⊢; exact hmax

/-- `[Nontrivial]` dimension-separation and sharpness witness on $\mathbb{R}$:
- `constRealClass` has `HasPseudoDimLe _ 1` and fails `HasPseudoDimLe _ 0`;
- singleton indicators $\{1_{\{a\}} : a \in \mathbb{R}\}$ have `HasPseudoDimLe _ 1`;
- finite-subset indicators $\{1_S : S \subseteq \mathbb{R}\text{ finite}\}$ fail
  `HasPseudoDimLe _ d` for every $d \in \mathbb{N}$. -/
theorem exists_vcSubgraph_posDim_and_sharpness_witness :
    HasPseudoDimLe constRealClass 1 ∧ ¬ HasPseudoDimLe constRealClass 0 ∧
      HasPseudoDimLe { f : ℝ → ℝ | ∃ a : ℝ, f = ({a} : Set ℝ).indicator 1 } 1 ∧
      ∀ d : ℕ, ¬ HasPseudoDimLe { f : ℝ → ℝ | ∃ S : Finset ℝ, f = (S : Set ℝ).indicator 1 } d := by
  refine ⟨hasPseudoDimLe_constRealClass_one, not_hasPseudoDimLe_constRealClass_zero, ?_, ?_⟩
  · rw [hasPseudoDimLe_iff]
    intro x y hshat
    by_cases hx01 : x 0 = x 1
    · rcases le_total (y 0) (y 1) with hy | hy
      · obtain ⟨f, _, h⟩ := hshat (fun i ↦ decide (i = 1))
        have h1 : y 1 < f (x 1) := (h 1).mpr (by simp)
        have h0 : f (x 0) ≤ y 0 := not_lt.mp fun hlt ↦ by have := (h 0).mp hlt; simp at this
        rw [hx01] at h0; linarith
      · obtain ⟨f, _, h⟩ := hshat (fun i ↦ decide (i = 0))
        have h0 : y 0 < f (x 0) := (h 0).mpr (by simp)
        have h1 : f (x 1) ≤ y 1 := not_lt.mp fun hlt ↦ by have := (h 1).mp hlt; simp at this
        rw [← hx01] at h1; linarith
    · obtain ⟨_, ⟨a0, rfl⟩, h0⟩ := hshat (fun _ ↦ true)
      obtain ⟨_, ⟨a2, rfl⟩, h2⟩ := hshat (fun _ ↦ false)
      have hneg : y 0 < 0 ∨ y 1 < 0 := by
        by_cases hxa : x 0 = a0
        · right
          have hz : ({a0} : Set ℝ).indicator (1 : ℝ → ℝ) (x 1) = 0 := by
            simp [show x 1 ≠ a0 by rw [← hxa]; exact Ne.symm hx01]
          simpa [hz] using (h0 1).mpr rfl
        · left
          have hz : ({a0} : Set ℝ).indicator (1 : ℝ → ℝ) (x 0) = 0 := by simp [hxa]
          simpa [hz] using (h0 0).mpr rfl
      rcases hneg with hy0 | hy1
      · have hnot : ({a2} : Set ℝ).indicator (1 : ℝ → ℝ) (x 0) ≤ y 0 :=
          not_lt.mp fun hlt ↦ by have := (h2 0).mp hlt; simp at this
        by_cases hxa : x 0 = a2 <;> simp [hxa] at hnot <;> linarith
      · have hnot : ({a2} : Set ℝ).indicator (1 : ℝ → ℝ) (x 1) ≤ y 1 :=
          not_lt.mp fun hlt ↦ by have := (h2 1).mp hlt; simp at this
        by_cases hxa : x 1 = a2 <;> simp [hxa] at hnot <;> linarith
  · intro d hd
    refine hasPseudoDimLe_iff.mp hd (fun i : Fin (d + 1) ↦ (i : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) fun γ ↦ ?_
    let S : Finset ℝ :=
      (Finset.univ.filter fun i : Fin (d + 1) ↦ γ i = true).image
        (fun i : Fin (d + 1) ↦ (i : ℝ))
    refine ⟨(S : Set ℝ).indicator 1, ⟨S, rfl⟩, fun i ↦ ?_⟩
    have hmem : (i : ℝ) ∈ (S : Set ℝ) ↔ γ i = true := by
      simp only [S, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, Nat.cast_inj, Fin.val_inj]
      exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
    by_cases hγ : γ i = true
    · simp [hmem.mpr hγ, hγ]; norm_num
    · have hm : (i : ℝ) ∉ (S : Set ℝ) := fun h ↦ hγ (hmem.mp h)
      simp [hm, hγ]

end Witnesses

end ProbabilityTheory
