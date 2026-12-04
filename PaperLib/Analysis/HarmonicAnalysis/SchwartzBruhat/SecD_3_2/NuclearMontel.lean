/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ExpDecaySchwartz
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_6
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.Permanence
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_4.Reflexivity
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_4.StrongDualComplete
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nuclearity, Fréchet Structure, Montel Property, and Reflexivity of Exponential Schwartz Spaces

This module establishes the locally convex functional-analytic properties of the Schwartz space
$\mathcal{S}(\mathbb{R}, \mathbb{C})$, the $\mathbb{R}_{>0}$-transported Schwartz space
$\mathcal{S}(\mathbb{R}_{>0})$, and the $I$-exponentially decaying Schwartz spaces
$\mathcal{S}_I(\mathbb{R}_{>0})$ (`ExpDecaySchwartz I`, `SchwartzBruhat.ExpSchwartzPos I`) and
$\mathcal{S}_I(\mathbb{R})$ (`SchwartzBruhat.ExpSchwartz I`) for arbitrary nonempty subsets
and arbitrary nonempty intervals $I \subseteq \mathbb{R}$ (open, half-open, closed, or
singleton):

1. **Nuclearity and Montel property of `𝓢(ℝ, ℂ)`**: via the Euclidean isomorphism
   `EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ`.
2. **Arbitrary nonempty intervals $I \subseteq \mathbb{R}$**: countable seminorm cover
   $(I \cap \mathbb{Q}) \cup (\{\inf I, \sup I\} \cap I)$ and endpoint interpolation show
   first-countability and the Fréchet property `IsFrechetSpace ℂ (ExpDecaySchwartz I)` for
   every nonempty `OrdConnected` interval $I$.
3. **Nuclearity and Montel property for arbitrary nonempty $I \subseteq \mathbb{R}$**: via the
   projective embedding $f \mapsto (T_a f)_{a \in I} \in \prod_{a \in I} \mathcal{S}(\mathbb{R},
   \mathbb{C})$ into a product of nuclear spaces, yielding `IsNuclearSpace` and `MontelSpace`.
4. **Strong duals and reflexivity**: for every nonempty interval $I \subseteq \mathbb{R}$,
   `ExpDecaySchwartz I` is barrelled and its strong dual is Hausdorff, complete,
   quasi-complete, polynormable, nuclear, and Montel, with canonical bidual isomorphism
   `ExpDecaySchwartz I ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (ExpDecaySchwartz I))`.
5. **Transport to `SchwartzPos`, `ExpSchwartz I`, and `ExpSchwartzPos I`**: complete
   uniform/polynormable, Fréchet, nuclear, Montel, strong-dual, and bidual-reflexivity APIs.

## Main declarations

- `HarmonicAnalysis.SchwartzBruhat.isNuclearSpace_schwartzReal`,
  `HarmonicAnalysis.SchwartzBruhat.montelSpace_schwartzReal`
- `HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.instPolynormableSpace`,
  `exists_countable_seminorm_cover_of_ordConnected`, `firstCountableTopology_of_ordConnected`,
  `isFrechetSpace_of_ordConnected`, `embedPiCLM`, `isEmbedding_embedPiCLM`,
  `isNuclearSpace`, `montelSpace`, `barrelledSpace_of_ordConnected`,
  `strongDual_completeSpace_of_ordConnected`, `strongDual_isNuclearSpace_of_ordConnected`,
  `strongDual_montelSpace_of_ordConnected`, `doubleDualCLE`
- `SchwartzBruhat.SchwartzPos`, `SchwartzBruhat.ExpSchwartz`, and
  `SchwartzBruhat.ExpSchwartzPos` analogues of all properties above.
-/

public section

noncomputable section

open Bornology Filter Function Set Topology UniformSpace
open scoped ContDiff NNReal Real SchwartzMap Uniformity

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Private transfer helpers -/

private def euclidOneCLE : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  continuous_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private def schwartzRealEquivEuclideanOne :
    𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidOneCLE.symm)
    (fun f ↦ by ext x; simp)
    (fun g ↦ by ext y; simp)

private theorem isNuclearSpace_of_isEmbedding {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [PolynormableSpace ℂ F] [IsNuclearSpace ℂ F]
    (u : E →L[ℂ] F) (hu : Topology.IsEmbedding u) : IsNuclearSpace ℂ E := by
  let S : Submodule ℂ F := LinearMap.range u.toLinearMap
  have _ : IsNuclearSpace ℂ S := IsNuclearSpace.submodule S
  let e₀ : E ≃ₗ[ℂ] S := LinearEquiv.ofInjective u.toLinearMap hu.injective
  have he₀_cont : Continuous e₀ := u.continuous.subtype_mk _
  have he₀_ind : Topology.IsInducing e₀ :=
    Topology.IsInducing.of_comp he₀_cont continuous_subtype_val hu.isInducing
  have hcomp_cont : Continuous (fun y : S ↦ e₀ (e₀.symm y)) :=
    continuous_id.congr fun y ↦ (e₀.apply_symm_apply y).symm
  let e : E ≃L[ℂ] S :=
    { e₀ with
      continuous_toFun := he₀_cont
      continuous_invFun := he₀_ind.continuous_iff.mpr hcomp_cont }
  exact IsNuclearSpace.of_continuousLinearEquiv e

private theorem completeSpace_of_continuousLinearEquiv {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [CompleteSpace F] (e : E ≃L[ℂ] F) : CompleteSpace E := by
  have he : UniformContinuous e :=
    uniformContinuous_of_continuousAt_zero e.toLinearMap.toAddMonoidHom e.continuous.continuousAt
  refine ⟨fun {l} hl ↦ ?_⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hl.map he)
  refine ⟨e.symm y, ?_⟩
  exact ((e.symm.continuous.tendsto y).comp hy).congr fun x ↦ e.symm_apply_apply x

/-! ### Nuclearity and Montel property of `𝓢(ℝ, ℂ)` -/

/-- The complex Schwartz space `𝓢(ℝ, ℂ)` on the real line is nuclear. -/
theorem isNuclearSpace_schwartzReal : IsNuclearSpace ℂ 𝓢(ℝ, ℂ) :=
  let _ : IsNuclearSpace ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.isNuclearSpace 1
  IsNuclearSpace.of_continuousLinearEquiv schwartzRealEquivEuclideanOne

/-- The complex Schwartz space `𝓢(ℝ, ℂ)` on the real line has the Heine–Borel Montel property. -/
theorem montelSpace_schwartzReal : MontelSpace ℂ 𝓢(ℝ, ℂ) :=
  let _ : IsFrechetSpace ℂ 𝓢(ℝ, ℂ) := SchwartzMap.isFrechetSpace
  let _ : IsNuclearSpace ℂ 𝓢(ℝ, ℂ) := isNuclearSpace_schwartzReal
  IsNuclearSpace.toMontelSpace

/-! ### Fréchet, nuclear, Montel, and strong-dual theory for `ExpDecaySchwartz I` -/

namespace ExpDecaySchwartz

variable {I : Set ℝ}

/-- `ExpDecaySchwartz I` is polynormable over `ℂ`. -/
instance instPolynormableSpace : PolynormableSpace ℂ (ExpDecaySchwartz I) :=
  (withSeminorms I).toPolynormableSpace

/-- Every nonempty interval `I ⊆ ℝ` (`I.OrdConnected`) contains a countable nonempty subset `S`
such that every `x ∈ I` lies in `[a, b]` for some `a, b ∈ S`. -/
theorem exists_countable_seminorm_cover_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    ∃ S : Set ℝ, S.Countable ∧ S.Nonempty ∧ S ⊆ I ∧
      ∀ x ∈ I, ∃ a ∈ S, ∃ b ∈ S, a ≤ x ∧ x ≤ b := by
  let S : Set ℝ := (I ∩ Set.range ((↑) : ℚ → ℝ)) ∪ ({sInf I, sSup I} ∩ I)
  have hS_cnt : S.Countable := by
    refine ((Set.countable_range ((↑) : ℚ → ℝ)).mono Set.inter_subset_right).union ?_
    exact ((Set.finite_singleton (sInf I)).union
      (Set.finite_singleton (sSup I))).countable.mono Set.inter_subset_left
  have hSI : S ⊆ I := Set.union_subset Set.inter_subset_left Set.inter_subset_right
  have hcover : ∀ x ∈ I, ∃ a ∈ S, ∃ b ∈ S, a ≤ x ∧ x ≤ b := by
    intro x hx
    have hlow : ∃ a ∈ S, a ≤ x := by
      by_cases hq : ∃ q : ℚ, (q : ℝ) ∈ I ∧ (q : ℝ) ≤ x
      · obtain ⟨q, hqI, hqx⟩ := hq
        exact ⟨(q : ℝ), Or.inl ⟨hqI, q, rfl⟩, hqx⟩
      · have hmin : ∀ y ∈ I, x ≤ y := fun y hy ↦ by
          by_contra hyx
          rw [not_le] at hyx
          obtain ⟨q, hqy, hqx⟩ := exists_rat_btwn hyx
          exact hq ⟨q, hI_ord.out hy hx ⟨hqy.le, hqx.le⟩, hqx.le⟩
        have hinf : x = sInf I := le_antisymm (le_csInf hI_ne hmin) (csInf_le ⟨x, hmin⟩ hx)
        refine ⟨x, Or.inr ⟨?_, hx⟩, le_rfl⟩
        rw [hinf]; exact Set.mem_insert _ _
    have hhigh : ∃ b ∈ S, x ≤ b := by
      by_cases hq : ∃ q : ℚ, (q : ℝ) ∈ I ∧ x ≤ (q : ℝ)
      · obtain ⟨q, hqI, hxq⟩ := hq
        exact ⟨(q : ℝ), Or.inl ⟨hqI, q, rfl⟩, hxq⟩
      · have hmax : ∀ y ∈ I, y ≤ x := fun y hy ↦ by
          by_contra hxy
          rw [not_le] at hxy
          obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
          exact hq ⟨q, hI_ord.out hx hy ⟨hxq.le, hqy.le⟩, hxq.le⟩
        have hsup : x = sSup I := le_antisymm (le_csSup ⟨x, hmax⟩ hx) (csSup_le hI_ne hmax)
        refine ⟨x, Or.inr ⟨?_, hx⟩, le_rfl⟩
        rw [hsup]; exact Or.inr rfl
    obtain ⟨a, haS, hax⟩ := hlow
    obtain ⟨b, hbS, hxb⟩ := hhigh
    exact ⟨a, haS, b, hbS, hax, hxb⟩
  obtain ⟨x₀, hx₀⟩ := hI_ne
  obtain ⟨a₀, ha₀, _⟩ := hcover x₀ hx₀
  exact ⟨S, hS_cnt, ⟨a₀, ha₀⟩, hSI, hcover⟩

/-- For every interval `I ⊆ ℝ` (`I.OrdConnected`), `ExpDecaySchwartz I` is first-countable. -/
theorem firstCountableTopology_of_ordConnected (hI_ord : I.OrdConnected) :
    FirstCountableTopology (ExpDecaySchwartz I) := by
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · exact (withSeminorms ∅).firstCountableTopology
  obtain ⟨S, hS_cnt, _, hSI, hcover⟩ :=
    exists_countable_seminorm_cover_of_ordConnected hI_ord hI_ne
  let q : SeminormFamily ℂ (ExpDecaySchwartz I) (S × ℕ × ℕ) :=
    fun p ↦ seminorm ⟨p.1.1, hSI p.1.2⟩ p.2.1 p.2.2
  have hq : WithSeminorms q := by
    refine (withSeminorms I).congr (q := q) ?_ ?_
    · rintro ⟨a, k, n⟩
      refine ⟨{(⟨a.1, hSI a.2⟩, k, n)}, 1, fun f ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      exact le_rfl
    · rintro ⟨x, k, n⟩
      obtain ⟨a, haS, b, hbS, hax, hxb⟩ := hcover x.1 x.2
      obtain ⟨C, hC⟩ := seminorm_le_endpoints
        (a₁ := ⟨a, hSI haS⟩) (a₂ := ⟨b, hSI hbS⟩) (a := x) ⟨hax, hxb⟩ k n
      let s : Finset (S × ℕ × ℕ) :=
        (Finset.range (n + 1)).biUnion fun j ↦
          {(⟨a, haS⟩, k, j), (⟨b, hbS⟩, k, j)}
      refine ⟨s, 2 * C, fun f ↦ ?_⟩
      change seminorm x k n f ≤ ((2 * C : ℝ≥0) : ℝ) * (s.sup q) f
      push_cast
      have hsup_le : (Finset.range (n + 1)).sup
          (fun j ↦ seminorm ⟨a, hSI haS⟩ k j + seminorm ⟨b, hSI hbS⟩ k j) ≤
          (2 : ℝ≥0) • s.sup q := by
        refine Finset.sup_le fun j hj g ↦ ?_
        have hm₁ : (⟨a, haS⟩, k, j) ∈ s := Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
        have hm₂ : (⟨b, hbS⟩, k, j) ∈ s := Finset.mem_biUnion.mpr ⟨j, hj, by simp⟩
        have h1 : seminorm ⟨a, hSI haS⟩ k j g ≤ (s.sup q) g :=
          Seminorm.le_def.mp (Finset.le_sup (f := q) hm₁) g
        have h2 : seminorm ⟨b, hSI hbS⟩ k j g ≤ (s.sup q) g :=
          Seminorm.le_def.mp (Finset.le_sup (f := q) hm₂) g
        change seminorm ⟨a, hSI haS⟩ k j g + seminorm ⟨b, hSI hbS⟩ k j g ≤ 2 * (s.sup q) g
        linarith
      calc seminorm x k n f
          ≤ C * ((Finset.range (n + 1)).sup
              (fun j ↦ seminorm ⟨a, hSI haS⟩ k j + seminorm ⟨b, hSI hbS⟩ k j)) f := hC f
        _ ≤ C * (2 * (s.sup q) f) := by
            gcongr; simpa [NNReal.smul_def] using hsup_le f
        _ = 2 * C * (s.sup q) f := by ring
  have _ : Countable S := hS_cnt.to_subtype
  exact hq.firstCountableTopology

/-- For every nonempty interval `I ⊆ ℝ` (`I.OrdConnected`), `ExpDecaySchwartz I` is a complex
Fréchet space (generalizing `ExpDecaySchwartz.isFrechetSpace` beyond open intervals). -/
theorem isFrechetSpace_of_ordConnected (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    IsFrechetSpace ℂ (ExpDecaySchwartz I) :=
  have _ : Nonempty I := hI_ne.to_subtype
  have _ : FirstCountableTopology (ExpDecaySchwartz I) :=
    firstCountableTopology_of_ordConnected hI_ord
  ⟨instPolynormableSpace, instIsUniformAddGroup, inferInstance, inferInstance, inferInstance⟩

/-- Continuous linear projective embedding `ExpDecaySchwartz I →L[ℂ] (I → 𝓢(ℝ, ℂ))` sending
`f` to the family `(weightSchwartzCLM a f)_{a ∈ I}`. -/
def embedPiCLM (I : Set ℝ) : ExpDecaySchwartz I →L[ℂ] (I → 𝓢(ℝ, ℂ)) where
  toLinearMap :=
    { toFun := fun f a ↦ weightSchwartzCLM a f
      map_add' := fun f g ↦ funext fun a ↦ map_add (weightSchwartzCLM a) f g
      map_smul' := fun c f ↦ funext fun a ↦ map_smul (weightSchwartzCLM a) c f }
  cont := continuous_pi fun a ↦ (weightSchwartzCLM a).continuous

@[simp]
theorem embedPiCLM_apply (f : ExpDecaySchwartz I) (a : I) :
    embedPiCLM I f a = weightSchwartzCLM a f := by rfl

/-- When `I` is nonempty, `embedPiCLM I` is a topological embedding. -/
theorem isEmbedding_embedPiCLM [hI : Nonempty I] :
    Topology.IsEmbedding (embedPiCLM I) := by
  refine ⟨⟨?_⟩, ?_⟩
  · have hpi := withSeminorms_pi (𝕜 := ℂ) (E := fun _ : I ↦ 𝓢(ℝ, ℂ))
      fun _ ↦ schwartz_withSeminorms ℂ ℝ ℂ
    have hpi' : WithSeminorms (fun p : I × ℕ × ℕ ↦
        ((SchwartzMap.seminorm ℂ p.2.1 p.2.2).comp (LinearMap.proj p.1 :
          (I → 𝓢(ℝ, ℂ)) →ₗ[ℂ] 𝓢(ℝ, ℂ)))) :=
      hpi.congr_equiv (Equiv.sigmaEquivProd I (ℕ × ℕ)).symm
    have hind := (embedPiCLM I).toLinearMap.withSeminorms_induced hpi'
    exact (withSeminorms I).withSeminorms_eq.trans
      (WithSeminorms.withSeminorms_eq
        (t := TopologicalSpace.induced (embedPiCLM I) inferInstance) hind).symm
  · obtain ⟨a₀⟩ := hI
    intro f g hfg
    ext t
    have h1 := DFunLike.congr_fun (congr_fun hfg a₀) (Real.log ((t : ℝ≥0) : ℝ))
    simp only [embedPiCLM_apply, weightSchwartzCLM_apply, weightSchwartz_apply,
      expPosReal_log] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) h1

/-- For every nonempty subset `I ⊆ ℝ`, `ExpDecaySchwartz I` is a nuclear locally convex
space over `ℂ`. -/
theorem isNuclearSpace [Nonempty I] : IsNuclearSpace ℂ (ExpDecaySchwartz I) :=
  let _ : PolynormableSpace ℂ 𝓢(ℝ, ℂ) := (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  let _ : IsNuclearSpace ℂ 𝓢(ℝ, ℂ) := isNuclearSpace_schwartzReal
  let _ : IsNuclearSpace ℂ (I → 𝓢(ℝ, ℂ)) := IsNuclearSpace.pi
  let _ : PolynormableSpace ℂ (I → 𝓢(ℝ, ℂ)) := inferInstance
  isNuclearSpace_of_isEmbedding (embedPiCLM I) isEmbedding_embedPiCLM

/-- For every nonempty subset `I ⊆ ℝ`, `ExpDecaySchwartz I` is a Montel space. -/
theorem montelSpace [Nonempty I] : MontelSpace ℂ (ExpDecaySchwartz I) :=
  let _ : IsNuclearSpace ℂ (ExpDecaySchwartz I) := isNuclearSpace
  IsNuclearSpace.toMontelSpace

/-- For every nonempty interval `I ⊆ ℝ`, `ExpDecaySchwartz I` is barrelled. -/
theorem barrelledSpace_of_ordConnected (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    BarrelledSpace ℂ (ExpDecaySchwartz I) :=
  let _ : IsFrechetSpace ℂ (ExpDecaySchwartz I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  IsFrechetSpace.barrelledSpace

/-- The strong dual `StrongDual ℂ (ExpDecaySchwartz I)` is Hausdorff. -/
theorem strongDual_t2Space : T2Space (StrongDual ℂ (ExpDecaySchwartz I)) :=
  inferInstance

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpDecaySchwartz I)` is complete. -/
theorem strongDual_completeSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    CompleteSpace (StrongDual ℂ (ExpDecaySchwartz I)) :=
  let _ : IsFrechetSpace ℂ (ExpDecaySchwartz I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  LocallyConvex.strongDual_completeSpace_of_isFrechetSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpDecaySchwartz I)` is
quasi-complete. -/
theorem strongDual_quasiCompleteSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    QuasiCompleteSpace ℂ (StrongDual ℂ (ExpDecaySchwartz I)) :=
  let _ : CompleteSpace (StrongDual ℂ (ExpDecaySchwartz I)) :=
    strongDual_completeSpace_of_ordConnected hI_ord hI_ne
  inferInstance

/-- `StrongDual ℂ (ExpDecaySchwartz I)` is polynormable over `ℂ`. -/
theorem strongDual_polynormableSpace : PolynormableSpace ℂ (StrongDual ℂ (ExpDecaySchwartz I)) :=
  (StrongDual.withSeminorms_boundedSupSeminorm ℂ (ExpDecaySchwartz I)).toPolynormableSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpDecaySchwartz I)` is nuclear. -/
theorem strongDual_isNuclearSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    IsNuclearSpace ℂ (StrongDual ℂ (ExpDecaySchwartz I)) :=
  have _ : Nonempty I := hI_ne.to_subtype
  let _ : IsFrechetSpace ℂ (ExpDecaySchwartz I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  let _ : IsNuclearSpace ℂ (ExpDecaySchwartz I) := isNuclearSpace
  IsNuclearSpace.strongDual_of_isFrechetSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpDecaySchwartz I)` is a Montel
space. -/
theorem strongDual_montelSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    MontelSpace ℂ (StrongDual ℂ (ExpDecaySchwartz I)) :=
  let _ : CompleteSpace (StrongDual ℂ (ExpDecaySchwartz I)) :=
    strongDual_completeSpace_of_ordConnected hI_ord hI_ne
  let _ : PolynormableSpace ℂ (StrongDual ℂ (ExpDecaySchwartz I)) := strongDual_polynormableSpace
  let _ : IsNuclearSpace ℂ (StrongDual ℂ (ExpDecaySchwartz I)) :=
    strongDual_isNuclearSpace_of_ordConnected hI_ord hI_ne
  IsNuclearSpace.toMontelSpace

/-- For every nonempty interval `I ⊆ ℝ`, `ExpDecaySchwartz I` is canonically topologically
isomorphic to its strong bidual `StrongDual ℂ (StrongDual ℂ (ExpDecaySchwartz I))`. -/
def doubleDualCLE (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    ExpDecaySchwartz I ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (ExpDecaySchwartz I)) :=
  have _ : Nonempty I := hI_ne.to_subtype
  let _ : MontelSpace ℂ (ExpDecaySchwartz I) := montelSpace
  let _ : BarrelledSpace ℂ (ExpDecaySchwartz I) := barrelledSpace_of_ordConnected hI_ord hI_ne
  MontelSpace.doubleDualCLE ℂ (ExpDecaySchwartz I)

@[simp]
theorem doubleDualCLE_apply (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (f : ExpDecaySchwartz I) (φ : StrongDual ℂ (ExpDecaySchwartz I)) :
    doubleDualCLE hI_ord hI_ne f φ = φ f := by rfl

@[simp]
theorem apply_doubleDualCLE_symm (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (Ψ : StrongDual ℂ (StrongDual ℂ (ExpDecaySchwartz I)))
    (φ : StrongDual ℂ (ExpDecaySchwartz I)) :
    φ ((doubleDualCLE hI_ord hI_ne).symm Ψ) = Ψ φ :=
  have _ : Nonempty I := hI_ne.to_subtype
  let _ : MontelSpace ℂ (ExpDecaySchwartz I) := montelSpace
  let _ : BarrelledSpace ℂ (ExpDecaySchwartz I) := barrelledSpace_of_ordConnected hI_ord hI_ne
  MontelSpace.apply_doubleDualCLE_symm ℂ (ExpDecaySchwartz I) Ψ φ

end ExpDecaySchwartz

end HarmonicAnalysis.SchwartzBruhat

/-! ### Transport to `SchwartzBruhat.SchwartzPos`, `ExpSchwartz`, and `ExpSchwartzPos` -/

namespace SchwartzBruhat

namespace SchwartzPos

/-- Canonical uniform structure on `SchwartzPos`, compatible with its topology. -/
instance instUniformSpace : UniformSpace SchwartzPos :=
  IsTopologicalAddGroup.rightUniformSpace SchwartzPos

/-- `SchwartzPos` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup SchwartzPos :=
  isUniformAddGroup_of_addCommGroup

/-- `SchwartzPos` is polynormable over `ℂ`. -/
instance instPolynormableSpace : PolynormableSpace ℂ SchwartzPos :=
  let _ : PolynormableSpace ℂ 𝓢(ℝ, ℂ) := (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  expCLE.PolynormableSpace

/-- `SchwartzPos` is a complete uniform space. -/
theorem completeSpace : CompleteSpace SchwartzPos :=
  let _ : CompleteSpace 𝓢(ℝ, ℂ) := SchwartzMap.instCompleteSpace
  HarmonicAnalysis.SchwartzBruhat.completeSpace_of_continuousLinearEquiv expCLE

/-- `SchwartzPos` is first-countable. -/
theorem firstCountableTopology : FirstCountableTopology SchwartzPos :=
  expCLE.toHomeomorph.isInducing.firstCountableTopology

/-- `SchwartzPos` is a complex Fréchet space. -/
theorem isFrechetSpace : IsFrechetSpace ℂ SchwartzPos :=
  ⟨instPolynormableSpace, instIsUniformAddGroup, firstCountableTopology, inferInstance,
    completeSpace⟩

/-- `SchwartzPos` is a nuclear locally convex space over `ℂ`. -/
theorem isNuclearSpace : IsNuclearSpace ℂ SchwartzPos :=
  let _ : IsNuclearSpace ℂ 𝓢(ℝ, ℂ) := HarmonicAnalysis.SchwartzBruhat.isNuclearSpace_schwartzReal
  IsNuclearSpace.of_continuousLinearEquiv expCLE

/-- `SchwartzPos` is a Montel space. -/
theorem montelSpace : MontelSpace ℂ SchwartzPos :=
  let _ : CompleteSpace SchwartzPos := completeSpace
  let _ : IsNuclearSpace ℂ SchwartzPos := isNuclearSpace
  IsNuclearSpace.toMontelSpace

/-- `SchwartzPos` is barrelled. -/
theorem barrelledSpace : BarrelledSpace ℂ SchwartzPos :=
  let _ : IsFrechetSpace ℂ SchwartzPos := isFrechetSpace
  IsFrechetSpace.barrelledSpace

/-- `StrongDual ℂ SchwartzPos` is Hausdorff. -/
theorem strongDual_t2Space : T2Space (StrongDual ℂ SchwartzPos) :=
  inferInstance

/-- `StrongDual ℂ SchwartzPos` is complete. -/
theorem strongDual_completeSpace : CompleteSpace (StrongDual ℂ SchwartzPos) :=
  let _ : IsFrechetSpace ℂ SchwartzPos := isFrechetSpace
  LocallyConvex.strongDual_completeSpace_of_isFrechetSpace

/-- `StrongDual ℂ SchwartzPos` is quasi-complete. -/
theorem strongDual_quasiCompleteSpace : QuasiCompleteSpace ℂ (StrongDual ℂ SchwartzPos) :=
  let _ : CompleteSpace (StrongDual ℂ SchwartzPos) := strongDual_completeSpace
  inferInstance

/-- `StrongDual ℂ SchwartzPos` is polynormable over `ℂ`. -/
theorem strongDual_polynormableSpace : PolynormableSpace ℂ (StrongDual ℂ SchwartzPos) :=
  (StrongDual.withSeminorms_boundedSupSeminorm ℂ SchwartzPos).toPolynormableSpace

/-- `StrongDual ℂ SchwartzPos` is nuclear. -/
theorem strongDual_isNuclearSpace : IsNuclearSpace ℂ (StrongDual ℂ SchwartzPos) :=
  let _ : IsFrechetSpace ℂ SchwartzPos := isFrechetSpace
  let _ : IsNuclearSpace ℂ SchwartzPos := isNuclearSpace
  IsNuclearSpace.strongDual_of_isFrechetSpace

/-- `StrongDual ℂ SchwartzPos` is a Montel space. -/
theorem strongDual_montelSpace : MontelSpace ℂ (StrongDual ℂ SchwartzPos) :=
  let _ : CompleteSpace (StrongDual ℂ SchwartzPos) := strongDual_completeSpace
  let _ : PolynormableSpace ℂ (StrongDual ℂ SchwartzPos) := strongDual_polynormableSpace
  let _ : IsNuclearSpace ℂ (StrongDual ℂ SchwartzPos) := strongDual_isNuclearSpace
  IsNuclearSpace.toMontelSpace

/-- `SchwartzPos` is canonically topologically isomorphic to its strong bidual. -/
def doubleDualCLE : SchwartzPos ≃L[ℂ] StrongDual ℂ (StrongDual ℂ SchwartzPos) :=
  let _ : MontelSpace ℂ SchwartzPos := montelSpace
  let _ : BarrelledSpace ℂ SchwartzPos := barrelledSpace
  MontelSpace.doubleDualCLE ℂ SchwartzPos

@[simp]
theorem doubleDualCLE_apply (f : SchwartzPos) (φ : StrongDual ℂ SchwartzPos) :
    doubleDualCLE f φ = φ f := by rfl

@[simp]
theorem apply_doubleDualCLE_symm (Ψ : StrongDual ℂ (StrongDual ℂ SchwartzPos))
    (φ : StrongDual ℂ SchwartzPos) :
    φ (doubleDualCLE.symm Ψ) = Ψ φ :=
  let _ : MontelSpace ℂ SchwartzPos := montelSpace
  let _ : BarrelledSpace ℂ SchwartzPos := barrelledSpace
  MontelSpace.apply_doubleDualCLE_symm ℂ SchwartzPos Ψ φ

end SchwartzPos

/-! ### Private logarithmic equivalence between `ExpDecaySchwartz I` and `ExpSchwartz I` -/

private lemma expDecay_to_expSchwartz_bound {I : Set ℝ}
    (f : HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I)
    (a : I) (n k : ℕ) (x : ℝ) :
    ‖x‖ ^ n * (Real.exp (a.1 * x) *
      ‖iteratedDeriv k (fun v : ℝ ↦ f (HarmonicAnalysis.SchwartzBruhat.expPosReal v)) x‖) ≤
      ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r) *
        HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminorm a n r f := by
  have hfun : (fun v : ℝ ↦ f (HarmonicAnalysis.SchwartzBruhat.expPosReal v)) =
      (fun v : ℝ ↦ ((Real.exp ((-a.1) * v) : ℝ) : ℂ)) *
        (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a f : ℝ → ℂ) := by
    ext v
    simp only [Pi.mul_apply,
      HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz_apply]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hexp_cd : ContDiff ℝ ∞ (fun v : ℝ ↦ ((Real.exp ((-a.1) * v) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  rw [hfun, iteratedDeriv_mul (hexp_cd.contDiffAt.of_le (mod_cast le_top))
    (((HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a f).smooth
      ⊤).contDiffAt.of_le (mod_cast le_top))]
  calc ‖x‖ ^ n * (Real.exp (a.1 * x) *
        ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
          iteratedDeriv i (fun v : ℝ ↦ ((Real.exp ((-a.1) * v) : ℝ) : ℂ)) x *
          iteratedDeriv (k - i)
            (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a f : ℝ → ℂ) x‖)
      ≤ ‖x‖ ^ n * (Real.exp (a.1 * x) * ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℂ) *
            iteratedDeriv i (fun v : ℝ ↦ ((Real.exp ((-a.1) * v) : ℝ) : ℂ)) x *
            iteratedDeriv (k - i)
              (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a f :
                ℝ → ℂ) x‖) := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r) *
          (‖x‖ ^ n * ‖iteratedFDeriv ℝ r
            (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a f :
              ℝ → ℂ) x‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : k + 1 - 1 - r = k - r := by omega
        have h2 : k - (k - r) = r := Nat.sub_sub_self hrle
        rw [h1, h2, Nat.choose_symm hrle, ExpSchwartz.iteratedDeriv_exp_mul, norm_mul,
          norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hexp1 : Real.exp (a.1 * x) * Real.exp (-a.1 * x) = 1 := by
          rw [← Real.exp_add]; simp
        calc |x| ^ n * (Real.exp (a.1 * x) *
              ((k.choose r : ℝ) * (|a.1| ^ (k - r) * Real.exp (-a.1 * x)) *
                ‖iteratedDeriv r
                  (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a f :
                    ℝ → ℂ) x‖))
            = (k.choose r : ℝ) * |a.1| ^ (k - r) *
                ((Real.exp (a.1 * x) * Real.exp (-a.1 * x)) *
                  (|x| ^ n * ‖iteratedDeriv r
                    (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a f :
                      ℝ → ℂ) x‖)) := by ring
          _ = _ := by rw [hexp1, one_mul]
    _ ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r) *
          HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminorm a n r f := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a f).le_seminorm
          ℂ n r x

private def expDecayEquivExpSchwartz (I : Set ℝ) :
    HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I ≃L[ℂ] ExpSchwartz I :=
  let toExp (f : HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I) : ExpSchwartz I :=
    { toFun := fun u ↦ f (HarmonicAnalysis.SchwartzBruhat.expPosReal u)
      smooth' := f.smooth'
      decay' := fun a ha n k ↦
        ⟨_, fun x ↦ expDecay_to_expSchwartz_bound f ⟨a, ha⟩ n k x⟩ }
  let fwdLM : HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I →ₗ[ℂ] ExpSchwartz I :=
    { toFun := toExp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invLM : ExpSchwartz I →ₗ[ℂ] HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I :=
    { toFun := fun g ↦
        { toFun := fun t ↦ g (Real.log ((t : ℝ≥0) : ℝ))
          smooth' := by
            simpa only [HarmonicAnalysis.SchwartzBruhat.log_expPosReal] using g.smooth
          decay' := fun a ha k n ↦ by
            refine ⟨SchwartzMap.seminorm ℂ k n (ExpSchwartz.twistCLM ⟨a, ha⟩ g), fun u ↦ ?_⟩
            have heq : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
                g (Real.log ((HarmonicAnalysis.SchwartzBruhat.expPosReal v : ℝ≥0) : ℝ))) =
                ⇑(ExpSchwartz.twistCLM ⟨a, ha⟩ g) := by
              ext v
              simp only [HarmonicAnalysis.SchwartzBruhat.log_expPosReal,
                ExpSchwartz.twistCLM_apply]
            rw [heq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact (ExpSchwartz.twistCLM ⟨a, ha⟩ g).le_seminorm ℂ k n u }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfwd_cont : Continuous fwdLM := by
    refine WithSeminorms.continuous_of_isBounded
      (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.withSeminorms I)
      ExpSchwartz.withSeminorms fwdLM fun ⟨a, n, k⟩ ↦ ?_
    classical
    let idx : ℕ → I × ℕ × ℕ := fun r ↦ (a, n, r)
    let s : Finset (I × ℕ × ℕ) := (Finset.range (k + 1)).image idx
    let C : ℝ≥0 := ⟨∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r),
      Finset.sum_nonneg fun _ _ ↦ by positivity⟩
    refine ⟨s, C, fun f ↦ ?_⟩
    change ExpSchwartz.seminorm a n k (toExp f) ≤
      (C : ℝ) * (s.sup (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminormFamily I)) f
    refine ExpSchwartz.seminorm_le_bound a n k (toExp f) fun x ↦ ?_
    calc ‖x‖ ^ n * (Real.exp (a.1 * x) *
          ‖iteratedDeriv k (fun v : ℝ ↦ f (HarmonicAnalysis.SchwartzBruhat.expPosReal v)) x‖)
        ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r) *
            HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminorm a n r f :=
          expDecay_to_expSchwartz_bound f a n k x
      _ ≤ ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * |a.1| ^ (k - r) *
            (s.sup (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminormFamily I)) f := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hmem : idx r ∈ s := Finset.mem_image.mpr ⟨r, hr, rfl⟩
          exact Seminorm.le_def.mp (Finset.le_sup
            (f := HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminormFamily I) hmem) f
      _ = (C : ℝ) *
            (s.sup (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminormFamily I)) f := by
          rw [← Finset.sum_mul]; rfl
  have hinv_cont : Continuous invLM := by
    refine WithSeminorms.continuous_of_isBounded ExpSchwartz.withSeminorms
      (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.withSeminorms I) invLM
      fun ⟨a, k, n⟩ ↦ ?_
    have hcont : Continuous
        ((HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminormFamily I (a, k, n)).comp
          invLM) := by
      have heq : (((HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.seminormFamily I
            (a, k, n)).comp invLM) : ExpSchwartz I → ℝ) =
          fun g ↦ SchwartzMap.seminorm ℂ k n (ExpSchwartz.twistCLM a g) := funext fun g ↦ by
        change SchwartzMap.seminorm ℂ k n
          (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.weightSchwartz a (invLM g)) = _
        congr 1; ext u
        simp [invLM]
      rw [heq]
      exact ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp
        (ExpSchwartz.twistCLM a).continuous
    obtain ⟨s, C, _, hle⟩ := Seminorm.bound_of_continuous ExpSchwartz.withSeminorms _ hcont
    exact ⟨s, C, hle⟩
  ContinuousLinearEquiv.equivOfInverse ⟨fwdLM, hfwd_cont⟩ ⟨invLM, hinv_cont⟩
    (fun f ↦ by
      ext t
      change f (HarmonicAnalysis.SchwartzBruhat.expPosReal (Real.log ((t : ℝ≥0) : ℝ))) = f t
      rw [HarmonicAnalysis.SchwartzBruhat.expPosReal_log])
    (fun g ↦ by
      ext u
      change g (Real.log ((HarmonicAnalysis.SchwartzBruhat.expPosReal u : ℝ≥0) : ℝ)) = g u
      rw [HarmonicAnalysis.SchwartzBruhat.log_expPosReal])

namespace ExpSchwartz

variable {I : Set ℝ}

/-- When `I` is nonempty, `ExpSchwartz I` is a complete uniform space. -/
theorem completeSpace_of_nonempty (hI_ne : I.Nonempty) : CompleteSpace (ExpSchwartz I) :=
  have _ : Nonempty I := hI_ne.to_subtype
  HarmonicAnalysis.SchwartzBruhat.completeSpace_of_continuousLinearEquiv
    (expDecayEquivExpSchwartz I).symm

/-- For every interval `I ⊆ ℝ` (`I.OrdConnected`), `ExpSchwartz I` is first-countable. -/
theorem firstCountableTopology_of_ordConnected (hI_ord : I.OrdConnected) :
    FirstCountableTopology (ExpSchwartz I) :=
  have _ : FirstCountableTopology (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I) :=
    HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.firstCountableTopology_of_ordConnected hI_ord
  (expDecayEquivExpSchwartz I).symm.toHomeomorph.isInducing.firstCountableTopology

/-- For every nonempty interval `I ⊆ ℝ` (`I.OrdConnected`), `ExpSchwartz I` is a complex
Fréchet space. -/
theorem isFrechetSpace_of_ordConnected (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    IsFrechetSpace ℂ (ExpSchwartz I) :=
  ⟨instPolynormableSpace, instIsUniformAddGroup,
    firstCountableTopology_of_ordConnected hI_ord, t2Space_of_nonempty hI_ne,
    completeSpace_of_nonempty hI_ne⟩

/-- For every nonempty subset `I ⊆ ℝ`, `ExpSchwartz I` is nuclear. -/
theorem isNuclearSpace [Nonempty I] : IsNuclearSpace ℂ (ExpSchwartz I) :=
  let _ : IsNuclearSpace ℂ (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I) :=
    HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.isNuclearSpace
  IsNuclearSpace.of_continuousLinearEquiv (expDecayEquivExpSchwartz I).symm

/-- For every nonempty subset `I ⊆ ℝ`, `ExpSchwartz I` is a Montel space. -/
theorem montelSpace [hI : Nonempty I] : MontelSpace ℂ (ExpSchwartz I) :=
  let _ : CompleteSpace (ExpSchwartz I) := completeSpace_of_nonempty ⟨hI.some.1, hI.some.2⟩
  let _ : IsNuclearSpace ℂ (ExpSchwartz I) := isNuclearSpace
  IsNuclearSpace.toMontelSpace

/-- For every nonempty interval `I ⊆ ℝ`, `ExpSchwartz I` is barrelled. -/
theorem barrelledSpace_of_ordConnected (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    BarrelledSpace ℂ (ExpSchwartz I) :=
  let _ : IsFrechetSpace ℂ (ExpSchwartz I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  IsFrechetSpace.barrelledSpace

/-- `StrongDual ℂ (ExpSchwartz I)` is Hausdorff. -/
theorem strongDual_t2Space : T2Space (StrongDual ℂ (ExpSchwartz I)) :=
  inferInstance

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpSchwartz I)` is complete. -/
theorem strongDual_completeSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    CompleteSpace (StrongDual ℂ (ExpSchwartz I)) :=
  let _ : IsFrechetSpace ℂ (ExpSchwartz I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  LocallyConvex.strongDual_completeSpace_of_isFrechetSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpSchwartz I)` is quasi-complete. -/
theorem strongDual_quasiCompleteSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    QuasiCompleteSpace ℂ (StrongDual ℂ (ExpSchwartz I)) :=
  let _ : CompleteSpace (StrongDual ℂ (ExpSchwartz I)) :=
    strongDual_completeSpace_of_ordConnected hI_ord hI_ne
  inferInstance

/-- `StrongDual ℂ (ExpSchwartz I)` is polynormable over `ℂ`. -/
theorem strongDual_polynormableSpace : PolynormableSpace ℂ (StrongDual ℂ (ExpSchwartz I)) :=
  (StrongDual.withSeminorms_boundedSupSeminorm ℂ (ExpSchwartz I)).toPolynormableSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpSchwartz I)` is nuclear. -/
theorem strongDual_isNuclearSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    IsNuclearSpace ℂ (StrongDual ℂ (ExpSchwartz I)) :=
  have _ : Nonempty I := hI_ne.to_subtype
  let _ : IsFrechetSpace ℂ (ExpSchwartz I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  let _ : IsNuclearSpace ℂ (ExpSchwartz I) := isNuclearSpace
  IsNuclearSpace.strongDual_of_isFrechetSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpSchwartz I)` is a Montel space. -/
theorem strongDual_montelSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    MontelSpace ℂ (StrongDual ℂ (ExpSchwartz I)) :=
  let _ : CompleteSpace (StrongDual ℂ (ExpSchwartz I)) :=
    strongDual_completeSpace_of_ordConnected hI_ord hI_ne
  let _ : PolynormableSpace ℂ (StrongDual ℂ (ExpSchwartz I)) := strongDual_polynormableSpace
  let _ : IsNuclearSpace ℂ (StrongDual ℂ (ExpSchwartz I)) :=
    strongDual_isNuclearSpace_of_ordConnected hI_ord hI_ne
  IsNuclearSpace.toMontelSpace

/-- For every nonempty interval `I ⊆ ℝ`, `ExpSchwartz I` is canonically topologically isomorphic
to its strong bidual. -/
def doubleDualCLE (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    ExpSchwartz I ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (ExpSchwartz I)) :=
  have _ : Nonempty I := hI_ne.to_subtype
  have _ : T2Space (ExpSchwartz I) := t2Space_of_nonempty hI_ne
  let _ : MontelSpace ℂ (ExpSchwartz I) := montelSpace
  let _ : BarrelledSpace ℂ (ExpSchwartz I) := barrelledSpace_of_ordConnected hI_ord hI_ne
  MontelSpace.doubleDualCLE ℂ (ExpSchwartz I)

@[simp]
theorem doubleDualCLE_apply (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (f : ExpSchwartz I) (φ : StrongDual ℂ (ExpSchwartz I)) :
    doubleDualCLE hI_ord hI_ne f φ = φ f := by rfl

@[simp]
theorem apply_doubleDualCLE_symm (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (Ψ : StrongDual ℂ (StrongDual ℂ (ExpSchwartz I))) (φ : StrongDual ℂ (ExpSchwartz I)) :
    φ ((doubleDualCLE hI_ord hI_ne).symm Ψ) = Ψ φ :=
  have _ : Nonempty I := hI_ne.to_subtype
  have _ : T2Space (ExpSchwartz I) := t2Space_of_nonempty hI_ne
  let _ : MontelSpace ℂ (ExpSchwartz I) := montelSpace
  let _ : BarrelledSpace ℂ (ExpSchwartz I) := barrelledSpace_of_ordConnected hI_ord hI_ne
  MontelSpace.apply_doubleDualCLE_symm ℂ (ExpSchwartz I) Ψ φ

end ExpSchwartz

namespace ExpSchwartzPos

variable {I : Set ℝ}

/-- Canonical uniform structure on `ExpSchwartzPos I`, compatible with its topology. -/
instance instUniformSpace : UniformSpace (ExpSchwartzPos I) :=
  IsTopologicalAddGroup.rightUniformSpace (ExpSchwartzPos I)

/-- `ExpSchwartzPos I` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ExpSchwartzPos I) :=
  isUniformAddGroup_of_addCommGroup

/-- `ExpSchwartzPos I` is polynormable over `ℂ`. -/
instance instPolynormableSpace : PolynormableSpace ℂ (ExpSchwartzPos I) :=
  (expCLE I).PolynormableSpace

/-- When `I` is nonempty, `ExpSchwartzPos I` is a complete uniform space. -/
theorem completeSpace_of_nonempty (hI_ne : I.Nonempty) : CompleteSpace (ExpSchwartzPos I) :=
  let _ : CompleteSpace (ExpSchwartz I) := ExpSchwartz.completeSpace_of_nonempty hI_ne
  HarmonicAnalysis.SchwartzBruhat.completeSpace_of_continuousLinearEquiv (expCLE I)

/-- For every interval `I ⊆ ℝ` (`I.OrdConnected`), `ExpSchwartzPos I` is first-countable. -/
theorem firstCountableTopology_of_ordConnected (hI_ord : I.OrdConnected) :
    FirstCountableTopology (ExpSchwartzPos I) :=
  have _ : FirstCountableTopology (ExpSchwartz I) :=
    ExpSchwartz.firstCountableTopology_of_ordConnected hI_ord
  (expCLE I).toHomeomorph.isInducing.firstCountableTopology

/-- For every nonempty interval `I ⊆ ℝ` (`I.OrdConnected`), `ExpSchwartzPos I` is a complex
Fréchet space. -/
theorem isFrechetSpace_of_ordConnected (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    IsFrechetSpace ℂ (ExpSchwartzPos I) :=
  ⟨instPolynormableSpace, instIsUniformAddGroup,
    firstCountableTopology_of_ordConnected hI_ord, t2Space_of_nonempty hI_ne,
    completeSpace_of_nonempty hI_ne⟩

/-- For every nonempty subset `I ⊆ ℝ`, `ExpSchwartzPos I` is nuclear. -/
theorem isNuclearSpace [Nonempty I] : IsNuclearSpace ℂ (ExpSchwartzPos I) :=
  let _ : IsNuclearSpace ℂ (ExpSchwartz I) := ExpSchwartz.isNuclearSpace
  IsNuclearSpace.of_continuousLinearEquiv (expCLE I)

/-- For every nonempty subset `I ⊆ ℝ`, `ExpSchwartzPos I` is a Montel space. -/
theorem montelSpace [hI : Nonempty I] : MontelSpace ℂ (ExpSchwartzPos I) :=
  let _ : CompleteSpace (ExpSchwartzPos I) := completeSpace_of_nonempty ⟨hI.some.1, hI.some.2⟩
  let _ : IsNuclearSpace ℂ (ExpSchwartzPos I) := isNuclearSpace
  IsNuclearSpace.toMontelSpace

/-- For every nonempty interval `I ⊆ ℝ`, `ExpSchwartzPos I` is barrelled. -/
theorem barrelledSpace_of_ordConnected (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    BarrelledSpace ℂ (ExpSchwartzPos I) :=
  let _ : IsFrechetSpace ℂ (ExpSchwartzPos I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  IsFrechetSpace.barrelledSpace

/-- `StrongDual ℂ (ExpSchwartzPos I)` is Hausdorff. -/
theorem strongDual_t2Space : T2Space (StrongDual ℂ (ExpSchwartzPos I)) :=
  inferInstance

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpSchwartzPos I)` is complete. -/
theorem strongDual_completeSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    CompleteSpace (StrongDual ℂ (ExpSchwartzPos I)) :=
  let _ : IsFrechetSpace ℂ (ExpSchwartzPos I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  LocallyConvex.strongDual_completeSpace_of_isFrechetSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpSchwartzPos I)` is
quasi-complete. -/
theorem strongDual_quasiCompleteSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    QuasiCompleteSpace ℂ (StrongDual ℂ (ExpSchwartzPos I)) :=
  let _ : CompleteSpace (StrongDual ℂ (ExpSchwartzPos I)) :=
    strongDual_completeSpace_of_ordConnected hI_ord hI_ne
  inferInstance

/-- `StrongDual ℂ (ExpSchwartzPos I)` is polynormable over `ℂ`. -/
theorem strongDual_polynormableSpace : PolynormableSpace ℂ (StrongDual ℂ (ExpSchwartzPos I)) :=
  (StrongDual.withSeminorms_boundedSupSeminorm ℂ (ExpSchwartzPos I)).toPolynormableSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpSchwartzPos I)` is nuclear. -/
theorem strongDual_isNuclearSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    IsNuclearSpace ℂ (StrongDual ℂ (ExpSchwartzPos I)) :=
  have _ : Nonempty I := hI_ne.to_subtype
  let _ : IsFrechetSpace ℂ (ExpSchwartzPos I) := isFrechetSpace_of_ordConnected hI_ord hI_ne
  let _ : IsNuclearSpace ℂ (ExpSchwartzPos I) := isNuclearSpace
  IsNuclearSpace.strongDual_of_isFrechetSpace

/-- For every nonempty interval `I ⊆ ℝ`, `StrongDual ℂ (ExpSchwartzPos I)` is a Montel
space. -/
theorem strongDual_montelSpace_of_ordConnected
    (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    MontelSpace ℂ (StrongDual ℂ (ExpSchwartzPos I)) :=
  let _ : CompleteSpace (StrongDual ℂ (ExpSchwartzPos I)) :=
    strongDual_completeSpace_of_ordConnected hI_ord hI_ne
  let _ : PolynormableSpace ℂ (StrongDual ℂ (ExpSchwartzPos I)) := strongDual_polynormableSpace
  let _ : IsNuclearSpace ℂ (StrongDual ℂ (ExpSchwartzPos I)) :=
    strongDual_isNuclearSpace_of_ordConnected hI_ord hI_ne
  IsNuclearSpace.toMontelSpace

/-- For every nonempty interval `I ⊆ ℝ`, `ExpSchwartzPos I` is canonically topologically
isomorphic to its strong bidual. -/
def doubleDualCLE (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty) :
    ExpSchwartzPos I ≃L[ℂ] StrongDual ℂ (StrongDual ℂ (ExpSchwartzPos I)) :=
  have _ : Nonempty I := hI_ne.to_subtype
  have _ : T2Space (ExpSchwartzPos I) := t2Space_of_nonempty hI_ne
  let _ : MontelSpace ℂ (ExpSchwartzPos I) := montelSpace
  let _ : BarrelledSpace ℂ (ExpSchwartzPos I) := barrelledSpace_of_ordConnected hI_ord hI_ne
  MontelSpace.doubleDualCLE ℂ (ExpSchwartzPos I)

@[simp]
theorem doubleDualCLE_apply (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (f : ExpSchwartzPos I) (φ : StrongDual ℂ (ExpSchwartzPos I)) :
    doubleDualCLE hI_ord hI_ne f φ = φ f := by rfl

@[simp]
theorem apply_doubleDualCLE_symm (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (Ψ : StrongDual ℂ (StrongDual ℂ (ExpSchwartzPos I)))
    (φ : StrongDual ℂ (ExpSchwartzPos I)) :
    φ ((doubleDualCLE hI_ord hI_ne).symm Ψ) = Ψ φ :=
  have _ : Nonempty I := hI_ne.to_subtype
  have _ : T2Space (ExpSchwartzPos I) := t2Space_of_nonempty hI_ne
  let _ : MontelSpace ℂ (ExpSchwartzPos I) := montelSpace
  let _ : BarrelledSpace ℂ (ExpSchwartzPos I) := barrelledSpace_of_ordConnected hI_ord hI_ne
  MontelSpace.apply_doubleDualCLE_symm ℂ (ExpSchwartzPos I) Ψ φ

end ExpSchwartzPos

/-! ### Non-vacuity witnesses on a closed bounded interval -/

/-- Intended-domain non-vacuity check: `SchwartzPos` and `ExpSchwartzPos (Icc (-1) 1)` (as well
as `ExpDecaySchwartz (Icc (-1) 1)`) are nontrivial Fréchet, nuclear, Montel, reflexive spaces on
a non-open closed bounded interval, with nontrivial nuclear Montel strong duals. -/
theorem closedInterval_nuclearMontel_nonvacuity :
    Nontrivial SchwartzPos ∧
      Nontrivial (StrongDual ℂ SchwartzPos) ∧
      Nontrivial (ExpSchwartzPos (Set.Icc (-1 : ℝ) 1)) ∧
      Nontrivial (StrongDual ℂ (ExpSchwartzPos (Set.Icc (-1 : ℝ) 1))) ∧
      Nontrivial (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz (Set.Icc (-1 : ℝ) 1)) ∧
      Nontrivial (StrongDual ℂ
        (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz (Set.Icc (-1 : ℝ) 1))) ∧
      IsFrechetSpace ℂ (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz (Set.Icc (-1 : ℝ) 1)) ∧
      IsNuclearSpace ℂ (StrongDual ℂ (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz
        (Set.Icc (-1 : ℝ) 1))) ∧
      MontelSpace ℂ (StrongDual ℂ (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz
        (Set.Icc (-1 : ℝ) 1))) := by
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hI_ord : I.OrdConnected := Set.ordConnected_Icc
  have hI_ne : I.Nonempty := ⟨0, by norm_num [I]⟩
  let u₀ : SchwartzPos := SchwartzPos.ofTestFunctionPosCLM TestFunctionPos.unitBump
  have hu0 : (0 : SchwartzPos) (1 : ℝ≥0ˣ) = 0 := rfl
  have hu₀ : u₀ ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (1 : ℝ≥0ˣ)
    rw [hu0] at h1
    simp [u₀] at h1
  let e₀ : ExpSchwartzPos I := ExpSchwartzPos.ofTestFunctionPosCLM I TestFunctionPos.unitBump
  have he0 : (0 : ExpSchwartzPos I) (1 : ℝ≥0ˣ) = 0 := rfl
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (1 : ℝ≥0ˣ)
    rw [he0] at h1
    simp [e₀] at h1
  let d₀ : HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I :=
    (expDecayEquivExpSchwartz I).symm (ExpSchwartzPos.expCLE I e₀)
  have hd₀ : d₀ ≠ 0 := fun h ↦ he₀ (by
    apply (ExpSchwartzPos.expCLE I).injective
    apply (expDecayEquivExpSchwartz I).symm.injective
    simpa [d₀] using h)
  have hφ_sp : SchwartzPos.evalCLM (1 : ℝ≥0ˣ) ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h u₀
    simp [u₀] at h1
  have hφ_ep : ExpSchwartzPos.evalCLM hI_ne (1 : ℝ≥0ˣ) ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h e₀
    simp [e₀] at h1
  let toExpPos : HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I →L[ℂ] ExpSchwartzPos I :=
    (ExpSchwartzPos.expCLE I).symm.toContinuousLinearMap.comp
      (expDecayEquivExpSchwartz I).toContinuousLinearMap
  let φ_ed : StrongDual ℂ (HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz I) :=
    (ExpSchwartzPos.evalCLM hI_ne (1 : ℝ≥0ˣ)).comp toExpPos
  have hφ_ed : φ_ed ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h d₀
    have hd1 : toExpPos d₀ = e₀ := by
      change (ExpSchwartzPos.expCLE I).symm
        ((expDecayEquivExpSchwartz I) ((expDecayEquivExpSchwartz I).symm
          (ExpSchwartzPos.expCLE I e₀))) = e₀
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    simp only [φ_ed, ContinuousLinearMap.comp_apply, hd1, ExpSchwartzPos.evalCLM_apply,
      zero_apply] at h1
    simp [e₀] at h1
  refine ⟨⟨⟨u₀, 0, hu₀⟩⟩, ⟨⟨SchwartzPos.evalCLM 1, 0, hφ_sp⟩⟩,
    ⟨⟨e₀, 0, he₀⟩⟩, ⟨⟨ExpSchwartzPos.evalCLM hI_ne 1, 0, hφ_ep⟩⟩,
    ⟨⟨d₀, 0, hd₀⟩⟩, ⟨⟨φ_ed, 0, hφ_ed⟩⟩,
    HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.isFrechetSpace_of_ordConnected hI_ord hI_ne,
    HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.strongDual_isNuclearSpace_of_ordConnected
      hI_ord hI_ne,
    HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.strongDual_montelSpace_of_ordConnected
      hI_ord hI_ne⟩

end SchwartzBruhat
