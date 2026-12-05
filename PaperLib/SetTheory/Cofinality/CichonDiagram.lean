module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Order.Filter.Tukey.RelationalSystem
public import PaperLib.SetTheory.Cofinality.CichonHausdorffGap
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Regular

import PaperLib.SetTheory.Descriptive.BaireCantorEmbedding
import PaperLib.Topology.SelectionPrinciples.BaireCardinals
import PaperLib.Topology.SelectionPrinciples.Bartoszynski
import PaperLib.Topology.SelectionPrinciples.ContinuumCardinals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Cofinal
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.GDelta.Basic
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Instances.CantorSpace

/-!
# Cichoń's Diagram: Vojtáš Galois–Tukey Duality, Rothberger, Miller–Truss, and Bartoszyński

Develops Vojtáš's Galois–Tukey duality (`tukeyGaloisMorphism_dualNormInequality`) on canonical
`PaperLib.Order.RelSys`, regularity of `add(𝓘)`, Rothberger's inequalities, Miller–Truss's
theorems (`addMeager_eq_minBoundingCovMeager` and `cofMeager_eq_maxDominatingNonMeager`),
Bartoszyński's inequalities via $2^{3n+5}$-slaloms, and `cichonDiagram_bartoszynskiMiller_order`
under standard Lean axioms.
-/

public section

open Filter Set Cardinal MeasureTheory
open scoped Cardinal Topology ENNReal

namespace PaperLib.SetTheory.CichonDiagram

open Computability (fairCoinBitMeasure fairCoinMeasure)

/-! ### Section 1: Vojtáš Galois–Tukey Connections and σ-Ideal Regularity -/

section GaloisTukey

universe u₁ v₁ u₂ v₂

/-- **Vojtáš Galois–Tukey dual norm inequality**: a Tukey morphism
`R₁.IsTukeyMorphism R₂ ψMinus ψPlus` gives `R₁.dfrak ≤ R₂.dfrak` and
`R₂.bfrak ≤ R₁.bfrak`, together with the dualized bounds on `R₁.dual` and `R₂.dual`. -/
theorem tukeyGaloisMorphism_dualNormInequality {X₁ : Type u₁} {Y₁ : Type v₁}
    {X₂ : Type u₂} {Y₂ : Type v₂}
    {R₁ : PaperLib.Order.RelSys X₁ Y₁} {R₂ : PaperLib.Order.RelSys X₂ Y₂}
    {ψMinus : X₁ → X₂} {ψPlus : Y₂ → Y₁} (h : R₁.IsTukeyMorphism R₂ ψMinus ψPlus)
    (hR₁ : ∀ y : Y₁, ∃ x : X₁, ¬ R₁.rel x y) (hR₂ : ∀ x : X₂, ∃ y : Y₂, R₂.rel x y) :
    Cardinal.lift.{max u₂ v₂} R₁.dfrak ≤ Cardinal.lift.{max u₁ v₁} R₂.dfrak ∧
      Cardinal.lift.{max u₁ v₁} R₂.bfrak ≤ Cardinal.lift.{max u₂ v₂} R₁.bfrak ∧
      Cardinal.lift.{max u₁ v₁} R₂.dual.dfrak ≤ Cardinal.lift.{max u₂ v₂} R₁.dual.dfrak ∧
      Cardinal.lift.{max u₂ v₂} R₁.dual.bfrak ≤ Cardinal.lift.{max u₁ v₁} R₂.dual.bfrak :=
  have hle : R₁.TukeyLe R₂ := ⟨ψMinus, ψPlus, h⟩
  have hd := PaperLib.Order.RelSys.lift_dfrak_le_of_tukeyLe hle hR₂
  have hb := PaperLib.Order.RelSys.lift_bfrak_le_of_tukeyLe hle hR₁
  ⟨hd, hb, by simpa [PaperLib.Order.RelSys.dfrak_dual_eq_bfrak] using hb,
    by simpa [PaperLib.Order.RelSys.bfrak_dual_eq_dfrak] using hd⟩

end GaloisTukey

section IdealSystems
universe u
/-- Additivity `add(I)` of an ideal `I` of subsets of `X`. -/
@[expose] noncomputable def idealAdd {X : Type u} (I : Order.Ideal (Set X)) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 ∉ I ∧ #𝒜 = κ}

/-- Definitional unfolding of `PaperLib.SetTheory.CichonDiagram.idealAdd`. -/
theorem idealAdd_def {X : Type u} (I : Order.Ideal (Set X)) : idealAdd I =
    sInf {κ : Cardinal.{u} | ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 ∉ I ∧ #𝒜 = κ} := rfl

/-- Covering number `cov(I)` of an ideal `I` of subsets of `X`. -/
@[expose] noncomputable def idealCov {X : Type u} (I : Order.Ideal (Set X)) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ}

/-- Definitional unfolding of `PaperLib.SetTheory.CichonDiagram.idealCov`. -/
theorem idealCov_def {X : Type u} (I : Order.Ideal (Set X)) : idealCov I =
    sInf {κ : Cardinal.{u} |
      ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ} := rfl

/-- Uniformity `non(I)` of an ideal `I` of subsets of `X`. -/
@[expose] noncomputable def idealNon {X : Type u} (I : Order.Ideal (Set X)) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ A : Set X, A ∉ I ∧ #A = κ}

/-- Definitional unfolding of `PaperLib.SetTheory.CichonDiagram.idealNon`. -/
theorem idealNon_def {X : Type u} (I : Order.Ideal (Set X)) :
    idealNon I = sInf {κ : Cardinal.{u} | ∃ A : Set X, A ∉ I ∧ #A = κ} := rfl

/-- Cofinality `cof(I)` of an ideal `I` of subsets of `X`. -/
@[expose] noncomputable def idealCof {X : Type u} (I : Order.Ideal (Set X)) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} |
    ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ (∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = κ}

/-- Definitional unfolding of `PaperLib.SetTheory.CichonDiagram.idealCof`. -/
theorem idealCof_def {X : Type u} (I : Order.Ideal (Set X)) : idealCof I = sInf {κ : Cardinal.{u} |
    ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ (∀ A ∈ I, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = κ} := rfl

/-- Relational system `(X, I, ∈)` whose `dfrak`/`bfrak` are `cov(I)` and `non(I)`. -/
@[expose] def covRelSystem {X : Type u} (I : Order.Ideal (Set X)) : PaperLib.Order.RelSys X I :=
  PaperLib.Order.RelSys.ofRel fun x A ↦ x ∈ A.1

/-- Relational system `(I, I, ⊆)` whose `dfrak`/`bfrak` are `cof(I)` and `add(I)`. -/
@[expose] def cofRelSystem {X : Type u} (I : Order.Ideal (Set X)) : PaperLib.Order.RelSys I I :=
  PaperLib.Order.RelSys.ofRel fun A B ↦ A.1 ⊆ B.1

/-- Relational system `(ℕ → ℕ, ℕ → ℕ, ≤*)` whose `dfrak`/`bfrak` are `𝔡` and `𝔟`. -/
@[expose] def domRelSystem : PaperLib.Order.RelSys (ℕ → ℕ) (ℕ → ℕ) :=
  PaperLib.Order.RelSys.ofRel fun f g ↦ f ≤ᶠ[Filter.atTop] g

private lemma covRelSystem_bounded {X : Type u} {I : Order.Ideal (Set X)}
    (hsing : ∀ x : X, ({x} : Set X) ∈ I) : ∀ x : X, ∃ A : I, (covRelSystem I).rel x A :=
  fun x ↦ ⟨⟨{x}, hsing x⟩, rfl⟩

private lemma covRelSystem_unbounded {X : Type u} {I : Order.Ideal (Set X)}
    (hI : I.IsProper) : ∀ A : I, ∃ x : X, ¬ (covRelSystem I).rel x A := fun A ↦ by
  by_contra hnot; push Not at hnot
  exact hI.ne_top (top_le_iff.mp fun B _ ↦
    I.lower ((Set.eq_univ_iff_forall (s := A.1)).mpr hnot ▸ Set.subset_univ B) A.2)

private lemma cofRelSystem_bounded {X : Type u} (I : Order.Ideal (Set X)) :
    ∀ A : I, ∃ B : I, (cofRelSystem I).rel A B := fun A ↦ ⟨A, Subset.rfl⟩

private lemma cofRelSystem_unbounded {X : Type u} {I : Order.Ideal (Set X)}
    (hI : I.IsProper) (hsing : ∀ x : X, ({x} : Set X) ∈ I) :
    ∀ B : I, ∃ A : I, ¬ (cofRelSystem I).rel A B := fun B ↦
  let ⟨x, hx⟩ := covRelSystem_unbounded hI B; ⟨⟨{x}, hsing x⟩, fun hsub ↦ hx (hsub rfl)⟩

private theorem mk_ideal_subset_eq {X : Type u} (I : Order.Ideal (Set X)) (𝒜 : Set (Set X))
    (h𝒜 : ∀ A ∈ 𝒜, A ∈ I) : #{A : I | A.1 ∈ 𝒜} = #𝒜 :=
  Cardinal.eq.mpr ⟨Equiv.ofBijective (fun A ↦ ⟨A.1.1, A.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : 𝒜 → Set X) h)),
      fun ⟨A, hA⟩ ↦ ⟨⟨⟨A, h𝒜 A hA⟩, hA⟩, rfl⟩⟩⟩

theorem covRelSystem_dfrak {X : Type u} (I : Order.Ideal (Set X)) :
    (covRelSystem I).dfrak = idealCov I := by
  rw [PaperLib.Order.RelSys.dfrak_def]; unfold idealCov; congr 1; ext κ; constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨Subtype.val '' F, fun _ ⟨A, _, h⟩ ↦ h ▸ A.2, Set.eq_univ_iff_forall.mpr fun x ↦
      let ⟨A, hAF, hx⟩ := hF x; ⟨A.1, ⟨A, hAF, rfl⟩, hx⟩,
      by simpa using Cardinal.mk_image_eq Subtype.val_injective⟩
  · rintro ⟨𝒜, h𝒜I, hcov, rfl⟩
    refine ⟨{A : I | A.1 ∈ 𝒜}, fun x ↦ ?_, by simpa using mk_ideal_subset_eq I 𝒜 h𝒜I⟩
    have ⟨A, hA, hx⟩ := mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x); exact ⟨⟨A, h𝒜I A hA⟩, hA, hx⟩

theorem covRelSystem_bfrak {X : Type u} (I : Order.Ideal (Set X)) :
    (covRelSystem I).bfrak = idealNon I := by
  rw [PaperLib.Order.RelSys.bfrak_def]; unfold idealNon; congr 1; ext κ
  constructor <;> rintro ⟨S, hS, rfl⟩
  exacts [⟨S, fun hSI ↦ hS ⟨⟨S, hSI⟩, fun _ hx ↦ hx⟩, by simp⟩,
    ⟨S, fun ⟨A, hA⟩ ↦ hS (I.lower (fun _ hx ↦ hA _ hx) A.2), by simp⟩]

theorem cofRelSystem_dfrak {X : Type u} (I : Order.Ideal (Set X)) :
    (cofRelSystem I).dfrak = idealCof I := by
  rw [PaperLib.Order.RelSys.dfrak_def]; unfold idealCof; congr 1; ext κ; constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨Subtype.val '' F, fun _ ⟨A, _, h⟩ ↦ h ▸ A.2, fun A hAI ↦
      let ⟨B, hB, hAB⟩ := hF ⟨A, hAI⟩; ⟨B.1, ⟨B, hB, rfl⟩, hAB⟩,
      by simpa using Cardinal.mk_image_eq Subtype.val_injective⟩
  · rintro ⟨𝒜, h𝒜I, hcof, rfl⟩
    exact ⟨{A : I | A.1 ∈ 𝒜}, fun A ↦ let ⟨B, hB, hAB⟩ := hcof A.1 A.2; ⟨⟨B, h𝒜I B hB⟩, hB, hAB⟩,
      by simpa using mk_ideal_subset_eq I 𝒜 h𝒜I⟩

theorem cofRelSystem_bfrak {X : Type u} (I : Order.Ideal (Set X)) :
    (cofRelSystem I).bfrak = idealAdd I := by
  rw [PaperLib.Order.RelSys.bfrak_def]; unfold idealAdd; congr 1; ext κ; constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨Subtype.val '' F, fun _ ⟨A, _, h⟩ ↦ h ▸ A.2, fun hUI ↦
      hF ⟨⟨⋃₀ (Subtype.val '' F), hUI⟩, fun A hAF ↦ Set.subset_sUnion_of_mem ⟨A, hAF, rfl⟩⟩,
      by simpa using Cardinal.mk_image_eq Subtype.val_injective⟩
  · rintro ⟨𝒜, h𝒜I, hUnot, rfl⟩
    exact ⟨{A : I | A.1 ∈ 𝒜}, fun ⟨B, hB⟩ ↦
      hUnot (I.lower (Set.sUnion_subset fun A hA ↦ hB ⟨A, h𝒜I A hA⟩ hA) B.2),
      by simpa using mk_ideal_subset_eq I 𝒜 h𝒜I⟩

theorem domRelSystem_dfrak : domRelSystem.dfrak = Cardinal.dominatingNumber := by
  rw [PaperLib.Order.RelSys.dfrak_def, Cardinal.dominatingNumber_def,
    Cardinal.dominatingSeqCards_def]
  congr 1; ext κ; constructor <;> rintro ⟨D, hD, rfl⟩
  exacts [⟨D, Topology.isDominatingSeq_iff_le.mpr hD, by simp⟩,
    ⟨D, Topology.isDominatingSeq_iff_le.mp hD, by simp⟩]

theorem domRelSystem_bfrak : domRelSystem.bfrak = Cardinal.boundingNumber := by
  rw [PaperLib.Order.RelSys.bfrak_def, Cardinal.boundingNumber_eq_sInf_unboundedSeqCards,
    Cardinal.unboundedSeqCards_def]
  congr 1; ext κ; constructor <;> rintro ⟨B, hB, rfl⟩
  exacts [⟨B, fun hbd ↦ let ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp hbd; hB ⟨g, hg⟩,
      by simp⟩, ⟨B, fun ⟨g, hg⟩ ↦ hB (Topology.isEventuallyBoundedSeq_iff.mpr ⟨g, hg⟩), by simp⟩]

/-- **Regularity of `add(𝓘)`** for any proper $\sigma$-ideal `I` containing singletons. -/
theorem idealAdd_isRegular {X : Type u} {I : Order.Ideal (Set X)} (hI : I.IsProper)
    (hsing : ∀ x : X, ({x} : Set X) ∈ I)
    (hσ : ∀ 𝒜 : Set (Set X), 𝒜.Countable → (∀ A ∈ 𝒜, A ∈ I) → ⋃₀ 𝒜 ∈ I) :
    (idealAdd I).IsRegular := by
  classical
  have hsing_u : ⋃₀ (I : Set (Set X)) ∉ I := fun h ↦ hI.ne_top (top_le_iff.mp fun A _ ↦
    I.lower (Set.subset_univ A)
      ((Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_sUnion.mpr ⟨{x}, hsing x, rfl⟩) ▸ h))
  let S₀ : Set Cardinal.{u} :=
    {c : Cardinal.{u} | ∃ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, A ∈ I) ∧ ⋃₀ 𝒜 ∉ I ∧ #𝒜 = c}
  have hne : S₀.Nonempty := ⟨#(I : Set (Set X)), (I : Set (Set X)), fun _ h ↦ h, hsing_u, rfl⟩
  have hκ_inf : ℵ₀ ≤ idealAdd I := le_csInf hne fun _ ⟨𝒜, h𝒜, hnot, hc⟩ ↦ hc ▸ by_contra fun hlt ↦
    hnot (hσ 𝒜 (Cardinal.le_aleph0_iff_set_countable.mp (not_le.mp hlt).le) h𝒜)
  refine ⟨hκ_inf, ?_⟩; by_contra hlt; push Not at hlt
  obtain ⟨𝒜, h𝒜, hUnot, h𝒜c⟩ := csInf_mem hne; change #𝒜 = idealAdd I at h𝒜c
  obtain ⟨e⟩ := Cardinal.eq.mp (show #𝒜 = #(idealAdd I).ord.ToType by
    rw [h𝒜c, Cardinal.mk_toType, Cardinal.card_ord])
  obtain ⟨S, hScof, hScard⟩ := Order.exists_cof_eq (α := (idealAdd I).ord.ToType)
  let 𝒜s : (idealAdd I).ord.ToType → Set (Set X) := fun s ↦ {A | ∃ hA : A ∈ 𝒜, e ⟨A, hA⟩ ≤ s}
  have h𝒜s_mem : ∀ s, ⋃₀ 𝒜s s ∈ I := fun s ↦ by_contra fun hnot ↦
    not_le_of_gt ((Cardinal.mk_le_of_injective
      (f := fun x : 𝒜s s ↦ (⟨e ⟨x.1, x.2.choose⟩, x.2.choose_spec⟩ : Set.Iic s)) fun _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : 𝒜 → Set X) (e.injective (congrArg Subtype.val h))))
      |>.trans_lt <| ((Cardinal.mk_le_mk_of_subset fun _ hx ↦ Set.mem_insert_iff.mpr
        (eq_or_lt_of_le (Set.mem_Iic.mp hx))).trans Cardinal.mk_insert_le).trans_lt
        (Cardinal.add_lt_of_lt hκ_inf (show #(Set.Iio s) < idealAdd I by
          simpa [Cardinal.mk_toType, Cardinal.card_ord] using
            Cardinal.mk_Iio_lt s (by simp [Cardinal.mk_toType, Cardinal.card_ord]))
          (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ_inf)))
      (csInf_le (OrderBot.bddBelow S₀) ⟨𝒜s s, fun A ⟨hA, _⟩ ↦ h𝒜 A hA, hnot, rfl⟩)
  let ℬ : Set (Set X) := Set.range fun s : S ↦ ⋃₀ 𝒜s s.1
  have hℬ_mem : ⋃₀ ℬ ∈ I := by_contra fun hnot ↦
    not_le_of_gt (Cardinal.mk_range_le.trans_lt
      ((hScard.symm ▸ (Ordinal.cof_toType (idealAdd I).ord).symm) ▸ hlt))
      (csInf_le (OrderBot.bddBelow S₀) ⟨ℬ, by rintro _ ⟨s, rfl⟩; exact h𝒜s_mem s.1, hnot, rfl⟩)
  exact hUnot (I.lower (Set.sUnion_subset fun A hA ↦
    let ⟨s, hsS, hle⟩ := hScof (e ⟨A, hA⟩)
    (Set.subset_sUnion_of_mem (show A ∈ 𝒜s s from ⟨hA, hle⟩)).trans
      (Set.subset_sUnion_of_mem (show ⋃₀ 𝒜s s ∈ ℬ from ⟨⟨s, hsS⟩, rfl⟩))) hℬ_mem)

theorem addMeager_isRegular : Cichon.Baire.addMeager.IsRegular :=
  Cichon.Baire.addMeager_def ▸ idealAdd_isRegular ⟨fun htop ↦
    PaperLib.Cardinal.Baire.not_isMeagre_univ_baire
      (Cichon.Baire.mem_meagerIdeal_iff.mp (by rw [← SetLike.mem_coe, htop]; trivial))⟩
    (fun _ ↦ Cichon.Baire.mem_meagerIdeal_iff.mpr
      (PaperLib.Cardinal.Baire.isNowhereDense_of_isCompact_baire isCompact_singleton).isMeagre)
    Cichon.Baire.isSigmaIdeal_meagerIdeal

theorem addNull_isRegular : Cichon.Lebesgue.addNull.IsRegular :=
  Cichon.Lebesgue.addNull_def ▸ idealAdd_isRegular ⟨fun htop ↦ by
    have h0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) = 0 := MeasureTheory.measure_mono_null
      (Set.subset_univ _)
      (Cichon.Lebesgue.mem_nullIdeal_iff.mp (by rw [← SetLike.mem_coe, htop]; trivial))
    rw [Real.volume_Ioo] at h0; norm_num at h0⟩
    (fun x ↦ Cichon.Lebesgue.mem_nullIdeal_iff.mpr (MeasureTheory.measure_singleton x))
    Cichon.Lebesgue.isSigmaIdeal_nullIdeal
end IdealSystems

/-! ### Section 2: Topological Meager Transfer and Lebesgue/Cantor Measure Bridge -/
section Transfer
universe u
private theorem baireCovMeager_eq_covMeager :
    PaperLib.Cardinal.Baire.covMeager = Cardinal.covMeager := by
  rw [PaperLib.Cardinal.Baire.covMeager_def, Cardinal.covMeager_eq_sInf_baire]
  congr 1; ext κ; constructor
  · rintro ⟨𝒞, rfl, hM, hc⟩; exact ⟨𝒞, ⟨hM, hc⟩, rfl⟩
  · rintro ⟨𝒞, ⟨hM, hc⟩, rfl⟩; exact ⟨𝒞, rfl, hM, hc⟩

/-- The ideal of meager subsets of a topological space `X`. -/
@[expose] def meagerIdealOf (X : Type u) [TopologicalSpace X] : Order.Ideal (Set X) where
  carrier := {M : Set X | IsMeagre M}
  lower' _ _ hsub hM := hM.mono hsub
  nonempty' := ⟨∅, IsMeagre.empty⟩
  directed' A hA B hB := ⟨A ∪ B, hA.union hB, Set.subset_union_left, Set.subset_union_right⟩

@[simp] theorem mem_meagerIdealOf_iff {X : Type u} [TopologicalSpace X] {M : Set X} :
    M ∈ meagerIdealOf X ↔ IsMeagre M := by rfl
section SameUniverseTransfer
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private theorem isMeagre_preimage_homeomorph (e : X ≃ₜ Y) {B : Set Y} (hB : IsMeagre B) :
    IsMeagre (e ⁻¹' B) := by
  rw [show e ⁻¹' B = e.symm '' B from Set.ext fun x ↦ ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by change e x ∈ B; rw [← hyx, e.apply_symm_apply]; exact hy⟩]
  exact e.symm.isInducing.isMeagre_image hB

private theorem meagerIdealOf_isProper (hnot : ¬ IsMeagre (Set.univ : Set X)) :
    (meagerIdealOf X).IsProper :=
  ⟨fun htop ↦ hnot (by rw [← mem_meagerIdealOf_iff, ← SetLike.mem_coe, htop]; trivial)⟩

private theorem ideal_invariants_eq_of_tukey {X Y : Type u} {I : Order.Ideal (Set X)}
    {J : Order.Ideal (Set Y)} (hIp : I.IsProper) (hJp : J.IsProper) (hIs : ∀ x, {x} ∈ I)
    (hJs : ∀ y, {y} ∈ J) (m1 : (covRelSystem I).TukeyLe (covRelSystem J))
    (m2 : (covRelSystem J).TukeyLe (covRelSystem I))
    (f1 : (cofRelSystem I).TukeyLe (cofRelSystem J))
    (f2 : (cofRelSystem J).TukeyLe (cofRelSystem I)) :
    idealAdd I = idealAdd J ∧ idealCov I = idealCov J ∧
      idealNon I = idealNon J ∧ idealCof I = idealCof J := by
  have c1 := PaperLib.Order.RelSys.dfrak_le_of_tukeyLe m1 (covRelSystem_bounded hJs)
  have c2 := PaperLib.Order.RelSys.dfrak_le_of_tukeyLe m2 (covRelSystem_bounded hIs)
  have n1 := PaperLib.Order.RelSys.bfrak_le_of_tukeyLe m1 (covRelSystem_unbounded hIp)
  have n2 := PaperLib.Order.RelSys.bfrak_le_of_tukeyLe m2 (covRelSystem_unbounded hJp)
  have k1 := PaperLib.Order.RelSys.dfrak_le_of_tukeyLe f1 (cofRelSystem_bounded _)
  have k2 := PaperLib.Order.RelSys.dfrak_le_of_tukeyLe f2 (cofRelSystem_bounded _)
  have a1 := PaperLib.Order.RelSys.bfrak_le_of_tukeyLe f1 (cofRelSystem_unbounded hIp hIs)
  have a2 := PaperLib.Order.RelSys.bfrak_le_of_tukeyLe f2 (cofRelSystem_unbounded hJp hJs)
  simp only [covRelSystem_dfrak, covRelSystem_bfrak, cofRelSystem_dfrak, cofRelSystem_bfrak]
    at c1 c2 n1 n2 k1 k2 a1 a2
  exact ⟨a2.antisymm a1, c1.antisymm c2, n2.antisymm n1, k1.antisymm k2⟩

theorem meagerIdealOf_invariants_eq_of_homeomorph (e : X ≃ₜ Y)
    (hnotX : ¬ IsMeagre (Set.univ : Set X)) (hsingX : ∀ x : X, IsMeagre ({x} : Set X)) :
    idealAdd (meagerIdealOf X) = idealAdd (meagerIdealOf Y) ∧
      idealCov (meagerIdealOf X) = idealCov (meagerIdealOf Y) ∧
      idealNon (meagerIdealOf X) = idealNon (meagerIdealOf Y) ∧
      idealCof (meagerIdealOf X) = idealCof (meagerIdealOf Y) :=
  have hnotY : ¬ IsMeagre (Set.univ : Set Y) :=
    fun h ↦ hnotX (by simpa using isMeagre_preimage_homeomorph e h)
  have hsingY : ∀ y : Y, IsMeagre ({y} : Set Y) := fun y ↦ by
    simpa [Set.image_singleton, e.apply_symm_apply] using
      e.isInducing.isMeagre_image (hsingX (e.symm y))
  let mc {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ B) :
      (covRelSystem (meagerIdealOf A)).TukeyLe (covRelSystem (meagerIdealOf B)) :=
    ⟨f, fun B ↦ ⟨f ⁻¹' B.1, isMeagre_preimage_homeomorph f B.2⟩, fun _ _ h ↦ h⟩
  let mf {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ B) :
      (cofRelSystem (meagerIdealOf A)).TukeyLe (cofRelSystem (meagerIdealOf B)) :=
    ⟨fun A ↦ ⟨f '' A.1, f.isInducing.isMeagre_image A.2⟩,
      fun B ↦ ⟨f ⁻¹' B.1, isMeagre_preimage_homeomorph f B.2⟩,
      fun _ _ h ↦ Set.image_subset_iff.mp h⟩
  ideal_invariants_eq_of_tukey (meagerIdealOf_isProper hnotX) (meagerIdealOf_isProper hnotY)
    hsingX hsingY (mc e) (mc e.symm) (mf e) (mf e.symm)

theorem meagerIdealOf_invariants_eq_of_isMeagre_compl [BaireSpace X] [Nonempty X]
    {S : Set X} (hSc : IsMeagre Sᶜ) (hsing : ∀ x : X, IsMeagre ({x} : Set X)) :
    idealAdd (meagerIdealOf S) = idealAdd (meagerIdealOf X) ∧
      idealCov (meagerIdealOf S) = idealCov (meagerIdealOf X) ∧
      idealNon (meagerIdealOf S) = idealNon (meagerIdealOf X) ∧
      idealCof (meagerIdealOf S) = idealCof (meagerIdealOf X) := by
  have hd : Dense S := dense_of_mem_residual (by simpa [IsMeagre] using hSc)
  have hnotX : ¬ IsMeagre (Set.univ : Set X) := not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty
  have hnotS : ¬ IsMeagre (Set.univ : Set S) := fun h ↦ hnotX <|
    (((Topology.isMeagre_subtype_iff_image_val hd Set.univ).mp h).union hSc).mono
      fun x _ ↦ (em (x ∈ S)).elim (fun hx ↦ Or.inl ⟨⟨x, hx⟩, trivial, rfl⟩) Or.inr
  have hsingS : ∀ s : S, IsMeagre ({s} : Set S) := fun s ↦
    (Topology.isMeagre_subtype_iff_image_val hd {s}).mpr (by simpa using hsing s.1)
  have hcof1 : (cofRelSystem (meagerIdealOf S)).TukeyLe (cofRelSystem (meagerIdealOf X)) :=
    ⟨fun B ↦ ⟨((↑) : S → X) '' B.1, (Topology.isMeagre_subtype_iff_image_val hd B.1).mp B.2⟩,
      fun A ↦ ⟨((↑) : S → X) ⁻¹' A.1, Topology.isMeagre_preimage_subtype_val_of_dense hd A.2⟩,
      fun _ _ h ↦ Set.image_subset_iff.mp h⟩
  have hcof2 : (cofRelSystem (meagerIdealOf X)).TukeyLe (cofRelSystem (meagerIdealOf S)) :=
    ⟨fun A ↦ ⟨((↑) : S → X) ⁻¹' A.1, Topology.isMeagre_preimage_subtype_val_of_dense hd A.2⟩,
      fun B ↦ ⟨(((↑) : S → X) '' B.1) ∪ Sᶜ,
        ((Topology.isMeagre_subtype_iff_image_val hd B.1).mp B.2).union hSc⟩,
      fun _ _ h x hxA ↦ (em (x ∈ S)).elim (fun hxS ↦ Or.inl ⟨⟨x, hxS⟩, h hxA, rfl⟩) Or.inr⟩
  have hcov_m : (covRelSystem (meagerIdealOf S)).TukeyLe (covRelSystem (meagerIdealOf X)) :=
    ⟨Subtype.val, fun A ↦ ⟨((↑) : S → X) ⁻¹' A.1,
      Topology.isMeagre_preimage_subtype_val_of_dense hd A.2⟩, fun _ _ h ↦ h⟩
  have hc1 := cofRelSystem_dfrak (meagerIdealOf S) ▸ cofRelSystem_dfrak (meagerIdealOf X) ▸
    PaperLib.Order.RelSys.dfrak_le_of_tukeyLe hcof1 (cofRelSystem_bounded _)
  have hc2 := cofRelSystem_dfrak (meagerIdealOf X) ▸ cofRelSystem_dfrak (meagerIdealOf S) ▸
    PaperLib.Order.RelSys.dfrak_le_of_tukeyLe hcof2 (cofRelSystem_bounded _)
  have ha1 := cofRelSystem_bfrak (meagerIdealOf X) ▸ cofRelSystem_bfrak (meagerIdealOf S) ▸
    PaperLib.Order.RelSys.bfrak_le_of_tukeyLe hcof1
      (cofRelSystem_unbounded (meagerIdealOf_isProper hnotS) hsingS)
  have ha2 := cofRelSystem_bfrak (meagerIdealOf S) ▸ cofRelSystem_bfrak (meagerIdealOf X) ▸
    PaperLib.Order.RelSys.bfrak_le_of_tukeyLe hcof2
      (cofRelSystem_unbounded (meagerIdealOf_isProper hnotX) hsing)
  have hv1 := covRelSystem_dfrak (meagerIdealOf S) ▸ covRelSystem_dfrak (meagerIdealOf X) ▸
    PaperLib.Order.RelSys.dfrak_le_of_tukeyLe hcov_m (covRelSystem_bounded hsing)
  have hn1 := covRelSystem_bfrak (meagerIdealOf X) ▸ covRelSystem_bfrak (meagerIdealOf S) ▸
    PaperLib.Order.RelSys.bfrak_le_of_tukeyLe hcov_m
      (covRelSystem_unbounded (meagerIdealOf_isProper hnotS))
  have hn2 : idealNon (meagerIdealOf S) ≤ idealNon (meagerIdealOf X) := by
    unfold idealNon
    refine le_csInf ⟨#(Set.univ : Set X), Set.univ, fun h ↦ hnotX (by simpa using h), rfl⟩ ?_
    rintro _ ⟨A, hAnot, rfl⟩
    have hpre_not : ((↑) : S → X) ⁻¹' A ∉ meagerIdealOf S := fun hpre ↦ hAnot <|
      mem_meagerIdealOf_iff.mpr ((((Topology.isMeagre_subtype_iff_image_val hd _).mp hpre).union
        hSc).mono fun x hx ↦ (em (x ∈ S)).elim (fun h ↦ Or.inl ⟨⟨x, h⟩, hx, rfl⟩) Or.inr)
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨_, hpre_not, rfl⟩) (Cardinal.mk_le_of_injective
      (f := fun x : ((↑) : S → X) ⁻¹' A ↦ (⟨x.1.1, x.2⟩ : A))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : A → X) h)))
  have hv2 : idealCov (meagerIdealOf X) ≤ idealCov (meagerIdealOf S) := by
    unfold idealCov
    refine le_csInf ⟨#(Set.range fun s : S ↦ ({s} : Set S)), Set.range fun s : S ↦ ({s} : Set S),
      by rintro _ ⟨s, rfl⟩; exact mem_meagerIdealOf_iff.mpr (hsingS s),
      Set.eq_univ_iff_forall.mpr fun s ↦ ⟨{s}, ⟨s, rfl⟩, rfl⟩, rfl⟩ ?_
    rintro _ ⟨ℬ, hℬM, hBcov, rfl⟩
    let 𝒜 : Set (Set X) := insert Sᶜ (((Set.image ((↑) : S → X))) '' ℬ)
    have h𝒜M : ∀ A ∈ 𝒜, A ∈ meagerIdealOf X := fun A hA ↦ hA.elim (· ▸ hSc)
      fun ⟨B, hBℬ, h⟩ ↦ h ▸ (Topology.isMeagre_subtype_iff_image_val hd B).mp (hℬM B hBℬ)
    have h𝒜cov : ⋃₀ 𝒜 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ (em (x ∈ S)).elim
      (fun hxS ↦ let ⟨B, hBℬ, hxB⟩ := Set.mem_sUnion.mp (hBcov.symm ▸ Set.mem_univ (⟨x, hxS⟩ : S))
        Set.mem_sUnion.mpr ⟨_, Set.mem_insert_of_mem _ ⟨B, hBℬ, rfl⟩, ⟨x, hxS⟩, hxB, rfl⟩)
      fun hxS ↦ Set.mem_sUnion.mpr ⟨Sᶜ, Set.mem_insert _ _, hxS⟩
    have h𝒜inf : ℵ₀ ≤ #𝒜 := by_contra fun hlt ↦ hnotX (h𝒜cov ▸ Set.sUnion_eq_biUnion ▸
      isMeagre_biUnion (Cardinal.le_aleph0_iff_set_countable.mp (not_le.mp hlt).le) h𝒜M)
    have hle1 : #𝒜 ≤ #ℬ + 1 := Cardinal.mk_insert_le.trans (add_le_add Cardinal.mk_image_le le_rfl)
    have hBinf : ℵ₀ ≤ #ℬ := by_contra fun hfin ↦ not_le_of_gt (lt_of_lt_of_le
      (Cardinal.add_lt_aleph0 (not_le.mp hfin) Cardinal.one_lt_aleph0) h𝒜inf) hle1
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨𝒜, h𝒜M, h𝒜cov, rfl⟩)
      (hle1.trans_eq (Cardinal.add_one_of_aleph0_le hBinf))
  exact ⟨ha2.antisymm ha1, hv1.antisymm hv2, hn2.antisymm hn1, hc1.antisymm hc2⟩
end SameUniverseTransfer
/-- The ideal of `Computability.fairCoinMeasure`-null subsets of Cantor space `ℕ → Bool`. -/
@[expose] def cantorNullIdeal : Order.Ideal (Set (ℕ → Bool)) where
  carrier := {N : Set (ℕ → Bool) | fairCoinMeasure N = 0}
  lower' _ _ hsub hN := MeasureTheory.measure_mono_null hsub hN
  nonempty' := ⟨∅, MeasureTheory.measure_empty⟩
  directed' A hA B hB :=
    ⟨A ∪ B, MeasureTheory.measure_union_null hA hB, Set.subset_union_left, Set.subset_union_right⟩

@[simp] theorem mem_cantorNullIdeal_iff {N : Set (ℕ → Bool)} :
    N ∈ cantorNullIdeal ↔ fairCoinMeasure N = 0 := by rfl

private lemma fairCoinMeasure_pi (s : Finset ℕ) (t : ℕ → Set Bool) :
    fairCoinMeasure (Set.pi s t) = ∏ i ∈ s, fairCoinBitMeasure (t i) :=
  Computability.fairCoinMeasure_def ▸ Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete

private lemma isMeagre_countable_cantor {S : Set (ℕ → Bool)} (hS : S.Countable) : IsMeagre S := by
  have hsing : ∀ x : ℕ → Bool, IsMeagre ({x} : Set (ℕ → Bool)) := fun x ↦ IsNowhereDense.isMeagre <|
    (isClosed_singleton : IsClosed ({x} : Set (ℕ → Bool))).isNowhereDense_iff.mpr <|
      Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        obtain ⟨U, hUsub, hUo, hyU⟩ := mem_interior.mp hy
        obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hUo y hyU
        let N := I.sup _root_.id + 1; let z : ℕ → Bool := fun n ↦ if n = N then !x N else y n
        have hN : z N = x N := congrFun (hUsub <| hsub fun i hi ↦ by
          have hiN : i ≠ N := ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := _root_.id) hi))
          simpa [z, hiN] using (ht i hi).2) N
        dsimp only [z] at hN; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hN
        cases hxN : x N <;> simp [hxN] at hN
  exact Set.biUnion_of_singleton S ▸ isMeagre_biUnion hS fun x _ ↦ hsing x

private def measureNullIdeal {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) :
    Order.Ideal (Set Ω) where
  carrier := {N | μ N = 0}
  lower' _ _ hsub hN := MeasureTheory.measure_mono_null hsub hN
  nonempty' := ⟨∅, MeasureTheory.measure_empty⟩
  directed' _ hA _ hB :=
    ⟨_, MeasureTheory.measure_union_null hA hB, Set.subset_union_left, Set.subset_union_right⟩

private lemma nullIdeal_invariants_eq_lebesgue {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    idealAdd (measureNullIdeal μ) = Cichon.Lebesgue.addNull ∧
      idealCov (measureNullIdeal μ) = Cichon.Lebesgue.covNull ∧
      idealNon (measureNullIdeal μ) = Cardinal.lebesgueNonNullNumber ∧
      idealCof (measureNullIdeal μ) = Cichon.Lebesgue.cofNull := by
  let Iμ := measureNullIdeal μ; let Iu := measureNullIdeal (volume : Measure unitInterval)
  let Ir := Cichon.Lebesgue.nullIdeal
  have hprop_prob : ∀ {Α : Type} [MeasurableSpace Α] (ν : Measure Α) [IsProbabilityMeasure ν],
      (measureNullIdeal ν).IsProper := fun ν ↦ ⟨fun htop ↦ (by simp : ν Set.univ ≠ 0)
    (by change Set.univ ∈ measureNullIdeal ν; rw [← SetLike.mem_coe, htop]; trivial)⟩
  have hprop_r : Ir.IsProper := ⟨fun htop ↦ by
    have h0 : volume (Set.Ioo (0 : ℝ) 1) = 0 := measure_mono_null (Set.subset_univ _)
      (Cichon.Lebesgue.mem_nullIdeal_iff.mp (by rw [← SetLike.mem_coe, htop]; trivial))
    rw [Real.volume_Ioo] at h0; norm_num at h0⟩
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval μ
  have hpre_f : ∀ B : Iu, μ (f ⁻¹' toMeasurable volume B.1) = 0 := fun B ↦ by
    rw [hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      MeasureTheory.measure_toMeasurable]; exact B.2
  have hpre_g : ∀ A : Iμ, (volume : Measure unitInterval) (g ⁻¹' toMeasurable μ A.1) = 0 :=
    fun A ↦ by rw [hg.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
      MeasureTheory.measure_toMeasurable]; exact A.2
  have him_u : ∀ A : Iu, MeasureTheory.volume (((↑) : unitInterval → ℝ) '' A.1) = 0 :=
    fun A ↦ unitInterval.volume_apply.symm.trans A.2
  have hpre_u : ∀ B : Ir, (volume : Measure unitInterval) (((↑) : unitInterval → ℝ) ⁻¹' B.1) = 0 :=
    fun B ↦ unitInterval.volume_apply ▸ MeasureTheory.measure_mono_null
      (Set.image_preimage_subset _ _) (Cichon.Lebesgue.mem_nullIdeal_iff.mp B.2)
  let shiftU : Iu → Ir := fun A ↦
    ⟨⋃ n : ℤ, (fun t : ℝ ↦ t + (n : ℝ)) '' (((↑) : unitInterval → ℝ) '' A.1),
      Cichon.Lebesgue.mem_nullIdeal_iff.mpr <| MeasureTheory.measure_iUnion_null fun _ ↦ by
        rw [Set.image_add_right, MeasureTheory.measure_preimage_add_right]; exact him_u A⟩
  obtain ⟨a1, c1, n1, k1⟩ := ideal_invariants_eq_of_tukey (hprop_prob μ) (hprop_prob volume)
    (fun x ↦ MeasureTheory.measure_singleton x) (fun x ↦ MeasureTheory.measure_singleton x)
    ⟨f, fun B ↦ ⟨_, hpre_f B⟩, fun _ _ h ↦ subset_toMeasurable _ _ h⟩
    ⟨g, fun A ↦ ⟨_, hpre_g A⟩, fun _ _ h ↦ subset_toMeasurable _ _ h⟩
    ⟨fun A ↦ ⟨_, hpre_g A⟩, fun B ↦ ⟨_, MeasureTheory.measure_union_null (hpre_f B)
      (ae_iff.mp hgf)⟩, fun A B hsub x hx ↦ (em (g (f x) = x)).elim (fun heq ↦ Or.inl
        (subset_toMeasurable _ _ (hsub (by simpa [heq] using subset_toMeasurable μ A.1 hx))))
        Or.inr⟩
    ⟨fun B ↦ ⟨_, hpre_f B⟩, fun A ↦ ⟨_, MeasureTheory.measure_union_null (hpre_g A)
      (ae_iff.mp hfg)⟩, fun B A hsub y hy ↦ (em (f (g y) = y)).elim (fun heq ↦ Or.inl
        (subset_toMeasurable _ _ (hsub (by simpa [heq] using subset_toMeasurable volume B.1 hy))))
        Or.inr⟩
  obtain ⟨a2, c2, n2, k2⟩ := ideal_invariants_eq_of_tukey (hprop_prob volume) hprop_r
    (fun x ↦ MeasureTheory.measure_singleton x)
    (fun x ↦ Cichon.Lebesgue.mem_nullIdeal_iff.mpr (MeasureTheory.measure_singleton x))
    ⟨Subtype.val, fun B ↦ ⟨_, hpre_u B⟩, fun _ _ h ↦ h⟩
    ⟨fun y ↦ ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, shiftU, fun y _ hy ↦
      Set.mem_iUnion.mpr ⟨⌊y⌋, Int.fract y, ⟨_, hy, rfl⟩, by simp [Int.fract_add_floor]⟩⟩
    ⟨fun A ↦ ⟨_, Cichon.Lebesgue.mem_nullIdeal_iff.mpr (him_u A)⟩,
      fun B ↦ ⟨_, hpre_u B⟩, fun _ _ h ↦ Set.image_subset_iff.mp h⟩
    ⟨fun B ↦ ⟨⋃ n : ℤ, ((↑) : unitInterval → ℝ) ⁻¹' ((fun t : ℝ ↦ t - (n : ℝ)) '' B.1),
        MeasureTheory.measure_iUnion_null fun n ↦ hpre_u ⟨_, Cichon.Lebesgue.mem_nullIdeal_iff.mpr
          (by change MeasureTheory.volume ((fun t : ℝ ↦ t - (n : ℝ)) '' B.1) = 0
              rw [Set.image_sub_right, MeasureTheory.measure_preimage_add_right]
              exact Cichon.Lebesgue.mem_nullIdeal_iff.mp B.2)⟩⟩,
      shiftU, fun B A hsub y hyB ↦ Set.mem_iUnion.mpr ⟨⌊y⌋, Int.fract y,
        ⟨⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩,
          hsub (Set.mem_iUnion.mpr ⟨⌊y⌋, ⟨y, hyB, rfl⟩⟩), rfl⟩, by simp [Int.fract_add_floor]⟩⟩
  have hnon_r : idealNon Ir = Cardinal.lebesgueNonNullNumber := by
    rw [Cardinal.lebesgueNonNullNumber_def, MeasureTheory.Measure.nonNullNumber_def]
    unfold idealNon; congr 1; ext κ; constructor <;> rintro ⟨S, h1, h2⟩
    exacts [⟨S, h2, by simpa [Ir, Cichon.Lebesgue.mem_nullIdeal_iff] using h1⟩,
      ⟨S, by simpa [Ir, Cichon.Lebesgue.mem_nullIdeal_iff] using h2, h1⟩]
  exact ⟨(a1.trans a2).trans (by rw [Cichon.Lebesgue.addNull_def]; rfl),
    (c1.trans c2).trans (by rw [Cichon.Lebesgue.covNull_def]; rfl),
    (n1.trans n2).trans hnon_r, (k1.trans k2).trans (by rw [Cichon.Lebesgue.cofNull_def]; rfl)⟩

/-- Transfer of meager invariants `(add, cov, non, cof)` from `ℕ → ℕ` to `ℕ → Bool` and all four
null invariants `(add, cov, non, cof)` between `Lebesgue.nullIdeal` on `ℝ` and `cantorNullIdeal`
on `ℕ → Bool`. -/
theorem meager_and_null_cantor_transfer :
    (idealAdd (meagerIdealOf (ℕ → Bool)) = Cichon.Baire.addMeager ∧
      idealCov (meagerIdealOf (ℕ → Bool)) = PaperLib.Cardinal.Baire.covMeager ∧
      idealNon (meagerIdealOf (ℕ → Bool)) = Cichon.Baire.nonMeager ∧
      idealCof (meagerIdealOf (ℕ → Bool)) = Cichon.Baire.cofMeager) ∧
    (idealAdd cantorNullIdeal = Cichon.Lebesgue.addNull ∧
      idealCov cantorNullIdeal = Cichon.Lebesgue.covNull ∧
      idealNon cantorNullIdeal = Cardinal.lebesgueNonNullNumber ∧
      idealCof cantorNullIdeal = Cichon.Lebesgue.cofNull) := by
  have hinf_c : IsMeagre (Descriptive.infinitelyManyTrueᶜ : Set (ℕ → Bool)) :=
    isMeagre_countable_cantor <| (show (Descriptive.infinitelyManyTrueᶜ : Set (ℕ → Bool)) =
        ⋃ m : ℕ, {x : ℕ → Bool | ∀ n ≥ m, x n = false} by
      ext x; simp [Descriptive.mem_infinitelyManyTrue_iff]) ▸ Set.countable_iUnion fun m ↦
      Function.Injective.countable (f := fun (x : {x : ℕ → Bool | ∀ n ≥ m, x n = false})
        (i : Fin m) ↦ x.1 i.1) fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext <| funext fun n ↦
        if hlt : n < m then congrFun hxy ⟨n, hlt⟩ else (hx n (le_of_not_gt hlt)).trans
          (hy n (le_of_not_gt hlt)).symm
  obtain ⟨ha1, hc1, hn1, hf1⟩ :=
    meagerIdealOf_invariants_eq_of_homeomorph Descriptive.baireHomeomorphInfinitelyManyTrue
      PaperLib.Cardinal.Baire.not_isMeagre_univ_baire fun x ↦
        (PaperLib.Cardinal.Baire.isNowhereDense_of_isCompact_baire isCompact_singleton).isMeagre
  obtain ⟨ha2, hc2, hn2, hf2⟩ := meagerIdealOf_invariants_eq_of_isMeagre_compl hinf_c
    fun x ↦ isMeagre_countable_cantor (Set.countable_singleton x)
  have hbaire : meagerIdealOf (ℕ → ℕ) = Cichon.Baire.meagerIdeal := by
    ext M; simp [Cichon.Baire.mem_meagerIdeal_iff]
  have : NullSingletonClass fairCoinMeasure := ⟨Computability.fairCoinMeasure_singleton⟩
  refine ⟨?_, nullIdeal_invariants_eq_lebesgue fairCoinMeasure⟩
  rw [Cichon.Baire.addMeager_def, PaperLib.Cardinal.Baire.covMeager_def,
    Cichon.Baire.nonMeager_def, Cichon.Baire.cofMeager_def, ← hbaire]
  refine ⟨(ha1.trans ha2).symm, (hc1.trans hc2).symm.trans ?_, (hn1.trans hn2).symm,
    (hf1.trans hf2).symm⟩
  unfold idealCov; congr 1; ext κ
  exact ⟨fun ⟨𝒞, a, b, c⟩ ↦ ⟨𝒞, c, a, b⟩, fun ⟨𝒞, c, a, b⟩ ↦ ⟨𝒞, a, b, c⟩⟩
end Transfer

/-! ### Section 3: Rothberger's Inequalities via Dense $G_\delta$ Null Sets on `ℕ → Bool` -/
section Rothberger
private def xorHomeomorph (a : ℕ → Bool) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := Bool.xor (a n) (x n)
  invFun x n := Bool.xor (a n) (x n)
  left_inv x := funext fun n ↦ by dsimp only; cases a n <;> cases x n <;> rfl
  right_inv x := funext fun n ↦ by dsimp only; cases a n <;> cases x n <;> rfl
  continuous_toFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := Bool.xor (a n))).comp (continuous_apply n)
  continuous_invFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := Bool.xor (a n))).comp (continuous_apply n)

private lemma fairCoinMeasure_preimage_xor (a : ℕ → Bool) {N : Set (ℕ → Bool)}
    (hN : fairCoinMeasure N = 0) : fairCoinMeasure (xorHomeomorph a ⁻¹' N) = 0 := by
  classical
  have hmp : fairCoinMeasure.map (xorHomeomorph a) = fairCoinMeasure := by
    rw [Computability.fairCoinMeasure_def]
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ fairCoinBitMeasure) fun s t _ ↦ ?_
    rw [← Computability.fairCoinMeasure_def,
      Measure.map_apply (xorHomeomorph a).continuous.measurable
        (MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete),
      show xorHomeomorph a ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi fun i ↦ (Bool.xor (a i)) ⁻¹' t i
        from rfl, fairCoinMeasure_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hbool : ∀ u : Set Bool, fairCoinBitMeasure u =
        ((Finset.univ.filter (· ∈ u)).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := fun u ↦ by
      rw [show u = ⋃ b ∈ Finset.univ.filter (· ∈ u), ({b} : Set Bool) by ext; simp,
        measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
          (fun _ _ ↦ measurableSet_singleton _)]; simp
    rw [hbool, hbool]; congr 2
    exact Finset.card_bij (fun b _ ↦ Bool.xor (a i) b)
      (fun _ hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun b₁ _ b₂ _ h ↦ by cases a i <;> cases b₁ <;> cases b₂ <;> simp_all)
      (fun b hb ↦ ⟨Bool.xor (a i) b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hbb : Bool.xor (a i) (Bool.xor (a i) b) = b := by cases a i <;> cases b <;> rfl
        simpa [Set.mem_preimage, hbb] using (Finset.mem_filter.mp hb).2⟩,
        by cases a i <;> cases b <;> rfl⟩)
  refine MeasureTheory.measure_mono_null
    (Set.preimage_mono (subset_toMeasurable fairCoinMeasure N)) ?_
  rw [← Measure.map_apply (xorHomeomorph a).continuous.measurable (measurableSet_toMeasurable _ _),
    hmp, MeasureTheory.measure_toMeasurable]; exact hN

/-- Explicit dense $G_\delta$ `Computability.fairCoinMeasure`-null subset of `ℕ → Bool`. -/
@[expose] noncomputable def denseNullGDeltaCantor : Set (ℕ → Bool) :=
  let d : ℕ → List Bool := fun k ↦ (Encodable.decode (α := List Bool) k).getD []
  ⋂ n : ℕ, ⋃ k : ℕ, PiNat.wordCylinder (d k ++ List.replicate (n + k + 2) false)

/-- Definitional unfolding of `PaperLib.SetTheory.CichonDiagram.denseNullGDeltaCantor`. -/
theorem denseNullGDeltaCantor_def : denseNullGDeltaCantor =
    let d : ℕ → List Bool := fun k ↦ (Encodable.decode (α := List Bool) k).getD []
    ⋂ n : ℕ, ⋃ k : ℕ, PiNat.wordCylinder (d k ++ List.replicate (n + k + 2) false) := rfl

private lemma dense_union_cyl (n : ℕ) :
    let d : ℕ → List Bool := fun k ↦ (Encodable.decode (α := List Bool) k).getD []
    Dense (⋃ k : ℕ, PiNat.wordCylinder (d k ++ List.replicate (n + k + 2) false)) := by
  intro d; rw [dense_iff_inter_open]; intro U hUo ⟨x, hxU⟩
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hUo x hxU
  let p : List Bool := List.ofFn fun i : Fin (I.sup _root_.id + 1) ↦ x i.1
  let k := Encodable.encode p
  obtain ⟨z, hz⟩ := PiNat.wordCylinder_nonempty (d k ++ List.replicate (n + k + 2) false)
  have hzp : z ∈ PiNat.wordCylinder p := (PiNat.wordCylinder_subset_wordCylinder_iff.mpr
    ⟨List.replicate (n + k + 2) false, by simp [d, k]⟩) hz
  exact ⟨z, hsub fun i hi ↦ by
    have hzi := PiNat.mem_wordCylinder_iff.mp hzp i
      (by simpa [p] using Nat.lt_succ_of_le (Finset.le_sup (f := _root_.id) hi))
    simp only [p, List.getElem_ofFn] at hzi; exact hzi ▸ (ht i hi).2, Set.mem_iUnion.mpr ⟨k, hz⟩⟩

theorem isMeagre_compl_denseNullGDeltaCantor : IsMeagre (denseNullGDeltaCantorᶜ) := by
  unfold denseNullGDeltaCantor; rw [Set.compl_iInter]
  exact isMeagre_iUnion fun n ↦ (isClosed_compl_and_isNowhereDense_compl.mpr
    ⟨isOpen_iUnion fun k ↦ PiNat.isOpen_wordCylinder _, dense_union_cyl n⟩).2.isMeagre

theorem fairCoinMeasure_denseNullGDeltaCantor : fairCoinMeasure denseNullGDeltaCantor = 0 := by
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) fun n ↦
    let d : ℕ → List Bool := fun k ↦ (Encodable.decode (α := List Bool) k).getD []
    calc fairCoinMeasure denseNullGDeltaCantor
      _ ≤ fairCoinMeasure (⋃ k, PiNat.wordCylinder (d k ++ List.replicate (n + k + 2) false)) :=
          measure_mono (Set.iInter_subset _ n)
      _ ≤ ∑' k, fairCoinMeasure (PiNat.wordCylinder (d k ++ List.replicate (n + k + 2) false)) :=
          measure_iUnion_le _
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + k + 2) := tsum_le_tsum fun k ↦ by
          rw [Computability.fairCoinMeasure_wordCylinder, List.length_append, List.length_replicate,
            one_div]
          exact pow_le_pow_right_of_le_one' (by norm_num : (2⁻¹ : ℝ≥0∞) ≤ 1) (Nat.le_add_left _ _)
      _ = (1 / 2 : ℝ≥0∞) ^ (n + 2) * ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by rw [← pow_add]; ring_nf
      _ ≤ (1 / 2 : ℝ≥0∞) ^ n := by
          rw [one_div, ← ENNReal.inv_pow, ENNReal.tsum_geometric_two, ENNReal.inv_pow, pow_succ,
            pow_succ, mul_assoc, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num),
            mul_one]; exact mul_le_of_le_one_right bot_le (by norm_num)) bot_le

/-- **Rothberger's inequalities**: $\mathrm{cov}(\mathcal{N}) \le \mathrm{non}(\mathcal{M})$ and
$\mathrm{cov}(\mathcal{M}) \le \mathrm{non}(\mathcal{N})$. -/
theorem rothberger_inequalities :
    Cichon.Lebesgue.covNull ≤ Cichon.Baire.nonMeager ∧
      PaperLib.Cardinal.Baire.covMeager ≤ Cardinal.lebesgueNonNullNumber := by
  have hmorph : (covRelSystem cantorNullIdeal).TukeyLe
      (covRelSystem (meagerIdealOf (ℕ → Bool))).dual :=
    ⟨fun x ↦ ⟨xorHomeomorph x ⁻¹' denseNullGDeltaCantorᶜ,
        isMeagre_preimage_homeomorph (xorHomeomorph x) isMeagre_compl_denseNullGDeltaCantor⟩,
      fun y ↦ ⟨xorHomeomorph y ⁻¹' denseNullGDeltaCantor,
        fairCoinMeasure_preimage_xor y fairCoinMeasure_denseNullGDeltaCantor⟩,
      fun x y hy ↦ by
        simp only [PaperLib.Order.RelSys.dual_rel, covRelSystem, PaperLib.Order.RelSys.ofRel_rel,
          Set.mem_preimage, Set.mem_compl_iff, not_not] at hy ⊢
        exact (show xorHomeomorph y x = xorHomeomorph x y from
          funext fun n ↦ Bool.xor_comm (y n) (x n)) ▸ hy⟩
  have h1 := PaperLib.Order.RelSys.dfrak_le_of_tukeyLe hmorph
    (covRelSystem_unbounded (meagerIdealOf_isProper
      (not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty)))
  have h2 := PaperLib.Order.RelSys.bfrak_le_of_tukeyLe hmorph
    (covRelSystem_unbounded ⟨fun htop ↦ by
      have : fairCoinMeasure Set.univ = 0 :=
        mem_cantorNullIdeal_iff.mp (by rw [← SetLike.mem_coe, htop]; trivial)
      simp at this⟩)
  rw [PaperLib.Order.RelSys.dfrak_dual_eq_bfrak, covRelSystem_dfrak, covRelSystem_bfrak,
    meager_and_null_cantor_transfer.2.2.1, meager_and_null_cantor_transfer.1.2.2.1] at h1
  rw [PaperLib.Order.RelSys.bfrak_dual_eq_dfrak, covRelSystem_dfrak, covRelSystem_bfrak,
    meager_and_null_cantor_transfer.2.2.2.1, meager_and_null_cantor_transfer.1.2.1] at h2
  exact ⟨h1, h2⟩
end Rothberger

/-! ### Section 4: Miller–Truss Theorems for `add(ℳ)` and `cof(ℳ)` -/

section MillerTruss

/-- Interval-avoidance meager set `M(I, f)` on Cantor space `ℕ → Bool`. -/
@[expose] def cantorIntervalMeager (I : ℕ → ℕ) (f : ℕ → Bool) : Set (ℕ → Bool) :=
  {x | ∀ᶠ k in Filter.atTop, ∃ n ∈ Set.Ico (I k) (I (k + 1)), x n ≠ f n}

/-- Definitional unfolding of `PaperLib.SetTheory.CichonDiagram.cantorIntervalMeager`. -/
theorem cantorIntervalMeager_def (I : ℕ → ℕ) (f : ℕ → Bool) : cantorIntervalMeager I f =
    {x | ∀ᶠ k in Filter.atTop, ∃ n ∈ Set.Ico (I k) (I (k + 1)), x n ≠ f n} := rfl

private def stepSeq (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (stepSeq b m + 1) (b (stepSeq b m))

private lemma stepSeq_strictMono (b : ℕ → ℕ) : StrictMono (stepSeq b) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma existsUnique_interval {I : ℕ → ℕ} (hI : StrictMono I) (hI0 : I 0 = 0) (n : ℕ) :
    ∃! k : ℕ, I k ≤ n ∧ n < I (k + 1) := by
  classical
  have hex : ∃ k, n < I k := ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hI.id_le (n + 1))⟩
  let k := Nat.find hex
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦
    Nat.not_lt_zero n (hI0 ▸ h0 ▸ Nat.find_spec hex)
  refine ⟨k - 1, ⟨le_of_not_gt (Nat.find_min hex (Nat.sub_lt hk0 Nat.one_pos)),
    by simpa [Nat.sub_add_cancel hk0] using Nat.find_spec hex⟩, fun j ⟨hj1, hj2⟩ ↦ by_contra fun h ↦
    (lt_or_gt_of_ne h).elim (fun hlt ↦ not_lt_of_ge (hI.monotone (Nat.succ_le_of_lt hlt))
      (lt_of_le_of_lt (le_of_not_gt (Nat.find_min hex (Nat.sub_lt hk0 Nat.one_pos))) hj2))
      (fun hgt ↦ not_lt_of_ge (hI.monotone (Nat.succ_le_of_lt hgt))
        (lt_of_le_of_lt hj1 (by simpa [Nat.sub_add_cancel hk0] using Nat.find_spec hex)))⟩

private lemma isMeagre_cantorIntervalMeager {I : ℕ → ℕ} (hI : StrictMono I) (f : ℕ → Bool) :
    IsMeagre (cantorIntervalMeager I f) := by
  rw [show cantorIntervalMeager I f =
      ⋃ N : ℕ, {x : ℕ → Bool | ∀ k ≥ N, ∃ n ∈ Set.Ico (I k) (I (k + 1)), x n ≠ f n} by
    ext x; simp [cantorIntervalMeager, Filter.eventually_atTop]]
  refine isMeagre_iUnion fun N ↦ IsNowhereDense.isMeagre ?_
  have hcl : IsClosed {x : ℕ → Bool | ∀ k ≥ N, ∃ n ∈ Set.Ico (I k) (I (k + 1)), x n ≠ f n} := by
    rw [show {x : ℕ → Bool | ∀ k ≥ N, ∃ n ∈ Set.Ico (I k) (I (k + 1)), x n ≠ f n} =
        ⋂ k : {k : ℕ // N ≤ k}, ⋃ n ∈ Finset.Ico (I k.1) (I (k.1 + 1)),
          (fun x : ℕ → Bool ↦ x n) ⁻¹' {!(f n)} by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Finset.mem_Ico,
        Set.mem_preimage, Set.mem_singleton_iff, Subtype.forall, Set.mem_Ico]
      constructor <;> intro h k hk <;> obtain ⟨n, hn, _⟩ := h k hk <;>
        exact ⟨n, hn, by cases hx : x n <;> cases hf : f n <;> simp_all⟩]
    exact isClosed_iInter fun _ ↦ (Finset.finite_toSet _).isClosed_biUnion fun n _ ↦
      (isClosed_discrete _).preimage (continuous_apply n)
  refine hcl.isNowhereDense_iff.mpr (Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
  obtain ⟨U, hUsub, hUo, hyU⟩ := mem_interior.mp hy
  obtain ⟨s, t, ht, hsub⟩ := isOpen_pi_iff.mp hUo y hyU
  let k := max N (s.sup _root_.id + 1)
  let z : ℕ → Bool := fun n ↦ if I k ≤ n ∧ n < I (k + 1) then f n else y n
  have hzU : z ∈ U := hsub fun i hi ↦ by
    have hilt : i < I k := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := _root_.id) hi))
      ((le_max_right N _).trans (hI.id_le k))
    simpa [z, show ¬ (I k ≤ i ∧ i < I (k + 1)) from fun h ↦ not_lt_of_ge h.1 hilt] using (ht i hi).2
  obtain ⟨n, ⟨hn1, hn2⟩, hne⟩ := hUsub hzU k (le_max_left _ _); simp [z, hn1, hn2] at hne

private lemma exists_cantorIntervalMeager_superset {M : Set (ℕ → Bool)} (hM : IsMeagre M) :
    ∃ I : ℕ → ℕ, StrictMono I ∧ I 0 = 0 ∧ ∃ f : ℕ → Bool, M ⊆ cantorIntervalMeager I f := by
  classical
  obtain ⟨_, ht_sub, ⟨S', hS'open, hS'count, rfl⟩, ht_dense⟩ :=
    mem_residual.mp (show Mᶜ ∈ residual (ℕ → Bool) from hM)
  obtain ⟨S, hSrange⟩ := (hS'count.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have hSopen : ∀ n, IsOpen (S n) := fun n ↦ by
    rcases Set.mem_insert_iff.mp (hSrange ▸ Set.mem_range_self n) with h | h
    exacts [h ▸ isOpen_univ, hS'open _ h]
  have hSdense : ∀ n, Dense (S n) := fun n ↦ by
    rcases Set.mem_insert_iff.mp (hSrange ▸ Set.mem_range_self n) with h | h
    exacts [h ▸ dense_univ, ht_dense.mono (Set.sInter_subset_of_mem h)]
  let U : ℕ → Set (ℕ → Bool) := fun n ↦ ⋂ i ∈ Finset.range (n + 1), S i
  have hext1 : ∀ (n : ℕ) (w : List Bool), ∃ v : List Bool, PiNat.wordCylinder (w ++ v) ⊆ U n :=
    fun n w ↦ by
      have hUd : Dense (U n) := dense_of_mem_residual <| (Filter.biInter_finset_mem _).mpr fun i _ ↦
        residual_of_dense_open (hSopen i) (hSdense i)
      obtain ⟨z, hzw, hzU⟩ := dense_iff_inter_open.mp hUd (PiNat.wordCylinder w)
        (PiNat.isOpen_wordCylinder w) (PiNat.wordCylinder_nonempty w)
      obtain ⟨I, t, ht, hsub⟩ :=
        isOpen_pi_iff.mp (isOpen_biInter_finset fun i _ ↦ hSopen i) z hzU
      let L := max w.length (I.sup _root_.id + 1)
      refine ⟨List.ofFn fun i : Fin (L - w.length) ↦ z (w.length + i.1),
        fun x hx ↦ hsub fun i hi ↦ ?_⟩
      have hiL : i < L :=
        lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := _root_.id) hi)) (le_max_right _ _)
      have hlen : (w ++ List.ofFn fun i : Fin (L - w.length) ↦ z (w.length + i.1)).length = L := by
        simp [L, Nat.add_sub_of_le (le_max_left w.length _)]
      have hxi := PiNat.mem_wordCylinder_iff.mp hx i (hlen.symm ▸ hiL)
      have hxeq : x i = z i := by
        by_cases hlt : i < w.length
        · exact (List.getElem_append_left hlt ▸ hxi).trans
            (PiNat.mem_wordCylinder_iff.mp hzw i hlt).symm
        · have hge : w.length ≤ i := le_of_not_gt hlt; rw [List.getElem_append_right hge] at hxi
          simpa [List.getElem_ofFn, Nat.add_sub_of_le hge] using hxi
      exact hxeq ▸ (ht i hi).2
  have hextAll : ∀ n L : ℕ, ∃ v : List Bool, v ≠ [] ∧
      ∀ p : List Bool, p.length = L → PiNat.wordCylinder (p ++ v) ⊆ U n := fun n L ↦ by
    have hfold : ∀ (F : Finset (Fin L → Bool)), ∃ v : List Bool, v ≠ [] ∧
        ∀ p ∈ F, PiNat.wordCylinder (List.ofFn p ++ v) ⊆ U n := fun F ↦ by
      induction F using Finset.induction_on with
      | empty => exact ⟨[false], by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      | insert a s _ ih =>
        obtain ⟨v, hv, hvs⟩ := ih; obtain ⟨v', hv'⟩ := hext1 n (List.ofFn a ++ v)
        refine ⟨v ++ v', by simp [hv], fun p hp ↦ (Finset.mem_insert.mp hp).elim
          (fun h ↦ h ▸ by simpa [List.append_assoc] using hv')
          (fun h ↦ (PiNat.wordCylinder_subset_wordCylinder_iff.mpr
            ⟨v', by simp [List.append_assoc]⟩).trans (hvs p h))⟩
    obtain ⟨v, hv, hvu⟩ := hfold Finset.univ
    exact ⟨v, hv, fun p hp ↦ (show p = List.ofFn fun i : Fin L ↦ p[i.1]'(hp.symm ▸ i.2) from
      List.ext_getElem (by simp [hp]) fun _ _ _ ↦ by simp) ▸ hvu _ (Finset.mem_univ _)⟩
  let step : ℕ → ℕ × List Bool := Nat.rec (0, []) fun k ih ↦
    let v := (hextAll k ih.1).choose; (ih.1 + v.length, v)
  let I : ℕ → ℕ := fun k ↦ (step k).1
  have hstep_v : ∀ k, (step (k + 1)).2 ≠ [] ∧ I (k + 1) = I k + (step (k + 1)).2.length ∧
      ∀ p : List Bool, p.length = I k → PiNat.wordCylinder (p ++ (step (k + 1)).2) ⊆ U k :=
    fun k ↦ ⟨(hextAll k (step k).1).choose_spec.1, rfl, (hextAll k (step k).1).choose_spec.2⟩
  have hI : StrictMono I := strictMono_nat_of_lt_succ fun k ↦
    have := List.length_pos_of_ne_nil (hstep_v k).1; by rw [(hstep_v k).2.1]; omega
  let f : ℕ → Bool := fun n ↦
    let k := (existsUnique_interval hI rfl n).choose; (step (k + 1)).2.getD (n - I k) false
  refine ⟨I, hI, rfl, f, fun x hxM ↦ by_contra fun hnot ↦ ?_⟩
  rw [cantorIntervalMeager, Set.mem_ofPred_eq, Filter.not_eventually] at hnot
  refine ht_sub (Set.mem_sInter.mpr fun u hu ↦ ?_) hxM
  obtain ⟨m, hm⟩ := hSrange ▸ Set.mem_insert_of_mem Set.univ hu
  obtain ⟨k, hkm, hk_eq⟩ := (Filter.frequently_atTop.mp hnot) m; push Not at hk_eq
  let p : List Bool := List.ofFn fun i : Fin (I k) ↦ x i.1
  have hxc : x ∈ PiNat.wordCylinder (p ++ (step (k + 1)).2) :=
    PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      by_cases hlt : i < I k
      · rw [List.getElem_append_left (by simpa [p] using hlt)]; simp [p]
      · have hge : I k ≤ i := le_of_not_gt hlt; have hlen : p.length = I k := by simp [p]
        have hIeq := (hstep_v k).2.1
        have hi_lt : i < I (k + 1) := by rw [List.length_append, hlen] at hi; omega
        have hk_uniq : (existsUnique_interval hI rfl i).choose = k :=
          (existsUnique_interval hI rfl i).unique
            (existsUnique_interval hI rfl i).choose_spec.1 ⟨hge, hi_lt⟩
        have hxi := hk_eq i ⟨hge, hi_lt⟩; simp only [f, hk_uniq] at hxi
        rw [List.getElem_append_right (hlen ▸ hge)]
        simpa [hlen, List.getD_eq_getElem?_getD,
          show i - I k < (step (k + 1)).2.length by omega] using hxi
  exact hm ▸ Set.mem_iInter₂.mp ((hstep_v k).2.2 p (by simp [p]) hxc) m
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))

private lemma cantorIntervalMeager_subset_of_match {I J : ℕ → ℕ} (hI : StrictMono I)
    (hJ : StrictMono J) {f g : ℕ → Bool}
    (hmatch : ∀ᶠ r in Filter.atTop, ∃ k : ℕ,
      J r ≤ I k ∧ I (k + 1) ≤ J (r + 1) ∧ ∀ n ∈ Set.Ico (I k) (I (k + 1)), g n = f n) :
    cantorIntervalMeager I f ⊆ cantorIntervalMeager J g := fun _ hx ↦ by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hx
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hmatch
  refine Filter.eventually_atTop.mpr ⟨max R₀ (I K₀), fun r hr ↦ ?_⟩
  obtain ⟨k, hkl, hkr, hgf⟩ := hR₀ r (le_trans (le_max_left _ _) hr)
  obtain ⟨n, hn, hne⟩ := hK₀ k (hI.le_iff_le.mp
    ((le_max_right R₀ (I K₀)).trans (hr.trans ((hJ.id_le r).trans hkl))))
  exact ⟨n, ⟨le_trans hkl hn.1, lt_of_lt_of_le hn.2 hkr⟩, by rwa [hgf n hn]⟩

private lemma stepSeq_eventually_contains {I b : ℕ → ℕ} (hI : StrictMono I)
    (hdom : (fun n ↦ I (n + 1)) ≤ᶠ[Filter.atTop] b) :
    ∀ᶠ m in Filter.atTop, stepSeq b m ≤ I (stepSeq b m) ∧
      I (stepSeq b m + 1) ≤ stepSeq b (m + 1) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
  exact Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ⟨hI.id_le _,
    (hN (stepSeq b m) (hm.trans ((stepSeq_strictMono b).id_le m))).trans (le_max_right _ _)⟩⟩

private lemma exists_doubleStep_of_frequently_match {I b₁ : ℕ → ℕ} {f g : ℕ → Bool}
    (hI : StrictMono I) (hmatch : ∀ r : ℕ, ∃ m ≥ r, stepSeq b₁ m ≤ I (stepSeq b₁ m) ∧
      I (stepSeq b₁ m + 1) ≤ stepSeq b₁ (m + 1) ∧
      ∀ n ∈ Set.Ico (I (stepSeq b₁ m)) (I (stepSeq b₁ m + 1)), g n = f n)
    {b₂ : ℕ → ℕ} (hb₂ : (fun r ↦ (hmatch r).choose + 1) ≤ᶠ[Filter.atTop] b₂) :
    cantorIntervalMeager I f ⊆ cantorIntervalMeager (stepSeq b₁ ∘ stepSeq b₂) g := by
  refine cantorIntervalMeager_subset_of_match hI
    ((stepSeq_strictMono b₁).comp (stepSeq_strictMono b₂)) ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb₂
  refine Filter.eventually_atTop.mpr ⟨N, fun r hr ↦ ?_⟩
  let m := (hmatch (stepSeq b₂ r)).choose
  obtain ⟨hm_ge, hI1, hI2, hgf⟩ := (hmatch (stepSeq b₂ r)).choose_spec
  have hm_lt : m < stepSeq b₂ (r + 1) := lt_of_lt_of_le (Nat.lt_succ_self m)
    ((hN (stepSeq b₂ r) (hr.trans ((stepSeq_strictMono b₂).id_le r))).trans (le_max_right _ _))
  exact ⟨stepSeq b₁ m, ((stepSeq_strictMono b₁).monotone hm_ge).trans hI1,
    hI2.trans ((stepSeq_strictMono b₁).monotone (Nat.succ_le_of_lt hm_lt)), hgf⟩

/-- **Miller–Truss additivity**:
$\mathrm{add}(\mathcal{M}) = \min(\mathfrak{b}, \mathrm{cov}(\mathcal{M}))$. -/
theorem addMeager_eq_minBoundingCovMeager :
    Cichon.Baire.addMeager = min Cardinal.boundingNumber PaperLib.Cardinal.Baire.covMeager := by
  classical
  refine le_antisymm (le_min Cichon.Baire.addMeager_le_boundingNumber
    Cichon.Baire.addMeager_le_covMeager) ?_
  rw [← meager_and_null_cantor_transfer.1.1]; unfold idealAdd
  refine le_csInf ⟨#(meagerIdealOf (ℕ → Bool) : Set (Set (ℕ → Bool))), _, fun _ h ↦ h, fun hU ↦
    not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty (hU.mono fun x _ ↦ Set.mem_sUnion.mpr
      ⟨{x}, isMeagre_countable_cantor (Set.countable_singleton x), rfl⟩), rfl⟩ ?_
  rintro _ ⟨𝒜, h𝒜M, hUnot, rfl⟩; by_contra hlt; push Not at hlt
  have hlt_b : #𝒜 < Cardinal.boundingNumber := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt_c : #𝒜 < Cardinal.covMeager :=
    baireCovMeager_eq_covMeager ▸ lt_of_lt_of_le hlt (min_le_right _ _)
  have hrep : ∀ A : 𝒜, ∃ I : ℕ → ℕ, StrictMono I ∧ I 0 = 0 ∧ ∃ f : ℕ → Bool,
      A.1 ⊆ cantorIntervalMeager I f := fun A ↦ exists_cantorIntervalMeager_superset (h𝒜M A.1 A.2)
  let IA : 𝒜 → ℕ → ℕ := fun A ↦ (hrep A).choose
  let fA : 𝒜 → ℕ → Bool := fun A ↦ (hrep A).choose_spec.2.2.choose
  obtain ⟨b₁, hb₁⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber₀
    (fun A n ↦ IA A (n + 1)) hlt_b
  let J := stepSeq b₁; have hJ := stepSeq_strictMono b₁
  let codeA : 𝒜 → ℕ → ℕ := fun A m ↦
    Encodable.encode (List.ofFn fun i : Fin (J (m + 1) - J m) ↦ fA A (J m + i.1))
  obtain ⟨h, hh⟩ := Cardinal.exists_frequently_eq_of_card_lt_covMeager
    (Cardinal.mk_range_le.trans_lt hlt_c : #(Set.range codeA) < Cardinal.covMeager)
  let g : ℕ → Bool := fun n ↦
    let m := (existsUnique_interval hJ rfl n).choose
    ((Encodable.decode (α := List Bool) (h m)).getD []).getD (n - J m) false
  have hS_match : ∀ A : 𝒜, ∀ r : ℕ, ∃ m ≥ r, J m ≤ IA A (J m) ∧ IA A (J m + 1) ≤ J (m + 1) ∧
      ∀ n ∈ Set.Ico (IA A (J m)) (IA A (J m + 1)), g n = fA A n := fun A r ↦ by
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (stepSeq_eventually_contains (hrep A).choose_spec.1 (hb₁ A))
    obtain ⟨m, hm, heq⟩ := (Filter.frequently_atTop.mp (hh _ ⟨A, rfl⟩)) (max r N)
    obtain ⟨h1, h2⟩ := hN m ((le_max_right _ _).trans hm)
    refine ⟨m, (le_max_left _ _).trans hm, h1, h2, fun n hn ↦ ?_⟩
    have hmn : J m ≤ n ∧ n < J (m + 1) := ⟨h1.trans hn.1, lt_of_lt_of_le hn.2 h2⟩
    have hm_u : (existsUnique_interval hJ rfl n).choose = m :=
      (existsUnique_interval hJ rfl n).unique (existsUnique_interval hJ rfl n).choose_spec.1 hmn
    have hidx : n - J m < J (m + 1) - J m := by omega
    simp only [g, hm_u, ← heq, codeA, Encodable.encodek, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte, Nat.add_sub_of_le hmn.1]
  obtain ⟨b₂, hb₂⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber₀
    (fun A r ↦ (hS_match A r).choose + 1) hlt_b
  exact hUnot ((isMeagre_cantorIntervalMeager (hJ.comp (stepSeq_strictMono b₂)) g).mono
    (Set.sUnion_subset fun A hA ↦ (hrep ⟨A, hA⟩).choose_spec.2.2.choose_spec.trans
      (exists_doubleStep_of_frequently_match (hrep ⟨A, hA⟩).choose_spec.1 (hS_match ⟨A, hA⟩)
        (hb₂ ⟨A, hA⟩))))

/-- **Miller–Truss cofinality**:
$\mathrm{cof}(\mathcal{M}) = \max(\mathfrak{d}, \mathrm{non}(\mathcal{M}))$. -/
theorem cofMeager_eq_maxDominatingNonMeager :
    Cichon.Baire.cofMeager = max Cardinal.dominatingNumber Cichon.Baire.nonMeager := by
  classical
  refine le_antisymm ?_ (max_le Cichon.Baire.dominatingNumber_le_cofMeager
    Cichon.Baire.nonMeager_le_cofMeager)
  rw [← meager_and_null_cantor_transfer.1.2.2.2]
  obtain ⟨𝒟, h𝒟dom, h𝒟card⟩ :=
    PaperLib.Order.RelSys.exists_dfrak_eq domRelSystem fun f ↦ ⟨f, EventuallyLE.rfl⟩
  rw [domRelSystem_dfrak] at h𝒟card
  obtain ⟨ℬ, hℬnot, hℬcard⟩ := csInf_mem (⟨#(Set.univ : Set (ℕ → Bool)), Set.univ,
    fun h ↦ not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty h, rfl⟩ :
    {κ : Cardinal.{0} | ∃ A : Set (ℕ → Bool), A ∉ meagerIdealOf (ℕ → Bool) ∧ #A = κ}.Nonempty)
  change #ℬ = idealNon (meagerIdealOf (ℕ → Bool)) at hℬcard
  rw [meager_and_null_cantor_transfer.1.2.2.1] at hℬcard
  let 𝒞 : Set (Set (ℕ → Bool)) := Set.range fun p : 𝒟 × 𝒟 × ℬ ↦
    cantorIntervalMeager (stepSeq p.1.1 ∘ stepSeq p.2.1.1) p.2.2.1
  have h𝒞cof : ∀ M ∈ meagerIdealOf (ℕ → Bool), ∃ N ∈ 𝒞, M ⊆ N := fun M hM ↦ by
    obtain ⟨I, hI, _, f, hfM⟩ := exists_cantorIntervalMeager_superset hM
    obtain ⟨b₁, hb₁𝒟, hb₁⟩ := h𝒟dom fun n ↦ I (n + 1)
    let J := stepSeq b₁; have hJ := stepSeq_strictMono b₁
    have hE_meag : IsMeagre {g : ℕ → Bool | ∀ᶠ m in Filter.atTop,
        ∃ n ∈ Set.Ico (I (J m)) (I (J m + 1)), g n ≠ f n} :=
      (isMeagre_cantorIntervalMeager (hI.comp hJ) f).mono fun g hg ↦
        hg.mono fun m ⟨n, ⟨hn1, hn2⟩, hne⟩ ↦ ⟨n, ⟨hn1, lt_of_lt_of_le hn2
          (hI.monotone (Nat.succ_le_of_lt (hJ (Nat.lt_succ_self m))))⟩, hne⟩
    obtain ⟨g, hgℬ, hgnot⟩ : ∃ g ∈ ℬ, g ∉ {g : ℕ → Bool | ∀ᶠ m in Filter.atTop,
        ∃ n ∈ Set.Ico (I (J m)) (I (J m + 1)), g n ≠ f n} :=
      by_contra fun hall ↦ hℬnot (hE_meag.mono fun g hg ↦ by by_contra h; exact hall ⟨g, hg, h⟩)
    rw [Set.mem_ofPred_eq, Filter.not_eventually] at hgnot
    have hS_inf : ∀ r : ℕ, ∃ m ≥ r, J m ≤ I (J m) ∧ I (J m + 1) ≤ J (m + 1) ∧
        ∀ n ∈ Set.Ico (I (J m)) (I (J m + 1)), g n = f n := fun r ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (stepSeq_eventually_contains hI hb₁)
      obtain ⟨m, hm, hmatch⟩ := (Filter.frequently_atTop.mp hgnot) (max r N); push Not at hmatch
      exact ⟨m, (le_max_left _ _).trans hm, (hN m ((le_max_right _ _).trans hm)).1,
        (hN m ((le_max_right _ _).trans hm)).2, hmatch⟩
    obtain ⟨b₂, hb₂𝒟, hb₂⟩ := h𝒟dom fun r ↦ (hS_inf r).choose + 1
    exact ⟨cantorIntervalMeager (J ∘ stepSeq b₂) g, ⟨⟨⟨b₁, hb₁𝒟⟩, ⟨b₂, hb₂𝒟⟩, ⟨g, hgℬ⟩⟩, rfl⟩,
      hfM.trans (exists_doubleStep_of_frequently_match hI hS_inf hb₂)⟩
  have hinf_d : ℵ₀ ≤ Cardinal.dominatingNumber :=
    (Cardinal.aleph0_le_aleph 1).trans Cardinal.aleph_one_le_dominatingNumber
  have hinf_n : ℵ₀ ≤ Cichon.Baire.nonMeager := (Cardinal.aleph0_le_aleph 1).trans
    (Cichon.Baire.aleph_one_le_addMeager.trans Cichon.Baire.addMeager_le_nonMeager)
  calc idealCof (meagerIdealOf (ℕ → Bool)) ≤ #𝒞 := csInf_le (OrderBot.bddBelow _) ⟨𝒞,
      fun _ ⟨p, hp⟩ ↦ hp ▸ isMeagre_cantorIntervalMeager
        ((stepSeq_strictMono p.1.1).comp (stepSeq_strictMono p.2.1.1)) _, h𝒞cof, rfl⟩
    _ ≤ #(𝒟 × 𝒟 × ℬ) := Cardinal.mk_range_le
    _ = Cardinal.dominatingNumber * (Cardinal.dominatingNumber * Cichon.Baire.nonMeager) := by
        simp [Cardinal.mk_prod, show #𝒟 = Cardinal.dominatingNumber by simpa using h𝒟card, hℬcard]
    _ = max Cardinal.dominatingNumber Cichon.Baire.nonMeager := by
        rw [Cardinal.mul_eq_max hinf_d hinf_n,
          Cardinal.mul_eq_max hinf_d (hinf_d.trans (le_max_left _ _))]; simp

end MillerTruss

/-! ### Section 5: Bartoszyński's Inequalities via $2^{3n+5}$-Slaloms -/

section Bartoszynski
/-- The $2^{3n+5}$-slalom relational system on $\mathbb{N}^{\mathbb{N}}$. -/
@[expose] def slalomRel :
    PaperLib.Order.RelSys (ℕ → ℕ) {S : ℕ → Finset ℕ // ∀ n, (S n).card ≤ 2 ^ (3 * n + 5)} :=
  PaperLib.Order.RelSys.ofRel fun f S ↦ ∀ᶠ n in Filter.atTop, f n ∈ S.1 n

private lemma slalomRel_bounded (f : ℕ → ℕ) : ∃ S, slalomRel.rel f S :=
  ⟨⟨fun n ↦ {f n}, fun _ ↦ by simp [Nat.one_le_two_pow]⟩, Eventually.of_forall fun _ ↦ by simp⟩

private lemma slalomRel_unbounded (S : {S : ℕ → Finset ℕ // ∀ n, (S n).card ≤ 2 ^ (3 * n + 5)}) :
    ∃ f : ℕ → ℕ, ¬ slalomRel.rel f S :=
  ⟨fun n ↦ (S.1 n).sup _root_.id + 1, fun h ↦ by
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp h
    have := Finset.le_sup (f := _root_.id) (hn n le_rfl); dsimp at this; omega⟩

private def blockStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockStart n + 2 ^ (3 * n + 5)

private lemma blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun n ↦ Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (by positivity))

private lemma slalomRel_bfrak_le_bounding_and_dominating_le_dfrak :
    slalomRel.bfrak ≤ Cardinal.boundingNumber ∧ Cardinal.dominatingNumber ≤ slalomRel.dfrak :=
  have hm : domRelSystem.TukeyLe slalomRel :=
    ⟨_root_.id, fun S n ↦ (S.1 n).sup _root_.id,
      fun _ _ h ↦ h.mono fun _ hn ↦ Finset.le_sup (f := _root_.id) hn⟩
  ⟨domRelSystem_bfrak ▸ PaperLib.Order.RelSys.bfrak_le_of_tukeyLe hm fun g ↦ ⟨fun n ↦ g n + 1,
      fun h ↦ by
        obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp h
        have := hn n le_rfl; dsimp at this; omega⟩,
    domRelSystem_dfrak ▸ PaperLib.Order.RelSys.dfrak_le_of_tukeyLe hm slalomRel_bounded⟩

private lemma slalomRel_bfrak_le_covMeager :
    slalomRel.bfrak ≤ PaperLib.Cardinal.Baire.covMeager := by
  classical
  let evDiff : PaperLib.Order.RelSys (ℕ → ℕ) (ℕ → ℕ) :=
    PaperLib.Order.RelSys.ofRel fun f g ↦ ∃ᶠ j in Filter.atTop, f j = g j
  have hev_b : evDiff.bfrak = PaperLib.Cardinal.Baire.covMeager := by
    rw [PaperLib.Order.RelSys.bfrak_def, baireCovMeager_eq_covMeager,
      Cardinal.covMeager_eq_sInf_isEventuallyDifferentFamily]
    congr 1; ext κ; constructor <;> rintro ⟨F, hF, rfl⟩
    · exact ⟨F, Topology.isEventuallyDifferentFamily_iff.mpr fun g ↦
        let ⟨f, hfF, hf⟩ := (PaperLib.Order.RelSys.isUnbounded_iff_forall_exists evDiff F).mp hF g
        ⟨f, hfF, by simpa [evDiff, Filter.not_frequently] using hf⟩, by simp⟩
    · exact ⟨F, (PaperLib.Order.RelSys.isUnbounded_iff_forall_exists evDiff F).mpr fun g ↦
        let ⟨f, hfF, hf⟩ := Topology.isEventuallyDifferentFamily_iff.mp hF g
        ⟨f, hfF, by simpa [evDiff, Filter.not_frequently] using hf⟩, by simp⟩
  have hm : evDiff.TukeyLe slalomRel :=
    ⟨fun f n ↦ Encodable.encode (List.ofFn fun i : Fin (2 ^ (3 * n + 5)) ↦ f (blockStart n + i.1)),
      fun S k ↦ let n := (existsUnique_interval blockStart_strictMono rfl k).choose
        ((Encodable.decode (α := List ℕ) ((S.1 n).toList.getD (k - blockStart n) 0)).getD []).getD
          (k - blockStart n) 0,
      fun f S h ↦ Filter.frequently_atTop.mpr fun m ↦ by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h; let n := max N m
        obtain ⟨j, hj_lt, hj_eq⟩ :=
          List.mem_iff_getElem.mp (Finset.mem_toList.mpr (hN n (le_max_left _ _)))
        have hj_b : j < 2 ^ (3 * n + 5) := (Finset.length_toList _ ▸ hj_lt).trans_le (S.2 n)
        let k := blockStart n + j
        have hk_int : blockStart n ≤ k ∧ k < blockStart (n + 1) :=
          ⟨Nat.le_add_right _ _, by change blockStart n + j < blockStart n + 2 ^ (3 * n + 5); omega⟩
        have hn_u : (existsUnique_interval blockStart_strictMono rfl k).choose = n :=
          (existsUnique_interval blockStart_strictMono rfl k).unique
            (existsUnique_interval blockStart_strictMono rfl k).choose_spec.1 hk_int
        refine ⟨k, (le_max_right N m).trans ((blockStart_strictMono.id_le n).trans hk_int.1), ?_⟩
        dsimp only; rw [hn_u]
        simp [k, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, hj_eq, hj_b]⟩
  exact hev_b ▸ PaperLib.Order.RelSys.bfrak_le_of_tukeyLe hm
    fun g ↦ ⟨fun n ↦ g n + 1, by simp [evDiff]⟩

private lemma nonMeager_le_slalomRel_dfrak : Cichon.Baire.nonMeager ≤ slalomRel.dfrak := by
  classical
  obtain ⟨𝒮, h𝒮dom, h𝒮card⟩ :=
    PaperLib.Order.RelSys.exists_dfrak_eq slalomRel slalomRel_bounded
  obtain ⟨𝒟, h𝒟dom, h𝒟card⟩ :=
    PaperLib.Order.RelSys.exists_dfrak_eq domRelSystem fun f ↦ ⟨f, EventuallyLE.rfl⟩
  rw [domRelSystem_dfrak] at h𝒟card
  let pt : 𝒟 × 𝒮 → ℕ → Bool := fun ⟨⟨b, _⟩, ⟨S, _⟩⟩ t ↦
    let a := (existsUnique_interval (stepSeq_strictMono b) rfl t).choose
    let n := (existsUnique_interval blockStart_strictMono rfl a).choose; let j := a - blockStart n
    (((Encodable.decode (α := List (List Bool)) ((S.1 n).toList.getD j 0)).getD []).getD j []).getD
      (t - stepSeq b a) false
  have hnot : Set.range pt ∉ meagerIdealOf (ℕ → Bool) := fun hM ↦ by
    obtain ⟨I, hI, _, y, hyM⟩ := exists_cantorIntervalMeager_superset hM
    obtain ⟨b, hb𝒟, hb⟩ := h𝒟dom fun n ↦ I (n + 1)
    let J := stepSeq b; have hJ := stepSeq_strictMono b
    let f : ℕ → ℕ := fun n ↦ Encodable.encode <| List.ofFn fun i : Fin (2 ^ (3 * n + 5)) ↦
      List.ofFn fun r : Fin (J (blockStart n + i.1 + 1) - J (blockStart n + i.1)) ↦
        y (J (blockStart n + i.1) + r.1)
    obtain ⟨S, hS𝒮, hS⟩ := h𝒮dom f
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hyM ⟨(⟨b, hb𝒟⟩, ⟨S, hS𝒮⟩), rfl⟩)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (stepSeq_eventually_contains hI hb)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hS; let n := max (max N₁ N₂) K₀
    obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp
      (Finset.mem_toList.mpr (hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hj_b : j < 2 ^ (3 * n + 5) := (Finset.length_toList _ ▸ hj_lt).trans_le (S.2 n)
    let a := blockStart n + j
    have ha_int : blockStart n ≤ a ∧ a < blockStart (n + 1) :=
      ⟨Nat.le_add_right _ _, by change blockStart n + j < blockStart n + 2 ^ (3 * n + 5); omega⟩
    have ha_ge : max N₁ K₀ ≤ a := (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_right _ _)).trans ((blockStart_strictMono.id_le n).trans ha_int.1)
    have ⟨hI1, hI2⟩ := hN₁ a ((le_max_left _ _).trans ha_ge)
    obtain ⟨t, ⟨ht1, ht2⟩, hne⟩ := hK₀ (J a) ((le_max_right _ _).trans (ha_ge.trans (hJ.id_le a)))
    have htJ : J a ≤ t ∧ t < J (a + 1) := ⟨hI1.trans ht1, lt_of_lt_of_le ht2 hI2⟩
    have ha_u : (existsUnique_interval hJ rfl t).choose = a :=
      (existsUnique_interval hJ rfl t).unique (existsUnique_interval hJ rfl t).choose_spec.1 htJ
    have hn_u : (existsUnique_interval blockStart_strictMono rfl a).choose = n :=
      (existsUnique_interval blockStart_strictMono rfl a).unique
        (existsUnique_interval blockStart_strictMono rfl a).choose_spec.1 ha_int
    have ht_idx : t - J a < J (a + 1) - J a := by omega
    apply hne; dsimp only [pt]; rw [ha_u, hn_u]
    simp only [J, a, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj_lt, Option.getD_some, hj_eq, f, Encodable.encodek,
      List.getElem?_ofFn, hj_b, ↓reduceDIte, show t - stepSeq b (blockStart n + j) <
        stepSeq b (blockStart n + j + 1) - stepSeq b (blockStart n + j) from ht_idx,
      Nat.add_sub_of_le htJ.1]
  have hinf_d : ℵ₀ ≤ Cardinal.dominatingNumber :=
    (Cardinal.aleph0_le_aleph 1).trans Cardinal.aleph_one_le_dominatingNumber
  have hd_le := slalomRel_bfrak_le_bounding_and_dominating_le_dfrak.2
  calc Cichon.Baire.nonMeager ≤ #(Set.range pt) :=
        meager_and_null_cantor_transfer.1.2.2.1 ▸ csInf_le (OrderBot.bddBelow _) ⟨_, hnot, rfl⟩
    _ ≤ #(𝒟 × 𝒮) := Cardinal.mk_range_le
    _ = Cardinal.dominatingNumber * slalomRel.dfrak := by
        simp [Cardinal.mk_prod, show #𝒟 = Cardinal.dominatingNumber by simpa using h𝒟card,
          show #𝒮 = slalomRel.dfrak by simpa using h𝒮card]
    _ = slalomRel.dfrak :=
      (Cardinal.mul_eq_max hinf_d (hinf_d.trans hd_le)).trans (max_eq_right hd_le)

private lemma slalomRel_bfrak_le_addMeager : slalomRel.bfrak ≤ Cichon.Baire.addMeager :=
  addMeager_eq_minBoundingCovMeager ▸
    le_min slalomRel_bfrak_le_bounding_and_dominating_le_dfrak.1 slalomRel_bfrak_le_covMeager

private lemma cofMeager_le_slalomRel_dfrak : Cichon.Baire.cofMeager ≤ slalomRel.dfrak :=
  cofMeager_eq_maxDominatingNonMeager ▸
    max_le slalomRel_bfrak_le_bounding_and_dominating_le_dfrak.2 nonMeager_le_slalomRel_dfrak

private noncomputable def productCoinMeasure : Measure (ℕ → ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure

private instance instIsProbProductCoinMeasure : IsProbabilityMeasure productCoinMeasure := by
  unfold productCoinMeasure; infer_instance

private noncomputable abbrev prodNullIdeal : Order.Ideal (Set (ℕ → ℕ → Bool)) :=
  measureNullIdeal productCoinMeasure

private lemma prodNullIdeal_add_cof :
    idealAdd prodNullIdeal = Cichon.Lebesgue.addNull ∧
      idealCof prodNullIdeal = Cichon.Lebesgue.cofNull := by
  have : NullSingletonClass productCoinMeasure := ⟨fun y ↦ MeasureTheory.measure_mono_null
    (t := ((Finset.range 1 : Set ℕ).pi fun _ ↦ {y 0})) (fun z hz i hi ↦ by
      have h0 : i = 0 := by simpa using hi
      subst h0; exact congrFun (Set.mem_singleton_iff.mp hz) 0) <| by
    rw [productCoinMeasure, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
    simp⟩
  have h := nullIdeal_invariants_eq_lebesgue productCoinMeasure; exact ⟨h.1, h.2.2.2⟩

private def eventCoords (n j : ℕ) : Finset ℕ :=
  Finset.univ.image fun i : Fin (n + 2) ↦ Nat.pair (Nat.pair n j) i.1

private def eventC (n j : ℕ) : Set (ℕ → Bool) := (eventCoords n j : Set ℕ).pi fun _ ↦ {true}

private lemma isOpen_eventC (n j : ℕ) : IsOpen (eventC n j) :=
  isOpen_set_pi (eventCoords n j).finite_toSet fun _ _ ↦ isOpen_discrete _

private lemma fairCoinMeasure_eventC (n j : ℕ) :
    fairCoinMeasure (eventC n j) = (1 / 2 : ℝ≥0∞) ^ (n + 2) := by
  rw [eventC, fairCoinMeasure_pi, Finset.prod_const, Computability.fairCoinBitMeasure_singleton,
    one_div]
  congr 1; rw [eventCoords, Finset.card_image_of_injective _ fun a b h ↦
    Fin.ext (Nat.pair_eq_pair.mp h).2, Finset.card_fin]

private lemma fairCoinMeasure_iInter_compl_eventC (n : ℕ) (F : Finset ℕ) :
    fairCoinMeasure (⋂ j ∈ F, (eventC n j)ᶜ) = (1 - (1 / 2 : ℝ≥0∞) ^ (n + 2)) ^ F.card := by
  classical
  let eval : ℕ → (ℕ → Bool) → Bool := fun i x ↦ x i
  have hind := TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ fairCoinBitMeasure
  have hmem : ∀ (S : Set ℕ) (j : ℕ), (eventCoords n j : Set ℕ) ⊆ S →
      MeasurableSet[TauCeti.Probability.blockSigma eval S] ((eventC n j)ᶜ) := fun S j hsub ↦ by
    rw [show (eventC n j)ᶜ = (⋂ c ∈ eventCoords n j, eval c ⁻¹' ({true} : Set Bool))ᶜ by
      ext; simp [eventC, eval]]
    exact MeasurableSet.compl (MeasurableSet.biInter (eventCoords n j).countable_toSet fun c hc ↦
      MeasurableSet.preimage MeasurableSet.of_discrete
        (TauCeti.Probability.measurable_blockSigma_of_mem (hsub hc)))
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hdisj : Disjoint (eventCoords n a : Set ℕ) (⋃ j ∈ s, (eventCoords n j : Set ℕ)) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦ Set.disjoint_iff.mpr fun c ⟨ha, hb⟩ ↦ has <| by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        exact (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp heq).1).2 ▸ hj
    have hb :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hind (fun c ↦ measurable_pi_apply c) hdisj
    have h2 : MeasurableSet[TauCeti.Probability.blockSigma eval
        (⋃ j ∈ s, (eventCoords n j : Set ℕ))] (⋂ j ∈ s, (eventC n j)ᶜ) :=
      MeasurableSet.biInter s.countable_toSet fun j hj ↦
        hmem _ j (Set.subset_iUnion₂_of_subset j hj Subset.rfl)
    rw [Finset.set_biInter_insert, Computability.fairCoinMeasure_def,
      (hb.indepSet_of_measurableSet (hmem _ a Subset.rfl) h2).measure_inter_eq_mul,
      ← Computability.fairCoinMeasure_def, ih, Finset.card_insert_of_notMem has, pow_succ' _ s.card,
      measure_compl (isOpen_eventC n a).measurableSet (measure_ne_top _ _), measure_univ,
      fairCoinMeasure_eventC]

private def openG (f : ℕ → ℕ) : Set (ℕ → Bool) := ⋃ n : ℕ, eventC n (f n)

private def nullSet (f : ℕ → ℕ) : Set (ℕ → ℕ → Bool) := {y | ∀ m : ℕ, y m ∈ openG f}

private lemma productCoinMeasure_nullSet (f : ℕ → ℕ) : productCoinMeasure (nullSet f) = 0 := by
  have hG : fairCoinMeasure (openG f) ≤ 1 / 2 := calc
    fairCoinMeasure (openG f) ≤ ∑' n : ℕ, fairCoinMeasure (eventC n (f n)) :=
      MeasureTheory.measure_iUnion_le _
    _ = (1 / 2 : ℝ≥0∞) ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := by
      simp_rw [fairCoinMeasure_eventC, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [← pow_add, add_comm]
    _ = 1 / 2 := by
      rw [one_div, ← ENNReal.inv_pow, ENNReal.tsum_geometric_two, ENNReal.inv_pow, pow_two,
        mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), mul_one]
  have hmG : MeasurableSet (openG f) := (isOpen_iUnion fun n ↦ isOpen_eventC n (f n)).measurableSet
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) fun M ↦
      (measure_mono (s := nullSet f) (t := (Finset.range M : Set ℕ).pi fun _ ↦ openG f)
        fun y hy m _ ↦ hy m).trans_eq (by rw [productCoinMeasure,
          Measure.infinitePi_pi _ fun _ _ ↦ hmG]; simp) |>.trans (pow_le_pow_left' hG M)) bot_le

private def prodCyl (s : List (List Bool)) : Set (ℕ → ℕ → Bool) :=
  ((Finset.range s.length : Set ℕ).pi fun i ↦ PiNat.wordCylinder (s.getD i []))

private lemma prodCyl_append (s : List (List Bool)) (w : List Bool) :
    prodCyl (s ++ [w]) = prodCyl s ∩ {y | y s.length ∈ PiNat.wordCylinder w} := by
  ext y; simp only [prodCyl, List.length_append, List.length_singleton, Set.mem_pi, Finset.mem_coe,
    Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, by simpa [List.getD_eq_getElem?_getD] using h s.length (by omega)⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi] using h i (by omega)
  · rintro ⟨h1, h2⟩ i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using h1 i hlt
    · simpa [List.getD_eq_getElem?_getD] using h2

private lemma productCoinMeasure_prodCyl (s : List (List Bool)) :
    productCoinMeasure (prodCyl s) =
      ∏ i ∈ Finset.range s.length, (1 / 2 : ℝ≥0∞) ^ (s.getD i []).length := by
  rw [prodCyl, productCoinMeasure,
    Measure.infinitePi_pi _ fun _ _ ↦ (PiNat.isOpen_wordCylinder _).measurableSet]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Computability.fairCoinMeasure_wordCylinder, one_div]

private lemma productCoinMeasure_prodCyl_pos (s : List (List Bool)) :
    0 < productCoinMeasure (prodCyl s) := by
  rw [productCoinMeasure_prodCyl, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun _ _ ↦ (ENNReal.pow_pos (by norm_num) _).ne'

private lemma productCoinMeasure_prodCyl_append (s : List (List Bool)) (w : List Bool) :
    productCoinMeasure (prodCyl (s ++ [w])) =
      productCoinMeasure (prodCyl s) * (1 / 2 : ℝ≥0∞) ^ w.length := by
  rw [productCoinMeasure_prodCyl, productCoinMeasure_prodCyl, List.length_append,
    List.length_singleton, Finset.prod_range_succ]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (Finset.mem_range.mp hi)])
    (by simp [List.getD_eq_getElem?_getD])

private noncomputable def alpha (m : ℕ) : ℝ≥0∞ := 1 - (1 / 2 : ℝ≥0∞) ^ (m + 1)

private def isGood (U : Set (ℕ → ℕ → Bool)) (s : List (List Bool)) : Prop :=
  productCoinMeasure (U ∩ prodCyl s) ≤ alpha s.length * productCoinMeasure (prodCyl s)

private def badUnion (U : Set (ℕ → ℕ → Bool)) (s : List (List Bool)) : Set (ℕ → Bool) :=
  ⋃ w ∈ {w : List Bool | ¬ isGood U (s ++ [w])}, PiNat.wordCylinder w

private lemma compl_badUnion_measure_ge {U : Set (ℕ → ℕ → Bool)} (hU : IsOpen U)
    {s : List (List Bool)} (hs : isGood U s) :
    (1 / 2 : ℝ≥0∞) ^ (s.length + 2) ≤ fairCoinMeasure (badUnion U s)ᶜ := by
  classical
  let W : Set (List Bool) := {w | ¬ isGood U (s ++ [w])}
  let Wmin : Set (List Bool) := {w ∈ W | ∀ k < w.length, w.take k ∉ W}
  have hUeq : badUnion U s = ⋃ w ∈ Wmin, PiNat.wordCylinder w := by
    ext x; simp only [badUnion, Set.mem_iUnion, exists_prop, Wmin, Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, hwW, hxw⟩ ↦ ?_, fun ⟨w, ⟨hwW, _⟩, hxw⟩ ↦ ⟨w, hwW, hxw⟩⟩
    have hex : ∃ k : ℕ, k ≤ w.length ∧ w.take k ∈ W := ⟨w.length, le_rfl, by simpa [W] using hwW⟩
    let k := Nat.find hex; have ⟨hkle, hkW⟩ := Nat.find_spec hex
    refine ⟨w.take k, ⟨hkW, fun j hj ↦ ?_⟩,
      (PiNat.wordCylinder_subset_wordCylinder_iff.mpr ⟨w.drop k, by simp⟩) hxw⟩
    have hj_lt : j < k := lt_of_lt_of_le hj (List.length_take_le k w)
    rw [List.take_take, min_eq_left hj_lt.le]
    exact fun h ↦ Nat.find_min hex hj_lt ⟨hj_lt.le.trans hkle, h⟩
  have hdisj : Wmin.PairwiseDisjoint PiNat.wordCylinder := fun w₁ h1 w₂ h2 hne ↦
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne <| by
      have hpref : ∀ {u v : List Bool}, x ∈ PiNat.wordCylinder u → x ∈ PiNat.wordCylinder v →
          u.length ≤ v.length → v.take u.length = u := fun hu hv hlen ↦
        List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
          rw [List.getElem_take]
          exact (PiNat.mem_wordCylinder_iff.mp hv i
            (lt_of_lt_of_le (by simpa [hlen] using hi) hlen)).symm.trans
            (PiNat.mem_wordCylinder_iff.mp hu i (by simpa [hlen] using hi))
      rcases lt_trichotomy w₁.length w₂.length with hlt | heq | hgt
      · exact absurd ((hpref hx1 hx2 hlt.le).symm ▸ h1.1) (h2.2 w₁.length hlt)
      · exact (hpref hx1 hx2 heq.le).symm.trans (by simp [heq])
      · exact absurd ((hpref hx2 hx1 hgt.le).symm ▸ h2.1) (h1.2 w₂.length hgt)
  have hmeas_V : fairCoinMeasure (badUnion U s) = ∑' w : Wmin, (1 / 2 : ℝ≥0∞) ^ w.1.length := by
    rw [hUeq, measure_biUnion (Set.to_countable Wmin) hdisj
      fun w _ ↦ (PiNat.isOpen_wordCylinder w).measurableSet]
    exact tsum_congr fun w ↦ by rw [Computability.fairCoinMeasure_wordCylinder, one_div]
  have hdisjU : Pairwise fun a b : Wmin ↦
      Disjoint (U ∩ prodCyl (s ++ [a.1])) (U ∩ prodCyl (s ++ [b.1])) := fun a b hab ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp
      (hdisj a.2 b.2 fun h ↦ hab (Subtype.ext h)) ((prodCyl_append s a.1 ▸ h1.2).2)
      ((prodCyl_append s b.1 ▸ h2.2).2)
  have hmul_le : alpha (s.length + 1) * productCoinMeasure (prodCyl s) *
      fairCoinMeasure (badUnion U s) ≤ alpha s.length * productCoinMeasure (prodCyl s) := calc
    alpha (s.length + 1) * productCoinMeasure (prodCyl s) * fairCoinMeasure (badUnion U s)
        = ∑' w : Wmin, alpha (s.length + 1) * productCoinMeasure (prodCyl (s ++ [w.1])) := by
          rw [hmeas_V, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun w ↦ by rw [productCoinMeasure_prodCyl_append, mul_assoc]
      _ ≤ ∑' w : Wmin, productCoinMeasure (U ∩ prodCyl (s ++ [w.1])) := tsum_le_tsum fun w ↦ by
          have hnot := w.2.1; change ¬ isGood U (s ++ [w.1]) at hnot
          rw [isGood, List.length_append, List.length_singleton, not_le] at hnot; exact hnot.le
      _ = productCoinMeasure (⋃ w : Wmin, U ∩ prodCyl (s ++ [w.1])) :=
          (measure_iUnion hdisjU fun w ↦ hU.measurableSet.inter (MeasurableSet.pi
            (Finset.countable_toSet _) fun _ _ ↦ (PiNat.isOpen_wordCylinder _).measurableSet)).symm
      _ ≤ productCoinMeasure (U ∩ prodCyl s) := MeasureTheory.measure_mono <| Set.iUnion_subset
          fun w ↦ Set.inter_subset_inter_right U (prodCyl_append s w.1 ▸ Set.inter_subset_left)
      _ ≤ alpha s.length * productCoinMeasure (prodCyl s) := hs
  have hstep : alpha (s.length + 1) * fairCoinMeasure (badUnion U s) ≤ alpha s.length :=
    (ENNReal.mul_le_mul_iff_left (productCoinMeasure_prodCyl_pos s).ne' (measure_ne_top _ _)).mp
      (by simpa [mul_assoc, mul_comm (productCoinMeasure (prodCyl s))] using hmul_le)
  have hadd : alpha s.length + (1 / 2 : ℝ≥0∞) ^ (s.length + 2) = alpha (s.length + 1) := by
    have hpow : (1 / 2 : ℝ≥0∞) ^ (s.length + 1) =
        (1 / 2 : ℝ≥0∞) ^ (s.length + 2) + (1 / 2 : ℝ≥0∞) ^ (s.length + 2) := by
      rw [show (1 / 2 : ℝ≥0∞) ^ (s.length + 1) = (1 / 2 : ℝ≥0∞) ^ (s.length + 2) * 2 by
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_pow]; norm_num; ring, mul_two]
    refine (ENNReal.add_right_inj (show (1 / 2 : ℝ≥0∞) ^ (s.length + 2) ≠ ⊤ by finiteness)).mp ?_
    rw [add_comm _ (alpha s.length + _), add_comm _ (alpha (s.length + 1)), add_assoc, ← hpow,
      alpha, tsub_add_cancel_of_le (pow_le_one' (by norm_num) _), alpha,
      tsub_add_cancel_of_le (pow_le_one' (by norm_num) _)]
  have hsum1 : fairCoinMeasure (badUnion U s) + fairCoinMeasure (badUnion U s)ᶜ = 1 :=
    (measure_add_measure_compl
      (isOpen_biUnion fun _ _ ↦ PiNat.isOpen_wordCylinder _).measurableSet).trans measure_univ
  exact (ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp <|
    calc alpha s.length + (1 / 2 : ℝ≥0∞) ^ (s.length + 2)
        = alpha (s.length + 1) * (fairCoinMeasure (badUnion U s) +
            fairCoinMeasure (badUnion U s)ᶜ) := by rw [hadd, hsum1, mul_one]
      _ = alpha (s.length + 1) * fairCoinMeasure (badUnion U s) +
            alpha (s.length + 1) * fairCoinMeasure (badUnion U s)ᶜ := mul_add _ _ _
      _ ≤ alpha s.length + fairCoinMeasure (badUnion U s)ᶜ :=
            add_le_add hstep ((mul_le_mul_left tsub_le_self _).trans_eq (one_mul _))

private lemma card_eventC_subset_badUnion_le {U : Set (ℕ → ℕ → Bool)} (hU : IsOpen U)
    {s : List (List Bool)} (hs : isGood U s) {n : ℕ} (hsn : s.length ≤ n) :
    (∀ F : Finset ℕ, (∀ j ∈ F, eventC n j ⊆ badUnion U s) → F.card ≤ 2 ^ (2 * n + 4)) ∧
      {j : ℕ | eventC n j ⊆ badUnion U s}.Finite := by
  have hbound : ∀ F : Finset ℕ, (∀ j ∈ F, eventC n j ⊆ badUnion U s) →
      F.card ≤ 2 ^ (2 * n + 4) := fun F hF ↦ by
    have hineq : (1 / 2 : ℝ≥0∞) ^ (n + 2) ≤ (1 - (1 / 2 : ℝ≥0∞) ^ (n + 2)) ^ F.card :=
      (pow_le_pow_right_of_le_one' (by norm_num) (Nat.add_le_add_right hsn 2)).trans
        ((compl_badUnion_measure_ge hU hs).trans <| (MeasureTheory.measure_mono
          (Set.subset_iInter₂ fun j hj ↦ Set.compl_subset_compl.mpr (hF j hj))).trans_eq
          (fairCoinMeasure_iInter_compl_eventC n F))
    have hr := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr hineq
    rw [ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le (pow_le_one' (by norm_num) _) ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_pow, show ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] at hr
    set p : ℝ := (1 / 2 : ℝ) ^ (n + 2); have hp_pos : 0 < p := by positivity
    have hp_le1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : p * (1 + (F.card : ℝ) * p) ≤ 1 := (mul_le_mul hr
      (by simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ p) F.card)
      (by positivity) (pow_nonneg (by linarith) _)).trans
      (by rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith))
    have h2 : (F.card : ℝ) * (p * p) ≤ 1 := by nlinarith
    have hpp : p * p = 1 / (2 : ℝ) ^ (2 * n + 4) := by
      dsimp only [p]; rw [← pow_add, one_div_pow]; ring_nf
    rw [hpp, mul_one_div, div_le_one (by positivity)] at h2; exact_mod_cast h2
  refine ⟨hbound, by_contra fun hinf ↦ ?_⟩
  obtain ⟨F, hFsub, _⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ (2 * n + 4) + 1)
  have := hbound F fun j hj ↦ hFsub hj; omega

private lemma exists_good_openG_subset_badUnion {U : Set (ℕ → ℕ → Bool)} (hU : IsOpen U)
    (hUle : productCoinMeasure U ≤ 1 / 2) (f : ℕ → ℕ) (hsub : nullSet f ⊆ U) :
    ∃ s : List (List Bool), isGood U s ∧ openG f ⊆ badUnion U s := by
  classical
  by_contra hno; push Not at hno
  have hstep : ∀ s : List (List Bool), isGood U s →
      ∃ w : List Bool, PiNat.wordCylinder w ⊆ openG f ∧ isGood U (s ++ [w]) := fun s hs ↦ by
    obtain ⟨x, hxG, hxnot⟩ := Set.not_subset.mp (hno s hs)
    obtain ⟨I, t, ht, hIsub⟩ :=
      isOpen_pi_iff.mp (isOpen_iUnion fun n ↦ isOpen_eventC n (f n)) x hxG
    let w : List Bool := List.ofFn fun i : Fin (I.sup _root_.id + 1) ↦ x i.1
    refine ⟨w, fun z hz ↦ hIsub fun i hi ↦ ?_, by_contra fun hbad ↦ hxnot (Set.mem_biUnion hbad
      (PiNat.mem_wordCylinder_iff.mpr fun i _ ↦ by simp only [w, List.getElem_ofFn]))⟩
    have hzi := PiNat.mem_wordCylinder_iff.mp hz i
      (by simpa [w] using Nat.lt_succ_of_le (Finset.le_sup (f := _root_.id) hi))
    simp only [w, List.getElem_ofFn] at hzi; exact hzi ▸ (ht i hi).2
  have hgood0 : isGood U [] := by
    have hhalf : alpha 0 = (1 / 2 : ℝ≥0∞) := by
      rw [alpha, zero_add, pow_one, ← ENNReal.add_left_inj (show (1 / 2 : ℝ≥0∞) ≠ ⊤ by finiteness),
        tsub_add_cancel_of_le (by norm_num), one_div, ENNReal.inv_two_add_inv_two]
    rw [isGood, show prodCyl [] = Set.univ by ext; simp [prodCyl], Set.inter_univ, List.length_nil,
      hhalf, measure_univ, mul_one]; exact hUle
  let recPair : ℕ → {s : List (List Bool) // isGood U s} := Nat.rec ⟨[], hgood0⟩ fun _ ih ↦
    ⟨ih.1 ++ [(hstep ih.1 ih.2).choose], (hstep ih.1 ih.2).choose_spec.2⟩
  have hlen : ∀ m : ℕ, (recPair m).1.length = m := fun m ↦ by
    induction m with | zero => rfl | succ m ih => simp [recPair, ih]
  have hget : ∀ m k : ℕ, k < m →
      (recPair m).1.getD k [] = (hstep (recPair k).1 (recPair k).2).choose := fun m ↦ by
    induction m with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro k hk; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simpa [recPair, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen m ▸ hlt)] using ih k hlt
      · simp [recPair, List.getD_eq_getElem?_getD, hlen k]
  have hKsub : (⋂ m : ℕ, prodCyl (recPair m).1) ⊆ U := fun y hy ↦ hsub fun k ↦ by
    have hmem : y k ∈ PiNat.wordCylinder ((recPair (k + 1)).1.getD k []) :=
      Set.mem_iInter.mp hy (k + 1) k (Finset.mem_range.mpr (by rw [hlen (k + 1)]; omega))
    rw [hget (k + 1) k (Nat.lt_succ_self k)] at hmem
    exact (hstep (recPair k).1 (recPair k).2).choose_spec.1 hmem
  obtain ⟨t, ht⟩ := hU.isClosed_compl.isCompact.elim_finite_subcover _
    (fun m ↦ (isClosed_set_pi fun _ _ ↦ PiNat.isClosed_wordCylinder _).isOpen_compl)
    (by rw [← Set.compl_iInter]; exact Set.compl_subset_compl.mpr hKsub)
  let M := t.sup _root_.id
  have hMsub : prodCyl (recPair M).1 ⊆ U := fun y hy ↦ by
    by_contra hyU; obtain ⟨m, hm, hym⟩ := Set.mem_iUnion₂.mp (ht hyU); refine hym fun k hk ↦ ?_
    have hkm : k < m := hlen m ▸ Finset.mem_range.mp hk
    have hyM : y k ∈ PiNat.wordCylinder ((recPair M).1.getD k []) := hy k (Finset.mem_range.mpr
      (by rw [hlen M]; exact lt_of_lt_of_le hkm (Finset.le_sup (f := _root_.id) hm)))
    change y k ∈ PiNat.wordCylinder ((recPair m).1.getD k [])
    rwa [hget M k (lt_of_lt_of_le hkm (Finset.le_sup (f := _root_.id) hm)), ← hget m k hkm] at hyM
  have hgoodM := (recPair M).2; rw [isGood, Set.inter_eq_right.mpr hMsub, alpha] at hgoodM
  exact not_lt_of_ge ((ENNReal.mul_le_mul_iff_left (productCoinMeasure_prodCyl_pos _).ne'
    (measure_ne_top _ _)).mp (by simpa using hgoodM))
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.pow_pos (by norm_num) _).ne')

private lemma slalomRel_tukeyLe_cofProdNull : slalomRel.TukeyLe (cofRelSystem prodNullIdeal) := by
  classical
  let d : ℕ → List (List Bool) := fun k ↦ (Encodable.decode (α := List (List Bool)) k).getD []
  let openSup : prodNullIdeal → Set (ℕ → ℕ → Bool) := fun N ↦
    (Set.exists_isOpen_lt_of_lt (μ := productCoinMeasure) N.1 (1 / 2)
      (by rw [show productCoinMeasure N.1 = 0 from N.2]; norm_num)).choose
  have hopenSup : ∀ N : prodNullIdeal, N.1 ⊆ openSup N ∧ IsOpen (openSup N) ∧
      productCoinMeasure (openSup N) ≤ 1 / 2 := fun N ↦
    have h := (Set.exists_isOpen_lt_of_lt (μ := productCoinMeasure) N.1 (1 / 2)
      (by rw [show productCoinMeasure N.1 = 0 from N.2]; norm_num)).choose_spec
    ⟨h.1, h.2.1, h.2.2.le⟩
  let slalomOf : prodNullIdeal → {S : ℕ → Finset ℕ // ∀ n, (S n).card ≤ 2 ^ (3 * n + 5)} :=
    fun N ↦ ⟨fun n ↦ (Finset.range (n + 1)).biUnion fun k ↦
      if h : (d k).length ≤ n ∧ isGood (openSup N) (d k) then
        (card_eventC_subset_badUnion_le (hopenSup N).2.1 h.2 h.1).2.toFinset else ∅,
    fun n ↦ Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun k _ ↦ by
      split_ifs with h
      · exact (card_eventC_subset_badUnion_le (hopenSup N).2.1 h.2 h.1).1 _ (by simp)
      · simp).trans <| (by simp : ∑ _ ∈ Finset.range (n + 1), 2 ^ (2 * n + 4) =
        (n + 1) * 2 ^ (2 * n + 4)).trans_le <| (Nat.mul_le_mul_right _
        Nat.lt_two_pow_self.le).trans_eq (by rw [← pow_add]; congr 1; omega)⟩
  refine ⟨fun f ↦ ⟨nullSet f, productCoinMeasure_nullSet f⟩, slalomOf, fun f N hsub ↦ ?_⟩
  obtain ⟨s, hsGood, hsSub⟩ := exists_good_openG_subset_badUnion (hopenSup N).2.1 (hopenSup N).2.2 f
    (hsub.trans (hopenSup N).1)
  let k₀ := Encodable.encode s; have hdk : d k₀ = s := by simp [d, k₀]
  refine Filter.eventually_atTop.mpr ⟨max k₀ s.length, fun n hn ↦ Finset.mem_biUnion.mpr
    ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (le_max_left _ _) hn)), ?_⟩⟩
  have hcond : (d k₀).length ≤ n ∧ isGood (openSup N) (d k₀) :=
    ⟨hdk ▸ le_trans (le_max_right _ _) hn, hdk ▸ hsGood⟩
  split_ifs; exact (Set.Finite.mem_toFinset _).mpr <|
    (Set.subset_iUnion (fun m ↦ eventC m (f m)) n).trans (hdk ▸ hsSub)

/-- **Bartoszyński's additivity inequality**:
$\mathrm{add}(\mathcal{N}) \le \mathrm{add}(\mathcal{M})$. -/
theorem addNull_le_addMeager : Cichon.Lebesgue.addNull ≤ Cichon.Baire.addMeager := by
  have h := PaperLib.Order.RelSys.bfrak_le_of_tukeyLe
    slalomRel_tukeyLe_cofProdNull slalomRel_unbounded
  rw [cofRelSystem_bfrak, prodNullIdeal_add_cof.1] at h; exact h.trans slalomRel_bfrak_le_addMeager

/-- **Bartoszyński's cofinality inequality**:
$\mathrm{cof}(\mathcal{M}) \le \mathrm{cof}(\mathcal{N})$. -/
theorem cofMeager_le_cofNull : Cichon.Baire.cofMeager ≤ Cichon.Lebesgue.cofNull := by
  have h := PaperLib.Order.RelSys.dfrak_le_of_tukeyLe
    slalomRel_tukeyLe_cofProdNull (cofRelSystem_bounded _)
  rw [cofRelSystem_dfrak, prodNullIdeal_add_cof.2] at h; exact cofMeager_le_slalomRel_dfrak.trans h
end Bartoszynski

/-! ### Section 6: Complete Cichoń Diagram and Non-Vacuity Witnesses -/

section MasterAndWitnesses
/-- **Cichoń's diagram (Bartoszyński–Miller–Rothberger–Truss order theorem)**: full conjunction of
all ordering inequalities among the ten cardinal invariants `add(𝒩), add(ℳ), 𝔟, cov(𝒩), non(ℳ),
cov(ℳ), non(𝒩), 𝔡, cof(ℳ), cof(𝒩)` between `ℵ₁` and `𝔠`, the Miller–Truss equalities, and
regularity of `add(𝒩)`, `add(ℳ)`, and `𝔟`. -/
theorem cichonDiagram_bartoszynskiMiller_order :
    (Cardinal.aleph 1 ≤ Cichon.Lebesgue.addNull ∧
      Cichon.Lebesgue.addNull ≤ Cichon.Lebesgue.covNull ∧
      Cichon.Lebesgue.covNull ≤ Cichon.Baire.nonMeager ∧
        Cichon.Baire.nonMeager ≤ Cichon.Baire.cofMeager ∧
      Cichon.Baire.cofMeager ≤ Cichon.Lebesgue.cofNull ∧ Cichon.Lebesgue.cofNull ≤ 𝔠) ∧
    (Cichon.Lebesgue.addNull ≤ Cichon.Baire.addMeager ∧
      Cichon.Baire.addMeager ≤ PaperLib.Cardinal.Baire.covMeager ∧
      PaperLib.Cardinal.Baire.covMeager ≤ Cardinal.lebesgueNonNullNumber ∧
      Cardinal.lebesgueNonNullNumber ≤ Cichon.Lebesgue.cofNull) ∧
    (Cichon.Baire.addMeager ≤ Cardinal.boundingNumber ∧
      Cardinal.boundingNumber ≤ Cichon.Baire.nonMeager ∧
      Cardinal.boundingNumber ≤ Cardinal.dominatingNumber ∧
        PaperLib.Cardinal.Baire.covMeager ≤ Cardinal.dominatingNumber ∧
      Cardinal.dominatingNumber ≤ Cichon.Baire.cofMeager) ∧
    (Cichon.Baire.addMeager = min Cardinal.boundingNumber PaperLib.Cardinal.Baire.covMeager ∧
      Cichon.Baire.cofMeager = max Cardinal.dominatingNumber Cichon.Baire.nonMeager) ∧
    (Cichon.Lebesgue.addNull.IsRegular ∧ Cichon.Baire.addMeager.IsRegular ∧
      Cardinal.boundingNumber.IsRegular) :=
  ⟨⟨Cichon.Lebesgue.aleph_one_le_addNull, Cichon.Lebesgue.addNull_le_covNull,
      rothberger_inequalities.1, Cichon.Baire.nonMeager_le_cofMeager, cofMeager_le_cofNull,
      Cichon.Lebesgue.cofNull_le_continuum⟩,
    ⟨addNull_le_addMeager, Cichon.Baire.addMeager_le_covMeager, rothberger_inequalities.2,
      Cichon.Lebesgue.lebesgueNonNullNumber_le_cofNull⟩,
    ⟨Cichon.Baire.addMeager_le_boundingNumber, Cichon.Baire.boundingNumber_le_nonMeager,
      Cardinal.boundingNumber_le_dominatingNumber, Cichon.covMeager_baire_le_dominatingNumber,
      Cichon.Baire.dominatingNumber_le_cofMeager⟩,
    ⟨addMeager_eq_minBoundingCovMeager, cofMeager_eq_maxDominatingNonMeager⟩,
    ⟨addNull_isRegular, addMeager_isRegular, Cichon.boundingNumber_isRegular⟩⟩

/- Non-vacuity witness for `tukeyGaloisMorphism_dualNormInequality` on `domRelSystem` and
`slalomRel`, together with `cantorIntervalMeager` and `denseNullGDeltaCantor`. -/
example :
    (∃ (ψMinus : (ℕ → ℕ) → (ℕ → ℕ))
       (ψPlus : {S : ℕ → Finset ℕ // ∀ n, (S n).card ≤ 2 ^ (3 * n + 5)} → (ℕ → ℕ)),
      domRelSystem.IsTukeyMorphism slalomRel ψMinus ψPlus) ∧
    IsMeagre (cantorIntervalMeager _root_.id fun _ ↦ false) ∧
    (fairCoinMeasure denseNullGDeltaCantor = 0 ∧ IsMeagre (denseNullGDeltaCantorᶜ)) :=
  ⟨⟨_root_.id, fun S n ↦ (S.1 n).sup _root_.id,
      fun _ _ h ↦ h.mono fun _ hn ↦ Finset.le_sup (f := _root_.id) hn⟩,
    isMeagre_cantorIntervalMeager strictMono_id _,
    ⟨fairCoinMeasure_denseNullGDeltaCantor, isMeagre_compl_denseNullGDeltaCantor⟩⟩
end MasterAndWitnesses

end PaperLib.SetTheory.CichonDiagram
