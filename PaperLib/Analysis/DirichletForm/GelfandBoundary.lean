/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Capacity
public import PaperLib.Topology.ContinuousMap.Cocompact.ZeroExtension
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Analysis.DirichletForm.OrderIdeal
import PaperLib.Topology.ContinuousMap.Cocompact.Basic
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Gelfand Boundary Representation for Regular Dirichlet Forms

Constructs the locally compact Polish Gelfand-spectrum compactification `GelfandSpace 𝒞` of a
countably generated non-unital subalgebra `𝒞 ≤ (X →ᵇ ℝ)` with `ccInSubalgebra 𝒞` uniformly
dense in `C_c(X, ℝ)`, proves `gelfandEmbed 𝒞` is an open dense embedding and
`C₀(GelfandSpace 𝒞, ℝ) ≃ₙₐ[ℝ] 𝒞.topologicalClosure`, transfers Radon measures and Dirichlet forms
to regular Dirichlet forms on `GelfandSpace 𝒞` (unique up to unitary order isomorphism), and gives
a `[Nontrivial]` regularity witness on `Bool`.

## Main declarations

* Spectrum: `complexifyClosure`, `unitizedComplexClosure`, `ofRealUnitized`, `GelfandSpace`,
  `secondCountableTopology_gelfandSpace`, `polishSpace_gelfandSpace`.
* Embedding & extension: `ccInSubalgebra`, `gelfandEmbed`, `isOpenEmbedding_gelfandEmbed`,
  `denseRange_gelfandEmbed`, `gelfandExtendIso`, `gelfandBoundary`.
* Regularity transfer: `gelfandMeasure`, `gelfandRestrictLp`, `gelfandTransferForm`,
  `gelfandTransferForm_isRegular`, `gelfandTransferIntertwiner`.
* Concrete witness (`Analysis`): `boolTopSubalgebra`, `gelfandEmbedHomeoBool`,
  `gelfandBoundary_bool_eq_empty`, `isRegularDirichletForm_gelfandTransferForm_boolTwoPoint`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open CompactlySupportedContinuousMap (IsUniformlyDense)
open WeakDual (characterSpace)
open scoped BoundedContinuousFunction CompactlySupported ENNReal InnerProductSpace NNReal
open scoped Uniformity ZeroAtInfty

namespace Analysis
open ClosedMarkovForm (FormHilbert)
namespace DirichletForm

/-! ### Section 1: Complexification, Unitization, and Gelfand Spectrum -/

section ComplexificationAndSpectrum
variable {X : Type*} [TopologicalSpace X]

private def ofRealBCF : (X →ᵇ ℝ) →ₐ[ℝ] (X →ᵇ ℂ) where
  toFun := Complex.ofRealCLM.compLeftContinuousBounded X
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp [Algebra.algebraMap_eq_smul_one]

@[simp] private lemma ofRealBCF_apply (f : X →ᵇ ℝ) (x : X) : ofRealBCF f x = (f x : ℂ) := rfl

private lemma norm_ofRealBCF (f : X →ᵇ ℝ) : ‖ofRealBCF f‖ = ‖f‖ :=
  le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x ↦ by
    simpa [Complex.norm_real] using f.norm_coe_le_norm x)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
      simpa [Complex.norm_real] using (ofRealBCF f).norm_coe_le_norm x)

private def reBCF : (X →ᵇ ℂ) →L[ℝ] (X →ᵇ ℝ) := Complex.reCLM.compLeftContinuousBounded X

private def imBCF : (X →ᵇ ℂ) →L[ℝ] (X →ᵇ ℝ) := Complex.imCLM.compLeftContinuousBounded X

@[simp] private lemma reBCF_apply (h : X →ᵇ ℂ) (x : X) : reBCF h x = (h x).re := rfl

@[simp] private lemma imBCF_apply (h : X →ᵇ ℂ) (x : X) : imBCF h x = (h x).im := rfl

/-- Complexification `{f + I • g | f, g ∈ 𝒞.topologicalClosure}` in `X →ᵇ ℂ`. -/
def complexifyClosure (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)) :
    NonUnitalStarSubalgebra ℂ (X →ᵇ ℂ) where
  carrier := {h : X →ᵇ ℂ | reBCF h ∈ 𝒞.topologicalClosure ∧ imBCF h ∈ 𝒞.topologicalClosure}
  zero_mem' := by simp
  add_mem' a b := ⟨by simpa [map_add] using 𝒞.topologicalClosure.add_mem a.1 b.1,
    by simpa [map_add] using 𝒞.topologicalClosure.add_mem a.2 b.2⟩
  smul_mem' c {h} hh := by
    let A := 𝒞.topologicalClosure
    rw [Set.mem_ofPred_eq,
      show reBCF (c • h) = c.re • reBCF h - c.im • imBCF h from by ext; simp [Complex.mul_re],
      show imBCF (c • h) = c.re • imBCF h + c.im • reBCF h from by ext; simp [Complex.mul_im]]
    exact ⟨A.sub_mem (A.smul_mem c.re hh.1) (A.smul_mem c.im hh.2),
      A.add_mem (A.smul_mem c.re hh.2) (A.smul_mem c.im hh.1)⟩
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    let A := 𝒞.topologicalClosure
    rw [Set.mem_ofPred_eq,
      show reBCF (h₁ * h₂) = reBCF h₁ * reBCF h₂ - imBCF h₁ * imBCF h₂ from by
        ext; simp [Complex.mul_re],
      show imBCF (h₁ * h₂) = reBCF h₁ * imBCF h₂ + imBCF h₁ * reBCF h₂ from by
        ext; simp [Complex.mul_im]]
    exact ⟨A.sub_mem (A.mul_mem hh₁.1 hh₂.1) (A.mul_mem hh₁.2 hh₂.2),
      A.add_mem (A.mul_mem hh₁.1 hh₂.2) (A.mul_mem hh₁.2 hh₂.1)⟩
  star_mem' {h} hh := by
    rw [Set.mem_ofPred_eq, show reBCF (star h) = reBCF h from by ext; simp,
      show imBCF (star h) = -imBCF h from by ext; simp]
    exact ⟨hh.1, 𝒞.topologicalClosure.neg_mem hh.2⟩

lemma complexifyClosure_def (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)) :
    (complexifyClosure 𝒞 : Set (X →ᵇ ℂ)) =
      {h : X →ᵇ ℂ | Complex.reCLM.compLeftContinuousBounded X h ∈ 𝒞.topologicalClosure ∧
        Complex.imCLM.compLeftContinuousBounded X h ∈ 𝒞.topologicalClosure} := by rfl

@[simp, grind =] lemma mem_complexifyClosure_iff {𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)}
    {h : X →ᵇ ℂ} :
    h ∈ complexifyClosure 𝒞 ↔
      (Complex.reCLM.compLeftContinuousBounded X h ∈ 𝒞.topologicalClosure ∧
        Complex.imCLM.compLeftContinuousBounded X h ∈ 𝒞.topologicalClosure) := by rfl

private lemma ofRealBCF_mem_complexifyClosure {𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)}
    {f : X →ᵇ ℝ} (hf : f ∈ 𝒞.topologicalClosure) : ofRealBCF f ∈ complexifyClosure 𝒞 := by
  rw [mem_complexifyClosure_iff]; change reBCF _ ∈ _ ∧ imBCF _ ∈ _
  rw [show reBCF (ofRealBCF f) = f by ext; simp, show imBCF (ofRealBCF f) = 0 by ext; simp]
  exact ⟨hf, 𝒞.topologicalClosure.zero_mem⟩

section WithSubalgebra1
variable (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ))

/-- `complexifyClosure 𝒞` is uniformly closed in `X →ᵇ ℂ`. -/
theorem isClosed_complexifyClosure : IsClosed (complexifyClosure 𝒞 : Set (X →ᵇ ℂ)) :=
  complexifyClosure_def 𝒞 ▸ (𝒞.isClosed_topologicalClosure.preimage reBCF.continuous).inter
    (𝒞.isClosed_topologicalClosure.preimage imBCF.continuous)

/-- Unital complex `⋆`-subalgebra of `X →ᵇ ℂ` generated by `complexifyClosure 𝒞` and `1`. -/
def unitizedComplexClosure : StarSubalgebra ℂ (X →ᵇ ℂ) :=
  StarAlgebra.adjoin ℂ (complexifyClosure 𝒞 : Set (X →ᵇ ℂ))

lemma unitizedComplexClosure_def :
    unitizedComplexClosure 𝒞 = StarAlgebra.adjoin ℂ (complexifyClosure 𝒞 : Set (X →ᵇ ℂ)) := by rfl

private lemma mem_unitizedComplexClosure_iff (h : X →ᵇ ℂ) :
    h ∈ unitizedComplexClosure 𝒞 ↔
      ∃ (c : ℂ) (a : X →ᵇ ℂ), a ∈ complexifyClosure 𝒞 ∧ h = c • (1 : X →ᵇ ℂ) + a := by
  let A := complexifyClosure 𝒞
  refine ⟨fun hh ↦ ?_, fun ⟨c, a, ha, he⟩ ↦
    he ▸ add_mem (SMulMemClass.smul_mem c (one_mem _)) (StarAlgebra.subset_adjoin ℂ _ ha)⟩
  rw [unitizedComplexClosure_def] at hh
  induction hh using StarAlgebra.adjoin_induction with
  | mem x hx => exact ⟨0, x, hx, by simp⟩
  | algebraMap c => exact ⟨c, 0, A.zero_mem, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨c₁, a₁, ha₁, rfl⟩ := hx; obtain ⟨c₂, a₂, ha₂, rfl⟩ := hy
    exact ⟨c₁ + c₂, a₁ + a₂, A.add_mem ha₁ ha₂, by rw [add_smul]; abel⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨c₁, a₁, ha₁, rfl⟩ := hx; obtain ⟨c₂, a₂, ha₂, rfl⟩ := hy
    refine ⟨c₁ * c₂, c₁ • a₂ + c₂ • a₁ + a₁ * a₂, A.add_mem (A.add_mem
      (A.smul_mem c₁ ha₂) (A.smul_mem c₂ ha₁)) (A.mul_mem ha₁ ha₂), ?_⟩
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, one_mul, mul_one,
      smul_smul, mul_comm c₂ c₁]; abel
  | star _ _ hx =>
    obtain ⟨c, a, ha, rfl⟩ := hx
    exact ⟨star c, star a, star_mem ha, by simp [star_add, star_smul]⟩

/-- `unitizedComplexClosure 𝒞` is uniformly closed, giving a unital commutative `C*`-algebra. -/
theorem isClosed_unitizedComplexClosure :
    IsClosed (unitizedComplexClosure 𝒞 : Set (X →ᵇ ℂ)) := by
  let A := complexifyClosure 𝒞
  by_cases h1 : (1 : X →ᵇ ℂ) ∈ A
  · have heq : (unitizedComplexClosure 𝒞 : Set (X →ᵇ ℂ)) = (A : Set _) := by
      ext h; rw [SetLike.mem_coe, SetLike.mem_coe, mem_unitizedComplexClosure_iff]
      exact ⟨fun ⟨c, a, ha, he⟩ ↦ he ▸ A.add_mem (A.smul_mem c h1) ha, fun hh ↦ ⟨0, h, hh, by simp⟩⟩
    exact heq ▸ isClosed_complexifyClosure 𝒞
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp ((isClosed_complexifyClosure 𝒞).isOpen_compl.mem_nhds h1)
  have hlow (c : ℂ) (a : X →ᵇ ℂ) (ha : a ∈ A) : δ * ‖c‖ ≤ ‖c • (1 : X →ᵇ ℂ) + a‖ := by
    by_cases hc : c = 0; · simp [hc]
    have hd := not_lt.mp <| Metric.mem_ball.not.mp fun hm ↦ hball hm (A.neg_mem (A.smul_mem c⁻¹ ha))
    rw [dist_eq_norm, show -(c⁻¹ • a) - (1 : X →ᵇ ℂ) = -((1 : X →ᵇ ℂ) + c⁻¹ • a) by abel,
      norm_neg] at hd
    rw [show c • (1 : X →ᵇ ℂ) + a = c • ((1 : X →ᵇ ℂ) + c⁻¹ • a) by
      rw [smul_add, smul_inv_smul₀ hc], norm_smul]
    exact (mul_le_mul_of_nonneg_right hd (norm_nonneg c)).trans_eq (mul_comm _ _)
  rw [← closure_subset_iff_isClosed]; intro y hy; rw [Metric.mem_closure_iff] at hy
  choose u hum hud using fun n : ℕ ↦ hy ((n + 1 : ℝ)⁻¹) (by positivity)
  choose c a ham hue using fun n : ℕ ↦ (mem_unitizedComplexClosure_iff 𝒞 (u n)).mp (hum n)
  have htu : Tendsto u atTop (𝓝 y) := Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N, hN⟩ := exists_nat_one_div_lt hε
    ⟨N, fun n hn ↦ (dist_comm (u n) y ▸ hud n).trans_le
      (by simpa [one_div] using le_trans (Nat.one_div_le_one_div hn) hN.le)⟩
  have hcc : CauchySeq c := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htu.cauchySeq (δ * ε) (mul_pos hδ hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hb := hlow (c m - c n) (a m - a n) (A.sub_mem (ham m) (ham n))
    rw [show (c m - c n) • (1 : X →ᵇ ℂ) + (a m - a n) = u m - u n by
      rw [hue m, hue n, sub_smul]; abel] at hb
    have hd : ‖u m - u n‖ < δ * ε := by simpa [dist_eq_norm] using hN m hm n hn
    rw [dist_eq_norm]; nlinarith
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hcc
  have hat : Tendsto a atTop (𝓝 (y - c₀ • (1 : X →ᵇ ℂ))) :=
    (show a = fun n ↦ u n - c n • (1 : X →ᵇ ℂ) from funext fun n ↦ by rw [hue n]; abel) ▸
      htu.sub (hc₀.smul tendsto_const_nhds)
  exact (mem_unitizedComplexClosure_iff 𝒞 y).mpr ⟨c₀, y - c₀ • (1 : X →ᵇ ℂ),
    (isClosed_complexifyClosure 𝒞).mem_of_tendsto hat (Eventually.of_forall ham), by abel⟩

/-- The unital commutative `C*`-algebra instance on `unitizedComplexClosure 𝒞`. -/
instance instCommCStarAlgebraUnitizedComplexClosure :
    CommCStarAlgebra (unitizedComplexClosure 𝒞) :=
  StarSubalgebra.commCStarAlgebra _ (h_closed := isClosed_unitizedComplexClosure 𝒞)

/-- Embed an element of `𝒞.topologicalClosure` into `unitizedComplexClosure 𝒞`. -/
def ofRealUnitized (f : 𝒞.topologicalClosure) : unitizedComplexClosure 𝒞 :=
  ⟨ofRealBCF (f : X →ᵇ ℝ), StarAlgebra.subset_adjoin ℂ _ (ofRealBCF_mem_complexifyClosure f.2)⟩

lemma ofRealUnitized_def (f : 𝒞.topologicalClosure) :
    (ofRealUnitized 𝒞 f : X →ᵇ ℂ) =
      Complex.ofRealCLM.compLeftContinuousBounded X (f : X →ᵇ ℝ) := by rfl

@[simp, grind =] lemma coe_ofRealUnitized (f : 𝒞.topologicalClosure) :
    ((ofRealUnitized 𝒞 f : unitizedComplexClosure 𝒞) : X →ᵇ ℂ) =
      Complex.ofRealCLM.compLeftContinuousBounded X (f : X →ᵇ ℝ) := by rfl

@[simp, grind =] lemma star_ofRealUnitized (f : 𝒞.topologicalClosure) :
    star (ofRealUnitized 𝒞 f) = ofRealUnitized 𝒞 f := by ext x; simp [coe_ofRealUnitized]

/-- The locally compact Gelfand spectrum `𝒦` of `𝒞`: characters on `unitizedComplexClosure 𝒞`
not vanishing identically on `𝒞.topologicalClosure`. -/
structure GelfandSpace where
  /-- Underlying multiplicative functional in `characterSpace ℂ (unitizedComplexClosure 𝒞)`. -/
  toCharacter : characterSpace ℂ (unitizedComplexClosure 𝒞)
  /-- Nonvanishing on the real closure `𝒞.topologicalClosure`. -/
  nonvanishing : ∃ f : 𝒞.topologicalClosure, toCharacter (ofRealUnitized 𝒞 f) ≠ 0

/-- Weak-* induced topology on `GelfandSpace 𝒞`. -/
instance instTopologicalSpaceGelfandSpace : TopologicalSpace (GelfandSpace 𝒞) :=
  TopologicalSpace.induced GelfandSpace.toCharacter inferInstance

private def gelfandOpenSet : Set (characterSpace ℂ (unitizedComplexClosure 𝒞)) :=
  {φ | ∃ f : 𝒞.topologicalClosure, φ (ofRealUnitized 𝒞 f) ≠ 0}

private lemma isOpen_gelfandOpenSet : IsOpen (gelfandOpenSet 𝒞) := by
  rw [show gelfandOpenSet 𝒞 = ⋃ f : 𝒞.topologicalClosure,
    {φ : characterSpace ℂ (unitizedComplexClosure 𝒞) | φ (ofRealUnitized 𝒞 f) ≠ 0} by
      ext φ; simp [gelfandOpenSet]]
  exact isOpen_iUnion fun f ↦ isOpen_compl_singleton.preimage
    ((WeakDual.eval_continuous (ofRealUnitized 𝒞 f)).comp continuous_induced_dom)

private def gelfandHomeoOpen : GelfandSpace 𝒞 ≃ₜ gelfandOpenSet 𝒞 where
  toFun φ := ⟨φ.toCharacter, φ.nonvanishing⟩; invFun φ := ⟨φ.1, φ.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

/-- `GelfandSpace 𝒞` is Hausdorff. -/
instance instT2SpaceGelfandSpace : T2Space (GelfandSpace 𝒞) := (gelfandHomeoOpen 𝒞).symm.t2Space

/-- `GelfandSpace 𝒞` is locally compact. -/
instance instLocallyCompactSpaceGelfandSpace : LocallyCompactSpace (GelfandSpace 𝒞) :=
  have := (isOpen_gelfandOpenSet 𝒞).locallyCompactSpace
  (gelfandHomeoOpen 𝒞).isOpenEmbedding.locallyCompactSpace

/-- The Borel measurable structure on `GelfandSpace 𝒞`. -/
instance instMeasurableSpaceGelfandSpace : MeasurableSpace (GelfandSpace 𝒞) :=
  borel (GelfandSpace 𝒞)

/-- `GelfandSpace 𝒞` carries its Borel `σ`-algebra. -/
instance instBorelSpaceGelfandSpace : BorelSpace (GelfandSpace 𝒞) := ⟨rfl⟩

end WithSubalgebra1

@[ext] theorem GelfandSpace.ext {𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)} {φ ψ : GelfandSpace 𝒞}
    (h : φ.toCharacter = ψ.toCharacter) : φ = ψ := by cases φ; cases ψ; simp_all

private def ratLayers (S : Set (X →ᵇ ℝ)) : ℕ → Set (X →ᵇ ℝ)
  | 0 => S
  | n + 1 => let T := ratLayers S n
    T ∪ {0} ∪ Set.image2 (· + ·) T T ∪ Set.image2 (· * ·) T T ∪
      Set.image2 (fun (q : ℚ) (a : X →ᵇ ℝ) ↦ (q : ℝ) • a) Set.univ T

private lemma ratLayers_mono (S : Set (X →ᵇ ℝ)) {m n : ℕ} (h : m ≤ n) :
    ratLayers S m ⊆ ratLayers S n :=
  Nat.le_induction Subset.rfl (fun _ _ ih _ hx ↦ Or.inl (Or.inl (Or.inl (Or.inl (ih hx))))) n h

private lemma countable_ratLayers {S : Set (X →ᵇ ℝ)} (hS : S.Countable) (n : ℕ) :
    (ratLayers S n).Countable := by
  induction n with
  | zero => exact hS
  | succ _ ih => exact (((ih.union (Set.countable_singleton 0)).union (ih.image2 ih _)).union
      (ih.image2 ih _)).union (Set.countable_univ.image2 ih _)

private lemma separable_closure_of_countable_adjoin {𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)}
    {S : Set (X →ᵇ ℝ)} (hS : S.Countable) (hadj : NonUnitalAlgebra.adjoin ℝ S = 𝒞) :
    ∃ D : Set (X →ᵇ ℝ), D.Countable ∧ D ⊆ 𝒞.topologicalClosure ∧
      (𝒞.topologicalClosure : Set (X →ᵇ ℝ)) ⊆ closure D := by
  let D : Set (X →ᵇ ℝ) := ⋃ n : ℕ, ratLayers S n
  have hD_sub : D ⊆ (𝒞 : Set (X →ᵇ ℝ)) := Set.iUnion_subset fun n ↦ by
    induction n with
    | zero => exact hadj ▸ NonUnitalAlgebra.subset_adjoin ℝ
    | succ _ ih =>
      rintro x ((((hx | rfl) | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) | ⟨q, _, a, ha, rfl⟩)
      exacts [ih hx, 𝒞.zero_mem, 𝒞.add_mem (ih ha) (ih hb),
        𝒞.mul_mem (ih ha) (ih hb), 𝒞.smul_mem (q : ℝ) (ih ha)]
  let clD : NonUnitalSubalgebra ℝ (X →ᵇ ℝ) :=
    { carrier := closure D
      zero_mem' := subset_closure (Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inr rfl)))⟩)
      add_mem' := fun {a b} ha hb ↦ map_mem_closure₂ continuous_add ha hb fun _ ha' _ hb' ↦
        let ⟨m, hm⟩ := Set.mem_iUnion.mp ha'; let ⟨n, hn⟩ := Set.mem_iUnion.mp hb'
        Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr
          ⟨_, ratLayers_mono S (le_max_left m n) hm,
           _, ratLayers_mono S (le_max_right m n) hn, rfl⟩))⟩
      mul_mem' := fun {a b} ha hb ↦ map_mem_closure₂ continuous_mul ha hb fun _ ha' _ hb' ↦
        let ⟨m, hm⟩ := Set.mem_iUnion.mp ha'; let ⟨n, hn⟩ := Set.mem_iUnion.mp hb'
        Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ⟨_,
          ratLayers_mono S (le_max_left m n) hm, _, ratLayers_mono S (le_max_right m n) hn, rfl⟩)⟩
      smul_mem' := fun r {a} ha ↦ map_mem_closure₂ continuous_smul
          ((Rat.denseRange_cast (𝕜 := ℝ)).closure_range ▸ Set.mem_univ r) ha fun _ hq _ hda ↦ by
        rcases hq with ⟨q, rfl⟩; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hda
        exact Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨q, Set.mem_univ q, _, hm, rfl⟩⟩ }
  exact ⟨D, Set.countable_iUnion (countable_ratLayers hS), hD_sub.trans 𝒞.le_topologicalClosure,
    𝒞.topologicalClosure_minimal (t := clD) (hadj ▸ NonUnitalAlgebra.adjoin_le
      ((Set.subset_iUnion (ratLayers S) 0).trans subset_closure)) isClosed_closure⟩

private lemma polishSpace_characterSpace_of_countablyGenerated
    {𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)}
    (hgen : ∃ S : Set (X →ᵇ ℝ), S.Countable ∧ NonUnitalAlgebra.adjoin ℝ S = 𝒞) :
    PolishSpace (characterSpace ℂ (unitizedComplexClosure 𝒞)) := by
  rcases hgen with ⟨S, hS, hadj⟩
  obtain ⟨D, hDc, hDs, hcl⟩ := separable_closure_of_countable_adjoin hS hadj
  have : Countable D := hDc.to_subtype
  let mkE : ℚ × ℚ × D × D → unitizedComplexClosure 𝒞 := fun p ↦
    (((p.1 : ℝ) : ℂ) + Complex.I * ((p.2.1 : ℝ) : ℂ)) • (1 : unitizedComplexClosure 𝒞) +
      ofRealUnitized 𝒞 ⟨p.2.2.1.1, hDs p.2.2.1.2⟩ +
      Complex.I • ofRealUnitized 𝒞 ⟨p.2.2.2.1, hDs p.2.2.2.2⟩
  have : TopologicalSpace.SeparableSpace (unitizedComplexClosure 𝒞) :=
    ⟨⟨Set.range mkE, Set.countable_range mkE, fun x ↦ by
      rcases (mem_unitizedComplexClosure_iff 𝒞 (x : X →ᵇ ℂ)).mp x.2 with ⟨c, a, ha, hxeq⟩
      rw [Metric.mem_closure_iff]; intro ε hε
      have hrat (r : ℝ) : ∃ q : ℚ, dist r (q : ℝ) < ε / 4 := by
        obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp ((Rat.denseRange_cast (𝕜 := ℝ))
          |>.closure_range ▸ Set.mem_univ r) (ε / 4) (by positivity)
        exact ⟨q, hq⟩
      obtain ⟨d₁, hm₁, hd₁⟩ := Metric.mem_closure_iff.mp
        (hcl (mem_complexifyClosure_iff.mp ha).1) (ε / 4) (by positivity)
      obtain ⟨d₂, hm₂, hd₂⟩ := Metric.mem_closure_iff.mp
        (hcl (mem_complexifyClosure_iff.mp ha).2) (ε / 4) (by positivity)
      obtain ⟨q₁, hq₁⟩ := hrat c.re; obtain ⟨q₂, hq₂⟩ := hrat c.im
      refine ⟨mkE (q₁, q₂, ⟨d₁, hm₁⟩, ⟨d₂, hm₂⟩), Set.mem_range_self _, ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm, show (x : X →ᵇ ℂ) -
          (mkE (q₁, q₂, ⟨d₁, hm₁⟩, ⟨d₂, hm₂⟩) : X →ᵇ ℂ) =
          (((c.re - (q₁ : ℝ) : ℝ) : ℂ) • (1 : X →ᵇ ℂ) +
            (Complex.I * ((c.im - (q₂ : ℝ) : ℝ) : ℂ)) • (1 : X →ᵇ ℂ)) +
            (ofRealBCF (reBCF a - d₁) + Complex.I • ofRealBCF (imBCF a - d₂)) from by
        ext y; change (x : X →ᵇ ℂ) y - _ = _; rw [hxeq]
        apply Complex.ext <;> simp [mkE, sub_apply, add_apply, smul_apply] <;> ring]
      have hbd (u : ℂ) (hu : ‖u‖ = 1) (r : ℝ) (hr : |r| < ε / 4) :
          ‖(u * (r : ℂ)) • (1 : X →ᵇ ℂ)‖ < ε / 4 := by
        rw [norm_smul, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp)).trans_lt hr
      have hre := hbd 1 norm_one (c.re - q₁) (by simpa [Real.dist_eq] using hq₁)
      rw [one_mul] at hre
      have him := hbd Complex.I Complex.norm_I (c.im - q₂) (by simpa [Real.dist_eq] using hq₂)
      have ha1 : ‖ofRealBCF (reBCF a - d₁)‖ < ε / 4 := by rwa [norm_ofRealBCF, ← dist_eq_norm]
      have ha2 : ‖Complex.I • ofRealBCF (imBCF a - d₂)‖ < ε / 4 := by
        rwa [norm_smul, Complex.norm_I, one_mul, norm_ofRealBCF, ← dist_eq_norm]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans_lt
        (by linarith)⟩⟩
  let K := characterSpace ℂ (unitizedComplexClosure 𝒞)
  have : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℂ
    (unitizedComplexClosure 𝒞) K (isCompact_iff_compactSpace.mpr inferInstance)
  let : UniformSpace K := TopologicalSpace.pseudoMetrizableSpaceUniformity K
  have : (𝓤 K).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated K
  have : CompleteSpace K := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have := TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable (X := K)
  exact ⟨⟩

section WithSubalgebra
variable (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ))

/-- When `𝒞` is countably generated, `GelfandSpace 𝒞` is second-countable. -/
theorem secondCountableTopology_gelfandSpace
    (hgen : ∃ S : Set (X →ᵇ ℝ), S.Countable ∧ NonUnitalAlgebra.adjoin ℝ S = 𝒞) :
    SecondCountableTopology (GelfandSpace 𝒞) :=
  have := polishSpace_characterSpace_of_countablyGenerated hgen
  (gelfandHomeoOpen 𝒞).isEmbedding.secondCountableTopology

/-- When `𝒞` is countably generated, `GelfandSpace 𝒞` is a Polish space. -/
theorem polishSpace_gelfandSpace
    (hgen : ∃ S : Set (X →ᵇ ℝ), S.Countable ∧ NonUnitalAlgebra.adjoin ℝ S = 𝒞) :
    PolishSpace (GelfandSpace 𝒞) :=
  have := polishSpace_characterSpace_of_countablyGenerated hgen
  have : PolishSpace (gelfandOpenSet 𝒞) := (isOpen_gelfandOpenSet 𝒞).polishSpace
  (gelfandHomeoOpen 𝒞).isClosedEmbedding.polishSpace

end WithSubalgebra
end ComplexificationAndSpectrum

/-! ### Section 2: Open Dense Embedding, `C₀` Identification, and Relative Boundary -/

section EmbeddingAndExtension
variable {X : Type*} [TopologicalSpace X]

/-- The submodule of compactly supported continuous functions belonging to `𝒞`. -/
def ccInSubalgebra (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)) : Submodule ℝ C_c(X, ℝ) where
  carrier := {f : C_c(X, ℝ) | f.toBoundedContinuousFunction ∈ 𝒞}
  zero_mem' := by change (0 : X →ᵇ ℝ) ∈ 𝒞; exact 𝒞.zero_mem
  add_mem' {f g} hf hg := by
    change (f + g).toBoundedContinuousFunction ∈ 𝒞
    rw [show (f + g).toBoundedContinuousFunction = f.toBoundedContinuousFunction +
      g.toBoundedContinuousFunction by ext; rfl]; exact 𝒞.add_mem hf hg
  smul_mem' c {f} hf := by
    change (c • f).toBoundedContinuousFunction ∈ 𝒞
    rw [show (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction by
      ext; rfl]; exact 𝒞.smul_mem c hf

lemma ccInSubalgebra_def (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)) :
    (ccInSubalgebra 𝒞 : Set C_c(X, ℝ)) =
      {f : C_c(X, ℝ) | f.toBoundedContinuousFunction ∈ 𝒞} := by rfl

@[simp, grind =] lemma mem_ccInSubalgebra_iff {𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)}
    {f : C_c(X, ℝ)} : f ∈ ccInSubalgebra 𝒞 ↔ f.toBoundedContinuousFunction ∈ 𝒞 := by rfl

/-- If `ccInSubalgebra 𝒞` is uniformly dense in `C_c(X, ℝ)`, every `f : C₀(X, ℝ)` lies in
`𝒞.topologicalClosure`. -/
theorem toBCF_mem_closure_of_isUniformlyDense [LocallyCompactSpace X] [R1Space X]
    {𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)} (hdense : IsUniformlyDense (ccInSubalgebra 𝒞))
    (f : C₀(X, ℝ)) : f.toBCF ∈ 𝒞.topologicalClosure := by
  have hcb : (C_cb(X, ℝ) : Set (X →ᵇ ℝ)) ⊆ (𝒞.topologicalClosure : Set (X →ᵇ ℝ)) := by
    intro g hg; let gc : C_c(X, ℝ) := ⟨g.toContinuousMap, _root_.mem_compactlySupported.mp hg⟩
    change g ∈ closure (𝒞 : Set (X →ᵇ ℝ)); rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨h, hh, hd⟩ := CompactlySupportedContinuousMap.isUniformlyDense_iff.mp hdense gc hε
    refine ⟨h.toBoundedContinuousFunction, hh, ?_⟩; rw [dist_comm, dist_eq_norm]
    exact (show ‖h.toBoundedContinuousFunction - g‖ = CompactlySupportedContinuousMap.supNorm
      (h - gc) from by rw [CompactlySupportedContinuousMap.supNorm_def]; rfl).trans_lt hd
  have hcl := closure_minimal hcb 𝒞.isClosed_topologicalClosure
  rw [BoundedContinuousFunction.closure_compactlySupported_eq_range_toBCF] at hcl
  exact hcl (Set.mem_range_self f)

section WithSubalgebra2
variable (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ))

private def evalCharacter (x : X) : characterSpace ℂ (unitizedComplexClosure 𝒞) :=
  let evalLM : unitizedComplexClosure 𝒞 →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ (a : X →ᵇ ℂ) x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ⟨evalLM.mkContinuous 1 fun a ↦ by simpa [evalLM] using (a : X →ᵇ ℂ).norm_coe_le_norm x,
    ⟨fun h0 ↦ one_ne_zero (show (1 : ℂ) = 0 from
      congrArg (fun φ : WeakDual ℂ (unitizedComplexClosure 𝒞) ↦ φ 1) h0), fun _ _ ↦ rfl⟩⟩

private lemma continuous_evalCharacter : Continuous (evalCharacter 𝒞) :=
  continuous_induced_rng.mpr <|
    WeakDual.continuous_of_continuous_eval fun a ↦ (a : X →ᵇ ℂ).continuous

private lemma exists_unitized_zero_on_of_notMem
    {F : Set (characterSpace ℂ (unitizedComplexClosure 𝒞))} (hF : IsClosed F)
    {ψ : characterSpace ℂ (unitizedComplexClosure 𝒞)} (hψ : ψ ∉ F) :
    ∃ b : unitizedComplexClosure 𝒞, (∀ χ ∈ F, χ b = 0) ∧ ψ b = 1 := by
  obtain ⟨h, hh0, hh1, _⟩ := exists_continuous_zero_one_of_isClosed hF isClosed_singleton
    (Set.disjoint_singleton_right.mpr hψ)
  let hℂ : C(characterSpace ℂ (unitizedComplexClosure 𝒞), ℂ) :=
    ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ h
  have hgb (χ) : χ ((gelfandStarTransform (unitizedComplexClosure 𝒞)).symm hℂ) = hℂ χ :=
    DFunLike.congr_fun ((gelfandStarTransform (unitizedComplexClosure 𝒞)).apply_symm_apply hℂ) χ
  exact ⟨_, fun χ hχ ↦ by rw [hgb]; simpa [hℂ] using congrArg Complex.ofReal (hh0 hχ),
    by rw [hgb]; simpa [hℂ] using congrArg Complex.ofReal (hh1 rfl)⟩

private lemma mem_complexifyClosure_of_gelfand_vanish
    (h : C(characterSpace ℂ (unitizedComplexClosure 𝒞), ℂ))
    (h0 : ∀ φ, φ ∉ gelfandOpenSet 𝒞 → h φ = 0) :
    ((gelfandStarTransform (unitizedComplexClosure 𝒞)).symm h : X →ᵇ ℂ) ∈
      complexifyClosure 𝒞 := by
  let A := complexifyClosure 𝒞; let U := unitizedComplexClosure 𝒞
  let b := (gelfandStarTransform U).symm h
  rcases (mem_unitizedComplexClosure_iff 𝒞 (b : X →ᵇ ℂ)).mp b.2 with ⟨c, a, ha, hb_eq⟩
  by_cases h1 : (1 : X →ᵇ ℂ) ∈ A; · exact hb_eq ▸ A.add_mem (A.smul_mem c h1) ha
  have huniq {c₁ c₂ : ℂ} {a₁ a₂ : X →ᵇ ℂ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
      (heq : c₁ • (1 : X →ᵇ ℂ) + a₁ = c₂ • (1 : X →ᵇ ℂ) + a₂) : c₁ = c₂ := by
    by_contra hne
    have hm := A.smul_mem (c₁ - c₂)⁻¹ (A.sub_mem ha₂ ha₁)
    rw [show a₂ - a₁ = (c₁ - c₂) • (1 : X →ᵇ ℂ) from by
      rw [sub_smul]; exact (sub_eq_sub_iff_add_eq_add.mpr (by rw [heq, add_comm])).symm,
      smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hm; exact h1 hm
  let cOf (z : U) : ℂ := ((mem_unitizedComplexClosure_iff 𝒞 (z : X →ᵇ ℂ)).mp z.2).choose
  have hcOf (z : U) {c' : ℂ} {a' : X →ᵇ ℂ} (ha' : a' ∈ A)
      (hzeq : (z : X →ᵇ ℂ) = c' • (1 : X →ᵇ ℂ) + a') : cOf z = c' :=
    have hs := ((mem_unitizedComplexClosure_iff 𝒞 (z : X →ᵇ ℂ)).mp z.2).choose_spec
    huniq hs.choose_spec.1 ha' (hs.choose_spec.2.symm.trans hzeq)
  let χ : U →ₐ[ℂ] ℂ :=
    { toFun := cOf
      map_one' := hcOf 1 A.zero_mem (by simp)
      map_zero' := hcOf 0 A.zero_mem (by simp)
      commutes' := fun r ↦ hcOf _ A.zero_mem (by simp [Algebra.algebraMap_eq_smul_one])
      map_mul' := fun x y ↦ by
        obtain ⟨cx, ax, hax, hx⟩ := (mem_unitizedComplexClosure_iff 𝒞 (x : X →ᵇ ℂ)).mp x.2
        obtain ⟨cy, ay, hay, hy⟩ := (mem_unitizedComplexClosure_iff 𝒞 (y : X →ᵇ ℂ)).mp y.2
        rw [hcOf (x * y) (c' := cx * cy) (A.add_mem (A.add_mem (A.smul_mem cx hay)
          (A.smul_mem cy hax)) (A.mul_mem hax hay)) (by
          change (x : X →ᵇ ℂ) * (y : X →ᵇ ℂ) = _; rw [hx, hy]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, one_mul, mul_one,
            smul_smul, mul_comm cy cx]; abel), hcOf x hax hx, hcOf y hay hy]
      map_add' := fun x y ↦ by
        obtain ⟨cx, ax, hax, hx⟩ := (mem_unitizedComplexClosure_iff 𝒞 (x : X →ᵇ ℂ)).mp x.2
        obtain ⟨cy, ay, hay, hy⟩ := (mem_unitizedComplexClosure_iff 𝒞 (y : X →ᵇ ℂ)).mp y.2
        rw [hcOf (x + y) (c' := cx + cy) (A.add_mem hax hay) (by
          change (x : X →ᵇ ℂ) + (y : X →ᵇ ℂ) = _; rw [hx, hy, add_smul]; abel),
          hcOf x hax hx, hcOf y hay hy] }
  let φ₀ := WeakDual.CharacterSpace.equivAlgHom.symm χ
  have hφ₀ : φ₀ ∉ gelfandOpenSet 𝒞 := fun ⟨f, hf⟩ ↦ hf <| hcOf (ofRealUnitized 𝒞 f)
    (ofRealBCF_mem_complexifyClosure f.2) (by rw [coe_ofRealUnitized, zero_smul, zero_add]; rfl)
  have hc0 : c = 0 := (hcOf b ha hb_eq).symm.trans <|
    (congrArg (fun f ↦ f b) (WeakDual.CharacterSpace.equivAlgHom_symm_coe χ)).symm.trans
      ((DFunLike.congr_fun ((gelfandStarTransform U).apply_symm_apply h) φ₀).trans (h0 φ₀ hφ₀))
  rw [hb_eq, hc0, zero_smul, zero_add]; exact ha

end WithSubalgebra2

private def liftClosureToGelfand (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ))
    (f : 𝒞.topologicalClosure) : C₀(GelfandSpace 𝒞, ℝ) where
  toFun φ :=
    (gelfandStarTransform (unitizedComplexClosure 𝒞) (ofRealUnitized 𝒞 f) φ.toCharacter).re
  continuous_toFun := Complex.continuous_re.comp ((gelfandStarTransform
    (unitizedComplexClosure 𝒞) (ofRealUnitized 𝒞 f)).continuous.comp continuous_induced_dom)
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let fhat := gelfandStarTransform (unitizedComplexClosure 𝒞) (ofRealUnitized 𝒞 f)
    let L : Set (characterSpace ℂ (unitizedComplexClosure 𝒞)) := {ψ | ε / 2 ≤ ‖fhat ψ‖}
    have hL_sub : L ⊆ gelfandOpenSet 𝒞 := fun ψ hψ ↦ by
      by_contra hnot
      have h0 : fhat ψ = 0 := by by_contra hne; exact hnot ⟨f, hne⟩
      change ε / 2 ≤ ‖fhat ψ‖ at hψ; rw [h0, norm_zero] at hψ; linarith
    let K₀ : Set (GelfandSpace 𝒞) :=
      (gelfandHomeoOpen 𝒞).symm '' ((Subtype.val : gelfandOpenSet 𝒞 → _) ⁻¹' L)
    have hK₀ : IsCompact K₀ :=
      (Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr <| by
        rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hL_sub]
        exact (isClosed_le continuous_const fhat.continuous.norm).isCompact).image
      (gelfandHomeoOpen 𝒞).symm.continuous
    rw [Filter.eventually_iff_exists_mem]
    refine ⟨K₀ᶜ, Filter.mem_cocompact.mpr ⟨K₀, hK₀, Subset.rfl⟩, fun φ hφ ↦ ?_⟩
    have hnotL : φ.toCharacter ∉ L := fun hm ↦
      hφ ⟨⟨φ.toCharacter, φ.nonvanishing⟩, hm, GelfandSpace.ext rfl⟩
    rw [Real.dist_eq, sub_zero]
    exact (Complex.abs_re_le_norm _).trans_lt ((not_le.mp hnotL).trans (by linarith))

section WithDenseSubalgebra
variable [LocallyCompactSpace X] [T2Space X] (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ))
  (hdense : IsUniformlyDense (ccInSubalgebra 𝒞))

/-- Canonical evaluation map `X → GelfandSpace 𝒞` sending `x : X` to evaluation at `x`. -/
def gelfandEmbed (x : X) : GelfandSpace 𝒞 where
  toCharacter := evalCharacter 𝒞 x
  nonvanishing :=
    let ⟨u, hux, _⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (X := X) (𝕜 := ℝ) x
    ⟨⟨u.toBCF, toBCF_mem_closure_of_isUniformlyDense hdense u⟩, by
      change ((u x : ℝ) : ℂ) ≠ 0; simp [hux]⟩

lemma gelfandEmbed_def (x : X) (a : unitizedComplexClosure 𝒞) :
    (gelfandEmbed 𝒞 hdense x).toCharacter a = (a : X →ᵇ ℂ) x := by rfl

@[simp, grind =] lemma gelfandEmbed_toCharacter_apply (x : X) (a : unitizedComplexClosure 𝒞) :
    (gelfandEmbed 𝒞 hdense x).toCharacter a = (a : X →ᵇ ℂ) x := by rfl

/-- `gelfandEmbed 𝒞 hdense` is an open topological embedding `X → GelfandSpace 𝒞`. -/
theorem isOpenEmbedding_gelfandEmbed : Topology.IsOpenEmbedding (gelfandEmbed 𝒞 hdense) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_induced_rng.mpr (continuous_evalCharacter 𝒞)) (fun x y hxy ↦ ?_) (fun U hU ↦ ?_)
  · by_contra hne
    obtain ⟨v, hv1, hv0⟩ :=
      ZeroAtInftyContinuousMap.exists_apply_eq_one_apply_eq_zero (X := X) (𝕜 := ℝ) hne
    have hv := congrArg (fun φ : GelfandSpace 𝒞 ↦ φ.toCharacter
      (ofRealUnitized 𝒞 ⟨v.toBCF, toBCF_mem_closure_of_isUniformlyDense hdense v⟩)) hxy
    simp only [gelfandEmbed_toCharacter_apply, coe_ofRealUnitized,
      ContinuousLinearMap.compLeftContinuousBounded_apply, Complex.ofRealCLM_apply,
      ZeroAtInftyContinuousMap.toBCF_apply, hv1, hv0] at hv; norm_num at hv
  · rw [isOpen_iff_forall_mem_open]; rintro _ ⟨x, hxU, rfl⟩
    obtain ⟨u, huK, huc, hus, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := x)) hU (Set.singleton_subset_iff.mpr hxU)
    let u0 : C₀(X, ℝ) := (⟨u, huc⟩ : C_c(X, ℝ)).toZeroAtInfty
    have hum : u0.toBCF ∈ 𝒞.topologicalClosure := toBCF_mem_closure_of_isUniformlyDense hdense u0
    refine ⟨{φ | φ.toCharacter (ofRealUnitized 𝒞 ⟨u0.toBCF, hum⟩) ≠ 0}, fun φ hφ ↦ ?_,
      isOpen_compl_singleton.preimage ((WeakDual.eval_continuous _).comp
        (continuous_induced_dom.comp continuous_induced_dom)), ?_⟩
    · by_contra hx_nimg
      obtain ⟨b, hb0, hb1⟩ := exists_unitized_zero_on_of_notMem 𝒞
        (huc.image (continuous_evalCharacter 𝒞)).isClosed fun ⟨y, hyK, hy_eq⟩ ↦
          hx_nimg ⟨y, hus hyK, GelfandSpace.ext hy_eq⟩
      have hprod : b * ofRealUnitized 𝒞 ⟨u0.toBCF, hum⟩ = 0 := Subtype.ext <|
        DFunLike.ext _ _ fun y ↦ by
          change (b : X →ᵇ ℂ) y * ((u0 y : ℝ) : ℂ) = 0
          by_cases hyK : y ∈ tsupport u
          · rw [show (b : X →ᵇ ℂ) y = evalCharacter 𝒞 y b from rfl,
              hb0 (evalCharacter 𝒞 y) (Set.mem_image_of_mem _ hyK), zero_mul]
          · simp [show u0 y = 0 from image_eq_zero_of_notMem_tsupport hyK]
      have hφp := congrArg (fun z : unitizedComplexClosure 𝒞 ↦ φ.toCharacter z) hprod
      rw [map_mul, map_zero, hb1, one_mul] at hφp; exact hφ hφp
    · simp only [Set.mem_ofPred_eq, gelfandEmbed_toCharacter_apply, coe_ofRealUnitized,
        ContinuousLinearMap.compLeftContinuousBounded_apply, Complex.ofRealCLM_apply,
        ZeroAtInftyContinuousMap.toBCF_apply, Complex.ofReal_ne_zero]
      change u x ≠ 0; simp [huK (Set.mem_singleton x)]

/-- The embedding `gelfandEmbed 𝒞 hdense : X → GelfandSpace 𝒞` has dense range. -/
theorem denseRange_gelfandEmbed : DenseRange (gelfandEmbed 𝒞 hdense) := by
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro φ; by_contra hnot
  have hnot' : φ.toCharacter ∉ closure (evalCharacter 𝒞 '' Set.univ) := by
    have himg : GelfandSpace.toCharacter '' Set.range (gelfandEmbed 𝒞 hdense) =
        evalCharacter 𝒞 '' Set.univ := by
      ext ψ; exact ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, Set.mem_univ x, hx⟩,
        fun ⟨x, _, hx⟩ ↦ ⟨gelfandEmbed 𝒞 hdense x, Set.mem_range_self x, hx⟩⟩
    rwa [Topology.IsInducing.mk (rfl : instTopologicalSpaceGelfandSpace 𝒞 = _)
      |>.closure_eq_preimage_closure_image, himg, Set.mem_preimage] at hnot
  obtain ⟨b, hb0, hb1⟩ := exists_unitized_zero_on_of_notMem 𝒞 isClosed_closure hnot'
  have hb0' : b = 0 := by
    ext x; exact hb0 (evalCharacter 𝒞 x) (subset_closure ⟨x, Set.mem_univ x, rfl⟩)
  rw [hb0', map_zero] at hb1; exact zero_ne_one hb1

private lemma extend_gelfand_mem_closure (g : C₀(GelfandSpace 𝒞, ℝ)) :
    g.toBCF.compContinuous ⟨gelfandEmbed 𝒞 hdense,
      (isOpenEmbedding_gelfandEmbed 𝒞 hdense).continuous⟩ ∈ 𝒞.topologicalClosure := by
  let g₁ := ZeroAtInftyContinuousMap.congrLeft ℝ ℝ (gelfandHomeoOpen 𝒞) g
  let g₂ := ZeroAtInftyContinuousMap.extendZero (isOpen_gelfandOpenSet 𝒞) g₁
  let gℂ : C(characterSpace ℂ (unitizedComplexClosure 𝒞), ℂ) :=
    ContinuousMap.comp ⟨Complex.ofReal, Complex.continuous_ofReal⟩ g₂.toContinuousMap
  let b := (gelfandStarTransform (unitizedComplexClosure 𝒞)).symm gℂ
  have hb_mem : (b : X →ᵇ ℂ) ∈ complexifyClosure 𝒞 :=
    mem_complexifyClosure_of_gelfand_vanish 𝒞 gℂ fun φ hφ ↦ by
      have h2 :=
        ZeroAtInftyContinuousMap.extendZero_apply_of_notMem (isOpen_gelfandOpenSet 𝒞) g₁ hφ
      change ((g₂ φ : ℝ) : ℂ) = 0; rw [h2, Complex.ofReal_zero]
  have heq : g.toBCF.compContinuous ⟨gelfandEmbed 𝒞 hdense,
      (isOpenEmbedding_gelfandEmbed 𝒞 hdense).continuous⟩ = reBCF (b : X →ᵇ ℂ) := by
    ext x
    have hgx := DFunLike.congr_fun
      ((gelfandStarTransform (unitizedComplexClosure 𝒞)).apply_symm_apply gℂ) (evalCharacter 𝒞 x)
    have h2 : g₂ (evalCharacter 𝒞 x) = g (gelfandEmbed 𝒞 hdense x) := by
      dsimp only [g₂]
      rw [ZeroAtInftyContinuousMap.extendZero_apply_of_mem (isOpen_gelfandOpenSet 𝒞) g₁
        (show evalCharacter 𝒞 x ∈ gelfandOpenSet 𝒞 from (gelfandEmbed 𝒞 hdense x).nonvanishing),
        ZeroAtInftyContinuousMap.congrLeft_apply]
      exact congrArg g (GelfandSpace.ext rfl)
    calc g (gelfandEmbed 𝒞 hdense x) = g₂ (evalCharacter 𝒞 x) := h2.symm
      _ = ((gelfandStarTransform (unitizedComplexClosure 𝒞) b) (evalCharacter 𝒞 x)).re := by
          rw [hgx]; rfl
  exact heq ▸ (mem_complexifyClosure_iff.mp hb_mem).1

/-- Canonical `ℝ`-algebra isomorphism `C₀(GelfandSpace 𝒞, ℝ) ≃ₙₐ[ℝ] 𝒞.topologicalClosure`. -/
def gelfandExtendIso : C₀(GelfandSpace 𝒞, ℝ) ≃ₙₐ[ℝ] 𝒞.topologicalClosure where
  toFun g := ⟨g.toBCF.compContinuous
    ⟨gelfandEmbed 𝒞 hdense, (isOpenEmbedding_gelfandEmbed 𝒞 hdense).continuous⟩,
    extend_gelfand_mem_closure 𝒞 hdense g⟩
  invFun f := liftClosureToGelfand 𝒞 f
  left_inv g := DFunLike.coe_injective <| (denseRange_gelfandEmbed 𝒞 hdense).equalizer
    (map_continuous _) (map_continuous _) (funext fun _ ↦ rfl)
  right_inv _ := by ext; simp [liftClosureToGelfand]
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =] theorem gelfandExtendIso_apply (g : C₀(GelfandSpace 𝒞, ℝ)) (x : X) :
    ((gelfandExtendIso 𝒞 hdense g : 𝒞.topologicalClosure) : X →ᵇ ℝ) x =
      g (gelfandEmbed 𝒞 hdense x) := by rfl

@[simp, grind =] theorem gelfandExtendIso_symm_apply (f : 𝒞.topologicalClosure) (x : X) :
    (gelfandExtendIso 𝒞 hdense).symm f (gelfandEmbed 𝒞 hdense x) = (f : X →ᵇ ℝ) x :=
  (gelfandExtendIso_apply 𝒞 hdense ((gelfandExtendIso 𝒞 hdense).symm f) x).symm.trans
    (congrArg (fun u : 𝒞.topologicalClosure ↦ (u : X →ᵇ ℝ) x)
      (NonUnitalAlgEquiv.apply_symm_apply _ f))

/-- `gelfandExtendIso` is an isometry for the supremum norm. -/
theorem norm_gelfandExtendIso (g : C₀(GelfandSpace 𝒞, ℝ)) :
    ‖((gelfandExtendIso 𝒞 hdense g : 𝒞.topologicalClosure) : X →ᵇ ℝ)‖ = ‖g‖ :=
  le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun x ↦
      by rw [gelfandExtendIso_apply]; exact ZeroAtInftyContinuousMap.norm_coe_le_norm g _)
    ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun φ ↦
      closure_minimal (by rintro _ ⟨x, rfl⟩; change ‖g (gelfandEmbed 𝒞 hdense x)‖ ≤ _
                          rw [← gelfandExtendIso_apply 𝒞 hdense g x]
                          exact BoundedContinuousFunction.norm_coe_le_norm _ x)
        (isClosed_le g.continuous.norm continuous_const)
        ((denseRange_gelfandEmbed 𝒞 hdense).closure_range ▸ Set.mem_univ φ))

/-- The inverse `(gelfandExtendIso 𝒞 hdense).symm` is an isometry for the supremum norm. -/
theorem norm_gelfandExtendIso_symm (f : 𝒞.topologicalClosure) :
    ‖(gelfandExtendIso 𝒞 hdense).symm f‖ = ‖(f : X →ᵇ ℝ)‖ := by
  simpa using (norm_gelfandExtendIso 𝒞 hdense ((gelfandExtendIso 𝒞 hdense).symm f)).symm

/-- On `C₀(X, ℝ)`, `(gelfandExtendIso 𝒞 hdense).symm` acts as zero extension off `Set.range j`. -/
theorem gelfandExtendIso_symm_toBCF (f : C₀(X, ℝ)) :
    (gelfandExtendIso 𝒞 hdense).symm ⟨f.toBCF, toBCF_mem_closure_of_isUniformlyDense hdense f⟩ =
      ZeroAtInftyContinuousMap.extendZero
        (isOpenEmbedding_gelfandEmbed 𝒞 hdense).isOpenMap.isOpen_range
        (ZeroAtInftyContinuousMap.congrLeft ℝ ℝ
          (isOpenEmbedding_gelfandEmbed 𝒞 hdense).toIsEmbedding.toHomeomorph f) := by
  let hj := isOpenEmbedding_gelfandEmbed 𝒞 hdense
  let g₀ := ZeroAtInftyContinuousMap.extendZero hj.isOpenMap.isOpen_range
    (ZeroAtInftyContinuousMap.congrLeft ℝ ℝ hj.toIsEmbedding.toHomeomorph f)
  have heq : gelfandExtendIso 𝒞 hdense g₀ =
      ⟨f.toBCF, toBCF_mem_closure_of_isUniformlyDense hdense f⟩ := by
    ext x; rw [gelfandExtendIso_apply]; dsimp only [g₀]
    rw [ZeroAtInftyContinuousMap.extendZero_apply_of_mem _ _ (Set.mem_range_self x),
      ZeroAtInftyContinuousMap.congrLeft_apply]
    exact congrArg f (hj.toIsEmbedding.toHomeomorph.symm_apply_apply x)
  exact (congrArg (gelfandExtendIso 𝒞 hdense).symm heq).symm.trans
    (NonUnitalAlgEquiv.symm_apply_apply _ g₀)

/-- The relative boundary `∂X := 𝒦 \ j(X)` (`Definition 4.2`). -/
def gelfandBoundary : Set (GelfandSpace 𝒞) := (Set.range (gelfandEmbed 𝒞 hdense))ᶜ

lemma gelfandBoundary_def :
    gelfandBoundary 𝒞 hdense = (Set.range (gelfandEmbed 𝒞 hdense))ᶜ := by rfl

@[simp, grind =] lemma mem_gelfandBoundary_iff {φ : GelfandSpace 𝒞} :
    φ ∈ gelfandBoundary 𝒞 hdense ↔ φ ∉ Set.range (gelfandEmbed 𝒞 hdense) := by rfl

/-- The relative boundary `gelfandBoundary 𝒞 hdense` is closed in `GelfandSpace 𝒞`. -/
theorem isClosed_gelfandBoundary : IsClosed (gelfandBoundary 𝒞 hdense) :=
  (isOpenEmbedding_gelfandEmbed 𝒞 hdense).isOpen_range.isClosed_compl

end WithDenseSubalgebra

end EmbeddingAndExtension

/-! ### Section 3: Measure Extension, Regularity Transfer, and Uniqueness -/

section MeasureAndRegularity
section MeasureBasics
variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ)) (hdense : IsUniformlyDense (ccInSubalgebra 𝒞))
  [MeasurableSpace X] (m : Measure X)

/-- Push-forward of a Radon measure `m` along `gelfandEmbed 𝒞 hdense` (`[S18, §4]`). -/
def gelfandMeasure : Measure (GelfandSpace 𝒞) := m.map (gelfandEmbed 𝒞 hdense)

lemma gelfandMeasure_def : gelfandMeasure 𝒞 hdense m = m.map (gelfandEmbed 𝒞 hdense) := by rfl

end MeasureBasics

private def transferDirichletForm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {mhat : Measure Y} (R : Lp ℝ 2 mhat ≃ₗᵢ[ℝ] Lp ℝ 2 m) (Q : DirichletForm m)
    (hmarkov : ∀ u w : Lp ℝ 2 mhat,
      (∀ᵐ x ∂m, (R w : X → ℝ) x = unitCutoff ((R u : X → ℝ) x)) →
      ∀ᵐ φ ∂mhat, (w : Y → ℝ) φ = unitCutoff ((u : Y → ℝ) φ)) : DirichletForm mhat :=
  let domHom : Q.domain.comap R.toLinearMap →ₗ[ℝ] Q.domain :=
    { toFun := fun u ↦ ⟨R u.1, u.2⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add R _ _),
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul R _ _) }
  let toC (u : Q.domain) : Q.domain.comap R.toLinearMap := ⟨R.symm u.1, Submodule.mem_comap.mpr
    (by change R (R.symm u.1) ∈ Q.domain; rw [R.apply_symm_apply]; exact u.2)⟩
  { domain := Q.domain.comap R.toLinearMap, form := (Q.form.comp domHom).compl₂ domHom
    symm := fun _ _ ↦ Q.symm _ _, nonneg := fun _ ↦ Q.nonneg _
    complete := fun s hs ↦ by
      obtain ⟨u', hu'⟩ := Q.complete (fun n ↦ domHom (s n)) fun ε hε ↦
        let ⟨N, hN⟩ := hs ε hε
        ⟨N, fun k hk l hl ↦ by
          change ‖R (s k).1 - R (s l).1‖ ^ 2 + Q.form (domHom (s k) - domHom (s l)) _ < ε
          rw [← map_sub R, R.norm_map, ← map_sub domHom]; exact hN k hk l hl⟩
      refine ⟨toC u', hu'.congr fun n ↦ ?_⟩
      have h1 : (domHom (s n)).1 - u'.1 = R ((s n).1 - (toC u').1) := by
        change R (s n).1 - u'.1 = _; rw [map_sub]; change _ = R (s n).1 - R (R.symm u'.1)
        rw [R.apply_symm_apply]
      change ‖(domHom (s n)).1 - u'.1‖ ^ 2 + Q.form (domHom (s n) - u') (domHom (s n) - u') = _
      rw [h1, R.norm_map, show domHom (s n) - u' = domHom (s n - toC u') from Subtype.ext h1]; rfl
    markov := fun u ↦ by
      obtain ⟨w, hwa, hwf⟩ := Q.markov (domHom u)
      refine ⟨toC w, hmarkov u.1 (toC w).1 ?_, ?_⟩
      · filter_upwards [hwa] with x hx
        change (R (R.symm w.1) : X → ℝ) x = _; rw [R.apply_symm_apply]; exact hx
      · change Q.form (domHom (toC w)) (domHom (toC w)) ≤ Q.form (domHom u) (domHom u)
        rw [show domHom (toC w) = w from Subtype.ext (R.apply_symm_apply w.1)]; exact hwf
    dense_domain := fun v ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨u', hu'D, hu'd⟩ := Metric.mem_closure_iff.mp (Q.dense_domain (R v)) ε hε
      refine ⟨R.symm u', (toC ⟨u', hu'D⟩).2, ?_⟩
      rw [dist_eq_norm, ← R.norm_map, map_sub, R.apply_symm_apply]
      simpa [dist_eq_norm] using hu'd }

private def twoSidedCutoff (ε t : ℝ) : ℝ := t - max (-ε) (min t ε)

private lemma twoSidedCutoff_zero {ε : ℝ} (hε : 0 ≤ ε) : twoSidedCutoff ε 0 = 0 := by
  simp [twoSidedCutoff, min_eq_left hε, max_eq_right (neg_nonpos.mpr hε)]

private lemma measurable_twoSidedCutoff {ε : ℝ} : Measurable (twoSidedCutoff ε) :=
  measurable_id.sub (measurable_const.max (measurable_id.min measurable_const))

private lemma twoSidedCutoff_eq_zero_of_abs_le {ε t : ℝ} (ht : |t| ≤ ε) :
    twoSidedCutoff ε t = 0 :=
  let ⟨h1, h2⟩ := abs_le.mp ht; by simp [twoSidedCutoff, min_eq_left h2, max_eq_right h1]

private lemma abs_twoSidedCutoff_sub_self_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    |twoSidedCutoff ε t - t| ≤ ε := by
  rw [show twoSidedCutoff ε t - t = -max (-ε) (min t ε) by simp [twoSidedCutoff], abs_neg]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma abs_twoSidedCutoff_le_self {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    |twoSidedCutoff ε t| ≤ |t| := by
  simp only [twoSidedCutoff, max_def, min_def]
  split_ifs <;> simp only [abs_le] <;> constructor <;> linarith [neg_abs_le t, le_abs_self t, hε]

private lemma abs_twoSidedCutoff_sub_le {ε : ℝ} (x y : ℝ) :
    |twoSidedCutoff ε x - twoSidedCutoff ε y| ≤ |x - y| := by
  simp only [twoSidedCutoff, max_def, min_def]
  split_ifs <;> simp only [abs_le] <;> constructor <;>
    linarith [neg_abs_le (x - y), le_abs_self (x - y)]

private def cutoffCc {Y : Type*} [TopologicalSpace Y] [T2Space Y] (ε : ℝ) (_ : 0 < ε)
    (g : C₀(Y, ℝ)) : C_c(Y, ℝ) where
  toFun φ := twoSidedCutoff ε (g φ)
  continuous_toFun := g.continuous.sub (continuous_const.max (g.continuous.min continuous_const))
  hasCompactSupport' :=
    let ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp
      (Metric.tendsto_nhds.mp g.zero_at_infty' (ε / 2) (by positivity))
    hK.of_isClosed_subset isClosed_closure (closure_minimal (fun φ hφ ↦ by
      by_contra hn; exact hφ (twoSidedCutoff_eq_zero_of_abs_le
        ((by simpa [Real.dist_eq] using hKsub hn : |g φ| < ε / 2).le.trans (by linarith))))
      hK.isClosed)

private lemma toLpOfCc_cutoffCc_ae {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (mhat : Measure Y) [IsFiniteMeasureOnCompacts mhat]
    {ε : ℝ} (hε : 0 < ε) (g : C₀(Y, ℝ)) (u : Lp ℝ 2 mhat) (hug : (u : Y → ℝ) =ᵐ[mhat] g) :
    (DirichletForm.toLpOfCc mhat (cutoffCc ε hε g) : Y → ℝ) =ᵐ[mhat]
      fun φ ↦ twoSidedCutoff ε ((u : Y → ℝ) φ) := by
  filter_upwards [DirichletForm.toLpOfCc_coeFn mhat (cutoffCc ε hε g), hug] with φ h1 h2
  rw [h1]; exact congrArg (twoSidedCutoff ε) h2.symm

section WithBorelMeasure
variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (𝒞 : NonUnitalSubalgebra ℝ (X →ᵇ ℝ))
  (hdense : IsUniformlyDense (ccInSubalgebra 𝒞)) (m : Measure X)

@[simp, grind =] theorem gelfandMeasure_apply {A : Set (GelfandSpace 𝒞)} (hA : MeasurableSet A) :
    gelfandMeasure 𝒞 hdense m A = m (gelfandEmbed 𝒞 hdense ⁻¹' A) :=
  Measure.map_apply (isOpenEmbedding_gelfandEmbed 𝒞 hdense).continuous.measurable hA

/-- `gelfandMeasure 𝒞 hdense m` is finite on compacts whenever `𝒞 ⊆ L²(X, m)`. -/
theorem isFiniteMeasureOnCompacts_gelfandMeasure (hL2 : ∀ f ∈ 𝒞, MemLp (f : X → ℝ) 2 m) :
    IsFiniteMeasureOnCompacts (gelfandMeasure 𝒞 hdense m) := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨g₀, hg₀, -, -⟩ := ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen
    hK isOpen_univ (Set.subset_univ K)
  let f₀ := gelfandExtendIso 𝒞 hdense g₀
  obtain ⟨f, hf𝒞, hf_dist⟩ := Metric.mem_closure_iff.mp f₀.2 (1 / 2) (by norm_num)
  have hsub : gelfandEmbed 𝒞 hdense ⁻¹' K ⊆ {x : X | (1 / 2 : ℝ≥0) ≤ ‖f x‖₊} := fun x hx ↦ by
    have hx1 : (f₀ : X →ᵇ ℝ) x = 1 := (gelfandExtendIso_apply 𝒞 hdense g₀ x).trans (hg₀ hx)
    have hd : |1 - f x| < 1 / 2 := by
      have hd' : |(f₀ : X →ᵇ ℝ) x - f x| < 1 / 2 := by
        change |((f₀ : X →ᵇ ℝ) - f) x| < _; rw [← Real.norm_eq_abs]
        exact (((f₀ : X →ᵇ ℝ) - f).norm_coe_le_norm x).trans_lt
          (by simpa [dist_eq_norm] using hf_dist)
      rwa [hx1] at hd'
    have hle : (1 / 2 : ℝ) ≤ |f x| := by
      linarith [abs_sub_abs_le_abs_sub (1 : ℝ) (f x), abs_one (α := ℝ)]
    change (1 / 2 : ℝ≥0) ≤ ‖f x‖₊
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; simpa using hle
  rw [gelfandMeasure_apply 𝒞 hdense m hK.isClosed.measurableSet]
  exact (measure_mono hsub).trans_lt
    ((hL2 f hf𝒞).meas_ge_lt_top (by norm_num) (by norm_num) (ε := (1 / 2 : ℝ≥0)) (by norm_num))

/-- `gelfandMeasure 𝒞 hdense m` is a regular Borel measure when `𝒞` is countably generated and
embeds into `L²(X, m)`. -/
theorem regular_gelfandMeasure
    (hgen : ∃ S : Set (X →ᵇ ℝ), S.Countable ∧ NonUnitalAlgebra.adjoin ℝ S = 𝒞)
    (hL2 : ∀ f ∈ 𝒞, MemLp (f : X → ℝ) 2 m) : (gelfandMeasure 𝒞 hdense m).Regular :=
  have := secondCountableTopology_gelfandSpace 𝒞 hgen
  have := polishSpace_gelfandSpace 𝒞 hgen
  have := isFiniteMeasureOnCompacts_gelfandMeasure 𝒞 hdense m hL2
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

/-- `gelfandMeasure 𝒞 hdense m` gives positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_gelfandMeasure [m.IsOpenPosMeasure] :
    (gelfandMeasure 𝒞 hdense m).IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩; rw [gelfandMeasure_apply 𝒞 hdense m hU.measurableSet]
  obtain ⟨x, hx⟩ := (denseRange_gelfandEmbed 𝒞 hdense).exists_mem_open hU hUne
  exact (hU.preimage (isOpenEmbedding_gelfandEmbed 𝒞 hdense).continuous).measure_ne_zero m ⟨x, hx⟩

/-- `gelfandEmbed 𝒞 hdense` is measure-preserving from `m` to `gelfandMeasure 𝒞 hdense m`. -/
theorem measurePreserving_gelfandEmbed :
    MeasurePreserving (gelfandEmbed 𝒞 hdense) m (gelfandMeasure 𝒞 hdense m) :=
  ⟨(isOpenEmbedding_gelfandEmbed 𝒞 hdense).continuous.measurable, rfl⟩

private lemma ae_map_gelfand_iff {p : GelfandSpace 𝒞 → Prop} (hp : MeasurableSet {φ | p φ}) :
    (∀ᵐ φ ∂gelfandMeasure 𝒞 hdense m, p φ) ↔ ∀ᵐ x ∂m, p (gelfandEmbed 𝒞 hdense x) :=
  ae_map_iff (measurePreserving_gelfandEmbed 𝒞 hdense m).aemeasurable hp

private lemma surj_compMeasurePreservingₗᵢ_gelfandEmbed :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ)
      (gelfandEmbed 𝒞 hdense) (measurePreserving_gelfandEmbed 𝒞 hdense m)) := by
  intro u; let j := gelfandEmbed 𝒞 hdense
  let hm := (isOpenEmbedding_gelfandEmbed 𝒞 hdense).measurableEmbedding
  let vfun : GelfandSpace 𝒞 → ℝ := Function.extend j (u : X → ℝ) (fun _ ↦ 0)
  have hvc : vfun ∘ j = (u : X → ℝ) :=
    funext fun x ↦ hm.injective.extend_apply (u : X → ℝ) (fun _ ↦ 0) x
  have hv_mem : MemLp vfun 2 (gelfandMeasure 𝒞 hdense m) :=
    (memLp_map_measure_iff (hm.stronglyMeasurable_extend (Lp.stronglyMeasurable u)
      stronglyMeasurable_const).aestronglyMeasurable hm.measurable.aemeasurable).mpr
      (hvc.symm ▸ Lp.memLp u)
  refine ⟨hv_mem.toLp vfun, Lp.ext ?_⟩
  have hcomp : ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ) j
      (measurePreserving_gelfandEmbed 𝒞 hdense m) (hv_mem.toLp vfun) : Lp ℝ 2 m) : X → ℝ) =ᵐ[m]
      (hv_mem.toLp vfun : GelfandSpace 𝒞 → ℝ) ∘ j :=
    Lp.coeFn_compMeasurePreserving _ (measurePreserving_gelfandEmbed 𝒞 hdense m)
  filter_upwards [hcomp, (measurePreserving_gelfandEmbed 𝒞 hdense m).quasiMeasurePreserving
    |>.ae_eq_comp hv_mem.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2, hvc]

/-- Unitary restriction isomorphism `L²(GelfandSpace 𝒞, m̂) ≃ₗᵢ[ℝ] L²(X, m)`. -/
def gelfandRestrictLp : Lp ℝ 2 (gelfandMeasure 𝒞 hdense m) ≃ₗᵢ[ℝ] Lp ℝ 2 m :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) (𝕜 := ℝ)
    (gelfandEmbed 𝒞 hdense) (measurePreserving_gelfandEmbed 𝒞 hdense m))
    (surj_compMeasurePreservingₗᵢ_gelfandEmbed 𝒞 hdense m)

lemma gelfandRestrictLp_coeFn (v : Lp ℝ 2 (gelfandMeasure 𝒞 hdense m)) :
    (gelfandRestrictLp 𝒞 hdense m v : X → ℝ) =ᵐ[m]
      (v : GelfandSpace 𝒞 → ℝ) ∘ gelfandEmbed 𝒞 hdense :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_gelfandEmbed 𝒞 hdense m)

lemma gelfandRestrictLp_symm_coeFn (u : Lp ℝ 2 m) :
    ((gelfandRestrictLp 𝒞 hdense m).symm u : GelfandSpace 𝒞 → ℝ) ∘ gelfandEmbed 𝒞 hdense =ᵐ[m]
      (u : X → ℝ) := by
  have h := (gelfandRestrictLp_coeFn 𝒞 hdense m ((gelfandRestrictLp 𝒞 hdense m).symm u)).symm
  rwa [LinearIsometryEquiv.apply_symm_apply] at h

private lemma mem_comap_gelfandRestrictLp_symm (D : Submodule ℝ (Lp ℝ 2 m)) {u : Lp ℝ 2 m}
    (hu : u ∈ D) :
    (gelfandRestrictLp 𝒞 hdense m).symm u ∈ D.comap (gelfandRestrictLp 𝒞 hdense m).toLinearMap :=
  Submodule.mem_comap.mpr <| by simpa using hu

@[simp, grind =] theorem gelfandRestrictLp_le_iff
    {v₁ v₂ : Lp ℝ 2 (gelfandMeasure 𝒞 hdense m)} :
    gelfandRestrictLp 𝒞 hdense m v₁ ≤ gelfandRestrictLp 𝒞 hdense m v₂ ↔ v₁ ≤ v₂ := by
  rw [← Lp.coeFn_le, ← Lp.coeFn_le]
  have hmap := (ae_map_gelfand_iff 𝒞 hdense m (measurableSet_le
    (Lp.stronglyMeasurable v₁).measurable (Lp.stronglyMeasurable v₂).measurable)).symm
  refine ⟨fun h ↦ hmap.mp ?_, fun h ↦ ?_⟩
  · filter_upwards [h, gelfandRestrictLp_coeFn 𝒞 hdense m v₁,
      gelfandRestrictLp_coeFn 𝒞 hdense m v₂] with x hx h1 h2
    dsimp only [Function.comp_apply] at h1 h2; rw [← h1, ← h2]; exact hx
  · filter_upwards [hmap.mpr h, gelfandRestrictLp_coeFn 𝒞 hdense m v₁,
      gelfandRestrictLp_coeFn 𝒞 hdense m v₂] with x hx h1 h2
    dsimp only [Function.comp_apply] at h1 h2; rw [h1, h2]; exact hx

/-- `gelfandRestrictLp` commutes with the unit-interval truncation `f ↦ (f ∨ 0) ∧ 1`. -/
theorem gelfandRestrictLp_unitCutoff_iff (u w : Lp ℝ 2 (gelfandMeasure 𝒞 hdense m)) :
    (∀ᵐ φ ∂gelfandMeasure 𝒞 hdense m, (w : GelfandSpace 𝒞 → ℝ) φ = unitCutoff
      ((u : GelfandSpace 𝒞 → ℝ) φ)) ↔ ∀ᵐ x ∂m, (gelfandRestrictLp 𝒞 hdense m w : X → ℝ) x =
      unitCutoff ((gelfandRestrictLp 𝒞 hdense m u : X → ℝ) x) := by
  have hm : MeasurableSet {φ : GelfandSpace 𝒞 |
      (w : GelfandSpace 𝒞 → ℝ) φ = unitCutoff ((u : GelfandSpace 𝒞 → ℝ) φ)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable w).measurable
      (measurable_unitCutoff.comp (Lp.stronglyMeasurable u).measurable)
  rw [ae_map_gelfand_iff 𝒞 hdense m hm]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    filter_upwards [gelfandRestrictLp_coeFn 𝒞 hdense m w, gelfandRestrictLp_coeFn 𝒞 hdense m u,
      h] with x h1 h2 h3 <;> dsimp only [Function.comp_apply] at h1 h2
  · rw [h1, h2]; exact h3
  · rw [← h1, ← h2]; exact h3

/-- Transport a Dirichlet form `Q` on `L²(X, m)` to `L²(GelfandSpace 𝒞, m̂)`. -/
def gelfandTransferForm (Q : DirichletForm m) : DirichletForm (gelfandMeasure 𝒞 hdense m) :=
  transferDirichletForm (gelfandRestrictLp 𝒞 hdense m) Q fun u w h ↦
    (gelfandRestrictLp_unitCutoff_iff 𝒞 hdense m u w).mpr h

@[simp, grind =] theorem mem_gelfandTransferForm_domain_iff (Q : DirichletForm m)
    (u : Lp ℝ 2 (gelfandMeasure 𝒞 hdense m)) :
    u ∈ (gelfandTransferForm 𝒞 hdense m Q).domain ↔
      gelfandRestrictLp 𝒞 hdense m u ∈ Q.domain := by rfl

@[simp, grind =] theorem gelfandTransferForm_form_apply (Q : DirichletForm m)
    (u v : (gelfandTransferForm 𝒞 hdense m Q).domain) :
    (gelfandTransferForm 𝒞 hdense m Q).form u v = Q.form ⟨gelfandRestrictLp 𝒞 hdense m u.1,
      (mem_gelfandTransferForm_domain_iff 𝒞 hdense m Q u.1).mp u.2⟩
      ⟨gelfandRestrictLp 𝒞 hdense m v.1,
        (mem_gelfandTransferForm_domain_iff 𝒞 hdense m Q v.1).mp v.2⟩ := by rfl

private lemma lift_subalgebra_ae_eq {f : X →ᵇ ℝ} (hf : f ∈ 𝒞) {u : Lp ℝ 2 m}
    (hu : (u : X → ℝ) =ᵐ[m] f) :
    ((gelfandRestrictLp 𝒞 hdense m).symm u : GelfandSpace 𝒞 → ℝ) =ᵐ[gelfandMeasure 𝒞 hdense m]
      ((gelfandExtendIso 𝒞 hdense).symm
        ⟨f, 𝒞.le_topologicalClosure hf⟩ : GelfandSpace 𝒞 → ℝ) := by
  let g := (gelfandExtendIso 𝒞 hdense).symm ⟨f, 𝒞.le_topologicalClosure hf⟩
  have hm : MeasurableSet {φ : GelfandSpace 𝒞 |
      ((gelfandRestrictLp 𝒞 hdense m).symm u : GelfandSpace 𝒞 → ℝ) φ = g φ} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable g.continuous.measurable
  refine (ae_map_gelfand_iff 𝒞 hdense m hm).mpr ?_
  filter_upwards [gelfandRestrictLp_symm_coeFn 𝒞 hdense m u, hu] with x h1 h2
  dsimp only [Function.comp_apply] at h1
  rw [h1, h2, ← gelfandExtendIso_symm_apply 𝒞 hdense ⟨f, 𝒞.le_topologicalClosure hf⟩ x]

omit [BorelSpace X] in
private lemma tendsto_cutoff_L2 [IsFiniteMeasureOnCompacts (gelfandMeasure 𝒞 hdense m)]
    (u : Lp ℝ 2 (gelfandMeasure 𝒞 hdense m)) (g : C₀(GelfandSpace 𝒞, ℝ))
    (hug : (u : GelfandSpace 𝒞 → ℝ) =ᵐ[gelfandMeasure 𝒞 hdense m] g) :
    Tendsto (fun n : ℕ ↦ ‖DirichletForm.toLpOfCc (gelfandMeasure 𝒞 hdense m)
      (cutoffCc ((n + 1 : ℝ)⁻¹) (by positivity) g) - u‖) atTop (𝓝 0) := by
  let mhat := gelfandMeasure 𝒞 hdense m
  let gn (n : ℕ) := cutoffCc ((n + 1 : ℝ)⁻¹) (by positivity) g
  let F : ℕ → GelfandSpace 𝒞 → ℝ := fun n φ ↦
    (twoSidedCutoff ((n + 1 : ℝ)⁻¹) ((u : GelfandSpace 𝒞 → ℝ) φ) - (u : GelfandSpace 𝒞 → ℝ) φ) ^ 2
  have hdom : Tendsto (fun n : ℕ ↦ ∫ φ, F n φ ∂mhat) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (F := F)
      (f := fun _ ↦ (0 : ℝ)) (fun φ ↦ ((u : GelfandSpace 𝒞 → ℝ) φ) ^ 2)
      (fun n ↦ (((measurable_twoSidedCutoff.comp (Lp.stronglyMeasurable u).measurable).sub
        (Lp.stronglyMeasurable u).measurable).pow_const 2).aestronglyMeasurable)
      (Lp.memLp u).integrable_sq (fun n ↦ Eventually.of_forall fun φ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h3 : |twoSidedCutoff ((n + 1 : ℝ)⁻¹) (u φ) - u φ| ≤ |u φ| := by
          by_cases hc : |u φ| ≤ (n + 1 : ℝ)⁻¹
          · rw [twoSidedCutoff_eq_zero_of_abs_le hc, zero_sub, abs_neg]
          · exact (abs_twoSidedCutoff_sub_self_le (by positivity) _).trans (not_le.mp hc).le
        simpa only [F, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h3 2)
      (Eventually.of_forall fun φ ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (Real.sqrt_pos.mpr hδ)
        refine ⟨N, fun n hn ↦ ?_⟩
        dsimp only [F]; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        have hlt' : (n + 1 : ℝ)⁻¹ < Real.sqrt δ := by
          simpa [one_div] using (Nat.one_div_le_one_div hn).trans_lt hN
        have hsq : F n φ ≤ ((n + 1 : ℝ)⁻¹) ^ 2 := by
          dsimp only [F]; rw [← sq_abs (twoSidedCutoff ((n + 1 : ℝ)⁻¹) (u φ) - u φ)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_twoSidedCutoff_sub_self_le (by positivity) (u φ)) 2
        exact hsq.trans_lt
          ((pow_lt_pow_left₀ hlt' (by positivity) two_ne_zero).trans_eq (Real.sq_sqrt hδ.le)))
  have heq (n : ℕ) : ‖DirichletForm.toLpOfCc mhat (gn n) - u‖ ^ 2 = ∫ φ, F n φ ∂mhat := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (DirichletForm.toLpOfCc mhat (gn n)) u,
      toLpOfCc_cutoffCc_ae mhat (ε := (n + 1 : ℝ)⁻¹) (by positivity) g u hug] with φ hs hg
    dsimp only [gn] at hs ⊢
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hs, Pi.sub_apply, hg, F, sq]
  simpa using ((Real.continuous_sqrt.tendsto 0).comp (hdom.congr fun n ↦ (heq n).symm)).congr
    fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Regularity transfer theorem (`[S18, Thm 4.4]`): if `𝒞 ⊆ D(Q_M)` is `formNorm`-dense in
`Q_M.domain`, then `gelfandTransferForm 𝒞 hdense m Q_M` is regular on `GelfandSpace 𝒞`. -/
theorem gelfandTransferForm_isRegular
    (hgen : ∃ S : Set (X →ᵇ ℝ), S.Countable ∧ NonUnitalAlgebra.adjoin ℝ S = 𝒞)
    [m.IsOpenPosMeasure] (Q_M : DirichletForm m)
    (h𝒞_mem : ∀ f ∈ 𝒞, ∃ u : Q_M.domain, (u : X → ℝ) =ᵐ[m] f)
    (h𝒞_dense : Dense {u : Q_M.FormHilbert | ∃ f ∈ 𝒞, (u.val.1 : X → ℝ) =ᵐ[m] f}) :
    @IsRegularDirichletForm (GelfandSpace 𝒞) _ _ _ _ (secondCountableTopology_gelfandSpace 𝒞 hgen)
      _ (gelfandMeasure 𝒞 hdense m) (isOpenPosMeasure_gelfandMeasure 𝒞 hdense m)
      (regular_gelfandMeasure 𝒞 hdense m hgen
        fun f hf ↦ (Lp.memLp (h𝒞_mem f hf).choose.1).ae_eq (h𝒞_mem f hf).choose_spec)
      (gelfandTransferForm 𝒞 hdense m Q_M) := by
  have := secondCountableTopology_gelfandSpace 𝒞 hgen
  have := isOpenPosMeasure_gelfandMeasure 𝒞 hdense m
  have := regular_gelfandMeasure 𝒞 hdense m hgen
    fun f hf ↦ (Lp.memLp (h𝒞_mem f hf).choose.1).ae_eq (h𝒞_mem f hf).choose_spec
  let mhat := gelfandMeasure 𝒞 hdense m; let R := gelfandRestrictLp 𝒞 hdense m
  let Qhat := gelfandTransferForm 𝒞 hdense m Q_M
  rw [isRegularDirichletForm_iff, CompactlySupportedContinuousMap.isUniformlyDense_iff]
  refine ⟨fun f ε hε ↦ ?_, ?_⟩
  · let a := gelfandExtendIso 𝒞 hdense f.toZeroAtInfty
    obtain ⟨c, hc𝒞, hc_dist⟩ := Metric.mem_closure_iff.mp a.2 (ε / 3) (by positivity)
    obtain ⟨uc, huc⟩ := h𝒞_mem c hc𝒞
    let g₀ := (gelfandExtendIso 𝒞 hdense).symm ⟨c, 𝒞.le_topologicalClosure hc𝒞⟩
    let g := cutoffCc (ε / 3) (by positivity) g₀
    obtain ⟨hg_dom, -⟩ := Qhat.normal_contraction_mem_domain
      ⟨R.symm uc.1, mem_comap_gelfandRestrictLp_symm 𝒞 hdense m Q_M.domain uc.2⟩
      (twoSidedCutoff_zero (by positivity)) abs_twoSidedCutoff_sub_le
      (toLpOfCc_cutoffCc_ae mhat (ε := ε / 3) (by positivity) g₀ (R.symm uc.1)
        (lift_subalgebra_ae_eq 𝒞 hdense m hc𝒞 huc))
    have h3 : ‖g₀ - f.toZeroAtInfty‖ < ε / 3 := by
      have hsub : (gelfandExtendIso 𝒞 hdense).symm (⟨c, 𝒞.le_topologicalClosure hc𝒞⟩ - a) =
          g₀ - f.toZeroAtInfty := (map_sub (gelfandExtendIso 𝒞 hdense).symm.toRingEquiv _ _).trans
        (by rw [NonUnitalAlgEquiv.coe_toRingEquiv, NonUnitalAlgEquiv.symm_apply_apply])
      rw [← hsub, norm_gelfandExtendIso_symm]; simpa [dist_eq_norm, norm_sub_rev] using hc_dist
    have hle : CompactlySupportedContinuousMap.supNorm (g - f) ≤ 2 * (ε / 3) :=
      (CompactlySupportedContinuousMap.supNorm_le_iff (by positivity)).mpr fun φ ↦ by
        have h2 : |g₀ φ - f φ| ≤ ε / 3 := by
          simpa [Real.norm_eq_abs] using
            ((ZeroAtInftyContinuousMap.norm_coe_le_norm (g₀ - f.toZeroAtInfty) φ).trans_lt h3).le
        change |(g - f) φ| ≤ _; rw [CompactlySupportedContinuousMap.sub_apply]
        exact (abs_sub_le (g φ) (g₀ φ) (f φ)).trans ((add_le_add
          (abs_twoSidedCutoff_sub_self_le (by positivity) _) h2).trans_eq (two_mul _).symm)
    exact ⟨g, (DirichletForm.mem_ccSubmodule_iff).mpr hg_dom, hle.trans_lt (by linarith)⟩
  · let Scc : Submodule ℝ Qhat.FormHilbert :=
      { carrier := {u | ∃ g : C_c(GelfandSpace 𝒞, ℝ), DirichletForm.toLpOfCc mhat g = u.val.1}
        zero_mem' := ⟨0, by simp [FormHilbert.val_zero]⟩
        add_mem' := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₁ + g₂, by simp [FormHilbert.val_add, hg₁, hg₂]⟩
        smul_mem' := fun r _ ⟨g, hg⟩ ↦ ⟨r • g, by simp [FormHilbert.val_smul, hg]⟩ }
    change Dense (Scc : Set Qhat.FormHilbert)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      eq_bot_iff]; intro w hw; rw [Submodule.mem_bot]
    let R₁ : Lp ℝ 2 mhat →ₗ[ℝ] Qhat.FormHilbert :=
      { toFun := fun h ↦ ⟨⟨Qhat.resolvent zero_lt_one h, Qhat.resolvent_mem_domain zero_lt_one h⟩⟩
        map_add' := fun _ _ ↦
          FormHilbert.ext (Subtype.ext ((Qhat.resolvent zero_lt_one).map_add _ _))
        map_smul' := fun _ _ ↦
          FormHilbert.ext (Subtype.ext ((Qhat.resolvent zero_lt_one).map_smul _ _)) }
    have hw_cl : w ∈ closure (LinearMap.range R₁ : Set Qhat.FormHilbert) := by
      have htop : (LinearMap.range R₁).topologicalClosure = ⊤ := by
        rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
        have h0 : ⟪R₁ z.val.1, z⟫_ℝ = 0 := (Submodule.mem_orthogonal _ z).mp hz _ ⟨z.val.1, rfl⟩
        have hvar := Qhat.form_resolvent_add_smul_inner zero_lt_one z.val.1 z.val
        rw [one_mul] at hvar
        have hinn : ⟪R₁ z.val.1, z⟫_ℝ = ⟪z.val.1, z.val.1⟫_ℝ :=
          (FormHilbert.inner_def _ _).trans hvar
        rw [h0, real_inner_self_eq_norm_sq, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hinn
        exact FormHilbert.ext (Subtype.ext hinn)
      rw [← Submodule.topologicalClosure_coe, htop]; exact Submodule.mem_top
    have h_orth_c : ∀ f ∈ 𝒞, ∀ u : Q_M.domain, (u : X → ℝ) =ᵐ[m] f → ⟪w, ⟨⟨R.symm u.1,
        mem_comap_gelfandRestrictLp_symm 𝒞 hdense m Q_M.domain u.2⟩⟩⟫_ℝ = 0 := by
      intro f hf u hu
      let uc : Qhat.FormHilbert :=
        ⟨⟨R.symm u.1, mem_comap_gelfandRestrictLp_symm 𝒞 hdense m Q_M.domain u.2⟩⟩
      let g := (gelfandExtendIso 𝒞 hdense).symm ⟨f, 𝒞.le_topologicalClosure hf⟩
      have hug := lift_subalgebra_ae_eq 𝒞 hdense m hf hu
      let gn (n : ℕ) := cutoffCc ((n + 1 : ℝ)⁻¹) (by positivity) g
      have hgn_ae (n : ℕ) :=
        toLpOfCc_cutoffCc_ae mhat (ε := (n + 1 : ℝ)⁻¹) (by positivity) g uc.val.1 hug
      have hvn (n : ℕ) := Qhat.normal_contraction_mem_domain uc.val
        (twoSidedCutoff_zero (by positivity)) abs_twoSidedCutoff_sub_le (hgn_ae n)
      let vn (n : ℕ) : Qhat.FormHilbert := ⟨⟨DirichletForm.toLpOfCc mhat (gn n), (hvn n).1⟩⟩
      have hvn_norm (n : ℕ) : ‖vn n‖ ≤ ‖uc‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), FormHilbert.norm_sq_eq_formNormSq,
          FormHilbert.norm_sq_eq_formNormSq, ClosedMarkovForm.formNormSq_def,
          ClosedMarkovForm.formNormSq_def]
        refine add_le_add (hvn n).2 (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        rw [Lp.norm_def, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
          <| (hgn_ae n).mono fun _ hφ ↦ by
            rw [hφ, Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_twoSidedCutoff_le_self
              (by positivity) _)
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _))
      rw [zero_add]
      obtain ⟨_, ⟨h, rfl⟩, hr⟩ :=
        Metric.mem_closure_iff.mp hw_cl (δ / (4 * ‖uc‖ + 2)) (div_pos hδ (by positivity))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_cutoff_L2 𝒞 hdense m uc.val.1 g hug)
        (δ / (2 * (‖h‖ + 1))) (div_pos hδ (by positivity))
      have hwvn : ⟪w, vn N⟫_ℝ = 0 :=
        real_inner_comm (vn N) w ▸ (Submodule.mem_orthogonal Scc w).mp hw (vn N) ⟨gn N, rfl⟩
      have hR1 : ⟪R₁ h, uc - vn N⟫_ℝ = ⟪h, uc.val.1 - (vn N).val.1⟫_ℝ := by
        have hvar := Qhat.form_resolvent_add_smul_inner zero_lt_one h (uc.val - (vn N).val)
        rw [one_mul] at hvar; simpa [R₁, FormHilbert.inner_def, FormHilbert.val_sub] using hvar
      rw [show ⟪w, uc⟫_ℝ = ⟪w - R₁ h, uc - vn N⟫_ℝ + ⟪h, uc.val.1 - (vn N).val.1⟫_ℝ by
        rw [← hR1, ← inner_add_left, sub_add_cancel, inner_sub_right, hwvn, sub_zero]]
      have hdiff_uc : ‖uc - vn N‖ ≤ 2 * ‖uc‖ :=
        (norm_sub_le uc (vn N)).trans (by linarith [hvn_norm N])
      have hr' : ‖w - R₁ h‖ ≤ δ / (4 * ‖uc‖ + 2) := dist_eq_norm w (R₁ h) ▸ hr.le
      have ht1 : |⟪w - R₁ h, uc - vn N⟫_ℝ| ≤ δ / 2 := (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul hr' hdiff_uc (norm_nonneg _)
          (div_nonneg hδ.le (by positivity))).trans
          (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              nlinarith [norm_nonneg uc])
      have hN' : ‖uc.val.1 - (vn N).val.1‖ ≤ δ / (2 * (‖h‖ + 1)) := by
        rw [norm_sub_rev]; simpa [vn, gn, Real.dist_eq, abs_norm] using (hN N le_rfl).le
      have ht2 : |⟪h, uc.val.1 - (vn N).val.1⟫_ℝ| ≤ δ / 2 := by
        refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hN'
          (norm_nonneg h)).trans ?_)
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [norm_nonneg h]
      exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (add_halves δ))
    have h_orth_all (z : Qhat.FormHilbert) : ⟪w, z⟫_ℝ = 0 := by
      let zM : Q_M.FormHilbert :=
        ⟨⟨R z.val.1, (mem_gelfandTransferForm_domain_iff 𝒞 hdense m Q_M z.val.1).mp z.val.2⟩⟩
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
      rw [zero_add]
      obtain ⟨vM, ⟨f, hf𝒞, hvf⟩, hvM⟩ := Metric.mem_closure_iff.mp (h𝒞_dense zM)
        (ε / (‖w‖ + 1)) (div_pos hε (by positivity))
      let v : Qhat.FormHilbert :=
        ⟨⟨R.symm vM.val.1, mem_comap_gelfandRestrictLp_symm 𝒞 hdense m Q_M.domain vM.val.2⟩⟩
      have hnorm : ‖z - v‖ = ‖zM - vM‖ := by
        have hL2 : ‖((z - v).val : Lp ℝ 2 mhat)‖ = ‖((zM - vM).val : Lp ℝ 2 m)‖ := by
          rw [FormHilbert.val_sub, FormHilbert.val_sub]
          change ‖z.val.1 - R.symm vM.val.1‖ = ‖R z.val.1 - vM.val.1‖
          rw [← R.norm_map, map_sub, R.apply_symm_apply]
        have hform : Qhat.form (z - v).val (z - v).val = Q_M.form (zM - vM).val (zM - vM).val := by
          rw [FormHilbert.val_sub, FormHilbert.val_sub, gelfandTransferForm_form_apply]
          rw [show (⟨R (z.val - v.val).1, (mem_gelfandTransferForm_domain_iff 𝒞 hdense m Q_M _)
              |>.mp (z.val - v.val).2⟩ : Q_M.domain) = zM.val - vM.val from Subtype.ext <| by
            change R (z.val.1 - R.symm vM.val.1) = R z.val.1 - vM.val.1
            rw [map_sub, R.apply_symm_apply]]
        rw [FormHilbert.norm_eq_formNorm, FormHilbert.norm_eq_formNorm,
          ClosedMarkovForm.formNorm_def, ClosedMarkovForm.formNorm_def,
          ClosedMarkovForm.formNormSq_def, ClosedMarkovForm.formNormSq_def, hL2, hform]
      calc |⟪w, z⟫_ℝ| = |⟪w, z - v⟫_ℝ| := by
            rw [inner_sub_right, h_orth_c f hf𝒞 vM.val hvf, sub_zero]
        _ ≤ ‖w‖ * ‖z - v‖ := abs_real_inner_le_norm w (z - v)
        _ ≤ ‖w‖ * (ε / (‖w‖ + 1)) := by
            rw [hnorm]; exact mul_le_mul_of_nonneg_left
              (by simpa [dist_eq_norm] using hvM.le) (norm_nonneg w)
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
    have hw_sq := h_orth_all w
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hw_sq

end WithBorelMeasure

section TwoSubalgebras
variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (𝒞₁ 𝒞₂ : NonUnitalSubalgebra ℝ (X →ᵇ ℝ))
  (hdense₁ : IsUniformlyDense (ccInSubalgebra 𝒞₁))
  (hdense₂ : IsUniformlyDense (ccInSubalgebra 𝒞₂)) (m : Measure X)

/-- Remark 4.1 (`Uniqueness of 𝒦`): any two choices `𝒞₁, 𝒞₂` yield a unitary order isomorphism
`L²(𝒦₁, m̂₁) ≃ₗᵢ[ℝ] L²(𝒦₂, m̂₂)` intertwining `gelfandTransferForm` and monotone convergence. -/
def gelfandTransferIntertwiner :
    Lp ℝ 2 (gelfandMeasure 𝒞₁ hdense₁ m) ≃ₗᵢ[ℝ] Lp ℝ 2 (gelfandMeasure 𝒞₂ hdense₂ m) :=
  (gelfandRestrictLp 𝒞₁ hdense₁ m).trans (gelfandRestrictLp 𝒞₂ hdense₂ m).symm

@[simp, grind =] theorem gelfandTransferIntertwiner_apply
    (f : Lp ℝ 2 (gelfandMeasure 𝒞₁ hdense₁ m)) :
    gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m f =
      (gelfandRestrictLp 𝒞₂ hdense₂ m).symm (gelfandRestrictLp 𝒞₁ hdense₁ m f) := by rfl

theorem gelfandTransferIntertwiner_le_iff {f g : Lp ℝ 2 (gelfandMeasure 𝒞₁ hdense₁ m)} :
    gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m f ≤
      gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m g ↔ f ≤ g := by
  rw [gelfandTransferIntertwiner_apply, gelfandTransferIntertwiner_apply,
    ← gelfandRestrictLp_le_iff 𝒞₂ hdense₂ m, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, gelfandRestrictLp_le_iff 𝒞₁ hdense₁ m]

theorem gelfandTransferIntertwiner_mem_domain_iff (Q : DirichletForm m)
    (f : Lp ℝ 2 (gelfandMeasure 𝒞₁ hdense₁ m)) :
    gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m f ∈
      (gelfandTransferForm 𝒞₂ hdense₂ m Q).domain ↔
      f ∈ (gelfandTransferForm 𝒞₁ hdense₁ m Q).domain := by
  simp [mem_gelfandTransferForm_domain_iff]

theorem gelfandTransferIntertwiner_form (Q : DirichletForm m)
    (u v : (gelfandTransferForm 𝒞₁ hdense₁ m Q).domain) :
    (gelfandTransferForm 𝒞₂ hdense₂ m Q).form
      ⟨gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m u.1,
        (gelfandTransferIntertwiner_mem_domain_iff 𝒞₁ 𝒞₂ hdense₁ hdense₂ m Q u.1).mpr u.2⟩
      ⟨gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m v.1,
        (gelfandTransferIntertwiner_mem_domain_iff 𝒞₁ 𝒞₂ hdense₁ hdense₂ m Q v.1).mpr v.2⟩ =
    (gelfandTransferForm 𝒞₁ hdense₁ m Q).form u v := by simp

theorem gelfandTransferIntertwiner_monotone_tendsto
    (f : ℕ → Lp ℝ 2 (gelfandMeasure 𝒞₁ hdense₁ m)) (h0 : ∀ n, 0 ≤ f n)
    (h1 : ∀ n, ∀ᵐ φ ∂gelfandMeasure 𝒞₁ hdense₁ m, (f n : GelfandSpace 𝒞₁ → ℝ) φ ≤ 1)
    (hmono : Monotone f) (htend : ∀ᵐ φ ∂gelfandMeasure 𝒞₁ hdense₁ m,
      Tendsto (fun n ↦ (f n : GelfandSpace 𝒞₁ → ℝ) φ) atTop (𝓝 1)) :
    (∀ n, 0 ≤ gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m (f n)) ∧
    (∀ n, ∀ᵐ ψ ∂gelfandMeasure 𝒞₂ hdense₂ m,
      (gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m (f n) : GelfandSpace 𝒞₂ → ℝ) ψ ≤ 1) ∧
    Monotone (fun n ↦ gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m (f n)) ∧
    (∀ᵐ ψ ∂gelfandMeasure 𝒞₂ hdense₂ m, Tendsto (fun n ↦
      (gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m (f n) : GelfandSpace 𝒞₂ → ℝ) ψ)
      atTop (𝓝 1)) := by
  let U := gelfandTransferIntertwiner 𝒞₁ 𝒞₂ hdense₁ hdense₂ m
  have hcomp (n : ℕ) : (U (f n) : GelfandSpace 𝒞₂ → ℝ) ∘ gelfandEmbed 𝒞₂ hdense₂ =ᵐ[m]
      (f n : GelfandSpace 𝒞₁ → ℝ) ∘ gelfandEmbed 𝒞₁ hdense₁ :=
    (gelfandRestrictLp_symm_coeFn 𝒞₂ hdense₂ m
      (gelfandRestrictLp 𝒞₁ hdense₁ m (f n))).trans (gelfandRestrictLp_coeFn 𝒞₁ hdense₁ m _)
  refine ⟨fun n ↦ by simpa [map_zero] using
      (gelfandTransferIntertwiner_le_iff 𝒞₁ 𝒞₂ hdense₁ hdense₂ m).mpr (h0 n),
    fun n ↦ ?_, fun k l hkl ↦ (gelfandTransferIntertwiner_le_iff 𝒞₁ 𝒞₂ hdense₁ hdense₂ m).mpr
      (hmono hkl), ?_⟩
  · refine (ae_map_gelfand_iff 𝒞₂ hdense₂ m (measurableSet_le (Lp.stronglyMeasurable _).measurable
      measurable_const)).mpr ?_
    filter_upwards [(ae_map_gelfand_iff 𝒞₁ hdense₁ m (measurableSet_le
      (Lp.stronglyMeasurable _).measurable measurable_const)).mp (h1 n), hcomp n] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2; rw [hx2]; exact hx1
  · refine (ae_map_gelfand_iff 𝒞₂ hdense₂ m (measurableSet_tendsto (𝓝 1) fun n ↦
      (Lp.stronglyMeasurable _).measurable)).mpr ?_
    filter_upwards [(ae_map_gelfand_iff 𝒞₁ hdense₁ m (measurableSet_tendsto (𝓝 1) fun n ↦
      (Lp.stronglyMeasurable _).measurable)).mp htend, ae_all_iff.mpr hcomp] with x htx hfx
    exact htx.congr fun n ↦ (hfx n).symm

end TwoSubalgebras

end MeasureAndRegularity

end DirichletForm

/-! ### Section 4: Concrete `[Nontrivial]` Witness on `Bool` -/

section BoolWitness

/-- The full algebra `Bool →ᵇ ℝ` viewed as a `NonUnitalSubalgebra`. -/
def boolTopSubalgebra : NonUnitalSubalgebra ℝ (Bool →ᵇ ℝ) :=
  (⊤ : Subalgebra ℝ (Bool →ᵇ ℝ)).toNonUnitalSubalgebra

lemma boolTopSubalgebra_def :
    boolTopSubalgebra = (⊤ : Subalgebra ℝ (Bool →ᵇ ℝ)).toNonUnitalSubalgebra := by rfl

@[simp] lemma mem_boolTopSubalgebra (f : Bool →ᵇ ℝ) : f ∈ boolTopSubalgebra :=
  Subalgebra.mem_toNonUnitalSubalgebra.mpr (by simp)

/-- `ccInSubalgebra boolTopSubalgebra` is uniformly dense in `C_c(Bool, ℝ)`. -/
theorem isUniformlyDense_ccInSubalgebra_boolTop :
    IsUniformlyDense (DirichletForm.ccInSubalgebra boolTopSubalgebra) :=
  CompactlySupportedContinuousMap.isUniformlyDense_iff.mpr fun f ε hε ↦
    ⟨f, mem_boolTopSubalgebra f.toBoundedContinuousFunction, by simpa using hε⟩

/-- `boolTopSubalgebra` is generated by two indicator functions on `Bool`. -/
theorem countablyGenerated_boolTop :
    ∃ S : Set (Bool →ᵇ ℝ), S.Countable ∧ NonUnitalAlgebra.adjoin ℝ S = boolTopSubalgebra := by
  let eF : Bool →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun b ↦ if b then 0 else 1, continuous_of_discreteTopology⟩
  let eT : Bool →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
  refine ⟨{eF, eT}, (Set.countable_singleton _).insert _, le_antisymm
    (NonUnitalAlgebra.adjoin_le fun _ _ ↦ mem_boolTopSubalgebra _) fun f _ ↦ ?_⟩
  rw [show f = f false • eF + f true • eT by ext b; cases b <;> simp [eF, eT]]
  exact add_mem (SMulMemClass.smul_mem _ (NonUnitalAlgebra.subset_adjoin ℝ (by simp)))
    (SMulMemClass.smul_mem _ (NonUnitalAlgebra.subset_adjoin ℝ (by simp)))

/-- On `Bool`, `gelfandEmbed` is a homeomorphism `Bool ≃ₜ GelfandSpace boolTopSubalgebra`. -/
def gelfandEmbedHomeoBool : Bool ≃ₜ DirichletForm.GelfandSpace boolTopSubalgebra :=
  have hj := DirichletForm.isOpenEmbedding_gelfandEmbed
    boolTopSubalgebra isUniformlyDense_ccInSubalgebra_boolTop
  have hsurj : Function.Surjective (DirichletForm.gelfandEmbed boolTopSubalgebra
      isUniformlyDense_ccInSubalgebra_boolTop) := by
    have hcl : IsClosed (Set.range (DirichletForm.gelfandEmbed boolTopSubalgebra
        isUniformlyDense_ccInSubalgebra_boolTop)) :=
      Set.image_univ ▸ (isCompact_univ.image hj.continuous).isClosed
    rw [← Set.range_eq_univ, ← hcl.closure_eq]
    exact (DirichletForm.denseRange_gelfandEmbed boolTopSubalgebra
      isUniformlyDense_ccInSubalgebra_boolTop).closure_range
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _ (Equiv.ofBijective _ ⟨hj.injective, hsurj⟩)
    hj.continuous

@[simp, grind =] theorem gelfandEmbedHomeoBool_apply (b : Bool) :
    gelfandEmbedHomeoBool b = DirichletForm.gelfandEmbed boolTopSubalgebra
      isUniformlyDense_ccInSubalgebra_boolTop b := by rfl

/-- On compact `Bool` with `𝒞 = ⊤`, the relative Gelfand boundary is empty. -/
theorem gelfandBoundary_bool_eq_empty : DirichletForm.gelfandBoundary boolTopSubalgebra
    isUniformlyDense_ccInSubalgebra_boolTop = ∅ := by
  rw [DirichletForm.gelfandBoundary_def, Set.compl_empty_iff, Set.eq_univ_iff_forall]
  exact fun φ ↦ ⟨gelfandEmbedHomeoBool.symm φ,
    by rw [← gelfandEmbedHomeoBool_apply, gelfandEmbedHomeoBool.apply_symm_apply]⟩

private lemma isOpenPosMeasure_count_bool : (Measure.count : Measure Bool).IsOpenPosMeasure :=
  ⟨fun _ _ ⟨b, hb⟩ h0 ↦ by
    simpa [Measure.count_apply (MeasurableSet.singleton b)] using
      measure_mono_null (Set.singleton_subset_iff.mpr hb) h0⟩

/-- Regularity transfer on the concrete `[Nontrivial]` two-point Dirichlet form `boolTwoPoint`. -/
theorem isRegularDirichletForm_gelfandTransferForm_boolTwoPoint :
    @IsRegularDirichletForm (DirichletForm.GelfandSpace boolTopSubalgebra) _ _ _ _
      (DirichletForm.secondCountableTopology_gelfandSpace boolTopSubalgebra
        countablyGenerated_boolTop) _ (DirichletForm.gelfandMeasure boolTopSubalgebra
        isUniformlyDense_ccInSubalgebra_boolTop (Measure.count : Measure Bool))
      (@DirichletForm.isOpenPosMeasure_gelfandMeasure Bool _ _ _ _ _ boolTopSubalgebra
        isUniformlyDense_ccInSubalgebra_boolTop (Measure.count : Measure Bool)
        ⟨fun _ _ ⟨b, hb⟩ h0 ↦ by
          simpa [Measure.count_apply (MeasurableSet.singleton b)] using
            measure_mono_null (Set.singleton_subset_iff.mpr hb) h0⟩)
      (DirichletForm.regular_gelfandMeasure boolTopSubalgebra
        isUniformlyDense_ccInSubalgebra_boolTop (Measure.count : Measure Bool)
        countablyGenerated_boolTop fun f _ ↦ (memLp_two_iff_integrable_sq
          (Measurable.aestronglyMeasurable (by fun_prop))).mpr Integrable.of_finite)
      (DirichletForm.gelfandTransferForm boolTopSubalgebra isUniformlyDense_ccInSubalgebra_boolTop
        (Measure.count : Measure Bool) DirichletForm.boolTwoPoint) := by
  have := isOpenPosMeasure_count_bool
  refine DirichletForm.gelfandTransferForm_isRegular boolTopSubalgebra
    isUniformlyDense_ccInSubalgebra_boolTop (Measure.count : Measure Bool)
    countablyGenerated_boolTop DirichletForm.boolTwoPoint (fun f _ ↦ ?_) ?_
  · have hm : MemLp (f : Bool → ℝ) 2 (Measure.count : Measure Bool) :=
      (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
        Integrable.of_finite
    exact ⟨⟨hm.toLp f, Submodule.mem_top⟩, hm.coeFn_toLp⟩
  · rw [show {u : DirichletForm.boolTwoPoint.FormHilbert |
        ∃ f ∈ boolTopSubalgebra, (u.val.1 : Bool → ℝ) =ᵐ[Measure.count] f} = Set.univ from
      Set.eq_univ_iff_forall.mpr fun u ↦ ⟨BoundedContinuousFunction.mkOfCompact
        ⟨u.val.1, continuous_of_discreteTopology⟩, mem_boolTopSubalgebra _,
        Eventually.of_forall fun _ ↦ rfl⟩]; exact dense_univ

end BoolWitness
end Analysis
