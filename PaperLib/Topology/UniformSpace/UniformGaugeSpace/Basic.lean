/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Ideal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Uniform Gauge Spaces via Uniform Systems

This module develops the foundational theory of uniform gauge spaces via Lowen–Windels uniform
systems (`PaperLib.UniformGaugeSpace`), together with the saturation closure operator
(`PaperLib.UniformGaugeSpace.saturate`), uniform bases
(`PaperLib.UniformGaugeSpace.IsUniformBasis`, `PaperLib.UniformGaugeSpace.HasUniformBasis`),
generation of uniform systems from uniform bases (`PaperLib.UniformGaugeSpace.ofUniformBasis`),
uniform contractions (`PaperLib.UniformGaugeSpace.IsContraction`,
`PaperLib.UniformGaugeSpace.Contraction`) with their basis characterization, canonical uniform
gauge structures induced by extended pseudometric spaces
(`PaperLib.UniformGaugeSpace.ofPseudoEMetricSpace`), and concrete positive and negative witnesses
on $\mathbb{R}$.

## Main declarations

- `PaperLib.UniformGaugeSpace.saturate`, `PaperLib.UniformGaugeSpace.mem_saturate_iff`,
  `PaperLib.UniformGaugeSpace.subset_saturate`, `PaperLib.UniformGaugeSpace.saturate_mono`,
  `PaperLib.UniformGaugeSpace.saturate_saturate`: the saturation closure operator on families of
  extended distance functions in $[0, \infty]^{X \times X}$.
- `PaperLib.UniformGaugeSpace`, `PaperLib.UniformGaugeSpace.ext`,
  `PaperLib.UniformGaugeSpace.mem_uniformIdeal_iff`,
  `PaperLib.UniformGaugeSpace.zero_mem_uniformIdeal`,
  `PaperLib.UniformGaugeSpace.sup_mem_uniformIdeal`,
  `PaperLib.UniformGaugeSpace.mem_of_le_uniformIdeal`: uniform gauge spaces via uniform systems
  satisfying (AU1)–(AU4), extensionality, and ideal-closure lemmas.
- `PaperLib.UniformGaugeSpace.IsUniformBasis`, `PaperLib.UniformGaugeSpace.isUniformBasis_iff`,
  `PaperLib.UniformGaugeSpace.ofUniformBasis`, `PaperLib.UniformGaugeSpace.mem_ofUniformBasis_iff`,
  `PaperLib.UniformGaugeSpace.subset_ofUniformBasis`,
  `PaperLib.UniformGaugeSpace.saturate_ofUniformBasis`,
  `PaperLib.UniformGaugeSpace.HasUniformBasis`,
  `PaperLib.UniformGaugeSpace.hasUniformBasis_ofUniformBasis`,
  `PaperLib.UniformGaugeSpace.eq_ofUniformBasis_of_hasUniformBasis`: uniform bases, saturation
  generation of uniform gauge spaces, and uniqueness of the generated structure.
- `PaperLib.UniformGaugeSpace.IsContraction`, `PaperLib.UniformGaugeSpace.isContraction_iff`,
  `PaperLib.UniformGaugeSpace.IsContraction.id`, `PaperLib.UniformGaugeSpace.IsContraction.comp`,
  `PaperLib.UniformGaugeSpace.isContraction_const`,
  `PaperLib.UniformGaugeSpace.isContraction_iff_uniformBasis`,
  `PaperLib.UniformGaugeSpace.Contraction`: unbundled and bundled uniform contractions and the
  codomain uniform-basis criterion.
- `PaperLib.UniformGaugeSpace.ofPseudoEMetricSpace`,
  `PaperLib.UniformGaugeSpace.ofPseudoEMetricSpaceReal`,
  `PaperLib.UniformGaugeSpace.instUniformGaugeSpaceReal`,
  `PaperLib.UniformGaugeSpace.isContraction_half_real`,
  `PaperLib.UniformGaugeSpace.not_isContraction_two_mul_real`,
  `PaperLib.UniformGaugeSpace.not_isUniformBasis_const_one_real`,
  `PaperLib.UniformGaugeSpace.asym_real_self_eq_zero`,
  `PaperLib.UniformGaugeSpace.asym_real_triangle`,
  `PaperLib.UniformGaugeSpace.not_isUniformBasis_asym_real`: extended pseudometric uniform gauge
  spaces, $1$-Lipschitz characterization, and separation witnesses on $\mathbb{R}$.
-/

public section

namespace PaperLib

open scoped ENNReal NNReal

universe u v w

section Saturation

namespace UniformGaugeSpace

/-- Saturation closure of a family `Ψ` of extended distance functions on `X`. A function `e`
belongs to `saturate Ψ` iff for every `ε > 0` and `N : ℝ≥0`, some `d ∈ Ψ` bounds `e ⊓ N` by
`d + ε` pointwise. -/
@[expose]
def saturate {X : Type*} (Ψ : Set (X → X → ℝ≥0∞)) : Set (X → X → ℝ≥0∞) :=
  {e | ∀ ε : ℝ≥0, 0 < ε → ∀ N : ℝ≥0, ∃ d ∈ Ψ, ∀ x y, e x y ⊓ (N : ℝ≥0∞) ≤ d x y + (ε : ℝ≥0∞)}

/-- Definitional unfolding of `UniformGaugeSpace.saturate`. -/
lemma saturate_def {X : Type*} (Ψ : Set (X → X → ℝ≥0∞)) :
    saturate Ψ =
      {e | ∀ ε : ℝ≥0, 0 < ε → ∀ N : ℝ≥0,
        ∃ d ∈ Ψ, ∀ x y, e x y ⊓ (N : ℝ≥0∞) ≤ d x y + (ε : ℝ≥0∞)} :=
  rfl

/-- Membership characterization for `UniformGaugeSpace.saturate`. -/
@[grind =]
lemma mem_saturate_iff {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)} {e : X → X → ℝ≥0∞} :
    e ∈ saturate Ψ ↔
      ∀ ε : ℝ≥0, 0 < ε → ∀ N : ℝ≥0, ∃ d ∈ Ψ, ∀ x y, e x y ⊓ (N : ℝ≥0∞) ≤ d x y + (ε : ℝ≥0∞) :=
  Iff.rfl

/-- Every family of extended distance functions is contained in its saturation. -/
lemma subset_saturate {X : Type*} (Ψ : Set (X → X → ℝ≥0∞)) : Ψ ⊆ saturate Ψ := by
  intro d hd ε _ N
  exact ⟨d, hd, fun x y ↦ inf_le_left.trans le_self_add⟩

/-- Monotonicity of `UniformGaugeSpace.saturate` with respect to set inclusion. -/
lemma saturate_mono {X : Type*} {Ψ₁ Ψ₂ : Set (X → X → ℝ≥0∞)} (h : Ψ₁ ⊆ Ψ₂) :
    saturate Ψ₁ ⊆ saturate Ψ₂ := by
  intro e he ε hε N
  obtain ⟨d, hd, hle⟩ := he ε hε N
  exact ⟨d, h hd, hle⟩

/-- Idempotence of `UniformGaugeSpace.saturate`. -/
@[simp, grind =]
lemma saturate_saturate {X : Type*} (Ψ : Set (X → X → ℝ≥0∞)) :
    saturate (saturate Ψ) = saturate Ψ := by
  apply Set.Subset.antisymm _ (subset_saturate (saturate Ψ))
  intro f hf ε hε N
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨e, he, hfe⟩ := hf (ε / 2) hε2 N
  obtain ⟨d, hd, hed⟩ := he (ε / 2) hε2 N
  refine ⟨d, hd, fun x y ↦ ?_⟩
  rcases le_total (e x y) (N : ℝ≥0∞) with hleN | hNle
  · calc
      f x y ⊓ (N : ℝ≥0∞) ≤ e x y + ((ε / 2 : ℝ≥0) : ℝ≥0∞) := hfe x y
      _ = (e x y ⊓ (N : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by rw [inf_eq_left.mpr hleN]
      _ ≤ (d x y + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
        add_le_add (hed x y) le_rfl
      _ = d x y + (ε : ℝ≥0∞) := by rw [add_assoc, ← ENNReal.coe_add, add_halves]
  · calc
      f x y ⊓ (N : ℝ≥0∞) ≤ (N : ℝ≥0∞) := inf_le_right
      _ = e x y ⊓ (N : ℝ≥0∞) := (inf_eq_right.mpr hNle).symm
      _ ≤ d x y + ((ε / 2 : ℝ≥0) : ℝ≥0∞) := hed x y
      _ ≤ d x y + (ε : ℝ≥0∞) := add_le_add le_rfl (ENNReal.coe_le_coe.mpr (half_le_self bot_le))

end UniformGaugeSpace

end Saturation

section UniformGaugeSpaceDef

/-- A *uniform gauge space* (Lowen–Windels) on a type $X$ is an order ideal `uniformIdeal` in
`X → X → ℝ≥0∞` satisfying diagonal vanishing (AU1), saturation closure (AU2), the truncated mixed
triangle condition (AU3), and symmetry closure (AU4). -/
class UniformGaugeSpace (X : Type u) where
  /-- The ideal of uniform distances in `X → X → ℝ≥0∞`. -/
  uniformIdeal : Order.Ideal (X → X → ℝ≥0∞)
  /-- Axiom (AU1): every uniform distance vanishes on the diagonal. -/
  self_eq_zero : ∀ {d : X → X → ℝ≥0∞}, d ∈ uniformIdeal → ∀ x, d x x = 0
  /-- Axiom (AU2): the uniform ideal is closed under saturation. -/
  saturated : ∀ {e : X → X → ℝ≥0∞},
    e ∈ UniformGaugeSpace.saturate (uniformIdeal : Set (X → X → ℝ≥0∞)) → e ∈ uniformIdeal
  /-- Axiom (AU3): truncated mixed triangle inequality in the uniform ideal. -/
  triangle : ∀ {d : X → X → ℝ≥0∞}, d ∈ uniformIdeal → ∀ N : ℝ≥0,
    ∃ e ∈ uniformIdeal, ∀ x y z, d x z ⊓ (N : ℝ≥0∞) ≤ e x y + e y z
  /-- Axiom (AU4): the uniform ideal is closed under coordinate transposition. -/
  symm_mem : ∀ {d : X → X → ℝ≥0∞}, d ∈ uniformIdeal → (fun x y ↦ d y x) ∈ uniformIdeal

namespace UniformGaugeSpace

/-- Two `UniformGaugeSpace` structures on the same carrier type are equal iff their uniform
ideals have the same members. -/
@[ext]
lemma ext {X : Type u} {U₁ U₂ : UniformGaugeSpace X}
    (h : ∀ d : X → X → ℝ≥0∞, d ∈ @uniformIdeal X U₁ ↔ d ∈ @uniformIdeal X U₂) :
    U₁ = U₂ := by
  cases U₁
  cases U₂
  congr
  ext d
  exact h d

section BasicAPI

variable {X : Type*} [UniformGaugeSpace X]

/-- The saturation of `uniformIdeal` coincides with `uniformIdeal`. -/
@[simp]
lemma saturate_uniformIdeal :
    saturate (uniformIdeal (X := X) : Set (X → X → ℝ≥0∞)) =
      (uniformIdeal (X := X) : Set (X → X → ℝ≥0∞)) :=
  Set.Subset.antisymm (fun _ he ↦ saturated he) (subset_saturate _)

/-- A distance function belongs to `uniformIdeal` iff it lies in the saturation of `uniformIdeal`
(equivalently, it is uniformly approximated below truncations `N` up to `ε` by members of
`uniformIdeal`). -/
lemma mem_uniformIdeal_iff {d : X → X → ℝ≥0∞} :
    d ∈ uniformIdeal ↔
      ∀ ε : ℝ≥0, 0 < ε → ∀ N : ℝ≥0,
        ∃ e ∈ uniformIdeal, ∀ x y, d x y ⊓ (N : ℝ≥0∞) ≤ e x y + (ε : ℝ≥0∞) :=
  ⟨fun hd ↦ mem_saturate_iff.mp (subset_saturate _ hd), fun h ↦ saturated h⟩

/-- The identically zero distance function belongs to `uniformIdeal`. -/
@[simp, grind .]
lemma zero_mem_uniformIdeal : (0 : X → X → ℝ≥0∞) ∈ uniformIdeal :=
  Order.Ideal.bot_mem uniformIdeal

/-- Finite pointwise suprema of uniform distances belong to `uniformIdeal`. -/
lemma sup_mem_uniformIdeal {d₁ d₂ : X → X → ℝ≥0∞}
    (h₁ : d₁ ∈ uniformIdeal) (h₂ : d₂ ∈ uniformIdeal) : d₁ ⊔ d₂ ∈ uniformIdeal :=
  Order.Ideal.sup_mem h₁ h₂

/-- Pointwise downward closure of `uniformIdeal`. -/
lemma mem_of_le_uniformIdeal {d₁ d₂ : X → X → ℝ≥0∞}
    (hle : d₁ ≤ d₂) (h₂ : d₂ ∈ uniformIdeal) : d₁ ∈ uniformIdeal :=
  uniformIdeal.lower hle h₂

end BasicAPI

section UniformBasis

/-- A family `Ψ ⊆ X → X → ℝ≥0∞` is a *uniform basis* on `X` if it is a nonempty upward-directed
ideal basis satisfying (AU1), (AU3), and (AU4). -/
@[expose]
def IsUniformBasis {X : Type*} (Ψ : Set (X → X → ℝ≥0∞)) : Prop :=
  Ψ.Nonempty ∧
  DirectedOn (· ≤ ·) Ψ ∧
  (∀ d ∈ Ψ, ∀ x, d x x = 0) ∧
  (∀ d ∈ Ψ, ∀ N : ℝ≥0, ∃ e ∈ Ψ, ∀ x y z, d x z ⊓ (N : ℝ≥0∞) ≤ e x y + e y z) ∧
  (∀ d ∈ Ψ, (fun x y ↦ d y x) ∈ Ψ)

/-- Characterization of `UniformGaugeSpace.IsUniformBasis`. -/
@[grind =]
lemma isUniformBasis_iff {X : Type*} (Ψ : Set (X → X → ℝ≥0∞)) :
    IsUniformBasis Ψ ↔
      Ψ.Nonempty ∧
      DirectedOn (· ≤ ·) Ψ ∧
      (∀ d ∈ Ψ, ∀ x, d x x = 0) ∧
      (∀ d ∈ Ψ, ∀ N : ℝ≥0, ∃ e ∈ Ψ, ∀ x y z, d x z ⊓ (N : ℝ≥0∞) ≤ e x y + e y z) ∧
      (∀ d ∈ Ψ, (fun x y ↦ d y x) ∈ Ψ) :=
  Iff.rfl

/-- The underlying set of `uniformIdeal` in any `UniformGaugeSpace` is a uniform basis. -/
lemma isUniformBasis_uniformIdeal (X : Type*) [UniformGaugeSpace X] :
    IsUniformBasis (uniformIdeal (X := X) : Set (X → X → ℝ≥0∞)) :=
  ⟨uniformIdeal.nonempty, uniformIdeal.directed, fun _ hd x ↦ self_eq_zero hd x,
    fun _ hd N ↦ triangle hd N, fun _ hd ↦ symm_mem hd⟩

/-- Saturation preserves downward closure. -/
lemma saturate_isLowerSet {X : Type*} (Ψ : Set (X → X → ℝ≥0∞)) :
    IsLowerSet (saturate Ψ) := by
  intro e₁ e₂ hle he₂ ε hε N
  obtain ⟨d, hd, hed⟩ := he₂ ε hε N
  exact ⟨d, hd, fun x y ↦ (inf_le_inf_right (N : ℝ≥0∞) (hle x y)).trans (hed x y)⟩

/-- Saturation of an upward-directed family is upward directed. -/
lemma saturate_directedOn {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)}
    (hdir : DirectedOn (· ≤ ·) Ψ) :
    DirectedOn (· ≤ ·) (saturate Ψ) := by
  intro e₁ he₁ e₂ he₂
  refine ⟨e₁ ⊔ e₂, ?_, le_sup_left, le_sup_right⟩
  intro ε hε N
  obtain ⟨d₁, hd₁, h₁⟩ := he₁ ε hε N
  obtain ⟨d₂, hd₂, h₂⟩ := he₂ ε hε N
  obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
  refine ⟨d, hd, fun x y ↦ ?_⟩
  rw [Pi.sup_apply, Pi.sup_apply, inf_sup_right]
  exact sup_le ((h₁ x y).trans (add_le_add (hd₁d x y) le_rfl))
    ((h₂ x y).trans (add_le_add (hd₂d x y) le_rfl))

/-- Saturation preserves diagonal vanishing (AU1). -/
lemma saturate_self_eq_zero {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)}
    (hAU1 : ∀ d ∈ Ψ, ∀ x, d x x = 0) {e : X → X → ℝ≥0∞} (he : e ∈ saturate Ψ) (x : X) :
    e x x = 0 := by
  have hmin : e x x ⊓ (1 : ℝ≥0∞) = 0 := by
    rw [← le_zero_iff]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨d, hd, hed⟩ := he ε hε 1
    have h0 := hed x x
    rw [hAU1 d hd x, zero_add] at h0
    rw [zero_add]
    exact h0
  rcases le_total (e x x) (1 : ℝ≥0∞) with hle | hle
  · rwa [inf_eq_left.mpr hle] at hmin
  · rw [inf_eq_right.mpr hle] at hmin
    exact absurd hmin one_ne_zero

private noncomputable def monotoneUpperSeq {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)}
    (hdir : DirectedOn (· ≤ ·) Ψ) (e : ℕ → (X → X → ℝ≥0∞)) (he : ∀ k, e k ∈ Ψ) :
    ℕ → {g : X → X → ℝ≥0∞ // g ∈ Ψ}
  | 0 => ⟨e 0, he 0⟩
  | k + 1 =>
    let prev := monotoneUpperSeq hdir e he k
    let h := hdir prev.1 prev.2 (e (k + 1)) (he (k + 1))
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private lemma monotoneUpperSeq_le_succ {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)}
    (hdir : DirectedOn (· ≤ ·) Ψ) (e : ℕ → (X → X → ℝ≥0∞)) (he : ∀ k, e k ∈ Ψ) (k : ℕ) :
    (monotoneUpperSeq hdir e he k).1 ≤ (monotoneUpperSeq hdir e he (k + 1)).1 :=
  (Classical.choose_spec (hdir (monotoneUpperSeq hdir e he k).1
    (monotoneUpperSeq hdir e he k).2 (e (k + 1)) (he (k + 1)))).2.1

private lemma le_monotoneUpperSeq {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)}
    (hdir : DirectedOn (· ≤ ·) Ψ) (e : ℕ → (X → X → ℝ≥0∞)) (he : ∀ k, e k ∈ Ψ) (k : ℕ) :
    e k ≤ (monotoneUpperSeq hdir e he k).1 := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    exact (Classical.choose_spec (hdir (monotoneUpperSeq hdir e he k).1
      (monotoneUpperSeq hdir e he k).2 (e (k + 1)) (he (k + 1)))).2.2

private lemma monotoneUpperSeq_monotone {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)}
    (hdir : DirectedOn (· ≤ ·) Ψ) (e : ℕ → (X → X → ℝ≥0∞)) (he : ∀ k, e k ∈ Ψ) :
    Monotone (fun k ↦ (monotoneUpperSeq hdir e he k).1) :=
  monotone_nat_of_le_succ (monotoneUpperSeq_le_succ hdir e he)

/-- Saturation of a uniform basis satisfies the truncated mixed triangle condition (AU3). -/
lemma saturate_triangle {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)}
    (hΨ : IsUniformBasis Ψ) {d : X → X → ℝ≥0∞} (hd : d ∈ saturate Ψ) (N : ℝ≥0) :
    ∃ e ∈ saturate Ψ, ∀ x y z, d x z ⊓ (N : ℝ≥0∞) ≤ e x y + e y z := by
  classical
  let ε : ℕ → ℝ≥0 := fun k ↦ 1 / ((k : ℝ≥0) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ one_div_pos.mpr (by positivity)
  have hstep : ∀ k : ℕ, ∃ e_k ∈ Ψ,
      ∀ x y z, d x z ⊓ (N : ℝ≥0∞) ≤ e_k x y + e_k y z + (ε k : ℝ≥0∞) := by
    intro k
    obtain ⟨d_k, hd_k, hdk⟩ := hd (ε k) (hε_pos k) N
    obtain ⟨e_k, he_k, hek⟩ := hΨ.2.2.2.1 d_k hd_k N
    refine ⟨e_k, he_k, fun x y z ↦ ?_⟩
    rcases le_total (d_k x z) (N : ℝ≥0∞) with hleN | hNle
    · calc
        d x z ⊓ (N : ℝ≥0∞) ≤ d_k x z + (ε k : ℝ≥0∞) := hdk x z
        _ = (d_k x z ⊓ (N : ℝ≥0∞)) + (ε k : ℝ≥0∞) := by rw [inf_eq_left.mpr hleN]
        _ ≤ (e_k x y + e_k y z) + (ε k : ℝ≥0∞) := add_le_add (hek x y z) le_rfl
        _ = e_k x y + e_k y z + (ε k : ℝ≥0∞) := rfl
    · calc
        d x z ⊓ (N : ℝ≥0∞) ≤ (N : ℝ≥0∞) := inf_le_right
        _ = d_k x z ⊓ (N : ℝ≥0∞) := (inf_eq_right.mpr hNle).symm
        _ ≤ e_k x y + e_k y z := hek x y z
        _ ≤ e_k x y + e_k y z + (ε k : ℝ≥0∞) := le_self_add
  let eSeq : ℕ → (X → X → ℝ≥0∞) := fun k ↦ Classical.choose (hstep k)
  have heSeq_mem : ∀ k, eSeq k ∈ Ψ := fun k ↦ (Classical.choose_spec (hstep k)).1
  have heSeq_le : ∀ k x y z, d x z ⊓ (N : ℝ≥0∞) ≤ eSeq k x y + eSeq k y z + (ε k : ℝ≥0∞) :=
    fun k ↦ (Classical.choose_spec (hstep k)).2
  let g : ℕ → (X → X → ℝ≥0∞) := fun k ↦ (monotoneUpperSeq hΨ.2.1 eSeq heSeq_mem k).1
  have hg_mem : ∀ k, g k ∈ Ψ := fun k ↦ (monotoneUpperSeq hΨ.2.1 eSeq heSeq_mem k).2
  have hg_mono : Monotone g := monotoneUpperSeq_monotone hΨ.2.1 eSeq heSeq_mem
  have he_le_g : ∀ k, eSeq k ≤ g k := le_monotoneUpperSeq hΨ.2.1 eSeq heSeq_mem
  let e : X → X → ℝ≥0∞ := fun x y ↦ ⨅ k : ℕ, (g k x y + (ε k : ℝ≥0∞))
  refine ⟨e, ?_, fun x y z ↦ ?_⟩
  · intro δ hδ M
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (δ : ℝ) from hδ)
    have hk_nn : ε k ≤ δ := by
      rw [← NNReal.coe_le_coe]
      simpa [ε] using hk.le
    refine ⟨g k, hg_mem k, fun x y ↦ ?_⟩
    calc
      e x y ⊓ (M : ℝ≥0∞) ≤ e x y := inf_le_left
      _ ≤ g k x y + (ε k : ℝ≥0∞) := iInf_le (fun m ↦ g m x y + (ε m : ℝ≥0∞)) k
      _ ≤ g k x y + (δ : ℝ≥0∞) := add_le_add le_rfl (ENNReal.coe_le_coe.mpr hk_nn)
  · refine ENNReal.le_iInf_add_iInf fun k j ↦ ?_
    let m : ℕ := min k j
    have hm_le_k : m ≤ k := min_le_left k j
    have hm_le_j : m ≤ j := min_le_right k j
    have hεm : (ε m : ℝ≥0∞) ≤ (ε k : ℝ≥0∞) + (ε j : ℝ≥0∞) := by
      dsimp only [m]
      rcases min_cases k j with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact le_self_add
      · rw [hm]; exact le_add_self
    calc
      d x z ⊓ (N : ℝ≥0∞) ≤ eSeq m x y + eSeq m y z + (ε m : ℝ≥0∞) := heSeq_le m x y z
      _ ≤ g m x y + g m y z + (ε m : ℝ≥0∞) :=
        add_le_add (add_le_add (he_le_g m x y) (he_le_g m y z)) le_rfl
      _ ≤ g k x y + g j y z + ((ε k : ℝ≥0∞) + (ε j : ℝ≥0∞)) :=
        add_le_add (add_le_add (hg_mono hm_le_k x y) (hg_mono hm_le_j y z)) hεm
      _ = (g k x y + (ε k : ℝ≥0∞)) + (g j y z + (ε j : ℝ≥0∞)) := by abel

/-- Saturation preserves coordinate-transposition symmetry closure (AU4). -/
lemma saturate_symm_mem {X : Type*} {Ψ : Set (X → X → ℝ≥0∞)}
    (hAU4 : ∀ d ∈ Ψ, (fun x y ↦ d y x) ∈ Ψ) {e : X → X → ℝ≥0∞} (he : e ∈ saturate Ψ) :
    (fun x y ↦ e y x) ∈ saturate Ψ := by
  intro ε hε N
  obtain ⟨d, hd, hed⟩ := he ε hε N
  exact ⟨fun x y ↦ d y x, hAU4 d hd, fun x y ↦ hed y x⟩

/-- The `UniformGaugeSpace` structure generated by a uniform basis `Ψ`, whose uniform ideal has
carrier `saturate Ψ`. -/
@[expose, instance_reducible]
noncomputable def ofUniformBasis {X : Type u} (Ψ : Set (X → X → ℝ≥0∞))
    (hΨ : IsUniformBasis Ψ) : UniformGaugeSpace X where
  uniformIdeal :=
    { carrier := saturate Ψ
      lower' := saturate_isLowerSet Ψ
      nonempty' :=
        let ⟨d, hd⟩ := hΨ.1
        ⟨d, subset_saturate Ψ hd⟩
      directed' := saturate_directedOn hΨ.2.1 }
  self_eq_zero := fun hd x ↦ saturate_self_eq_zero hΨ.2.2.1 hd x
  saturated := fun {e} he ↦ by
    change e ∈ saturate (saturate Ψ) at he
    rwa [saturate_saturate] at he
  triangle := fun hd N ↦ saturate_triangle hΨ hd N
  symm_mem := fun hd ↦ saturate_symm_mem hΨ.2.2.2.2 hd

/-- Membership in the uniform ideal generated by a uniform basis `Ψ` coincides with membership in
`saturate Ψ`. -/
@[simp]
lemma mem_ofUniformBasis_iff {X : Type u} (Ψ : Set (X → X → ℝ≥0∞)) (hΨ : IsUniformBasis Ψ)
    (d : X → X → ℝ≥0∞) :
    d ∈ @uniformIdeal X (ofUniformBasis Ψ hΨ) ↔ d ∈ saturate Ψ :=
  Iff.rfl

/-- The underlying set of the uniform ideal generated by `Ψ` is `saturate Ψ`. -/
lemma coe_uniformIdeal_ofUniformBasis {X : Type u} (Ψ : Set (X → X → ℝ≥0∞))
    (hΨ : IsUniformBasis Ψ) :
    (@uniformIdeal X (ofUniformBasis Ψ hΨ) : Set (X → X → ℝ≥0∞)) = saturate Ψ :=
  rfl

/-- Every member of a uniform basis `Ψ` belongs to the generated uniform ideal. -/
lemma subset_ofUniformBasis {X : Type u} (Ψ : Set (X → X → ℝ≥0∞)) (hΨ : IsUniformBasis Ψ) :
    Ψ ⊆ (@uniformIdeal X (ofUniformBasis Ψ hΨ) : Set (X → X → ℝ≥0∞)) :=
  subset_saturate Ψ

/-- Saturating the uniform ideal generated by `Ψ` recovers `saturate Ψ`. -/
lemma saturate_ofUniformBasis {X : Type u} (Ψ : Set (X → X → ℝ≥0∞)) (hΨ : IsUniformBasis Ψ) :
    saturate (@uniformIdeal X (ofUniformBasis Ψ hΨ) : Set (X → X → ℝ≥0∞)) = saturate Ψ :=
  saturate_saturate Ψ

/-- Predicate asserting that `Ψ` is a uniform basis generating the given `UniformGaugeSpace`
structure on `X`. -/
@[expose]
def HasUniformBasis {X : Type*} [UniformGaugeSpace X] (Ψ : Set (X → X → ℝ≥0∞)) : Prop :=
  IsUniformBasis Ψ ∧ (uniformIdeal (X := X) : Set (X → X → ℝ≥0∞)) = saturate Ψ

/-- Characterization of `UniformGaugeSpace.HasUniformBasis`. -/
@[grind =]
lemma hasUniformBasis_iff {X : Type*} [UniformGaugeSpace X] (Ψ : Set (X → X → ℝ≥0∞)) :
    HasUniformBasis Ψ ↔
      IsUniformBasis Ψ ∧ (uniformIdeal (X := X) : Set (X → X → ℝ≥0∞)) = saturate Ψ :=
  Iff.rfl

/-- In any uniform gauge space, `uniformIdeal` itself is a uniform basis. -/
lemma hasUniformBasis_self (X : Type*) [UniformGaugeSpace X] :
    HasUniformBasis (uniformIdeal (X := X) : Set (X → X → ℝ≥0∞)) :=
  ⟨isUniformBasis_uniformIdeal X, saturate_uniformIdeal.symm⟩

/-- Any uniform basis `Ψ` is a basis for `ofUniformBasis Ψ hΨ`. -/
@[simp]
lemma hasUniformBasis_ofUniformBasis {X : Type u} (Ψ : Set (X → X → ℝ≥0∞))
    (hΨ : IsUniformBasis Ψ) :
    @HasUniformBasis X (ofUniformBasis Ψ hΨ) Ψ :=
  ⟨hΨ, rfl⟩

/-- Uniqueness of the uniform gauge space generated by a uniform basis: if `Ψ` is a uniform basis
for `U`, then `U = ofUniformBasis Ψ hΨ.1`. -/
lemma eq_ofUniformBasis_of_hasUniformBasis {X : Type u} {U : UniformGaugeSpace X}
    {Ψ : Set (X → X → ℝ≥0∞)} (hΨ : @HasUniformBasis X U Ψ) :
    U = ofUniformBasis Ψ hΨ.1 := by
  ext d
  have hset : (U.uniformIdeal : Set (X → X → ℝ≥0∞)) = saturate Ψ := hΨ.2
  change d ∈ (U.uniformIdeal : Set (X → X → ℝ≥0∞)) ↔ d ∈ saturate Ψ
  rw [hset]

end UniformBasis

end UniformGaugeSpace

end UniformGaugeSpaceDef

section Contractions

namespace UniformGaugeSpace

section Unbundled

variable {X : Type*} {Y : Type*} {Z : Type*}
variable [UniformGaugeSpace X] [UniformGaugeSpace Y] [UniformGaugeSpace Z]

/-- A map `f : X → Y` between uniform gauge spaces is a *uniform contraction* if pulling back
every uniform distance on `Y` along `f` yields a uniform distance on `X`. -/
def IsContraction (f : X → Y) : Prop :=
  ∀ d' : Y → Y → ℝ≥0∞, d' ∈ uniformIdeal → (fun x₁ x₂ ↦ d' (f x₁) (f x₂)) ∈ uniformIdeal

/-- Characterization of `UniformGaugeSpace.IsContraction`. -/
@[grind =]
lemma isContraction_iff (f : X → Y) :
    IsContraction f ↔
      ∀ d' : Y → Y → ℝ≥0∞, d' ∈ uniformIdeal → (fun x₁ x₂ ↦ d' (f x₁) (f x₂)) ∈ uniformIdeal :=
  Iff.rfl

/-- The identity map on any uniform gauge space is a uniform contraction. -/
@[simp]
lemma IsContraction.id : IsContraction (id : X → X) :=
  fun _ hd ↦ hd

/-- The composition of uniform contractions is a uniform contraction. -/
lemma IsContraction.comp {g : Y → Z} {f : X → Y}
    (hg : IsContraction g) (hf : IsContraction f) : IsContraction (g ∘ f) :=
  fun d'' hd'' ↦ hf _ (hg d'' hd'')

/-- Every constant map between uniform gauge spaces is a uniform contraction. -/
@[simp]
lemma isContraction_const (y : Y) : IsContraction (fun _ : X ↦ y) := by
  intro d' hd'
  have hzero : (fun _ _ : X ↦ d' y y) = 0 := by
    ext _ _
    exact self_eq_zero hd' y
  rw [hzero]
  exact zero_mem_uniformIdeal

/-- A map `f : X → Y` is a uniform contraction iff pulling back every member of a uniform basis
`Ψ'` for `Y` lies in the uniform ideal of `X`. -/
lemma isContraction_iff_uniformBasis {Ψ' : Set (Y → Y → ℝ≥0∞)}
    (hΨ' : HasUniformBasis Ψ') (f : X → Y) :
    IsContraction f ↔
      ∀ d' ∈ Ψ', (fun x₁ x₂ ↦ d' (f x₁) (f x₂)) ∈ uniformIdeal := by
  refine ⟨fun hf d' hd' ↦ hf d' ?_, fun hf e' he' ↦ ?_⟩
  · change d' ∈ (uniformIdeal (X := Y) : Set (Y → Y → ℝ≥0∞))
    rw [hΨ'.2]
    exact subset_saturate Ψ' hd'
  · have he'_sat : e' ∈ saturate Ψ' := by
      rw [← hΨ'.2]
      exact he'
    refine saturated fun ε hε N ↦ ?_
    obtain ⟨d', hd', hed'⟩ := he'_sat ε hε N
    exact ⟨fun x₁ x₂ ↦ d' (f x₁) (f x₂), hf d' hd', fun x₁ x₂ ↦ hed' (f x₁) (f x₂)⟩

end Unbundled

/-- A bundled uniform contraction between uniform gauge spaces `X` and `Y`. -/
@[ext]
structure Contraction (X : Type u) (Y : Type v) [UniformGaugeSpace X] [UniformGaugeSpace Y] where
  /-- The underlying function of a uniform contraction. -/
  toFun : X → Y
  /-- Proof that the underlying function is a uniform contraction. -/
  isContraction' : IsContraction toFun

namespace Contraction

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [UniformGaugeSpace X] [UniformGaugeSpace Y] [UniformGaugeSpace Z]

/-- Coercion of a bundled `Contraction` to its underlying function. -/
instance instFunLike : FunLike (Contraction X Y) X Y where
  coe := Contraction.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The `toFun` field of a `Contraction` coincides with its function coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (f : Contraction X Y) : f.toFun = ⇑f :=
  rfl

/-- Function coercion of a `Contraction` constructed with `Contraction.mk`. -/
@[simp, grind =]
lemma coe_mk (f : X → Y) (hf : IsContraction f) :
    ⇑(⟨f, hf⟩ : Contraction X Y) = f :=
  rfl

/-- Pointwise evaluation of a `Contraction` constructed with `Contraction.mk`. -/
lemma mk_apply (f : X → Y) (hf : IsContraction f) (x : X) :
    (⟨f, hf⟩ : Contraction X Y) x = f x :=
  rfl

/-- The underlying function of a bundled `Contraction` satisfies `IsContraction`. -/
lemma isContraction (f : Contraction X Y) : IsContraction ⇑f :=
  f.isContraction'

/-- Pointwise extensionality for bundled `Contraction`s. -/
@[ext (iff := false)]
lemma ext_apply {f g : Contraction X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

variable (X) in
/-- The identity bundled uniform contraction on `X`. -/
@[expose]
def id : Contraction X X :=
  ⟨_root_.id, IsContraction.id⟩

/-- Definitional unfolding of `UniformGaugeSpace.Contraction.id`. -/
lemma id_def : Contraction.id X = ⟨_root_.id, IsContraction.id⟩ :=
  rfl

/-- Function coercion of `UniformGaugeSpace.Contraction.id`. -/
@[simp, grind =]
lemma coe_id : ⇑(Contraction.id X) = _root_.id :=
  rfl

/-- Pointwise evaluation of `UniformGaugeSpace.Contraction.id`. -/
lemma id_apply (x : X) : Contraction.id X x = x :=
  rfl

/-- Composition of bundled uniform contractions. -/
@[expose]
def comp (g : Contraction Y Z) (f : Contraction X Y) : Contraction X Z :=
  ⟨g.toFun ∘ f.toFun, g.isContraction'.comp f.isContraction'⟩

/-- Definitional unfolding of `UniformGaugeSpace.Contraction.comp`. -/
lemma comp_def (g : Contraction Y Z) (f : Contraction X Y) :
    g.comp f = ⟨g.toFun ∘ f.toFun, g.isContraction'.comp f.isContraction'⟩ :=
  rfl

/-- Function coercion of `UniformGaugeSpace.Contraction.comp`. -/
@[simp, grind =]
lemma coe_comp (g : Contraction Y Z) (f : Contraction X Y) :
    ⇑(g.comp f) = ⇑g ∘ ⇑f :=
  rfl

/-- Pointwise evaluation of `UniformGaugeSpace.Contraction.comp`. -/
lemma comp_apply (g : Contraction Y Z) (f : Contraction X Y) (x : X) :
    g.comp f x = g (f x) :=
  rfl

/-- Right identity law for `UniformGaugeSpace.Contraction.comp`. -/
@[simp, grind =]
lemma comp_id (f : Contraction X Y) : f.comp (Contraction.id X) = f :=
  rfl

/-- Left identity law for `UniformGaugeSpace.Contraction.comp`. -/
@[simp, grind =]
lemma id_comp (f : Contraction X Y) : (Contraction.id Y).comp f = f :=
  rfl

/-- Associativity of `UniformGaugeSpace.Contraction.comp`. -/
lemma comp_assoc {W : Type*} [UniformGaugeSpace W]
    (h : Contraction Z W) (g : Contraction Y Z) (f : Contraction X Y) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

variable (X) in
/-- Constant bundled uniform contraction from `X` to `Y` with value `y`. -/
@[expose]
def const (y : Y) : Contraction X Y :=
  ⟨fun _ ↦ y, isContraction_const y⟩

/-- Definitional unfolding of `UniformGaugeSpace.Contraction.const`. -/
lemma const_def (y : Y) : Contraction.const X y = ⟨fun _ ↦ y, isContraction_const y⟩ :=
  rfl

/-- Function coercion of `UniformGaugeSpace.Contraction.const`. -/
@[simp, grind =]
lemma coe_const (y : Y) : ⇑(Contraction.const X y) = fun _ : X ↦ y :=
  rfl

/-- Pointwise evaluation of `UniformGaugeSpace.Contraction.const`. -/
lemma const_apply (y : Y) (x : X) : Contraction.const X y x = y :=
  rfl

end Contraction

end UniformGaugeSpace

end Contractions

section PseudoEMetricAndWitnesses

namespace UniformGaugeSpace

/-- The saturation of a singleton `{d₀}` is the principal down-set `{d | d ≤ d₀}`. -/
@[simp]
lemma saturate_singleton {X : Type*} (d₀ : X → X → ℝ≥0∞) :
    saturate ({d₀} : Set (X → X → ℝ≥0∞)) = Set.Iic d₀ := by
  ext d
  rw [mem_saturate_iff, Set.mem_Iic]
  constructor
  · intro h x y
    rcases eq_or_ne (d₀ x y) ⊤ with htop | hne
    · simp [htop]
    · obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = d₀ x y :=
        ⟨(d₀ x y).toNNReal, ENNReal.coe_toNNReal hne⟩
      have h1 : d x y ⊓ ((r + 2 : ℝ≥0) : ℝ≥0∞) ≤ (r : ℝ≥0∞) + 1 := by
        obtain ⟨b, hb, hle⟩ := h 1 one_pos (r + 2)
        have hxy := hle x y
        rwa [Set.mem_singleton_iff.mp hb, ← hr] at hxy
      have hlt : (r : ℝ≥0∞) + 1 < ((r + 2 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_lt_coe.mpr (by simp)
      have hdn : d x y < ((r + 2 : ℝ≥0) : ℝ≥0∞) :=
        lt_of_not_ge fun hge ↦ not_lt_of_ge (by rwa [inf_eq_right.mpr hge] at h1) hlt
      rw [← hr]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨b, hb, hle⟩ := h ε hε (r + 2)
      have h2 := hle x y
      rw [Set.mem_singleton_iff.mp hb, ← hr] at h2
      rwa [inf_eq_left.mpr hdn.le] at h2
  · intro h ε _ N
    exact ⟨d₀, Set.mem_singleton d₀, fun x y ↦ inf_le_left.trans ((h x y).trans le_self_add)⟩

/-- For any `PseudoEMetricSpace X`, the singleton `{edist}` is a uniform basis on `X`. -/
lemma isUniformBasis_singleton_edist (X : Type*) [PseudoEMetricSpace X] :
    IsUniformBasis ({(edist : X → X → ℝ≥0∞)} : Set (X → X → ℝ≥0∞)) := by
  refine ⟨Set.singleton_nonempty _, ?_, ?_, ?_, ?_⟩
  · intro d₁ hd₁ d₂ hd₂
    rw [Set.mem_singleton_iff.mp hd₁, Set.mem_singleton_iff.mp hd₂]
    exact ⟨edist, Set.mem_singleton _, le_rfl, le_rfl⟩
  · intro d hd x
    rw [Set.mem_singleton_iff.mp hd]
    exact edist_self x
  · intro d hd N
    rw [Set.mem_singleton_iff.mp hd]
    exact ⟨edist, Set.mem_singleton _, fun x y z ↦ inf_le_left.trans (edist_triangle x y z)⟩
  · intro d hd
    rw [Set.mem_singleton_iff.mp hd, Set.mem_singleton_iff]
    ext x y
    exact edist_comm y x

/-- The canonical `UniformGaugeSpace` generated by the extended pseudometric `{edist}` on a
`PseudoEMetricSpace`. -/
@[expose, instance_reducible]
noncomputable def ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] :
    UniformGaugeSpace X :=
  ofUniformBasis {(edist : X → X → ℝ≥0∞)} (isUniformBasis_singleton_edist X)

/-- Definitional unfolding of `UniformGaugeSpace.ofPseudoEMetricSpace`. -/
lemma ofPseudoEMetricSpace_def (X : Type u) [PseudoEMetricSpace X] :
    ofPseudoEMetricSpace X =
      ofUniformBasis {(edist : X → X → ℝ≥0∞)} (isUniformBasis_singleton_edist X) :=
  rfl

/-- The singleton `{edist}` is a uniform basis for `ofPseudoEMetricSpace X`. -/
lemma hasUniformBasis_ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] :
    @HasUniformBasis X (ofPseudoEMetricSpace X) {(edist : X → X → ℝ≥0∞)} :=
  hasUniformBasis_ofUniformBasis _ _

/-- In `ofPseudoEMetricSpace X`, a distance function belongs to `uniformIdeal` iff it is pointwise
bounded above by `edist`. -/
lemma mem_ofPseudoEMetricSpace_iff {X : Type u} [PseudoEMetricSpace X] {d : X → X → ℝ≥0∞} :
    d ∈ @uniformIdeal X (ofPseudoEMetricSpace X) ↔ d ≤ edist := by
  rw [ofPseudoEMetricSpace_def, mem_ofUniformBasis_iff, saturate_singleton]
  rfl

/-- A map between `PseudoEMetricSpace`s is a uniform contraction for `ofPseudoEMetricSpace` iff
it is `1`-Lipschitz. -/
lemma isContraction_ofPseudoEMetricSpace_iff {X : Type u} {Y : Type v}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (f : X → Y) :
    @IsContraction X Y (ofPseudoEMetricSpace X) (ofPseudoEMetricSpace Y) f ↔
      ∀ x₁ x₂, edist (f x₁) (f x₂) ≤ edist x₁ x₂ := by
  have hiff := @isContraction_iff_uniformBasis X Y
    (ofPseudoEMetricSpace X) (ofPseudoEMetricSpace Y)
    {(edist : Y → Y → ℝ≥0∞)} (hasUniformBasis_ofPseudoEMetricSpace Y) f
  rw [hiff]
  simp [Pi.le_def]

/-- The canonical Euclidean `UniformGaugeSpace` structure on `ℝ`. -/
@[expose, instance_reducible]
noncomputable def ofPseudoEMetricSpaceReal : UniformGaugeSpace ℝ :=
  ofPseudoEMetricSpace ℝ

/-- Canonical Euclidean `UniformGaugeSpace` instance on `ℝ`. -/
noncomputable instance instUniformGaugeSpaceReal : UniformGaugeSpace ℝ :=
  ofPseudoEMetricSpaceReal

/-- In `ofPseudoEMetricSpaceReal`, the Euclidean extended metric `edist` belongs to
`uniformIdeal`. -/
theorem edist_mem_ofPseudoEMetricSpaceReal :
    (edist : ℝ → ℝ → ℝ≥0∞) ∈ @uniformIdeal ℝ ofPseudoEMetricSpaceReal := by
  rw [mem_ofPseudoEMetricSpace_iff]

/-- The contraction `x ↦ x / 2` on `ℝ` is a uniform contraction for `ofPseudoEMetricSpaceReal`. -/
theorem isContraction_half_real :
    @IsContraction ℝ ℝ ofPseudoEMetricSpaceReal ofPseudoEMetricSpaceReal
      (fun x : ℝ ↦ x / 2) := by
  rw [isContraction_ofPseudoEMetricSpace_iff]
  intro x₁ x₂
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  calc
    |x₁ / 2 - x₂ / 2| = |(x₁ - x₂) / 2| := by ring_nf
    _ = |x₁ - x₂| / 2 := by rw [abs_div, abs_two]
    _ ≤ |x₁ - x₂| := half_le_self (abs_nonneg _)

/-- The dilation `x ↦ 2 * x` on `ℝ` is not a uniform contraction for `ofPseudoEMetricSpaceReal`. -/
theorem not_isContraction_two_mul_real :
    ¬ @IsContraction ℝ ℝ ofPseudoEMetricSpaceReal ofPseudoEMetricSpaceReal
        (fun x : ℝ ↦ 2 * x) := by
  rw [isContraction_ofPseudoEMetricSpace_iff]
  intro h
  have h1 := h 0 1
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq] at h1
  norm_num at h1

/-- Negative witness failing (AU1): the constant function `1` on `ℝ` does not generate a uniform
basis. -/
theorem not_isUniformBasis_const_one_real :
    ¬ IsUniformBasis ({(fun _ _ : ℝ ↦ (1 : ℝ≥0∞))} : Set (ℝ → ℝ → ℝ≥0∞)) := by
  intro h
  have h0 := h.2.2.1 (fun _ _ : ℝ ↦ (1 : ℝ≥0∞)) (Set.mem_singleton _) 0
  simp at h0

/-- The constant function `1` on `ℝ` does not belong to `ofPseudoEMetricSpaceReal`'s uniform
ideal. -/
theorem not_mem_ofPseudoEMetricSpaceReal_const_one :
    (fun _ _ : ℝ ↦ (1 : ℝ≥0∞)) ∉ @uniformIdeal ℝ ofPseudoEMetricSpaceReal := by
  rw [mem_ofPseudoEMetricSpace_iff]
  intro h
  have h0 := h 0 0
  simp at h0

/-- The asymmetric step function on `ℝ` satisfies diagonal vanishing (AU1). -/
theorem asym_real_self_eq_zero (x : ℝ) :
    (if x < x then (1 : ℝ≥0∞) else 0) = 0 := by
  simp

/-- The asymmetric step function on `ℝ` satisfies the truncated mixed triangle inequality (AU3). -/
theorem asym_real_triangle (N : ℝ≥0) (x y z : ℝ) :
    (if x < z then (1 : ℝ≥0∞) else 0) ⊓ (N : ℝ≥0∞) ≤
      (if x < y then (1 : ℝ≥0∞) else 0) + (if y < z then (1 : ℝ≥0∞) else 0) := by
  by_cases hxz : x < z
  · by_cases hxy : x < y
    · simp only [hxz, ↓reduceIte, hxy]
      exact inf_le_left.trans le_self_add
    · have hyz : y < z := lt_of_le_of_lt (not_lt.mp hxy) hxz
      simp only [hxz, ↓reduceIte, hyz]
      exact inf_le_left.trans le_add_self
  · simp [hxz]

/-- Negative witness failing (AU4): the asymmetric step function `fun x y ↦ if x < y then 1 else 0`
on `ℝ` satisfies ideal-basis conditions, (AU1), and (AU3), yet fails symmetry closure (AU4) and
hence is not a uniform basis. -/
theorem not_isUniformBasis_asym_real :
    ¬ IsUniformBasis ({(fun x y : ℝ ↦ if x < y then (1 : ℝ≥0∞) else 0)} :
      Set (ℝ → ℝ → ℝ≥0∞)) := by
  intro h
  have hsym := h.2.2.2.2 _ (Set.mem_singleton _)
  rw [Set.mem_singleton_iff] at hsym
  have h01 := congrFun (congrFun hsym 0) 1
  simp at h01

end UniformGaugeSpace

end PseudoEMetricAndWitnesses

end PaperLib
