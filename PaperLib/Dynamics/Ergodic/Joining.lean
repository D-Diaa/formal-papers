module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Joinings and Furstenberg Disjointness of Circle Rotations

This file develops the basic theory of joinings and Furstenberg disjointness for
measure-preserving dynamical systems (Furstenberg 1967; Einsiedler–Ward, Chapter 6), together with
the complete Fourier characterization of joinings and disjointness for circle rotations on
`UnitAddCircle = ℝ ⧸ ℤ`.

A *joining* of two measure-preserving systems `(X, μ, T)` and `(Y, ν, S)` is a probability measure
`ρ` on `X × Y` whose coordinate marginals are `μ` and `ν` and which is invariant under
`Prod.map T S`. The two systems are *Furstenberg disjoint* when the product measure `μ.prod ν` is
the unique joining.

## Main declarations

- `MeasureTheory.IsJoining`, `MeasureTheory.joinings`, `MeasureTheory.IsFurstenbergDisjoint`:
  joinings, the joining set $J(T, S)$, and Furstenberg disjointness, with `_def` and `_iff`
  characterizations.
- `MeasureTheory.MeasurePreserving.isJoining_prod`,
  `MeasureTheory.MeasurePreserving.isJoining_map_graph`,
  `MeasureTheory.MeasurePreserving.isJoining_map_diag`, `MeasureTheory.IsJoining.swap`,
  `MeasureTheory.bijOn_map_swap_joinings`, `MeasureTheory.IsFurstenbergDisjoint.symm`,
  `MeasureTheory.isFurstenbergDisjoint_comm`: basic joining constructions, swap bijection, and
  symmetry.
- `MeasureTheory.MeasurePreserving.not_isFurstenbergDisjoint_of_ae_semiconj`,
  `MeasureTheory.MeasurePreserving.not_isFurstenbergDisjoint_self_of_exists_measurableSet`:
  Furstenberg's factor obstruction (a system is never disjoint from a nontrivial factor or from
  itself).
- `AddCircle.fourierCoeff2D`, `AddCircle.measure_ext_of_fourierCoeff2D_eq`: two-dimensional
  Fourier coefficients on `UnitAddCircle × UnitAddCircle` and Fourier uniqueness for finite Borel
  measures.
- `AddCircle.isJoining_add_left_iff_fourierCoeff2D`,
  `AddCircle.mem_joinings_add_left_iff_fourierCoeff2D`,
  `AddCircle.isJoining_add_right_iff_fourierCoeff2D`: exact Fourier characterization of
  $J(T_\alpha, T_\beta)$ for circle rotations on `UnitAddCircle`.
- `AddCircle.isFurstenbergDisjoint_add_left_iff_no_resonance`,
  `AddCircle.isFurstenbergDisjoint_add_left_iff`,
  `AddCircle.isFurstenbergDisjoint_add_left_tfae` (and `_add_right_` counterparts): Furstenberg
  disjointness of $T_\alpha$ and $T_\beta$ is equivalent to the absence of nontrivial integer
  resonances $m \alpha + n \beta \in \mathbb{Z}$ ($m, n \neq 0$), and equivalently to either
  exactly one of $\alpha, \beta$ being irrational or both being irrational with
  `LinearIndependent ℚ ![1, α, β]`.
- `AddCircle.isFurstenbergDisjoint_add_left_sqrt_two_zero`,
  `AddCircle.not_isFurstenbergDisjoint_add_left_self`: concrete positive and negative witnesses on
  the nontrivial circle `UnitAddCircle`.
-/

public section

open scoped ComplexConjugate ENNReal Topology
open Filter MeasureTheory Set

namespace MeasureTheory

section GeneralJoinings

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A Borel/measurable probability measure `ρ` on `X × Y` is a *joining* of `(T, μ)` and `(S, ν)`
if its first and second marginals equal `μ` and `ν`, respectively, and `ρ` is invariant under
`Prod.map T S`. -/
def IsJoining (T : X → X) (S : Y → Y) (μ : Measure X) (ν : Measure Y)
    (ρ : Measure (X × Y)) : Prop :=
  IsProbabilityMeasure ρ ∧
    ρ.map Prod.fst = μ ∧
    ρ.map Prod.snd = ν ∧
    ρ.map (Prod.map T S) = ρ

theorem isJoining_def (T : X → X) (S : Y → Y) (μ : Measure X) (ν : Measure Y)
    (ρ : Measure (X × Y)) :
    IsJoining T S μ ν ρ =
      (IsProbabilityMeasure ρ ∧
        ρ.map Prod.fst = μ ∧
        ρ.map Prod.snd = ν ∧
        ρ.map (Prod.map T S) = ρ) := by rfl

@[simp, grind =]
theorem isJoining_iff {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    {ρ : Measure (X × Y)} :
    IsJoining T S μ ν ρ ↔
      IsProbabilityMeasure ρ ∧
        ρ.map Prod.fst = μ ∧
        ρ.map Prod.snd = ν ∧
        ρ.map (Prod.map T S) = ρ := by rfl

/-- The set $J(T, S)$ of all joinings of `(T, μ)` and `(S, ν)`. -/
def joinings (T : X → X) (S : Y → Y) (μ : Measure X) (ν : Measure Y) :
    Set (Measure (X × Y)) :=
  {ρ | IsJoining T S μ ν ρ}

theorem joinings_def (T : X → X) (S : Y → Y) (μ : Measure X) (ν : Measure Y) :
    joinings T S μ ν = {ρ | IsJoining T S μ ν ρ} := by rfl

@[simp, grind =]
theorem mem_joinings_iff {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    {ρ : Measure (X × Y)} :
    ρ ∈ joinings T S μ ν ↔ IsJoining T S μ ν ρ := by rfl

/-- Two measure-preserving systems `(T, μ)` and `(S, ν)` are *Furstenberg disjoint* if the product
measure `μ.prod ν` is their unique joining. -/
def IsFurstenbergDisjoint (T : X → X) (S : Y → Y) (μ : Measure X) (ν : Measure Y) : Prop :=
  joinings T S μ ν = {μ.prod ν}

theorem isFurstenbergDisjoint_def (T : X → X) (S : Y → Y) (μ : Measure X) (ν : Measure Y) :
    IsFurstenbergDisjoint T S μ ν = (joinings T S μ ν = {μ.prod ν}) := by rfl

@[simp, grind =]
theorem isFurstenbergDisjoint_iff {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y} :
    IsFurstenbergDisjoint T S μ ν ↔ joinings T S μ ν = {μ.prod ν} := by rfl

theorem isFurstenbergDisjoint_iff_forall {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y} :
    IsFurstenbergDisjoint T S μ ν ↔
      IsJoining T S μ ν (μ.prod ν) ∧ ∀ ρ, IsJoining T S μ ν ρ → ρ = μ.prod ν := by
  rw [isFurstenbergDisjoint_iff, Set.ext_iff]
  simp only [mem_joinings_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ⟨(h (μ.prod ν)).mpr rfl, fun ρ hρ ↦ (h ρ).mp hρ⟩,
    fun ⟨hprod, huniq⟩ ρ ↦ ⟨huniq ρ, fun h ↦ h ▸ hprod⟩⟩

namespace IsJoining

variable {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y} {ρ : Measure (X × Y)}

/-- A joining is a probability measure on `X × Y`. -/
theorem isProbabilityMeasure (h : IsJoining T S μ ν ρ) : IsProbabilityMeasure ρ :=
  (isJoining_iff.mp h).1

/-- The first coordinate marginal of a joining equals `μ`. -/
theorem map_fst (h : IsJoining T S μ ν ρ) : ρ.map Prod.fst = μ :=
  (isJoining_iff.mp h).2.1

/-- The second coordinate marginal of a joining equals `ν`. -/
theorem map_snd (h : IsJoining T S μ ν ρ) : ρ.map Prod.snd = ν :=
  (isJoining_iff.mp h).2.2.1

/-- A joining is invariant under `Prod.map T S`. -/
theorem map_prodMap (h : IsJoining T S μ ν ρ) : ρ.map (Prod.map T S) = ρ :=
  (isJoining_iff.mp h).2.2.2

/-- The first projection `Prod.fst` is measure-preserving from `(X × Y, ρ)` to `(X, μ)`. -/
theorem measurePreserving_fst (h : IsJoining T S μ ν ρ) :
    MeasurePreserving Prod.fst ρ μ :=
  ⟨measurable_fst, h.map_fst⟩

/-- The second projection `Prod.snd` is measure-preserving from `(X × Y, ρ)` to `(Y, ν)`. -/
theorem measurePreserving_snd (h : IsJoining T S μ ν ρ) :
    MeasurePreserving Prod.snd ρ ν :=
  ⟨measurable_snd, h.map_snd⟩

/-- The product transformation `Prod.map T S` preserves any joining `ρ`. -/
theorem measurePreserving_prodMap (h : IsJoining T S μ ν ρ)
    (hT : Measurable T) (hS : Measurable S) :
    MeasurePreserving (Prod.map T S) ρ ρ :=
  ⟨hT.prodMap hS, h.map_prodMap⟩

/-- Swapping the coordinates of a joining of `(T, μ)` and `(S, ν)` yields a joining of `(S, ν)`
and `(T, μ)`. -/
theorem swap (h : IsJoining T S μ ν ρ) (hT : Measurable T) (hS : Measurable S) :
    IsJoining S T ν μ (ρ.map Prod.swap) := by
  have : IsProbabilityMeasure ρ := h.isProbabilityMeasure
  rw [isJoining_iff]
  refine ⟨⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ,
    measure_univ]⟩, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact h.map_snd
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact h.map_fst
  · rw [Measure.map_map (hS.prodMap hT) measurable_swap]
    have hcomp : Prod.map S T ∘ Prod.swap = Prod.swap ∘ Prod.map T S := by
      ext ⟨x, y⟩ <;> rfl
    rw [hcomp, ← Measure.map_map measurable_swap (hT.prodMap hS), h.map_prodMap]

end IsJoining

/-- Coordinate swap `Measure.map Prod.swap` maps `joinings T S μ ν` bijectively onto
`joinings S T ν μ`. -/
theorem bijOn_map_swap_joinings {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    (hT : Measurable T) (hS : Measurable S) :
    Set.BijOn (Measure.map Prod.swap) (joinings T S μ ν) (joinings S T ν μ) := by
  have hinv_XY (ρ : Measure (X × Y)) : (ρ.map Prod.swap).map Prod.swap = ρ := by
    rw [Measure.map_map measurable_swap measurable_swap]
    have hid : (Prod.swap ∘ Prod.swap : X × Y → X × Y) = id := by ext ⟨x, y⟩ <;> rfl
    rw [hid, Measure.map_id]
  have hinv_YX (ρ : Measure (Y × X)) : (ρ.map Prod.swap).map Prod.swap = ρ := by
    rw [Measure.map_map measurable_swap measurable_swap]
    have hid : (Prod.swap ∘ Prod.swap : Y × X → Y × X) = id := by ext ⟨y, x⟩ <;> rfl
    rw [hid, Measure.map_id]
  refine ⟨fun ρ hρ ↦ hρ.swap hT hS,
    fun ρ₁ _ ρ₂ _ h ↦ by rw [← hinv_XY ρ₁, ← hinv_XY ρ₂, h],
    fun σ hσ ↦ ⟨σ.map Prod.swap, hσ.swap hS hT, hinv_YX σ⟩⟩

/-- The product measure `μ.prod ν` is always a joining of two probability measure-preserving
systems. -/
theorem MeasurePreserving.isJoining_prod {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν) :
    IsJoining T S μ ν (μ.prod ν) := by
  rw [isJoining_iff]
  refine ⟨inferInstance, ?_, ?_, (hT.prod hS).map_eq⟩
  · simp [Measure.map_fst_prod]
  · simp [Measure.map_snd_prod]

/-- The product measure `μ.prod ν` belongs to the joining set `joinings T S μ ν`. -/
theorem MeasurePreserving.prod_mem_joinings {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν) :
    μ.prod ν ∈ joinings T S μ ν :=
  hT.isJoining_prod hS

/-- **Symmetry of Furstenberg disjointness.** -/
theorem IsFurstenbergDisjoint.symm {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hdisj : IsFurstenbergDisjoint T S μ ν) :
    IsFurstenbergDisjoint S T ν μ := by
  rw [isFurstenbergDisjoint_iff_forall] at hdisj ⊢
  refine ⟨hS.isJoining_prod hT, fun ρ hρ ↦ ?_⟩
  have hswap : ρ.map Prod.swap = μ.prod ν := hdisj.2 _ (hρ.swap hS.measurable hT.measurable)
  have hinv : (ρ.map Prod.swap).map Prod.swap = ρ := by
    rw [Measure.map_map measurable_swap measurable_swap]
    have hid : (Prod.swap ∘ Prod.swap : Y × X → Y × X) = id := by ext ⟨y, x⟩ <;> rfl
    rw [hid, Measure.map_id]
  rw [← hinv, hswap, Measure.prod_swap]

/-- **Symmetry equivalence for Furstenberg disjointness.** Two probability measure-preserving
systems `(T, μ)` and `(S, ν)` are Furstenberg disjoint if and only if `(S, ν)` and `(T, μ)` are
Furstenberg disjoint. -/
theorem isFurstenbergDisjoint_comm {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν) :
    IsFurstenbergDisjoint T S μ ν ↔ IsFurstenbergDisjoint S T ν μ :=
  ⟨fun h ↦ h.symm hT hS, fun h ↦ h.symm hS hT⟩

/-- **Graph joining of an almost-everywhere factor map.** If `φ : X → Y` is a measure-preserving
factor from `(T, μ)` to `(S, ν)` with `φ ∘ T =ᵐ[μ] S ∘ φ`, then the pushforward of `μ` along the
graph `x ↦ (x, φ x)` is a joining of `(T, μ)` and `(S, ν)`. -/
theorem MeasurePreserving.isJoining_map_graph {T : X → X} {S : Y → Y}
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} [IsProbabilityMeasure μ]
    (hφ : MeasurePreserving φ μ ν) (hT : MeasurePreserving T μ μ) (hS : Measurable S)
    (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    IsJoining T S μ ν (μ.map fun x ↦ (x, φ x)) := by
  have hgraph_meas : Measurable (fun x ↦ (x, φ x)) := measurable_id.prodMk hφ.measurable
  rw [isJoining_iff]
  refine ⟨⟨by rw [Measure.map_apply hgraph_meas MeasurableSet.univ, preimage_univ,
    measure_univ]⟩, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hgraph_meas]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hgraph_meas]
    exact hφ.map_eq
  · rw [Measure.map_map (hT.measurable.prodMap hS) hgraph_meas]
    have hae : (Prod.map T S ∘ fun x ↦ (x, φ x)) =ᵐ[μ] (fun x ↦ (x, φ x)) ∘ T :=
      hsemi.mono fun x hx ↦ by
        simp only [Function.comp_apply, Prod.map_apply] at hx ⊢
        rw [hx]
    rw [Measure.map_congr hae, ← Measure.map_map hgraph_meas hT.measurable, hT.map_eq]

/-- **Diagonal self-joining.** The pushforward of `μ` along `x ↦ (x, x)` is a joining of `(T, μ)`
with itself. -/
theorem MeasurePreserving.isJoining_map_diag {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) :
    IsJoining T T μ μ (μ.map fun x ↦ (x, x)) :=
  (MeasurePreserving.id μ).isJoining_map_graph hT hT.measurable EventuallyEq.rfl

/-- **Factor obstruction to Furstenberg disjointness.** If `(T, μ)` has `(S, ν)` as an
almost-everywhere factor and `(Y, ν)` carries a measurable set of measure strictly between `0` and
`1`, then `(T, μ)` and `(S, ν)` are not Furstenberg disjoint. -/
theorem MeasurePreserving.not_isFurstenbergDisjoint_of_ae_semiconj {T : X → X} {S : Y → Y}
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hφ : MeasurePreserving φ μ ν) (hT : MeasurePreserving T μ μ) (hS : Measurable S)
    (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ)
    (hnt : ∃ B : Set Y, MeasurableSet B ∧ 0 < ν B ∧ ν B < 1) :
    ¬ IsFurstenbergDisjoint T S μ ν := by
  intro hdisj
  obtain ⟨B, hB, hB0, hB1⟩ := hnt
  have hgraph_eq : μ.map (fun x ↦ (x, φ x)) = μ.prod ν :=
    (isFurstenbergDisjoint_iff_forall.mp hdisj).2 _ (hφ.isJoining_map_graph hT hS hsemi)
  have hgraph_meas : Measurable (fun x ↦ (x, φ x)) := measurable_id.prodMk hφ.measurable
  have hset : MeasurableSet ((φ ⁻¹' B) ×ˢ B) := (hφ.measurable hB).prod hB
  have h1 : (μ.map fun x ↦ (x, φ x)) ((φ ⁻¹' B) ×ˢ B) = ν B := by
    rw [Measure.map_apply hgraph_meas hset]
    have hpre : (fun x ↦ (x, φ x)) ⁻¹' ((φ ⁻¹' B) ×ˢ B) = φ ⁻¹' B := by
      ext x
      simp
    rw [hpre, hφ.measure_preimage hB.nullMeasurableSet]
  have h2 : (μ.prod ν) ((φ ⁻¹' B) ×ˢ B) = ν B * ν B := by
    rw [Measure.prod_prod, hφ.measure_preimage hB.nullMeasurableSet]
  have heq : ν B = ν B * ν B :=
    h1.symm.trans ((congrArg (fun ρ ↦ ρ ((φ ⁻¹' B) ×ˢ B)) hgraph_eq).trans h2)
  have hne_top : ν B ≠ ⊤ := ne_top_of_lt (hB1.trans ENNReal.one_lt_top)
  have hreal : (ν B).toReal = (ν B).toReal * (ν B).toReal := by
    have := congrArg ENNReal.toReal heq
    simpa [ENNReal.toReal_mul] using this
  have hpos : 0 < (ν B).toReal := ENNReal.toReal_pos hB0.ne' hne_top
  have hlt1 : (ν B).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).mpr hB1
  nlinarith

/-- **No nontrivial system is Furstenberg disjoint from itself.** -/
theorem MeasurePreserving.not_isFurstenbergDisjoint_self_of_exists_measurableSet
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hnt : ∃ A : Set X, MeasurableSet A ∧ 0 < μ A ∧ μ A < 1) :
    ¬ IsFurstenbergDisjoint T T μ μ :=
  (MeasurePreserving.id μ).not_isFurstenbergDisjoint_of_ae_semiconj hT hT.measurable
    EventuallyEq.rfl hnt

end GeneralJoinings

end MeasureTheory

namespace AddCircle

section CircleRotations

/-- Two-dimensional Fourier coefficient of a Borel measure `ρ` on `UnitAddCircle × UnitAddCircle`
at integer frequency `(m, n) ∈ ℤ × ℤ`, defined by
`∫ p, fourier (-m) p.1 * fourier (-n) p.2 ∂ρ`. -/
noncomputable def fourierCoeff2D (ρ : Measure (UnitAddCircle × UnitAddCircle)) (m n : ℤ) : ℂ :=
  ∫ p : UnitAddCircle × UnitAddCircle, fourier (-m) p.1 * fourier (-n) p.2 ∂ρ

theorem fourierCoeff2D_def (ρ : Measure (UnitAddCircle × UnitAddCircle)) (m n : ℤ) :
    fourierCoeff2D ρ m n =
      ∫ p : UnitAddCircle × UnitAddCircle, fourier (-m) p.1 * fourier (-n) p.2 ∂ρ := by rfl

@[simp, grind =]
theorem fourierCoeff2D_apply (ρ : Measure (UnitAddCircle × UnitAddCircle)) (m n : ℤ) :
    fourierCoeff2D ρ m n =
      ∫ p : UnitAddCircle × UnitAddCircle, fourier (-m) p.1 * fourier (-n) p.2 ∂ρ := by rfl

/-- The `(0, 0)` Fourier coefficient of a probability measure on `UnitAddCircle × UnitAddCircle`
equals `1`. -/
theorem fourierCoeff2D_zero_zero (ρ : Measure (UnitAddCircle × UnitAddCircle))
    [IsProbabilityMeasure ρ] :
    fourierCoeff2D ρ 0 0 = 1 := by
  simp [fourierCoeff2D_apply]

private lemma integral_fourier_haarAddCircle (k : ℤ) :
    ∫ x : UnitAddCircle, fourier k x ∂haarAddCircle = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    have hcoeff : fourierCoeff (T := (1 : ℝ)) (fun _ ↦ (1 : ℂ)) (-k) = 0 := by
      rw [fourierCoeff_const, Pi.single_eq_of_ne (neg_ne_zero.mpr hk)]
    simpa [fourierCoeff] using hcoeff

/-- The 2D Fourier coefficients of `haarAddCircle.prod haarAddCircle` are `1` at `(0, 0)` and
`0` elsewhere. -/
theorem fourierCoeff2D_prod_haar (m n : ℤ) :
    fourierCoeff2D (haarAddCircle.prod haarAddCircle) m n =
      if m = 0 ∧ n = 0 then 1 else 0 := by
  rw [fourierCoeff2D_apply, integral_prod_mul, integral_fourier_haarAddCircle,
    integral_fourier_haarAddCircle]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

/-- Homeomorphism identifying `UnitAddCircle × UnitAddCircle` with `UnitAddTorus (Fin 2)`. -/
private def prodEquivUnitAddTorusFin2 :
    UnitAddCircle × UnitAddCircle ≃ₜ UnitAddTorus (Fin 2) where
  toFun p := ![p.1, p.2]
  invFun z := (z 0, z 1)
  left_inv _ := rfl
  right_inv z := by
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1)

private lemma continuous_integral_continuousMap
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] :
    Continuous (fun f : C(Ω, ℂ) ↦ ∫ x, f x ∂ρ) := by
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let C : ℝ := ρ.real Set.univ + 1
  have hC : 0 < C := by
    have : 0 ≤ ρ.real Set.univ := measureReal_nonneg
    linarith
  refine ⟨ε / C, div_pos hε hC, fun g hg ↦ ?_⟩
  rw [dist_eq_norm] at hg ⊢
  have hf_int : Integrable (fun x ↦ f x) ρ := f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hg_int : Integrable (fun x ↦ g x) ρ := g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hsub : ∫ x, g x ∂ρ - ∫ x, f x ∂ρ = ∫ x, (g x - f x) ∂ρ :=
    (integral_sub hg_int hf_int).symm
  rw [hsub]
  have hbound : ‖∫ x, (g x - f x) ∂ρ‖ ≤ ‖g - f‖ * ρ.real Set.univ := by
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ ?_)
    exact (g - f).norm_coe_le_norm x
  have hlt : ‖g - f‖ * ρ.real Set.univ < ε := by
    have hle : ρ.real Set.univ ≤ C := by linarith
    calc ‖g - f‖ * ρ.real Set.univ
      _ ≤ ‖g - f‖ * C := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hg hC
      _ = ε := div_mul_cancel₀ ε hC.ne'
  exact hbound.trans_lt hlt

/-- **One-dimensional Fourier uniqueness on `UnitAddCircle`.** Two finite Borel measures on
`UnitAddCircle` with identical integrals against every character `fourier k` coincide. -/
theorem measure_ext_of_integral_fourier_eq {μ₁ μ₂ : Measure UnitAddCircle}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ k : ℤ, ∫ x, fourier k x ∂μ₁ = ∫ x, fourier k x ∂μ₂) :
    μ₁ = μ₂ := by
  have hint_all : ∀ f : C(UnitAddCircle, ℂ), ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
    let S : Set C(UnitAddCircle, ℂ) := {f | ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂}
    have hclosed : IsClosed S :=
      isClosed_eq (continuous_integral_continuousMap μ₁) (continuous_integral_continuousMap μ₂)
    let W : Submodule ℂ C(UnitAddCircle, ℂ) :=
      { carrier := S
        add_mem' := fun {f g} hf hg ↦ by
          change ∫ x, (f x + g x) ∂μ₁ = ∫ x, (f x + g x) ∂μ₂
          have hf₁ : Integrable (fun x ↦ f x) μ₁ := f.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          have hg₁ : Integrable (fun x ↦ g x) μ₁ := g.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          have hf₂ : Integrable (fun x ↦ f x) μ₂ := f.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          have hg₂ : Integrable (fun x ↦ g x) μ₂ := g.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          rw [integral_add hf₁ hg₁, integral_add hf₂ hg₂, hf, hg]
        zero_mem' := by simp [S]
        smul_mem' := fun c {f} hf ↦ by
          change ∫ x, (c • f x) ∂μ₁ = ∫ x, (c • f x) ∂μ₂
          rw [integral_smul, integral_smul, hf] }
    have hspan : Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact h k
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← span_fourier_closure_eq_top (T := (1 : ℝ))]
      exact Submodule.topologicalClosure_minimal _ hspan hclosed
    intro f
    have hfW : f ∈ W := by rw [htop]; trivial
    exact hfW
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  let gC : C(UnitAddCircle, ℂ) := ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hEq : ∫ x, Complex.ofRealCLM (g x) ∂μ₁ = ∫ x, Complex.ofRealCLM (g x) ∂μ₂ := hint_all gC
  have hg₁ : Integrable (fun x ↦ g x) μ₁ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg₂ : Integrable (fun x ↦ g x) μ₂ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Complex.ofRealCLM.integral_comp_comm hg₁, Complex.ofRealCLM.integral_comp_comm hg₂] at hEq
  exact Complex.ofReal_injective hEq

/-- **Two-dimensional Fourier uniqueness on `UnitAddCircle × UnitAddCircle`.** Two finite Borel
measures on `UnitAddCircle × UnitAddCircle` having the same 2D Fourier coefficients coincide. -/
theorem measure_ext_of_fourierCoeff2D_eq {ρ₁ ρ₂ : Measure (UnitAddCircle × UnitAddCircle)}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ∀ m n : ℤ, fourierCoeff2D ρ₁ m n = fourierCoeff2D ρ₂ m n) :
    ρ₁ = ρ₂ := by
  let e := prodEquivUnitAddTorusFin2
  let ν₁ : Measure (UnitAddTorus (Fin 2)) := ρ₁.map e
  let ν₂ : Measure (UnitAddTorus (Fin 2)) := ρ₂.map e
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map ρ₁ e
  have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map ρ₂ e
  have hmFourier_eq : ∀ k : Fin 2 → ℤ,
      ∫ z, UnitAddTorus.mFourier k z ∂ν₁ = ∫ z, UnitAddTorus.mFourier k z ∂ν₂ := by
    intro k
    have hcont : Continuous (fun z ↦ UnitAddTorus.mFourier k z) :=
      (UnitAddTorus.mFourier k).continuous
    rw [integral_map e.continuous.aemeasurable hcont.aestronglyMeasurable,
      integral_map e.continuous.aemeasurable hcont.aestronglyMeasurable]
    have hfun : (fun p : UnitAddCircle × UnitAddCircle ↦ UnitAddTorus.mFourier k (e p)) =
        fun p ↦ fourier (-(-k 0)) p.1 * fourier (-(-k 1)) p.2 := by
      funext p
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, neg_neg]
      rfl
    rw [hfun]
    exact h (-k 0) (-k 1)
  have hint_all : ∀ f : C(UnitAddTorus (Fin 2), ℂ), ∫ z, f z ∂ν₁ = ∫ z, f z ∂ν₂ := by
    let S : Set C(UnitAddTorus (Fin 2), ℂ) := {f | ∫ z, f z ∂ν₁ = ∫ z, f z ∂ν₂}
    have hclosed : IsClosed S :=
      isClosed_eq (continuous_integral_continuousMap ν₁) (continuous_integral_continuousMap ν₂)
    let W : Submodule ℂ C(UnitAddTorus (Fin 2), ℂ) :=
      { carrier := S
        add_mem' := fun {f g} hf hg ↦ by
          change ∫ z, (f z + g z) ∂ν₁ = ∫ z, (f z + g z) ∂ν₂
          have hf₁ : Integrable (fun z ↦ f z) ν₁ := f.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          have hg₁ : Integrable (fun z ↦ g z) ν₁ := g.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          have hf₂ : Integrable (fun z ↦ f z) ν₂ := f.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          have hg₂ : Integrable (fun z ↦ g z) ν₂ := g.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
          rw [integral_add hf₁ hg₁, integral_add hf₂ hg₂, hf, hg]
        zero_mem' := by simp [S]
        smul_mem' := fun c {f} hf ↦ by
          change ∫ z, (c • f z) ∂ν₁ = ∫ z, (c • f z) ∂ν₂
          rw [integral_smul, integral_smul, hf] }
    have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))) ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hmFourier_eq k
    have htop : W = ⊤ := by
      rw [eq_top_iff, ← UnitAddTorus.span_mFourier_closure_eq_top (d := Fin 2)]
      exact Submodule.topologicalClosure_minimal _ hspan hclosed
    intro f
    have hfW : f ∈ W := by rw [htop]; trivial
    exact hfW
  have hν_eq : ν₁ = ν₂ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    let gC : C(UnitAddTorus (Fin 2), ℂ) :=
      ⟨fun z ↦ (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have hEq : ∫ z, Complex.ofRealCLM (g z) ∂ν₁ = ∫ z, Complex.ofRealCLM (g z) ∂ν₂ := hint_all gC
    have hg₁ : Integrable (fun z ↦ g z) ν₁ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg₂ : Integrable (fun z ↦ g z) ν₂ :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Complex.ofRealCLM.integral_comp_comm hg₁, Complex.ofRealCLM.integral_comp_comm hg₂] at hEq
    exact Complex.ofReal_injective hEq
  have hback (ρ : Measure (UnitAddCircle × UnitAddCircle)) : (ρ.map e).map e.symm = ρ := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    have hid : (e.symm ∘ e : UnitAddCircle × UnitAddCircle → UnitAddCircle × UnitAddCircle) = id :=
      funext fun p ↦ e.symm_apply_apply p
    rw [hid, Measure.map_id]
  rw [← hback ρ₁, ← hback ρ₂]
  exact congrArg (Measure.map e.symm) hν_eq

/-- First-marginal Haar characterization via 2D Fourier coefficients. -/
theorem map_fst_eq_haarAddCircle_iff_fourierCoeff2D
    (ρ : Measure (UnitAddCircle × UnitAddCircle)) [IsProbabilityMeasure ρ] :
    ρ.map Prod.fst = haarAddCircle ↔ ∀ m : ℤ, m ≠ 0 → fourierCoeff2D ρ m 0 = 0 := by
  have : IsProbabilityMeasure (ρ.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]⟩
  constructor
  · intro hfst m hm
    rw [fourierCoeff2D_apply]
    simp only [neg_zero, fourier_zero, mul_one]
    have hmap : ∫ p : UnitAddCircle × UnitAddCircle, fourier (-m) p.1 ∂ρ =
        ∫ x : UnitAddCircle, fourier (-m) x ∂(ρ.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable
        (fourier (-m)).continuous.aestronglyMeasurable).symm
    rw [hmap, hfst, integral_fourier_haarAddCircle, ite_eq_right (neg_ne_zero.mpr hm)]
  · intro h
    refine measure_ext_of_integral_fourier_eq fun k ↦ ?_
    rw [integral_map measurable_fst.aemeasurable (fourier k).continuous.aestronglyMeasurable,
      integral_fourier_haarAddCircle]
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [ite_eq_right hk]
      have hmk := h (-k) (neg_ne_zero.mpr hk)
      simpa [fourierCoeff2D_apply, neg_neg] using hmk

/-- Second-marginal Haar characterization via 2D Fourier coefficients. -/
theorem map_snd_eq_haarAddCircle_iff_fourierCoeff2D
    (ρ : Measure (UnitAddCircle × UnitAddCircle)) [IsProbabilityMeasure ρ] :
    ρ.map Prod.snd = haarAddCircle ↔ ∀ n : ℤ, n ≠ 0 → fourierCoeff2D ρ 0 n = 0 := by
  have : IsProbabilityMeasure (ρ.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ, measure_univ]⟩
  constructor
  · intro hsnd n hn
    rw [fourierCoeff2D_apply]
    simp only [neg_zero, fourier_zero, one_mul]
    have hmap : ∫ p : UnitAddCircle × UnitAddCircle, fourier (-n) p.2 ∂ρ =
        ∫ y : UnitAddCircle, fourier (-n) y ∂(ρ.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable
        (fourier (-n)).continuous.aestronglyMeasurable).symm
    rw [hmap, hsnd, integral_fourier_haarAddCircle, ite_eq_right (neg_ne_zero.mpr hn)]
  · intro h
    refine measure_ext_of_integral_fourier_eq fun k ↦ ?_
    rw [integral_map measurable_snd.aemeasurable (fourier k).continuous.aestronglyMeasurable,
      integral_fourier_haarAddCircle]
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [ite_eq_right hk]
      have hnk := h (-k) (neg_ne_zero.mpr hk)
      simpa [fourierCoeff2D_apply, neg_neg] using hnk

private lemma fourier_mul_fourier_eq_one_iff (α β : ℝ) (m n : ℤ) :
    fourier (-m) (α : UnitAddCircle) * fourier (-n) (β : UnitAddCircle) = 1 ↔
      ∃ k : ℤ, (m : ℝ) * α + (n : ℝ) * β = (k : ℝ) := by
  have hlhs : fourier (-m) (α : UnitAddCircle) * fourier (-n) (β : UnitAddCircle) =
      Complex.exp (2 * Real.pi * Complex.I * (-((m : ℝ) * α + (n : ℝ) * β) : ℝ)) := by
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hlhs, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : (2 : ℂ) * Real.pi * Complex.I * (-((m : ℝ) * α + (n : ℝ) * β) : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hk
    have hcancel : (-((m : ℝ) * α + (n : ℝ) * β) : ℂ) = (k : ℂ) :=
      mul_left_cancel₀ h2piI hmul
    have hre := congrArg Complex.re hcancel
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hreal : -((m : ℝ) * α + (n : ℝ) * β) = ((-k : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [hreal]
    push_cast
    ring

/-- **Rotation invariance characterization via 2D Fourier coefficients.** A finite Borel measure `ρ`
on `UnitAddCircle × UnitAddCircle` is invariant under `Prod.map ((α : UnitAddCircle) + ·)
((β : UnitAddCircle) + ·)` if and only if its nonzero 2D Fourier coefficients are supported on the
resonance lattice `m * α + n * β ∈ ℤ`. -/
theorem map_prodMap_add_left_eq_self_iff_fourierCoeff2D (α β : ℝ)
    (ρ : Measure (UnitAddCircle × UnitAddCircle)) [IsFiniteMeasure ρ] :
    ρ.map (Prod.map ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)) = ρ ↔
      ∀ m n : ℤ, fourierCoeff2D ρ m n ≠ 0 →
        ∃ k : ℤ, (m : ℝ) * α + (n : ℝ) * β = (k : ℝ) := by
  let R : UnitAddCircle × UnitAddCircle → UnitAddCircle × UnitAddCircle :=
    Prod.map ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)
  have hR_cont : Continuous R := by fun_prop
  have : IsFiniteMeasure (ρ.map R) := Measure.isFiniteMeasure_map ρ R
  have hcoeff_map (m n : ℤ) :
      fourierCoeff2D (ρ.map R) m n =
        (fourier (-m) (α : UnitAddCircle) * fourier (-n) (β : UnitAddCircle)) *
          fourierCoeff2D ρ m n := by
    have hfm : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
        fourier (-m) p.1 * fourier (-n) p.2) := by fun_prop
    rw [fourierCoeff2D_apply, integral_map hR_cont.aemeasurable hfm.aestronglyMeasurable]
    have hrew : (fun p : UnitAddCircle × UnitAddCircle ↦
        fourier (-m) (R p).1 * fourier (-n) (R p).2) =
        fun p ↦ (fourier (-m) (α : UnitAddCircle) * fourier (-n) (β : UnitAddCircle)) *
          (fourier (-m) p.1 * fourier (-n) p.2) := by
      funext ⟨x, y⟩
      simp only [R, Prod.map_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
        Circle.coe_mul]
      ring
    rw [hrew, integral_const_mul, fourierCoeff2D_apply]
  constructor
  · intro hinv m n hmn
    have heq := congrArg (fun ν ↦ fourierCoeff2D ν m n) hinv
    rw [hcoeff_map m n] at heq
    have hone : fourier (-m) (α : UnitAddCircle) * fourier (-n) (β : UnitAddCircle) = 1 := by
      have hmul : (fourier (-m) (α : UnitAddCircle) * fourier (-n) (β : UnitAddCircle) - 1) *
          fourierCoeff2D ρ m n = 0 := by
        linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hmn)
    exact (fourier_mul_fourier_eq_one_iff α β m n).mp hone
  · intro hres
    refine measure_ext_of_fourierCoeff2D_eq fun m n ↦ ?_
    rw [hcoeff_map m n]
    by_cases hmn : fourierCoeff2D ρ m n = 0
    · rw [hmn, mul_zero]
    · rw [(fourier_mul_fourier_eq_one_iff α β m n).mpr (hres m n hmn), one_mul]

private lemma isProbabilityMeasure_of_fourierCoeff2D_zero_zero_eq_one
    {ρ : Measure (UnitAddCircle × UnitAddCircle)} (h00 : fourierCoeff2D ρ 0 0 = 1) :
    IsProbabilityMeasure ρ := by
  constructor
  rw [fourierCoeff2D_apply] at h00
  simp only [neg_zero, fourier_zero, mul_one, integral_const, Complex.real_smul,
    Complex.ofReal_eq_one, Measure.real_def, ENNReal.toReal_eq_one_iff] at h00
  exact h00

/-- **Fourier characterization of circle-rotation joinings.** A measure `ρ` on
`UnitAddCircle × UnitAddCircle` belongs to $J(T_\alpha, T_\beta)$ if and only if its 2D Fourier
coefficients satisfy $\hat{\rho}(0, 0) = 1$, $\hat{\rho}(m, 0) = 0$ ($m \neq 0$),
$\hat{\rho}(0, n) = 0$ ($n \neq 0$), and
$\hat{\rho}(m, n) \neq 0 \implies m \alpha + n \beta \in \mathbb{Z}$. -/
theorem isJoining_add_left_iff_fourierCoeff2D (α β : ℝ)
    (ρ : Measure (UnitAddCircle × UnitAddCircle)) :
    IsJoining ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)
        haarAddCircle haarAddCircle ρ ↔
      fourierCoeff2D ρ 0 0 = 1 ∧
        (∀ m : ℤ, m ≠ 0 → fourierCoeff2D ρ m 0 = 0) ∧
        (∀ n : ℤ, n ≠ 0 → fourierCoeff2D ρ 0 n = 0) ∧
        (∀ m n : ℤ, fourierCoeff2D ρ m n ≠ 0 →
          ∃ k : ℤ, (m : ℝ) * α + (n : ℝ) * β = (k : ℝ)) := by
  rw [isJoining_iff]
  constructor
  · rintro ⟨hprob, hfst, hsnd, hinv⟩
    exact ⟨fourierCoeff2D_zero_zero ρ,
      (map_fst_eq_haarAddCircle_iff_fourierCoeff2D ρ).mp hfst,
      (map_snd_eq_haarAddCircle_iff_fourierCoeff2D ρ).mp hsnd,
      (map_prodMap_add_left_eq_self_iff_fourierCoeff2D α β ρ).mp hinv⟩
  · rintro ⟨h00, hfst, hsnd, hinv⟩
    have hprob : IsProbabilityMeasure ρ :=
      isProbabilityMeasure_of_fourierCoeff2D_zero_zero_eq_one h00
    exact ⟨hprob,
      (map_fst_eq_haarAddCircle_iff_fourierCoeff2D ρ).mpr hfst,
      (map_snd_eq_haarAddCircle_iff_fourierCoeff2D ρ).mpr hsnd,
      (map_prodMap_add_left_eq_self_iff_fourierCoeff2D α β ρ).mpr hinv⟩

/-- Membership in the joining set $J(T_\alpha, T_\beta)$ characterized by 2D Fourier
coefficients. -/
theorem mem_joinings_add_left_iff_fourierCoeff2D (α β : ℝ)
    (ρ : Measure (UnitAddCircle × UnitAddCircle)) :
    ρ ∈ joinings ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)
        haarAddCircle haarAddCircle ↔
      fourierCoeff2D ρ 0 0 = 1 ∧
        (∀ m : ℤ, m ≠ 0 → fourierCoeff2D ρ m 0 = 0) ∧
        (∀ n : ℤ, n ≠ 0 → fourierCoeff2D ρ 0 n = 0) ∧
        (∀ m n : ℤ, fourierCoeff2D ρ m n ≠ 0 →
          ∃ k : ℤ, (m : ℝ) * α + (n : ℝ) * β = (k : ℝ)) :=
  isJoining_add_left_iff_fourierCoeff2D α β ρ

/-- Right-translation form of `isJoining_add_left_iff_fourierCoeff2D`. -/
theorem isJoining_add_right_iff_fourierCoeff2D (α β : ℝ)
    (ρ : Measure (UnitAddCircle × UnitAddCircle)) :
    IsJoining (· + (α : UnitAddCircle)) (· + (β : UnitAddCircle))
        haarAddCircle haarAddCircle ρ ↔
      fourierCoeff2D ρ 0 0 = 1 ∧
        (∀ m : ℤ, m ≠ 0 → fourierCoeff2D ρ m 0 = 0) ∧
        (∀ n : ℤ, n ≠ 0 → fourierCoeff2D ρ 0 n = 0) ∧
        (∀ m n : ℤ, fourierCoeff2D ρ m n ≠ 0 →
          ∃ k : ℤ, (m : ℝ) * α + (n : ℝ) * β = (k : ℝ)) := by
  have h1 : (fun x : UnitAddCircle ↦ x + (α : UnitAddCircle)) = ((α : UnitAddCircle) + ·) :=
    funext fun x ↦ add_comm x _
  have h2 : (fun y : UnitAddCircle ↦ y + (β : UnitAddCircle)) = ((β : UnitAddCircle) + ·) :=
    funext fun y ↦ add_comm y _
  rw [h1, h2]
  exact isJoining_add_left_iff_fourierCoeff2D α β ρ

/-! ### Perturbation witness for resonant circle rotations -/

private noncomputable def cosineDensity (m₀ n₀ : ℤ) (p : UnitAddCircle × UnitAddCircle) : ℝ :=
  1 + (fourier m₀ p.1 * fourier n₀ p.2).re

private lemma continuous_cosineDensity (m₀ n₀ : ℤ) : Continuous (cosineDensity m₀ n₀) := by
  unfold cosineDensity
  fun_prop

private lemma cosineDensity_nonneg (m₀ n₀ : ℤ) (p : UnitAddCircle × UnitAddCircle) :
    0 ≤ cosineDensity m₀ n₀ p := by
  unfold cosineDensity
  have hnorm : ‖fourier m₀ p.1 * fourier n₀ p.2‖ = 1 := by
    rw [norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe, mul_one]
  have hre : -(fourier m₀ p.1 * fourier n₀ p.2).re ≤ 1 := by
    calc -(fourier m₀ p.1 * fourier n₀ p.2).re
      _ ≤ |(fourier m₀ p.1 * fourier n₀ p.2).re| := neg_le_abs _
      _ ≤ ‖fourier m₀ p.1 * fourier n₀ p.2‖ := Complex.abs_re_le_norm _
      _ = 1 := hnorm
  linarith

private lemma cosineDensity_ofReal (m₀ n₀ : ℤ) (p : UnitAddCircle × UnitAddCircle) :
    (cosineDensity m₀ n₀ p : ℂ) =
      1 + (1 / 2 : ℂ) * (fourier m₀ p.1 * fourier n₀ p.2) +
        (1 / 2 : ℂ) * (fourier (-m₀) p.1 * fourier (-n₀) p.2) := by
  unfold cosineDensity
  have hconj : conj (fourier m₀ p.1 * fourier n₀ p.2) =
      fourier (-m₀) p.1 * fourier (-n₀) p.2 := by
    rw [map_mul, ← fourier_neg, ← fourier_neg]
  have hre : ((fourier m₀ p.1 * fourier n₀ p.2).re : ℂ) =
      (1 / 2 : ℂ) * (fourier m₀ p.1 * fourier n₀ p.2 + conj (fourier m₀ p.1 * fourier n₀ p.2)) := by
    rw [Complex.add_conj]
    push_cast
    ring
  push_cast
  rw [hre, hconj]
  ring

private noncomputable def cosinePerturbMeasure (m₀ n₀ : ℤ) :
    Measure (UnitAddCircle × UnitAddCircle) :=
  (haarAddCircle.prod haarAddCircle).withDensity fun p ↦ ENNReal.ofReal (cosineDensity m₀ n₀ p)

private lemma fourierCoeff2D_cosinePerturbMeasure (m₀ n₀ m n : ℤ) :
    fourierCoeff2D (cosinePerturbMeasure m₀ n₀) m n =
      (if m = 0 ∧ n = 0 then 1 else 0) +
        (1 / 2 : ℂ) * (if m - m₀ = 0 ∧ n - n₀ = 0 then 1 else 0) +
        (1 / 2 : ℂ) * (if m + m₀ = 0 ∧ n + n₀ = 0 then 1 else 0) := by
  unfold fourierCoeff2D cosinePerturbMeasure
  let μ2 : Measure (UnitAddCircle × UnitAddCircle) := haarAddCircle.prod haarAddCircle
  have hmeas : Measurable (fun p : UnitAddCircle × UnitAddCircle ↦
      ENNReal.ofReal (cosineDensity m₀ n₀ p)) :=
    (continuous_cosineDensity m₀ n₀).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew : (fun p : UnitAddCircle × UnitAddCircle ↦
      (ENNReal.ofReal (cosineDensity m₀ n₀ p)).toReal • (fourier (-m) p.1 * fourier (-n) p.2)) =
      fun p ↦ (fourier (-m) p.1 * fourier (-n) p.2) +
        (1 / 2 : ℂ) * (fourier (-(m - m₀)) p.1 * fourier (-(n - n₀)) p.2) +
        (1 / 2 : ℂ) * (fourier (-(m + m₀)) p.1 * fourier (-(n + n₀)) p.2) := by
    funext p
    rw [ENNReal.toReal_ofReal (cosineDensity_nonneg m₀ n₀ p), Complex.real_smul,
      cosineDensity_ofReal]
    have hm1 : fourier m₀ p.1 * fourier (-m) p.1 = fourier (-(m - m₀)) p.1 := by
      rw [← fourier_add]; congr 2; omega
    have hn1 : fourier n₀ p.2 * fourier (-n) p.2 = fourier (-(n - n₀)) p.2 := by
      rw [← fourier_add]; congr 2; omega
    have hm2 : fourier (-m₀) p.1 * fourier (-m) p.1 = fourier (-(m + m₀)) p.1 := by
      rw [← fourier_add]; congr 2; omega
    have hn2 : fourier (-n₀) p.2 * fourier (-n) p.2 = fourier (-(n + n₀)) p.2 := by
      rw [← fourier_add]; congr 2; omega
    calc ((1 : ℂ) + 1 / 2 * (fourier m₀ p.1 * fourier n₀ p.2) +
            1 / 2 * (fourier (-m₀) p.1 * fourier (-n₀) p.2)) *
          (fourier (-m) p.1 * fourier (-n) p.2)
      _ = (fourier (-m) p.1 * fourier (-n) p.2) +
          1 / 2 * ((fourier m₀ p.1 * fourier (-m) p.1) * (fourier n₀ p.2 * fourier (-n) p.2)) +
          1 / 2 * ((fourier (-m₀) p.1 * fourier (-m) p.1) *
            (fourier (-n₀) p.2 * fourier (-n) p.2)) := by ring
      _ = _ := by rw [hm1, hn1, hm2, hn2]
  have hint (a b : ℤ) : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
      fourier (-a) p.1 * fourier (-b) p.2) μ2 :=
    (show Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
      fourier (-a) p.1 * fourier (-b) p.2) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
      (1 / 2 : ℂ) * (fourier (-(m - m₀)) p.1 * fourier (-(n - n₀)) p.2)) μ2 :=
    (hint (m - m₀) (n - n₀)).const_mul (1 / 2 : ℂ)
  have hint2 : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
      (1 / 2 : ℂ) * (fourier (-(m + m₀)) p.1 * fourier (-(n + n₀)) p.2)) μ2 :=
    (hint (m + m₀) (n + n₀)).const_mul (1 / 2 : ℂ)
  have hint01 : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦
      fourier (-m) p.1 * fourier (-n) p.2 +
        (1 / 2 : ℂ) * (fourier (-(m - m₀)) p.1 * fourier (-(n - n₀)) p.2)) μ2 :=
    (hint m n).add hint1
  rw [hrew]
  change ∫ p, ((fourier (-m) p.1 * fourier (-n) p.2 +
      (1 / 2 : ℂ) * (fourier (-(m - m₀)) p.1 * fourier (-(n - n₀)) p.2)) +
      (1 / 2 : ℂ) * (fourier (-(m + m₀)) p.1 * fourier (-(n + n₀)) p.2)) ∂μ2 = _
  rw [integral_add hint01 hint2, integral_add (hint m n) hint1,
    integral_const_mul, integral_const_mul]
  change fourierCoeff2D μ2 m n + (1 / 2 : ℂ) * fourierCoeff2D μ2 (m - m₀) (n - n₀) +
      (1 / 2 : ℂ) * fourierCoeff2D μ2 (m + m₀) (n + n₀) = _
  simp only [μ2, fourierCoeff2D_prod_haar]

/-- **No-resonance criterion for Furstenberg disjointness of circle rotations.** Two circle
rotations `T_α` and `T_β` on `(UnitAddCircle, haarAddCircle)` are Furstenberg disjoint if and only
if there is no nontrivial integer resonance `m * α + n * β ∈ ℤ` with `m ≠ 0` and `n ≠ 0`. -/
theorem isFurstenbergDisjoint_add_left_iff_no_resonance (α β : ℝ) :
    IsFurstenbergDisjoint ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)
        haarAddCircle haarAddCircle ↔
      ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ∀ k : ℤ, (m : ℝ) * α + (n : ℝ) * β ≠ (k : ℝ) := by
  have hprod : IsJoining ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)
      haarAddCircle haarAddCircle (haarAddCircle.prod haarAddCircle) :=
    (measurePreserving_add_left haarAddCircle _).isJoining_prod
      (measurePreserving_add_left haarAddCircle _)
  rw [isFurstenbergDisjoint_iff_forall]
  constructor
  · intro hdisj m₀ n₀ hm₀ hn₀ k₀ hk₀
    let ρ := cosinePerturbMeasure m₀ n₀
    have h00 : fourierCoeff2D ρ 0 0 = 1 := by
      change fourierCoeff2D (cosinePerturbMeasure m₀ n₀) 0 0 = 1
      rw [fourierCoeff2D_cosinePerturbMeasure]
      simp [hm₀]
    have hρ_join : IsJoining ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)
        haarAddCircle haarAddCircle ρ := by
      rw [isJoining_add_left_iff_fourierCoeff2D]
      refine ⟨h00, ?_, ?_, ?_⟩
      · intro m hm
        change fourierCoeff2D (cosinePerturbMeasure m₀ n₀) m 0 = 0
        rw [fourierCoeff2D_cosinePerturbMeasure]
        simp [hm, hn₀]
      · intro n hn
        change fourierCoeff2D (cosinePerturbMeasure m₀ n₀) 0 n = 0
        rw [fourierCoeff2D_cosinePerturbMeasure]
        simp [hn, hm₀]
      · intro m n hmn
        change fourierCoeff2D (cosinePerturbMeasure m₀ n₀) m n ≠ 0 at hmn
        rw [fourierCoeff2D_cosinePerturbMeasure] at hmn
        by_cases h1 : m = 0 ∧ n = 0
        · rcases h1 with ⟨rfl, rfl⟩
          exact ⟨0, by simp⟩
        · by_cases h2 : m - m₀ = 0 ∧ n - n₀ = 0
          · rcases sub_eq_zero.mp h2.1, sub_eq_zero.mp h2.2 with ⟨rfl, rfl⟩
            exact ⟨k₀, hk₀⟩
          · by_cases h3 : m + m₀ = 0 ∧ n + n₀ = 0
            · have hm_eq : m = -m₀ := eq_neg_of_add_eq_zero_left h3.1
              have hn_eq : n = -n₀ := eq_neg_of_add_eq_zero_left h3.2
              subst hm_eq hn_eq
              refine ⟨-k₀, ?_⟩
              push_cast
              linarith
            · simp [h1, h2, h3] at hmn
    have hρ_eq : ρ = haarAddCircle.prod haarAddCircle := hdisj.2 ρ hρ_join
    have hcoeff : fourierCoeff2D ρ m₀ n₀ =
        fourierCoeff2D (haarAddCircle.prod haarAddCircle) m₀ n₀ := congrArg (fun ν ↦
      fourierCoeff2D ν m₀ n₀) hρ_eq
    have hlhs : fourierCoeff2D ρ m₀ n₀ = (1 / 2 : ℂ) := by
      change fourierCoeff2D (cosinePerturbMeasure m₀ n₀) m₀ n₀ = (1 / 2 : ℂ)
      rw [fourierCoeff2D_cosinePerturbMeasure]
      have h2m : m₀ + m₀ ≠ 0 := by omega
      simp [hm₀, h2m]
    have hrhs : fourierCoeff2D (haarAddCircle.prod haarAddCircle) m₀ n₀ = 0 := by
      rw [fourierCoeff2D_prod_haar]
      simp [hm₀]
    rw [hlhs, hrhs] at hcoeff
    norm_num at hcoeff
  · intro hnores
    refine ⟨hprod, fun ρ hρ ↦ ?_⟩
    have : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
    rw [isJoining_add_left_iff_fourierCoeff2D] at hρ
    rcases hρ with ⟨h00, hm0, h0n, hres⟩
    refine measure_ext_of_fourierCoeff2D_eq fun m n ↦ ?_
    rw [fourierCoeff2D_prod_haar]
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm hn
        rw [h00]
        simp
      · subst hm
        rw [h0n n hn]
        simp [hn]
    · by_cases hn : n = 0
      · subst hn
        rw [hm0 m hm]
        simp [hm]
      · simp only [hm, hn, and_self, ↓reduceIte]
        by_contra hne
        obtain ⟨k, hk⟩ := hres m n hne
        exact hnores m n hm hn k hk

private lemma irrational_iff_forall_int_mul_ne (x : ℝ) :
    Irrational x ↔ ∀ a b : ℤ, b ≠ 0 → (b : ℝ) * x ≠ (a : ℝ) := by
  rw [irrational_iff_ne_rational]
  constructor
  · intro h a b hb heq
    apply h a b hb
    exact eq_div_of_mul_eq (Int.cast_ne_zero.mpr hb) (by linarith)
  · intro h a b hb heq
    apply h a b hb
    have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    linarith [mul_div_cancel₀ (a : ℝ) hb', congrArg ((b : ℝ) * ·) heq]

private lemma not_irrational_iff_exists_int_mul_eq (x : ℝ) :
    ¬ Irrational x ↔ ∃ a b : ℤ, b ≠ 0 ∧ (b : ℝ) * x = (a : ℝ) := by
  rw [irrational_iff_forall_int_mul_ne]
  push Not
  rfl

private lemma rat_cast_mul_den (q : ℚ) : (q : ℝ) * ((q.den : ℤ) : ℝ) = (q.num : ℝ) := by
  exact_mod_cast Rat.mul_den_eq_num q

private lemma no_resonance_iff_irrational_or_linearIndependent (α β : ℝ) :
    (∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ∀ k : ℤ, (m : ℝ) * α + (n : ℝ) * β ≠ (k : ℝ)) ↔
      ((Irrational α ∧ ¬ Irrational β) ∨ (¬ Irrational α ∧ Irrational β)) ∨
        (Irrational α ∧ Irrational β ∧ LinearIndependent ℚ ![1, α, β]) := by
  by_cases hα : Irrational α <;> by_cases hβ : Irrational β
  · simp only [hα, hβ, not_true_eq_false, and_false, false_and, or_self, true_and, false_or]
    constructor
    · intro hnores
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : (g 0 : ℝ) + (g 1 : ℝ) * α + (g 2 : ℝ) * β = 0 := by
        simpa [Fin.sum_univ_three, Rat.smul_def] using hg
      let d0 : ℤ := (g 0).den
      let d1 : ℤ := (g 1).den
      let d2 : ℤ := (g 2).den
      have hd0 : d0 ≠ 0 := Nat.cast_ne_zero.mpr (g 0).den_nz
      have hd1 : d1 ≠ 0 := Nat.cast_ne_zero.mpr (g 1).den_nz
      have hd2 : d2 ≠ 0 := Nat.cast_ne_zero.mpr (g 2).den_nz
      let m : ℤ := (g 1).num * (d0 * d2)
      let n : ℤ := (g 2).num * (d0 * d1)
      let k : ℤ := -((g 0).num * (d1 * d2))
      have hm_eq : (m : ℝ) = (g 1 : ℝ) * (d1 : ℝ) * (d0 : ℝ) * (d2 : ℝ) := by
        dsimp [m, d0, d1, d2]
        rw [rat_cast_mul_den]
        push_cast
        ring
      have hn_eq : (n : ℝ) = (g 2 : ℝ) * (d2 : ℝ) * (d0 : ℝ) * (d1 : ℝ) := by
        dsimp [n, d0, d1, d2]
        rw [rat_cast_mul_den]
        push_cast
        ring
      have hk_eq : (k : ℝ) = -((g 0 : ℝ) * (d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) := by
        dsimp [k, d0, d1, d2]
        rw [rat_cast_mul_den]
        push_cast
        ring
      have hrel : (m : ℝ) * α + (n : ℝ) * β = (k : ℝ) := by
        rw [hm_eq, hn_eq, hk_eq]
        linarith [congrArg (fun x ↦ x * (d0 : ℝ) * (d1 : ℝ) * (d2 : ℝ)) hg']
      have hm0 : m = 0 := by
        by_contra hm
        by_cases hn : n = 0
        · rw [hn] at hrel
          simp only [Int.cast_zero, zero_mul, add_zero] at hrel
          exact (irrational_iff_forall_int_mul_ne α).mp hα k m hm hrel
        · exact hnores m n hm hn k hrel
      have hn0 : n = 0 := by
        by_contra hn
        rw [hm0] at hrel
        simp only [Int.cast_zero, zero_mul, zero_add] at hrel
        exact (irrational_iff_forall_int_mul_ne β).mp hβ k n hn hrel
      have hk0 : k = 0 := by
        rw [hm0, hn0] at hrel
        simp only [Int.cast_zero, zero_mul, add_zero] at hrel
        exact_mod_cast hrel.symm
      have hg1 : g 1 = 0 :=
        Rat.num_eq_zero.mp ((mul_eq_zero.mp hm0).resolve_right (mul_ne_zero hd0 hd2))
      have hg2 : g 2 = 0 :=
        Rat.num_eq_zero.mp ((mul_eq_zero.mp hn0).resolve_right (mul_ne_zero hd0 hd1))
      have hg0 : g 0 = 0 :=
        Rat.num_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hk0)).resolve_right
          (mul_ne_zero hd1 hd2))
      intro i
      fin_cases i <;> assumption
    · intro hli m n hm hn k heq
      rw [Fintype.linearIndependent_iff] at hli
      let g : Fin 3 → ℚ := ![-(k : ℚ), (m : ℚ), (n : ℚ)]
      have hg : ∑ i : Fin 3, g i • (![1, α, β] i) = 0 := by
        simp only [Fin.sum_univ_three, Rat.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Rat.cast_neg, Rat.cast_intCast, mul_one, g]
        linarith
      have hm0 : g 1 = 0 := hli g hg 1
      dsimp [g] at hm0
      exact hm (by exact_mod_cast hm0)
  · simp only [hα, hβ, not_false_eq_true, and_self, true_or, iff_true]
    intro m n hm hn k heq
    obtain ⟨a, b, hb, hβ_eq⟩ := (not_irrational_iff_exists_int_mul_eq β).mp hβ
    apply (irrational_iff_forall_int_mul_ne α).mp hα (b * k - n * a) (b * m) (mul_ne_zero hb hm)
    push_cast
    linarith [congrArg ((b : ℝ) * ·) heq, congrArg ((n : ℝ) * ·) hβ_eq]
  · simp only [hα, hβ, not_false_eq_true, and_self, or_true, true_or, iff_true]
    intro m n hm hn k heq
    obtain ⟨a, b, hb, hα_eq⟩ := (not_irrational_iff_exists_int_mul_eq α).mp hα
    apply (irrational_iff_forall_int_mul_ne β).mp hβ (b * k - m * a) (b * n) (mul_ne_zero hb hn)
    push_cast
    linarith [congrArg ((b : ℝ) * ·) heq, congrArg ((m : ℝ) * ·) hα_eq]
  · simp only [hα, hβ, false_and, and_false, or_self, iff_false, not_forall, Decidable.not_not]
    obtain ⟨a₁, b₁, hb₁, hα_eq⟩ := (not_irrational_iff_exists_int_mul_eq α).mp hα
    obtain ⟨a₂, b₂, hb₂, hβ_eq⟩ := (not_irrational_iff_exists_int_mul_eq β).mp hβ
    refine ⟨b₁, b₂, hb₁, hb₂, a₁ + a₂, ?_⟩
    push_cast
    linarith

/-- **Furstenberg disjointness criterion for circle rotations.** Two circle rotations $T_\alpha$
and $T_\beta$ on `(UnitAddCircle, haarAddCircle)` are Furstenberg disjoint if and only if either
exactly one of $\alpha, \beta$ is irrational, or both are irrational and the triple
$(1, \alpha, \beta)$ is $\mathbb{Q}$-linearly independent. -/
theorem isFurstenbergDisjoint_add_left_iff (α β : ℝ) :
    IsFurstenbergDisjoint ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)
        haarAddCircle haarAddCircle ↔
      ((Irrational α ∧ ¬ Irrational β) ∨ (¬ Irrational α ∧ Irrational β)) ∨
        (Irrational α ∧ Irrational β ∧ LinearIndependent ℚ ![1, α, β]) :=
  (isFurstenbergDisjoint_add_left_iff_no_resonance α β).trans
    (no_resonance_iff_irrational_or_linearIndependent α β)

/-- **Three-way equivalence for Furstenberg disjointness of circle rotations.** -/
theorem isFurstenbergDisjoint_add_left_tfae (α β : ℝ) :
    List.TFAE
      [ IsFurstenbergDisjoint ((α : UnitAddCircle) + ·) ((β : UnitAddCircle) + ·)
          haarAddCircle haarAddCircle,
        ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ∀ k : ℤ, (m : ℝ) * α + (n : ℝ) * β ≠ (k : ℝ),
        ((Irrational α ∧ ¬ Irrational β) ∨ (¬ Irrational α ∧ Irrational β)) ∨
          (Irrational α ∧ Irrational β ∧ LinearIndependent ℚ ![1, α, β]) ] := by
  tfae_have 1 ↔ 2 := isFurstenbergDisjoint_add_left_iff_no_resonance α β
  tfae_have 2 ↔ 3 := no_resonance_iff_irrational_or_linearIndependent α β
  tfae_finish

/-- Right-translation variant of `isFurstenbergDisjoint_add_left_iff_no_resonance`. -/
theorem isFurstenbergDisjoint_add_right_iff_no_resonance (α β : ℝ) :
    IsFurstenbergDisjoint (· + (α : UnitAddCircle)) (· + (β : UnitAddCircle))
        haarAddCircle haarAddCircle ↔
      ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ∀ k : ℤ, (m : ℝ) * α + (n : ℝ) * β ≠ (k : ℝ) := by
  have h1 : (fun x : UnitAddCircle ↦ x + (α : UnitAddCircle)) = ((α : UnitAddCircle) + ·) :=
    funext fun x ↦ add_comm x _
  have h2 : (fun y : UnitAddCircle ↦ y + (β : UnitAddCircle)) = ((β : UnitAddCircle) + ·) :=
    funext fun y ↦ add_comm y _
  rw [h1, h2]
  exact isFurstenbergDisjoint_add_left_iff_no_resonance α β

/-- Right-translation variant of `isFurstenbergDisjoint_add_left_iff`. -/
theorem isFurstenbergDisjoint_add_right_iff (α β : ℝ) :
    IsFurstenbergDisjoint (· + (α : UnitAddCircle)) (· + (β : UnitAddCircle))
        haarAddCircle haarAddCircle ↔
      ((Irrational α ∧ ¬ Irrational β) ∨ (¬ Irrational α ∧ Irrational β)) ∨
        (Irrational α ∧ Irrational β ∧ LinearIndependent ℚ ![1, α, β]) := by
  have h1 : (fun x : UnitAddCircle ↦ x + (α : UnitAddCircle)) = ((α : UnitAddCircle) + ·) :=
    funext fun x ↦ add_comm x _
  have h2 : (fun y : UnitAddCircle ↦ y + (β : UnitAddCircle)) = ((β : UnitAddCircle) + ·) :=
    funext fun y ↦ add_comm y _
  rw [h1, h2]
  exact isFurstenbergDisjoint_add_left_iff α β

/-- **Three-way equivalence for Furstenberg disjointness of right circle rotations.** -/
theorem isFurstenbergDisjoint_add_right_tfae (α β : ℝ) :
    List.TFAE
      [ IsFurstenbergDisjoint (· + (α : UnitAddCircle)) (· + (β : UnitAddCircle))
          haarAddCircle haarAddCircle,
        ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ∀ k : ℤ, (m : ℝ) * α + (n : ℝ) * β ≠ (k : ℝ),
        ((Irrational α ∧ ¬ Irrational β) ∨ (¬ Irrational α ∧ Irrational β)) ∨
          (Irrational α ∧ Irrational β ∧ LinearIndependent ℚ ![1, α, β]) ] := by
  have h1 : (fun x : UnitAddCircle ↦ x + (α : UnitAddCircle)) = ((α : UnitAddCircle) + ·) :=
    funext fun x ↦ add_comm x _
  have h2 : (fun y : UnitAddCircle ↦ y + (β : UnitAddCircle)) = ((β : UnitAddCircle) + ·) :=
    funext fun y ↦ add_comm y _
  rw [h1, h2]
  exact isFurstenbergDisjoint_add_left_tfae α β

/-! ### Positive and negative witnesses on `UnitAddCircle` -/

/-- **Positive Furstenberg disjointness witness on `UnitAddCircle`.** Rotation by `√2` and the
identity rotation are Furstenberg disjoint on `(UnitAddCircle, haarAddCircle)`. -/
theorem isFurstenbergDisjoint_add_left_sqrt_two_zero :
    IsFurstenbergDisjoint (((Real.sqrt 2 : ℝ) : UnitAddCircle) + ·)
      (((0 : ℝ) : UnitAddCircle) + ·) haarAddCircle haarAddCircle := by
  rw [isFurstenbergDisjoint_add_left_iff]
  exact Or.inl (Or.inl ⟨irrational_sqrt_two, not_irrational_zero⟩)

/-- **Negative Furstenberg disjointness witness on `UnitAddCircle`.** No circle rotation is
Furstenberg disjoint from itself. -/
theorem not_isFurstenbergDisjoint_add_left_self (α : ℝ) :
    ¬ IsFurstenbergDisjoint ((α : UnitAddCircle) + ·) ((α : UnitAddCircle) + ·)
      haarAddCircle haarAddCircle := by
  rw [isFurstenbergDisjoint_add_left_iff_no_resonance]
  push Not
  exact ⟨1, -1, one_ne_zero, by norm_num, 0, by norm_num⟩

end CircleRotations

end AddCircle

end
