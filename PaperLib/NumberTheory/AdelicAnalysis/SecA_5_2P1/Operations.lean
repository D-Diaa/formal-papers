/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Group.OpenSubgroup

/-!
# Structural Operations on $D$-Sequences, $D'$-Sequences, and $D''$-Sequences

This module establishes the functorial and structural permanence properties of $D$-, $D'$-, and
$D''$-sequences (and their open, symmetric, and Borel refinements) under:

1. **Continuous group isomorphisms** (`ContinuousMulEquiv` / `ContinuousAddEquiv`), both for the
   pushed-forward measure `μ.map e` and for any Haar measure on the target group.
2. **Binary direct products** $G_1 \times G_2$ equipped with the product measure
   $\mu_1 \times \mu_2$ (hence any Haar measure on $G_1 \times G_2$).
3. **Finite direct products** $\prod_{i \in \iota} G_i$ (`[Fintype ι]`) equipped with the product
   measure `Measure.pi μ`.
4. **Open subgroups** $H \le G$ equipped with the restricted measure
   $\mu.\mathrm{comap}\,(\uparrow)$: forward pushforward of sequences from $H$ to $G$, backward
   restriction of sequences from $G$ (contained in $H$) to $H$, and the existence equivalence
   between $G$ and $H$ for $D'$- and $D''$-sequences.

All declarations are provided in both multiplicative and additive forms via `@[to_additive]`.

## Main declarations

- `MeasureTheory.IsDSequence.map_continuousMulEquiv`,
  `MeasureTheory.IsDPrimeSequence.map_continuousMulEquiv`,
  `MeasureTheory.IsDDoublePrimeSequence.map_continuousMulEquiv`: transport along a
  `ContinuousMulEquiv`.
- `MeasureTheory.exists_open_symmetric_isDPrimeSequence_congr`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_congr`: existence transfer along
  continuous group isomorphisms for arbitrary Haar measures.
- `MeasureTheory.IsDSequence.prod`, `MeasureTheory.IsDPrimeSequence.prod`,
  `MeasureTheory.IsDDoublePrimeSequence.prod`: binary direct products.
- `MeasureTheory.IsDSequence.pi`, `MeasureTheory.IsDPrimeSequence.pi`,
  `MeasureTheory.IsDDoublePrimeSequence.pi`: finite direct products.
- `MeasureTheory.IsDSequence.of_openSubgroup`, `MeasureTheory.IsDPrimeSequence.of_openSubgroup`,
  `MeasureTheory.IsDDoublePrimeSequence.of_openSubgroup`: pushing sequences from an open subgroup
  $H$ into the ambient group $G$.
- `MeasureTheory.IsDSequence.to_openSubgroup`, `MeasureTheory.IsDPrimeSequence.to_openSubgroup`,
  `MeasureTheory.IsDDoublePrimeSequence.to_openSubgroup`: restricting sequences contained in $H$ to
  the open subgroup $H$.
- `MeasureTheory.exists_open_symmetric_isDPrimeSequence_openSubgroup_iff`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_openSubgroup_iff`: existence of an
  open symmetric $D'$- or $D''$-sequence is a local property invariant under passing to an open
  subgroup.

## References

- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis II*, Springer, 1970, Chapter XI, §44.50.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Transport along continuous group isomorphisms -/

section ContinuousMulEquivTransfer

@[to_additive]
private lemma image_mul_inv_continuousMulEquiv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (e : G ≃ₜ* H) (s : Set G) :
    (e '' s) * (e '' s)⁻¹ = e '' (s * s⁻¹) := by
  ext y
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b', hb', rfl⟩
    obtain ⟨b, hb, hbe⟩ := hb'
    have hb_eq : b' = (e b)⁻¹ := by
      have h1 : (b')⁻¹ = e b := hbe.symm
      rw [← inv_inv b', h1]
    refine ⟨a * b⁻¹, ⟨a, ha, b⁻¹, Set.inv_mem_inv.mpr hb, rfl⟩, ?_⟩
    rw [map_mul, map_inv, hb_eq]
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨e a, ⟨a, ha, rfl⟩, e b, ?_, (map_mul e a b).symm⟩
    exact ⟨b⁻¹, hb, by rw [map_inv]⟩

@[to_additive]
private lemma image_inv_continuousMulEquiv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (e : G ≃ₜ* H) (s : Set G) :
    (e '' s)⁻¹ = e '' s⁻¹ := by
  ext y
  simp only [Set.mem_inv, Set.mem_image]
  constructor
  · rintro ⟨a, ha, hae⟩
    refine ⟨a⁻¹, Set.inv_mem_inv.mpr ha, ?_⟩
    rw [map_inv, hae, inv_inv]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, ha, by rw [map_inv]⟩

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]

@[to_additive]
private lemma map_continuousMulEquiv_apply (e : G ≃ₜ* H) (μ : Measure G) (s : Set G) :
    (μ.map e) (e '' s) = μ s := by
  have h : (μ.map e.toHomeomorph.toMeasurableEquiv) (e '' s) =
      μ (e.toHomeomorph.toMeasurableEquiv ⁻¹' (e '' s)) :=
    e.toHomeomorph.toMeasurableEquiv.map_apply (e '' s)
  have hcoe : (⇑e.toHomeomorph.toMeasurableEquiv : G → H) = ⇑e := rfl
  rw [hcoe] at h
  rw [h, Set.preimage_image_eq _ e.injective]

@[to_additive]
private lemma nullMeasurableSet_image_continuousMulEquiv (e : G ≃ₜ* H) {μ : Measure G} {s : Set G}
    (hs : NullMeasurableSet s μ) : NullMeasurableSet (e '' s) (μ.map e) := by
  obtain ⟨t, ht, hst⟩ := hs
  refine ⟨e '' t, e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr ht, ?_⟩
  rw [ae_eq_set] at hst ⊢
  have h1 : e '' s \ e '' t = e '' (s \ t) := (Set.image_sdiff e.injective s t).symm
  have h2 : e '' t \ e '' s = e '' (t \ s) := (Set.image_sdiff e.injective t s).symm
  rw [h1, h2, map_continuousMulEquiv_apply, map_continuousMulEquiv_apply]
  exact hst

/-- Pushing a $D$-sequence forward along a continuous group isomorphism `e : G ≃ₜ* H` yields a
$D$-sequence for `μ.map e`. -/
@[to_additive
/-- Pushing an additive $D$-sequence forward along a continuous additive group isomorphism
`e : G ≃ₜ+ H` yields an additive $D$-sequence for `μ.map e`. -/]
theorem IsDSequence.map_continuousMulEquiv {μ : Measure G} {U : ℕ → Set G} (hU : IsDSequence μ U)
    (e : G ≃ₜ* H) : IsDSequence (μ.map e) (fun k ↦ e '' U k) := by
  obtain ⟨C, hCpos, hC⟩ := hU.doubling
  refine ⟨fun k ↦ ⟨1, hU.one_mem k, map_one e⟩,
    fun k ↦ nullMeasurableSet_image_continuousMulEquiv e (hU.nullMeasurableSet k),
    fun k ↦ by rw [map_continuousMulEquiv_apply]; exact hU.measure_pos k,
    fun k ↦ by rw [map_continuousMulEquiv_apply]; exact hU.measure_lt_top k,
    fun _ _ h ↦ Set.image_mono (hU.antitone h),
    ⟨C, hCpos, fun k ↦ ?_⟩⟩
  rw [image_mul_inv_continuousMulEquiv, map_continuousMulEquiv_apply,
    map_continuousMulEquiv_apply]
  exact hC k

/-- Pushing a $D'$-sequence forward along a continuous group isomorphism `e : G ≃ₜ* H` yields a
$D'$-sequence for `μ.map e`. -/
@[to_additive
/-- Pushing an additive $D'$-sequence forward along a continuous additive group isomorphism
`e : G ≃ₜ+ H` yields an additive $D'$-sequence for `μ.map e`. -/]
theorem IsDPrimeSequence.map_continuousMulEquiv {μ : Measure G} {U : ℕ → Set G}
    (hU : IsDPrimeSequence μ U) (e : G ≃ₜ* H) :
    IsDPrimeSequence (μ.map e) (fun k ↦ e '' U k) := by
  refine ⟨hU.isDSequence.map_continuousMulEquiv e, fun W hW ↦ ?_⟩
  have hpre : e ⁻¹' W ∈ 𝓝 (1 : G) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨k, hk⟩ := hU.exists_subset_nhds hpre
  exact ⟨k, Set.image_subset_iff.mpr hk⟩

/-- Pushing a $D''$-sequence forward along a continuous group isomorphism `e : G ≃ₜ* H` yields a
$D''$-sequence for `μ.map e`. -/
@[to_additive
/-- Pushing an additive $D''$-sequence forward along a continuous additive group isomorphism
`e : G ≃ₜ+ H` yields an additive $D''$-sequence for `μ.map e`. -/]
theorem IsDDoublePrimeSequence.map_continuousMulEquiv {μ : Measure G} {U V : ℕ → Set G}
    (hUV : IsDDoublePrimeSequence μ U V) (e : G ≃ₜ* H) :
    IsDDoublePrimeSequence (μ.map e) (fun k ↦ e '' U k) (fun k ↦ e '' V k) := by
  obtain ⟨C', hC'pos, hC'⟩ := hUV.ratio_bound
  refine ⟨hUV.isDPrimeSequence.map_continuousMulEquiv e,
    fun k ↦ nullMeasurableSet_image_continuousMulEquiv e (hUV.nullMeasurableSet_aux k),
    fun k ↦ by
      rw [image_mul_inv_continuousMulEquiv]
      exact Set.image_mono (hUV.mul_inv_subset k),
    ⟨C', hC'pos, fun k ↦ ?_⟩⟩
  rw [map_continuousMulEquiv_apply, map_continuousMulEquiv_apply]
  exact hC' k

/-- Existence of an open symmetric $D'$-sequence is invariant under continuous group isomorphisms
between second-countable locally compact groups equipped with arbitrary Haar measures. -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_of_continuousAddEquiv
/-- Existence of an open symmetric additive $D'$-sequence is invariant under continuous additive
group isomorphisms between second-countable locally compact groups equipped with arbitrary additive
Haar measures. -/]
theorem exists_open_symmetric_isDPrimeSequence_of_continuousMulEquiv
    [IsTopologicalGroup G]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (hG : ∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k) :
    ∃ W : ℕ → Set H, IsDPrimeSequence ν W ∧ (∀ k, IsOpen (W k)) ∧ ∀ k, (W k)⁻¹ = W k := by
  obtain ⟨U, hU, hopen, hsymm⟩ := hG
  have _ : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  refine ⟨fun k ↦ e '' U k, ?_,
    fun k ↦ e.toHomeomorph.isOpenMap _ (hopen k),
    fun k ↦ by rw [image_inv_continuousMulEquiv, hsymm k]⟩
  exact (isDPrimeSequence_iff_of_isHaarMeasure (μ.map e) ν).mpr (hU.map_continuousMulEquiv e)

/-- Equivalence of existence of open symmetric $D'$-sequences under a continuous group
isomorphism. -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_congr
/-- Equivalence of existence of open symmetric additive $D'$-sequences under a continuous additive
group isomorphism. -/]
theorem exists_open_symmetric_isDPrimeSequence_congr
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] :
    (∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k) ↔
      (∃ W : ℕ → Set H, IsDPrimeSequence ν W ∧ (∀ k, IsOpen (W k)) ∧ ∀ k, (W k)⁻¹ = W k) :=
  ⟨exists_open_symmetric_isDPrimeSequence_of_continuousMulEquiv e μ ν,
    exists_open_symmetric_isDPrimeSequence_of_continuousMulEquiv e.symm ν μ⟩

/-- Existence of an open symmetric $D''$-sequence is invariant under continuous group isomorphisms
between second-countable locally compact groups equipped with arbitrary Haar measures. -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_of_continuousAddEquiv
/-- Existence of an open symmetric additive $D''$-sequence is invariant under continuous additive
group isomorphisms between second-countable locally compact groups equipped with arbitrary additive
Haar measures. -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_of_continuousMulEquiv
    [IsTopologicalGroup G]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (hG : ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧ (∀ k, IsOpen (V k)) ∧ ∀ k, (V k)⁻¹ = V k) :
    ∃ U' V' : ℕ → Set H, IsDDoublePrimeSequence ν U' V' ∧
      (∀ k, IsOpen (U' k)) ∧ (∀ k, (U' k)⁻¹ = U' k) ∧
      (∀ k, IsOpen (V' k)) ∧ ∀ k, (V' k)⁻¹ = V' k := by
  obtain ⟨U, V, hUV, hoU, hsU, hoV, hsV⟩ := hG
  have _ : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  refine ⟨fun k ↦ e '' U k, fun k ↦ e '' V k, ?_,
    fun k ↦ e.toHomeomorph.isOpenMap _ (hoU k),
    fun k ↦ by rw [image_inv_continuousMulEquiv, hsU k],
    fun k ↦ e.toHomeomorph.isOpenMap _ (hoV k),
    fun k ↦ by rw [image_inv_continuousMulEquiv, hsV k]⟩
  exact (isDDoublePrimeSequence_iff_of_isHaarMeasure (μ.map e) ν).mpr
    (hUV.map_continuousMulEquiv e)

/-- Equivalence of existence of open symmetric $D''$-sequences under a continuous group
isomorphism. -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_congr
/-- Equivalence of existence of open symmetric additive $D''$-sequences under a continuous additive
group isomorphism. -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_congr
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] :
    (∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧ (∀ k, IsOpen (V k)) ∧ ∀ k, (V k)⁻¹ = V k) ↔
    (∃ U' V' : ℕ → Set H, IsDDoublePrimeSequence ν U' V' ∧
      (∀ k, IsOpen (U' k)) ∧ (∀ k, (U' k)⁻¹ = U' k) ∧
      (∀ k, IsOpen (V' k)) ∧ ∀ k, (V' k)⁻¹ = V' k) :=
  ⟨exists_open_symmetric_isDDoublePrimeSequence_of_continuousMulEquiv e μ ν,
    exists_open_symmetric_isDDoublePrimeSequence_of_continuousMulEquiv e.symm ν μ⟩

end ContinuousMulEquivTransfer

/-! ### Binary direct products -/

section BinaryProd

@[to_additive]
private lemma prod_mul_inv {G₁ G₂ : Type*} [Group G₁] [Group G₂] {s₁ : Set G₁} {s₂ : Set G₂} :
    (s₁ ×ˢ s₂) * (s₁ ×ˢ s₂)⁻¹ = (s₁ * s₁⁻¹) ×ˢ (s₂ * s₂⁻¹) := by
  ext ⟨x₁, x₂⟩
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_prod, Prod.exists, Prod.mk_mul_mk, Prod.inv_mk,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a₁, a₂, ⟨ha₁, ha₂⟩, b₁, b₂, ⟨hb₁, hb₂⟩, rfl, rfl⟩
    exact ⟨⟨a₁, ha₁, b₁, hb₁, rfl⟩, ⟨a₂, ha₂, b₂, hb₂, rfl⟩⟩
  · rintro ⟨⟨a₁, ha₁, b₁, hb₁, rfl⟩, ⟨a₂, ha₂, b₂, hb₂, rfl⟩⟩
    exact ⟨a₁, a₂, ⟨ha₁, ha₂⟩, b₁, b₂, ⟨hb₁, hb₂⟩, rfl, rfl⟩

@[to_additive]
private lemma prod_inv_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂] {s₁ : Set G₁} {s₂ : Set G₂} :
    (s₁ ×ˢ s₂)⁻¹ = s₁⁻¹ ×ˢ s₂⁻¹ := by
  ext ⟨x₁, x₂⟩
  simp

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] [MeasurableSpace G₁] [MeasurableSpace G₂]

/-- The Cartesian product of two $D$-sequences is a $D$-sequence for the product measure
`μ₁.prod μ₂`. -/
@[to_additive
/-- The Cartesian product of two additive $D$-sequences is an additive $D$-sequence for the product
measure `μ₁.prod μ₂`. -/]
theorem IsDSequence.prod {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SFinite μ₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂}
    (hU₁ : IsDSequence μ₁ U₁) (hU₂ : IsDSequence μ₂ U₂) :
    IsDSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := hU₁.doubling
  obtain ⟨C₂, hC₂pos, hC₂⟩ := hU₂.doubling
  rw [isDSequence_iff_le]
  refine ⟨fun k ↦ ⟨hU₁.one_mem k, hU₂.one_mem k⟩,
    fun k ↦ (hU₁.nullMeasurableSet k).prod (hU₂.nullMeasurableSet k),
    fun k ↦ by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hU₁.measure_ne_zero k) (hU₂.measure_ne_zero k),
    fun k ↦ by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (hU₁.measure_lt_top k) (hU₂.measure_lt_top k),
    fun _ _ h ↦ Set.prod_mono (hU₁.antitone h) (hU₂.antitone h),
    ⟨C₁ * C₂, mul_pos hC₁pos hC₂pos, fun k ↦ ?_⟩⟩
  rw [prod_mul_inv, Measure.prod_prod, Measure.prod_prod, ENNReal.coe_mul]
  calc
    μ₁ (U₁ k * (U₁ k)⁻¹) * μ₂ (U₂ k * (U₂ k)⁻¹)
      ≤ ((C₁ : ℝ≥0∞) * μ₁ (U₁ k)) * ((C₂ : ℝ≥0∞) * μ₂ (U₂ k)) :=
        mul_le_mul' (hC₁ k).le (hC₂ k).le
    _ = ((C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞)) * (μ₁ (U₁ k) * μ₂ (U₂ k)) := by ring

/-- The Cartesian product of two $D'$-sequences is a $D'$-sequence for `μ₁.prod μ₂`. -/
@[to_additive
/-- The Cartesian product of two additive $D'$-sequences is an additive $D'$-sequence for
`μ₁.prod μ₂`. -/]
theorem IsDPrimeSequence.prod [TopologicalSpace G₁] [TopologicalSpace G₂]
    {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SFinite μ₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂}
    (hU₁ : IsDPrimeSequence μ₁ U₁) (hU₂ : IsDPrimeSequence μ₂ U₂) :
    IsDPrimeSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) := by
  refine ⟨hU₁.isDSequence.prod hU₂.isDSequence, fun W hW ↦ ?_⟩
  rw [show (1 : G₁ × G₂) = (1, 1) from rfl, nhds_prod_eq, Filter.mem_prod_iff] at hW
  obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := hW
  obtain ⟨k₁, hk₁⟩ := hU₁.exists_subset_nhds hW₁
  obtain ⟨k₂, hk₂⟩ := hU₂.exists_subset_nhds hW₂
  refine ⟨max k₁ k₂, ?_⟩
  exact (Set.prod_mono ((hU₁.isDSequence.antitone (le_max_left k₁ k₂)).trans hk₁)
    ((hU₂.isDSequence.antitone (le_max_right k₁ k₂)).trans hk₂)).trans hsub

/-- The Cartesian product of two $D''$-sequences is a $D''$-sequence for `μ₁.prod μ₂`. -/
@[to_additive
/-- The Cartesian product of two additive $D''$-sequences is an additive $D''$-sequence for
`μ₁.prod μ₂`. -/]
theorem IsDDoublePrimeSequence.prod [TopologicalSpace G₁] [TopologicalSpace G₂]
    {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SFinite μ₂]
    {U₁ V₁ : ℕ → Set G₁} {U₂ V₂ : ℕ → Set G₂}
    (hUV₁ : IsDDoublePrimeSequence μ₁ U₁ V₁) (hUV₂ : IsDDoublePrimeSequence μ₂ U₂ V₂) :
    IsDDoublePrimeSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) (fun k ↦ V₁ k ×ˢ V₂ k) := by
  obtain ⟨C₁', hC₁'pos, hC₁'⟩ := hUV₁.ratio_bound
  obtain ⟨C₂', hC₂'pos, hC₂'⟩ := hUV₂.ratio_bound
  refine ⟨hUV₁.isDPrimeSequence.prod hUV₂.isDPrimeSequence,
    fun k ↦ (hUV₁.nullMeasurableSet_aux k).prod (hUV₂.nullMeasurableSet_aux k),
    fun k ↦ by
      rw [prod_mul_inv]
      exact Set.prod_mono (hUV₁.mul_inv_subset k) (hUV₂.mul_inv_subset k),
    ⟨C₁' * C₂', mul_pos hC₁'pos hC₂'pos, fun k ↦ ?_⟩⟩
  rw [Measure.prod_prod, Measure.prod_prod, ENNReal.coe_mul]
  calc
    μ₁ (U₁ k) * μ₂ (U₂ k)
      ≤ ((C₁' : ℝ≥0∞) * μ₁ (V₁ k)) * ((C₂' : ℝ≥0∞) * μ₂ (V₂ k)) :=
        mul_le_mul' (hC₁' k) (hC₂' k)
    _ = ((C₁' : ℝ≥0∞) * (C₂' : ℝ≥0∞)) * (μ₁ (V₁ k) * μ₂ (V₂ k)) := by ring

/-- Binary direct product of groups admitting open symmetric $D'$-sequences admits an open
symmetric $D'$-sequence for any Haar measure. -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_prod
/-- Binary direct product of additive groups admitting open symmetric additive $D'$-sequences admits
an open symmetric additive $D'$-sequence for any additive Haar measure. -/]
theorem exists_open_symmetric_isDPrimeSequence_prod
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [SecondCountableTopology G₁] [BorelSpace G₁]
    [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    [SecondCountableTopology G₂] [BorelSpace G₂]
    [BorelSpace (G₁ × G₂)]
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μ₂ : Measure G₂) [μ₂.IsHaarMeasure]
    (ν : Measure (G₁ × G₂)) [ν.IsHaarMeasure]
    (h₁ : ∃ U₁ : ℕ → Set G₁, IsDPrimeSequence μ₁ U₁ ∧ (∀ k, IsOpen (U₁ k)) ∧ ∀ k, (U₁ k)⁻¹ = U₁ k)
    (h₂ : ∃ U₂ : ℕ → Set G₂, IsDPrimeSequence μ₂ U₂ ∧ (∀ k, IsOpen (U₂ k)) ∧ ∀ k, (U₂ k)⁻¹ = U₂ k) :
    ∃ U : ℕ → Set (G₁ × G₂), IsDPrimeSequence ν U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  obtain ⟨U₁, hU₁, ho₁, hs₁⟩ := h₁
  obtain ⟨U₂, hU₂, ho₂, hs₂⟩ := h₂
  refine ⟨fun k ↦ U₁ k ×ˢ U₂ k,
    (isDPrimeSequence_iff_of_isHaarMeasure (μ₁.prod μ₂) ν).mpr (hU₁.prod hU₂),
    fun k ↦ (ho₁ k).prod (ho₂ k),
    fun k ↦ by rw [prod_inv_eq, hs₁ k, hs₂ k]⟩

/-- Binary direct product of groups admitting open symmetric $D''$-sequences admits an open
symmetric $D''$-sequence for any Haar measure. -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_prod
/-- Binary direct product of additive groups admitting open symmetric additive $D''$-sequences
admits an open symmetric additive $D''$-sequence for any additive Haar measure. -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_prod
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [SecondCountableTopology G₁] [BorelSpace G₁]
    [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    [SecondCountableTopology G₂] [BorelSpace G₂]
    [BorelSpace (G₁ × G₂)]
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μ₂ : Measure G₂) [μ₂.IsHaarMeasure]
    (ν : Measure (G₁ × G₂)) [ν.IsHaarMeasure]
    (h₁ : ∃ U₁ V₁ : ℕ → Set G₁, IsDDoublePrimeSequence μ₁ U₁ V₁ ∧
      (∀ k, IsOpen (U₁ k)) ∧ (∀ k, (U₁ k)⁻¹ = U₁ k) ∧
      (∀ k, IsOpen (V₁ k)) ∧ ∀ k, (V₁ k)⁻¹ = V₁ k)
    (h₂ : ∃ U₂ V₂ : ℕ → Set G₂, IsDDoublePrimeSequence μ₂ U₂ V₂ ∧
      (∀ k, IsOpen (U₂ k)) ∧ (∀ k, (U₂ k)⁻¹ = U₂ k) ∧
      (∀ k, IsOpen (V₂ k)) ∧ ∀ k, (V₂ k)⁻¹ = V₂ k) :
    ∃ U V : ℕ → Set (G₁ × G₂), IsDDoublePrimeSequence ν U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ ∀ k, (V k)⁻¹ = V k := by
  obtain ⟨U₁, V₁, hUV₁, hoU₁, hsU₁, hoV₁, hsV₁⟩ := h₁
  obtain ⟨U₂, V₂, hUV₂, hoU₂, hsU₂, hoV₂, hsV₂⟩ := h₂
  refine ⟨fun k ↦ U₁ k ×ˢ U₂ k, fun k ↦ V₁ k ×ˢ V₂ k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (μ₁.prod μ₂) ν).mpr (hUV₁.prod hUV₂),
    fun k ↦ (hoU₁ k).prod (hoU₂ k),
    fun k ↦ by rw [prod_inv_eq, hsU₁ k, hsU₂ k],
    fun k ↦ (hoV₁ k).prod (hoV₂ k),
    fun k ↦ by rw [prod_inv_eq, hsV₁ k, hsV₂ k]⟩

end BinaryProd

/-! ### Finite direct products -/

section FinitePi

@[to_additive]
private lemma pi_univ_mul_inv {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (s : ∀ i, Set (G i)) :
    (Set.univ.pi s) * (Set.univ.pi s)⁻¹ = Set.univ.pi (fun i ↦ s i * (s i)⁻¹) := by
  ext x
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_univ_pi]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ i
    exact ⟨a i, ha i, b i, hb i, rfl⟩
  · intro hx
    choose a ha b hb hab using hx
    exact ⟨a, ha, b, hb, funext hab⟩

@[to_additive]
private lemma pi_univ_inv {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (s : ∀ i, Set (G i)) :
    (Set.univ.pi s)⁻¹ = Set.univ.pi (fun i ↦ (s i)⁻¹) := by
  ext x
  simp

private lemma nullMeasurableSet_univ_pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, MeasurableSpace (G i)] {μ : ∀ i, Measure (G i)} [∀ i, SigmaFinite (μ i)]
    {s : ∀ i, Set (G i)} (hs : ∀ i, NullMeasurableSet (s i) (μ i)) :
    NullMeasurableSet (Set.univ.pi s) (Measure.pi μ) := by
  choose t ht hst using hs
  refine ⟨Set.univ.pi t, MeasurableSet.univ_pi ht, ?_⟩
  rw [ae_eq_set]
  have hsub : ∀ (a b : ∀ i, Set (G i)),
      Set.univ.pi a \ Set.univ.pi b ⊆ ⋃ i : ι, (fun x : ∀ j, G j ↦ x i) ⁻¹' (a i \ b i) := by
    intro a b x ⟨hxa, hxb⟩
    simp only [Set.mem_univ_pi, not_forall] at hxa hxb
    obtain ⟨i, hi⟩ := hxb
    exact Set.mem_iUnion.mpr ⟨i, hxa i, hi⟩
  have hnull_proj : ∀ i (u : Set (G i)), μ i u = 0 →
      Measure.pi μ ((fun x : ∀ j, G j ↦ x i) ⁻¹' u) = 0 := by
    intro i u hu
    classical
    let K : ℕ → ∀ j, Set (G j) := fun n j ↦ spanningSets (μ j) n
    have hcov : ((fun x : ∀ j, G j ↦ x i) ⁻¹' u) ⊆
        ⋃ n : ℕ, Set.univ.pi (Function.update (K n) i (K n i ∩ u)) := by
      intro x hx
      have hsp : ∀ j, ∃ n, x j ∈ spanningSets (μ j) n := fun j ↦
        Set.mem_iUnion.mp (by rw [iUnion_spanningSets]; trivial)
      choose n hn using hsp
      let N := Finset.univ.sup n
      refine Set.mem_iUnion.mpr ⟨N, fun j _ ↦ ?_⟩
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        exact ⟨monotone_spanningSets (μ j) (Finset.le_sup (Finset.mem_univ j)) (hn j), hx⟩
      · simp only [Function.update_of_ne hji]
        exact monotone_spanningSets (μ j) (Finset.le_sup (Finset.mem_univ j)) (hn j)
    refine measure_mono_null hcov (measure_iUnion_null fun n ↦ ?_)
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [Function.update_self]
    exact measure_mono_null Set.inter_subset_right hu
  refine ⟨measure_mono_null (hsub s t) (measure_iUnion_null fun i ↦
    hnull_proj i _ (ae_eq_set.mp (hst i)).1),
    measure_mono_null (hsub t s) (measure_iUnion_null fun i ↦
    hnull_proj i _ (ae_eq_set.mp (hst i)).2)⟩

private lemma coe_finset_prod_nnreal {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    ((∏ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) = ∏ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.coe_mul, ih]

variable {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
  [∀ i, MeasurableSpace (G i)]

/-- A finite product of $D$-sequences is a $D$-sequence for the product measure `Measure.pi μ`. -/
@[to_additive
/-- A finite product of additive $D$-sequences is an additive $D$-sequence for the product measure
`Measure.pi μ`. -/]
theorem IsDSequence.pi {μ : ∀ i, Measure (G i)} [∀ i, SigmaFinite (μ i)]
    {U : ∀ i, ℕ → Set (G i)} (hU : ∀ i, IsDSequence (μ i) (U i)) :
    IsDSequence (Measure.pi μ) (fun k ↦ Set.univ.pi fun i ↦ U i k) := by
  choose C hCpos hC using fun i ↦ (hU i).doubling
  rw [isDSequence_iff_le]
  refine ⟨fun k i _ ↦ (hU i).one_mem k,
    fun k ↦ nullMeasurableSet_univ_pi fun i ↦ (hU i).nullMeasurableSet k,
    fun k ↦ ?_, fun k ↦ ?_,
    fun _ _ h x hx i _ ↦ (hU i).antitone h (hx i trivial),
    ⟨∏ i : ι, C i, Finset.prod_pos fun i _ ↦ hCpos i, fun k ↦ ?_⟩⟩
  · rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ (hU i).measure_ne_zero k
  · rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun i _ ↦ (hU i).measure_lt_top k
  · rw [pi_univ_mul_inv, Measure.pi_pi, Measure.pi_pi, coe_finset_prod_nnreal,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ ↦ (hC i k).le

/-- A finite product of $D'$-sequences is a $D'$-sequence for `Measure.pi μ`. -/
@[to_additive
/-- A finite product of additive $D'$-sequences is an additive $D'$-sequence for `Measure.pi μ`. -/]
theorem IsDPrimeSequence.pi [∀ i, TopologicalSpace (G i)]
    {μ : ∀ i, Measure (G i)} [∀ i, SigmaFinite (μ i)]
    {U : ∀ i, ℕ → Set (G i)} (hU : ∀ i, IsDPrimeSequence (μ i) (U i)) :
    IsDPrimeSequence (Measure.pi μ) (fun k ↦ Set.univ.pi fun i ↦ U i k) := by
  refine ⟨IsDSequence.pi fun i ↦ (hU i).isDSequence, fun W hW ↦ ?_⟩
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨I, t, ht, hsub⟩ := hW
  choose k hk using fun i ↦ (hU i).exists_subset_nhds (ht i)
  let K := Finset.univ.sup k
  refine ⟨K, fun x hx ↦ hsub fun i _ ↦ ?_⟩
  exact ((hU i).isDSequence.antitone
    (Finset.le_sup (Finset.mem_univ i))).trans (hk i) (hx i trivial)

/-- A finite product of $D''$-sequences is a $D''$-sequence for `Measure.pi μ`. -/
@[to_additive
/-- A finite product of additive $D''$-sequences is an additive $D''$-sequence for
`Measure.pi μ`. -/]
theorem IsDDoublePrimeSequence.pi [∀ i, TopologicalSpace (G i)]
    {μ : ∀ i, Measure (G i)} [∀ i, SigmaFinite (μ i)]
    {U V : ∀ i, ℕ → Set (G i)} (hUV : ∀ i, IsDDoublePrimeSequence (μ i) (U i) (V i)) :
    IsDDoublePrimeSequence (Measure.pi μ)
      (fun k ↦ Set.univ.pi fun i ↦ U i k) (fun k ↦ Set.univ.pi fun i ↦ V i k) := by
  choose C' hC'pos hC' using fun i ↦ (hUV i).ratio_bound
  refine ⟨IsDPrimeSequence.pi fun i ↦ (hUV i).isDPrimeSequence,
    fun k ↦ nullMeasurableSet_univ_pi fun i ↦ (hUV i).nullMeasurableSet_aux k,
    fun k ↦ by
      rw [pi_univ_mul_inv]
      exact Set.pi_mono fun i _ ↦ (hUV i).mul_inv_subset k,
    ⟨∏ i : ι, C' i, Finset.prod_pos fun i _ ↦ hC'pos i, fun k ↦ ?_⟩⟩
  rw [Measure.pi_pi, Measure.pi_pi, coe_finset_prod_nnreal, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ ↦ hC' i k

end FinitePi

section FinitePiExists

/-- A finite product of second-countable locally compact groups admitting open symmetric
$D'$-sequences admits an open symmetric $D'$-sequence for any Haar measure. -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_pi
/-- A finite product of second-countable locally compact additive groups admitting open symmetric
additive $D'$-sequences admits an open symmetric additive $D'$-sequence for any additive Haar
measure. -/]
theorem exists_open_symmetric_isDPrimeSequence_pi
    {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, BorelSpace (G i)] [BorelSpace (∀ i, G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (ν : Measure (∀ i, G i)) [ν.IsHaarMeasure]
    (hG : ∀ i, ∃ U : ℕ → Set (G i),
      IsDPrimeSequence (μ i) U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k) :
    ∃ U : ℕ → Set (∀ i, G i), IsDPrimeSequence ν U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  let _ : Fintype ι := Fintype.ofFinite ι
  choose U hU ho hs using hG
  refine ⟨fun k ↦ Set.univ.pi fun i ↦ U i k,
    (isDPrimeSequence_iff_of_isHaarMeasure (Measure.pi μ) ν).mpr (IsDPrimeSequence.pi hU),
    fun k ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ ho i k,
    fun k ↦ by
      rw [pi_univ_inv]
      exact congrArg (Set.univ.pi) (funext fun i ↦ hs i k)⟩

/-- A finite product of second-countable locally compact groups admitting open symmetric
$D''$-sequences admits an open symmetric $D''$-sequence for any Haar measure. -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_pi
/-- A finite product of second-countable locally compact additive groups admitting open symmetric
additive $D''$-sequences admits an open symmetric additive $D''$-sequence for any additive Haar
measure. -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_pi
    {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, BorelSpace (G i)] [BorelSpace (∀ i, G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (ν : Measure (∀ i, G i)) [ν.IsHaarMeasure]
    (hG : ∀ i, ∃ U V : ℕ → Set (G i), IsDDoublePrimeSequence (μ i) U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ ∀ k, (V k)⁻¹ = V k) :
    ∃ U V : ℕ → Set (∀ i, G i), IsDDoublePrimeSequence ν U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ ∀ k, (V k)⁻¹ = V k := by
  let _ : Fintype ι := Fintype.ofFinite ι
  choose U V hUV hoU hsU hoV hsV using hG
  refine ⟨fun k ↦ Set.univ.pi fun i ↦ U i k, fun k ↦ Set.univ.pi fun i ↦ V i k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (Measure.pi μ) ν).mpr
      (IsDDoublePrimeSequence.pi hUV),
    fun k ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ hoU i k,
    fun k ↦ by
      rw [pi_univ_inv]
      exact congrArg (Set.univ.pi) (funext fun i ↦ hsU i k),
    fun k ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ hoV i k,
    fun k ↦ by
      rw [pi_univ_inv]
      exact congrArg (Set.univ.pi) (funext fun i ↦ hsV i k)⟩

end FinitePiExists

/-! ### Open subgroup transfer -/

section OpenSubgroupTransfer

@[to_additive]
private lemma openSubgroup_image_mul_inv {G : Type*} [Group G] [TopologicalSpace G]
    (H : OpenSubgroup G) (s : Set H) :
    (((↑) : H → G) '' s) * (((↑) : H → G) '' s)⁻¹ = ((↑) : H → G) '' (s * s⁻¹) := by
  ext y
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b', hb', rfl⟩
    obtain ⟨b, hb, hbe⟩ := hb'
    have hb_eq : b' = (b⁻¹ : H) := by
      rw [← inv_inv b', ← hbe]
      rfl
    refine ⟨a * b⁻¹, ⟨a, ha, b⁻¹, Set.inv_mem_inv.mpr hb, rfl⟩, ?_⟩
    rw [hb_eq]
    rfl
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨(a : G), ⟨a, ha, rfl⟩, (b : G), ⟨b⁻¹, hb, rfl⟩, rfl⟩

@[to_additive]
private lemma openSubgroup_image_inv {G : Type*} [Group G] [TopologicalSpace G]
    (H : OpenSubgroup G) (s : Set H) :
    (((↑) : H → G) '' s)⁻¹ = ((↑) : H → G) '' s⁻¹ := by
  ext y
  simp only [Set.mem_inv, Set.mem_image]
  constructor
  · rintro ⟨a, ha, hae⟩
    refine ⟨a⁻¹, Set.inv_mem_inv.mpr ha, ?_⟩
    change ((a : G)⁻¹) = y
    rw [hae, inv_inv]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, ha, rfl⟩

@[to_additive]
private lemma openSubgroup_preimage_mul_inv {G : Type*} [Group G] [TopologicalSpace G]
    (H : OpenSubgroup G) {s : Set G} (hs : s ⊆ (H : Set G)) :
    (((↑) : H → G) ⁻¹' s) * (((↑) : H → G) ⁻¹' s)⁻¹ = ((↑) : H → G) ⁻¹' (s * s⁻¹) := by
  ext x
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_preimage]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a : G), ha, (b : G), by simpa using hb, rfl⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    have hbH : b ∈ H := by
      have hb' : b⁻¹ ∈ H := hs (Set.mem_inv.mp hb)
      simpa using H.inv_mem hb'
    refine ⟨⟨a, hs ha⟩, ha, ⟨b, hbH⟩, by simpa using hb, Subtype.ext hab⟩

@[to_additive]
private lemma openSubgroup_image_preimage_eq {G : Type*} [Group G] [TopologicalSpace G]
    (H : OpenSubgroup G) {s : Set G} (hs : s ⊆ (H : Set G)) :
    ((↑) : H → G) '' (((↑) : H → G) ⁻¹' s) = s := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ ha, fun hy ↦ ⟨⟨y, hs hy⟩, hy, rfl⟩⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]

@[to_additive]
private lemma openSubgroup_comap_apply (H : OpenSubgroup G) (μ : Measure G) (s : Set H) :
    μ.comap ((↑) : H → G) s = μ (((↑) : H → G) '' s) := by
  have h1 : μ (((↑) : H → G) '' s) ≤ μ.comap ((↑) : H → G) s :=
    Measure.le_comap_apply ((↑) : H → G) μ Subtype.val_injective
      (fun t ht ↦ (H.measurableEmbedding_coe.measurableSet_image.mpr ht).nullMeasurableSet) s
  have h2 : μ.comap ((↑) : H → G) s ≤ μ (((↑) : H → G) '' s) := by
    let t := toMeasurable μ (((↑) : H → G) '' s)
    have ht : MeasurableSet t := measurableSet_toMeasurable μ _
    have hst : ((↑) : H → G) '' s ⊆ t := subset_toMeasurable μ _
    have ht_pre : MeasurableSet (((↑) : H → G) ⁻¹' t) := measurable_subtype_coe ht
    have hs_sub : s ⊆ ((↑) : H → G) ⁻¹' t := Set.image_subset_iff.mp hst
    calc
      μ.comap ((↑) : H → G) s ≤ μ.comap ((↑) : H → G) (((↑) : H → G) ⁻¹' t) :=
        measure_mono hs_sub
      _ = μ (((↑) : H → G) '' (((↑) : H → G) ⁻¹' t)) :=
        Measure.comap_apply ((↑) : H → G) Subtype.val_injective
          (fun u hu ↦ H.measurableEmbedding_coe.measurableSet_image.mpr hu) μ ht_pre
      _ ≤ μ t := measure_mono (Set.image_preimage_subset _ _)
      _ = μ (((↑) : H → G) '' s) := measure_toMeasurable _
  exact le_antisymm h2 h1

@[to_additive]
private lemma openSubgroup_nullMeasurableSet_image_iff (H : OpenSubgroup G) {μ : Measure G}
    {s : Set H} :
    NullMeasurableSet (((↑) : H → G) '' s) μ ↔ NullMeasurableSet s (μ.comap ((↑) : H → G)) := by
  constructor
  · rintro ⟨t, ht, hst⟩
    refine ⟨((↑) : H → G) ⁻¹' t, measurable_subtype_coe ht, ?_⟩
    rw [ae_eq_set] at hst ⊢
    rw [openSubgroup_comap_apply, openSubgroup_comap_apply]
    have h1 : ((↑) : H → G) '' (s \ ((↑) : H → G) ⁻¹' t) = ((↑) : H → G) '' s \ t := by
      ext y; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_preimage]
      constructor
      · rintro ⟨a, ⟨ha, hat⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hat⟩
      · rintro ⟨⟨a, ha, rfl⟩, hat⟩; exact ⟨a, ⟨ha, hat⟩, rfl⟩
    have h2 : ((↑) : H → G) '' (((↑) : H → G) ⁻¹' t \ s) ⊆ t \ ((↑) : H → G) '' s := by
      rintro _ ⟨a, ⟨hat, has⟩, rfl⟩
      refine ⟨hat, fun ⟨b, hb, hba⟩ ↦ has (Subtype.ext hba ▸ hb)⟩
    exact ⟨by rw [h1]; exact hst.1, measure_mono_null h2 hst.2⟩
  · rintro ⟨t, ht, hst⟩
    refine ⟨((↑) : H → G) '' t, H.measurableEmbedding_coe.measurableSet_image.mpr ht, ?_⟩
    rw [ae_eq_set] at hst ⊢
    rw [← Set.image_sdiff Subtype.val_injective, ← Set.image_sdiff Subtype.val_injective,
      ← openSubgroup_comap_apply, ← openSubgroup_comap_apply]
    exact hst

/-- Pushing a $D$-sequence on an open subgroup $H \le G$ forward along `(↑) : H → G` yields a
$D$-sequence on $G$. -/
@[to_additive
/-- Pushing an additive $D$-sequence on an open additive subgroup $H \le G$ forward along
`(↑) : H → G` yields an additive $D$-sequence on $G$. -/]
theorem IsDSequence.of_openSubgroup (H : OpenSubgroup G) {μ : Measure G} {U : ℕ → Set H}
    (hU : IsDSequence (μ.comap ((↑) : H → G)) U) :
    IsDSequence μ (fun k ↦ ((↑) : H → G) '' U k) := by
  obtain ⟨C, hCpos, hC⟩ := hU.doubling
  refine ⟨fun k ↦ ⟨1, hU.one_mem k, rfl⟩,
    fun k ↦ (openSubgroup_nullMeasurableSet_image_iff H).mpr (hU.nullMeasurableSet k),
    fun k ↦ by rw [← openSubgroup_comap_apply]; exact hU.measure_pos k,
    fun k ↦ by rw [← openSubgroup_comap_apply]; exact hU.measure_lt_top k,
    fun _ _ h ↦ Set.image_mono (hU.antitone h),
    ⟨C, hCpos, fun k ↦ ?_⟩⟩
  rw [openSubgroup_image_mul_inv, ← openSubgroup_comap_apply, ← openSubgroup_comap_apply]
  exact hC k

/-- Pushing a $D'$-sequence on an open subgroup $H \le G$ forward along `(↑) : H → G` yields a
$D'$-sequence on $G$. -/
@[to_additive
/-- Pushing an additive $D'$-sequence on an open additive subgroup $H \le G$ forward along
`(↑) : H → G` yields an additive $D'$-sequence on $G$. -/]
theorem IsDPrimeSequence.of_openSubgroup (H : OpenSubgroup G) {μ : Measure G} {U : ℕ → Set H}
    (hU : IsDPrimeSequence (μ.comap ((↑) : H → G)) U) :
    IsDPrimeSequence μ (fun k ↦ ((↑) : H → G) '' U k) := by
  refine ⟨hU.isDSequence.of_openSubgroup H, fun W hW ↦ ?_⟩
  have hpre : ((↑) : H → G) ⁻¹' W ∈ 𝓝 (1 : H) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW
  obtain ⟨k, hk⟩ := hU.exists_subset_nhds hpre
  exact ⟨k, Set.image_subset_iff.mpr hk⟩

/-- Pushing a $D''$-sequence on an open subgroup $H \le G$ forward along `(↑) : H → G` yields a
$D''$-sequence on $G$. -/
@[to_additive
/-- Pushing an additive $D''$-sequence on an open additive subgroup $H \le G$ forward along
`(↑) : H → G` yields an additive $D''$-sequence on $G$. -/]
theorem IsDDoublePrimeSequence.of_openSubgroup (H : OpenSubgroup G) {μ : Measure G}
    {U V : ℕ → Set H} (hUV : IsDDoublePrimeSequence (μ.comap ((↑) : H → G)) U V) :
    IsDDoublePrimeSequence μ (fun k ↦ ((↑) : H → G) '' U k) (fun k ↦ ((↑) : H → G) '' V k) := by
  obtain ⟨C', hC'pos, hC'⟩ := hUV.ratio_bound
  refine ⟨hUV.isDPrimeSequence.of_openSubgroup H,
    fun k ↦ (openSubgroup_nullMeasurableSet_image_iff H).mpr (hUV.nullMeasurableSet_aux k),
    fun k ↦ by
      rw [openSubgroup_image_mul_inv]
      exact Set.image_mono (hUV.mul_inv_subset k),
    ⟨C', hC'pos, fun k ↦ ?_⟩⟩
  rw [← openSubgroup_comap_apply, ← openSubgroup_comap_apply]
  exact hC' k

/-- Restricting a $D$-sequence on $G$ whose members lie inside an open subgroup $H \le G$ yields a
$D$-sequence on $H$ for `μ.comap (↑)`. -/
@[to_additive
/-- Restricting an additive $D$-sequence on $G$ whose members lie inside an open additive subgroup
$H \le G$ yields an additive $D$-sequence on $H$ for `μ.comap (↑)`. -/]
theorem IsDSequence.to_openSubgroup (H : OpenSubgroup G) {μ : Measure G} {U : ℕ → Set G}
    (hU : IsDSequence μ U) (hsub : ∀ k, U k ⊆ (H : Set G)) :
    IsDSequence (μ.comap ((↑) : H → G)) (fun k ↦ ((↑) : H → G) ⁻¹' U k) := by
  obtain ⟨C, hCpos, hC⟩ := hU.doubling
  have himg : ∀ k, ((↑) : H → G) '' (((↑) : H → G) ⁻¹' U k) = U k := fun k ↦
    openSubgroup_image_preimage_eq H (hsub k)
  refine ⟨fun k ↦ hU.one_mem k,
    fun k ↦ (openSubgroup_nullMeasurableSet_image_iff H).mp
      (by rw [himg k]; exact hU.nullMeasurableSet k),
    fun k ↦ by rw [openSubgroup_comap_apply, himg k]; exact hU.measure_pos k,
    fun k ↦ by rw [openSubgroup_comap_apply, himg k]; exact hU.measure_lt_top k,
    fun _ _ h ↦ Set.preimage_mono (hU.antitone h),
    ⟨C, hCpos, fun k ↦ ?_⟩⟩
  rw [openSubgroup_preimage_mul_inv H (hsub k), openSubgroup_comap_apply, openSubgroup_comap_apply,
    himg k]
  have hsub_mul : U k * (U k)⁻¹ ⊆ (H : Set G) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact H.mul_mem (hsub k ha) (by simpa using H.inv_mem (hsub k (Set.mem_inv.mp hb)))
  rw [openSubgroup_image_preimage_eq H hsub_mul]
  exact hC k

/-- Restricting a $D'$-sequence on $G$ whose members lie inside an open subgroup $H \le G$ yields a
$D'$-sequence on $H$ for `μ.comap (↑)`. -/
@[to_additive
/-- Restricting an additive $D'$-sequence on $G$ whose members lie inside an open additive subgroup
$H \le G$ yields an additive $D'$-sequence on $H$ for `μ.comap (↑)`. -/]
theorem IsDPrimeSequence.to_openSubgroup (H : OpenSubgroup G) {μ : Measure G} {U : ℕ → Set G}
    (hU : IsDPrimeSequence μ U) (hsub : ∀ k, U k ⊆ (H : Set G)) :
    IsDPrimeSequence (μ.comap ((↑) : H → G)) (fun k ↦ ((↑) : H → G) ⁻¹' U k) := by
  refine ⟨hU.isDSequence.to_openSubgroup H hsub, fun W hW ↦ ?_⟩
  have hW_img : ((↑) : H → G) '' W ∈ 𝓝 (1 : G) :=
    H.isOpen.isOpenMap_subtype_val.image_mem_nhds hW
  obtain ⟨k, hk⟩ := hU.exists_subset_nhds hW_img
  refine ⟨k, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := hk hx
  exact Subtype.ext hyx ▸ hy

/-- Restricting a $D''$-sequence on $G$ whose sets lie inside an open subgroup $H \le G$ yields a
$D''$-sequence on $H$ for `μ.comap (↑)`. -/
@[to_additive
/-- Restricting an additive $D''$-sequence on $G$ whose sets lie inside an open additive subgroup
$H \le G$ yields an additive $D''$-sequence on $H$ for `μ.comap (↑)`. -/]
theorem IsDDoublePrimeSequence.to_openSubgroup (H : OpenSubgroup G) {μ : Measure G}
    {U V : ℕ → Set G} (hUV : IsDDoublePrimeSequence μ U V)
    (hsubU : ∀ k, U k ⊆ (H : Set G)) (hsubV : ∀ k, V k ⊆ (H : Set G)) :
    IsDDoublePrimeSequence (μ.comap ((↑) : H → G))
      (fun k ↦ ((↑) : H → G) ⁻¹' U k) (fun k ↦ ((↑) : H → G) ⁻¹' V k) := by
  obtain ⟨C', hC'pos, hC'⟩ := hUV.ratio_bound
  have himgU : ∀ k, ((↑) : H → G) '' (((↑) : H → G) ⁻¹' U k) = U k := fun k ↦
    openSubgroup_image_preimage_eq H (hsubU k)
  have himgV : ∀ k, ((↑) : H → G) '' (((↑) : H → G) ⁻¹' V k) = V k := fun k ↦
    openSubgroup_image_preimage_eq H (hsubV k)
  refine ⟨hUV.isDPrimeSequence.to_openSubgroup H hsubU,
    fun k ↦ (openSubgroup_nullMeasurableSet_image_iff H).mp
      (by rw [himgV k]; exact hUV.nullMeasurableSet_aux k),
    fun k ↦ by
      rw [openSubgroup_preimage_mul_inv H (hsubV k)]
      exact Set.preimage_mono (hUV.mul_inv_subset k),
    ⟨C', hC'pos, fun k ↦ ?_⟩⟩
  rw [openSubgroup_comap_apply, openSubgroup_comap_apply, himgU k, himgV k]
  exact hC' k

/-- Passing to an open subgroup $H \le G$ preserves and reflects existence of open symmetric
$D'$-sequences (for `μ` on $G$ and `μ.comap (↑)` on $H$). -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_openAddSubgroup_iff
/-- Passing to an open additive subgroup $H \le G$ preserves and reflects existence of open
symmetric additive $D'$-sequences (for `μ` on $G$ and `μ.comap (↑)` on $H$). -/]
theorem exists_open_symmetric_isDPrimeSequence_openSubgroup_iff (H : OpenSubgroup G)
    (μ : Measure G) :
    (∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k) ↔
    (∃ W : ℕ → Set H, IsDPrimeSequence (μ.comap ((↑) : H → G)) W ∧
      (∀ k, IsOpen (W k)) ∧ ∀ k, (W k)⁻¹ = W k) := by
  constructor
  · rintro ⟨U, hU, ho, hs⟩
    obtain ⟨k₀, hk₀⟩ := hU.exists_subset_nhds (H.isOpen.mem_nhds H.one_mem)
    have hshift : IsDPrimeSequence μ (fun k ↦ U (k + k₀)) := hU.shift k₀
    have hsub : ∀ k, U (k + k₀) ⊆ (H : Set G) := fun k ↦
      (hU.isDSequence.antitone (Nat.le_add_left k₀ k)).trans hk₀
    refine ⟨fun k ↦ ((↑) : H → G) ⁻¹' U (k + k₀), hshift.to_openSubgroup H hsub,
      fun k ↦ (ho (k + k₀)).preimage continuous_subtype_val, fun k ↦ ?_⟩
    ext x
    simp only [Set.mem_inv, Set.mem_preimage]
    simpa [Set.mem_inv] using congrArg (fun s : Set G ↦ (x : G) ∈ s) (hs (k + k₀))
  · rintro ⟨W, hW, ho, hs⟩
    refine ⟨fun k ↦ ((↑) : H → G) '' W k, hW.of_openSubgroup H,
      fun k ↦ H.isOpen.isOpenMap_subtype_val _ (ho k),
      fun k ↦ by rw [openSubgroup_image_inv, hs k]⟩

/-- Passing to an open subgroup $H \le G$ preserves and reflects existence of open symmetric
$D''$-sequences whose auxiliary sets contain the identity (for `μ` on $G$ and `μ.comap (↑)` on
$H$). -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_openAddSubgroup_iff
/-- Passing to an open additive subgroup $H \le G$ preserves and reflects existence of open
symmetric additive $D''$-sequences whose auxiliary sets contain $0$ (for `μ` on $G$ and
`μ.comap (↑)` on $H$). -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_openSubgroup_iff (H : OpenSubgroup G)
    (μ : Measure G) :
    (∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k) ↔
    (∃ U' V' : ℕ → Set H, IsDDoublePrimeSequence (μ.comap ((↑) : H → G)) U' V' ∧
      (∀ k, IsOpen (U' k)) ∧ (∀ k, (U' k)⁻¹ = U' k) ∧
      (∀ k, IsOpen (V' k)) ∧ (∀ k, (V' k)⁻¹ = V' k) ∧ ∀ k, (1 : H) ∈ V' k) := by
  constructor
  · rintro ⟨U, V, hUV, hoU, hsU, hoV, hsV, h1V⟩
    obtain ⟨k₀, hk₀⟩ := hUV.isDPrimeSequence.exists_subset_nhds (H.isOpen.mem_nhds H.one_mem)
    have hshift : IsDDoublePrimeSequence μ (fun k ↦ U (k + k₀)) (fun k ↦ V (k + k₀)) :=
      hUV.shift k₀
    have hsubU : ∀ k, U (k + k₀) ⊆ (H : Set G) := fun k ↦
      (hUV.isDPrimeSequence.isDSequence.antitone (Nat.le_add_left k₀ k)).trans hk₀
    have hsubV : ∀ k, V (k + k₀) ⊆ (H : Set G) := fun k x hx ↦
      hsubU k (hUV.mul_inv_subset (k + k₀)
        ⟨x, hx, 1, by simpa using h1V (k + k₀), by simp⟩)
    refine ⟨fun k ↦ ((↑) : H → G) ⁻¹' U (k + k₀), fun k ↦ ((↑) : H → G) ⁻¹' V (k + k₀),
      hshift.to_openSubgroup H hsubU hsubV,
      fun k ↦ (hoU (k + k₀)).preimage continuous_subtype_val,
      fun k ↦ by
        ext x
        simp only [Set.mem_inv, Set.mem_preimage]
        simpa [Set.mem_inv] using congrArg (fun s : Set G ↦ (x : G) ∈ s) (hsU (k + k₀)),
      fun k ↦ (hoV (k + k₀)).preimage continuous_subtype_val,
      fun k ↦ by
        ext x
        simp only [Set.mem_inv, Set.mem_preimage]
        simpa [Set.mem_inv] using congrArg (fun s : Set G ↦ (x : G) ∈ s) (hsV (k + k₀)),
      fun k ↦ h1V (k + k₀)⟩
  · rintro ⟨U', V', hUV', hoU', hsU', hoV', hsV', h1V'⟩
    refine ⟨fun k ↦ ((↑) : H → G) '' U' k, fun k ↦ ((↑) : H → G) '' V' k,
      hUV'.of_openSubgroup H,
      fun k ↦ H.isOpen.isOpenMap_subtype_val _ (hoU' k),
      fun k ↦ by rw [openSubgroup_image_inv, hsU' k],
      fun k ↦ H.isOpen.isOpenMap_subtype_val _ (hoV' k),
      fun k ↦ by rw [openSubgroup_image_inv, hsV' k],
      fun k ↦ ⟨1, h1V' k, rfl⟩⟩

end OpenSubgroupTransfer

end MeasureTheory
