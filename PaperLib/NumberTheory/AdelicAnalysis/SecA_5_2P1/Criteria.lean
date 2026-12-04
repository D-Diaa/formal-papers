/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Archimedean
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.DiscreteQuotient
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.LocallyProfinite
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.ZMod

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# Structural Criteria and Obstructions for $D$-, $D'$-, and $D''$-Sequences

This module establishes general structural properties, existence criteria, and first-countability
obstructions for $D$-, $D'$-, and $D''$-sequences on locally compact topological groups, following
Hewitt–Ross (*Abstract Harmonic Analysis II*, §44.50) and Edwards–Hewitt (1965):

1. **General properties of $D'$- and $D''$-sequences**:
   - Eventual containment of $U_k U_k^{-1}$ inside any prescribed identity neighborhood;
   - Eventual precompactness (`IsCompact (closure (U k))`) in a locally compact Hausdorff space;
   - Trivial intersection $\bigcap_k U_k = \{1\}$ in a $T_1$ group;
   - Measure convergence $\mu(U_k) \to \mu(\{1\})$, and $\mu(U_k) \to 0$ for any Haar measure on a
     non-discrete locally compact Hausdorff group;
   - Any antitone auxiliary family $\{V_k\}$ containing $1$ in a $D''$-sequence $(U, V)$ is itself
     a $D'$-sequence.
2. **Constant compact open subgroup characterization**:
   - A compact open subgroup $K \le G$ yields a constant open symmetric $D$-sequence; it is a
     $D'$-sequence if and only if $K = \bot$ (equivalently, $G$ is discrete).
3. **First-countability obstruction and sharp negative witness**:
   - A topological group that is not first countable admits no open $D'$-sequence for any measure;
   - Any uncountable product `ι → ZMod 2` (in particular, `ℝ → ZMod 2`) is a compact totally
     disconnected abelian group that is not first countable, hence admits no open additive
     $D'$-sequence for any measure.
4. **General structural existence criteria**:
   - **Local Euclidean-by-locally-profinite groups**: any group containing an open subgroup
     continuously isomorphic to `Multiplicative E × L` (or `E × L` additively), where `E` is a
     finite-dimensional real normed space and `L` is second-countable locally profinite, admits
     open symmetric $D'$- and $D''$-sequences;
   - **Discrete normal quotients of `Multiplicative E × L`** (and `E × L`): if `L` is
     second-countable locally profinite with a bi-invariant Haar measure and `Γ` is discrete
     normal, then `(Multiplicative E × L) ⧸ Γ` admits open symmetric $D'$- and $D''$-sequences;
   - **Split extensions and modulated abelian groups**: a continuous homomorphism `φ : G →ₜ* H`
     with a continuous homomorphic section `σ : H →ₜ* G` on a commutative topological group splits
     `G ≃ₜ* φ.toMonoidHom.ker × H`, transferring open symmetric $D'$- and $D''$-sequences from
     `φ.toMonoidHom.ker` and `H` (in particular for modulated groups `norm : G →ₜ* ℝ≥0ˣ`);
   - **Direct products of Euclidean, torus, discrete, and locally profinite groups**, including
     all elementary locally compact abelian groups
     `(Fin m → ℝ) × (Fin k → AddCircle 1) × (Fin n → ℤ) × F` and their multiplicative counterparts.

## Main declarations

- `MeasureTheory.IsDPrimeSequence.eventually_mul_inv_subset`
  (`MeasureTheory.IsAddDPrimeSequence.eventually_add_neg_subset`)
- `MeasureTheory.IsDPrimeSequence.eventually_isCompact_closure`
  (`MeasureTheory.IsAddDPrimeSequence.eventually_isCompact_closure`)
- `MeasureTheory.IsDPrimeSequence.iInter_eq_singleton_one`
  (`MeasureTheory.IsAddDPrimeSequence.iInter_eq_singleton_zero`)
- `MeasureTheory.IsDPrimeSequence.tendsto_measure_singleton_one`
  (`MeasureTheory.IsAddDPrimeSequence.tendsto_measure_singleton_zero`)
- `MeasureTheory.measure_singleton_one_eq_zero_of_not_discrete`
  (`MeasureTheory.measure_singleton_zero_eq_zero_of_not_discrete`)
- `MeasureTheory.IsDPrimeSequence.tendsto_measure_zero_of_not_discrete`
  (`MeasureTheory.IsAddDPrimeSequence.tendsto_measure_zero_of_not_discrete`)
- `MeasureTheory.IsDDoublePrimeSequence.isDPrimeSequence_aux`
  (`MeasureTheory.IsAddDDoublePrimeSequence.isDPrimeSequence_aux`)
- `MeasureTheory.isDSequence_const_compact_openSubgroup`,
  `MeasureTheory.isDPrimeSequence_const_compact_openSubgroup_iff`
  (and additive counterparts)
- `MeasureTheory.not_exists_open_isDPrimeSequence_of_not_firstCountable`,
  `MeasureTheory.not_firstCountableTopology_pi_zmod_two`,
  `MeasureTheory.not_exists_open_isAddDPrimeSequence_pi_zmod_two`,
  `MeasureTheory.not_exists_open_isAddDPrimeSequence_real_to_zmod_two`
- `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_of_openSubgroup_equiv_prod`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_of_openSubgroup_equiv_prod`
  (and additive counterparts)
- `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_quotient_euclid_profinite`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_quotient_euclid_profinite`
  (and additive counterparts)
- `MeasureTheory.splitExtensionContinuousMulEquiv`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_of_splitExtension`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_of_splitExtension`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_modulated`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_modulated`
- `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_euclid_torus_disc_prof`,
  `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_euclid_torus_disc_prof`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_nnreal_circle_disc_prof`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_nnreal_circle_disc_prof`,
  `MeasureTheory.exists_open_symmetric_isAddDDoublePrimeSequence_elementaryLCA`,
  `MeasureTheory.exists_open_symmetric_isAddDPrimeSequence_elementaryLCA`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_elementaryLCA`,
  `MeasureTheory.exists_open_symmetric_isDPrimeSequence_elementaryLCA`

## References

- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis II*, Springer, 1970, Chapter XI, §44.50.
- R. E. Edwards and E. Hewitt, *Pointwise limits for sequences of convolution operators*,
  Acta Math. **113** (1965), 181–218.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Private helpers -/

section Helpers

private lemma isHaarMeasure_map_ofAdd_aux {G : Type*} [AddGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] :
    (μ.map Multiplicative.ofAdd).IsHaarMeasure := by
  have hEq : μ.map Multiplicative.ofAdd = (μ : Measure (Multiplicative G)) := by
    ext s hs
    have hm : Measurable (Multiplicative.ofAdd : G → Multiplicative G) := fun _ h ↦ h
    rw [Measure.map_apply hm hs]; rfl
  rw [hEq]; exact TauCeti.instIsHaarMeasureMultiplicative μ

private lemma exists_ddp_multiplicative_aux {G : Type*} [AddGroup G]
    [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    (hG : ∃ U V : ℕ → Set G, IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : G) ∈ V k) :
    ∃ U' V' : ℕ → Set (Multiplicative G),
      IsDDoublePrimeSequence (μ.map Multiplicative.ofAdd) U' V' ∧
      (∀ k, IsOpen (U' k)) ∧ (∀ k, (U' k)⁻¹ = U' k) ∧
      (∀ k, IsOpen (V' k)) ∧ (∀ k, (V' k)⁻¹ = V' k) ∧ ∀ k, (1 : Multiplicative G) ∈ V' k := by
  obtain ⟨U, V, hUV, hoU, hsU, hoV, hsV, h0V⟩ := hG
  refine ⟨fun k ↦ Multiplicative.toAdd ⁻¹' U k, fun k ↦ Multiplicative.toAdd ⁻¹' V k,
    isDDoublePrimeSequence_multiplicative_iff.mpr hUV, hoU, fun k ↦ ?_, hoV, fun k ↦ ?_, h0V⟩
  · ext x; simp only [Set.mem_inv, Set.mem_preimage]
    simpa [Set.mem_neg] using congrArg (fun s : Set G ↦ Multiplicative.toAdd x ∈ s) (hsU k)
  · ext x; simp only [Set.mem_inv, Set.mem_preimage]
    simpa [Set.mem_neg] using congrArg (fun s : Set G ↦ Multiplicative.toAdd x ∈ s) (hsV k)

@[to_additive exists_addDDP_of_continuousAddEquiv_aux]
private lemma exists_ddp_of_continuousMulEquiv_aux
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (hG : ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k) :
    ∃ U' V' : ℕ → Set H, IsDDoublePrimeSequence ν U' V' ∧
      (∀ k, IsOpen (U' k)) ∧ (∀ k, (U' k)⁻¹ = U' k) ∧
      (∀ k, IsOpen (V' k)) ∧ (∀ k, (V' k)⁻¹ = V' k) ∧ ∀ k, (1 : H) ∈ V' k := by
  obtain ⟨U, V, hUV, hoU, hsU, hoV, hsV, h1V⟩ := hG
  have _ : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have himg_inv : ∀ s : Set G, (e '' s)⁻¹ = e '' s⁻¹ := fun s ↦ by
    ext y; simp only [Set.mem_inv, Set.mem_image]
    exact ⟨fun ⟨a, ha, hae⟩ ↦ ⟨a⁻¹, Set.inv_mem_inv.mpr ha, by rw [map_inv, hae, inv_inv]⟩,
      fun ⟨a, ha, hae⟩ ↦ ⟨a⁻¹, ha, by rw [map_inv, hae]⟩⟩
  refine ⟨fun k ↦ e '' U k, fun k ↦ e '' V k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (μ.map e) ν).mpr (hUV.map_continuousMulEquiv e),
    fun k ↦ e.toHomeomorph.isOpenMap _ (hoU k), fun k ↦ by rw [himg_inv, hsU k],
    fun k ↦ e.toHomeomorph.isOpenMap _ (hoV k), fun k ↦ by rw [himg_inv, hsV k],
    fun k ↦ ⟨1, h1V k, map_one e⟩⟩

@[to_additive exists_addDDP_prod_aux]
private lemma exists_ddp_prod_aux
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [MeasurableSpace G₁] [MeasurableSpace G₂]
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁]
    [SecondCountableTopology G₁] [BorelSpace G₁]
    [TopologicalSpace G₂] [IsTopologicalGroup G₂] [LocallyCompactSpace G₂]
    [SecondCountableTopology G₂] [BorelSpace G₂] [BorelSpace (G₁ × G₂)]
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μ₂ : Measure G₂) [μ₂.IsHaarMeasure]
    (ν : Measure (G₁ × G₂)) [ν.IsHaarMeasure]
    (h₁ : ∃ U₁ V₁ : ℕ → Set G₁, IsDDoublePrimeSequence μ₁ U₁ V₁ ∧
      (∀ k, IsOpen (U₁ k)) ∧ (∀ k, (U₁ k)⁻¹ = U₁ k) ∧
      (∀ k, IsOpen (V₁ k)) ∧ (∀ k, (V₁ k)⁻¹ = V₁ k) ∧ ∀ k, (1 : G₁) ∈ V₁ k)
    (h₂ : ∃ U₂ V₂ : ℕ → Set G₂, IsDDoublePrimeSequence μ₂ U₂ V₂ ∧
      (∀ k, IsOpen (U₂ k)) ∧ (∀ k, (U₂ k)⁻¹ = U₂ k) ∧
      (∀ k, IsOpen (V₂ k)) ∧ (∀ k, (V₂ k)⁻¹ = V₂ k) ∧ ∀ k, (1 : G₂) ∈ V₂ k) :
    ∃ U V : ℕ → Set (G₁ × G₂), IsDDoublePrimeSequence ν U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G₁ × G₂) ∈ V k := by
  obtain ⟨U₁, V₁, hUV₁, hoU₁, hsU₁, hoV₁, hsV₁, h1V₁⟩ := h₁
  obtain ⟨U₂, V₂, hUV₂, hoU₂, hsU₂, hoV₂, hsV₂, h1V₂⟩ := h₂
  have hinv : ∀ (s₁ : Set G₁) (s₂ : Set G₂), (s₁ ×ˢ s₂)⁻¹ = s₁⁻¹ ×ˢ s₂⁻¹ := fun _ _ ↦ by
    ext ⟨_, _⟩; simp
  refine ⟨fun k ↦ U₁ k ×ˢ U₂ k, fun k ↦ V₁ k ×ˢ V₂ k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (μ₁.prod μ₂) ν).mpr (hUV₁.prod hUV₂),
    fun k ↦ (hoU₁ k).prod (hoU₂ k), fun k ↦ by rw [hinv, hsU₁ k, hsU₂ k],
    fun k ↦ (hoV₁ k).prod (hoV₂ k), fun k ↦ by rw [hinv, hsV₁ k, hsV₂ k],
    fun k ↦ ⟨h1V₁ k, h1V₂ k⟩⟩

@[to_additive exists_addDDP_pi_aux]
private lemma exists_ddp_pi_aux
    {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)] [∀ i, MeasurableSpace (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, BorelSpace (G i)] [BorelSpace (∀ i, G i)]
    (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure]
    (ν : Measure (∀ i, G i)) [ν.IsHaarMeasure]
    (hG : ∀ i, ∃ U V : ℕ → Set (G i), IsDDoublePrimeSequence (μ i) U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G i) ∈ V k) :
    ∃ U V : ℕ → Set (∀ i, G i), IsDDoublePrimeSequence ν U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : ∀ i, G i) ∈ V k := by
  let _ : Fintype ι := Fintype.ofFinite ι
  choose U V hUV hoU hsU hoV hsV h1V using hG
  have hpi_inv : ∀ s : ∀ i, Set (G i), (Set.univ.pi s)⁻¹ = Set.univ.pi (fun i ↦ (s i)⁻¹) := fun s ↦
    by ext x; simp
  refine ⟨fun k ↦ Set.univ.pi fun i ↦ U i k, fun k ↦ Set.univ.pi fun i ↦ V i k,
    (isDDoublePrimeSequence_iff_of_isHaarMeasure (Measure.pi μ) ν).mpr
      (IsDDoublePrimeSequence.pi hUV),
    fun k ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ hoU i k,
    fun k ↦ by rw [hpi_inv]; exact congrArg Set.univ.pi (funext fun i ↦ hsU i k),
    fun k ↦ isOpen_set_pi Set.finite_univ fun i _ ↦ hoV i k,
    fun k ↦ by rw [hpi_inv]; exact congrArg Set.univ.pi (funext fun i ↦ hsV i k),
    fun k i _ ↦ h1V i k⟩

@[to_additive exists_addDPrime_of_addDDP_aux]
private lemma exists_dPrime_of_ddp_aux {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G}
    (h : ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k) :
    ∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  obtain ⟨U, _, hUV, hoU, hsU, _, _, _⟩ := h
  exact ⟨U, hUV.isDPrimeSequence, hoU, hsU⟩

private lemma borelSpace_nnrealUnits_aux : BorelSpace ℝ≥0ˣ := by
  have hE : IsOpenEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0) := IsOpenUnits.isOpenEmbedding_unitsVal
  refine (⟨Units.val_injective, MeasurableSpace.le_map_comap, fun s ⟨t, ht, hts⟩ ↦ by
    rw [← hts, Set.image_preimage_eq_inter_range]
    exact ht.inter hE.isOpen_range.measurableSet⟩ : MeasurableEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0))
    |>.borelSpace hE.isInducing

private lemma secondCountable_nnrealUnits_aux : SecondCountableTopology ℝ≥0ˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

end Helpers

/-! ### 1. General properties of $D'$- and $D''$-sequences -/

section GeneralProperties

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure G} {U V : ℕ → Set G}

namespace IsDPrimeSequence

/-- For any $D'$-sequence $\{U_k\}$ in a topological group and any neighborhood $W$ of $1$,
$U_k U_k^{-1} \subseteq W$ holds for all sufficiently large $k$. -/
@[to_additive
/-- For any additive $D'$-sequence $\{U_k\}$ in an additive topological group and any neighborhood
$W$ of $0$, $U_k + (-U_k) \subseteq W$ holds for all sufficiently large $k$. -/]
theorem eventually_mul_inv_subset [IsTopologicalGroup G]
    (hU : IsDPrimeSequence μ U) {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∀ᶠ k in atTop, U k * (U k)⁻¹ ⊆ W := by
  have hcont : ContinuousAt (fun p : G × G ↦ p.1 * p.2⁻¹) (1, 1) :=
    (continuous_fst.mul continuous_snd.inv).continuousAt
  have hpre : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' W ∈ 𝓝 ((1 : G), (1 : G)) :=
    hcont.preimage_mem_nhds (by simpa using hW)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨A, hA, B, hB, hAB⟩ := hpre
  filter_upwards [hU.eventually_subset (Filter.inter_mem hA hB)] with k hk
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hb' : b⁻¹ ∈ U k := Set.mem_inv.mp hb
  have hmem : a * (b⁻¹)⁻¹ ∈ W := hAB (Set.mk_mem_prod (hk ha).1 (hk hb').2)
  simpa using hmem

/-- In a locally compact Hausdorff space, the closures of the tail terms of any $D'$-sequence are
eventually compact. -/
@[to_additive
/-- In a locally compact Hausdorff space, the closures of the tail terms of any additive
$D'$-sequence are eventually compact. -/]
theorem eventually_isCompact_closure [LocallyCompactSpace G] [T2Space G]
    (hU : IsDPrimeSequence μ U) : ∀ᶠ k in atTop, IsCompact (closure (U k)) := by
  obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds (1 : G)
  filter_upwards [hU.eventually_subset hKnhds] with k hk
  exact hKcomp.of_isClosed_subset isClosed_closure (closure_minimal hk hKcomp.isClosed)

/-- In a $T_1$ space, the intersection of all members of a $D'$-sequence is $\{1\}$. -/
@[to_additive
/-- In a $T_1$ space, the intersection of all members of an additive $D'$-sequence is $\{0\}$. -/]
theorem iInter_eq_singleton_one [T1Space G] (hU : IsDPrimeSequence μ U) :
    (⋂ k, U k) = {(1 : G)} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx k ↦ hx ▸ hU.isDSequence.one_mem k⟩
  by_contra hne
  have hnhds : ({x}ᶜ : Set G) ∈ 𝓝 (1 : G) := isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
  obtain ⟨k, hk⟩ := hU.exists_subset_nhds hnhds
  exact hk (hx k) rfl

/-- In a $T_1$ space, the measures $\mu(U_k)$ of any $D'$-sequence converge to $\mu(\{1\})$. -/
@[to_additive
/-- In a $T_1$ space, the measures $\mu(U_k)$ of any additive $D'$-sequence converge to
$\mu(\{0\})$. -/]
theorem tendsto_measure_singleton_one [T1Space G] (hU : IsDPrimeSequence μ U) :
    Tendsto (fun k ↦ μ (U k)) atTop (𝓝 (μ {(1 : G)})) := by
  rw [← hU.iInter_eq_singleton_one]
  exact tendsto_measure_iInter_atTop hU.isDSequence.nullMeasurableSet hU.isDSequence.antitone
    ⟨0, hU.isDSequence.measure_ne_top 0⟩

end IsDPrimeSequence

/-- If a locally compact Hausdorff topological group with a Haar measure is not discrete, then the
singleton $\{1\}$ has measure $0$. -/
@[to_additive
/-- If a locally compact Hausdorff additive topological group with an additive Haar measure is not
discrete, then the singleton $\{0\}$ has measure $0$. -/]
theorem measure_singleton_one_eq_zero_of_not_discrete [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hnd : ¬ DiscreteTopology G) :
    μ {(1 : G)} = 0 := by
  by_contra hne
  have hpos : 0 < μ {(1 : G)} := pos_iff_ne_zero.mpr hne
  obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hKfin : K.Finite := by
    by_contra hinf
    have hcard : ∀ n : ℕ, (n : ℝ≥0∞) * μ {(1 : G)} ≤ μ K := fun n ↦ by
      obtain ⟨s, hsK, hscard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq n
      have hsum : ∑ x ∈ s, μ {x} = μ (s : Set G) := by
        rw [← measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun _ _ ↦ isClosed_singleton.measurableSet)]
        congr 1; ext z; simp
      have hconst : ∀ x : G, μ {x} = μ {(1 : G)} := fun x ↦ by
        have hpre : (fun y : G ↦ x⁻¹ * y) ⁻¹' {(1 : G)} = {x} := by ext y; simp [eq_comm]
        rw [← hpre, measure_preimage_mul]
      calc (n : ℝ≥0∞) * μ {(1 : G)}
          = ∑ _x ∈ s, μ {(1 : G)} := by rw [Finset.sum_const, hscard, nsmul_eq_mul]
        _ = ∑ x ∈ s, μ {x} := Finset.sum_congr rfl fun x _ ↦ (hconst x).symm
        _ = μ (s : Set G) := hsum
        _ ≤ μ K := measure_mono hsK
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * μ {(1 : G)}) atTop (𝓝 ⊤) := by
      have h := ENNReal.Tendsto.mul_const (b := μ {(1 : G)}) ENNReal.tendsto_nat_nhds_top
        (Or.inl ENNReal.top_ne_zero)
      rwa [ENNReal.top_mul hpos.ne'] at h
    exact hKcomp.measure_lt_top.not_ge (le_of_tendsto' htend hcard)
  have h1open : IsOpen ({(1 : G)} : Set G) := by
    have hcl : IsClosed (K \ {(1 : G)}) := (hKfin.subset Set.sdiff_subset).isClosed
    have hnhds : ({(1 : G)} : Set G) ∈ 𝓝 (1 : G) := by
      refine Filter.mem_of_superset
        (Filter.inter_mem hKnhds (hcl.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)) ?_
      rintro x ⟨hxK, hxnot⟩
      by_contra hx1; exact hxnot ⟨hxK, hx1⟩
    rw [isOpen_iff_mem_nhds]; rintro _ rfl; exact hnhds
  apply hnd
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hpre : (fun y : G ↦ x⁻¹ * y) ⁻¹' {(1 : G)} = {x} := by ext y; simp [eq_comm]
  rw [← hpre]; exact h1open.preimage (continuous_const.mul continuous_id)

namespace IsDPrimeSequence

/-- For any $D'$-sequence $\{U_k\}$ for a Haar measure on a non-discrete locally compact Hausdorff
group, $\mu(U_k) \to 0$ as $k \to \infty$. -/
@[to_additive
/-- For any additive $D'$-sequence $\{U_k\}$ for an additive Haar measure on a non-discrete locally
compact Hausdorff additive group, $\mu(U_k) \to 0$ as $k \to \infty$. -/]
theorem tendsto_measure_zero_of_not_discrete [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure]
    (hnd : ¬ DiscreteTopology G) (hU : IsDPrimeSequence μ U) :
    Tendsto (fun k ↦ μ (U k)) atTop (𝓝 0) := by
  simpa [measure_singleton_one_eq_zero_of_not_discrete μ hnd] using
    hU.tendsto_measure_singleton_one

end IsDPrimeSequence

namespace IsDDoublePrimeSequence

/-- If `(U, V)` is a $D''$-sequence whose auxiliary sequence `V` is antitone and satisfies
`1 ∈ V k` for all `k`, then `V` is itself a $D'$-sequence. -/
@[to_additive
/-- If `(U, V)` is an additive $D''$-sequence whose auxiliary sequence `V` is antitone and
satisfies `0 ∈ V k` for all `k`, then `V` is itself an additive $D'$-sequence. -/]
theorem isDPrimeSequence_aux (hUV : IsDDoublePrimeSequence μ U V)
    (h1V : ∀ k, (1 : G) ∈ V k) (hantiV : Antitone V) :
    IsDPrimeSequence μ V := by
  obtain ⟨C', hC'pos, hC'⟩ := hUV.ratio_bound
  have hVsubU : ∀ k, V k ⊆ U k := fun k x hx ↦
    hUV.mul_inv_subset k ⟨x, hx, 1, by simpa using h1V k, by simp⟩
  refine ⟨isDSequence_iff_le.mpr ⟨h1V, hUV.nullMeasurableSet_aux, hUV.measure_aux_pos,
    fun k ↦ (measure_mono (hVsubU k)).trans_lt (hUV.isDPrimeSequence.isDSequence.measure_lt_top k),
    hantiV, ⟨C', hC'pos, fun k ↦ (measure_mono (hUV.mul_inv_subset k)).trans (hC' k)⟩⟩,
    fun W hW ↦ ?_⟩
  obtain ⟨k, hk⟩ := hUV.isDPrimeSequence.exists_subset_nhds hW
  exact ⟨k, (hVsubU k).trans hk⟩

end IsDDoublePrimeSequence

end GeneralProperties

/-! ### 2. Constant sequences of compact open subgroups -/

section ConstantOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]

/-- A compact open subgroup $K \le G$ defines a constant open symmetric $D$-sequence for every
Haar measure $\mu$. -/
@[to_additive
/-- A compact open additive subgroup $K \le G$ defines a constant open symmetric additive
$D$-sequence for every additive Haar measure $\mu$. -/]
theorem isDSequence_const_compact_openSubgroup {μ : Measure G} [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hcomp : IsCompact (K : Set G)) :
    IsDSequence μ (fun _ : ℕ ↦ (K : Set G)) :=
  isDSequence_of_compact_openSubgroup (K := fun _ : ℕ ↦ K) antitone_const (fun _ ↦ hcomp)

/-- In a $T_1$ topological group, the constant sequence given by a compact open subgroup $K \le G$
is a $D'$-sequence for a Haar measure $\mu$ if and only if $K = \bot$. -/
@[to_additive
/-- In a $T_1$ additive topological group, the constant sequence given by a compact open additive
subgroup $K \le G$ is an additive $D'$-sequence for an additive Haar measure $\mu$ if and only if
$K = \bot$. -/]
theorem isDPrimeSequence_const_compact_openSubgroup_iff [T1Space G] {μ : Measure G}
    [μ.IsHaarMeasure] (K : OpenSubgroup G) (hcomp : IsCompact (K : Set G)) :
    IsDPrimeSequence μ (fun _ : ℕ ↦ (K : Set G)) ↔ K.toSubgroup = ⊥ := by
  constructor
  · intro hK
    have hinter := hK.iInter_eq_singleton_one
    rw [Set.iInter_const] at hinter
    ext x; change x ∈ (K : Set G) ↔ x = 1; rw [hinter, Set.mem_singleton_iff]
  · intro hbot
    refine ⟨isDSequence_const_compact_openSubgroup K hcomp, fun V hV ↦ ⟨0, fun x hx ↦ ?_⟩⟩
    have hx1 : x = 1 := Subgroup.mem_bot.mp (hbot ▸ hx)
    exact hx1 ▸ mem_of_mem_nhds hV

end ConstantOpenSubgroup

/-! ### 3. First-countability obstruction and uncountable product counterexample -/

section FirstCountabilityObstruction

/-- A topological group that is not first countable admits no open $D'$-sequence for any
measure. -/
@[to_additive not_exists_open_isAddDPrimeSequence_of_not_firstCountable
/-- An additive topological group that is not first countable admits no open additive $D'$-sequence
for any measure. -/]
theorem not_exists_open_isDPrimeSequence_of_not_firstCountable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    (μ : Measure G) (h : ¬ FirstCountableTopology G) :
    ¬ ∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ ∀ k, IsOpen (U k) := by
  rintro ⟨U, hU, hopen⟩
  exact h (hU.firstCountableTopology_of_isOpen hopen)

/-- An uncountable product `ι → ZMod 2` with the product topology is not first countable. -/
theorem not_firstCountableTopology_pi_zmod_two (ι : Type*) [Uncountable ι] :
    ¬ FirstCountableTopology (ι → ZMod 2) := by
  intro hfc
  obtain ⟨B, hB⟩ := (𝓝 (0 : ι → ZMod 2)).exists_antitone_basis
  have hfin : ∀ n : ℕ, ∃ I : Finset ι, {f : ι → ZMod 2 | ∀ i ∈ I, f i = 0} ⊆ B n := fun n ↦ by
    have hmem : B n ∈ 𝓝 (0 : ι → ZMod 2) := hB.mem n
    rw [nhds_pi, Filter.mem_pi'] at hmem
    obtain ⟨I, t, ht, hsub⟩ := hmem
    refine ⟨I, fun f hf ↦ hsub fun i hi ↦ ?_⟩
    simpa [hf i hi] using mem_of_mem_nhds (ht i)
  choose I hI using hfin
  have hcount : (⋃ n : ℕ, (I n : Set ι)).Countable :=
    Set.countable_iUnion fun n ↦ (I n).countable_toSet
  have hne_univ : (⋃ n : ℕ, (I n : Set ι)) ≠ Set.univ := fun huniv ↦
    not_countable_iff.mpr (inferInstance : Uncountable ι) <|
      Set.countable_univ_iff.mp (huniv ▸ hcount)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, i₀ ∉ ⋃ n : ℕ, (I n : Set ι) := by
    by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_of_forall hall)
  have hW : {f : ι → ZMod 2 | f i₀ = 0} ∈ 𝓝 (0 : ι → ZMod 2) := by
    have hopen : IsOpen ((fun f : ι → ZMod 2 ↦ f i₀) ⁻¹' {(0 : ZMod 2)}) :=
      (isOpen_discrete _).preimage (continuous_apply i₀)
    exact hopen.mem_nhds rfl
  obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.mp hW
  classical
  let g : ι → ZMod 2 := fun i ↦ if i = i₀ then 1 else 0
  have hgI : ∀ i ∈ I n, g i = 0 := fun i hi ↦ by
    have hne : i ≠ i₀ := fun heq ↦ hi₀ (Set.mem_iUnion.mpr ⟨n, heq ▸ hi⟩)
    simp [g, hne]
  have hgW : g i₀ = 0 := hn (hI n hgI)
  have hg1 : g i₀ = 1 := by simp [g]
  rw [hg1] at hgW
  exact one_ne_zero hgW

/-- For any uncountable index type `ι` and any measure `μ` on the compact totally disconnected
abelian group `ι → ZMod 2`, there is no open additive $D'$-sequence. -/
theorem not_exists_open_isAddDPrimeSequence_pi_zmod_two (ι : Type*) [Uncountable ι]
    [MeasurableSpace (ι → ZMod 2)] (μ : Measure (ι → ZMod 2)) :
    ¬ ∃ U : ℕ → Set (ι → ZMod 2), IsAddDPrimeSequence μ U ∧ ∀ k, IsOpen (U k) :=
  not_exists_open_isAddDPrimeSequence_of_not_firstCountable μ
    (not_firstCountableTopology_pi_zmod_two ι)

/-- Concrete sharp negative witness: the compact totally disconnected abelian group `ℝ → ZMod 2`
admits no open additive $D'$-sequence for any measure `μ`. -/
theorem not_exists_open_isAddDPrimeSequence_real_to_zmod_two (μ : Measure (ℝ → ZMod 2)) :
    ¬ ∃ U : ℕ → Set (ℝ → ZMod 2), IsAddDPrimeSequence μ U ∧ ∀ k, IsOpen (U k) :=
  not_exists_open_isAddDPrimeSequence_pi_zmod_two ℝ μ

end FirstCountabilityObstruction

/-! ### 4. Local Euclidean-by-locally-profinite groups and discrete normal quotients -/

section LocalEuclideanLocallyProfinite

/-- If a topological group `G` contains an open subgroup `H` continuously isomorphic to
`Multiplicative E × L`, where `E` is a finite-dimensional real normed space and `L` is
second-countable locally profinite, then `G` admits an open symmetric $D''$-sequence (whose
auxiliary sets are open, symmetric, and contain `1`) for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_of_openSubgroup_equiv_prod
    {G E L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (H : OpenSubgroup G) (e : Multiplicative E × L ≃ₜ* H)
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k := by
  have _ : SecondCountableTopology (Multiplicative E) := (inferInstance : SecondCountableTopology E)
  have _ : LocallyCompactSpace (Multiplicative E) := (inferInstance : LocallyCompactSpace E)
  have _ : SecondCountableTopology H := e.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have _ : LocallyCompactSpace H := e.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let μE : Measure E := Measure.addHaar
  let μEM : Measure (Multiplicative E) := μE.map Multiplicative.ofAdd
  have _ : μEM.IsHaarMeasure := isHaarMeasure_map_ofAdd_aux μE
  let μL : Measure L := Measure.haar
  have hE := exists_ddp_multiplicative_aux μE
    (exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional μE)
  have hL := exists_open_symmetric_isDDoublePrimeSequence_of_totallyDisconnected μL
  let μH : Measure H := μ.comap ((↑) : H → G)
  exact (exists_open_symmetric_isDDoublePrimeSequence_openSubgroup_iff H μ).mpr <|
    exists_ddp_of_continuousMulEquiv_aux e (μEM.prod μL) μH
      (exists_ddp_prod_aux μEM μL (μEM.prod μL) hE hL)

/-- If a topological group `G` contains an open subgroup `H` continuously isomorphic to
`Multiplicative E × L` with `E` finite-dimensional over `ℝ` and `L` second-countable locally
profinite, then `G` admits an open symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_of_openSubgroup_equiv_prod
    {G E L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (H : OpenSubgroup G) (e : Multiplicative E × L ≃ₜ* H)
    (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_ddp_aux
    (exists_open_symmetric_isDDoublePrimeSequence_of_openSubgroup_equiv_prod H e μ)

/-- Additive version: if an additive topological group `G` contains an open additive subgroup `H`
continuously isomorphic to `E × L` with `E` finite-dimensional over `ℝ` and `L` second-countable
locally profinite, then `G` admits an open symmetric additive $D''$-sequence (whose auxiliary sets
are open, symmetric, and contain `0`) for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_of_openAddSubgroup_equiv_prod
    {G E L : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [AddGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (H : OpenAddSubgroup G) (e : E × L ≃ₜ+ H)
    (μ : Measure G) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set G, IsAddDDoublePrimeSequence μ U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : G) ∈ V k := by
  have _ : SecondCountableTopology H := e.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have _ : LocallyCompactSpace H := e.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let μE : Measure E := Measure.addHaar
  let μL : Measure L := Measure.addHaar
  have hE := exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional μE
  have hL := exists_open_symmetric_isAddDDoublePrimeSequence_of_totallyDisconnected μL
  let μH : Measure H := μ.comap ((↑) : H → G)
  exact (exists_open_symmetric_isAddDDoublePrimeSequence_openAddSubgroup_iff H μ).mpr <|
    exists_addDDP_of_continuousAddEquiv_aux e (μE.prod μL) μH
      (exists_addDDP_prod_aux μE μL (μE.prod μL) hE hL)

/-- Additive version: if `G` contains an open additive subgroup continuously isomorphic to `E × L`
with `E` finite-dimensional over `ℝ` and `L` second-countable locally profinite, then `G` admits
an open symmetric additive $D'$-sequence for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_of_openAddSubgroup_equiv_prod
    {G E L : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [AddGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (H : OpenAddSubgroup G) (e : E × L ≃ₜ+ H)
    (μ : Measure G) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set G, IsAddDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_addDPrime_of_addDDP_aux
    (exists_open_symmetric_isAddDDoublePrimeSequence_of_openAddSubgroup_equiv_prod H e μ)

/-- Any quotient `(Multiplicative E × L) ⧸ Γ` of a product of a finite-dimensional real normed
space `E` and a second-countable locally profinite group `L` carrying a bi-invariant Haar measure
by a discrete normal subgroup `Γ` admits an open symmetric $D''$-sequence (whose auxiliary sets
are open, symmetric, and contain `1`) for any Haar measure `ν`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_quotient_euclid_profinite
    {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (μL : Measure L) [μL.IsHaarMeasure] [μL.IsMulRightInvariant]
    (Γ : Subgroup (Multiplicative E × L)) [Γ.Normal] [DiscreteTopology Γ]
    [MeasurableSpace ((Multiplicative E × L) ⧸ Γ)] [BorelSpace ((Multiplicative E × L) ⧸ Γ)]
    (ν : Measure ((Multiplicative E × L) ⧸ Γ)) [ν.IsHaarMeasure] :
    ∃ U V : ℕ → Set ((Multiplicative E × L) ⧸ Γ), IsDDoublePrimeSequence ν U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧
      ∀ k, (1 : (Multiplicative E × L) ⧸ Γ) ∈ V k := by
  have _ : SecondCountableTopology (Multiplicative E) := (inferInstance : SecondCountableTopology E)
  have _ : LocallyCompactSpace (Multiplicative E) := (inferInstance : LocallyCompactSpace E)
  have _ : T2Space (Multiplicative E) := (inferInstance : T2Space E)
  let μE : Measure E := Measure.addHaar
  let μEM : Measure (Multiplicative E) := μE.map Multiplicative.ofAdd
  have _ : μEM.IsHaarMeasure := isHaarMeasure_map_ofAdd_aux μE
  have hE := exists_ddp_multiplicative_aux μE
    (exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional μE)
  have hL := exists_open_symmetric_isDDoublePrimeSequence_of_totallyDisconnected μL
  exact (exists_open_symmetric_isDDoublePrimeSequence_one_mem_quotientGroup_iff
    (μEM.prod μL) Γ ν).mp (exists_ddp_prod_aux μEM μL (μEM.prod μL) hE hL)

/-- Any quotient `(Multiplicative E × L) ⧸ Γ` as above admits an open symmetric $D'$-sequence for
any Haar measure `ν`. -/
theorem exists_open_symmetric_isDPrimeSequence_quotient_euclid_profinite
    {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (μL : Measure L) [μL.IsHaarMeasure] [μL.IsMulRightInvariant]
    (Γ : Subgroup (Multiplicative E × L)) [Γ.Normal] [DiscreteTopology Γ]
    [MeasurableSpace ((Multiplicative E × L) ⧸ Γ)] [BorelSpace ((Multiplicative E × L) ⧸ Γ)]
    (ν : Measure ((Multiplicative E × L) ⧸ Γ)) [ν.IsHaarMeasure] :
    ∃ U : ℕ → Set ((Multiplicative E × L) ⧸ Γ),
      IsDPrimeSequence ν U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k :=
  exists_dPrime_of_ddp_aux
    (exists_open_symmetric_isDDoublePrimeSequence_quotient_euclid_profinite μL Γ ν)

/-- Additive version: any quotient `(E × L) ⧸ Γ` of a finite-dimensional real normed space `E`
times a second-countable unimodular locally profinite additive group `L` by a discrete normal
subgroup `Γ` admits an open symmetric additive $D''$-sequence (whose auxiliary sets are open,
symmetric, and contain `0`) for any additive Haar measure `ν`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_quotient_euclid_profinite
    {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [AddGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (μL : Measure L) [μL.IsAddHaarMeasure] [μL.IsAddRightInvariant]
    (Γ : AddSubgroup (E × L)) [Γ.Normal] [DiscreteTopology Γ]
    [MeasurableSpace ((E × L) ⧸ Γ)] [BorelSpace ((E × L) ⧸ Γ)]
    (ν : Measure ((E × L) ⧸ Γ)) [ν.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set ((E × L) ⧸ Γ), IsAddDDoublePrimeSequence ν U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, -U k = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, -V k = V k) ∧ ∀ k, (0 : (E × L) ⧸ Γ) ∈ V k := by
  let μE : Measure E := Measure.addHaar
  have hE := exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional μE
  have hL := exists_open_symmetric_isAddDDoublePrimeSequence_of_totallyDisconnected μL
  exact (exists_open_symmetric_isAddDDoublePrimeSequence_zero_mem_quotientAddGroup_iff
    (μE.prod μL) Γ ν).mp (exists_addDDP_prod_aux μE μL (μE.prod μL) hE hL)

/-- Additive version: any quotient `(E × L) ⧸ Γ` as above admits an open symmetric additive
$D'$-sequence for any additive Haar measure `ν`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_quotient_euclid_profinite
    {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [AddGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (μL : Measure L) [μL.IsAddHaarMeasure] [μL.IsAddRightInvariant]
    (Γ : AddSubgroup (E × L)) [Γ.Normal] [DiscreteTopology Γ]
    [MeasurableSpace ((E × L) ⧸ Γ)] [BorelSpace ((E × L) ⧸ Γ)]
    (ν : Measure ((E × L) ⧸ Γ)) [ν.IsAddHaarMeasure] :
    ∃ U : ℕ → Set ((E × L) ⧸ Γ),
      IsAddDPrimeSequence ν U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, -U k = U k :=
  exists_addDPrime_of_addDDP_aux
    (exists_open_symmetric_isAddDDoublePrimeSequence_quotient_euclid_profinite μL Γ ν)

end LocalEuclideanLocallyProfinite

/-! ### 5. Split extensions and modulated locally compact abelian groups -/

section SplitExtensionAndModulated

/-- Given a continuous group homomorphism `φ : G →ₜ* H` between commutative topological groups
with a continuous homomorphic section `σ : H →ₜ* G` (`∀ h, φ (σ h) = h`), `G` splits as a
topological direct product `G ≃ₜ* φ.toMonoidHom.ker × H`. -/
@[to_additive
/-- Given a continuous additive group homomorphism `φ : G →ₜ+ H` between commutative additive
topological groups with a continuous homomorphic section `σ : H →ₜ+ G` (`∀ h, φ (σ h) = h`), `G`
splits as a topological direct product `G ≃ₜ+ φ.toAddMonoidHom.ker × H`. -/]
def splitExtensionContinuousMulEquiv {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : G →ₜ* H) (σ : H →ₜ* G) (hsec : ∀ h : H, φ (σ h) = h) :
    G ≃ₜ* φ.toMonoidHom.ker × H where
  toFun g := (⟨g * (σ (φ g))⁻¹, by
    change φ (g * (σ (φ g))⁻¹) = 1
    rw [map_mul, map_inv, hsec, mul_inv_cancel]⟩, φ g)
  invFun p := (p.1 : G) * σ p.2
  left_inv g := by
    change (g * (σ (φ g))⁻¹) * σ (φ g) = g
    rw [mul_assoc, inv_mul_cancel, mul_one]
  right_inv p := by
    have hker : φ (p.1 : G) = 1 := p.1.2
    have hφ : φ ((p.1 : G) * σ p.2) = p.2 := by rw [map_mul, hker, one_mul, hsec]
    refine Prod.ext (Subtype.ext ?_) hφ
    change ((p.1 : G) * σ p.2) * (σ (φ ((p.1 : G) * σ p.2)))⁻¹ = (p.1 : G)
    rw [hφ, mul_assoc, mul_inv_cancel, mul_one]
  map_mul' g₁ g₂ := by
    refine Prod.ext (Subtype.ext ?_) (map_mul φ g₁ g₂)
    change (g₁ * g₂) * (σ (φ (g₁ * g₂)))⁻¹ =
      (g₁ * (σ (φ g₁))⁻¹) * (g₂ * (σ (φ g₂))⁻¹)
    rw [map_mul φ, map_mul σ, mul_inv_rev]; ac_rfl
  continuous_toFun :=
    (continuous_id.mul (σ.continuous.comp φ.continuous).inv).subtype_mk _ |>.prodMk φ.continuous
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul (σ.continuous.comp continuous_snd)

/-- If a commutative second-countable locally compact group `G` admits a split continuous
homomorphism `φ : G →ₜ* H` with continuous section `σ : H →ₜ* G`, and both `φ.toMonoidHom.ker`
and `H` admit open symmetric $D''$-sequences (with auxiliary sets open, symmetric, and containing
`1`), then `G` admits one for any Haar measure `μG`. -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_of_splitExtension
/-- If a commutative second-countable locally compact additive group `G` admits a split continuous
homomorphism `φ : G →ₜ+ H` with continuous section `σ : H →ₜ+ G`, and both `φ.toAddMonoidHom.ker`
and `H` admit open symmetric additive $D''$-sequences (with auxiliary sets open, symmetric, and
containing `0`), then `G` admits one for any additive Haar measure `μG`. -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_of_splitExtension
    {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (φ : G →ₜ* H) (σ : H →ₜ* G) (hsec : ∀ h : H, φ (σ h) = h)
    (μK : Measure φ.toMonoidHom.ker) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] (μG : Measure G) [μG.IsHaarMeasure]
    (hK : ∃ U V : ℕ → Set φ.toMonoidHom.ker, IsDDoublePrimeSequence μK U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : φ.toMonoidHom.ker) ∈ V k)
    (hH : ∃ U V : ℕ → Set H, IsDDoublePrimeSequence μH U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : H) ∈ V k) :
    ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μG U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k := by
  have _ : LocallyCompactSpace φ.toMonoidHom.ker :=
    (isClosed_singleton.preimage φ.continuous).locallyCompactSpace
  have _ : SecondCountableTopology φ.toMonoidHom.ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := splitExtensionContinuousMulEquiv φ σ hsec
  exact exists_ddp_of_continuousMulEquiv_aux e.symm (μK.prod μH) μG <|
    exists_ddp_prod_aux μK μH (μK.prod μH) hK hH

/-- Split-extension transfer for open symmetric $D'$-sequences. -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_of_splitExtension
/-- Split-extension transfer for open symmetric additive $D'$-sequences. -/]
theorem exists_open_symmetric_isDPrimeSequence_of_splitExtension
    {G H : Type*} [CommGroup G] [CommGroup H]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (φ : G →ₜ* H) (σ : H →ₜ* G) (hsec : ∀ h : H, φ (σ h) = h)
    (μK : Measure φ.toMonoidHom.ker) [μK.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] (μG : Measure G) [μG.IsHaarMeasure]
    (hK : ∃ U : ℕ → Set φ.toMonoidHom.ker,
      IsDPrimeSequence μK U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k)
    (hH : ∃ U : ℕ → Set H, IsDPrimeSequence μH U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k) :
    ∃ U : ℕ → Set G, IsDPrimeSequence μG U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  have _ : LocallyCompactSpace φ.toMonoidHom.ker :=
    (isClosed_singleton.preimage φ.continuous).locallyCompactSpace
  have _ : SecondCountableTopology φ.toMonoidHom.ker :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let e := splitExtensionContinuousMulEquiv φ σ hsec
  exact exists_open_symmetric_isDPrimeSequence_of_continuousMulEquiv e.symm (μK.prod μH) μG <|
    exists_open_symmetric_isDPrimeSequence_prod μK μH (μK.prod μH) hK hH

/-- **Modulated LCA group criterion ($D''$-sequence)**: if a second-countable locally compact
abelian group `G` carries a continuous norm homomorphism `norm : G →ₜ* ℝ≥0ˣ` with a continuous
homomorphic section `τ : ℝ≥0ˣ →ₜ* G` (`∀ r, norm (τ r) = r`), and the norm-$1$ kernel
`norm.toMonoidHom.ker` admits an open symmetric $D''$-sequence (with auxiliary sets open,
symmetric, and containing `1`), then `G` admits one for any Haar measure `μG`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_modulated
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (norm : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G) (hsec : ∀ r : ℝ≥0ˣ, norm (τ r) = r)
    (μK : Measure norm.toMonoidHom.ker) [μK.IsHaarMeasure]
    (μG : Measure G) [μG.IsHaarMeasure]
    (hK : ∃ U V : ℕ → Set norm.toMonoidHom.ker, IsDDoublePrimeSequence μK U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : norm.toMonoidHom.ker) ∈ V k) :
    ∃ U V : ℕ → Set G, IsDDoublePrimeSequence μG U V ∧
      (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
      (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k := by
  let _ : BorelSpace ℝ≥0ˣ := borelSpace_nnrealUnits_aux
  let _ : SecondCountableTopology ℝ≥0ˣ := secondCountable_nnrealUnits_aux
  have _ : ((volume : Measure ℝ).map Multiplicative.ofAdd).IsHaarMeasure :=
    isHaarMeasure_map_ofAdd_aux (volume : Measure ℝ)
  let μR : Measure ℝ≥0ˣ := ((volume : Measure ℝ).map Multiplicative.ofAdd).map expContinuousMulEquiv
  have _ : μR.IsHaarMeasure := expContinuousMulEquiv.isHaarMeasure_map _
  exact exists_open_symmetric_isDDoublePrimeSequence_of_splitExtension norm τ hsec μK μR μG hK
    (exists_open_symmetric_isDDoublePrimeSequence_nnrealUnits μR)

/-- **Modulated LCA group criterion ($D'$-sequence)**: if `norm : G →ₜ* ℝ≥0ˣ` admits a continuous
homomorphic section `τ : ℝ≥0ˣ →ₜ* G` and `norm.toMonoidHom.ker` admits an open symmetric
$D'$-sequence, then `G` admits one for any Haar measure `μG`. -/
theorem exists_open_symmetric_isDPrimeSequence_modulated
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (norm : G →ₜ* ℝ≥0ˣ) (τ : ℝ≥0ˣ →ₜ* G) (hsec : ∀ r : ℝ≥0ˣ, norm (τ r) = r)
    (μK : Measure norm.toMonoidHom.ker) [μK.IsHaarMeasure]
    (μG : Measure G) [μG.IsHaarMeasure]
    (hK : ∃ U : ℕ → Set norm.toMonoidHom.ker,
      IsDPrimeSequence μK U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k) :
    ∃ U : ℕ → Set G, IsDPrimeSequence μG U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  let _ : BorelSpace ℝ≥0ˣ := borelSpace_nnrealUnits_aux
  let _ : SecondCountableTopology ℝ≥0ˣ := secondCountable_nnrealUnits_aux
  have _ : ((volume : Measure ℝ).map Multiplicative.ofAdd).IsHaarMeasure :=
    isHaarMeasure_map_ofAdd_aux (volume : Measure ℝ)
  let μR : Measure ℝ≥0ˣ := ((volume : Measure ℝ).map Multiplicative.ofAdd).map expContinuousMulEquiv
  have _ : μR.IsHaarMeasure := expContinuousMulEquiv.isHaarMeasure_map _
  exact exists_open_symmetric_isDPrimeSequence_of_splitExtension norm τ hsec μK μR μG hK
    (exists_open_symmetric_isDPrimeSequence_nnrealUnits μR)

end SplitExtensionAndModulated

/-! ### 6. Direct products of Euclidean, torus, discrete, and locally profinite groups -/

section StandardProductsAndElementaryLCA

/-- Any additive group of the form `(Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × D × L`, where `D`
is countable discrete and `L` is second-countable locally profinite, admits an open symmetric
additive $D''$-sequence (whose auxiliary sets are open, symmetric, and contain `0`) for any
additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_euclid_torus_disc_prof
    (m k : ℕ) {D L : Type*}
    [AddGroup D] [TopologicalSpace D] [DiscreteTopology D] [Countable D]
    [MeasurableSpace D] [BorelSpace D]
    [AddGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure ((Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × D × L)) [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set ((Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × D × L),
      IsAddDDoublePrimeSequence μ U V ∧
      (∀ n, IsOpen (U n)) ∧ (∀ n, -U n = U n) ∧
      (∀ n, IsOpen (V n)) ∧ (∀ n, -V n = V n) ∧ ∀ n, (0 : _) ∈ V n := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let μR : Measure (Fin m → ℝ) := Measure.addHaar
  let μT1 : Measure (AddCircle (1 : ℝ)) := Measure.addHaar
  let μT : Measure (Fin k → AddCircle (1 : ℝ)) := Measure.pi (fun _ : Fin k ↦ μT1)
  have _ : μT.IsAddHaarMeasure := inferInstance
  let μD : Measure D := Measure.addHaar
  let μL : Measure L := Measure.addHaar
  have hR := exists_open_symmetric_isAddDDoublePrimeSequence_finiteDimensional μR
  have hT := exists_addDDP_pi_aux (fun _ : Fin k ↦ μT1) μT
    (fun _ ↦ exists_open_symmetric_isAddDDoublePrimeSequence_addCircle μT1)
  have hD := exists_open_symmetric_isAddDDoublePrimeSequence_discrete μD
  have hL := exists_open_symmetric_isAddDDoublePrimeSequence_of_totallyDisconnected μL
  have hDL := exists_addDDP_prod_aux μD μL (μD.prod μL) hD hL
  have _ : (μD.prod μL).IsAddHaarMeasure := inferInstance
  have _ : (μT.prod (μD.prod μL)).IsAddHaarMeasure := inferInstance
  have hTDL := exists_addDDP_prod_aux μT (μD.prod μL) (μT.prod (μD.prod μL)) hT hDL
  exact exists_addDDP_prod_aux μR (μT.prod (μD.prod μL)) μ hR hTDL

/-- Any additive group of the form `(Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × D × L` as above
admits an open symmetric additive $D'$-sequence for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_euclid_torus_disc_prof
    (m k : ℕ) {D L : Type*}
    [AddGroup D] [TopologicalSpace D] [DiscreteTopology D] [Countable D]
    [MeasurableSpace D] [BorelSpace D]
    [AddGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure ((Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × D × L)) [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set ((Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × D × L),
      IsAddDPrimeSequence μ U ∧ (∀ n, IsOpen (U n)) ∧ ∀ n, -U n = U n :=
  exists_addDPrime_of_addDDP_aux
    (exists_open_symmetric_isAddDDoublePrimeSequence_euclid_torus_disc_prof m k μ)

/-- Any multiplicative group of the form `(Fin m → ℝ≥0ˣ) × (Fin k → Circle) × D × L`, where `D`
is countable discrete and `L` is second-countable locally profinite, admits an open symmetric
$D''$-sequence (whose auxiliary sets are open, symmetric, and contain `1`) for any Haar measure
`μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_nnreal_circle_disc_prof
    (m k : ℕ) {D L : Type*}
    [Group D] [TopologicalSpace D] [DiscreteTopology D] [Countable D]
    [MeasurableSpace D] [BorelSpace D]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure ((Fin m → ℝ≥0ˣ) × (Fin k → Circle) × D × L)) [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set ((Fin m → ℝ≥0ˣ) × (Fin k → Circle) × D × L),
      IsDDoublePrimeSequence μ U V ∧
      (∀ n, IsOpen (U n)) ∧ (∀ n, (U n)⁻¹ = U n) ∧
      (∀ n, IsOpen (V n)) ∧ (∀ n, (V n)⁻¹ = V n) ∧ ∀ n, (1 : _) ∈ V n := by
  let _ : BorelSpace ℝ≥0ˣ := borelSpace_nnrealUnits_aux
  let _ : SecondCountableTopology ℝ≥0ˣ := secondCountable_nnrealUnits_aux
  have _ : ((volume : Measure ℝ).map Multiplicative.ofAdd).IsHaarMeasure :=
    isHaarMeasure_map_ofAdd_aux (volume : Measure ℝ)
  let μ1 : Measure ℝ≥0ˣ := ((volume : Measure ℝ).map Multiplicative.ofAdd).map expContinuousMulEquiv
  have _ : μ1.IsHaarMeasure := expContinuousMulEquiv.isHaarMeasure_map _
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have _ : ((volume : Measure (AddCircle (2 * Real.pi))).map Multiplicative.ofAdd).IsHaarMeasure :=
    isHaarMeasure_map_ofAdd_aux (volume : Measure (AddCircle (2 * Real.pi)))
  let μC1 : Measure Circle :=
    ((volume : Measure (AddCircle (2 * Real.pi))).map Multiplicative.ofAdd).map
      addCircleContinuousMulEquivCircle
  have _ : μC1.IsHaarMeasure := addCircleContinuousMulEquivCircle.isHaarMeasure_map _
  let μR : Measure (Fin m → ℝ≥0ˣ) := Measure.pi (fun _ : Fin m ↦ μ1)
  let μC : Measure (Fin k → Circle) := Measure.pi (fun _ : Fin k ↦ μC1)
  let μD : Measure D := Measure.haar
  let μL : Measure L := Measure.haar
  have hR := exists_ddp_pi_aux (fun _ : Fin m ↦ μ1) μR
    (fun _ ↦ exists_open_symmetric_isDDoublePrimeSequence_nnrealUnits μ1)
  have hC := exists_ddp_pi_aux (fun _ : Fin k ↦ μC1) μC
    (fun _ ↦ exists_open_symmetric_isDDoublePrimeSequence_circle μC1)
  have hD := exists_open_symmetric_isDDoublePrimeSequence_discrete μD
  have hL := exists_open_symmetric_isDDoublePrimeSequence_of_totallyDisconnected μL
  have hDL := exists_ddp_prod_aux μD μL (μD.prod μL) hD hL
  have hCDL := exists_ddp_prod_aux μC (μD.prod μL) (μC.prod (μD.prod μL)) hC hDL
  exact exists_ddp_prod_aux μR (μC.prod (μD.prod μL)) μ hR hCDL

/-- Any multiplicative group `(Fin m → ℝ≥0ˣ) × (Fin k → Circle) × D × L` as above admits an open
symmetric $D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_nnreal_circle_disc_prof
    (m k : ℕ) {D L : Type*}
    [Group D] [TopologicalSpace D] [DiscreteTopology D] [Countable D]
    [MeasurableSpace D] [BorelSpace D]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure ((Fin m → ℝ≥0ˣ) × (Fin k → Circle) × D × L)) [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set ((Fin m → ℝ≥0ˣ) × (Fin k → Circle) × D × L),
      IsDPrimeSequence μ U ∧ (∀ n, IsOpen (U n)) ∧ ∀ n, (U n)⁻¹ = U n :=
  exists_dPrime_of_ddp_aux
    (exists_open_symmetric_isDDoublePrimeSequence_nnreal_circle_disc_prof m k μ)

/-- Every elementary locally compact abelian group
`(Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × (Fin n → ℤ) × F` (with `F` finite discrete) admits
an open symmetric additive $D''$-sequence (whose auxiliary sets are open, symmetric, and contain
`0`) for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDDoublePrimeSequence_elementaryLCA
    (m k n : ℕ) {F : Type*} [AddGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure ((Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × (Fin n → ℤ) × F))
    [μ.IsAddHaarMeasure] :
    ∃ U V : ℕ → Set ((Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × (Fin n → ℤ) × F),
      IsAddDDoublePrimeSequence μ U V ∧
      (∀ j, IsOpen (U j)) ∧ (∀ j, -U j = U j) ∧
      (∀ j, IsOpen (V j)) ∧ (∀ j, -V j = V j) ∧ ∀ j, (0 : _) ∈ V j :=
  exists_open_symmetric_isAddDDoublePrimeSequence_euclid_torus_disc_prof
    m k (D := Fin n → ℤ) (L := F) μ

/-- Every elementary locally compact abelian group
`(Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × (Fin n → ℤ) × F` (with `F` finite discrete) admits
an open symmetric additive $D'$-sequence for any additive Haar measure `μ`. -/
theorem exists_open_symmetric_isAddDPrimeSequence_elementaryLCA
    (m k n : ℕ) {F : Type*} [AddGroup F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure ((Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × (Fin n → ℤ) × F))
    [μ.IsAddHaarMeasure] :
    ∃ U : ℕ → Set ((Fin m → ℝ) × (Fin k → AddCircle (1 : ℝ)) × (Fin n → ℤ) × F),
      IsAddDPrimeSequence μ U ∧ (∀ j, IsOpen (U j)) ∧ ∀ j, -U j = U j :=
  exists_addDPrime_of_addDDP_aux
    (exists_open_symmetric_isAddDDoublePrimeSequence_elementaryLCA m k n μ)

/-- Every multiplicative elementary locally compact abelian group
`(Fin m → ℝ≥0ˣ) × (Fin k → Circle) × (Fin n → Multiplicative ℤ) × F` (with `F` finite discrete)
admits an open symmetric $D''$-sequence (whose auxiliary sets are open, symmetric, and contain
`1`) for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDDoublePrimeSequence_elementaryLCA
    (m k n : ℕ) {F : Type*} [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure ((Fin m → ℝ≥0ˣ) × (Fin k → Circle) × (Fin n → Multiplicative ℤ) × F))
    [μ.IsHaarMeasure] :
    ∃ U V : ℕ → Set ((Fin m → ℝ≥0ˣ) × (Fin k → Circle) × (Fin n → Multiplicative ℤ) × F),
      IsDDoublePrimeSequence μ U V ∧
      (∀ j, IsOpen (U j)) ∧ (∀ j, (U j)⁻¹ = U j) ∧
      (∀ j, IsOpen (V j)) ∧ (∀ j, (V j)⁻¹ = V j) ∧ ∀ j, (1 : _) ∈ V j := by
  have _ : DiscreteTopology (Multiplicative ℤ) := (inferInstance : DiscreteTopology ℤ)
  have _ : Countable (Multiplicative ℤ) := (inferInstance : Countable ℤ)
  exact exists_open_symmetric_isDDoublePrimeSequence_nnreal_circle_disc_prof
    m k (D := Fin n → Multiplicative ℤ) (L := F) μ

/-- Every multiplicative elementary locally compact abelian group
`(Fin m → ℝ≥0ˣ) × (Fin k → Circle) × (Fin n → Multiplicative ℤ) × F` admits an open symmetric
$D'$-sequence for any Haar measure `μ`. -/
theorem exists_open_symmetric_isDPrimeSequence_elementaryLCA
    (m k n : ℕ) {F : Type*} [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure ((Fin m → ℝ≥0ˣ) × (Fin k → Circle) × (Fin n → Multiplicative ℤ) × F))
    [μ.IsHaarMeasure] :
    ∃ U : ℕ → Set ((Fin m → ℝ≥0ˣ) × (Fin k → Circle) × (Fin n → Multiplicative ℤ) × F),
      IsDPrimeSequence μ U ∧ (∀ j, IsOpen (U j)) ∧ ∀ j, (U j)⁻¹ = U j :=
  exists_dPrime_of_ddp_aux
    (exists_open_symmetric_isDDoublePrimeSequence_elementaryLCA m k n μ)

end StandardProductsAndElementaryLCA

end MeasureTheory
