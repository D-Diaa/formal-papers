module

public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Sequences

import PaperLib.Topology.Compactness.CountableNetwork
import PaperLib.Topology.Compactness.Michael
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.WithTopology

/-!
# Generalized Topological Networks, Cosmic and $\aleph_0$-Spaces, and Star-Countable Families

This module develops $k$-networks, convergent-sequence networks ($cs$-networks), and weak
convergent-sequence networks ($wcs^*$-networks), Michael's cosmic spaces and $\aleph_0$-spaces,
and point-countable and star-countable set families under standard Lean axioms.

## Main declarations

- **Generalized networks**: `TopologicalSpace.IsKNetwork`, `TopologicalSpace.IsCSNetwork`,
  `TopologicalSpace.IsWCSStarNetwork` (with `_def` and `_iff` lemmas),
  `TopologicalSpace.IsTopologicalBasis.isKNetwork`,
  `TopologicalSpace.IsTopologicalBasis.isCSNetwork`,
  `TopologicalSpace.IsKNetwork.isTopologicalNetwork`,
  `TopologicalSpace.IsCSNetwork.isTopologicalNetwork`,
  `TopologicalSpace.IsWCSStarNetwork.isTopologicalNetwork`,
  `TopologicalSpace.IsKNetwork.isWCSStarNetwork`,
  `TopologicalSpace.IsCSNetwork.isWCSStarNetwork`, pullback along `Topology.IsInducing` and
  `Homeomorph`, `TopologicalSpace.exists_countable_isCSNetwork_of_exists_countable_isKNetwork`,
  `TopologicalSpace.IsWCSStarNetwork.isKNetwork_of_countable`,
  `TopologicalSpace.exists_countable_isKNetwork_iff_exists_countable_isCSNetwork`,
  `TopologicalSpace.exists_countable_isKNetwork_iff_exists_countable_isWCSStarNetwork`.
- **Cosmic spaces and $\aleph_0$-spaces**: `TopologicalSpace.IsCosmicSpace`,
  `TopologicalSpace.IsAleph0Space`, `TopologicalSpace.IsAleph0Space.isCosmicSpace`,
  `TopologicalSpace.isAleph0Space_iff_exists_countable_isCSNetwork`,
  `TopologicalSpace.isAleph0Space_of_separableSpace_metrizableSpace`,
  `TopologicalSpace.IsCosmicSpace.separableSpace`, `TopologicalSpace.IsCosmicSpace.lindelofSpace`,
  `TopologicalSpace.IsCosmicSpace.paracompactSpace`, `TopologicalSpace.IsCosmicSpace.subtype`,
  `TopologicalSpace.IsAleph0Space.subtype`, `Homeomorph.isCosmicSpace_iff`,
  `Homeomorph.isAleph0Space_iff`, `TopologicalSpace.isCosmicSpace_of_countable_cover`,
  `TopologicalSpace.isCosmicSpace_of_countable_disjoint_open_cover`,
  `TopologicalSpace.isAleph0Space_of_countable_open_cover`.
- **Point-countable and star-countable families**: `TopologicalSpace.IsPointCountable`,
  `TopologicalSpace.IsStarCountable`, `TopologicalSpace.IsStarCountable.isPointCountable`,
  `TopologicalSpace.isStarCountable_of_locallyFinite_isOpen_separable`,
  `TopologicalSpace.IsStarCountable.exists_countable_disjoint_decomposition`,
  `TopologicalSpace.IsMinimalFiniteCover`,
  `TopologicalSpace.IsPointCountable.countable_minimal_finite_covers`,
  `TopologicalSpace.isCompact_metrizableSpace_of_isPointCountable_isKNetwork`,
  `TopologicalSpace.seqCompactSpace_of_compactSpace_t2Space_sequentialSpace`,
  `IsWCSStarNetwork.isKNetwork_of_isPointCountable_of_forall_isCompact_sequentialSpace`
  (in `TopologicalSpace`),
  `TopologicalSpace.isKNetwork_iff_isWCSStarNetwork_and_forall_isCompact_firstCountable`,
  `TopologicalSpace.isKNetwork_iff_isWCSStarNetwork_and_forall_isCompact_sequentialSpace`.
- **Witnesses**: `TopologicalSpace.isAleph0Space_real`, `TopologicalSpace.isCosmicSpace_real`,
  `TopologicalSpace.exists_isStarCountable_isKNetwork_discreteSetNat`,
  `TopologicalSpace.not_isCosmicSpace_discreteSetNat`,
  `TopologicalSpace.not_isAleph0Space_discreteSetNat`.
-/

public section

open Filter Function Set Topology

universe u v

namespace TopologicalSpace

/-! ### Private combinatorial helpers -/

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, φ k ∈ S := by
  classical
  let step : {n : ℕ // n ∈ S} → {n : ℕ // n ∈ S} := fun p ↦
    let hex := hS.exists_gt p.1
    ⟨hex.choose, hex.choose_spec.1⟩
  have hlt : ∀ p : {n : ℕ // n ∈ S}, p.1 < (step p).1 := fun p ↦
    (hS.exists_gt p.1).choose_spec.2
  let p0 : {n : ℕ // n ∈ S} := ⟨hS.nonempty.choose, hS.nonempty.choose_spec⟩
  let seq : ℕ → {n : ℕ // n ∈ S} := fun k ↦ step^[k] p0
  refine ⟨fun k ↦ (seq k).1, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ (seq k).2⟩
  simpa [seq, Function.iterate_succ_apply'] using hlt (seq k)

private lemma exists_infinite_fiber_of_finite_range {α : Type*} {f : ℕ → α}
    (hf : (range f).Finite) : ∃ y ∈ range f, (f ⁻¹' {y}).Infinite := by
  by_contra h
  push Not at h
  have huniv : (univ : Set ℕ) = ⋃ y ∈ range f, f ⁻¹' {y} := by
    ext n
    simp
  have hfin : (univ : Set ℕ).Finite := huniv ▸ hf.biUnion fun y hy ↦ h y hy
  exact infinite_univ hfin

private lemma exists_strictMono_comp_of_forall_exists_gt {k : ℕ → ℕ}
    (hunb : ∀ M : ℕ, ∃ m : ℕ, M < k m) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ StrictMono (k ∘ r) := by
  classical
  have hstep : ∀ p : ℕ × ℕ, ∃ m : ℕ, p.1 < m ∧ p.2 < k m := fun ⟨m₀, b₀⟩ ↦ by
    let B := Finset.sup (Finset.range (m₀ + 1)) k ⊔ b₀
    obtain ⟨m, hm⟩ := hunb B
    refine ⟨m, ?_, le_sup_right.trans_lt hm⟩
    by_contra hle
    have hmem : m ∈ Finset.range (m₀ + 1) := Finset.mem_range.mpr (by omega)
    exact (le_trans (Finset.le_sup hmem) le_sup_left).not_gt hm
  let nxt : ℕ × ℕ → ℕ × ℕ := fun p ↦ let m := (hstep p).choose; (m, k m)
  let seq : ℕ → ℕ × ℕ := fun n ↦ nxt^[n] (0, k 0)
  have hinv : ∀ n, (seq n).2 = k (seq n).1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n _ => simp [seq, Function.iterate_succ_apply', nxt]
  refine ⟨fun n ↦ (seq n).1, strictMono_nat_of_lt_succ fun n ↦ ?_,
    strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  · simpa [seq, Function.iterate_succ_apply', nxt] using (hstep (seq n)).choose_spec.1
  · calc k (seq n).1 = (seq n).2 := (hinv n).symm
      _ < k (hstep (seq n)).choose := (hstep (seq n)).choose_spec.2
      _ = (k ∘ fun m ↦ (seq m).1) (n + 1) := by
        simp [Function.comp_apply, seq, Function.iterate_succ_apply', nxt]

private lemma exists_open_superset_notMem_of_isCompact {X : Type u} [TopologicalSpace X]
    [T2Space X] {C : Set X} (hC : IsCompact C) {x : X} (hx : x ∉ C) :
    ∃ W : Set X, IsOpen W ∧ C ⊆ W ∧ x ∉ W := by
  have hsep : ∀ y : C, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ (y : X) ∈ V ∧ Disjoint U V :=
    fun y ↦ t2_separation fun hxy ↦ hx (hxy ▸ y.2)
  choose U V hUo hVo hxU hyV hdisj using hsep
  obtain ⟨t, hCt⟩ := hC.elim_finite_subcover V hVo fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  refine ⟨⋃ y ∈ t, V y, isOpen_biUnion fun y _ ↦ hVo y, hCt, fun hxW ↦ ?_⟩
  obtain ⟨y, -, hxy⟩ := mem_iUnion₂.mp hxW
  exact Set.disjoint_left.mp (hdisj y) (hxU y) hxy

/-! ### 1. $k$-Networks, $cs$-Networks, and $wcs^*$-Networks -/

section GeneralizedNetworks

variable {X : Type u} [TopologicalSpace X]

/-- A family $\mathcal{P}$ of subsets of a topological space $X$ is a *$k$-network* if for every
compact set $K \subseteq X$ and open set $U \subseteq X$ with $K \subseteq U$, there exists a
finite subfamily $\mathcal{F} \subseteq \mathcal{P}$ such that
$K \subseteq \bigcup \mathcal{F} \subseteq U$. -/
def IsKNetwork (𝒜 : Set (Set X)) : Prop :=
  ∀ ⦃K U : Set X⦄, IsCompact K → IsOpen U → K ⊆ U →
    ∃ ℱ : Set (Set X), ℱ ⊆ 𝒜 ∧ ℱ.Finite ∧ K ⊆ ⋃₀ ℱ ∧ ⋃₀ ℱ ⊆ U

lemma isKNetwork_def (𝒜 : Set (Set X)) :
    IsKNetwork 𝒜 =
      (∀ ⦃K U : Set X⦄, IsCompact K → IsOpen U → K ⊆ U →
        ∃ ℱ : Set (Set X), ℱ ⊆ 𝒜 ∧ ℱ.Finite ∧ K ⊆ ⋃₀ ℱ ∧ ⋃₀ ℱ ⊆ U) := by rfl

theorem isKNetwork_iff {𝒜 : Set (Set X)} :
    IsKNetwork 𝒜 ↔
      ∀ ⦃K U : Set X⦄, IsCompact K → IsOpen U → K ⊆ U →
        ∃ ℱ : Set (Set X), ℱ ⊆ 𝒜 ∧ ℱ.Finite ∧ K ⊆ ⋃₀ ℱ ∧ ⋃₀ ℱ ⊆ U := by rfl

/-- A family $\mathcal{P}$ of subsets of a topological space $X$ is a *$cs$-network*
(convergent-sequence network) if for every sequence $u : \mathbb{N} \to X$ converging to $x \in X$
and every neighborhood $U \in \mathcal{N}(x)$, there exist $P \in \mathcal{P}$ and
$N \in \mathbb{N}$ such that $x \in P$, $u_n \in P$ for all $n \ge N$, and $P \subseteq U$. -/
def IsCSNetwork (𝒜 : Set (Set X)) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄ ⦃U : Set X⦄, Tendsto u atTop (𝓝 x) → U ∈ 𝓝 x →
    ∃ P ∈ 𝒜, ∃ N : ℕ, x ∈ P ∧ (∀ n ≥ N, u n ∈ P) ∧ P ⊆ U

lemma isCSNetwork_def (𝒜 : Set (Set X)) :
    IsCSNetwork 𝒜 =
      (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄ ⦃U : Set X⦄, Tendsto u atTop (𝓝 x) → U ∈ 𝓝 x →
        ∃ P ∈ 𝒜, ∃ N : ℕ, x ∈ P ∧ (∀ n ≥ N, u n ∈ P) ∧ P ⊆ U) := by rfl

theorem isCSNetwork_iff {𝒜 : Set (Set X)} :
    IsCSNetwork 𝒜 ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄ ⦃U : Set X⦄, Tendsto u atTop (𝓝 x) → U ∈ 𝓝 x →
        ∃ P ∈ 𝒜, ∃ N : ℕ, x ∈ P ∧ (∀ n ≥ N, u n ∈ P) ∧ P ⊆ U := by rfl

/-- A family $\mathcal{P}$ of subsets of a topological space $X$ is a *$wcs^*$-network* (weak
convergent-sequence network) if for every sequence $u : \mathbb{N} \to X$ converging to $x \in X$
and every neighborhood $U \in \mathcal{N}(x)$, there exist $P \in \mathcal{P}$ and a strictly
increasing map $\varphi : \mathbb{N} \to \mathbb{N}$ such that $u_{\varphi(k)} \in P$ for all
$k \in \mathbb{N}$ and $P \subseteq U$. -/
def IsWCSStarNetwork (𝒜 : Set (Set X)) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄ ⦃U : Set X⦄, Tendsto u atTop (𝓝 x) → U ∈ 𝓝 x →
    ∃ P ∈ 𝒜, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k : ℕ, u (φ k) ∈ P) ∧ P ⊆ U

lemma isWCSStarNetwork_def (𝒜 : Set (Set X)) :
    IsWCSStarNetwork 𝒜 =
      (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄ ⦃U : Set X⦄, Tendsto u atTop (𝓝 x) → U ∈ 𝓝 x →
        ∃ P ∈ 𝒜, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k : ℕ, u (φ k) ∈ P) ∧ P ⊆ U) := by rfl

theorem isWCSStarNetwork_iff {𝒜 : Set (Set X)} :
    IsWCSStarNetwork 𝒜 ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄ ⦃U : Set X⦄, Tendsto u atTop (𝓝 x) → U ∈ 𝓝 x →
        ∃ P ∈ 𝒜, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k : ℕ, u (φ k) ∈ P) ∧ P ⊆ U := by rfl

/-- Every topological basis on $X$ is a $k$-network on $X$. -/
theorem IsTopologicalBasis.isKNetwork {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ) :
    IsKNetwork ℬ := by
  intro K U hK hUo hKU
  have hcov : ∀ x : K, ∃ B ∈ ℬ, (x : X) ∈ B ∧ B ⊆ U := fun x ↦
    hℬ.exists_subset_of_mem_open (hKU x.2) hUo
  choose B hBℬ hxB hBU using hcov
  obtain ⟨t, hKt⟩ := hK.elim_finite_subcover B (fun x ↦ hℬ.isOpen (hBℬ x)) fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩
  refine ⟨B '' (t : Set K), ?_, t.finite_toSet.image B, fun x hx ↦ sUnion_image _ _ ▸ hKt hx, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact hBℬ x
  · rintro y ⟨_, ⟨x, -, rfl⟩, hy⟩; exact hBU x hy

/-- Every topological basis on $X$ is a $cs$-network on $X$. -/
theorem IsTopologicalBasis.isCSNetwork {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ) :
    IsCSNetwork ℬ := by
  intro u x U hu hU
  obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬ.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually ((hℬ.isOpen hBℬ).mem_nhds hxB))
  exact ⟨B, hBℬ, N, hxB, hN, hBU⟩

/-- Every $k$-network on $X$ is a topological network on $X$. -/
theorem IsKNetwork.isTopologicalNetwork {𝒜 : Set (Set X)} (h𝒜 : IsKNetwork 𝒜) :
    IsTopologicalNetwork 𝒜 := by
  rw [isTopologicalNetwork_iff]
  intro U hUo x hxU
  obtain ⟨ℱ, hℱ𝒜, -, hxℱ, hℱU⟩ := h𝒜 isCompact_singleton hUo (singleton_subset_iff.mpr hxU)
  obtain ⟨P, hPℱ, hxP⟩ := mem_sUnion.mp (hxℱ (mem_singleton x))
  exact ⟨P, hℱ𝒜 hPℱ, hxP, subset_sUnion_of_mem hPℱ |>.trans hℱU⟩

/-- Every $cs$-network on $X$ is a topological network on $X$. -/
theorem IsCSNetwork.isTopologicalNetwork {𝒜 : Set (Set X)} (h𝒜 : IsCSNetwork 𝒜) :
    IsTopologicalNetwork 𝒜 := by
  rw [isTopologicalNetwork_iff]
  intro U hUo x hxU
  obtain ⟨P, hP𝒜, -, hxP, -, hPU⟩ :=
    h𝒜 (u := fun _ ↦ x) tendsto_const_nhds (hUo.mem_nhds hxU)
  exact ⟨P, hP𝒜, hxP, hPU⟩

/-- Every $wcs^*$-network on $X$ is a topological network on $X$. -/
theorem IsWCSStarNetwork.isTopologicalNetwork {𝒜 : Set (Set X)} (h𝒜 : IsWCSStarNetwork 𝒜) :
    IsTopologicalNetwork 𝒜 := by
  rw [isTopologicalNetwork_iff]
  intro U hUo x hxU
  obtain ⟨P, hP𝒜, _, -, hxP, hPU⟩ :=
    h𝒜 (u := fun _ ↦ x) tendsto_const_nhds (hUo.mem_nhds hxU)
  exact ⟨P, hP𝒜, hxP 0, hPU⟩

/-- Every $cs$-network on $X$ is a $wcs^*$-network on $X$. -/
theorem IsCSNetwork.isWCSStarNetwork {𝒜 : Set (Set X)} (h𝒜 : IsCSNetwork 𝒜) :
    IsWCSStarNetwork 𝒜 := by
  intro u x U hu hU
  obtain ⟨P, hP𝒜, N, -, hN, hPU⟩ := h𝒜 hu hU
  exact ⟨P, hP𝒜, fun k ↦ k + N, fun a b hab ↦ Nat.add_lt_add_right hab N,
    fun k ↦ hN (k + N) (Nat.le_add_left N k), hPU⟩

/-- Every $k$-network on $X$ is a $wcs^*$-network on $X$ (with no separation axioms). -/
theorem IsKNetwork.isWCSStarNetwork {𝒜 : Set (Set X)} (h𝒜 : IsKNetwork 𝒜) :
    IsWCSStarNetwork 𝒜 := by
  intro u x U hu hU
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (hVo.mem_nhds hxV))
  let u' : ℕ → X := fun k ↦ u (k + N)
  have hu' : Tendsto u' atTop (𝓝 x) := hu.comp (tendsto_add_atTop_nat N)
  have hKV : insert x (range u') ⊆ V := by
    rintro y (rfl | ⟨k, rfl⟩)
    · exact hxV
    · exact hN (k + N) (Nat.le_add_left N k)
  obtain ⟨ℱ, hℱ𝒜, hℱfin, hKℱ, hℱV⟩ := h𝒜 hu'.isCompact_insert_range hVo hKV
  have hmem : ∀ k : ℕ, ∃ P : ℱ, u' k ∈ (P : Set X) := fun k ↦ by
    obtain ⟨P, hPℱ, hkP⟩ := mem_sUnion.mp (hKℱ (mem_insert_of_mem x ⟨k, rfl⟩))
    exact ⟨⟨P, hPℱ⟩, hkP⟩
  choose g hg using hmem
  have : Finite ℱ := hℱfin.to_subtype
  obtain ⟨P₀, -, hinf⟩ := exists_infinite_fiber_of_finite_range (Set.toFinite (range g))
  obtain ⟨ψ, hψ, hψmem⟩ := exists_strictMono_mem_of_infinite hinf
  refine ⟨P₀.1, hℱ𝒜 P₀.2, fun k ↦ ψ k + N, fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N,
    fun k ↦ ?_, (subset_sUnion_of_mem P₀.2).trans (hℱV.trans hVU)⟩
  have hgk : g (ψ k) = P₀ := hψmem k
  simpa [u', hgk] using hg (ψ k)

/-- Upward monotonicity of `TopologicalSpace.IsKNetwork` under family inclusion. -/
theorem IsKNetwork.mono {𝒜 ℬ : Set (Set X)} (h𝒜 : IsKNetwork 𝒜) (hsub : 𝒜 ⊆ ℬ) :
    IsKNetwork ℬ :=
  fun _ _ hK hUo hKU ↦
    let ⟨ℱ, hℱ𝒜, hfin, hKℱ, hℱU⟩ := h𝒜 hK hUo hKU
    ⟨ℱ, hℱ𝒜.trans hsub, hfin, hKℱ, hℱU⟩

/-- Upward monotonicity of `TopologicalSpace.IsCSNetwork` under family inclusion. -/
theorem IsCSNetwork.mono {𝒜 ℬ : Set (Set X)} (h𝒜 : IsCSNetwork 𝒜) (hsub : 𝒜 ⊆ ℬ) :
    IsCSNetwork ℬ :=
  fun _ _ _ hu hU ↦
    let ⟨P, hP, N, hxP, hN, hPU⟩ := h𝒜 hu hU
    ⟨P, hsub hP, N, hxP, hN, hPU⟩

/-- Upward monotonicity of `TopologicalSpace.IsWCSStarNetwork` under family inclusion. -/
theorem IsWCSStarNetwork.mono {𝒜 ℬ : Set (Set X)} (h𝒜 : IsWCSStarNetwork 𝒜) (hsub : 𝒜 ⊆ ℬ) :
    IsWCSStarNetwork ℬ :=
  fun _ _ _ hu hU ↦
    let ⟨P, hP, φ, hφ, hmem, hPU⟩ := h𝒜 hu hU
    ⟨P, hsub hP, φ, hφ, hmem, hPU⟩

/-- Given any $k$-network $\mathcal{A}$ on $X$, the family of all unions of finite subfamilies of
$\mathcal{A}$ forms a $cs$-network on $X$ (without any separation axioms). -/
theorem IsKNetwork.isCSNetwork_sUnion_finite {𝒜 : Set (Set X)} (h𝒜 : IsKNetwork 𝒜) :
    IsCSNetwork ((⋃₀ ·) '' {ℱ : Set (Set X) | ℱ ⊆ 𝒜 ∧ ℱ.Finite}) := by
  intro u x U hu hU
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (hVo.mem_nhds hxV))
  let u' : ℕ → X := fun k ↦ u (k + N)
  have hu' : Tendsto u' atTop (𝓝 x) := hu.comp (tendsto_add_atTop_nat N)
  have hKV : insert x (range u') ⊆ V := by
    rintro y (rfl | ⟨k, rfl⟩)
    · exact hxV
    · exact hN (k + N) (Nat.le_add_left N k)
  obtain ⟨ℱ, hℱ𝒜, hℱfin, hKℱ, hℱV⟩ := h𝒜 hu'.isCompact_insert_range hVo hKV
  refine ⟨⋃₀ ℱ, ⟨ℱ, ⟨hℱ𝒜, hℱfin⟩, rfl⟩, N, hKℱ (mem_insert x _), fun n hn ↦ ?_,
    hℱV.trans hVU⟩
  have hmem : u' (n - N) ∈ insert x (range u') := mem_insert_of_mem x ⟨n - N, rfl⟩
  simpa [u', Nat.sub_add_cancel hn] using hKℱ hmem

/-- Every space admitting a countable $k$-network admits a countable $cs$-network (formed by
finite unions of members of the $k$-network). -/
theorem exists_countable_isCSNetwork_of_exists_countable_isKNetwork
    (h : ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsKNetwork 𝒜) :
    ∃ ℬ : Set (Set X), ℬ.Countable ∧ IsCSNetwork ℬ := by
  obtain ⟨𝒜, hcnt, h𝒜⟩ := h
  have : Countable 𝒜 := hcnt.to_subtype
  have hfin_cnt : {ℱ : Set (Set X) | ℱ ⊆ 𝒜 ∧ ℱ.Finite}.Countable := by
    refine (Set.Countable.ofPred_finite (α := 𝒜) |>.image (Subtype.val '' ·)).mono ?_
    rintro ℱ ⟨hℱ𝒜, hℱfin⟩
    refine ⟨Subtype.val ⁻¹' ℱ, hℱfin.preimage Subtype.val_injective.injOn, ?_⟩
    exact image_preimage_eq_iff.mpr (by simpa using hℱ𝒜)
  exact ⟨(⋃₀ ·) '' {ℱ : Set (Set X) | ℱ ⊆ 𝒜 ∧ ℱ.Finite}, hfin_cnt.image _,
    h𝒜.isCSNetwork_sUnion_finite⟩

/-- Every countable $wcs^*$-network on a Hausdorff space $X$ is a $k$-network on $X$. -/
theorem IsWCSStarNetwork.isKNetwork_of_countable [T2Space X] {𝒜 : Set (Set X)}
    (h𝒜 : IsWCSStarNetwork 𝒜) (hcnt : 𝒜.Countable) : IsKNetwork 𝒜 := by
  classical
  intro K U hK hUo hKU
  by_contra hfail
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hnetK : IsTopologicalNetwork ((Set.preimage (Subtype.val : K → X)) '' 𝒜) :=
    h𝒜.isTopologicalNetwork.preimage_isInducing IsInducing.subtypeVal
  have : SecondCountableTopology K :=
    secondCountableTopology_of_compactSpace_t2Space_of_isTopologicalNetwork hnetK (hcnt.image _)
  have hseqK : IsSeqCompact (univ : Set K) := isCompact_univ.isSeqCompact
  let 𝒬 : Set (Set X) := {P ∈ 𝒜 | P ⊆ U}
  have h𝒬cnt : 𝒬.Countable := hcnt.mono (sep_subset _ _)
  rcases 𝒬.eq_empty_or_nonempty with h𝒬e | h𝒬ne
  · rcases K.eq_empty_or_nonempty with rfl | ⟨x, hxK⟩
    · exact hfail ⟨∅, empty_subset _, finite_empty, empty_subset _, by simp⟩
    · obtain ⟨P, hP𝒜, -, hPU⟩ := h𝒜.isTopologicalNetwork hUo x (hKU hxK)
      have hP𝒬 : P ∈ 𝒬 := ⟨hP𝒜, hPU⟩
      rw [h𝒬e] at hP𝒬
      exact hP𝒬
  · obtain ⟨e, he⟩ := h𝒬cnt.exists_eq_range h𝒬ne
    have he_mem : ∀ i : ℕ, e i ∈ 𝒜 ∧ e i ⊆ U := fun i ↦ by
      change e i ∈ 𝒬
      rw [he]
      exact ⟨i, rfl⟩
    let ℱ : ℕ → Set (Set X) := fun n ↦ e '' Iic n
    have hex : ∀ n : ℕ, ∃ x ∈ K, x ∉ ⋃₀ (ℱ n) := fun n ↦ by
      by_contra hall
      push Not at hall
      refine hfail ⟨ℱ n, ?_, (finite_Iic n).image e, hall, ?_⟩
      · rintro _ ⟨i, -, rfl⟩; exact (he_mem i).1
      · rintro y ⟨_, ⟨i, -, rfl⟩, hy⟩; exact (he_mem i).2 hy
    choose x hxK hxnot using hex
    obtain ⟨y, -, ψ, hψ, hy_limK⟩ :=
      hseqK (x := fun n ↦ (⟨x n, hxK n⟩ : K)) fun _ ↦ mem_univ _
    have hy_lim : Tendsto (x ∘ ψ) atTop (𝓝 (y : X)) :=
      (continuous_subtype_val.tendsto y).comp hy_limK
    obtain ⟨P, hP𝒜, φ, hφ, hmemP, hPU⟩ := h𝒜 hy_lim (hUo.mem_nhds (hKU y.2))
    have hP_range : P ∈ range e := he ▸ ⟨hP𝒜, hPU⟩
    obtain ⟨m, rfl⟩ := hP_range
    exact hxnot (ψ (φ m)) ⟨e m, ⟨m, (hψ.comp hφ).id_le m, rfl⟩, hmemP m⟩

/-- Every countable $cs$-network on a Hausdorff space $X$ is a $k$-network on $X$. -/
theorem IsCSNetwork.isKNetwork_of_countable [T2Space X] {𝒜 : Set (Set X)}
    (h𝒜 : IsCSNetwork 𝒜) (hcnt : 𝒜.Countable) : IsKNetwork 𝒜 :=
  h𝒜.isWCSStarNetwork.isKNetwork_of_countable hcnt

/-- For a countable set family $\mathcal{A}$ on a Hausdorff space $X$, $\mathcal{A}$ is a
$k$-network if and only if $\mathcal{A}$ is a $wcs^*$-network. -/
theorem isKNetwork_iff_isWCSStarNetwork_of_countable [T2Space X] {𝒜 : Set (Set X)}
    (hcnt : 𝒜.Countable) : IsKNetwork 𝒜 ↔ IsWCSStarNetwork 𝒜 :=
  ⟨IsKNetwork.isWCSStarNetwork, fun h ↦ h.isKNetwork_of_countable hcnt⟩

/-- A Hausdorff space $X$ admits a countable $k$-network if and only if it admits a countable
$cs$-network (Guthrie 1971). -/
theorem exists_countable_isKNetwork_iff_exists_countable_isCSNetwork [T2Space X] :
    (∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsKNetwork 𝒜) ↔
      ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsCSNetwork 𝒜 :=
  ⟨exists_countable_isCSNetwork_of_exists_countable_isKNetwork,
    fun ⟨𝒜, hcnt, h𝒜⟩ ↦ ⟨𝒜, hcnt, h𝒜.isKNetwork_of_countable hcnt⟩⟩

/-- A Hausdorff space $X$ admits a countable $k$-network if and only if it admits a countable
$wcs^*$-network. -/
theorem exists_countable_isKNetwork_iff_exists_countable_isWCSStarNetwork [T2Space X] :
    (∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsKNetwork 𝒜) ↔
      ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsWCSStarNetwork 𝒜 :=
  ⟨fun ⟨𝒜, hcnt, h𝒜⟩ ↦ ⟨𝒜, hcnt, h𝒜.isWCSStarNetwork⟩,
    fun ⟨𝒜, hcnt, h𝒜⟩ ↦ ⟨𝒜, hcnt, h𝒜.isKNetwork_of_countable hcnt⟩⟩

end GeneralizedNetworks

end TopologicalSpace

/-! ### Inducing pullback and homeomorphism transfer for generalized networks -/

namespace Topology.IsInducing

section NetworkPullback

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Pulling back a $k$-network along a topological inducing map yields a $k$-network on the
domain. -/
theorem isKNetwork_preimage (hf : IsInducing f) {𝒜 : Set (Set Y)}
    (h𝒜 : TopologicalSpace.IsKNetwork 𝒜) :
    TopologicalSpace.IsKNetwork ((Set.preimage f) '' 𝒜) := by
  rw [TopologicalSpace.isKNetwork_iff]
  intro K U hK hUo hKU
  obtain ⟨V, hVo, rfl⟩ := hf.isOpen_iff.mp hUo
  obtain ⟨ℱ, hℱ𝒜, hℱfin, hKℱ, hℱV⟩ :=
    h𝒜 (hK.image hf.continuous) hVo (image_subset_iff.mpr hKU)
  refine ⟨(Set.preimage f) '' ℱ, image_mono hℱ𝒜, hℱfin.image _, ?_, ?_⟩
  · intro x hx
    rw [sUnion_image]
    obtain ⟨P, hPℱ, hfxP⟩ := mem_sUnion.mp (hKℱ (mem_image_of_mem f hx))
    exact mem_biUnion hPℱ hfxP
  · rintro x ⟨_, ⟨P, hPℱ, rfl⟩, hxP⟩
    exact hℱV (mem_sUnion_of_mem hxP hPℱ)

/-- Pulling back a $cs$-network along a topological inducing map yields a $cs$-network on the
domain. -/
theorem isCSNetwork_preimage (hf : IsInducing f) {𝒜 : Set (Set Y)}
    (h𝒜 : TopologicalSpace.IsCSNetwork 𝒜) :
    TopologicalSpace.IsCSNetwork ((Set.preimage f) '' 𝒜) := by
  rw [TopologicalSpace.isCSNetwork_iff]
  intro u x U hu hU
  rw [hf.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.mp hU
  obtain ⟨P, hP𝒜, N, hfxP, hN, hPV⟩ := h𝒜 ((hf.continuous.tendsto x).comp hu) hV
  exact ⟨f ⁻¹' P, mem_image_of_mem _ hP𝒜, N, hfxP, fun n hn ↦ hN n hn,
    (preimage_mono hPV).trans hVU⟩

/-- Pulling back a $wcs^*$-network along a topological inducing map yields a $wcs^*$-network on
the domain. -/
theorem isWCSStarNetwork_preimage (hf : IsInducing f) {𝒜 : Set (Set Y)}
    (h𝒜 : TopologicalSpace.IsWCSStarNetwork 𝒜) :
    TopologicalSpace.IsWCSStarNetwork ((Set.preimage f) '' 𝒜) := by
  rw [TopologicalSpace.isWCSStarNetwork_iff]
  intro u x U hu hU
  rw [hf.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.mp hU
  obtain ⟨P, hP𝒜, φ, hφ, hmem, hPV⟩ := h𝒜 ((hf.continuous.tendsto x).comp hu) hV
  exact ⟨f ⁻¹' P, mem_image_of_mem _ hP𝒜, φ, hφ, fun k ↦ hmem k,
    (preimage_mono hPV).trans hVU⟩

end NetworkPullback

end Topology.IsInducing

namespace TopologicalSpace

section SubtypePullback

variable {X : Type u} [TopologicalSpace X]

/-- Restricting a $k$-network on $X$ to any subspace $S \subseteq X$ yields a $k$-network on
$S$. -/
theorem isKNetwork_preimage_subtype {𝒜 : Set (Set X)} (h𝒜 : IsKNetwork 𝒜) (S : Set X) :
    IsKNetwork ((Set.preimage (Subtype.val : S → X)) '' 𝒜) :=
  IsInducing.subtypeVal.isKNetwork_preimage h𝒜

/-- Restricting a $cs$-network on $X$ to any subspace $S \subseteq X$ yields a $cs$-network on
$S$. -/
theorem isCSNetwork_preimage_subtype {𝒜 : Set (Set X)} (h𝒜 : IsCSNetwork 𝒜) (S : Set X) :
    IsCSNetwork ((Set.preimage (Subtype.val : S → X)) '' 𝒜) :=
  IsInducing.subtypeVal.isCSNetwork_preimage h𝒜

/-- Restricting a $wcs^*$-network on $X$ to any subspace $S \subseteq X$ yields a
$wcs^*$-network on $S$. -/
theorem isWCSStarNetwork_preimage_subtype {𝒜 : Set (Set X)} (h𝒜 : IsWCSStarNetwork 𝒜)
    (S : Set X) : IsWCSStarNetwork ((Set.preimage (Subtype.val : S → X)) '' 𝒜) :=
  IsInducing.subtypeVal.isWCSStarNetwork_preimage h𝒜

end SubtypePullback

end TopologicalSpace

namespace Homeomorph

section NetworkTransfer

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private lemma setImage_eq_preimage_symm (e : X ≃ₜ Y) :
    (Set.image e : Set X → Set Y) = Set.preimage e.symm :=
  funext e.image_eq_preimage_symm

private lemma setImage_symm_image (e : X ≃ₜ Y) (𝒜 : Set (Set X)) :
    (Set.image e.symm) '' ((Set.image e) '' 𝒜) = 𝒜 := by
  rw [← image_comp, (by ext s; simp : (Set.image e.symm ∘ Set.image e) = id), image_id]

/-- Direct image under a homeomorphism maps a $k$-network to a $k$-network. -/
theorem isKNetwork_image (e : X ≃ₜ Y) {𝒜 : Set (Set X)} (h𝒜 : TopologicalSpace.IsKNetwork 𝒜) :
    TopologicalSpace.IsKNetwork ((Set.image e) '' 𝒜) :=
  setImage_eq_preimage_symm e ▸ e.symm.isInducing.isKNetwork_preimage h𝒜

/-- Under a homeomorphism $e : X \simeq_t Y$, `(Set.image e) '' 𝒜` is a $k$-network on $Y$ if and
only if $\mathcal{A}$ is a $k$-network on $X$. -/
theorem isKNetwork_image_iff (e : X ≃ₜ Y) {𝒜 : Set (Set X)} :
    TopologicalSpace.IsKNetwork ((Set.image e) '' 𝒜) ↔ TopologicalSpace.IsKNetwork 𝒜 :=
  ⟨fun h ↦ setImage_symm_image e 𝒜 ▸ e.symm.isKNetwork_image h, e.isKNetwork_image⟩

/-- Direct image under a homeomorphism maps a $cs$-network to a $cs$-network. -/
theorem isCSNetwork_image (e : X ≃ₜ Y) {𝒜 : Set (Set X)} (h𝒜 : TopologicalSpace.IsCSNetwork 𝒜) :
    TopologicalSpace.IsCSNetwork ((Set.image e) '' 𝒜) :=
  setImage_eq_preimage_symm e ▸ e.symm.isInducing.isCSNetwork_preimage h𝒜

/-- Under a homeomorphism $e : X \simeq_t Y$, `(Set.image e) '' 𝒜` is a $cs$-network on $Y$ if
and only if $\mathcal{A}$ is a $cs$-network on $X$. -/
theorem isCSNetwork_image_iff (e : X ≃ₜ Y) {𝒜 : Set (Set X)} :
    TopologicalSpace.IsCSNetwork ((Set.image e) '' 𝒜) ↔ TopologicalSpace.IsCSNetwork 𝒜 :=
  ⟨fun h ↦ setImage_symm_image e 𝒜 ▸ e.symm.isCSNetwork_image h, e.isCSNetwork_image⟩

/-- Direct image under a homeomorphism maps a $wcs^*$-network to a $wcs^*$-network. -/
theorem isWCSStarNetwork_image (e : X ≃ₜ Y) {𝒜 : Set (Set X)}
    (h𝒜 : TopologicalSpace.IsWCSStarNetwork 𝒜) :
    TopologicalSpace.IsWCSStarNetwork ((Set.image e) '' 𝒜) :=
  setImage_eq_preimage_symm e ▸ e.symm.isInducing.isWCSStarNetwork_preimage h𝒜

/-- Under a homeomorphism $e : X \simeq_t Y$, `(Set.image e) '' 𝒜` is a $wcs^*$-network on $Y$ if
and only if $\mathcal{A}$ is a $wcs^*$-network on $X$. -/
theorem isWCSStarNetwork_image_iff (e : X ≃ₜ Y) {𝒜 : Set (Set X)} :
    TopologicalSpace.IsWCSStarNetwork ((Set.image e) '' 𝒜) ↔
      TopologicalSpace.IsWCSStarNetwork 𝒜 :=
  ⟨fun h ↦ setImage_symm_image e 𝒜 ▸ e.symm.isWCSStarNetwork_image h, e.isWCSStarNetwork_image⟩

end NetworkTransfer

end Homeomorph

/-! ### 2. Cosmic Spaces and $\aleph_0$-Spaces -/

namespace TopologicalSpace

section CosmicAndAleph0

/-- A topological space $X$ is a *cosmic space* (Michael 1966) if $X$ is regular (using Mathlib's
`RegularSpace`, without assuming `T0Space` or `T2Space`) and admits a countable topological
network. -/
def IsCosmicSpace (X : Type*) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩

lemma isCosmicSpace_def (X : Type*) [TopologicalSpace X] :
    IsCosmicSpace X =
      (RegularSpace X ∧ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩) := by rfl

theorem isCosmicSpace_iff {X : Type*} [TopologicalSpace X] :
    IsCosmicSpace X ↔
      RegularSpace X ∧ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩 := by rfl

/-- A topological space $X$ is an *$\aleph_0$-space* (Michael 1966) if $X$ is regular (using
Mathlib's `RegularSpace`, without assuming `T0Space` or `T2Space`) and admits a countable
$k$-network. -/
def IsAleph0Space (X : Type*) [TopologicalSpace X] : Prop :=
  RegularSpace X ∧ ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsKNetwork 𝒜

lemma isAleph0Space_def (X : Type*) [TopologicalSpace X] :
    IsAleph0Space X = (RegularSpace X ∧ ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsKNetwork 𝒜) := by rfl

theorem isAleph0Space_iff {X : Type*} [TopologicalSpace X] :
    IsAleph0Space X ↔ RegularSpace X ∧ ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsKNetwork 𝒜 := by rfl

/-- Every $\aleph_0$-space is a cosmic space. -/
theorem IsAleph0Space.isCosmicSpace {X : Type u} [TopologicalSpace X] (hX : IsAleph0Space X) :
    IsCosmicSpace X :=
  let ⟨hreg, 𝒜, hcnt, h𝒜⟩ := hX
  ⟨hreg, 𝒜, hcnt, h𝒜.isTopologicalNetwork⟩

/-- Every cosmic space is regular. -/
theorem IsCosmicSpace.regularSpace {X : Type u} [TopologicalSpace X] (hX : IsCosmicSpace X) :
    RegularSpace X :=
  hX.1

/-- Every $\aleph_0$-space is regular. -/
theorem IsAleph0Space.regularSpace {X : Type u} [TopologicalSpace X] (hX : IsAleph0Space X) :
    RegularSpace X :=
  hX.1

/-- Guthrie's characterization: a Hausdorff space $X$ is an $\aleph_0$-space if and only if $X$ is
regular and admits a countable $cs$-network. -/
theorem isAleph0Space_iff_exists_countable_isCSNetwork {X : Type u} [TopologicalSpace X]
    [T2Space X] :
    IsAleph0Space X ↔ RegularSpace X ∧ ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsCSNetwork 𝒜 := by
  rw [isAleph0Space_iff, exists_countable_isKNetwork_iff_exists_countable_isCSNetwork]

/-- A Hausdorff space $X$ is an $\aleph_0$-space if and only if $X$ is regular and admits a
countable $wcs^*$-network. -/
theorem isAleph0Space_iff_exists_countable_isWCSStarNetwork {X : Type u} [TopologicalSpace X]
    [T2Space X] :
    IsAleph0Space X ↔ RegularSpace X ∧ ∃ 𝒜 : Set (Set X), 𝒜.Countable ∧ IsWCSStarNetwork 𝒜 := by
  rw [isAleph0Space_iff, exists_countable_isKNetwork_iff_exists_countable_isWCSStarNetwork]

/-- Every separable metrizable space is an $\aleph_0$-space. -/
theorem isAleph0Space_of_separableSpace_metrizableSpace (X : Type u) [TopologicalSpace X]
    [SeparableSpace X] [MetrizableSpace X] : IsAleph0Space X := by
  let _ : MetricSpace X := metrizableSpaceMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨ℬ, hℬcnt, -, hℬ⟩ := exists_countable_basis X
  exact ⟨inferInstance, ℬ, hℬcnt, hℬ.isKNetwork⟩

/-- Every topological space admitting a countable topological network is separable. -/
theorem separableSpace_of_countable_isTopologicalNetwork {X : Type u} [TopologicalSpace X]
    {𝒩 : Set (Set X)} (hcnt : 𝒩.Countable) (h𝒩 : IsTopologicalNetwork 𝒩) :
    SeparableSpace X := by
  classical
  let 𝒩' : Set (Set X) := {N ∈ 𝒩 | N.Nonempty}
  have : Countable 𝒩' := (hcnt.mono (sep_subset _ _)).to_subtype
  let pt : 𝒩' → X := fun N ↦ N.2.2.choose
  refine ⟨⟨range pt, countable_range pt, dense_iff_inter_open.mpr fun U hUo ⟨x, hxU⟩ ↦ ?_⟩⟩
  obtain ⟨N, hN𝒩, hxN, hNU⟩ := h𝒩.exists_mem_subset hUo hxU
  let N₀ : 𝒩' := ⟨N, hN𝒩, ⟨x, hxN⟩⟩
  exact ⟨pt N₀, hNU N₀.2.2.choose_spec, ⟨N₀, rfl⟩⟩

/-- Every cosmic space is separable. -/
theorem IsCosmicSpace.separableSpace {X : Type u} [TopologicalSpace X] (hX : IsCosmicSpace X) :
    SeparableSpace X :=
  let ⟨_, _, hcnt, h𝒩⟩ := hX
  separableSpace_of_countable_isTopologicalNetwork hcnt h𝒩

/-- Every $\aleph_0$-space is separable. -/
theorem IsAleph0Space.separableSpace {X : Type u} [TopologicalSpace X] (hX : IsAleph0Space X) :
    SeparableSpace X :=
  hX.isCosmicSpace.separableSpace

/-- Every topological space admitting a countable topological network is Lindelöf. -/
theorem lindelofSpace_of_countable_isTopologicalNetwork {X : Type u} [TopologicalSpace X]
    {𝒩 : Set (Set X)} (hcnt : 𝒩.Countable) (h𝒩 : IsTopologicalNetwork 𝒩) :
    LindelofSpace X := by
  classical
  refine ⟨isLindelof_iff_countable_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
  let 𝒩' : Set (Set X) := {N ∈ 𝒩 | ∃ i : ι, N ⊆ U i}
  have : Countable 𝒩' := (hcnt.mono (sep_subset _ _)).to_subtype
  let idx : 𝒩' → ι := fun N ↦ N.2.2.choose
  refine ⟨range idx, countable_range idx, fun x _ ↦ ?_⟩
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov (mem_univ x))
  obtain ⟨N, hN𝒩, hxN, hNU⟩ := h𝒩.exists_mem_subset (hUo i) hxi
  let N₀ : 𝒩' := ⟨N, hN𝒩, ⟨i, hNU⟩⟩
  exact mem_biUnion ⟨N₀, rfl⟩ (N₀.2.2.choose_spec hxN)

/-- Every cosmic space is Lindelöf. -/
theorem IsCosmicSpace.lindelofSpace {X : Type u} [TopologicalSpace X] (hX : IsCosmicSpace X) :
    LindelofSpace X :=
  let ⟨_, _, hcnt, h𝒩⟩ := hX
  lindelofSpace_of_countable_isTopologicalNetwork hcnt h𝒩

/-- Every $\aleph_0$-space is Lindelöf. -/
theorem IsAleph0Space.lindelofSpace {X : Type u} [TopologicalSpace X] (hX : IsAleph0Space X) :
    LindelofSpace X :=
  hX.isCosmicSpace.lindelofSpace

/-- Every regular Lindelöf space is paracompact (Morita). -/
theorem paracompactSpace_of_regularSpace_lindelofSpace (X : Type u) [TopologicalSpace X]
    [RegularSpace X] [LindelofSpace X] : ParacompactSpace X := by
  refine paracompactSpace_iff_sigmaLocallyFinite_open_refinement.mpr fun α U hUo hUcov ↦ ?_
  obtain ⟨s, hscnt, hsU⟩ :=
    LindelofSpace.isLindelof_univ.elim_countable_subcover U hUo (hUcov.symm ▸ Subset.rfl)
  have : Countable s := hscnt.to_subtype
  refine ⟨s, fun b ↦ U b.1, fun b ↦ hUo b.1, ?_, isSigmaLocallyFinite_of_countable _,
    fun b ↦ ⟨b.1, Subset.rfl⟩⟩
  ext x
  simpa using hsU (mem_univ x)

/-- Every cosmic space is paracompact. -/
theorem IsCosmicSpace.paracompactSpace {X : Type u} [TopologicalSpace X] (hX : IsCosmicSpace X) :
    ParacompactSpace X := by
  have : RegularSpace X := hX.regularSpace
  have : LindelofSpace X := hX.lindelofSpace
  exact paracompactSpace_of_regularSpace_lindelofSpace X

/-- Every $\aleph_0$-space is paracompact. -/
theorem IsAleph0Space.paracompactSpace {X : Type u} [TopologicalSpace X] (hX : IsAleph0Space X) :
    ParacompactSpace X :=
  hX.isCosmicSpace.paracompactSpace

/-- Every subspace of a cosmic space is a cosmic space. -/
theorem IsCosmicSpace.subtype {X : Type u} [TopologicalSpace X] (hX : IsCosmicSpace X)
    (S : Set X) : IsCosmicSpace S := by
  obtain ⟨hreg, 𝒩, hcnt, h𝒩⟩ := hX
  exact ⟨IsInducing.subtypeVal.regularSpace,
    (Set.preimage (Subtype.val : S → X)) '' 𝒩, hcnt.image _,
    h𝒩.preimage_isInducing IsInducing.subtypeVal⟩

/-- Every subspace of an $\aleph_0$-space is an $\aleph_0$-space. -/
theorem IsAleph0Space.subtype {X : Type u} [TopologicalSpace X] (hX : IsAleph0Space X)
    (S : Set X) : IsAleph0Space S := by
  obtain ⟨hreg, 𝒜, hcnt, h𝒜⟩ := hX
  exact ⟨IsInducing.subtypeVal.regularSpace,
    (Set.preimage (Subtype.val : S → X)) '' 𝒜, hcnt.image _,
    isKNetwork_preimage_subtype h𝒜 S⟩

/-- If $X = \bigcup_{i \in \iota} U_i$ is an open cover and each subspace $U_i$ carries a
$cs$-network $\mathcal{A}_i$, then pushing forward and taking the union over $i$ yields a
$cs$-network on $X$. -/
theorem isCSNetwork_iUnion_image_of_isOpen_cover {X : Type u} [TopologicalSpace X] {ι : Type v}
    {U : ι → Set X} {𝒜 : ∀ i, Set (Set (U i))} (hUo : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) (h𝒜 : ∀ i, IsCSNetwork (𝒜 i)) :
    IsCSNetwork (⋃ i : ι, (fun P : Set (U i) ↦ (Subtype.val '' P : Set X)) '' 𝒜 i) := by
  intro u x W hu hW
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hu.eventually ((hUo i).mem_nhds hxi))
  let v : ℕ → U i := fun k ↦ ⟨u (k + N₀), hN₀ (k + N₀) (Nat.le_add_left N₀ k)⟩
  have hv : Tendsto v atTop (𝓝 ⟨x, hxi⟩) :=
    IsInducing.subtypeVal.tendsto_nhds_iff.mpr (hu.comp (tendsto_add_atTop_nat N₀))
  have hWi : (Subtype.val : U i → X) ⁻¹' W ∈ 𝓝 (⟨x, hxi⟩ : U i) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW
  obtain ⟨P, hP𝒜, N₁, hxP, hN₁, hPW⟩ := h𝒜 i hv hWi
  refine ⟨Subtype.val '' P, mem_iUnion.mpr ⟨i, ⟨P, hP𝒜, rfl⟩⟩, N₁ + N₀, ⟨⟨x, hxi⟩, hxP, rfl⟩,
    fun n hn ↦ ?_, image_subset_iff.mpr hPW⟩
  have hge : N₁ ≤ n - N₀ := Nat.le_sub_of_add_le hn
  have hmem : (v (n - N₀) : X) ∈ Subtype.val '' P := ⟨v (n - N₀), hN₁ (n - N₀) hge, rfl⟩
  simpa [v, Nat.sub_add_cancel (le_trans (Nat.le_add_left N₀ N₁) hn)] using hmem

/-- If $X$ is covered by a pairwise disjoint open family $(U_i)_{i \in \iota}$ of regular
subspaces, then $X$ is regular. -/
theorem regularSpace_of_disjoint_open_cover {X : Type u} [TopologicalSpace X] {ι : Type v}
    {U : ι → Set X} (hUo : ∀ i, IsOpen (U i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hcov : ⋃ i, U i = univ)
    (hreg : ∀ i, RegularSpace (U i)) : RegularSpace X := by
  have hUcl : ∀ i, IsClosed (U i) := fun i ↦ by
    rw [← isOpen_compl_iff]
    have hcompl : (U i)ᶜ = ⋃ (j : ι) (_ : j ≠ i), U j := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      refine ⟨fun hnot ↦ ?_, fun ⟨j, hji, hxj⟩ hxi ↦
        Set.disjoint_left.mp (hdisj j i hji) hxj hxi⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
      exact ⟨j, fun hji ↦ hnot (hji ▸ hxj), hxj⟩
    exact hcompl ▸ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hUo j
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ x)
  have hsi : (Subtype.val : U i → X) ⁻¹' s ∈ 𝓝 (⟨x, hxi⟩ : U i) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hs
  obtain ⟨t, ht_nhds, ht_cl, ht_sub⟩ :=
    @exists_mem_nhds_isClosed_subset (U i) _ (hreg i) ⟨x, hxi⟩ _ hsi
  exact ⟨Subtype.val '' t, ((hUo i).isOpenEmbedding_subtypeVal.image_mem_nhds).mpr ht_nhds,
    (hUcl i).isClosedEmbedding_subtypeVal.isClosedMap t ht_cl, image_subset_iff.mpr ht_sub⟩

/-- If a regular space $X$ is covered by countably many cosmic subspaces, then $X$ is cosmic. -/
theorem isCosmicSpace_of_countable_cover {X : Type u} [TopologicalSpace X] [RegularSpace X]
    {ι : Type v} [Countable ι] {S : ι → Set X} (hcov : ⋃ i, S i = univ)
    (hS : ∀ i, IsCosmicSpace (S i)) : IsCosmicSpace X :=
  ⟨inferInstance,
    exists_countable_isTopologicalNetwork_of_countable_iUnion (fun i ↦ (hS i).2) hcov⟩

/-- If $X$ is covered by countably many pairwise disjoint open cosmic subspaces, then $X$ is
cosmic (without assuming ambient regularity beforehand). -/
theorem isCosmicSpace_of_countable_disjoint_open_cover {X : Type u} [TopologicalSpace X]
    {ι : Type v} [Countable ι] {U : ι → Set X} (hUo : ∀ i, IsOpen (U i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hcov : ⋃ i, U i = univ)
    (hU : ∀ i, IsCosmicSpace (U i)) : IsCosmicSpace X := by
  have : RegularSpace X :=
    regularSpace_of_disjoint_open_cover hUo hdisj hcov fun i ↦ (hU i).regularSpace
  exact isCosmicSpace_of_countable_cover hcov hU

/-- If a regular Hausdorff space $X$ is covered by countably many open $\aleph_0$-subspaces, then
$X$ is an $\aleph_0$-space. -/
theorem isAleph0Space_of_countable_open_cover {X : Type u} [TopologicalSpace X]
    [RegularSpace X] [T2Space X] {ι : Type v} [Countable ι] {U : ι → Set X}
    (hUo : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (hU : ∀ i, IsAleph0Space (U i)) :
    IsAleph0Space X := by
  rw [isAleph0Space_iff_exists_countable_isCSNetwork]
  refine ⟨inferInstance, ?_⟩
  have hcs : ∀ i, ∃ 𝒜 : Set (Set (U i)), 𝒜.Countable ∧ IsCSNetwork 𝒜 := fun i ↦
    exists_countable_isCSNetwork_of_exists_countable_isKNetwork (hU i).2
  choose 𝒜 h𝒜cnt h𝒜 using hcs
  exact ⟨⋃ i : ι, (fun P : Set (U i) ↦ (Subtype.val '' P : Set X)) '' 𝒜 i,
    countable_iUnion fun i ↦ (h𝒜cnt i).image _,
    isCSNetwork_iUnion_image_of_isOpen_cover hUo hcov h𝒜⟩

end CosmicAndAleph0

end TopologicalSpace

namespace Topology.IsInducing

section CosmicPullback

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Pulling back cosmicity along a topological inducing map. -/
theorem isCosmicSpace (hf : IsInducing f) (hY : TopologicalSpace.IsCosmicSpace Y) :
    TopologicalSpace.IsCosmicSpace X := by
  obtain ⟨hreg, 𝒩, hcnt, h𝒩⟩ := hY
  exact ⟨hf.regularSpace, (Set.preimage f) '' 𝒩, hcnt.image _, h𝒩.preimage_isInducing hf⟩

/-- Pulling back the $\aleph_0$-space property along a topological inducing map. -/
theorem isAleph0Space (hf : IsInducing f) (hY : TopologicalSpace.IsAleph0Space Y) :
    TopologicalSpace.IsAleph0Space X := by
  obtain ⟨hreg, 𝒜, hcnt, h𝒜⟩ := hY
  exact ⟨hf.regularSpace, (Set.preimage f) '' 𝒜, hcnt.image _, hf.isKNetwork_preimage h𝒜⟩

end CosmicPullback

end Topology.IsInducing

namespace Homeomorph

section CosmicTransfer

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Cosmicity is invariant under homeomorphisms. -/
theorem isCosmicSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsCosmicSpace X ↔ TopologicalSpace.IsCosmicSpace Y :=
  ⟨e.symm.isInducing.isCosmicSpace, e.isInducing.isCosmicSpace⟩

/-- The $\aleph_0$-space property is invariant under homeomorphisms. -/
theorem isAleph0Space_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsAleph0Space X ↔ TopologicalSpace.IsAleph0Space Y :=
  ⟨e.symm.isInducing.isAleph0Space, e.isInducing.isAleph0Space⟩

end CosmicTransfer

end Homeomorph

/-! ### 3. Point-Countable and Star-Countable Families, Burke's Lemma, and Lin's Lemma -/

namespace TopologicalSpace

section PointAndStarCountableSetFamilies

variable {X : Type u}

/-- A family $\mathcal{A}$ of subsets of $X$ is *point-countable* if every point $x \in X$ belongs
to at most countably many members of $\mathcal{A}$. -/
def IsPointCountable (𝒜 : Set (Set X)) : Prop :=
  ∀ x : X, {P ∈ 𝒜 | x ∈ P}.Countable

lemma isPointCountable_def (𝒜 : Set (Set X)) :
    IsPointCountable 𝒜 = (∀ x : X, {P ∈ 𝒜 | x ∈ P}.Countable) := by rfl

theorem isPointCountable_iff {𝒜 : Set (Set X)} :
    IsPointCountable 𝒜 ↔ ∀ x : X, {P ∈ 𝒜 | x ∈ P}.Countable := by rfl

/-- A family $\mathcal{A}$ of subsets of $X$ is *star-countable* if every member
$P \in \mathcal{A}$ intersects at most countably many members of $\mathcal{A}$. -/
def IsStarCountable (𝒜 : Set (Set X)) : Prop :=
  ∀ P ∈ 𝒜, {Q ∈ 𝒜 | (P ∩ Q).Nonempty}.Countable

lemma isStarCountable_def (𝒜 : Set (Set X)) :
    IsStarCountable 𝒜 = (∀ P ∈ 𝒜, {Q ∈ 𝒜 | (P ∩ Q).Nonempty}.Countable) := by rfl

theorem isStarCountable_iff {𝒜 : Set (Set X)} :
    IsStarCountable 𝒜 ↔ ∀ P ∈ 𝒜, {Q ∈ 𝒜 | (P ∩ Q).Nonempty}.Countable := by rfl

/-- Downward monotonicity of `TopologicalSpace.IsPointCountable` under family inclusion. -/
theorem IsPointCountable.mono {𝒜 ℬ : Set (Set X)} (hℬ : IsPointCountable ℬ) (hsub : 𝒜 ⊆ ℬ) :
    IsPointCountable 𝒜 := fun x ↦ by
  have h : {P ∈ 𝒜 | x ∈ P} ⊆ {P ∈ ℬ | x ∈ P} := fun _ ⟨hP, hx⟩ ↦ ⟨hsub hP, hx⟩
  exact (hℬ x).mono h

/-- Downward monotonicity of `TopologicalSpace.IsStarCountable` under family inclusion. -/
theorem IsStarCountable.mono {𝒜 ℬ : Set (Set X)} (hℬ : IsStarCountable ℬ) (hsub : 𝒜 ⊆ ℬ) :
    IsStarCountable 𝒜 := fun P hP ↦ by
  have h : {Q ∈ 𝒜 | (P ∩ Q).Nonempty} ⊆ {Q ∈ ℬ | (P ∩ Q).Nonempty} :=
    fun _ ⟨hQ, hne⟩ ↦ ⟨hsub hQ, hne⟩
  exact (hℬ P (hsub hP)).mono h

/-- Every star-countable family of subsets of $X$ is point-countable. -/
theorem IsStarCountable.isPointCountable {𝒜 : Set (Set X)} (h𝒜 : IsStarCountable 𝒜) :
    IsPointCountable 𝒜 := by
  intro x
  rcases {P ∈ 𝒜 | x ∈ P}.eq_empty_or_nonempty with he | ⟨P₀, hP₀𝒜, hxP₀⟩
  · exact he ▸ countable_empty
  · have h : {P ∈ 𝒜 | x ∈ P} ⊆ {Q ∈ 𝒜 | (P₀ ∩ Q).Nonempty} :=
      fun _ ⟨hQ, hxQ⟩ ↦ ⟨hQ, ⟨x, hxP₀, hxQ⟩⟩
    exact (h𝒜 P₀ hP₀𝒜).mono h

/-- **Burke's decomposition lemma** (1984): every star-countable family $\mathcal{A}$ of subsets
of $X$ decomposes as $\mathcal{A} = \bigcup_{\alpha \in \Lambda} \mathcal{Q}_\alpha$ where each
$\mathcal{Q}_\alpha$ is countable and the unions $\bigcup \mathcal{Q}_\alpha$ are pairwise
disjoint for distinct indices. -/
theorem IsStarCountable.exists_countable_disjoint_decomposition {𝒜 : Set (Set X)}
    (h𝒜 : IsStarCountable 𝒜) :
    ∃ (Λ : Type u) (𝒬 : Λ → Set (Set X)),
      𝒜 = ⋃ α, 𝒬 α ∧ (∀ α, (𝒬 α).Countable) ∧
        ∀ α β, α ≠ β → Disjoint (⋃₀ 𝒬 α) (⋃₀ 𝒬 β) := by
  classical
  let 𝒜pos : Set (Set X) := {P ∈ 𝒜 | P.Nonempty}
  let adj : 𝒜pos → 𝒜pos → Prop := fun A B ↦ ((A : Set X) ∩ (B : Set X)).Nonempty
  have hrel_symm : ∀ {A B : 𝒜pos}, Relation.ReflTransGen adj A B →
      Relation.ReflTransGen adj B A := by
    intro A B h
    induction h with
    | refl => exact .refl
    | tail _ hCB ih =>
      obtain ⟨x, hxC, hxB⟩ := hCB
      exact (Relation.ReflTransGen.single ⟨x, hxB, hxC⟩).trans ih
  let s : Setoid 𝒜pos :=
    ⟨Relation.ReflTransGen adj,
      ⟨fun _ ↦ .refl, fun h ↦ hrel_symm h, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  let Q := Quotient s
  let 𝒬pos : Q → Set (Set X) := fun c ↦ Subtype.val '' (Quotient.mk s ⁻¹' {c})
  have h𝒬pos_cnt : ∀ c : Q, (𝒬pos c).Countable := fun c ↦
    Quotient.inductionOn c fun A₀ ↦ by
      let step : ℕ → Set 𝒜pos := fun n ↦
        Nat.rec ({A₀} : Set 𝒜pos) (fun _ S ↦ ⋃ C ∈ S, {B : 𝒜pos | adj C B}) n
      have hstep_cnt : ∀ n : ℕ, (step n).Countable := fun n ↦ by
        induction n with
        | zero => exact countable_singleton A₀
        | succ _ ih =>
          refine ih.biUnion fun C _ ↦ ?_
          have hsub : {B : 𝒜pos | adj C B} ⊆
              Subtype.val ⁻¹' {P ∈ 𝒜 | ((C : Set X) ∩ P).Nonempty} :=
            fun B hCB ↦ ⟨B.2.1, hCB⟩
          exact ((h𝒜 C.1 C.2.1).preimage Subtype.val_injective).mono hsub
      have hpre_sub : Quotient.mk s ⁻¹' {Quotient.mk s A₀} ⊆ ⋃ n : ℕ, step n := by
        intro B hB
        have hrel : Relation.ReflTransGen adj A₀ B :=
          Quotient.exact (mem_singleton_iff.mp hB).symm
        clear hB
        induction hrel with
        | refl => exact mem_iUnion.mpr ⟨0, mem_singleton A₀⟩
        | tail _ hCB ih =>
          obtain ⟨n, hn⟩ := mem_iUnion.mp ih
          exact mem_iUnion.mpr ⟨n + 1, mem_biUnion hn hCB⟩
      exact ((countable_iUnion hstep_cnt).mono hpre_sub).image Subtype.val
  have h𝒬pos_disj : ∀ c₁ c₂ : Q, c₁ ≠ c₂ → Disjoint (⋃₀ 𝒬pos c₁) (⋃₀ 𝒬pos c₂) := by
    intro c₁ c₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨_, ⟨A₁, hA₁, rfl⟩, hxA₁⟩ := mem_sUnion.mp hx₁
    obtain ⟨_, ⟨A₂, hA₂, rfl⟩, hxA₂⟩ := mem_sUnion.mp hx₂
    have heq₁ : Quotient.mk s A₁ = c₁ := mem_singleton_iff.mp hA₁
    have heq₂ : Quotient.mk s A₂ = c₂ := mem_singleton_iff.mp hA₂
    exact heq₁ ▸ heq₂ ▸ Quotient.sound (Relation.ReflTransGen.single ⟨x, hxA₁, hxA₂⟩)
  have h𝒬pos_union : ⋃ c : Q, 𝒬pos c = 𝒜pos := by
    ext P
    simp only [mem_iUnion, 𝒬pos, mem_image, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, A, _, hAP⟩ ↦ hAP ▸ A.2,
      fun hP ↦ ⟨Quotient.mk s ⟨P, hP⟩, ⟨P, hP⟩, rfl, rfl⟩⟩
  by_cases hempty : (∅ : Set X) ∈ 𝒜
  · refine ⟨Option Q, fun o ↦ Option.elim o ({∅} : Set (Set X)) 𝒬pos, ?_, ?_, ?_⟩
    · ext P
      simp only [mem_iUnion, Option.exists, Option.elim, mem_singleton_iff]
      rw [show (∃ a : Q, P ∈ 𝒬pos a) ↔ P ∈ ⋃ a : Q, 𝒬pos a from mem_iUnion.symm, h𝒬pos_union]
      rcases P.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hempty⟩
      · exact ⟨fun hP ↦ Or.inr ⟨hP, hne⟩,
          fun h ↦ h.elim (fun he ↦ (hne.ne_empty he).elim) And.left⟩
    · rintro (_ | c)
      · exact countable_singleton ∅
      · exact h𝒬pos_cnt c
    · rintro (_ | c₁) (_ | c₂) hne
      · exact (hne rfl).elim
      · simp
      · simp
      · exact h𝒬pos_disj c₁ c₂ fun h ↦ hne (congr_arg some h)
  · refine ⟨Q, 𝒬pos, ?_, h𝒬pos_cnt, h𝒬pos_disj⟩
    rw [h𝒬pos_union]
    ext P
    refine ⟨fun hP ↦ ⟨hP, ?_⟩, fun hP ↦ hP.1⟩
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact (hempty hP).elim
    · exact hne

/-- A finite family $\mathcal{F}$ of subsets of $X$ is a *minimal finite cover* of $K \subseteq X$
if $\mathcal{F}$ is finite, $K \subseteq \bigcup \mathcal{F}$, and no proper subfamily of
$\mathcal{F}$ covers $K$. -/
def IsMinimalFiniteCover (K : Set X) (ℱ : Set (Set X)) : Prop :=
  ℱ.Finite ∧ K ⊆ ⋃₀ ℱ ∧ ∀ 𝒢 : Set (Set X), 𝒢 ⊆ ℱ → K ⊆ ⋃₀ 𝒢 → 𝒢 = ℱ

lemma isMinimalFiniteCover_def (K : Set X) (ℱ : Set (Set X)) :
    IsMinimalFiniteCover K ℱ =
      (ℱ.Finite ∧ K ⊆ ⋃₀ ℱ ∧ ∀ 𝒢 : Set (Set X), 𝒢 ⊆ ℱ → K ⊆ ⋃₀ 𝒢 → 𝒢 = ℱ) := by rfl

theorem isMinimalFiniteCover_iff {K : Set X} {ℱ : Set (Set X)} :
    IsMinimalFiniteCover K ℱ ↔
      ℱ.Finite ∧ K ⊆ ⋃₀ ℱ ∧ ∀ 𝒢 : Set (Set X), 𝒢 ⊆ ℱ → K ⊆ ⋃₀ 𝒢 → 𝒢 = ℱ := by rfl

/-- Every finite cover $\mathcal{F}$ of $K \subseteq X$ contains a minimal finite cover of $K$. -/
theorem exists_isMinimalFiniteCover_subset {K : Set X} {ℱ : Set (Set X)} (hfin : ℱ.Finite)
    (hcov : K ⊆ ⋃₀ ℱ) : ∃ ℱ₀ ⊆ ℱ, IsMinimalFiniteCover K ℱ₀ := by
  classical
  suffices ∀ s : Finset (Set X), K ⊆ ⋃₀ (s : Set (Set X)) →
      ∃ ℱ₀ ⊆ (s : Set (Set X)), IsMinimalFiniteCover K ℱ₀ by
    obtain ⟨s, rfl⟩ := hfin.exists_finset_coe
    exact this s hcov
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    by_cases hmin : ∀ t : Finset (Set X), t ⊂ s → ¬ (K ⊆ ⋃₀ (t : Set (Set X)))
    · refine ⟨(s : Set (Set X)), Subset.rfl, s.finite_toSet, hs, fun 𝒢 h𝒢sub h𝒢cov ↦ ?_⟩
      have h𝒢fin : 𝒢.Finite := s.finite_toSet.subset h𝒢sub
      obtain ⟨t, rfl⟩ := h𝒢fin.exists_finset_coe
      have hts : t ≤ s := Finset.coe_subset.mp h𝒢sub
      by_contra hne
      exact hmin t (lt_of_le_of_ne hts fun h ↦ hne (Finset.coe_inj.mpr h)) h𝒢cov
    · push Not at hmin
      obtain ⟨t, hts, htcov⟩ := hmin
      obtain ⟨ℱ₀, hℱ₀t, hℱ₀min⟩ := ih t hts htcov
      exact ⟨ℱ₀, hℱ₀t.trans (Finset.coe_subset.mpr hts.le), hℱ₀min⟩

/-- **Miščenko's lemma** (1962): for any family $\mathcal{A}$ of subsets of $X$ that is
point-countable on $K \subseteq X$, the collection of all minimal finite covers of $K$ formed by
members of $\mathcal{A}$ is countable. -/
theorem countable_minimal_finite_covers_of_pointCountableOn {𝒜 : Set (Set X)} {K : Set X}
    (hpt : ∀ x ∈ K, {P ∈ 𝒜 | x ∈ P}.Countable) :
    {ℱ : Set (Set X) | ℱ ⊆ 𝒜 ∧ IsMinimalFiniteCover K ℱ}.Countable := by
  classical
  let listSet : List (Set X) → Set (Set X) := fun L ↦ {P : Set X | P ∈ L}
  let nextPt : List (Set X) → Option {x : X // x ∈ K} := fun L ↦
    if h : (K \ ⋃₀ listSet L).Nonempty then some ⟨h.choose, h.choose_spec.1⟩ else none
  let tree : ℕ → Set (List (Set X)) := fun n ↦
    Nat.rec ({[]} : Set (List (Set X)))
      (fun _ T ↦ ⋃ L ∈ T,
        match nextPt L with
        | none => (∅ : Set (List (Set X)))
        | some p => (fun P : Set X ↦ P :: L) '' {P ∈ 𝒜 | p.1 ∈ P}) n
  have htree_cnt : ∀ n : ℕ, (tree n).Countable := fun n ↦ by
    induction n with
    | zero => exact countable_singleton []
    | succ n ih =>
      refine ih.biUnion fun L _ ↦ ?_
      cases nextPt L with
      | none => exact countable_empty
      | some p => exact (hpt p.1 p.2).image _
  have hreach : ∀ ℱ : Set (Set X), ℱ ⊆ 𝒜 → IsMinimalFiniteCover K ℱ →
      ∀ k : ℕ, ∀ L : List (Set X), L ∈ tree L.length → L.Nodup →
        L.length + k = ℱ.ncard → listSet L ⊆ ℱ →
          ∃ n : ℕ, ∃ L' ∈ tree n, listSet L' = ℱ := by
    intro ℱ hℱ𝒜 hmin k
    induction k with
    | zero =>
      intro L hLtree hLnodup hLlen hLsub
      refine ⟨L.length, L, hLtree, ?_⟩
      have heq : listSet L = (L.toFinset : Set (Set X)) := by ext P; simp [listSet]
      have hcard : (listSet L).ncard = ℱ.ncard := by
        rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hLnodup]
        omega
      exact Set.eq_of_subset_of_ncard_le hLsub (le_of_eq hcard.symm) hmin.1
    | succ k ih =>
      intro L hLtree hLnodup hLlen hLsub
      by_cases hcovL : K ⊆ ⋃₀ listSet L
      · exact ⟨L.length, L, hLtree, hmin.2.2 (listSet L) hLsub hcovL⟩
      · have hne : (K \ ⋃₀ listSet L).Nonempty :=
          nonempty_iff_ne_empty.mpr fun he ↦ hcovL (sdiff_eq_empty.mp he)
        have hnp : nextPt L = some ⟨hne.choose, hne.choose_spec.1⟩ :=
          dite_eq_left_of_eq_true (eq_true hne)
        obtain ⟨P, hPℱ, hxP⟩ := mem_sUnion.mp (hmin.2.1 hne.choose_spec.1)
        have hPL : P ∉ L := fun hmem ↦ hne.choose_spec.2 (mem_sUnion_of_mem hxP hmem)
        have hmem_next : P :: L ∈ tree (P :: L).length := by
          refine mem_biUnion hLtree ?_
          rw [hnp]
          exact ⟨P, ⟨hℱ𝒜 hPℱ, hxP⟩, rfl⟩
        refine ih (P :: L) hmem_next (List.nodup_cons.mpr ⟨hPL, hLnodup⟩) (by simp; omega) ?_
        rintro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQL
        · exact hPℱ
        · exact hLsub hQL
  refine Set.Countable.mono ?_ ((countable_iUnion htree_cnt).image listSet)
  rintro ℱ ⟨hℱ𝒜, hmin⟩
  obtain ⟨n, L', hL'tree, hL'eq⟩ :=
    hreach ℱ hℱ𝒜 hmin ℱ.ncard [] (by simp [tree]) List.nodup_nil (by simp) (by simp [listSet])
  exact ⟨L', mem_iUnion.mpr ⟨n, hL'tree⟩, hL'eq⟩

/-- **Miščenko's lemma** for point-countable families: if $\mathcal{A}$ is point-countable on $X$,
then for every $K \subseteq X$, the family of minimal finite covers of $K$ from $\mathcal{A}$ is
countable. -/
theorem IsPointCountable.countable_minimal_finite_covers {𝒜 : Set (Set X)}
    (hpt : IsPointCountable 𝒜) (K : Set X) :
    {ℱ : Set (Set X) | ℱ ⊆ 𝒜 ∧ IsMinimalFiniteCover K ℱ}.Countable :=
  countable_minimal_finite_covers_of_pointCountableOn fun x _ ↦ hpt x

end PointAndStarCountableSetFamilies

section StarCountableTopological

variable {X : Type u} [TopologicalSpace X]

/-- Every locally finite collection of open separable subsets of $X$ is star-countable. -/
theorem isStarCountable_of_locallyFinite_isOpen_separable {𝒜 : Set (Set X)}
    (hlf : LocallyFinite (fun P : 𝒜 ↦ (P : Set X))) (hopen : ∀ P ∈ 𝒜, IsOpen P)
    (hsep : ∀ P ∈ 𝒜, IsSeparable P) : IsStarCountable 𝒜 := by
  intro P hP
  obtain ⟨c, hccnt, hPcl⟩ := hsep P hP
  have hsub : {Q ∈ 𝒜 | (P ∩ Q).Nonempty} ⊆
      ⋃ z ∈ c, Subtype.val '' {Q : 𝒜 | z ∈ (Q : Set X)} := by
    rintro Q ⟨hQ𝒜, x, hxP, hxQ⟩
    obtain ⟨z, ⟨-, hzQ⟩, hzc⟩ :=
      mem_closure_iff.mp (hPcl hxP) (P ∩ Q) ((hopen P hP).inter (hopen Q hQ𝒜)) ⟨hxP, hxQ⟩
    exact mem_biUnion hzc ⟨⟨Q, hQ𝒜⟩, hzQ, rfl⟩
  exact Set.Countable.mono hsub
    (hccnt.biUnion fun z _ ↦ ((hlf.point_finite z).image Subtype.val).countable)

/-- Every locally finite collection of open subsets of $X$ that are separable spaces in the
subspace topology is star-countable. -/
theorem isStarCountable_of_locallyFinite_isOpen_separableSpace {𝒜 : Set (Set X)}
    (hlf : LocallyFinite (fun P : 𝒜 ↦ (P : Set X))) (hopen : ∀ P ∈ 𝒜, IsOpen P)
    (hsep : ∀ P : 𝒜, SeparableSpace P) : IsStarCountable 𝒜 := by
  refine isStarCountable_of_locallyFinite_isOpen_separable hlf hopen fun P hP ↦ ?_
  obtain ⟨D, hDcnt, hDdense⟩ := @SeparableSpace.exists_countable_dense P _ (hsep ⟨P, hP⟩)
  refine ⟨Subtype.val '' D, hDcnt.image _, fun x hxP ↦ ?_⟩
  rw [mem_closure_iff]
  intro W hWo hxW
  obtain ⟨y, hyW, hyD⟩ :=
    dense_iff_inter_open.mp hDdense (Subtype.val ⁻¹' W) (hWo.preimage continuous_subtype_val)
      ⟨⟨x, hxP⟩, hxW⟩
  exact ⟨y.1, hyW, ⟨y, hyD, rfl⟩⟩

/-- Every compact subset $K$ of a Hausdorff space $X$ admitting a point-countable $k$-network is
metrizable (and hence second-countable, first-countable, and sequential). -/
theorem isCompact_metrizableSpace_of_isPointCountable_isKNetwork [T2Space X] {𝒜 : Set (Set X)}
    (hpt : IsPointCountable 𝒜) (hk : IsKNetwork 𝒜) {K : Set X} (hK : IsCompact K) :
    MetrizableSpace K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ℳ : Set (Set (Set X)) := {ℱ : Set (Set X) | ℱ ⊆ 𝒜 ∧ IsMinimalFiniteCover K ℱ}
  have hℳcnt : ℳ.Countable := hpt.countable_minimal_finite_covers K
  let 𝒜₀ : Set (Set X) := ⋃₀ ℳ
  have h𝒜₀cnt : 𝒜₀.Countable := hℳcnt.sUnion fun ℱ hℱ ↦ hℱ.2.1.countable
  let 𝒩K : Set (Set K) := (Set.preimage (Subtype.val : K → X)) '' 𝒜₀
  have hnetK : IsTopologicalNetwork 𝒩K := by
    rw [isTopologicalNetwork_iff]
    intro U hUo x hxU
    obtain ⟨F, hFnhds, hFcl, hFU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
    let V : Set K := interior F
    have hxV : x ∈ V := mem_interior_iff_mem_nhds.mpr hFnhds
    obtain ⟨W₁, hW₁o, rfl⟩ := isOpen_induced_iff.mp hUo
    have hFcomp : IsCompact (Subtype.val '' F : Set X) :=
      hFcl.isCompact.image continuous_subtype_val
    obtain ⟨ℱ₁, hℱ₁𝒜, hℱ₁fin, hC₁ℱ₁, hℱ₁W₁⟩ :=
      hk hFcomp hW₁o (image_subset_iff.mpr hFU)
    have hVc_comp : IsCompact (Subtype.val '' (Vᶜ : Set K) : Set X) :=
      isOpen_interior.isClosed_compl.isCompact.image continuous_subtype_val
    have hx_not_Vc : (x : X) ∉ (Subtype.val '' (Vᶜ : Set K) : Set X) := by
      rintro ⟨y, hyVc, hyx⟩
      exact hyVc (Subtype.ext hyx ▸ hxV)
    obtain ⟨W₂, hW₂o, hVcW₂, hx_not_W₂⟩ :=
      exists_open_superset_notMem_of_isCompact hVc_comp hx_not_Vc
    obtain ⟨ℱ₂, hℱ₂𝒜, hℱ₂fin, hC₂ℱ₂, hℱ₂W₂⟩ := hk hVc_comp hW₂o hVcW₂
    have hKcov : K ⊆ ⋃₀ (ℱ₁ ∪ ℱ₂) := by
      intro z hzK
      rw [sUnion_union]
      by_cases hzV : (⟨z, hzK⟩ : K) ∈ V
      · exact Or.inl (hC₁ℱ₁ ⟨⟨z, hzK⟩, interior_subset hzV, rfl⟩)
      · exact Or.inr (hC₂ℱ₂ ⟨⟨z, hzK⟩, hzV, rfl⟩)
    obtain ⟨ℱ₀, hℱ₀sub, hℱ₀min⟩ :=
      exists_isMinimalFiniteCover_subset (hℱ₁fin.union hℱ₂fin) hKcov
    obtain ⟨P, hPℱ₀, hxP⟩ := mem_sUnion.mp (hℱ₀min.2.1 x.2)
    have hPℱ₁ : P ∈ ℱ₁ := by
      rcases hℱ₀sub hPℱ₀ with h1 | h2
      · exact h1
      · exact (hx_not_W₂ (hℱ₂W₂ (mem_sUnion_of_mem hxP h2))).elim
    have hP𝒜₀ : P ∈ 𝒜₀ := mem_sUnion_of_mem hPℱ₀ ⟨hℱ₀sub.trans (union_subset hℱ₁𝒜 hℱ₂𝒜), hℱ₀min⟩
    exact ⟨Subtype.val ⁻¹' P, mem_image_of_mem _ hP𝒜₀, hxP,
      preimage_mono (subset_sUnion_of_mem hPℱ₁ |>.trans hℱ₁W₁)⟩
  exact metrizableSpace_of_compactSpace_t2Space_of_isTopologicalNetwork hnetK (h𝒜₀cnt.image _)

/-- Every compact subset $K$ of a Hausdorff space $X$ admitting a point-countable $k$-network is
first-countable. -/
theorem isCompact_firstCountableTopology_of_isPointCountable_isKNetwork [T2Space X]
    {𝒜 : Set (Set X)} (hpt : IsPointCountable 𝒜) (hk : IsKNetwork 𝒜) {K : Set X}
    (hK : IsCompact K) : FirstCountableTopology K := by
  have : MetrizableSpace K := isCompact_metrizableSpace_of_isPointCountable_isKNetwork hpt hk hK
  exact inferInstance

/-- Every compact subset $K$ of a Hausdorff space $X$ admitting a point-countable $k$-network is a
sequential space. -/
theorem isCompact_sequentialSpace_of_isPointCountable_isKNetwork [T2Space X]
    {𝒜 : Set (Set X)} (hpt : IsPointCountable 𝒜) (hk : IsKNetwork 𝒜) {K : Set X}
    (hK : IsCompact K) : SequentialSpace K := by
  have : FirstCountableTopology K :=
    isCompact_firstCountableTopology_of_isPointCountable_isKNetwork hpt hk hK
  exact inferInstance

/-- Every compact Hausdorff sequential space is sequentially compact. -/
theorem seqCompactSpace_of_compactSpace_t2Space_sequentialSpace
    [CompactSpace X] [T2Space X] [SequentialSpace X] : SeqCompactSpace X := by
  classical
  refine ⟨fun u _ ↦ ?_⟩
  by_contra hfail
  have hsub_closed : ∀ S : Set X, S ⊆ range u → IsClosed S := by
    intro S hSu
    rw [← isSeqClosed_iff_isClosed]
    intro v z hvS hv_lim
    have hex : ∀ m : ℕ, ∃ k : ℕ, u k = v m := fun m ↦ hSu (hvS m)
    choose k hk using hex
    by_cases hbdd : ∃ M : ℕ, ∀ m : ℕ, k m ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      have hfin : (range k).Finite := (finite_Iic M).subset (range_subset_iff.mpr hM)
      obtain ⟨k₀, -, hinf⟩ := exists_infinite_fiber_of_finite_range hfin
      obtain ⟨m₀, hm₀⟩ := hinf.nonempty
      obtain ⟨ψ, hψ, hψmem⟩ := exists_strictMono_mem_of_infinite hinf
      have hconst : Tendsto (v ∘ ψ) atTop (𝓝 (u k₀)) := by
        have heq : v ∘ ψ = fun _ : ℕ ↦ u k₀ :=
          funext fun j ↦ (hk (ψ j)).symm.trans (congr_arg u (hψmem j))
        exact heq ▸ tendsto_const_nhds
      have hzeq : z = u k₀ := tendsto_nhds_unique (hv_lim.comp hψ.tendsto_atTop) hconst
      have hkm₀ : k m₀ = k₀ := hm₀
      exact hzeq ▸ hkm₀ ▸ hk m₀ ▸ hvS m₀
    · push Not at hbdd
      obtain ⟨r, hr, hkr⟩ := exists_strictMono_comp_of_forall_exists_gt hbdd
      have heq : u ∘ (k ∘ r) = v ∘ r := funext fun j ↦ hk (r j)
      exact (hfail ⟨z, mem_univ z, k ∘ r, hkr, heq ▸ hv_lim.comp hr.tendsto_atTop⟩).elim
  have hrange_comp : IsCompact (range u) := (hsub_closed (range u) Subset.rfl).isCompact
  let W : X → Set X := fun y ↦ (range u \ {y})ᶜ
  have hWo : ∀ y : X, IsOpen (W y) := fun y ↦
    (hsub_closed (range u \ {y}) sdiff_subset).isOpen_compl
  obtain ⟨t, hcov⟩ := hrange_comp.elim_finite_subcover W hWo fun y _ ↦
    mem_iUnion.mpr ⟨y, fun h ↦ h.2 rfl⟩
  have hrange_fin : (range u).Finite := by
    refine (t.finite_toSet.image id).subset fun z hz ↦ ?_
    obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp (hcov hz)
    have hzeq : z = y := by by_contra hne; exact hzy ⟨hz, hne⟩
    exact ⟨y, hyt, hzeq.symm⟩
  obtain ⟨y, -, hinf⟩ := exists_infinite_fiber_of_finite_range hrange_fin
  obtain ⟨φ, hφ, hφmem⟩ := exists_strictMono_mem_of_infinite hinf
  have heq : u ∘ φ = fun _ : ℕ ↦ y := funext fun j ↦ hφmem j
  exact hfail ⟨y, mem_univ y, φ, hφ, heq ▸ tendsto_const_nhds⟩

/-- **Lin's point-countable $wcs^*$-network lemma**: if $\mathcal{A}$ is a point-countable
$wcs^*$-network on a Hausdorff space $X$ in which every compact subset $K \subseteq X$ is a
sequential space, then $\mathcal{A}$ is a $k$-network on $X$. -/
theorem IsWCSStarNetwork.isKNetwork_of_isPointCountable_of_forall_isCompact_sequentialSpace
    [T2Space X] {𝒜 : Set (Set X)} (hwcs : IsWCSStarNetwork 𝒜) (hpt : IsPointCountable 𝒜)
    (hseq : ∀ K : Set X, IsCompact K → SequentialSpace K) : IsKNetwork 𝒜 := by
  classical
  intro K U hK hUo hKU
  by_contra hfail
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : SequentialSpace K := hseq K hK
  have : SeqCompactSpace K := seqCompactSpace_of_compactSpace_t2Space_sequentialSpace
  let 𝒬 : X → Set (Set X) := fun x ↦ {P ∈ 𝒜 | x ∈ P ∧ P ⊆ U}
  have h𝒬cnt : ∀ x : X, (𝒬 x).Countable := fun x ↦ by
    have h : 𝒬 x ⊆ {P ∈ 𝒜 | x ∈ P} := fun _ ⟨hP, hx, _⟩ ↦ ⟨hP, hx⟩
    exact (hpt x).mono h
  let enum : X → ℕ → Set X := fun x j ↦
    if hne : (𝒬 x).Nonempty then ((h𝒬cnt x).exists_eq_range hne).choose j else ∅
  have henum_surj : ∀ {x : X} {P : Set X}, P ∈ 𝒜 → x ∈ P → P ⊆ U → ∃ j : ℕ, enum x j = P := by
    intro x P hP𝒜 hxP hPU
    have hne : (𝒬 x).Nonempty := ⟨P, hP𝒜, hxP, hPU⟩
    have hmem : P ∈ range ((h𝒬cnt x).exists_eq_range hne).choose :=
      ((h𝒬cnt x).exists_eq_range hne).choose_spec ▸ ⟨hP𝒜, hxP, hPU⟩
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, (dite_eq_left_of_eq_true (eq_true hne)).trans hj⟩
  let buildℱ : ℕ → List X → Set (Set X) := fun n L ↦
    {P ∈ 𝒜 | P ⊆ U ∧ ∃ w ∈ L, ∃ j < n, P = enum w j}
  have hbuild_fin : ∀ (n : ℕ) (L : List X), (buildℱ n L).Finite := by
    intro n L
    refine ((L.toFinset ×ˢ Finset.range n).image fun p ↦ enum p.1 p.2).finite_toSet.subset ?_
    rintro P ⟨-, -, w, hwL, j, hjn, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(w, j), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hwL, Finset.mem_range.mpr hjn⟩, rfl⟩)
  have hbuild_not_cov : ∀ (n : ℕ) (L : List X), (K \ ⋃₀ buildℱ n L).Nonempty := by
    intro n L
    refine nonempty_iff_ne_empty.mpr fun he ↦
      hfail ⟨buildℱ n L, fun _ hP ↦ hP.1, hbuild_fin n L, sdiff_eq_empty.mp he, ?_⟩
    rintro z ⟨P, hP, hzP⟩
    exact hP.2.1 hzP
  let xs : ℕ → List X := fun n ↦
    Nat.rec [] (fun m L ↦ (hbuild_not_cov m L).choose :: L) n
  let x : ℕ → X := fun n ↦ (hbuild_not_cov n (xs n)).choose
  have hx_spec : ∀ n : ℕ, x n ∈ K \ ⋃₀ buildℱ n (xs n) := fun n ↦
    (hbuild_not_cov n (xs n)).choose_spec
  have hx_mem_xs : ∀ {i n : ℕ}, i < n → x i ∈ xs n := by
    intro i n hin
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hin with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self
  obtain ⟨y, ψ, hψ, hy_limK⟩ :=
    SeqCompactSpace.tendsto_subseq (fun n ↦ (⟨x n, (hx_spec n).1⟩ : K))
  have hy_lim : Tendsto (x ∘ ψ) atTop (𝓝 (y : X)) :=
    (continuous_subtype_val.tendsto y).comp hy_limK
  obtain ⟨P, hP𝒜, φ, hφ, hmemP, hPU⟩ := hwcs hy_lim (hUo.mem_nhds (hKU y.2))
  let i₀ := ψ (φ 0)
  obtain ⟨j₀, hj₀⟩ := henum_surj hP𝒜 (hmemP 0) hPU
  let k := max i₀ j₀ + 1
  have hle : k ≤ ψ (φ k) := (hψ.comp hφ).id_le k
  have hi₀ : i₀ < ψ (φ k) := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left i₀ j₀)) hle
  have hj₀_lt : j₀ < ψ (φ k) := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right i₀ j₀)) hle
  have hP_in_build : P ∈ buildℱ (ψ (φ k)) (xs (ψ (φ k))) :=
    ⟨hP𝒜, hPU, x i₀, hx_mem_xs hi₀, j₀, hj₀_lt, hj₀.symm⟩
  exact (hx_spec (ψ (φ k))).2 (mem_sUnion_of_mem (hmemP k) hP_in_build)

/-- **Lin's characterization of point-countable $k$-networks (first-countable compacta form)**:
for any point-countable family $\mathcal{A}$ on a Hausdorff space $X$, $\mathcal{A}$ is a
$k$-network if and only if $\mathcal{A}$ is a $wcs^*$-network and every compact subset of $X$ is
first-countable. -/
theorem isKNetwork_iff_isWCSStarNetwork_and_forall_isCompact_firstCountable [T2Space X]
    {𝒜 : Set (Set X)} (hpt : IsPointCountable 𝒜) :
    IsKNetwork 𝒜 ↔
      IsWCSStarNetwork 𝒜 ∧ ∀ K : Set X, IsCompact K → FirstCountableTopology K := by
  refine ⟨fun hk ↦ ⟨hk.isWCSStarNetwork, fun _ hK ↦
    isCompact_firstCountableTopology_of_isPointCountable_isKNetwork hpt hk hK⟩,
    fun ⟨hwcs, hfc⟩ ↦
      hwcs.isKNetwork_of_isPointCountable_of_forall_isCompact_sequentialSpace hpt fun K hK ↦ ?_⟩
  have : FirstCountableTopology K := hfc K hK
  exact inferInstance

/-- **Lin's characterization of point-countable $k$-networks (sequential compacta form)**:
for any point-countable family $\mathcal{A}$ on a Hausdorff space $X$, $\mathcal{A}$ is a
$k$-network if and only if $\mathcal{A}$ is a $wcs^*$-network and every compact subset of $X$ is
a sequential space. -/
theorem isKNetwork_iff_isWCSStarNetwork_and_forall_isCompact_sequentialSpace [T2Space X]
    {𝒜 : Set (Set X)} (hpt : IsPointCountable 𝒜) :
    IsKNetwork 𝒜 ↔
      IsWCSStarNetwork 𝒜 ∧ ∀ K : Set X, IsCompact K → SequentialSpace K :=
  ⟨fun hk ↦ ⟨hk.isWCSStarNetwork, fun _ hK ↦
    isCompact_sequentialSpace_of_isPointCountable_isKNetwork hpt hk hK⟩,
    fun ⟨hwcs, hseq⟩ ↦
      hwcs.isKNetwork_of_isPointCountable_of_forall_isCompact_sequentialSpace hpt hseq⟩

end StarCountableTopological

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

/-- The Euclidean real line $\mathbb{R}$ is an $\aleph_0$-space. -/
theorem isAleph0Space_real : IsAleph0Space ℝ :=
  isAleph0Space_of_separableSpace_metrizableSpace ℝ

/-- The Euclidean real line $\mathbb{R}$ is a cosmic space. -/
theorem isCosmicSpace_real : IsCosmicSpace ℝ :=
  isAleph0Space_real.isCosmicSpace

/-- The uncountable discrete space `WithTopology (Set ℕ) ⊥` admits a star-countable
$k$-network (namely the family of all singletons). -/
theorem exists_isStarCountable_isKNetwork_discreteSetNat :
    ∃ 𝒜 : Set (Set (WithTopology (Set ℕ) ⊥)), IsStarCountable 𝒜 ∧ IsKNetwork 𝒜 := by
  let D := WithTopology (Set ℕ) ⊥
  let 𝒜 : Set (Set D) := range fun x : D ↦ ({x} : Set D)
  have hstar : IsStarCountable 𝒜 := by
    rintro _ ⟨x, rfl⟩
    refine (countable_singleton ({x} : Set D)).mono ?_
    rintro _ ⟨⟨y, rfl⟩, z, hzx, hzy⟩
    have hzx' : z = x := mem_singleton_iff.mp hzx
    have hzy' : z = y := mem_singleton_iff.mp hzy
    exact mem_singleton_iff.mpr (congr_arg (fun w : D ↦ ({w} : Set D)) (hzy'.symm.trans hzx'))
  have hbasis : IsTopologicalBasis 𝒜 :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _) fun x U hxU _ ↦
      ⟨{x}, ⟨x, rfl⟩, rfl, singleton_subset_iff.mpr hxU⟩
  exact ⟨𝒜, hstar, hbasis.isKNetwork⟩

/-- The uncountable discrete space `WithTopology (Set ℕ) ⊥` is not a cosmic space. -/
theorem not_isCosmicSpace_discreteSetNat : ¬ IsCosmicSpace (WithTopology (Set ℕ) ⊥) := by
  intro hcos
  have hsep : SeparableSpace (WithTopology (Set ℕ) ⊥) := hcos.separableSpace
  obtain ⟨S, hScnt, hSdense⟩ := hsep.exists_countable_dense
  have hSuniv : S = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨y, hyx, hyS⟩ :=
      dense_iff_inter_open.mp hSdense {x} (isOpen_discrete {x}) ⟨x, mem_singleton x⟩
    exact mem_singleton_iff.mp hyx ▸ hyS
  have : Countable (WithTopology (Set ℕ) ⊥) :=
    countable_univ_iff.mp (hSuniv ▸ hScnt)
  have hcntSet : Countable (Set ℕ) :=
    WithTopology.ofTopology_bijective (t := (⊥ : TopologicalSpace (Set ℕ))).2.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- The uncountable discrete space `WithTopology (Set ℕ) ⊥` is not an $\aleph_0$-space. -/
theorem not_isAleph0Space_discreteSetNat : ¬ IsAleph0Space (WithTopology (Set ℕ) ⊥) :=
  fun h ↦ not_isCosmicSpace_discreteSetNat h.isCosmicSpace

/-- Sharpness witness: there exists a nontrivial regular Hausdorff space admitting a
star-countable $k$-network that is neither cosmic nor an $\aleph_0$-space. -/
theorem exists_nontrivial_starCountable_isKNetwork_not_isCosmicSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @T2Space X t ∧ @RegularSpace X t ∧
        (∃ 𝒜 : Set (Set X), IsStarCountable 𝒜 ∧ @IsKNetwork X t 𝒜) ∧
        ¬ @IsCosmicSpace X t ∧ ¬ @IsAleph0Space X t := by
  refine ⟨WithTopology (Set ℕ) ⊥, inferInstance, ?_, inferInstance, inferInstance,
    exists_isStarCountable_isKNetwork_discreteSetNat,
    not_isCosmicSpace_discreteSetNat, not_isAleph0Space_discreteSetNat⟩
  refine ⟨WithTopology.toTopology ⊥ ∅, WithTopology.toTopology ⊥ univ, fun h ↦ ?_⟩
  have heq : (∅ : Set ℕ) = univ := by
    simpa using congr_arg WithTopology.ofTopology h
  exact Set.empty_ne_univ heq

end Witnesses

end TopologicalSpace
