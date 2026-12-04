module

public import PaperLib.Topology.TopologicalSpace.BitopologicalSpace.Basic
public import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Bitopological Separation Axioms, Local Compactness, and Raghavan--Reilly's Theorem

This module formalizes Kelly's pairwise separation axioms (`IsPairwiseT1`, `IsPairwiseT2`,
`IsRegularWRT`, `IsPairwiseRegular`, `IsPairwiseT3`), Reilly's three-way characterization of
relative regularity (`isRegularWRT_tfae`), Raghavan--Reilly's relative local compactness
(`IsLocallyCompactWRT`, `IsLocallyCountablyCompactWRT`, `IsPairwiseLocallyCompact`), the
Raghavan--Reilly topology comparison and coincidence theorems
(`IsPairwiseT2.isOpen₂_of_isOpen₁_of_isLocallyCompactWRT`,
`IsPairwiseT2.top₁_eq_top₂_of_isPairwiseLocallyCompact`,
`IsPairwiseT3.top₁_eq_top₂_of_isPairwiseLocallyCompact`), and concrete separation and asymmetry
examples on discrete spaces and $(\mathbb{R}, \tau_{\mathrm{Euc}}, \tau_{\mathrm{disc}})$.

## Main definitions

- `PaperLib.Topology.BitopologicalSpace.IsPairwiseT1`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseT2`: pairwise $T_1$ and pairwise Hausdorff
  separation axioms.
- `PaperLib.Topology.BitopologicalSpace.IsRegularWRT`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseRegular`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseT3`: relative regularity, pairwise regularity,
  and pairwise $T_3$ spaces.
- `PaperLib.Topology.BitopologicalSpace.IsLocallyCompactWRT`,
  `PaperLib.Topology.BitopologicalSpace.IsLocallyCountablyCompactWRT`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseLocallyCompact`: relative and pairwise local
  (countable) compactness.
- `PaperLib.Topology.BitopologicalSpace.realEuclideanDiscrete`: the asymmetric bitopological
  space $(\mathbb{R}, \tau_{\mathrm{Euc}}, \tau_{\mathrm{disc}})$.

## Main results

- `PaperLib.Topology.BitopologicalSpace.isPairwiseT1_iff_t1Space`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseT2.isPairwiseT1`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseT3.isPairwiseT2`: separation equivalences and
  implications.
- `PaperLib.Topology.BitopologicalSpace.isRegularWRT_tfae`: Reilly's three-way characterization
  of relative regularity.
- `PaperLib.Topology.BitopologicalSpace.IsPairwiseT2.isOpen₂_of_isOpen₁_of_isLocallyCompactWRT`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseT2.top₂_le_top₁_of_isLocallyCompactWRT`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseT2.top₁_eq_top₂_of_isPairwiseLocallyCompact`,
  `PaperLib.Topology.BitopologicalSpace.IsPairwiseT3.top₁_eq_top₂_of_isPairwiseLocallyCompact`:
  Raghavan--Reilly comparison and coincidence theorems.

## References

- J. C. Kelly, *Bitopological Spaces*, Proc. London Math. Soc. (3) 13 (1963), 71–89,
  DOI: 10.1112/plms/s3-13.1.71.
- M. J. Saegrove, *Pairwise Complete Regularity and Compactification in Bitopological Spaces*,
  J. London Math. Soc. (2) 7 (1973), 286–290, DOI: 10.1112/jlms/s2-7.2.286.
- T. G. Raghavan and I. L. Reilly, *Metrizability of Quasi-Metric Spaces*, J. London Math. Soc.
  (2) 15 (1977), 169–172, DOI: 10.1112/jlms/s2-15.1.169.
-/

public section

namespace PaperLib.Topology.BitopologicalSpace

/-! ### Pairwise $T_1$ and pairwise Hausdorff ($T_2$) spaces -/

section Separation

variable {X : Type*} {b : BitopologicalSpace X}

/-- A bitopological space $(X, \tau_1, \tau_2)$ is **pairwise $T_1$** if for every pair of
distinct points $x \neq y$, there exist a $\tau_1$-open set $U$ with $x \in U$, $y \notin U$ and a
$\tau_2$-open set $V$ with $y \in V$, $x \notin V$. -/
def IsPairwiseT1 (b : BitopologicalSpace X) : Prop :=
  ∀ x y : X, x ≠ y →
    (∃ U, b.IsOpen₁ U ∧ x ∈ U ∧ y ∉ U) ∧ (∃ V, b.IsOpen₂ V ∧ y ∈ V ∧ x ∉ V)

lemma isPairwiseT1_def (b : BitopologicalSpace X) :
    b.IsPairwiseT1 =
      (∀ x y : X, x ≠ y →
        (∃ U, b.IsOpen₁ U ∧ x ∈ U ∧ y ∉ U) ∧ (∃ V, b.IsOpen₂ V ∧ y ∈ V ∧ x ∉ V)) := by rfl

@[grind =] lemma isPairwiseT1_iff :
    b.IsPairwiseT1 ↔
      ∀ x y : X, x ≠ y →
        (∃ U, b.IsOpen₁ U ∧ x ∈ U ∧ y ∉ U) ∧ (∃ V, b.IsOpen₂ V ∧ y ∈ V ∧ x ∉ V) := by rfl

/-- Swapping the two topologies preserves the pairwise $T_1$ property. -/
theorem IsPairwiseT1.swap (hb : b.IsPairwiseT1) : b.swap.IsPairwiseT1 := fun x y hxy ↦ by
  obtain ⟨⟨U, hU, hyU, hxU⟩, ⟨V, hV, hxV, hyV⟩⟩ := hb y x hxy.symm
  exact ⟨⟨V, isOpen₁_swap.mpr hV, hxV, hyV⟩, ⟨U, isOpen₂_swap.mpr hU, hyU, hxU⟩⟩

@[simp, grind =] lemma isPairwiseT1_swap_iff : b.swap.IsPairwiseT1 ↔ b.IsPairwiseT1 :=
  ⟨fun h ↦ by simpa only [swap_swap] using h.swap, IsPairwiseT1.swap⟩

/-- A bitopological space $(X, \tau_1, \tau_2)$ is pairwise $T_1$ if and only if both
$(X, \tau_1)$ and $(X, \tau_2)$ are $T_1$ spaces. -/
theorem isPairwiseT1_iff_t1Space :
    b.IsPairwiseT1 ↔ @T1Space X b.top₁ ∧ @T1Space X b.top₂ := by
  rw [@t1Space_iff_exists_open X b.top₁, @t1Space_iff_exists_open X b.top₂]
  constructor
  · intro h
    refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨U, hU, hxU, hyU⟩ := (h x y hxy).1
      exact ⟨U, isOpen₁_iff.mp hU, hxU, hyU⟩
    · obtain ⟨V, hV, hxV, hyV⟩ := (h y x hxy.symm).2
      exact ⟨V, isOpen₂_iff.mp hV, hxV, hyV⟩
  · intro ⟨h1, h2⟩ x y hxy
    obtain ⟨U, hU, hxU, hyU⟩ := h1 hxy
    obtain ⟨V, hV, hyV, hxV⟩ := h2 hxy.symm
    exact ⟨⟨U, isOpen₁_iff.mpr hU, hxU, hyU⟩, ⟨V, isOpen₂_iff.mpr hV, hyV, hxV⟩⟩

/-- In a pairwise $T_1$ space, every singleton is $\tau_1$-closed. -/
theorem IsPairwiseT1.isClosed₁_singleton (hb : b.IsPairwiseT1) (x : X) :
    b.IsClosed₁ ({x} : Set X) :=
  isClosed₁_iff.mpr (@isClosed_singleton X b.top₁ (isPairwiseT1_iff_t1Space.mp hb).1 x)

/-- In a pairwise $T_1$ space, every singleton is $\tau_2$-closed. -/
theorem IsPairwiseT1.isClosed₂_singleton (hb : b.IsPairwiseT1) (x : X) :
    b.IsClosed₂ ({x} : Set X) :=
  isClosed₂_iff.mpr (@isClosed_singleton X b.top₂ (isPairwiseT1_iff_t1Space.mp hb).2 x)

/-- A bitopological space $(X, \tau_1, \tau_2)$ is **pairwise Hausdorff** (pairwise $T_2$) if for
every pair of distinct points $x \neq y$, there exist disjoint sets $U \in \tau_1$ and
$V \in \tau_2$ with $x \in U$ and $y \in V$. -/
def IsPairwiseT2 (b : BitopologicalSpace X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ U V, b.IsOpen₁ U ∧ b.IsOpen₂ V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V

lemma isPairwiseT2_def (b : BitopologicalSpace X) :
    b.IsPairwiseT2 =
      (∀ x y : X, x ≠ y →
        ∃ U V, b.IsOpen₁ U ∧ b.IsOpen₂ V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V) := by rfl

@[grind =] lemma isPairwiseT2_iff :
    b.IsPairwiseT2 ↔
      ∀ x y : X, x ≠ y →
        ∃ U V, b.IsOpen₁ U ∧ b.IsOpen₂ V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by rfl

/-- Swapping the two topologies preserves the pairwise Hausdorff property. -/
theorem IsPairwiseT2.swap (hb : b.IsPairwiseT2) : b.swap.IsPairwiseT2 := fun x y hxy ↦ by
  obtain ⟨U, V, hU, hV, hyU, hxV, hdisj⟩ := hb y x hxy.symm
  exact ⟨V, U, isOpen₁_swap.mpr hV, isOpen₂_swap.mpr hU, hxV, hyU, hdisj.symm⟩

@[simp, grind =] lemma isPairwiseT2_swap_iff : b.swap.IsPairwiseT2 ↔ b.IsPairwiseT2 :=
  ⟨fun h ↦ by simpa only [swap_swap] using h.swap, IsPairwiseT2.swap⟩

/-- Every pairwise Hausdorff space is pairwise $T_1$. -/
theorem IsPairwiseT2.isPairwiseT1 (hb : b.IsPairwiseT2) : b.IsPairwiseT1 := fun x y hxy ↦ by
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := hb x y hxy
  exact ⟨⟨U, hU, hxU, Set.disjoint_right.mp hdisj hyV⟩,
    ⟨V, hV, hyV, Set.disjoint_left.mp hdisj hxU⟩⟩

/-! ### Relative regularity, pairwise regularity, and Reilly's equivalence -/

/-- In a bitopological space $(X, \tau_1, \tau_2)$, $\tau_1$ is **regular with respect to**
$\tau_2$ if for every $x \in X$ and every $\tau_1$-closed set $P$ with $x \notin P$, there exist
disjoint sets $U \in \tau_1$ and $V \in \tau_2$ with $x \in U$ and $P \subseteq V$. -/
def IsRegularWRT (b : BitopologicalSpace X) : Prop :=
  ∀ (x : X) (P : Set X), b.IsClosed₁ P → x ∉ P →
    ∃ U V, b.IsOpen₁ U ∧ b.IsOpen₂ V ∧ x ∈ U ∧ P ⊆ V ∧ Disjoint U V

lemma isRegularWRT_def (b : BitopologicalSpace X) :
    b.IsRegularWRT =
      (∀ (x : X) (P : Set X), b.IsClosed₁ P → x ∉ P →
        ∃ U V, b.IsOpen₁ U ∧ b.IsOpen₂ V ∧ x ∈ U ∧ P ⊆ V ∧ Disjoint U V) := by rfl

@[grind =] lemma isRegularWRT_iff :
    b.IsRegularWRT ↔
      ∀ (x : X) (P : Set X), b.IsClosed₁ P → x ∉ P →
        ∃ U V, b.IsOpen₁ U ∧ b.IsOpen₂ V ∧ x ∈ U ∧ P ⊆ V ∧ Disjoint U V := by rfl

/-- A bitopological space $(X, \tau_1, \tau_2)$ is **pairwise regular** if $\tau_1$ is regular
with respect to $\tau_2$ and $\tau_2$ is regular with respect to $\tau_1$. -/
def IsPairwiseRegular (b : BitopologicalSpace X) : Prop :=
  b.IsRegularWRT ∧ b.swap.IsRegularWRT

lemma isPairwiseRegular_def (b : BitopologicalSpace X) :
    b.IsPairwiseRegular = (b.IsRegularWRT ∧ b.swap.IsRegularWRT) := by rfl

@[grind =] lemma isPairwiseRegular_iff :
    b.IsPairwiseRegular ↔ b.IsRegularWRT ∧ b.swap.IsRegularWRT := by rfl

/-- Swapping the two topologies preserves pairwise regularity. -/
theorem IsPairwiseRegular.swap (hb : b.IsPairwiseRegular) : b.swap.IsPairwiseRegular :=
  ⟨hb.2, by simpa only [swap_swap] using hb.1⟩

@[simp, grind =] lemma isPairwiseRegular_swap_iff :
    b.swap.IsPairwiseRegular ↔ b.IsPairwiseRegular :=
  ⟨fun h ↦ by simpa only [swap_swap] using h.swap, IsPairwiseRegular.swap⟩

/-- Reilly's three-way characterization of relative regularity: $\tau_1$ is regular with respect to
$\tau_2$ iff every $\tau_1$-open neighborhood $G$ of $x$ contains $\tau_2\text{-cl}(H)$ for some
$\tau_1$-open $H \ni x$, iff every $\tau_1$-closed set $K \not\ni x$ is disjoint from
$\tau_2\text{-cl}(M)$ for some $\tau_1$-open $M \ni x$. -/
theorem isRegularWRT_tfae (b : BitopologicalSpace X) :
    List.TFAE [
      b.IsRegularWRT,
      ∀ (x : X) (G : Set X), b.IsOpen₁ G → x ∈ G →
        ∃ H, b.IsOpen₁ H ∧ x ∈ H ∧ b.closure₂ H ⊆ G,
      ∀ (x : X) (K : Set X), b.IsClosed₁ K → x ∉ K →
        ∃ M, b.IsOpen₁ M ∧ x ∈ M ∧ Disjoint (b.closure₂ M) K
    ] := by
  tfae_have 1 → 2 := fun hreg x G hG hxG ↦ by
    obtain ⟨U, V, hU, hV, hxU, hsub, hdisj⟩ := hreg x Gᶜ hG.isClosed₁_compl (by simp [hxG])
    refine ⟨U, hU, hxU, ?_⟩
    have hcl : b.closure₂ U ⊆ Vᶜ :=
      b.closure₂_minimal (Set.subset_compl_iff_disjoint_right.mpr hdisj) hV.isClosed₂_compl
    exact hcl.trans (Set.compl_subset_comm.mp hsub)
  tfae_have 2 → 3 := fun h x K hK hxK ↦ by
    obtain ⟨M, hM, hxM, hsub⟩ := h x Kᶜ hK.isOpen₁_compl hxK
    exact ⟨M, hM, hxM, Set.subset_compl_iff_disjoint_right.mp hsub⟩
  tfae_have 3 → 1 := fun h x P hP hxP ↦ by
    obtain ⟨M, hM, hxM, hdisj⟩ := h x P hP hxP
    refine ⟨M, (b.closure₂ M)ᶜ, hM, b.isClosed₂_closure₂.isOpen₂_compl, hxM,
      Set.subset_compl_iff_disjoint_left.mpr hdisj, ?_⟩
    exact disjoint_compl_right.mono_left b.subset_closure₂
  tfae_finish

/-- If $\tau_1$ is regular w.r.t. $\tau_2$ and $G$ is a $\tau_1$-open neighborhood of $x$, then
there exists a $\tau_1$-open set $H$ with $x \in H$ and $\tau_2\text{-cl}(H) \subseteq G$. -/
theorem IsRegularWRT.exists_open₁_closure₂_subset (hb : b.IsRegularWRT) {x : X} {G : Set X}
    (hG : b.IsOpen₁ G) (hxG : x ∈ G) :
    ∃ H, b.IsOpen₁ H ∧ x ∈ H ∧ b.closure₂ H ⊆ G := by
  have h := (isRegularWRT_tfae b).out 1 2
  exact h.mp hb x G hG hxG

/-- If $\tau_1$ is regular w.r.t. $\tau_2$ and $K$ is a $\tau_1$-closed set with $x \notin K$,
then there exists a $\tau_1$-open set $M$ with $x \in M$ and $\tau_2\text{-cl}(M) \cap K =
\emptyset$. -/
theorem IsRegularWRT.exists_open₁_disjoint_closure₂ (hb : b.IsRegularWRT) {x : X} {K : Set X}
    (hK : b.IsClosed₁ K) (hxK : x ∉ K) :
    ∃ M, b.IsOpen₁ M ∧ x ∈ M ∧ Disjoint (b.closure₂ M) K := by
  have h := (isRegularWRT_tfae b).out 1 3
  exact h.mp hb x K hK hxK

/-- A bitopological space is **pairwise $T_3$** if it is both pairwise regular and pairwise $T_1$.
-/
def IsPairwiseT3 (b : BitopologicalSpace X) : Prop :=
  b.IsPairwiseRegular ∧ b.IsPairwiseT1

lemma isPairwiseT3_def (b : BitopologicalSpace X) :
    b.IsPairwiseT3 = (b.IsPairwiseRegular ∧ b.IsPairwiseT1) := by rfl

@[grind =] lemma isPairwiseT3_iff :
    b.IsPairwiseT3 ↔ b.IsPairwiseRegular ∧ b.IsPairwiseT1 := by rfl

/-- Swapping the two topologies preserves the pairwise $T_3$ property. -/
theorem IsPairwiseT3.swap (hb : b.IsPairwiseT3) : b.swap.IsPairwiseT3 :=
  ⟨hb.1.swap, hb.2.swap⟩

@[simp, grind =] lemma isPairwiseT3_swap_iff : b.swap.IsPairwiseT3 ↔ b.IsPairwiseT3 :=
  ⟨fun h ↦ by simpa only [swap_swap] using h.swap, IsPairwiseT3.swap⟩

/-- Every pairwise $T_3$ bitopological space is pairwise Hausdorff. -/
theorem IsPairwiseT3.isPairwiseT2 (hb : b.IsPairwiseT3) : b.IsPairwiseT2 := fun x y hxy ↦ by
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ :=
    hb.1.1 x {y} (hb.2.isClosed₁_singleton y) (by simpa using hxy)
  exact ⟨U, V, hU, hV, hxU, hyV (Set.mem_singleton y), hdisj⟩

end Separation

/-! ### Relative local compactness and Raghavan--Reilly's theorem -/

section LocalCompactness

variable {X : Type*} {b : BitopologicalSpace X}

/-- In a bitopological space $(X, \tau_1, \tau_2)$, $\tau_1$ is **locally compact with respect to**
$\tau_2$ if every point $x \in X$ admits a $\tau_2$-neighborhood that is $\tau_1$-compact. -/
def IsLocallyCompactWRT (b : BitopologicalSpace X) : Prop :=
  ∀ x : X, ∃ K : Set X, K ∈ b.nhds₂ x ∧ @IsCompact X b.top₁ K

lemma isLocallyCompactWRT_def (b : BitopologicalSpace X) :
    b.IsLocallyCompactWRT =
      (∀ x : X, ∃ K : Set X, K ∈ b.nhds₂ x ∧ @IsCompact X b.top₁ K) := by rfl

@[grind =] lemma isLocallyCompactWRT_iff :
    b.IsLocallyCompactWRT ↔
      ∀ x : X, ∃ K : Set X, K ∈ b.nhds₂ x ∧ @IsCompact X b.top₁ K := by rfl

/-- In a bitopological space $(X, \tau_1, \tau_2)$, $\tau_1$ is **locally countably compact with
respect to** $\tau_2$ if every point $x \in X$ admits a $\tau_2$-neighborhood that is
$\tau_1$-countably compact. -/
def IsLocallyCountablyCompactWRT (b : BitopologicalSpace X) : Prop :=
  ∀ x : X, ∃ K : Set X, K ∈ b.nhds₂ x ∧ @IsCountablyCompact X b.top₁ K

lemma isLocallyCountablyCompactWRT_def (b : BitopologicalSpace X) :
    b.IsLocallyCountablyCompactWRT =
      (∀ x : X, ∃ K : Set X, K ∈ b.nhds₂ x ∧ @IsCountablyCompact X b.top₁ K) := by rfl

@[grind =] lemma isLocallyCountablyCompactWRT_iff :
    b.IsLocallyCountablyCompactWRT ↔
      ∀ x : X, ∃ K : Set X, K ∈ b.nhds₂ x ∧ @IsCountablyCompact X b.top₁ K := by rfl

/-- Relative local compactness implies relative local countable compactness. -/
theorem IsLocallyCompactWRT.isLocallyCountablyCompactWRT (hb : b.IsLocallyCompactWRT) :
    b.IsLocallyCountablyCompactWRT := fun x ↦ by
  obtain ⟨K, hKnhds, hKcomp⟩ := hb x
  exact ⟨K, hKnhds, @IsCompact.isCountablyCompact X b.top₁ K hKcomp⟩

/-- A bitopological space $(X, \tau_1, \tau_2)$ is **pairwise locally compact** if $\tau_1$ is
locally compact with respect to $\tau_2$ and $\tau_2$ is locally compact with respect to $\tau_1$.
-/
def IsPairwiseLocallyCompact (b : BitopologicalSpace X) : Prop :=
  b.IsLocallyCompactWRT ∧ b.swap.IsLocallyCompactWRT

lemma isPairwiseLocallyCompact_def (b : BitopologicalSpace X) :
    b.IsPairwiseLocallyCompact = (b.IsLocallyCompactWRT ∧ b.swap.IsLocallyCompactWRT) := by rfl

@[grind =] lemma isPairwiseLocallyCompact_iff :
    b.IsPairwiseLocallyCompact ↔ b.IsLocallyCompactWRT ∧ b.swap.IsLocallyCompactWRT := by rfl

/-- Swapping the two topologies preserves pairwise local compactness. -/
theorem IsPairwiseLocallyCompact.swap (hb : b.IsPairwiseLocallyCompact) :
    b.swap.IsPairwiseLocallyCompact :=
  ⟨hb.2, by simpa only [swap_swap] using hb.1⟩

@[simp, grind =] lemma isPairwiseLocallyCompact_swap_iff :
    b.swap.IsPairwiseLocallyCompact ↔ b.IsPairwiseLocallyCompact :=
  ⟨fun h ↦ by simpa only [swap_swap] using h.swap, IsPairwiseLocallyCompact.swap⟩

/-- Raghavan--Reilly theorem (strong form): if $(X, \tau_1, \tau_2)$ is pairwise Hausdorff and
$\tau_1$ is locally compact with respect to $\tau_2$, then every $\tau_1$-open set is
$\tau_2$-open ($\tau_1 \subseteq \tau_2$). -/
theorem IsPairwiseT2.isOpen₂_of_isOpen₁_of_isLocallyCompactWRT (ht2 : b.IsPairwiseT2)
    (hlc : b.IsLocallyCompactWRT) {U : Set X} (hU : b.IsOpen₁ U) : b.IsOpen₂ U := by
  rw [isOpen₂_iff_mem_nhds₂]
  intro x hxU
  obtain ⟨K, hKnhds, hKcomp⟩ := hlc x
  obtain ⟨W, hWK, hWo, hxW⟩ := b.mem_nhds₂_iff.mp hKnhds
  have hKUc_comp : @IsCompact X b.top₁ (K ∩ Uᶜ) :=
    @IsCompact.inter_right X b.top₁ K Uᶜ hKcomp (isClosed₁_iff.mp hU.isClosed₁_compl)
  have hsep : ∀ y ∈ K ∩ Uᶜ, ∃ O₁ O₂ : Set X,
      b.IsOpen₁ O₁ ∧ b.IsOpen₂ O₂ ∧ y ∈ O₁ ∧ x ∈ O₂ ∧ Disjoint O₁ O₂ := fun y hy ↦ by
    have hyx : y ≠ x := fun h ↦ hy.2 (h ▸ hxU)
    exact ht2 y x hyx
  classical
  choose O₁ O₂ hO₁o hO₂o hyO₁ hxO₂ hdisj using hsep
  let ι := ↥(K ∩ Uᶜ)
  have hcov : K ∩ Uᶜ ⊆ ⋃ y : ι, O₁ y.1 y.2 := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyO₁ y hy⟩
  obtain ⟨s, hs⟩ := @IsCompact.elim_finite_subcover X b.top₁ (K ∩ Uᶜ) ι hKUc_comp
    (fun y : ι ↦ O₁ y.1 y.2) (fun y : ι ↦ isOpen₁_iff.mp (hO₁o y.1 y.2)) hcov
  let V : Set X := W ∩ ⋂ y ∈ s, O₂ y.1 y.2
  have hVo : b.IsOpen₂ V := by
    refine hWo.inter (isOpen₂_iff.mpr ?_)
    exact @isOpen_biInter_finset X ι b.top₂ s (fun y ↦ O₂ y.1 y.2)
      (fun y _ ↦ isOpen₂_iff.mp (hO₂o y.1 y.2))
  have hxV : x ∈ V := ⟨hxW, Set.mem_iInter₂.mpr fun y _ ↦ hxO₂ y.1 y.2⟩
  have hVU : V ⊆ U := by
    intro z hz
    by_contra hzU
    have hzKUc : z ∈ K ∩ Uᶜ := ⟨hWK hz.1, hzU⟩
    obtain ⟨y, hys, hzy⟩ := Set.mem_iUnion₂.mp (hs hzKUc)
    exact Set.disjoint_left.mp (hdisj y.1 y.2) hzy (Set.mem_iInter₂.mp hz.2 y hys)
  exact b.mem_nhds₂_iff.mpr ⟨V, hVU, hVo, hxV⟩

/-- Order-theoretic formulation of the Raghavan--Reilly theorem: in Mathlib's topology order,
$\tau_1 \subseteq \tau_2$ corresponds to `b.top₂ ≤ b.top₁`. -/
theorem IsPairwiseT2.top₂_le_top₁_of_isLocallyCompactWRT (ht2 : b.IsPairwiseT2)
    (hlc : b.IsLocallyCompactWRT) : b.top₂ ≤ b.top₁ :=
  TopologicalSpace.le_def.mpr fun _ hU ↦
    isOpen₂_iff.mp (ht2.isOpen₂_of_isOpen₁_of_isLocallyCompactWRT hlc (isOpen₁_iff.mpr hU))

/-- Raghavan--Reilly proposition (pairwise regular + pairwise Hausdorff form): if
$(X, \tau_1, \tau_2)$ is pairwise regular and pairwise Hausdorff and $\tau_1$ is locally compact
with respect to $\tau_2$, then every $\tau_1$-open set is $\tau_2$-open ($\tau_1 \subseteq \tau_2$).
Note that `IsPairwiseT2.isOpen₂_of_isOpen₁_of_isLocallyCompactWRT` establishes the same conclusion
without the pairwise regularity hypothesis. -/
theorem IsPairwiseRegular.isOpen₂_of_isOpen₁_of_isPairwiseT2_of_isLocallyCompactWRT
    (_hreg : b.IsPairwiseRegular) (ht2 : b.IsPairwiseT2) (hlc : b.IsLocallyCompactWRT)
    {U : Set X} (hU : b.IsOpen₁ U) : b.IsOpen₂ U :=
  ht2.isOpen₂_of_isOpen₁_of_isLocallyCompactWRT hlc hU

/-- If $(X, \tau_1, \tau_2)$ is pairwise Hausdorff and pairwise locally compact, then the two
topologies coincide ($\tau_1 = \tau_2$). -/
theorem IsPairwiseT2.top₁_eq_top₂_of_isPairwiseLocallyCompact (ht2 : b.IsPairwiseT2)
    (hlc : b.IsPairwiseLocallyCompact) : b.top₁ = b.top₂ := by
  have h12 : b.top₁ ≤ b.top₂ := by
    simpa only [swap_top₁, swap_top₂] using
      ht2.swap.top₂_le_top₁_of_isLocallyCompactWRT hlc.2
  exact le_antisymm h12 (ht2.top₂_le_top₁_of_isLocallyCompactWRT hlc.1)

/-- If $(X, \tau_1, \tau_2)$ is pairwise $T_3$ and pairwise locally compact, then the two
topologies coincide ($\tau_1 = \tau_2$). -/
theorem IsPairwiseT3.top₁_eq_top₂_of_isPairwiseLocallyCompact (ht3 : b.IsPairwiseT3)
    (hlc : b.IsPairwiseLocallyCompact) : b.top₁ = b.top₂ :=
  ht3.isPairwiseT2.top₁_eq_top₂_of_isPairwiseLocallyCompact hlc

end LocalCompactness

/-! ### Examples: discrete spaces and Euclidean--discrete $\mathbb{R}$ -/

section Examples

/-- Every discrete bitopological space is pairwise $T_1$. -/
theorem isPairwiseT1_discrete (X : Type*) : (discrete X).IsPairwiseT1 := fun x y hxy ↦
  ⟨⟨{x}, isOpen₁_discrete {x}, Set.mem_singleton x, by simpa using hxy.symm⟩,
    ⟨{y}, isOpen₂_discrete {y}, Set.mem_singleton y, by simpa using hxy⟩⟩

/-- Every discrete bitopological space is pairwise Hausdorff. -/
theorem isPairwiseT2_discrete (X : Type*) : (discrete X).IsPairwiseT2 := fun x y hxy ↦
  ⟨{x}, {y}, isOpen₁_discrete {x}, isOpen₂_discrete {y}, Set.mem_singleton x,
    Set.mem_singleton y, Set.disjoint_singleton.mpr hxy⟩

/-- Every discrete bitopological space is pairwise regular. -/
theorem isPairwiseRegular_discrete (X : Type*) : (discrete X).IsPairwiseRegular := by
  have h : (discrete X).IsRegularWRT := fun x P _ hxP ↦
    ⟨{x}, P, isOpen₁_discrete {x}, isOpen₂_discrete P, Set.mem_singleton x,
      Set.Subset.rfl, Set.disjoint_singleton_left.mpr hxP⟩
  exact ⟨h, by simpa only [discrete_swap] using h⟩

/-- Every discrete bitopological space is pairwise $T_3$. -/
theorem isPairwiseT3_discrete (X : Type*) : (discrete X).IsPairwiseT3 :=
  ⟨isPairwiseRegular_discrete X, isPairwiseT1_discrete X⟩

/-- Every discrete bitopological space is pairwise locally compact. -/
theorem isPairwiseLocallyCompact_discrete (X : Type*) :
    (discrete X).IsPairwiseLocallyCompact := by
  have h : (discrete X).IsLocallyCompactWRT := fun x ↦
    ⟨{x}, (isOpen₂_discrete {x}).mem_nhds₂ (Set.mem_singleton x),
      @isCompact_singleton X (discrete X).top₁ x⟩
  exact ⟨h, by simpa only [discrete_swap] using h⟩

/-- The real line equipped with the Euclidean topology as $\tau_1$ and the discrete topology as
$\tau_2$. -/
def realEuclideanDiscrete : BitopologicalSpace ℝ :=
  ⟨(inferInstance : TopologicalSpace ℝ), ⊥⟩

lemma realEuclideanDiscrete_def :
    realEuclideanDiscrete = ⟨(inferInstance : TopologicalSpace ℝ), ⊥⟩ := by rfl

@[simp, grind =] lemma realEuclideanDiscrete_top₁ :
    realEuclideanDiscrete.top₁ = (inferInstance : TopologicalSpace ℝ) := by rfl

@[simp, grind =] lemma realEuclideanDiscrete_top₂ :
    realEuclideanDiscrete.top₂ = ⊥ := by rfl

/-- $(\mathbb{R}, \tau_{\mathrm{Euc}}, \tau_{\mathrm{disc}})$ is pairwise Hausdorff. -/
theorem isPairwiseT2_realEuclideanDiscrete : realEuclideanDiscrete.IsPairwiseT2 :=
  fun x y hxy ↦ by
    obtain ⟨U, V, hU, _, hxU, hyV, hdisj⟩ := t2_separation hxy
    refine ⟨U, V, ?_, ?_, hxU, hyV, hdisj⟩
    · rw [isOpen₁_iff, realEuclideanDiscrete_top₁]
      exact hU
    · rw [isOpen₂_iff, realEuclideanDiscrete_top₂]
      exact @isOpen_discrete ℝ ⊥ (discreteTopology_bot ℝ) V

/-- In $(\mathbb{R}, \tau_{\mathrm{Euc}}, \tau_{\mathrm{disc}})$, $\tau_1$ is regular with
respect to $\tau_2$. -/
theorem isRegularWRT_realEuclideanDiscrete : realEuclideanDiscrete.IsRegularWRT :=
  fun x P hP hxP ↦ by
    refine ⟨Pᶜ, P, hP.isOpen₁_compl, ?_, hxP, Set.Subset.rfl, disjoint_compl_left⟩
    rw [isOpen₂_iff, realEuclideanDiscrete_top₂]
    exact @isOpen_discrete ℝ ⊥ (discreteTopology_bot ℝ) P

/-- In $(\mathbb{R}, \tau_{\mathrm{Euc}}, \tau_{\mathrm{disc}})$, $\tau_1$ is locally compact
with respect to $\tau_2$. -/
theorem isLocallyCompactWRT_realEuclideanDiscrete :
    realEuclideanDiscrete.IsLocallyCompactWRT := fun x ↦ by
  refine ⟨{x}, ?_, ?_⟩
  · rw [nhds₂_def, realEuclideanDiscrete_top₂]
    exact @IsOpen.mem_nhds ℝ ⊥ x {x}
      (@isOpen_discrete ℝ ⊥ (discreteTopology_bot ℝ) {x}) (Set.mem_singleton x)
  · rw [realEuclideanDiscrete_top₁]
    exact isCompact_singleton

/-- In $(\mathbb{R}, \tau_{\mathrm{Euc}}, \tau_{\mathrm{disc}})$, $\tau_2$ is not locally compact
with respect to $\tau_1$, because every Euclidean neighborhood of $0$ is infinite and hence not
compact in the discrete topology. -/
theorem not_isLocallyCompactWRT_swap_realEuclideanDiscrete :
    ¬ realEuclideanDiscrete.swap.IsLocallyCompactWRT := by
  intro hlc
  obtain ⟨K, hKnhds, hKcomp⟩ := hlc 0
  rw [swap_top₁, realEuclideanDiscrete_top₂] at hKcomp
  have hKfin : K.Finite :=
    (@isCompact_iff_finite ℝ ⊥ K (discreteTopology_bot ℝ)).mp hKcomp
  rw [nhds₂_swap, nhds₁_def, realEuclideanDiscrete_top₁] at hKnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hKnhds
  have hinf : (Metric.ball (0 : ℝ) ε).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ ε / ((n : ℝ) + 2)) ?_ fun n ↦ ?_
    · intro m n hmn
      have hm : (m : ℝ) + 2 ≠ 0 := by positivity
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      have hmn' : ε / ((m : ℝ) + 2) = ε / ((n : ℝ) + 2) := hmn
      have h1 : (n : ℝ) + 2 = (m : ℝ) + 2 := by
        have hmul := congrArg (fun t ↦ t * ((m : ℝ) + 2) * ((n : ℝ) + 2)) hmn'
        field_simp [hm, hn, hε.ne'] at hmul
        exact hmul
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hinf (hKfin.subset hball)

/-- The two topologies of $(\mathbb{R}, \tau_{\mathrm{Euc}}, \tau_{\mathrm{disc}})$ are distinct
($\tau_1 \neq \tau_2$). -/
theorem realEuclideanDiscrete_top₁_ne_top₂ :
    realEuclideanDiscrete.top₁ ≠ realEuclideanDiscrete.top₂ := by
  intro heq
  have hopen : @IsOpen ℝ realEuclideanDiscrete.top₁ ({(0 : ℝ)} : Set ℝ) := by
    rw [heq, realEuclideanDiscrete_top₂]
    exact @isOpen_discrete ℝ ⊥ (discreteTopology_bot ℝ) {0}
  rw [realEuclideanDiscrete_top₁] at hopen
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton 0)
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have h0 : ε / 2 = 0 := Set.mem_singleton_iff.mp (hsub hmem)
  linarith

end Examples

end PaperLib.Topology.BitopologicalSpace
