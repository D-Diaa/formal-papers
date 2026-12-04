module

public import PaperLib.Dynamics.Flow.Multiflow.Defs

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Separation.Regular

/-!
# Multiflow Invariance, $\omega$-Limit Sets, Attractors, and Attracting Neighborhoods

This module develops the continuous-time attractor theory for multiflows on topological, compact,
and compact Hausdorff spaces:

1. **Multiflow invariance and confining predicates**: confining, rejecting, backward/forward
   complete, invariant, $*$-invariant, strictly confining, eventually confining, eventually strictly
   confining, and attractor-block predicates (`PaperLib.Dynamics.Multiflow.IsConfining`,
   `PaperLib.Dynamics.Multiflow.IsInvariant`,
   `PaperLib.Dynamics.Multiflow.IsEventuallyStrictlyConfining`,
   `PaperLib.Dynamics.Multiflow.IsAttractorBlock`), transfer to fixed-time slices `Φ t`, and
   forward-image persistence (`PaperLib.Dynamics.Multiflow.IsConfining.image`,
   `PaperLib.Dynamics.Multiflow.IsEventuallyConfining.image`).
2. **Strict and confining $\omega$-limit sets (`PaperLib.Dynamics.Multiflow.strictOmegaLimit`,
   `PaperLib.Dynamics.Multiflow.confiningFamilies`, `PaperLib.Dynamics.Multiflow.omegaLimit`)**:
   finite-intersection closure of $\mathfrak{K}(U; \Phi)$, existence of the canonical confining
   $\mathfrak{K}$-set $K_T = \bigcap_{s \in [0, T]} \Phi^s(B)$ and its forward images, inclusion
   $\hat{\omega}(U; \Phi) \subseteq \omega(U; \Phi)$, invariance of $\omega(U; \Phi)$ on compact
   spaces, the four-way equivalence
   $\hat{\omega}(U; \Phi^t) = \hat{\omega}(U; \Phi) = \omega(U; \Phi) = \omega(U; \Phi^t)$ for
   closed eventually confining subsets (`PaperLib.Dynamics.Multiflow.omegaLimit_four_way_eq`), and
   fixed-time independence $\omega(U; \Phi^s) = \omega(U; \Phi^t)$
   (`PaperLib.Dynamics.Multiflow.omegaLimit_slice_eq_slice`).
3. **Attractors and attracting neighborhoods (`PaperLib.Dynamics.Multiflow.IsAttractor`,
   `PaperLib.Dynamics.Multiflow.IsAttractingNeighborhoodFor`,
   `PaperLib.Dynamics.Multiflow.IsAttractingNeighborhood`)**: union and intersection laws,
   $\omega(S; \Phi) = S$ for compact invariant $S$, maximal invariance of $\omega(U; \Phi)$ inside
   $U$, invariance of attractors, existence and uniqueness of the attractor $A = \omega(B; \Phi)$
   associated to a closed attracting neighborhood
   (`PaperLib.Dynamics.Multiflow.IsAttractingNeighborhood.existsUnique_attractor`), existence of
   arbitrarily tight closed attracting neighborhoods
   (`PaperLib.Dynamics.Multiflow.IsAttractor.exists_isAttractingNeighborhoodFor_subset`),
   forward-time continuation of attractor blocks from $(0, T]$ to $(0, \infty)$
   (`PaperLib.Dynamics.Multiflow.isAttractorBlock_of_forall_Ioc`), closure/interior $\omega$-limit
   equality, and eventual strict confinement from $\omega(U; \Phi) \subseteq \mathrm{int}(U)$.
4. **Nontrivial concrete witnesses and sharpness**: exponential contraction multiflow on $[0, 1]$
   with attractor $\{0\}$ and attracting neighborhood $[0, 1/2]$, together with the closed
   sharpness witness $U = \{0, 1\} \subseteq [0, 1]$ showing $\omega(U; \Phi) \subseteq U$
   without eventual confinement.

## Main declarations

* `PaperLib.Dynamics.Multiflow.IsConfining`, `PaperLib.Dynamics.Multiflow.IsRejecting`,
  `PaperLib.Dynamics.Multiflow.IsBackwardComplete`,
  `PaperLib.Dynamics.Multiflow.IsForwardComplete`,
  `PaperLib.Dynamics.Multiflow.IsInvariant`, `PaperLib.Dynamics.Multiflow.IsStarInvariant`,
  `PaperLib.Dynamics.Multiflow.IsStrictlyConfining`,
  `PaperLib.Dynamics.Multiflow.IsEventuallyConfining`,
  `PaperLib.Dynamics.Multiflow.IsEventuallyStrictlyConfining`,
  `PaperLib.Dynamics.Multiflow.IsAttractorBlock`.
* `PaperLib.Dynamics.Multiflow.strictOmegaLimit`, `PaperLib.Dynamics.Multiflow.confiningFamilies`,
  `PaperLib.Dynamics.Multiflow.omegaLimit`.
* `PaperLib.Dynamics.Multiflow.omegaLimit_four_way_eq`,
  `PaperLib.Dynamics.Multiflow.omegaLimit_slice_eq_slice`,
  `PaperLib.Dynamics.Multiflow.isInvariant_omegaLimit`,
  `PaperLib.Dynamics.Multiflow.isMaxInvariant_omegaLimit`.
* `PaperLib.Dynamics.Multiflow.IsAttractor`,
  `PaperLib.Dynamics.Multiflow.IsAttractingNeighborhoodFor`,
  `PaperLib.Dynamics.Multiflow.IsAttractingNeighborhood`,
  `PaperLib.Dynamics.Multiflow.IsAttractingNeighborhood.existsUnique_attractor`,
  `PaperLib.Dynamics.Multiflow.IsAttractor.exists_isAttractingNeighborhoodFor_subset`,
  `PaperLib.Dynamics.Multiflow.isAttractorBlock_of_forall_Ioc`,
  `PaperLib.Dynamics.Multiflow.isEventuallyStrictlyConfining_of_omegaLimit_subset_interior`.

## References

* R. P. McGehee and T. Wiandt, *Conley decomposition for closed relations*,
  J. Difference Equ. Appl. 12 (2006), no. 1, 1–47, DOI: `10.1080/00207210500171620`.
* E. Akin, *The General Topology of Dynamical Systems*, Grad. Stud. Math. 1,
  Amer. Math. Soc., 2010, DOI: `10.1090/gsm/001`.
* C. Conley, *Isolated Invariant Sets and the Morse Index*, CBMS Reg. Conf. Ser. Math. 38,
  Amer. Math. Soc., 1978, DOI: `10.1090/cbms/038`.
* S. Negaard-Paper, *Attractors and Attracting Neighborhoods for Multiflows*,
  arXiv:1905.06473 (2019).
* C. Thieme, *Multiflows: A New Technique for Filippov Systems and Differential Inclusions*,
  arXiv:1905.07051 (2019).
-/

public section

open Set TopologicalSpace
open scoped NNReal SetRel

namespace PaperLib.Dynamics

namespace Multiflow

section Invariance

variable {X : Type*} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is **confining** for a multiflow $\Phi$ if $\Phi^t(S) \subseteq S$
for all $t \ge 0$. -/
@[expose] def IsConfining (Φ : Multiflow X) (S : Set X) : Prop :=
  ∀ t : ℝ≥0, (Φ t).image S ⊆ S

/-- Definitional equality for `Multiflow.IsConfining`. -/
lemma isConfining_def (Φ : Multiflow X) (S : Set X) :
    Φ.IsConfining S = ∀ t : ℝ≥0, (Φ t).image S ⊆ S := rfl

@[grind =]
lemma isConfining_iff {Φ : Multiflow X} {S : Set X} :
    Φ.IsConfining S ↔ ∀ t : ℝ≥0, (Φ t).image S ⊆ S := Iff.rfl

lemma isConfining_iff_forall_pos {Φ : Multiflow X} {S : Set X} :
    Φ.IsConfining S ↔ ∀ t : ℝ≥0, 0 < t → (Φ t).image S ⊆ S := by
  refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact h t (pos_iff_ne_zero.mpr ht)

/-- A subset $S \subseteq X$ is **rejecting** for $\Phi$ if $(\Phi^t)^*(S) \subseteq S$ for all
$t \ge 0$. -/
@[expose] def IsRejecting (Φ : Multiflow X) (S : Set X) : Prop :=
  ∀ t : ℝ≥0, (Φ t).inv.image S ⊆ S

/-- Definitional equality for `Multiflow.IsRejecting`. -/
lemma isRejecting_def (Φ : Multiflow X) (S : Set X) :
    Φ.IsRejecting S = ∀ t : ℝ≥0, (Φ t).inv.image S ⊆ S := rfl

@[grind =]
lemma isRejecting_iff {Φ : Multiflow X} {S : Set X} :
    Φ.IsRejecting S ↔ ∀ t : ℝ≥0, (Φ t).inv.image S ⊆ S := Iff.rfl

/-- A subset $S \subseteq X$ is **backward complete** for $\Phi$ if $S \subseteq \Phi^t(S)$ for
all $t \ge 0$. -/
@[expose] def IsBackwardComplete (Φ : Multiflow X) (S : Set X) : Prop :=
  ∀ t : ℝ≥0, S ⊆ (Φ t).image S

/-- Definitional equality for `Multiflow.IsBackwardComplete`. -/
lemma isBackwardComplete_def (Φ : Multiflow X) (S : Set X) :
    Φ.IsBackwardComplete S = ∀ t : ℝ≥0, S ⊆ (Φ t).image S := rfl

@[grind =]
lemma isBackwardComplete_iff {Φ : Multiflow X} {S : Set X} :
    Φ.IsBackwardComplete S ↔ ∀ t : ℝ≥0, S ⊆ (Φ t).image S := Iff.rfl

/-- A subset $S \subseteq X$ is **forward complete** for $\Phi$ if $S \subseteq (\Phi^t)^*(S)$
for all $t \ge 0$. -/
@[expose] def IsForwardComplete (Φ : Multiflow X) (S : Set X) : Prop :=
  ∀ t : ℝ≥0, S ⊆ (Φ t).inv.image S

/-- Definitional equality for `Multiflow.IsForwardComplete`. -/
lemma isForwardComplete_def (Φ : Multiflow X) (S : Set X) :
    Φ.IsForwardComplete S = ∀ t : ℝ≥0, S ⊆ (Φ t).inv.image S := rfl

@[grind =]
lemma isForwardComplete_iff {Φ : Multiflow X} {S : Set X} :
    Φ.IsForwardComplete S ↔ ∀ t : ℝ≥0, S ⊆ (Φ t).inv.image S := Iff.rfl

/-- A subset $S \subseteq X$ is **invariant** for $\Phi$ if $\Phi^t(S) = S$ for all $t \ge 0$. -/
@[expose] def IsInvariant (Φ : Multiflow X) (S : Set X) : Prop :=
  ∀ t : ℝ≥0, (Φ t).image S = S

/-- Definitional equality for `Multiflow.IsInvariant`. -/
lemma isInvariant_def (Φ : Multiflow X) (S : Set X) :
    Φ.IsInvariant S = ∀ t : ℝ≥0, (Φ t).image S = S := rfl

@[grind =]
lemma isInvariant_iff {Φ : Multiflow X} {S : Set X} :
    Φ.IsInvariant S ↔ ∀ t : ℝ≥0, (Φ t).image S = S := Iff.rfl

lemma isInvariant_iff_forall_pos {Φ : Multiflow X} {S : Set X} :
    Φ.IsInvariant S ↔ ∀ t : ℝ≥0, 0 < t → (Φ t).image S = S := by
  refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact h t (pos_iff_ne_zero.mpr ht)

/-- A subset $S \subseteq X$ is **$*$-invariant** for $\Phi$ if $(\Phi^t)^*(S) = S$ for all
$t \ge 0$. -/
@[expose] def IsStarInvariant (Φ : Multiflow X) (S : Set X) : Prop :=
  ∀ t : ℝ≥0, (Φ t).inv.image S = S

/-- Definitional equality for `Multiflow.IsStarInvariant`. -/
lemma isStarInvariant_def (Φ : Multiflow X) (S : Set X) :
    Φ.IsStarInvariant S = ∀ t : ℝ≥0, (Φ t).inv.image S = S := rfl

@[grind =]
lemma isStarInvariant_iff {Φ : Multiflow X} {S : Set X} :
    Φ.IsStarInvariant S ↔ ∀ t : ℝ≥0, (Φ t).inv.image S = S := Iff.rfl

/-- A subset $U \subseteq X$ is **strictly confining** for $\Phi$ if
$\Phi^t(U) \subseteq \mathrm{int}(U)$ for all $t > 0$. -/
@[expose] def IsStrictlyConfining (Φ : Multiflow X) (U : Set X) : Prop :=
  ∀ t : ℝ≥0, 0 < t → (Φ t).image U ⊆ interior U

/-- Definitional equality for `Multiflow.IsStrictlyConfining`. -/
lemma isStrictlyConfining_def (Φ : Multiflow X) (U : Set X) :
    Φ.IsStrictlyConfining U = ∀ t : ℝ≥0, 0 < t → (Φ t).image U ⊆ interior U := rfl

@[grind =]
lemma isStrictlyConfining_iff {Φ : Multiflow X} {U : Set X} :
    Φ.IsStrictlyConfining U ↔ ∀ t : ℝ≥0, 0 < t → (Φ t).image U ⊆ interior U := Iff.rfl

/-- A subset $U \subseteq X$ is **eventually confining** for $\Phi$ if there exists $T > 0$ such
that $\Phi^t(U) \subseteq U$ for all $t \ge T$. -/
@[expose] def IsEventuallyConfining (Φ : Multiflow X) (U : Set X) : Prop :=
  ∃ T : ℝ≥0, 0 < T ∧ ∀ t ≥ T, (Φ t).image U ⊆ U

/-- Definitional equality for `Multiflow.IsEventuallyConfining`. -/
lemma isEventuallyConfining_def (Φ : Multiflow X) (U : Set X) :
    Φ.IsEventuallyConfining U = ∃ T : ℝ≥0, 0 < T ∧ ∀ t ≥ T, (Φ t).image U ⊆ U := rfl

@[grind =]
lemma isEventuallyConfining_iff {Φ : Multiflow X} {U : Set X} :
    Φ.IsEventuallyConfining U ↔ ∃ T : ℝ≥0, 0 < T ∧ ∀ t ≥ T, (Φ t).image U ⊆ U := Iff.rfl

/-- A subset $U \subseteq X$ is **eventually strictly confining** for $\Phi$ if there exists
$T > 0$ such that $\Phi^t(U) \subseteq \mathrm{int}(U)$ for all $t \ge T$. -/
@[expose] def IsEventuallyStrictlyConfining (Φ : Multiflow X) (U : Set X) : Prop :=
  ∃ T : ℝ≥0, 0 < T ∧ ∀ t ≥ T, (Φ t).image U ⊆ interior U

/-- Definitional equality for `Multiflow.IsEventuallyStrictlyConfining`. -/
lemma isEventuallyStrictlyConfining_def (Φ : Multiflow X) (U : Set X) :
    Φ.IsEventuallyStrictlyConfining U =
      ∃ T : ℝ≥0, 0 < T ∧ ∀ t ≥ T, (Φ t).image U ⊆ interior U := rfl

@[grind =]
lemma isEventuallyStrictlyConfining_iff {Φ : Multiflow X} {U : Set X} :
    Φ.IsEventuallyStrictlyConfining U ↔
      ∃ T : ℝ≥0, 0 < T ∧ ∀ t ≥ T, (Φ t).image U ⊆ interior U := Iff.rfl

/-- A subset $B \subseteq X$ is an **attractor block** for $\Phi$ if
$\Phi^t(\overline{B}) \subseteq \mathrm{int}(B)$ for all $t > 0$. -/
@[expose] def IsAttractorBlock (Φ : Multiflow X) (B : Set X) : Prop :=
  ∀ t : ℝ≥0, 0 < t → (Φ t).image (closure B) ⊆ interior B

/-- Definitional equality for `Multiflow.IsAttractorBlock`. -/
lemma isAttractorBlock_def (Φ : Multiflow X) (B : Set X) :
    Φ.IsAttractorBlock B = ∀ t : ℝ≥0, 0 < t → (Φ t).image (closure B) ⊆ interior B := rfl

@[grind =]
lemma isAttractorBlock_iff {Φ : Multiflow X} {B : Set X} :
    Φ.IsAttractorBlock B ↔ ∀ t : ℝ≥0, 0 < t → (Φ t).image (closure B) ⊆ interior B := Iff.rfl

lemma IsInvariant.isConfining {Φ : Multiflow X} {S : Set X} (h : Φ.IsInvariant S) :
    Φ.IsConfining S := fun t ↦ (h t).subset

lemma IsConfining.isEventuallyConfining {Φ : Multiflow X} {U : Set X} (h : Φ.IsConfining U) :
    Φ.IsEventuallyConfining U :=
  ⟨1, zero_lt_one, fun t _ ↦ h t⟩

lemma IsStrictlyConfining.isConfining {Φ : Multiflow X} {U : Set X}
    (h : Φ.IsStrictlyConfining U) : Φ.IsConfining U :=
  isConfining_iff_forall_pos.mpr fun t ht ↦ (h t ht).trans interior_subset

lemma IsStrictlyConfining.isEventuallyStrictlyConfining {Φ : Multiflow X} {U : Set X}
    (h : Φ.IsStrictlyConfining U) : Φ.IsEventuallyStrictlyConfining U :=
  ⟨1, zero_lt_one, fun t ht ↦ h t (lt_of_lt_of_le zero_lt_one ht)⟩

lemma IsEventuallyStrictlyConfining.isEventuallyConfining {Φ : Multiflow X} {U : Set X}
    (h : Φ.IsEventuallyStrictlyConfining U) : Φ.IsEventuallyConfining U :=
  let ⟨T, hT, hsub⟩ := h
  ⟨T, hT, fun t ht ↦ (hsub t ht).trans interior_subset⟩

lemma IsConfining.slice {Φ : Multiflow X} {U : Set X} (h : Φ.IsConfining U) (t : ℝ≥0) :
    PaperLib.SetRel.IsConfining (Φ t) U :=
  PaperLib.SetRel.isConfining_iff.mpr (h t)

lemma IsStrictlyConfining.slice {Φ : Multiflow X} {U : Set X}
    (h : Φ.IsStrictlyConfining U) {t : ℝ≥0} (ht : 0 < t) :
    PaperLib.SetRel.IsStrictlyConfining (Φ t) U :=
  PaperLib.SetRel.isStrictlyConfining_iff.mpr (h t ht)

private lemma exists_nat_pos_mul_ge (τ : ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    ∃ N : ℕ, 0 < N ∧ τ ≤ (N : ℝ≥0) * t := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((τ : ℝ) / (t : ℝ))
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  change (τ : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (t : ℝ)
  have htR : (0 : ℝ) < (t : ℝ) := ht
  have hlt : (τ : ℝ) < (N : ℝ) * (t : ℝ) := (div_lt_iff₀ htR).mp hN
  have hle : (N : ℝ) * (t : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * (t : ℝ) := by
    push_cast
    nlinarith [htR]
  linarith

lemma IsEventuallyConfining.slice {Φ : Multiflow X} {U : Set X}
    (h : Φ.IsEventuallyConfining U) {t : ℝ≥0} (ht : 0 < t) :
    PaperLib.SetRel.IsEventuallyConfining (Φ t) U := by
  rcases h with ⟨T, _, hsub⟩
  obtain ⟨N, hNpos, hNT⟩ := exists_nat_pos_mul_ge T ht
  rw [PaperLib.SetRel.isEventuallyConfining_iff]
  refine ⟨N, hNpos, fun n hn ↦ ?_⟩
  rw [← Φ.slice_nat_mul n t]
  refine hsub ((n : ℝ≥0) * t) ?_
  exact hNT.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (zero_le : (0 : ℝ≥0) ≤ t))

lemma IsEventuallyStrictlyConfining.slice {Φ : Multiflow X} {U : Set X}
    (h : Φ.IsEventuallyStrictlyConfining U) {t : ℝ≥0} (ht : 0 < t) :
    PaperLib.SetRel.IsEventuallyStrictlyConfining (Φ t) U := by
  rcases h with ⟨T, _, hsub⟩
  obtain ⟨N, hNpos, hNT⟩ := exists_nat_pos_mul_ge T ht
  rw [PaperLib.SetRel.isEventuallyStrictlyConfining_iff]
  refine ⟨N, hNpos, fun n hn ↦ ?_⟩
  rw [← Φ.slice_nat_mul n t]
  refine hsub ((n : ℝ≥0) * t) ?_
  exact hNT.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (zero_le : (0 : ℝ≥0) ≤ t))

lemma IsConfining.image {Φ : Multiflow X} {U : Set X} (h : Φ.IsConfining U) (s : ℝ≥0) :
    Φ.IsConfining ((Φ s).image U) := by
  intro t
  rw [← Φ.image_slice_add, add_comm s t, Φ.image_slice_add]
  exact SetRel.image_subset_image (h t)

lemma IsEventuallyConfining.image {Φ : Multiflow X} {U : Set X}
    (h : Φ.IsEventuallyConfining U) (s : ℝ≥0) :
    Φ.IsEventuallyConfining ((Φ s).image U) := by
  rcases h with ⟨T, hT, hsub⟩
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  rw [← Φ.image_slice_add, add_comm s t, Φ.image_slice_add]
  exact SetRel.image_subset_image (hsub t ht)

/-- The union of any collection of $\Phi$-invariant subsets is $\Phi$-invariant. -/
theorem isInvariant_sUnion {Φ : Multiflow X} {𝒜 : Set (Set X)}
    (h𝒜 : ∀ A ∈ 𝒜, Φ.IsInvariant A) :
    Φ.IsInvariant (⋃₀ 𝒜) :=
  fun t ↦ PaperLib.SetRel.isRelInvariant_iff.mp
    (PaperLib.SetRel.isRelInvariant_sUnion fun A hA ↦
      PaperLib.SetRel.isRelInvariant_iff.mpr (h𝒜 A hA t))

/-- The intersection of any collection of $\Phi$-invariant subsets is $\Phi$-confining. -/
theorem isConfining_sInter {Φ : Multiflow X} {𝒜 : Set (Set X)}
    (h𝒜 : ∀ A ∈ 𝒜, Φ.IsInvariant A) :
    Φ.IsConfining (⋂₀ 𝒜) :=
  fun t ↦ PaperLib.SetRel.isConfining_iff.mp
    (PaperLib.SetRel.isConfining_sInter fun A hA ↦
      PaperLib.SetRel.isRelInvariant_iff.mpr (h𝒜 A hA t))

end Invariance

section OmegaLimit

variable {X : Type*} [TopologicalSpace X]

/-- The **strict $\omega$-limit set** of $U \subseteq X$ under a multiflow $\Phi$ is
$\hat{\omega}(U; \Phi) = \bigcap_{t \ge 0} \overline{\bigcup_{s \ge t} \Phi^s(U)}$. -/
@[expose] def strictOmegaLimit (Φ : Multiflow X) (U : Set X) : Set X :=
  ⋂ t : ℝ≥0, closure (⋃ s ≥ t, (Φ s).image U)

/-- Definitional equality for `Multiflow.strictOmegaLimit`. -/
lemma strictOmegaLimit_def (Φ : Multiflow X) (U : Set X) :
    Φ.strictOmegaLimit U = ⋂ t : ℝ≥0, closure (⋃ s ≥ t, (Φ s).image U) := rfl

lemma mem_strictOmegaLimit_iff {Φ : Multiflow X} {U : Set X} {x : X} :
    x ∈ Φ.strictOmegaLimit U ↔ ∀ t : ℝ≥0, x ∈ closure (⋃ s ≥ t, (Φ s).image U) := by
  simp [strictOmegaLimit_def]

lemma isClosed_strictOmegaLimit (Φ : Multiflow X) (U : Set X) :
    IsClosed (Φ.strictOmegaLimit U) :=
  isClosed_iInter fun _ ↦ isClosed_closure

lemma strictOmegaLimit_mono {Φ : Multiflow X} {U V : Set X} (h : U ⊆ V) :
    Φ.strictOmegaLimit U ⊆ Φ.strictOmegaLimit V :=
  iInter_mono fun _ ↦ closure_mono <| iUnion₂_mono fun _ _ ↦ SetRel.image_subset_image h

/-- The **confining family** $\mathfrak{K}(U; \Phi)$ consists of all closed $\Phi$-confining
subsets $K \subseteq X$ containing some forward image $\Phi^t(U)$ ($t > 0$). -/
@[expose] def confiningFamilies (Φ : Multiflow X) (U : Set X) : Set (Set X) :=
  {K : Set X | IsClosed K ∧ Φ.IsConfining K ∧ ∃ t : ℝ≥0, 0 < t ∧ (Φ t).image U ⊆ K}

/-- Definitional equality for `Multiflow.confiningFamilies`. -/
lemma confiningFamilies_def (Φ : Multiflow X) (U : Set X) :
    Φ.confiningFamilies U =
      {K : Set X | IsClosed K ∧ Φ.IsConfining K ∧ ∃ t : ℝ≥0, 0 < t ∧ (Φ t).image U ⊆ K} := rfl

@[grind =]
lemma mem_confiningFamilies_iff {Φ : Multiflow X} {U K : Set X} :
    K ∈ Φ.confiningFamilies U ↔
      IsClosed K ∧ Φ.IsConfining K ∧ ∃ t : ℝ≥0, 0 < t ∧ (Φ t).image U ⊆ K := Iff.rfl

/-- The **$\omega$-limit set** of $U \subseteq X$ under a multiflow $\Phi$ is
$\omega(U; \Phi) = \bigcap \mathfrak{K}(U; \Phi)$. -/
@[expose] def omegaLimit (Φ : Multiflow X) (U : Set X) : Set X :=
  ⋂₀ Φ.confiningFamilies U

/-- Definitional equality for `Multiflow.omegaLimit`. -/
lemma omegaLimit_def (Φ : Multiflow X) (U : Set X) :
    Φ.omegaLimit U = ⋂₀ Φ.confiningFamilies U := rfl

lemma mem_omegaLimit_iff {Φ : Multiflow X} {U : Set X} {x : X} :
    x ∈ Φ.omegaLimit U ↔ ∀ K ∈ Φ.confiningFamilies U, x ∈ K := by
  simp [omegaLimit_def]

lemma isClosed_omegaLimit (Φ : Multiflow X) (U : Set X) : IsClosed (Φ.omegaLimit U) :=
  isClosed_sInter fun _ hK ↦ hK.1

lemma univ_mem_confiningFamilies (Φ : Multiflow X) (U : Set X) :
    Set.univ ∈ Φ.confiningFamilies U :=
  ⟨isClosed_univ, fun _ _ _ ↦ mem_univ _, 1, zero_lt_one, subset_univ _⟩

lemma confiningFamilies_anti {Φ : Multiflow X} {U V : Set X} (h : U ⊆ V) :
    Φ.confiningFamilies V ⊆ Φ.confiningFamilies U := by
  rintro K ⟨hKc, hKconf, t, ht, hsub⟩
  exact ⟨hKc, hKconf, t, ht, (SetRel.image_subset_image h).trans hsub⟩

lemma omegaLimit_mono {Φ : Multiflow X} {U V : Set X} (h : U ⊆ V) :
    Φ.omegaLimit U ⊆ Φ.omegaLimit V :=
  sInter_subset_sInter (confiningFamilies_anti h)

lemma image_subset_of_mem_confiningFamilies {Φ : Multiflow X} {U K : Set X}
    (hK : K ∈ Φ.confiningFamilies U) {T t : ℝ≥0} (hT : (Φ T).image U ⊆ K) (hle : T ≤ t) :
    (Φ t).image U ⊆ K := by
  obtain ⟨s, rfl⟩ := exists_add_of_le hle
  rw [Φ.image_slice_add]
  exact (SetRel.image_subset_image hT).trans (hK.2.1 s)

lemma sInter_mem_confiningFamilies_of_finite {Φ : Multiflow X} {U : Set X}
    {ℱ : Set (Set X)} (hfin : ℱ.Finite) (hsub : ℱ ⊆ Φ.confiningFamilies U) :
    ⋂₀ ℱ ∈ Φ.confiningFamilies U := by
  classical
  refine ⟨isClosed_sInter fun K hK ↦ (hsub hK).1, ?_, ?_⟩
  · intro t y hy
    rw [mem_sInter]
    intro K hK
    exact (hsub hK).2.1 t (SetRel.image_subset_image (sInter_subset_of_mem hK) hy)
  · choose tFn _htFnPos htFnSub using fun K (hK : K ∈ ℱ) ↦ (hsub hK).2.2
    let T : ℝ≥0 := max 1 (hfin.toFinset.sup fun K ↦ if hK : K ∈ ℱ then tFn K hK else 0)
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨T, hTpos, ?_⟩
    rw [subset_sInter_iff]
    intro K hK
    have hKfin : K ∈ hfin.toFinset := hfin.mem_toFinset.mpr hK
    have htle : tFn K hK ≤ T := by
      have hsup :
          tFn K hK ≤ hfin.toFinset.sup (fun K ↦ if hK : K ∈ ℱ then tFn K hK else 0) := by
        simpa [hK] using
          Finset.le_sup (f := fun K ↦ if hK : K ∈ ℱ then tFn K hK else 0) hKfin
      exact hsup.trans (le_max_right _ _)
    exact image_subset_of_mem_confiningFamilies (hsub hK) (htFnSub K hK) htle

/-- Fixed-time strict $\omega$-limit inclusion: $\hat{\omega}(U; \Phi^t) \subseteq
\hat{\omega}(U; \Phi)$ for all $t > 0$. -/
theorem strictOmegaLimit_slice_subset_strictOmegaLimit (Φ : Multiflow X) (U : Set X)
    {t : ℝ≥0} (ht : 0 < t) :
    PaperLib.SetRel.strictOmegaLimit (Φ t) U ⊆ Φ.strictOmegaLimit U := by
  intro x hx
  rw [mem_strictOmegaLimit_iff]
  intro s
  obtain ⟨m, _hmpos, hms⟩ := exists_nat_pos_mul_ge s ht
  have hsub : (⋃ n ≥ m, (PaperLib.SetRel.iterateComp (Φ t) n).image U) ⊆
      ⋃ r ≥ s, (Φ r).image U := by
    refine iUnion₂_subset fun n hn ↦ ?_
    rw [← Φ.slice_nat_mul n t]
    intro y hy
    exact mem_iUnion₂.2 ⟨(n : ℝ≥0) * t,
      hms.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (zero_le : (0 : ℝ≥0) ≤ t)), hy⟩
  exact closure_mono hsub (PaperLib.SetRel.mem_strictOmegaLimit_iff.mp hx m)

/-- Fixed-time $\omega$-limit inclusion: $\omega(U; \Phi^t) \subseteq \omega(U; \Phi)$ for all
$t > 0$. -/
theorem omegaLimit_slice_subset_omegaLimit (Φ : Multiflow X) (U : Set X)
    {t : ℝ≥0} (ht : 0 < t) :
    PaperLib.SetRel.omegaLimit (Φ t) U ⊆ Φ.omegaLimit U := by
  rw [PaperLib.SetRel.omegaLimit_def, omegaLimit_def]
  refine sInter_subset_sInter ?_
  rintro K ⟨hKc, hKconf, τ, _, hsub⟩
  obtain ⟨n, _, hnt⟩ := exists_nat_pos_mul_ge τ ht
  rw [PaperLib.SetRel.mem_confiningFamilies_iff]
  refine ⟨hKc, PaperLib.SetRel.isConfining_iff.mpr (hKconf t), n, ?_⟩
  rw [← Φ.slice_nat_mul n t]
  obtain ⟨α, hα⟩ := exists_add_of_le hnt
  rw [hα, Φ.image_slice_add]
  exact (SetRel.image_subset_image hsub).trans (hKconf α)

/-- When $U$ is eventually confining for $\Phi$, the fixed-time strict $\omega$-limit sets equal
the multiflow strict $\omega$-limit set: $\hat{\omega}(U; \Phi^t) = \hat{\omega}(U; \Phi)$ for
all $t > 0$. -/
theorem strictOmegaLimit_slice_eq_strictOmegaLimit_of_isEventuallyConfining {Φ : Multiflow X}
    {U : Set X} (hev : Φ.IsEventuallyConfining U) {t : ℝ≥0} (ht : 0 < t) :
    PaperLib.SetRel.strictOmegaLimit (Φ t) U = Φ.strictOmegaLimit U := by
  refine Subset.antisymm (strictOmegaLimit_slice_subset_strictOmegaLimit Φ U ht) ?_
  rcases hev with ⟨t₀, _, ht₀⟩
  intro x hx
  rw [PaperLib.SetRel.mem_strictOmegaLimit_iff]
  intro m
  have hsub : (⋃ s ≥ (m : ℝ≥0) * t + t₀, (Φ s).image U) ⊆
      ⋃ k ≥ m, (PaperLib.SetRel.iterateComp (Φ t) k).image U := by
    refine iUnion₂_subset fun s hs ↦ ?_
    obtain ⟨α, rfl⟩ := exists_add_of_le hs
    have hcomp : (Φ ((m : ℝ≥0) * t + t₀ + α)).image U ⊆ (Φ ((m : ℝ≥0) * t)).image U := by
      rw [add_assoc, add_comm ((m : ℝ≥0) * t) (t₀ + α), Φ.image_slice_add]
      exact SetRel.image_subset_image (ht₀ (t₀ + α) le_self_add)
    rw [Φ.slice_nat_mul m t] at hcomp
    intro y hy
    exact mem_iUnion₂.2 ⟨m, le_rfl, hcomp hy⟩
  exact closure_mono hsub (mem_strictOmegaLimit_iff.mp hx ((m : ℝ≥0) * t + t₀))

/-- Always $\hat{\omega}(U; \Phi) \subseteq \omega(U; \Phi)$. -/
theorem strictOmegaLimit_subset_omegaLimit (Φ : Multiflow X) (U : Set X) :
    Φ.strictOmegaLimit U ⊆ Φ.omegaLimit U := by
  intro x hx K hK
  rcases hK with ⟨hKc, hKconf, T, _, hsub⟩
  have htail : (⋃ t ≥ T, (Φ t).image U) ⊆ K := by
    refine iUnion₂_subset fun t ht ↦ ?_
    exact image_subset_of_mem_confiningFamilies ⟨hKc, hKconf, T, ‹_›, hsub⟩ hsub ht
  exact closure_minimal htail hKc (mem_strictOmegaLimit_iff.mp hx T)

section Compact

variable [CompactSpace X]

lemma image_mem_confiningFamilies {Φ : Multiflow X} {U K : Set X}
    (hK : K ∈ Φ.confiningFamilies U) (t : ℝ≥0) :
    (Φ t).image K ∈ Φ.confiningFamilies U := by
  rcases hK with ⟨hKc, hKconf, τ, hτ, hsub⟩
  refine ⟨PaperLib.SetRel.isClosed_image_of_compact (Φ.isClosed_slice t) hKc,
    hKconf.image t, τ + t, add_pos_of_pos_of_nonneg hτ (zero_le : (0 : ℝ≥0) ≤ t), ?_⟩
  rw [Φ.image_slice_add]
  exact SetRel.image_subset_image hsub

/-- Every open neighborhood of $\omega(U; \Phi)$ on a compact space contains some
$K \in \mathfrak{K}(U; \Phi)$. -/
theorem exists_mem_confiningFamilies_subset_of_isOpen {Φ : Multiflow X} (U : Set X)
    {W : Set X} (hW : IsOpen W) (hsub : Φ.omegaLimit U ⊆ W) :
    ∃ K ∈ Φ.confiningFamilies U, K ⊆ W := by
  have hcompact : IsCompact (Wᶜ) := hW.isClosed_compl.isCompact
  have hinter' : Wᶜ ⊆ ⋃ K ∈ Φ.confiningFamilies U, Kᶜ := by
    intro x hx
    by_contra hnot
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hnot
    have hxom : x ∈ Φ.omegaLimit U := fun K hK ↦ hnot K hK
    exact absurd (hsub hxom) hx
  obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ :=
    hcompact.elim_finite_subcover_image
      (fun K hK ↦ isOpen_compl_iff.mpr (mem_confiningFamilies_iff.mp hK).1)
      hinter'
  refine ⟨⋂₀ (ℱ : Set (Set X)), sInter_mem_confiningFamilies_of_finite hℱfin hℱsub, ?_⟩
  intro x hx
  by_contra hxW
  have hx' := hℱcov hxW
  simp only [mem_iUnion, mem_compl_iff, exists_prop] at hx'
  rcases hx' with ⟨K, hKℱ, hxK⟩
  exact hxK (hx K hKℱ)

/-- On a compact space, $\omega(U; \Phi)$ is $\Phi$-invariant for every subset $U \subseteq X$. -/
theorem isInvariant_omegaLimit (Φ : Multiflow X) (U : Set X) :
    Φ.IsInvariant (Φ.omegaLimit U) := by
  intro t
  refine Subset.antisymm ?_ ?_
  · intro y hy K hK
    exact hK.2.1 t (SetRel.image_subset_image (sInter_subset_of_mem hK) hy)
  · intro y hy
    let preY : Set X := {x : X | (x, y) ∈ Φ t}
    have hpreY : IsClosed preY :=
      (Φ.isClosed_slice t).preimage (continuous_id.prodMk continuous_const)
    by_contra hnot
    have hdisj : Disjoint preY (⋂ K ∈ Φ.confiningFamilies U, K) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hnot ⟨x, fun K hK ↦ mem_iInter₂.1 hx2 K hK, hx1⟩
    have hcov : preY ⊆ ⋃ K ∈ Φ.confiningFamilies U, Kᶜ := by
      intro x hx
      by_contra hnx
      simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hnx
      exact hdisj.le_bot ⟨hx, mem_iInter₂.2 fun K hK ↦ hnx K hK⟩
    obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ :=
      hpreY.isCompact.elim_finite_subcover_image
        (fun K hK ↦ isOpen_compl_iff.mpr (mem_confiningFamilies_iff.mp hK).1) hcov
    have hKinter : ⋂₀ (ℱ : Set (Set X)) ∈ Φ.confiningFamilies U :=
      sInter_mem_confiningFamilies_of_finite hℱfin hℱsub
    have hyRK : y ∈ (Φ t).image (⋂₀ (ℱ : Set (Set X))) :=
      hy _ (image_mem_confiningFamilies hKinter t)
    rcases hyRK with ⟨x, hxK, hxy⟩
    have hx' := hℱcov hxy
    simp only [mem_iUnion, mem_compl_iff, exists_prop] at hx'
    rcases hx' with ⟨K, hKℱ, hxnK⟩
    exact hxnK (hxK K hKℱ)

/-- On a compact space, if $B$ is closed and $\Phi^t(B) \subseteq B$ for all $t \ge T$ ($T > 0$),
then $K_T = \bigcap_{s \in [0, T]} \Phi^s(B)$ and every forward image $\Phi^u(K_T)$ ($u \ge 0$)
belong to $\mathfrak{K}(B; \Phi)$. -/
theorem iInter_image_Icc_mem_confiningFamilies (Φ : Multiflow X) {B : Set X} (hB : IsClosed B)
    {T : ℝ≥0} (hT : 0 < T) (hsub : ∀ t ≥ T, (Φ t).image B ⊆ B) :
    let K := ⋂ s ∈ Icc (0 : ℝ≥0) T, (Φ s).image B
    K ∈ Φ.confiningFamilies B ∧ ∀ u : ℝ≥0, (Φ u).image K ∈ Φ.confiningFamilies B := by
  intro K
  have hKclosed : IsClosed K :=
    isClosed_biInter fun s _ ↦ PaperLib.SetRel.isClosed_image_of_compact (Φ.isClosed_slice s) hB
  have hKconf : Φ.IsConfining K := by
    intro t y hy
    rw [mem_iInter₂]
    intro s hs
    rcases le_or_gt t s with hts | hst
    · obtain ⟨k, rfl⟩ := exists_add_of_le hts
      have hk : k ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, le_trans le_add_self hs.2⟩
      have hKsub : K ⊆ (Φ k).image B := iInter₂_subset k hk
      have hy' := SetRel.image_subset_image hKsub hy
      rwa [← Φ.image_slice_add, add_comm k t] at hy'
    · have hTpos : (0 : ℝ) < (T : ℝ) := hT
      let n : ℕ := Nat.floor (((t : ℝ) - (s : ℝ)) / (T : ℝ)) + 1
      have hn_gt : ((t : ℝ) - (s : ℝ)) / (T : ℝ) < (n : ℝ) := by
        simpa [n] using Nat.lt_floor_add_one (((t : ℝ) - (s : ℝ)) / (T : ℝ))
      have hn_le : (Nat.floor (((t : ℝ) - (s : ℝ)) / (T : ℝ)) : ℝ) ≤
          ((t : ℝ) - (s : ℝ)) / (T : ℝ) := by
        apply Nat.floor_le
        exact div_nonneg (sub_nonneg.mpr (le_of_lt hst)) hTpos.le
      have hk0 : (0 : ℝ) ≤ (n : ℝ) * (T : ℝ) + (s : ℝ) - (t : ℝ) := by
        have hmul := (div_lt_iff₀ hTpos).mp hn_gt
        linarith
      have hkT : (n : ℝ) * (T : ℝ) + (s : ℝ) - (t : ℝ) ≤ (T : ℝ) := by
        have hmul := (le_div_iff₀ hTpos).mp hn_le
        have hcast : (n : ℝ) = (Nat.floor (((t : ℝ) - (s : ℝ)) / (T : ℝ)) : ℝ) + 1 := by
          simp [n]
        rw [hcast, add_mul, one_mul]
        linarith
      let k : ℝ≥0 := ⟨(n : ℝ) * (T : ℝ) + (s : ℝ) - (t : ℝ), hk0⟩
      have hk_mem : k ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, hkT⟩
      have hKsub : K ⊆ (Φ k).image B := iInter₂_subset k hk_mem
      have hy' := SetRel.image_subset_image hKsub hy
      rw [← Φ.image_slice_add] at hy'
      have htk : k + t = s + (n : ℝ≥0) * T := by
        apply Subtype.ext
        change ((n : ℝ) * (T : ℝ) + (s : ℝ) - (t : ℝ)) + (t : ℝ) =
          (s : ℝ) + (n : ℝ) * (T : ℝ)
        ring
      rw [htk, add_comm s _, Φ.image_slice_add] at hy'
      have hnT : T ≤ (n : ℝ≥0) * T := by
        have hn1 : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast Nat.succ_pos _
        simpa using mul_le_mul_of_nonneg_right hn1 (zero_le : (0 : ℝ≥0) ≤ T)
      exact SetRel.image_subset_image (hsub ((n : ℝ≥0) * T) hnT) hy'
  have h2T : (Φ (T + T)).image B ⊆ K := by
    rw [subset_iInter₂_iff]
    intro s hs
    have heq : T + T = (T + (T - s)) + s := by
      have h1 : T - s + s = T := tsub_add_cancel_of_le hs.2
      rw [add_assoc, h1]
    rw [heq, Φ.image_slice_add]
    exact SetRel.image_subset_image (hsub (T + (T - s)) le_self_add)
  have hKmem : K ∈ Φ.confiningFamilies B :=
    ⟨hKclosed, hKconf, T + T, add_pos hT hT, h2T⟩
  exact ⟨hKmem, fun u ↦ image_mem_confiningFamilies hKmem u⟩

/-- If $B$ is closed and eventually confining for $\Phi$ on a compact space, then
$\omega(B; \Phi) \subseteq \hat{\omega}(B; \Phi)$. -/
theorem omegaLimit_subset_strictOmegaLimit_of_isClosed_of_isEventuallyConfining
    {Φ : Multiflow X} {B : Set X} (hB : IsClosed B) (hev : Φ.IsEventuallyConfining B) :
    Φ.omegaLimit B ⊆ Φ.strictOmegaLimit B := by
  rcases hev with ⟨T, hT, hsub⟩
  obtain ⟨_, hImg⟩ := iInter_image_Icc_mem_confiningFamilies Φ hB hT hsub
  let K : Set X := ⋂ s ∈ Icc (0 : ℝ≥0) T, (Φ s).image B
  have hKsub : K ⊆ B := by
    have h0 : (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) T := ⟨le_rfl, zero_le⟩
    have hsub0 : K ⊆ (Φ 0).image B := iInter₂_subset 0 h0
    simpa using hsub0
  intro x hx
  rw [mem_strictOmegaLimit_iff]
  intro t
  have hmem := hx ((Φ t).image K) (hImg t)
  have himg : (Φ t).image K ⊆ closure (⋃ s ≥ t, (Φ s).image B) :=
    ((SetRel.image_subset_image hKsub).trans (subset_iUnion₂_of_subset t le_rfl Subset.rfl)).trans
      subset_closure
  exact himg hmem

/-- **Four-way $\omega$-limit equivalence**: on a compact space, if $U$ is closed and eventually
confining for a multiflow $\Phi$, then for every $t > 0$,
$\hat{\omega}(U; \Phi^t) = \hat{\omega}(U; \Phi) = \omega(U; \Phi) = \omega(U; \Phi^t)$. -/
theorem omegaLimit_four_way_eq {Φ : Multiflow X} {U : Set X} (hU : IsClosed U)
    (hev : Φ.IsEventuallyConfining U) {t : ℝ≥0} (ht : 0 < t) :
    PaperLib.SetRel.strictOmegaLimit (Φ t) U = Φ.strictOmegaLimit U ∧
      Φ.strictOmegaLimit U = Φ.omegaLimit U ∧
      Φ.omegaLimit U = PaperLib.SetRel.omegaLimit (Φ t) U := by
  have h1 : PaperLib.SetRel.strictOmegaLimit (Φ t) U = Φ.strictOmegaLimit U :=
    strictOmegaLimit_slice_eq_strictOmegaLimit_of_isEventuallyConfining hev ht
  have h2 : Φ.strictOmegaLimit U = Φ.omegaLimit U :=
    Subset.antisymm (strictOmegaLimit_subset_omegaLimit Φ U)
      (omegaLimit_subset_strictOmegaLimit_of_isClosed_of_isEventuallyConfining hU hev)
  have h3 : PaperLib.SetRel.strictOmegaLimit (Φ t) U = PaperLib.SetRel.omegaLimit (Φ t) U :=
    PaperLib.SetRel.omegaLimit_eq_strictOmegaLimit_of_isEventuallyConfining
      (Φ.isClosed_slice t) hU (hev.slice ht)
  exact ⟨h1, h2, h2.symm.trans (h1.symm.trans h3)⟩

/-- On a compact space, if $U$ is closed and eventually confining for $\Phi$, then
$\omega(U; \Phi^s) = \omega(U; \Phi^t)$ for all $s, t > 0$. -/
theorem omegaLimit_slice_eq_slice {Φ : Multiflow X} {U : Set X} (hU : IsClosed U)
    (hev : Φ.IsEventuallyConfining U) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    PaperLib.SetRel.omegaLimit (Φ s) U = PaperLib.SetRel.omegaLimit (Φ t) U := by
  have hs' := (omegaLimit_four_way_eq hU hev hs).2.2
  have ht' := (omegaLimit_four_way_eq hU hev ht).2.2
  exact hs'.symm.trans ht'

end Compact

end OmegaLimit

section Attractors

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is an **attractor** for $\Phi$ if $A$ is compact, $\Phi$-invariant,
and there exists a compact neighborhood $U$ of $A$ ($A \subseteq \mathrm{int}(U)$) such that
$\omega(U; \Phi) = A$. -/
@[expose] def IsAttractor (Φ : Multiflow X) (A : Set X) : Prop :=
  IsCompact A ∧ Φ.IsInvariant A ∧ ∃ U : Set X, IsCompact U ∧ A ⊆ interior U ∧ Φ.omegaLimit U = A

/-- Definitional equality for `Multiflow.IsAttractor`. -/
lemma isAttractor_def (Φ : Multiflow X) (A : Set X) :
    Φ.IsAttractor A =
      (IsCompact A ∧ Φ.IsInvariant A ∧
        ∃ U : Set X, IsCompact U ∧ A ⊆ interior U ∧ Φ.omegaLimit U = A) := rfl

@[grind =]
lemma isAttractor_iff {Φ : Multiflow X} {A : Set X} :
    Φ.IsAttractor A ↔
      IsCompact A ∧ Φ.IsInvariant A ∧
        ∃ U : Set X, IsCompact U ∧ A ⊆ interior U ∧ Φ.omegaLimit U = A := Iff.rfl

/-- A subset $B \subseteq X$ is an **attracting neighborhood associated to $A$** if $B$ is a
compact neighborhood of $A$ satisfying $\omega(B; \Phi) = A$ and $B$ is eventually strictly
confining for $\Phi$. -/
@[expose] def IsAttractingNeighborhoodFor (Φ : Multiflow X) (B A : Set X) : Prop :=
  IsCompact B ∧ A ⊆ interior B ∧ Φ.omegaLimit B = A ∧ Φ.IsEventuallyStrictlyConfining B

/-- Definitional equality for `Multiflow.IsAttractingNeighborhoodFor`. -/
lemma isAttractingNeighborhoodFor_def (Φ : Multiflow X) (B A : Set X) :
    Φ.IsAttractingNeighborhoodFor B A =
      (IsCompact B ∧ A ⊆ interior B ∧ Φ.omegaLimit B = A ∧ Φ.IsEventuallyStrictlyConfining B) :=
  rfl

@[grind =]
lemma isAttractingNeighborhoodFor_iff {Φ : Multiflow X} {B A : Set X} :
    Φ.IsAttractingNeighborhoodFor B A ↔
      IsCompact B ∧ A ⊆ interior B ∧ Φ.omegaLimit B = A ∧ Φ.IsEventuallyStrictlyConfining B :=
  Iff.rfl

/-- A subset $B \subseteq X$ is an **attracting neighborhood** for $\Phi$ if it is compact and
eventually strictly confining for $\Phi$. -/
@[expose] def IsAttractingNeighborhood (Φ : Multiflow X) (B : Set X) : Prop :=
  IsCompact B ∧ Φ.IsEventuallyStrictlyConfining B

/-- Definitional equality for `Multiflow.IsAttractingNeighborhood`. -/
lemma isAttractingNeighborhood_def (Φ : Multiflow X) (B : Set X) :
    Φ.IsAttractingNeighborhood B = (IsCompact B ∧ Φ.IsEventuallyStrictlyConfining B) := rfl

@[grind =]
lemma isAttractingNeighborhood_iff {Φ : Multiflow X} {B : Set X} :
    Φ.IsAttractingNeighborhood B ↔ IsCompact B ∧ Φ.IsEventuallyStrictlyConfining B := Iff.rfl

/-- If $B \subseteq X$ is an attractor block for $\Phi^t$ for some $t > 0$, then $B$ is an
attractor block for every positive integer multiple $\Phi^{n t}$ ($n > 0$). -/
theorem isAttractorBlock_slice_mul_nat (Φ : Multiflow X) {B : Set X} {T : ℝ≥0}
    (hT : PaperLib.SetRel.IsAttractorBlock (Φ T) B) {n : ℕ} (hn : 0 < n) :
    PaperLib.SetRel.IsAttractorBlock (Φ ((n : ℝ≥0) * T)) B := by
  rw [PaperLib.SetRel.isAttractorBlock_iff, Φ.slice_nat_mul]
  rw [PaperLib.SetRel.isAttractorBlock_iff] at hT
  induction n, hn using Nat.le_induction with
  | base => simpa using hT
  | succ k hk ih =>
    rw [PaperLib.SetRel.iterateComp_succ, SetRel.image_comp]
    exact (SetRel.image_subset_image (ih.trans (interior_subset.trans subset_closure))).trans hT

/-- If $B \subseteq X$ is an attractor block for all fixed-time slices $\Phi^s$ with $s \in (0, T]$
($T > 0$), then $B$ is an attractor block for $\Phi$ over all $t > 0$. -/
theorem isAttractorBlock_of_forall_Ioc (Φ : Multiflow X) {B : Set X} {T : ℝ≥0} (hT : 0 < T)
    (hsub : ∀ s ∈ Ioc (0 : ℝ≥0) T, PaperLib.SetRel.IsAttractorBlock (Φ s) B) :
    Φ.IsAttractorBlock B := by
  intro t ht
  have hTpos : (0 : ℝ) < (T : ℝ) := hT
  let n : ℕ := Nat.floor ((t : ℝ) / (T : ℝ))
  have hn_le : (n : ℝ) * (T : ℝ) ≤ (t : ℝ) :=
    (le_div_iff₀ hTpos).mp (Nat.floor_le (div_nonneg t.coe_nonneg hTpos.le))
  have ht_lt : (t : ℝ) < ((n : ℝ) + 1) * (T : ℝ) :=
    (div_lt_iff₀ hTpos).mp (Nat.lt_floor_add_one _)
  let s : ℝ≥0 := ⟨(t : ℝ) - (n : ℝ) * (T : ℝ), sub_nonneg.mpr hn_le⟩
  have hs_lt : s < T := by
    change (t : ℝ) - (n : ℝ) * (T : ℝ) < (T : ℝ)
    linarith
  have ht_eq : t = (n : ℝ≥0) * T + s := by
    apply Subtype.ext
    change (t : ℝ) = (n : ℝ) * (T : ℝ) + ((t : ℝ) - (n : ℝ) * (T : ℝ))
    ring
  rcases eq_or_ne n 0 with hn0 | hn0
  · have hts : t = s := by simpa [hn0] using ht_eq
    exact PaperLib.SetRel.isAttractorBlock_iff.mp (hsub t ⟨ht, hts ▸ hs_lt.le⟩)
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hbase := isAttractorBlock_slice_mul_nat Φ (hsub T ⟨hT, le_rfl⟩) hn_pos
    rcases eq_or_ne s 0 with hs0 | hs0
    · rw [ht_eq, hs0, add_zero]
      exact PaperLib.SetRel.isAttractorBlock_iff.mp hbase
    · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs0
      rw [ht_eq, Φ.image_slice_add]
      exact (SetRel.image_subset_image
        ((PaperLib.SetRel.isAttractorBlock_iff.mp hbase).trans
          (interior_subset.trans subset_closure))).trans
        (PaperLib.SetRel.isAttractorBlock_iff.mp (hsub s ⟨hs_pos, hs_lt.le⟩))

/-- If there exists $T > 0$ such that $\Phi^t(\overline{B}) \subseteq \mathrm{int}(B)$ for all
$t \ge T$, then $B$ and $\mathrm{int}(B)$ are eventually confining for $\Phi$, and
$\omega(\overline{B}; \Phi) = \omega(B; \Phi) = \omega(\mathrm{int}(B); \Phi)$. -/
theorem omegaLimit_closure_eq_omegaLimit_interior (Φ : Multiflow X) {B : Set X}
    (hB : ∃ T : ℝ≥0, 0 < T ∧ ∀ t ≥ T, (Φ t).image (closure B) ⊆ interior B) :
    Φ.IsEventuallyConfining B ∧ Φ.IsEventuallyConfining (interior B) ∧
      Φ.omegaLimit (closure B) = Φ.omegaLimit B ∧
      Φ.omegaLimit B = Φ.omegaLimit (interior B) := by
  rcases hB with ⟨T, hT, hsub⟩
  have hBconf : Φ.IsEventuallyConfining B :=
    ⟨T, hT, fun t ht ↦ ((SetRel.image_subset_image subset_closure).trans (hsub t ht)).trans
      interior_subset⟩
  have hIntconf : Φ.IsEventuallyConfining (interior B) :=
    ⟨T, hT, fun t ht ↦ (SetRel.image_subset_image
      (interior_subset.trans subset_closure)).trans (hsub t ht)⟩
  have h1 : Φ.omegaLimit (interior B) ⊆ Φ.omegaLimit B :=
    omegaLimit_mono interior_subset
  have h2 : Φ.omegaLimit B ⊆ Φ.omegaLimit (closure B) :=
    omegaLimit_mono subset_closure
  have h3 : Φ.omegaLimit (closure B) ⊆ Φ.omegaLimit (interior B) := by
    refine sInter_subset_sInter ?_
    rintro K ⟨hKc, hKconf, s, hs, hKs⟩
    refine ⟨hKc, hKconf, T + s, add_pos hT hs, ?_⟩
    rw [Φ.image_slice_add]
    exact (SetRel.image_subset_image (hsub T le_rfl)).trans hKs
  exact ⟨hBconf, hIntconf, Subset.antisymm (h3.trans h1) h2, Subset.antisymm (h2.trans h3) h1⟩

section CompactAttractors

variable [CompactSpace X]

/-- If $U \subseteq X$ satisfies $\omega(U; \Phi) \subseteq \mathrm{int}(U)$ on a compact space
$X$, then $U$ is eventually strictly confining for $\Phi$. -/
theorem isEventuallyStrictlyConfining_of_omegaLimit_subset_interior (Φ : Multiflow X) {U : Set X}
    (hsub : Φ.omegaLimit U ⊆ interior U) :
    Φ.IsEventuallyStrictlyConfining U := by
  by_contra hnot
  simp only [isEventuallyStrictlyConfining_iff, not_exists, not_and, not_forall] at hnot
  have hnonempty : ∀ s : ℝ≥0, (closure (⋃ t ≥ s, (Φ t).image U) ∩ closure Uᶜ).Nonempty := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · obtain ⟨t, _, htnot⟩ := hnot 1 zero_lt_one
      rw [Set.not_subset] at htnot
      rcases htnot with ⟨y, hyimg, hyint⟩
      have hyc : y ∈ closure Uᶜ := by
        rw [closure_compl]
        exact hyint
      exact ⟨y, subset_closure (mem_iUnion₂.2 ⟨t, zero_le, hyimg⟩), hyc⟩
    · obtain ⟨t, ht, htnot⟩ := hnot s (pos_iff_ne_zero.mpr hs)
      rw [Set.not_subset] at htnot
      rcases htnot with ⟨y, hyimg, hyint⟩
      have hyc : y ∈ closure Uᶜ := by
        rw [closure_compl]
        exact hyint
      exact ⟨y, subset_closure (mem_iUnion₂.2 ⟨t, ht, hyimg⟩), hyc⟩
  let C : ℝ≥0 → Set X := fun s ↦ closure (⋃ t ≥ s, (Φ t).image U) ∩ closure Uᶜ
  have hC_closed : ∀ s : ℝ≥0, IsClosed (C s) :=
    fun s ↦ isClosed_closure.inter isClosed_closure
  have hC_anti : ∀ s₁ s₂ : ℝ≥0, s₁ ≤ s₂ → C s₂ ⊆ C s₁ := by
    intro s₁ s₂ hle
    exact inter_subset_inter_left _ (closure_mono (iUnion₂_subset fun t ht ↦
      subset_iUnion₂_of_subset t (hle.trans ht) Subset.rfl))
  have hFIP : ∀ ℱ : Finset ℝ≥0, (⋂ s ∈ ℱ, C s).Nonempty := by
    intro ℱ
    rcases ℱ.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨y, _⟩ := hnonempty 0
      exact ⟨y, by simp⟩
    · let S := ℱ.sup' hne id
      obtain ⟨y, hy⟩ := hnonempty S
      refine ⟨y, mem_iInter₂.2 fun s hs ↦ hC_anti s S (Finset.le_sup' id hs) hy⟩
  have hcov : ∀ y : X, (∀ s : ℝ≥0, y ∈ C s) → y ∈ Φ.strictOmegaLimit U ∩ closure Uᶜ := by
    intro y hy
    exact ⟨mem_strictOmegaLimit_iff.mpr fun s ↦ (hy s).1, (hy 0).2⟩
  have hne_inter : (⋂ s : ℝ≥0, C s).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    have huniv : (univ : Set X) ⊆ ⋃ s : ℝ≥0, (C s)ᶜ := by
      intro x _
      by_contra hnx
      simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hnx
      have hxint : x ∈ ⋂ s : ℝ≥0, C s := mem_iInter.2 hnx
      rw [hempty] at hxint
      exact hxint
    obtain ⟨ℱ, hℱcov⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ (C s)ᶜ)
      (fun s ↦ (hC_closed s).isOpen_compl) huniv
    obtain ⟨y, hy⟩ := hFIP ℱ
    have hycov := hℱcov (mem_univ y)
    simp only [mem_iUnion, mem_compl_iff, exists_prop] at hycov
    rcases hycov with ⟨s, hsℱ, hns⟩
    exact hns (mem_iInter₂.1 hy s hsℱ)
  obtain ⟨y, hy⟩ := hne_inter
  have hy' := hcov y (mem_iInter.1 hy)
  have hyom : y ∈ Φ.omegaLimit U := strictOmegaLimit_subset_omegaLimit Φ U hy'.1
  have hyint : y ∈ interior U := hsub hyom
  have hyc : y ∈ closure Uᶜ := hy'.2
  rw [closure_compl] at hyc
  exact hyc hyint

/-- On a compact space, every closed $\Phi$-invariant set $S$ satisfies $\omega(S; \Phi) = S$. -/
theorem omegaLimit_eq_self_of_isClosed_of_isInvariant (Φ : Multiflow X) {S : Set X}
    (hSclosed : IsClosed S) (hS : Φ.IsInvariant S) :
    Φ.omegaLimit S = S := by
  have heq := (omegaLimit_four_way_eq hSclosed hS.isConfining.isEventuallyConfining
    zero_lt_one).2.1.symm
  rw [heq]
  ext x
  simp only [strictOmegaLimit_def, mem_iInter]
  have hconst : ∀ t : ℝ≥0, closure (⋃ s ≥ t, (Φ s).image S) = S := by
    intro t
    have hu : (⋃ s ≥ t, (Φ s).image S) = S := by
      refine Subset.antisymm (iUnion₂_subset fun s _ ↦ (hS s).subset) ?_
      intro z hz
      refine mem_iUnion₂.2 ⟨t, le_rfl, ?_⟩
      rwa [hS t]
    rw [hu, hSclosed.closure_eq]
  simp [hconst]

/-- **Maximal invariance of $\omega$-limit sets**: on a compact space, $\omega(U; \Phi)$ is
$\Phi$-invariant and contains every $\Phi$-invariant subset of $U$ (hence is maximally
$\Phi$-invariant in $U$ whenever $\omega(U; \Phi) \subseteq U$). -/
theorem isMaxInvariant_omegaLimit (Φ : Multiflow X) (U : Set X) :
    Φ.IsInvariant (Φ.omegaLimit U) ∧
      ∀ A' : Set X, A' ⊆ U → Φ.IsInvariant A' → A' ⊆ Φ.omegaLimit U := by
  refine ⟨isInvariant_omegaLimit Φ U, fun A' hA'U hA'inv ↦ ?_⟩
  have hA'_sub : A' ⊆ Φ.omegaLimit A' := by
    intro x hx K hK
    rcases hK with ⟨_, _, t, _, hsubK⟩
    rw [hA'inv t] at hsubK
    exact hsubK hx
  exact hA'_sub.trans (omegaLimit_mono hA'U)

/-- On a compact space $X$, every closed attracting neighborhood $B$ admits a unique associated
attractor $A = \omega(B; \Phi)$ (which is also maximally invariant in $B$). -/
theorem IsAttractingNeighborhood.existsUnique_attractor {Φ : Multiflow X} {B : Set X}
    (hBc : IsClosed B) (hB : Φ.IsAttractingNeighborhood B) :
    let A := Φ.omegaLimit B
    Φ.IsAttractor A ∧ Φ.IsAttractingNeighborhoodFor B A ∧
      (∀ A' : Set X, Φ.IsAttractingNeighborhoodFor B A' → A' = A) ∧
      (∀ A' : Set X, A' ⊆ B → Φ.IsInvariant A' → A' ⊆ A) := by
  intro A
  rcases hB with ⟨hBcomp, T, hT, hBsub⟩
  have hAclosed : IsClosed A := isClosed_omegaLimit Φ B
  have hAcomp : IsCompact A := hAclosed.isCompact
  have hAinv : Φ.IsInvariant A := isInvariant_omegaLimit Φ B
  obtain ⟨hKmem, _⟩ := iInter_image_Icc_mem_confiningFamilies Φ hBc hT
    (fun t ht ↦ (hBsub t ht).trans interior_subset)
  have hAint : A ⊆ interior B := by
    have hAK : A ⊆ ⋂ s ∈ Icc (0 : ℝ≥0) T, (Φ s).image B := sInter_subset_of_mem hKmem
    have hKT : (⋂ s ∈ Icc (0 : ℝ≥0) T, (Φ s).image B) ⊆ (Φ T).image B :=
      iInter₂_subset T ⟨zero_le, le_rfl⟩
    exact hAK.trans (hKT.trans (hBsub T le_rfl))
  have hAtt : Φ.IsAttractor A := ⟨hAcomp, hAinv, B, hBcomp, hAint, rfl⟩
  have hFor : Φ.IsAttractingNeighborhoodFor B A := ⟨hBcomp, hAint, rfl, T, hT, hBsub⟩
  have hUniq : ∀ A' : Set X, Φ.IsAttractingNeighborhoodFor B A' → A' = A :=
    fun A' hA' ↦ hA'.2.2.1.symm
  have hMax := (isMaxInvariant_omegaLimit Φ B).2
  exact ⟨hAtt, hFor, hUniq, hMax⟩

section HausdorffAttractors

variable [T2Space X]

/-- On a compact Hausdorff space, every compact $\Phi$-invariant set $S$ satisfies
$\omega(S; \Phi) = S$. -/
theorem omegaLimit_eq_self_of_isCompact_of_isInvariant (Φ : Multiflow X) {S : Set X}
    (hSc : IsCompact S) (hS : Φ.IsInvariant S) :
    Φ.omegaLimit S = S :=
  omegaLimit_eq_self_of_isClosed_of_isInvariant Φ hSc.isClosed hS

/-- If $A$ is an attractor for $\Phi$ on a compact Hausdorff space $X$, then $A$ is
$\Phi$-invariant and admits a neighborhood $U$ such that $\omega(U; \Phi^t) = A$ for all
$t > 0$. -/
theorem IsAttractor.isInvariant_and_exists_nhds_omegaLimit_slice_eq {Φ : Multiflow X} {A : Set X}
    (hA : Φ.IsAttractor A) :
    Φ.IsInvariant A ∧ ∃ U : Set X, A ⊆ interior U ∧
      ∀ t : ℝ≥0, 0 < t → PaperLib.SetRel.omegaLimit (Φ t) U = A := by
  rcases hA with ⟨hAc, hAinv, U', _, hAU', hU'om⟩
  have hU'_closed : ∃ N : Set X, IsClosed N ∧ A ⊆ interior N ∧ N ⊆ U' := by
    obtain ⟨O₁, O₂, hO₁, hO₂, hAO₁, hUO₂, hdisj⟩ :=
      normal_separation hAc.isClosed isOpen_interior.isClosed_compl
        (disjoint_compl_right_iff.mpr hAU')
    refine ⟨O₂ᶜ, hO₂.isClosed_compl, ?_, fun x hx ↦ interior_subset (by
      by_contra hnx
      exact hx (hUO₂ hnx))⟩
    exact hAO₁.trans (interior_maximal hdisj.subset_compl_right hO₁)
  rcases hU'_closed with ⟨N, hNc, hAN, hNU'⟩
  have hNom : Φ.omegaLimit N = A := by
    refine Subset.antisymm (hU'om ▸ omegaLimit_mono hNU') ?_
    rw [← omegaLimit_eq_self_of_isCompact_of_isInvariant Φ hAc hAinv]
    exact omegaLimit_mono (hAN.trans interior_subset)
  obtain ⟨K, hKmem, hKN⟩ := exists_mem_confiningFamilies_subset_of_isOpen N isOpen_interior
    (hNom ▸ hAN)
  rcases hKmem with ⟨_, _, T, hT, hTN⟩
  have hNev : Φ.IsEventuallyConfining N :=
    ⟨T, hT, fun t ht ↦ (image_subset_of_mem_confiningFamilies ⟨‹_›, ‹_›, T, hT, hTN⟩ hTN
      ht).trans (hKN.trans interior_subset)⟩
  refine ⟨hAinv, N, hAN, fun t ht ↦ ?_⟩
  have h4 := omegaLimit_four_way_eq hNc hNev ht
  exact h4.2.2.symm.trans hNom

/-- Every neighborhood $V$ of an attractor $A$ for $\Phi$ on a compact Hausdorff space $X$ contains
a closed attracting neighborhood $B \subseteq V$ associated with $A$. -/
theorem IsAttractor.exists_isAttractingNeighborhoodFor_subset {Φ : Multiflow X} {A V : Set X}
    (hA : Φ.IsAttractor A) (hV : A ⊆ interior V) :
    ∃ B : Set X, B ⊆ V ∧ IsClosed B ∧ Φ.IsAttractingNeighborhoodFor B A := by
  rcases hA with ⟨hAc, hAinv, N', _, hAN', hN'om⟩
  obtain ⟨O₁, O₂, hO₁, hO₂, hAO₁, hVO₂, hdisj⟩ :=
    normal_separation hAc.isClosed isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff.mpr hV)
  let V₁ : Set X := O₂ᶜ
  have hV₁c : IsClosed V₁ := hO₂.isClosed_compl
  have hAV₁ : A ⊆ interior V₁ := hAO₁.trans (interior_maximal hdisj.subset_compl_right hO₁)
  have hV₁V : V₁ ⊆ V := fun x hx ↦ interior_subset (by by_contra hnx; exact hx (hVO₂ hnx))
  obtain ⟨P₁, P₂, hP₁, hP₂, hAP₁, hNP₂, hPdisj⟩ :=
    normal_separation hAc.isClosed isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff.mpr hAN')
  let N : Set X := P₂ᶜ
  have hNc : IsClosed N := hP₂.isClosed_compl
  have hAN : A ⊆ interior N := hAP₁.trans (interior_maximal hPdisj.subset_compl_right hP₁)
  have hNN' : N ⊆ N' := fun x hx ↦ interior_subset (by by_contra hnx; exact hx (hNP₂ hnx))
  let B : Set X := N ∩ V₁
  have hBc : IsClosed B := hNc.inter hV₁c
  have hAB : A ⊆ interior B := by
    rw [interior_inter]
    exact subset_inter hAN hAV₁
  have hBom : Φ.omegaLimit B = A := by
    refine Subset.antisymm (hN'om ▸ omegaLimit_mono (inter_subset_left.trans hNN')) ?_
    rw [← omegaLimit_eq_self_of_isCompact_of_isInvariant Φ hAc hAinv]
    exact omegaLimit_mono (hAB.trans interior_subset)
  obtain ⟨K, hKmem, hKB⟩ := exists_mem_confiningFamilies_subset_of_isOpen B isOpen_interior
    (hBom ▸ hAB)
  rcases hKmem with ⟨_, hKconf, T, hT, hTB⟩
  have hBev : Φ.IsEventuallyStrictlyConfining B :=
    ⟨T, hT, fun t ht ↦ (image_subset_of_mem_confiningFamilies ⟨‹_›, hKconf, T, hT, hTB⟩ hTB
      ht).trans hKB⟩
  exact ⟨B, inter_subset_right.trans hV₁V, hBc, hBc.isCompact, hAB, hBom, hBev⟩

end HausdorffAttractors

end CompactAttractors

end Attractors

section Witnesses

/-- Exponential contraction semiflow $\Phi^t(x) = \{e^{-t} x\}$ on $X = [0, 1]$ as a compact
Hausdorff multiflow witness. -/
@[expose] noncomputable def expContractionUnitMultiflow : Multiflow (Set.Icc (0 : ℝ) 1) :=
  ofSemiflow ⟨fun t x ↦ ⟨Real.exp (-(t : ℝ)) * x.1,
      mul_nonneg (Real.exp_pos _).le x.2.1,
      (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg))
        x.2.2 x.2.1 zero_le_one).trans_eq (one_mul 1)⟩,
    Continuous.subtype_mk
      ((Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst).neg).mul
        (continuous_subtype_val.comp continuous_snd)) _,
    fun s t x ↦ by
      apply Subtype.ext
      simp only [NNReal.coe_add, neg_add_rev, Real.exp_add]
      ring,
    fun x ↦ by
      apply Subtype.ext
      simp⟩

lemma mem_expContractionUnitMultiflow_slice (t : ℝ≥0) (x y : Set.Icc (0 : ℝ) 1) :
    (x, y) ∈ expContractionUnitMultiflow t ↔
      (y : ℝ) = Real.exp (-(t : ℝ)) * (x : ℝ) := by
  simp [expContractionUnitMultiflow, Subtype.ext_iff, eq_comm]

private lemma expContractionUnit_omegaLimit_val_eq_zero {U : Set (Set.Icc (0 : ℝ) 1)}
    {x : Set.Icc (0 : ℝ) 1} (hx : x ∈ expContractionUnitMultiflow.omegaLimit U) :
    (x : ℝ) = 0 := by
  refine le_antisymm ?_ x.2.1
  by_contra hpos
  push Not at hpos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
  let K : Set (Set.Icc (0 : ℝ) 1) := {z | (z : ℝ) ≤ Real.exp (-(N + 1 : ℝ))}
  have hKc : IsClosed K := isClosed_le continuous_subtype_val continuous_const
  have hKconf : expContractionUnitMultiflow.IsConfining K := by
    intro t z ⟨w, hw, hwz⟩
    rw [mem_expContractionUnitMultiflow_slice] at hwz
    change (z : ℝ) ≤ Real.exp (-(N + 1 : ℝ))
    rw [hwz]
    exact (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)))
  have hKsub : (expContractionUnitMultiflow (N + 1)).image U ⊆ K := by
    intro z ⟨w, _, hwz⟩
    rw [mem_expContractionUnitMultiflow_slice] at hwz
    change (z : ℝ) ≤ Real.exp (-(N + 1 : ℝ))
    rw [hwz]
    exact mul_le_of_le_one_right (Real.exp_pos _).le w.2.2
  have hxK : x ∈ K := hx K ⟨hKc, hKconf, N + 1, by positivity, hKsub⟩
  have hle_x : (x : ℝ) ≤ Real.exp (-(N + 1 : ℝ)) := hxK
  have hexp_lt : Real.exp (-(N + 1 : ℝ)) < 1 / ((N : ℝ) + 1) := by
    have hexp_gt : (N : ℝ) + 1 < Real.exp ((N : ℝ) + 1) := by
      linarith [Real.add_one_lt_exp (show (N : ℝ) + 1 ≠ 0 by positivity)]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by positivity) hexp_gt
  linarith

/-- Concrete witness: $\{0\}$ is an attractor for `expContractionUnitMultiflow` on $[0, 1]$ with
attracting neighborhood $[0, 1/2]$. -/
theorem isAttractor_zero_expContractionUnitMultiflow :
    let zeroPt : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let B : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) ≤ 1 / 2}
    expContractionUnitMultiflow.IsAttractor {zeroPt} ∧
      expContractionUnitMultiflow.IsAttractingNeighborhoodFor B {zeroPt} := by
  intro zeroPt B
  have hBc : IsClosed B := isClosed_le continuous_subtype_val continuous_const
  have hBev : expContractionUnitMultiflow.IsEventuallyStrictlyConfining B := by
    refine ⟨1, zero_lt_one, fun t ht y ⟨x, _, hxy⟩ ↦ ?_⟩
    rw [mem_expContractionUnitMultiflow_slice] at hxy
    have hf_open : IsOpen {z : Set.Icc (0 : ℝ) 1 | (z : ℝ) < 1 / 2} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hsub : {z : Set.Icc (0 : ℝ) 1 | (z : ℝ) < 1 / 2} ⊆ B :=
      fun z (hz : (z : ℝ) < 1 / 2) ↦ show (z : ℝ) ≤ 1 / 2 from hz.le
    refine interior_maximal hsub hf_open ?_
    change (y : ℝ) < 1 / 2
    rw [hxy]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := ht
    have hexp : Real.exp (-(t : ℝ)) < 1 / 2 := by
      have hle : Real.exp (-(t : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have hlt : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
        linarith [Real.add_one_lt_exp (one_ne_zero)]
      exact lt_of_le_of_lt hle hlt
    have hmul : Real.exp (-(t : ℝ)) * (x : ℝ) ≤ Real.exp (-(t : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left x.2.2 (Real.exp_pos _).le
    linarith
  obtain ⟨hAtt, hFor, _, _⟩ :=
    IsAttractingNeighborhood.existsUnique_attractor hBc ⟨hBc.isCompact, hBev⟩
  have hom_eq : expContractionUnitMultiflow.omegaLimit B = {zeroPt} := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      exact Subtype.ext (expContractionUnit_omegaLimit_val_eq_zero hx)
    · refine singleton_subset_iff.mpr fun K ⟨_, _, t, _, hsubK⟩ ↦ hsubK ⟨zeroPt, ?_, ?_⟩
      · change (0 : ℝ) ≤ 1 / 2; norm_num
      · rw [mem_expContractionUnitMultiflow_slice]
        simp [zeroPt]
  rw [hom_eq] at hAtt hFor
  exact ⟨hAtt, hFor⟩

/-- Sharpness witness for `isEventuallyStrictlyConfining_of_omegaLimit_subset_interior`:
on $[0, 1]$ under `expContractionUnitMultiflow`, the closed set $U = \{0, 1\}$ satisfies
$\omega(U; \Phi) \subseteq U$, yet $U$ is not eventually confining for $\Phi$. -/
theorem exists_closed_omegaLimit_subset_not_eventuallyConfining :
    ∃ (U : Set (Set.Icc (0 : ℝ) 1)), IsClosed U ∧
      expContractionUnitMultiflow.omegaLimit U ⊆ U ∧
      ¬ expContractionUnitMultiflow.IsEventuallyConfining U := by
  let zeroPt : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let onePt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let U : Set (Set.Icc (0 : ℝ) 1) := {zeroPt, onePt}
  refine ⟨U, isClosed_singleton.union isClosed_singleton, ?_, ?_⟩
  · intro x hx
    have hxz : x = zeroPt := Subtype.ext (expContractionUnit_omegaLimit_val_eq_zero hx)
    rw [hxz]
    exact mem_insert _ _
  · rintro ⟨T, hT, hsub⟩
    let y : Set.Icc (0 : ℝ) 1 :=
      ⟨Real.exp (-(T : ℝ)), (Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr T.coe_nonneg)⟩
    have hyimg : y ∈ (expContractionUnitMultiflow T).image U := by
      refine ⟨onePt, mem_insert_of_mem _ rfl, ?_⟩
      rw [mem_expContractionUnitMultiflow_slice]
      simp [y, onePt]
    have hyU : y ∈ U := hsub T le_rfl hyimg
    rcases hyU with h0 | h1
    · have : Real.exp (-(T : ℝ)) = 0 := congrArg Subtype.val h0
      exact (Real.exp_pos _).ne' this
    · have : Real.exp (-(T : ℝ)) = 1 := congrArg Subtype.val h1
      rw [Real.exp_eq_one_iff, neg_eq_zero] at this
      exact hT.ne' (Subtype.ext this)

end Witnesses

end Multiflow

end PaperLib.Dynamics
