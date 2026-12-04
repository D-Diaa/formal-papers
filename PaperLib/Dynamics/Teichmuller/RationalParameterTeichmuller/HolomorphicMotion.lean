/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Normed.Group.LocallyBounded

import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Holomorphic Motions, the Mañé–Sad–Sullivan $\lambda$-Lemma, and Dynamical Stability

This module formalizes planar holomorphic motions of subsets `E ⊆ ℂ` over complex parameter domains
`(D, t₀)`, locally uniformly bounded and dynamically equivariant motions, functorial calculus and
basepoint re-basing, Hurwitz's non-collision principle for locally uniform limit tracks, the
Mañé–Sad–Sullivan closure and topological-embedding $\lambda$-lemma on open preconnected parameter
domains, and equivariant dynamical conjugacy extension to invariant closures.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.IsHolomorphicMotion`: planar holomorphic motion of `E` over `(D, t₀)`.
* `PaperLib.Dynamics.IsLocallyBoundedMotion`: compact-subset local uniform boundedness of `H` on
  `D` uniformly across `E`.
* `PaperLib.Dynamics.IsEquivariantMotion`: holomorphic motion of `E` conjugating a dynamical family
  `f` on `D × E`.
* `PaperLib.Dynamics.rebaseMotionWith`, `PaperLib.Dynamics.rebaseMotion`: explicit and canonical
  basepoint re-basing of a holomorphic motion.
* `PaperLib.Dynamics.extendMotion`: Mañé–Sad–Sullivan closure extension of `H` to `D × closure E`.
* `PaperLib.Dynamics.sliceHomeomorph`: canonical slice homeomorphism
  `closure E ≃ₜ (extendMotion H D E t '' closure E)` for each `t ∈ D`.

## Main results

* `PaperLib.Dynamics.isLocallyBoundedMotion_iff_nhds`: equivalence of compact-subset local
  boundedness and neighborhood local boundedness on open domains.
* `PaperLib.Dynamics.IsHolomorphicMotion.rebaseMotion`,
  `PaperLib.Dynamics.IsLocallyBoundedMotion.rebaseMotion`: canonical basepoint re-basing preserves
  holomorphic motions and local boundedness.
* `PaperLib.Dynamics.IsHolomorphicMotion.hurwitz_ne_or_eq`,
  `PaperLib.Dynamics.IsHolomorphicMotion.hurwitz_ne_of_ne`: Hurwitz non-collision dichotomy for
  locally uniform limit tracks.
* `PaperLib.Dynamics.IsHolomorphicMotion.tendstoLocallyUniformlyOn_extendMotion`,
  `PaperLib.Dynamics.IsHolomorphicMotion.extendMotion_unique`,
  `PaperLib.Dynamics.IsHolomorphicMotion.extendMotion`,
  `PaperLib.Dynamics.IsLocallyBoundedMotion.extendMotion`,
  `PaperLib.Dynamics.IsHolomorphicMotion.continuousOn_uncurry_extendMotion`,
  `PaperLib.Dynamics.IsHolomorphicMotion.lambda_lemma`: Mañé–Sad–Sullivan First $\lambda$-Lemma.
* `PaperLib.Dynamics.IsEquivariantMotion.closure`,
  `PaperLib.Dynamics.IsEquivariantMotion.mapsTo_slice_closure`,
  `PaperLib.Dynamics.IsEquivariantMotion.semiconj_sliceHomeomorph`: equivariant closure lifting and
  topological conjugacy of deformed closure slices.

## References

* R. Mañé, P. Sad, and D. Sullivan, *On the dynamics of rational maps* (1983), Annales Scientifiques
  de l'École Normale Supérieure 16(2), 193–217, Section III (The λ-lemma) and Theorems A–B,
  doi:10.24033/asens.1446.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapter 14,
  ISBN 0-07-100276-6.
* C. T. McMullen, *Complex Dynamics and Renormalization* (1994), Annals of Mathematics Studies 135,
  Chapter 4, ISBN 978-0-691-02981-8.

## Tags

holomorphic motion, lambda lemma, Mañé–Sad–Sullivan, Hurwitz theorem, Montel theorem,
complex dynamics, structural stability
-/

public section

namespace PaperLib.Dynamics

open Complex Filter Function Metric Set Topology

/-! ### Holomorphic Motions, Local Boundedness, and Equivariant Dynamical Families -/

section Definitions

variable {H H' f : ℂ → ℂ → ℂ} {D E : Set ℂ} {t₀ : ℂ}

/-- $H : \mathbb{C} \to \mathbb{C} \to \mathbb{C}$ is a holomorphic motion of $E$ over $(D, t_0)$
if $t_0 \in D$, $H(t_0, z) = z$ on $E$, every slice $H(t, -)$ ($t \in D$) is injective on $E$, and
every track $t \mapsto H(t, z)$ ($z \in E$) is complex differentiable on $D$. -/
@[expose] def IsHolomorphicMotion (H : ℂ → ℂ → ℂ) (D : Set ℂ) (t₀ : ℂ) (E : Set ℂ) : Prop :=
  t₀ ∈ D ∧ (∀ z ∈ E, H t₀ z = z) ∧ (∀ t ∈ D, InjOn (H t) E) ∧
    ∀ z ∈ E, DifferentiableOn ℂ (fun t ↦ H t z) D

/-- Definitional unfolding of `PaperLib.Dynamics.IsHolomorphicMotion`. -/
theorem isHolomorphicMotion_def (H : ℂ → ℂ → ℂ) (D : Set ℂ) (t₀ : ℂ) (E : Set ℂ) :
    IsHolomorphicMotion H D t₀ E = (t₀ ∈ D ∧ (∀ z ∈ E, H t₀ z = z) ∧ (∀ t ∈ D, InjOn (H t) E) ∧
      ∀ z ∈ E, DifferentiableOn ℂ (fun t ↦ H t z) D) := rfl

/-- Unfolding characterization of `PaperLib.Dynamics.IsHolomorphicMotion`. -/
theorem isHolomorphicMotion_iff : IsHolomorphicMotion H D t₀ E ↔
    t₀ ∈ D ∧ (∀ z ∈ E, H t₀ z = z) ∧ (∀ t ∈ D, InjOn (H t) E) ∧
      ∀ z ∈ E, DifferentiableOn ℂ (fun t ↦ H t z) D := Iff.rfl

/-- The basepoint $t_0$ belongs to the parameter domain $D$. -/
lemma IsHolomorphicMotion.base_mem (hH : IsHolomorphicMotion H D t₀ E) : t₀ ∈ D := hH.1

/-- At the basepoint $t_0$, the slice $H(t_0, -)$ acts as the identity on $E$. -/
lemma IsHolomorphicMotion.base_eq (hH : IsHolomorphicMotion H D t₀ E) {z : ℂ} (hz : z ∈ E) :
    H t₀ z = z := hH.2.1 z hz

/-- Every parameter slice $H(t, -)$ ($t \in D$) is injective on $E$. -/
lemma IsHolomorphicMotion.injOn (hH : IsHolomorphicMotion H D t₀ E) {t : ℂ} (ht : t ∈ D) :
    InjOn (H t) E := hH.2.2.1 t ht

/-- Every point track $t \mapsto H(t, z)$ ($z \in E$) is complex differentiable on $D$. -/
lemma IsHolomorphicMotion.differentiableOn (hH : IsHolomorphicMotion H D t₀ E) {z : ℂ}
    (hz : z ∈ E) : DifferentiableOn ℂ (fun t ↦ H t z) D := hH.2.2.2 z hz

/-- Congruence for `PaperLib.Dynamics.IsHolomorphicMotion` along families agreeing on $D \times E$.
-/
lemma IsHolomorphicMotion.congr (hH : IsHolomorphicMotion H D t₀ E)
    (heq : ∀ t ∈ D, ∀ z ∈ E, H t z = H' t z) : IsHolomorphicMotion H' D t₀ E :=
  ⟨hH.base_mem, fun z hz ↦ heq t₀ hH.base_mem z hz ▸ hH.base_eq hz,
    fun t ht _ hz₁ _ hz₂ h12 ↦
      hH.injOn ht hz₁ hz₂ ((heq t ht _ hz₁).trans (h12.trans (heq t ht _ hz₂).symm)),
    fun z hz ↦ (hH.differentiableOn hz).congr fun t ht ↦ (heq t ht z hz).symm⟩

/-- Equivalence of `PaperLib.Dynamics.IsHolomorphicMotion` for families agreeing on $D \times E$.
-/
lemma isHolomorphicMotion_congr (heq : ∀ t ∈ D, ∀ z ∈ E, H t z = H' t z) :
    IsHolomorphicMotion H D t₀ E ↔ IsHolomorphicMotion H' D t₀ E :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr fun t ht z hz ↦ (heq t ht z hz).symm⟩

/-- $H$ is locally bounded on $D$ with respect to $E$ if every compact $K \subseteq D$ admits
$M \in \mathbb{R}$ bounding $\lVert H(t, z) \rVert \le M$ for all $t \in K$ and $z \in E$. -/
@[expose] def IsLocallyBoundedMotion (H : ℂ → ℂ → ℂ) (D E : Set ℂ) : Prop :=
  ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ t ∈ K, ∀ z ∈ E, ‖H t z‖ ≤ M

/-- Definitional unfolding of `PaperLib.Dynamics.IsLocallyBoundedMotion`. -/
theorem isLocallyBoundedMotion_def (H : ℂ → ℂ → ℂ) (D E : Set ℂ) :
    IsLocallyBoundedMotion H D E = ∀ K ⊆ D, IsCompact K → ∃ M, ∀ t ∈ K, ∀ z ∈ E, ‖H t z‖ ≤ M := rfl

/-- Unfolding characterization of `PaperLib.Dynamics.IsLocallyBoundedMotion`. -/
theorem isLocallyBoundedMotion_iff : IsLocallyBoundedMotion H D E ↔
    ∀ K ⊆ D, IsCompact K → ∃ M : ℝ, ∀ t ∈ K, ∀ z ∈ E, ‖H t z‖ ≤ M := Iff.rfl

/-- Congruence for `PaperLib.Dynamics.IsLocallyBoundedMotion` along families agreeing on
$D \times E$. -/
lemma IsLocallyBoundedMotion.congr (hB : IsLocallyBoundedMotion H D E)
    (heq : ∀ t ∈ D, ∀ z ∈ E, H t z = H' t z) : IsLocallyBoundedMotion H' D E :=
  fun K hKD hK ↦ let ⟨M, hM⟩ := hB K hKD hK
    ⟨M, fun t ht z hz ↦ heq t (hKD ht) z hz ▸ hM t ht z hz⟩

/-- Every fixed slice $H(t, -)$ ($t \in D$) of a locally bounded motion is uniformly bounded on
$E$. -/
lemma IsLocallyBoundedMotion.exists_forall_norm_le (hB : IsLocallyBoundedMotion H D E) {t : ℂ}
    (ht : t ∈ D) : ∃ M : ℝ, ∀ z ∈ E, ‖H t z‖ ≤ M :=
  let ⟨M, hM⟩ := hB {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  ⟨M, fun z hz ↦ hM t (mem_singleton t) z hz⟩

/-- A global norm bound on $D \times E$ implies `PaperLib.Dynamics.IsLocallyBoundedMotion`. -/
lemma isLocallyBoundedMotion_of_forall_norm_le {M : ℝ} (hM : ∀ t ∈ D, ∀ z ∈ E, ‖H t z‖ ≤ M) :
    IsLocallyBoundedMotion H D E := fun _ hKD _ ↦ ⟨M, fun t ht z hz ↦ hM t (hKD ht) z hz⟩

/-- Equivalence between `PaperLib.Dynamics.IsLocallyBoundedMotion` and `TauCeti.IsLocallyBoundedOn`
for the subtype-indexed track family on $E$. -/
lemma isLocallyBoundedMotion_iff_isLocallyBoundedOn_subtype : IsLocallyBoundedMotion H D E ↔
    TauCeti.IsLocallyBoundedOn (fun z : E ↦ fun t ↦ H t z.1) D := by
  rw [isLocallyBoundedMotion_iff, TauCeti.isLocallyBoundedOn_def]
  exact ⟨fun h K hKD hK ↦ let ⟨M, hM⟩ := h K hKD hK; ⟨M, fun z t ht ↦ hM t ht z.1 z.2⟩,
    fun h K hKD hK ↦ let ⟨M, hM⟩ := h K hKD hK; ⟨M, fun t ht z hz ↦ hM ⟨z, hz⟩ t ht⟩⟩

/-- `TauCeti.IsLocallyBoundedOn` projection of `PaperLib.Dynamics.IsLocallyBoundedMotion`. -/
theorem IsLocallyBoundedMotion.isLocallyBoundedOn_subtype (hB : IsLocallyBoundedMotion H D E) :
    TauCeti.IsLocallyBoundedOn (fun z : E ↦ fun t ↦ H t z.1) D :=
  isLocallyBoundedMotion_iff_isLocallyBoundedOn_subtype.mp hB

/-- Any indexed family in $E$ gives `TauCeti.IsLocallyBoundedOn` tracks on $D$. -/
theorem IsLocallyBoundedMotion.isLocallyBoundedOn_comp {ι : Type*}
    (hB : IsLocallyBoundedMotion H D E) {u : ι → ℂ} (hu : ∀ i, u i ∈ E) :
    TauCeti.IsLocallyBoundedOn (fun i t ↦ H t (u i)) D :=
  hB.isLocallyBoundedOn_subtype.comp fun i ↦ ⟨u i, hu i⟩

/-- On open $D \subseteq \mathbb{C}$, compact-subset local boundedness is equivalent to every
$t_0 \in D$ admitting a neighborhood in $D$ on which $H$ is uniformly bounded across $E$. -/
theorem isLocallyBoundedMotion_iff_nhds (hD : IsOpen D) :
    IsLocallyBoundedMotion H D E ↔
      ∀ t₁ ∈ D, ∃ U ∈ 𝓝 t₁, U ⊆ D ∧ ∃ M : ℝ, ∀ t ∈ U, ∀ z ∈ E, ‖H t z‖ ≤ M := by
  constructor
  · intro hB t₁ ht₁
    obtain ⟨δ, hδ, hδD⟩ :=
      isCompact_singleton.exists_cthickening_subset_open hD (singleton_subset_iff.mpr ht₁)
    have hsub : closedBall t₁ δ ⊆ D :=
      (closedBall_subset_cthickening (mem_singleton t₁) δ).trans hδD
    obtain ⟨M, hM⟩ := hB (closedBall t₁ δ) hsub (isCompact_closedBall t₁ δ)
    exact ⟨closedBall t₁ δ, closedBall_mem_nhds t₁ hδ, hsub, M, hM⟩
  · intro hnhds K hKD hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ ht ↦ False.elim ht⟩
    · classical
      choose U hU_nhds _ M hM using fun t : K ↦ hnhds t.1 (hKD t.2)
      let V : ℂ → Set ℂ := fun t ↦ if ht : t ∈ K then U ⟨t, ht⟩ else univ
      obtain ⟨s, hsK, hcov⟩ := hK.elim_nhds_subcover V fun t ht ↦ by simp [V, ht, hU_nhds ⟨t, ht⟩]
      let bound : ℂ → ℝ := fun t ↦ if ht : t ∈ K then M ⟨t, ht⟩ else 0
      refine ⟨s.sup' (let ⟨x, hx⟩ := hKne; let ⟨y, hy_s, _⟩ := mem_iUnion₂.mp (hcov hx); ⟨y, hy_s⟩)
        bound, fun t ht z hz ↦ ?_⟩
      obtain ⟨y, hy_s, htV⟩ := mem_iUnion₂.mp (hcov ht)
      have hyK : y ∈ K := hsK y hy_s
      have htU : t ∈ U ⟨y, hyK⟩ := by simpa [V, hyK] using htV
      exact (show ‖H t z‖ ≤ bound y by simpa [bound, hyK] using hM ⟨y, hyK⟩ t htU z hz).trans
        (Finset.le_sup' bound hy_s)

/-- $H$ is dynamically equivariant for $f$ on $E$ over $(D, t_0)$ if $H$ is a holomorphic motion of
$E$ over $(D, t_0)$, $f(t_0, E) \subseteq E$, and $H(t, f(t_0, z)) = f(t, H(t, z))$ on
$D \times E$. -/
@[expose] def IsEquivariantMotion (H f : ℂ → ℂ → ℂ) (D : Set ℂ) (t₀ : ℂ) (E : Set ℂ) : Prop :=
  IsHolomorphicMotion H D t₀ E ∧ MapsTo (f t₀) E E ∧
    ∀ t ∈ D, ∀ z ∈ E, H t (f t₀ z) = f t (H t z)

/-- Definitional unfolding of `PaperLib.Dynamics.IsEquivariantMotion`. -/
theorem isEquivariantMotion_def (H f : ℂ → ℂ → ℂ) (D : Set ℂ) (t₀ : ℂ) (E : Set ℂ) :
    IsEquivariantMotion H f D t₀ E = (IsHolomorphicMotion H D t₀ E ∧ MapsTo (f t₀) E E ∧
      ∀ t ∈ D, ∀ z ∈ E, H t (f t₀ z) = f t (H t z)) := rfl

/-- Unfolding characterization of `PaperLib.Dynamics.IsEquivariantMotion`. -/
theorem isEquivariantMotion_iff : IsEquivariantMotion H f D t₀ E ↔
    IsHolomorphicMotion H D t₀ E ∧ MapsTo (f t₀) E E ∧
      ∀ t ∈ D, ∀ z ∈ E, H t (f t₀ z) = f t (H t z) := Iff.rfl

/-- Underlying holomorphic motion of an equivariant motion. -/
lemma IsEquivariantMotion.isHolomorphicMotion (hE : IsEquivariantMotion H f D t₀ E) :
    IsHolomorphicMotion H D t₀ E := hE.1

/-- Forward invariance $f(t_0, E) \subseteq E$ at the basepoint $t_0$. -/
lemma IsEquivariantMotion.mapsTo_base (hE : IsEquivariantMotion H f D t₀ E) :
    MapsTo (f t₀) E E := hE.2.1

/-- Equivariance identity $H(t, f(t_0, z)) = f(t, H(t, z))$ for $t \in D$ and $z \in E$. -/
lemma IsEquivariantMotion.equivariant (hE : IsEquivariantMotion H f D t₀ E) {t : ℂ} (ht : t ∈ D)
    {z : ℂ} (hz : z ∈ E) : H t (f t₀ z) = f t (H t z) := hE.2.2 t ht z hz

end Definitions

/-! ### Functorial Calculus, Basepoint Re-Basing, and Hurwitz Non-Collision -/

section CalculusAndHurwitz

variable {H f : ℂ → ℂ → ℂ} {D D' E E' : Set ℂ} {t₀ t₀' t₁ : ℂ}

/-- The constant family $(t, z) \mapsto z$ is a holomorphic motion over $(D, t_0)$. -/
theorem isHolomorphicMotion_const (ht₀ : t₀ ∈ D) (E : Set ℂ) :
    IsHolomorphicMotion (fun _ z ↦ z) D t₀ E :=
  ⟨ht₀, fun _ _ ↦ rfl, fun _ _ ↦ injOn_id E, fun z _ ↦ differentiableOn_const z⟩

/-- The constant motion $(t, z) \mapsto z$ is locally bounded for any bounded $E$. -/
theorem isLocallyBoundedMotion_const_of_isBounded (D : Set ℂ) (hE : Bornology.IsBounded E) :
    IsLocallyBoundedMotion (fun _ z ↦ z) D E :=
  let ⟨M, hM⟩ := hE.subset_closedBall 0
  isLocallyBoundedMotion_of_forall_norm_le fun _ _ _ hz ↦ by
    simpa [mem_closedBall, dist_zero_right] using hM hz

/-- Spatial subset restriction ($E' \subseteq E$) for `PaperLib.Dynamics.IsHolomorphicMotion`. -/
theorem IsHolomorphicMotion.mono_set (hH : IsHolomorphicMotion H D t₀ E) (hEE' : E' ⊆ E) :
    IsHolomorphicMotion H D t₀ E' :=
  ⟨hH.base_mem, fun _ hz ↦ hH.base_eq (hEE' hz), fun _ ht ↦ (hH.injOn ht).mono hEE',
    fun _ hz ↦ hH.differentiableOn (hEE' hz)⟩

/-- Spatial subset restriction ($E' \subseteq E$) for `PaperLib.Dynamics.IsLocallyBoundedMotion`.
-/
theorem IsLocallyBoundedMotion.mono_set (hB : IsLocallyBoundedMotion H D E) (hEE' : E' ⊆ E) :
    IsLocallyBoundedMotion H D E' :=
  fun K hKD hK ↦ let ⟨M, hM⟩ := hB K hKD hK; ⟨M, fun t ht z hz ↦ hM t ht z (hEE' hz)⟩

/-- Parameter domain restriction ($t_0 \in D' \subseteq D$) for
`PaperLib.Dynamics.IsHolomorphicMotion`. -/
theorem IsHolomorphicMotion.mono_domain (hH : IsHolomorphicMotion H D t₀ E) (hDD' : D' ⊆ D)
    (ht₀ : t₀ ∈ D') : IsHolomorphicMotion H D' t₀ E :=
  ⟨ht₀, fun _ hz ↦ hH.base_eq hz, fun _ ht ↦ hH.injOn (hDD' ht),
    fun _ hz ↦ (hH.differentiableOn hz).mono hDD'⟩

/-- Parameter domain restriction ($D' \subseteq D$) for `PaperLib.Dynamics.IsLocallyBoundedMotion`.
-/
theorem IsLocallyBoundedMotion.mono_domain (hB : IsLocallyBoundedMotion H D E) (hDD' : D' ⊆ D) :
    IsLocallyBoundedMotion H D' E :=
  fun K hKD' hK ↦ hB K (hKD'.trans hDD') hK

/-- Holomorphic parameter pullback along $\varphi : D' \to D$ with $\varphi(t'_0) = t_0$. -/
theorem IsHolomorphicMotion.comp_param {φ : ℂ → ℂ} (hH : IsHolomorphicMotion H D t₀ E)
    (ht₀' : t₀' ∈ D') (hφ : DifferentiableOn ℂ φ D') (hmaps : MapsTo φ D' D)
    (hbase : φ t₀' = t₀) : IsHolomorphicMotion (fun μ z ↦ H (φ μ) z) D' t₀' E :=
  ⟨ht₀', fun _ hz ↦ by dsimp; rw [hbase]; exact hH.base_eq hz, fun _ hμ ↦ hH.injOn (hmaps hμ),
    fun _ hz ↦ (hH.differentiableOn hz).comp hφ hmaps⟩

/-- Continuous parameter pullback preserves `PaperLib.Dynamics.IsLocallyBoundedMotion`. -/
theorem IsLocallyBoundedMotion.comp_param {φ : ℂ → ℂ} (hB : IsLocallyBoundedMotion H D E)
    (hφ : ContinuousOn φ D') (hmaps : MapsTo φ D' D) :
    IsLocallyBoundedMotion (fun μ z ↦ H (φ μ) z) D' E := fun K hKD' hK ↦
  let ⟨M, hM⟩ := hB (φ '' K) (image_subset_iff.mpr (hKD'.trans hmaps))
    (hK.image_of_continuousOn (hφ.mono hKD'))
  ⟨M, fun μ hμ z hz ↦ hM (φ μ) (mem_image_of_mem φ hμ) z hz⟩

/-- Post-composition with holomorphic affine injections $w \mapsto a(t) w + b(t)$ ($a(t) \ne 0$ on
$D$, $a(t_0) = 1$, $b(t_0) = 0$) preserves `PaperLib.Dynamics.IsHolomorphicMotion`. -/
theorem IsHolomorphicMotion.affine_postcomp {a b : ℂ → ℂ} (hH : IsHolomorphicMotion H D t₀ E)
    (ha : DifferentiableOn ℂ a D) (hb : DifferentiableOn ℂ b D) (ha_ne : ∀ t ∈ D, a t ≠ 0)
    (ha₀ : a t₀ = 1) (hb₀ : b t₀ = 0) :
    IsHolomorphicMotion (fun t z ↦ a t * H t z + b t) D t₀ E :=
  ⟨hH.base_mem, fun z hz ↦ by simp [ha₀, hb₀, hH.base_eq hz],
    fun t ht _ hz₁ _ hz₂ h12 ↦
      hH.injOn ht hz₁ hz₂ (mul_left_cancel₀ (ha_ne t ht) (add_right_cancel h12)),
    fun _ hz ↦ (ha.mul (hH.differentiableOn hz)).add hb⟩

/-- Post-composition with continuous affine families preserves
`PaperLib.Dynamics.IsLocallyBoundedMotion`. -/
theorem IsLocallyBoundedMotion.affine_postcomp {a b : ℂ → ℂ} (hB : IsLocallyBoundedMotion H D E)
    (ha : ContinuousOn a D) (hb : ContinuousOn b D) :
    IsLocallyBoundedMotion (fun t z ↦ a t * H t z + b t) D E := by
  intro K hKD hK
  obtain ⟨M, hM⟩ := hB K hKD hK
  obtain ⟨Ma, hMa⟩ :=
    (hK.image_of_continuousOn (continuous_norm.comp_continuousOn (ha.mono hKD))).bddAbove
  obtain ⟨Mb, hMb⟩ :=
    (hK.image_of_continuousOn (continuous_norm.comp_continuousOn (hb.mono hKD))).bddAbove
  refine ⟨max Ma 0 * max M 0 + Mb, fun t ht z hz ↦ ?_⟩
  have hta : ‖a t‖ ≤ max Ma 0 := (hMa (mem_image_of_mem _ ht)).trans (le_max_left Ma 0)
  have htz : ‖H t z‖ ≤ max M 0 := (hM t ht z hz).trans (le_max_left M 0)
  calc
    ‖a t * H t z + b t‖ ≤ ‖a t‖ * ‖H t z‖ + ‖b t‖ := by rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ max Ma 0 * max M 0 + Mb := add_le_add
      (mul_le_mul hta htz (norm_nonneg _) (le_max_right Ma 0)) (hMb (mem_image_of_mem _ ht))

/-- Iterated equivariance: if $H$ is equivariant for $f$ on $E$, then $H$ is equivariant for every
iterate family $(t, z) \mapsto (f(t, -))^{[n]}(z)$ on $E$. -/
theorem IsEquivariantMotion.iterate (hE : IsEquivariantMotion H f D t₀ E) (n : ℕ) :
    IsEquivariantMotion H (fun t z ↦ (f t)^[n] z) D t₀ E := by
  refine ⟨hE.isHolomorphicMotion, hE.mapsTo_base.iterate n, fun t ht z hz ↦ ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hE.equivariant ht (hE.mapsTo_base.iterate n hz)]
    exact congrArg (f t) ih

/-- Explicit basepoint re-basing of $H$ along a left inverse $\psi_1 : \mathbb{C} \to \mathbb{C}$,
defined by $(t, w) \mapsto H(t, \psi_1(w))$. -/
@[expose] def rebaseMotionWith (H : ℂ → ℂ → ℂ) (ψ₁ : ℂ → ℂ) (t w : ℂ) : ℂ := H t (ψ₁ w)

/-- Pointwise evaluation of `PaperLib.Dynamics.rebaseMotionWith`. -/
theorem rebaseMotionWith_apply (H : ℂ → ℂ → ℂ) (ψ₁ : ℂ → ℂ) (t w : ℂ) :
    rebaseMotionWith H ψ₁ t w = H t (ψ₁ w) := rfl

/-- Basepoint re-basing with a left inverse $\psi_1$ on $H(t_1, E)$ yields a holomorphic motion
over $(D, t_1)$ whose $t_0$-slice agrees with $\psi_1$ on $H(t_1, E)$. -/
theorem IsHolomorphicMotion.rebaseMotionWith {ψ₁ : ℂ → ℂ} (hH : IsHolomorphicMotion H D t₀ E)
    (ht₁ : t₁ ∈ D) (hψ₁ : ∀ z ∈ E, ψ₁ (H t₁ z) = z) :
    IsHolomorphicMotion (rebaseMotionWith H ψ₁) D t₁ (H t₁ '' E) ∧
      EqOn (rebaseMotionWith H ψ₁ t₀) ψ₁ (H t₁ '' E) := by
  refine ⟨⟨ht₁, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; simp only [rebaseMotionWith_apply, hψ₁ z hz]
  · intro t ht; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ heq
    simp only [rebaseMotionWith_apply, hψ₁ z₁ hz₁, hψ₁ z₂ hz₂] at heq
    exact congrArg (H t₁) (hH.injOn ht hz₁ hz₂ heq)
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [rebaseMotionWith_apply, hψ₁ z hz] using hH.differentiableOn hz
  · rintro _ ⟨z, hz, rfl⟩; simp only [rebaseMotionWith_apply, hψ₁ z hz, hH.base_eq hz]

/-- `PaperLib.Dynamics.rebaseMotionWith` preserves local boundedness when
$\psi_1(E') \subseteq E$. -/
theorem IsLocallyBoundedMotion.rebaseMotionWith {ψ₁ : ℂ → ℂ} (hB : IsLocallyBoundedMotion H D E)
    (hmaps : MapsTo ψ₁ E' E) : IsLocallyBoundedMotion (rebaseMotionWith H ψ₁) D E' :=
  fun K hKD hK ↦ let ⟨M, hM⟩ := hB K hKD hK; ⟨M, fun t ht w hw ↦ hM t ht (ψ₁ w) (hmaps hw)⟩

/-- Canonical basepoint re-basing of $H$ to $t_1$ on $E$ via `Function.invFunOn (H t₁) E`. -/
@[expose] noncomputable def rebaseMotion (H : ℂ → ℂ → ℂ) (E : Set ℂ) (t₁ t w : ℂ) : ℂ :=
  H t (invFunOn (H t₁) E w)

/-- `PaperLib.Dynamics.rebaseMotion` is `PaperLib.Dynamics.rebaseMotionWith` using
`Function.invFunOn (H t₁) E`. -/
lemma rebaseMotion_eq_rebaseMotionWith (H : ℂ → ℂ → ℂ) (E : Set ℂ) (t₁ : ℂ) :
    rebaseMotion H E t₁ = rebaseMotionWith H (invFunOn (H t₁) E) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.rebaseMotion`. -/
theorem rebaseMotion_apply (H : ℂ → ℂ → ℂ) (E : Set ℂ) (t₁ t w : ℂ) :
    rebaseMotion H E t₁ t w = H t (invFunOn (H t₁) E w) := rfl

/-- On image points $H(t_1, z)$ ($z \in E$), `PaperLib.Dynamics.rebaseMotion` evaluates to
$H(t, z)$. -/
theorem IsHolomorphicMotion.rebaseMotion_apply_image (hH : IsHolomorphicMotion H D t₀ E)
    (ht₁ : t₁ ∈ D) (t : ℂ) {z : ℂ} (hz : z ∈ E) :
    rebaseMotion H E t₁ t (H t₁ z) = H t z :=
  congrArg (H t) ((hH.injOn ht₁).leftInvOn_invFunOn hz)

/-- At $t_0$, `PaperLib.Dynamics.rebaseMotion` recovers `Function.invFunOn (H t₁) E` on
$H(t_1, E)$. -/
theorem IsHolomorphicMotion.rebaseMotion_base_apply (hH : IsHolomorphicMotion H D t₀ E)
    (ht₁ : t₁ ∈ D) {w : ℂ} (hw : w ∈ H t₁ '' E) :
    rebaseMotion H E t₁ t₀ w = invFunOn (H t₁) E w :=
  (hH.rebaseMotionWith ht₁ (hH.injOn ht₁).leftInvOn_invFunOn).2 hw

/-- Canonical re-basing preserves `PaperLib.Dynamics.IsHolomorphicMotion` on $H(t_1, E)$ over
$(D, t_1)$. -/
theorem IsHolomorphicMotion.rebaseMotion (hH : IsHolomorphicMotion H D t₀ E) (ht₁ : t₁ ∈ D) :
    IsHolomorphicMotion (rebaseMotion H E t₁) D t₁ (H t₁ '' E) :=
  (hH.rebaseMotionWith ht₁ (hH.injOn ht₁).leftInvOn_invFunOn).1

/-- Canonical basepoint re-basing preserves `PaperLib.Dynamics.IsLocallyBoundedMotion` on
$H(t_1, E)$. -/
theorem IsLocallyBoundedMotion.rebaseMotion (hB : IsLocallyBoundedMotion H D E) (t₁ : ℂ) :
    IsLocallyBoundedMotion (rebaseMotion H E t₁) D (H t₁ '' E) :=
  hB.rebaseMotionWith fun _ ⟨z, hz, hzw⟩ ↦ invFunOn_mem ⟨z, hz, hzw⟩

private lemma basepoint_limit_eq (hH : IsHolomorphicMotion H D t₀ E) {u : ℕ → ℂ} {zLim : ℂ}
    {g : ℂ → ℂ} (huE : ∀ n, u n ∈ E) (hu_lim : Tendsto u atTop (𝓝 zLim))
    (hg_conv : TendstoLocallyUniformlyOn (fun n t ↦ H t (u n)) g atTop D) : g t₀ = zLim := by
  have h1 : Tendsto (fun n ↦ H t₀ (u n)) atTop (𝓝 (g t₀)) := hg_conv.tendsto_at hH.base_mem
  rw [show (fun n ↦ H t₀ (u n)) = u from funext fun n ↦ hH.base_eq (huE n)] at h1
  exact tendsto_nhds_unique h1 hu_lim

/-- **Hurwitz non-collision of limit tracks**: on open preconnected $D$, if $z_n \to z_\infty$ and
$w_n \to w_\infty$ in $E$ with $z_n \ne w_n$ frequently and $H(-, z_n) \to g$, $H(-, w_n) \to g'$
locally uniformly on $D$, then $g \ne g'$ on $D$ or ($g = g'$ on $D$ and $z_\infty = w_\infty$). -/
theorem IsHolomorphicMotion.hurwitz_ne_or_eq (hH : IsHolomorphicMotion H D t₀ E)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) {zSeq wSeq : ℕ → ℂ} {zLim wLim : ℂ}
    {g g' : ℂ → ℂ} (hzE : ∀ n, zSeq n ∈ E) (hwE : ∀ n, wSeq n ∈ E)
    (hz_lim : Tendsto zSeq atTop (𝓝 zLim)) (hw_lim : Tendsto wSeq atTop (𝓝 wLim))
    (hg_conv : TendstoLocallyUniformlyOn (fun n t ↦ H t (zSeq n)) g atTop D)
    (hg'_conv : TendstoLocallyUniformlyOn (fun n t ↦ H t (wSeq n)) g' atTop D)
    (hne_freq : ∃ᶠ n in atTop, zSeq n ≠ wSeq n) :
    (∀ t ∈ D, g t ≠ g' t) ∨ ((∀ t ∈ D, g t = g' t) ∧ zLim = wLim) := by
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (fun t ↦ H t (zSeq n) - H t (wSeq n)) D :=
    Eventually.of_forall fun n ↦
      (hH.differentiableOn (hzE n)).sub (hH.differentiableOn (hwE n))
  have hne_zero : ∃ᶠ n in atTop, ∀ t ∈ D, H t (zSeq n) - H t (wSeq n) ≠ 0 :=
    hne_freq.mono fun n hn t ht hsub ↦ hn (hH.injOn ht (hzE n) (hwE n) (sub_eq_zero.mp hsub))
  rcases TauCeti.hurwitz hD_open hD_conn hdiff (hg_conv.sub hg'_conv) hne_zero with hnever | hall
  · exact Or.inl fun t ht heq ↦ hnever t ht (sub_eq_zero.mpr heq)
  · have heqD : ∀ t ∈ D, g t = g' t := fun t ht ↦ sub_eq_zero.mp (hall t ht)
    exact Or.inr ⟨heqD, basepoint_limit_eq hH hzE hz_lim hg_conv ▸
      basepoint_limit_eq hH hwE hw_lim hg'_conv ▸ heqD t₀ hH.base_mem⟩

/-- Distinct basepoint limits ($z_\infty \ne w_\infty$) prevent limit-track collisions everywhere
on open preconnected $D$. -/
theorem IsHolomorphicMotion.hurwitz_ne_of_ne (hH : IsHolomorphicMotion H D t₀ E)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) {zSeq wSeq : ℕ → ℂ} {zLim wLim : ℂ}
    {g g' : ℂ → ℂ} (hzE : ∀ n, zSeq n ∈ E) (hwE : ∀ n, wSeq n ∈ E)
    (hz_lim : Tendsto zSeq atTop (𝓝 zLim)) (hw_lim : Tendsto wSeq atTop (𝓝 wLim))
    (hg_conv : TendstoLocallyUniformlyOn (fun n t ↦ H t (zSeq n)) g atTop D)
    (hg'_conv : TendstoLocallyUniformlyOn (fun n t ↦ H t (wSeq n)) g' atTop D)
    (hne : zLim ≠ wLim) : ∀ t ∈ D, g t ≠ g' t := by
  have hev : ∀ᶠ n in atTop, zSeq n ≠ wSeq n := by
    have hd : 0 < dist zLim wLim / 2 := half_pos (dist_pos.mpr hne)
    filter_upwards [Metric.tendsto_nhds.mp hz_lim _ hd, Metric.tendsto_nhds.mp hw_lim _ hd]
      with n hzn hwn heq
    exact (ball_disjoint_ball (add_halves _).le).ne_of_mem hzn hwn heq
  rcases hH.hurwitz_ne_or_eq hD_open hD_conn hzE hwE hz_lim hw_lim hg_conv hg'_conv hev.frequently
    with hnever | ⟨_, heq_lim⟩
  · exact hnever
  · exact False.elim (hne heq_lim)

end CalculusAndHurwitz

/-! ### The Mañé–Sad–Sullivan Closure and Topological-Embedding $\lambda$-Lemma -/

section LambdaLemma

variable {H G : ℂ → ℂ → ℂ} {D E : Set ℂ} {t₀ : ℂ}

/-- Canonical Mañé–Sad–Sullivan closure extension $\overline{H}$ of $H$, defined on
$D \times \overline{E}$ as $\lim_{w \to z, w \in E} H(t, w)$ and equal to $H(t, z)$ outside. -/
noncomputable def extendMotion (H : ℂ → ℂ → ℂ) (D E : Set ℂ) (t z : ℂ) : ℂ := by
  classical exact if t ∈ D ∧ z ∈ closure E then limUnder (𝓝[E] z) (fun w ↦ H t w) else H t z

/-- Definitional evaluation of `PaperLib.Dynamics.extendMotion` on $D \times \overline{E}$. -/
theorem extendMotion_def {t z : ℂ} (ht : t ∈ D) (hz : z ∈ closure E) :
    extendMotion H D E t z = limUnder (𝓝[E] z) (fun w ↦ H t w) := by
  classical simp [extendMotion, ht, hz]

/-- Outside $D$, `PaperLib.Dynamics.extendMotion` agrees with $H$. -/
@[simp, grind =] theorem extendMotion_of_not_mem_left (H : ℂ → ℂ → ℂ) (D E : Set ℂ) {t : ℂ}
    (ht : t ∉ D) (z : ℂ) : extendMotion H D E t z = H t z := by classical simp [extendMotion, ht]

/-- Outside $\overline{E}$, `PaperLib.Dynamics.extendMotion` agrees with $H$. -/
@[simp, grind =] theorem extendMotion_of_not_mem_right (H : ℂ → ℂ → ℂ) (D E : Set ℂ) (t : ℂ) {z : ℂ}
    (hz : z ∉ closure E) : extendMotion H D E t z = H t z := by classical simp [extendMotion, hz]

private lemma tendstoLocallyUniformlyOn_comp_filter {F : ℂ → ℂ → ℂ} {f : ℂ → ℂ} {z : ℂ} {u : ℕ → ℂ}
    (hD_open : IsOpen D) (hF : TendstoLocallyUniformlyOn F f (𝓝[E] z) D)
    (hu : Tendsto u atTop (𝓝[E] z)) : TendstoLocallyUniformlyOn (fun n ↦ F (u n)) f atTop D := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hD_open] at hF ⊢
  exact fun K hKD hK ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
    hu.eventually (Metric.tendstoUniformlyOn_iff.mp (hF K hKD hK) ε hε)

private lemma isolated_or_punctured_seq (E : Set ℂ) (z : ℂ) :
    (∀ᶠ w in 𝓝[E] z, w = z) ∨
      ∃ u : ℕ → ℂ, (∀ n, u n ∈ E ∧ u n ≠ z) ∧ Tendsto u atTop (𝓝 z) := by
  by_cases hne : (𝓝[E \ {z}] z).NeBot
  · obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[E \ {z}] z)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually self_mem_nhdsWithin)
    exact Or.inr ⟨fun n ↦ u (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n),
      (hu.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)⟩
  · rw [not_neBot, ← Filter.empty_mem_iff_bot, mem_nhdsWithin] at hne
    obtain ⟨U, hUo, hzU, hUempty⟩ := hne
    have hmem : (E \ {z})ᶜ ∈ 𝓝[E] z :=
      mem_nhdsWithin.mpr ⟨U, hUo, hzU, fun _ ⟨hwU, hwE⟩ hw_diff ↦ hUempty ⟨hwU, hw_diff⟩⟩
    refine Or.inl ?_
    filter_upwards [self_mem_nhdsWithin, hmem] with w hwE hwnot
    by_contra hwne; exact hwnot ⟨hwE, hwne⟩

private lemma exists_unique_track_limit (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {z : ℂ} (hz : z ∈ closure E) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q D ∧
      TendstoLocallyUniformlyOn (fun w t ↦ H t w) q (𝓝[E] z) D := by
  rcases isolated_or_punctured_seq E z with hiso | ⟨u, hu_mem, hu_lim⟩
  · -- Step 1: Isolated point in `E`; tracks are eventually constant along `𝓝[E] z`.
    have hzE : z ∈ E := by
      have : (𝓝[E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
      have hmemE : ∀ᶠ w in 𝓝[E] z, w ∈ E := self_mem_nhdsWithin
      obtain ⟨w, hwE, hwz⟩ := (hmemE.and hiso).exists
      exact hwz ▸ hwE
    refine ⟨fun t ↦ H t z, hH.differentiableOn hzE,
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hD_open).mpr fun K _ _ ↦
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    filter_upwards [hiso] with w hwz t _; subst hwz; simpa using hε
  · -- Step 2: Accumulation point; extract one holomorphic limit track `q` via Montel.
    obtain ⟨φ, q, hφ, hq_diff, hq_conv⟩ := TauCeti.montel hD_open
      (fun n ↦ hH.differentiableOn (hu_mem n).1) (hB.isLocallyBoundedOn_comp fun n ↦ (hu_mem n).1)
    refine ⟨q, hq_diff, (tendstoLocallyUniformlyOn_iff_forall_isCompact hD_open).mpr
      fun K hKD hK ↦ ?_⟩
    -- Step 3: Show every subsequence along `𝓝[E] z` has a sub-subsequence converging to `q`
    -- via Montel + Hurwitz non-collision anchored at `t₀`.
    rw [tendstoUniformlyOn_iff_restrict]
    refine (UniformFun.tendsto_iff_tendstoUniformly
      (F := fun w ↦ UniformFun.ofFun (K.domRestrict fun t ↦ H t w))
      (f := UniformFun.ofFun (K.domRestrict q))).mp (tendsto_of_subseq_tendsto fun v hv ↦ ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hv.eventually self_mem_nhdsWithin)
    let v' : ℕ → ℂ := fun n ↦ v (n + N)
    have hv'E : ∀ n, v' n ∈ E := fun n ↦ hN (n + N) (Nat.le_add_left N n)
    have hv'_lim : Tendsto v' atTop (𝓝 z) :=
      (hv.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
    obtain ⟨ψ, g, hψ, hg_diff, hg_conv⟩ := TauCeti.montel hD_open
      (fun n ↦ hH.differentiableOn (hv'E n)) (hB.isLocallyBoundedOn_comp hv'E)
    have hne_gq : ∃ᶠ k in atTop, ∀ s ∈ D, g s - H s (u (φ k)) ≠ 0 :=
      (Eventually.of_forall fun k s hs ↦ sub_ne_zero.mpr <|
        hH.hurwitz_ne_of_ne hD_open hD_conn (fun n ↦ hv'E (ψ n)) (fun _ ↦ (hu_mem (φ k)).1)
          (hv'_lim.comp hψ.tendsto_atTop) tendsto_const_nhds hg_conv
          (TauCeti.tendstoUniformlyOn_const (fun r ↦ H r (u (φ k))) atTop
            D).tendstoLocallyUniformlyOn
          (hu_mem (φ k)).2.symm s hs).frequently
    have hdiff_gq : ∀ᶠ k in atTop, DifferentiableOn ℂ (fun s ↦ g s - H s (u (φ k))) D :=
      Eventually.of_forall fun k ↦ hg_diff.sub (hH.differentiableOn (hu_mem (φ k)).1)
    have hconv_gq := (TauCeti.tendstoUniformlyOn_const g atTop D).tendstoLocallyUniformlyOn.sub
      hq_conv
    have hgq_eq : EqOn g q D := by
      rcases TauCeti.hurwitz hD_open hD_conn hdiff_gq hconv_gq hne_gq with hnever | hall
      · exfalso
        have hgt₀ := basepoint_limit_eq hH (fun n ↦ hv'E (ψ n))
          (hv'_lim.comp hψ.tendsto_atTop) hg_conv
        have hqt₀ := basepoint_limit_eq hH (fun k ↦ (hu_mem (φ k)).1)
          (hu_lim.comp hφ.tendsto_atTop) hq_conv
        exact hnever t₀ hH.base_mem (sub_eq_zero.mpr (hgt₀.trans hqt₀.symm))
      · exact fun s hs ↦ sub_eq_zero.mp (hall s hs)
    exact ⟨fun n ↦ ψ n + N, UniformFun.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformlyOn_iff_restrict.mp
        ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
          ((hg_conv.congr_right hgq_eq).mono hKD)))⟩

/-- **Mañé–Sad–Sullivan $\lambda$-lemma (part 1a)**: for $z \in \overline{E}$, $H(-, w) \to
\overline{H}(-, z)$ locally uniformly on $D$ along $\mathcal{N}_E(z)$, with holomorphic limit. -/
theorem IsHolomorphicMotion.tendstoLocallyUniformlyOn_extendMotion
    (hH : IsHolomorphicMotion H D t₀ E) (hB : IsLocallyBoundedMotion H D E)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) {z : ℂ} (hz : z ∈ closure E) :
    DifferentiableOn ℂ (fun t ↦ extendMotion H D E t z) D ∧
      TendstoLocallyUniformlyOn (fun w t ↦ H t w) (fun t ↦ extendMotion H D E t z) (𝓝[E] z) D := by
  have : (𝓝[E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  obtain ⟨q, hq_diff, hq_conv⟩ := exists_unique_track_limit hH hB hD_open hD_conn hz
  have hq_eq : EqOn q (fun t ↦ extendMotion H D E t z) D := fun t ht ↦ by
    dsimp only; rw [extendMotion_def ht hz]; exact (hq_conv.tendsto_at ht).limUnder_eq.symm
  exact ⟨hq_diff.congr fun t ht ↦ (hq_eq ht).symm, hq_conv.congr_right hq_eq⟩

/-- **Agreement of `PaperLib.Dynamics.extendMotion` on $E$**: $\overline{H}(t, z) = H(t, z)$ for
$z \in E$ when $H$ is a locally bounded holomorphic motion on open preconnected $D$. -/
theorem IsHolomorphicMotion.extendMotion_eq_on (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (t : ℂ) {z : ℂ} (hz : z ∈ E) : extendMotion H D E t z = H t z := by
  by_cases ht : t ∈ D
  · have hconv := (hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn
      (subset_closure hz)).2.tendsto_at ht
    exact tendsto_nhds_unique (hconv.mono_left (pure_le_nhdsWithin hz))
      (tendsto_pure_nhds (fun w ↦ H t w) z)
  · exact extendMotion_of_not_mem_left H D E ht z

/-- **Mañé–Sad–Sullivan $\lambda$-lemma (part 1b: uniqueness)**: any $G$ agreeing with $H$ on
$D \times E$ with slice continuity on $\overline{E}$ equals $\overline{H}$ on
$D \times \overline{E}$. -/
theorem IsHolomorphicMotion.extendMotion_unique (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hGE : ∀ t ∈ D, ∀ z ∈ E, G t z = H t z) (hG_cont : ∀ t ∈ D, ContinuousOn (G t) (closure E))
    {t : ℂ} (ht : t ∈ D) {z : ℂ} (hz : z ∈ closure E) :
    G t z = extendMotion H D E t z := by
  have : (𝓝[E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have h2 : Tendsto (G t) (𝓝[E] z) (𝓝 (extendMotion H D E t z)) := by
    refine ((hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz).2.tendsto_at
      ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hwE; exact (hGE t ht w hwE).symm
  exact tendsto_nhds_unique (((hG_cont t ht) z hz).mono subset_closure) h2

/-- **Exact compact-set norm bound preservation**: $\lVert H \rVert \le M$ on $K \times E$
($K \subseteq D$) implies $\lVert \overline{H} \rVert \le M$ on $K \times \overline{E}$. -/
theorem IsLocallyBoundedMotion.norm_extendMotion_le {K : Set ℂ} {M : ℝ}
    (hH : IsHolomorphicMotion H D t₀ E) (hB : IsLocallyBoundedMotion H D E)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hKD : K ⊆ D)
    (hM : ∀ t ∈ K, ∀ w ∈ E, ‖H t w‖ ≤ M) {t : ℂ} (ht : t ∈ K) {z : ℂ} (hz : z ∈ closure E) :
    ‖extendMotion H D E t z‖ ≤ M := by
  have : (𝓝[E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  refine le_of_tendsto
    (((hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz).2.tendsto_at (hKD ht)).norm)
    ?_
  filter_upwards [self_mem_nhdsWithin] with w hwE; exact hM t ht w hwE

/-- **Mañé–Sad–Sullivan $\lambda$-lemma (part 2b: local boundedness on $\overline{E}$)**:
`PaperLib.Dynamics.extendMotion H D E` is locally bounded on $D$ with respect to $\overline{E}$. -/
theorem IsLocallyBoundedMotion.extendMotion (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D) :
    IsLocallyBoundedMotion (extendMotion H D E) D (closure E) :=
  fun K hKD hK ↦ let ⟨M, hM⟩ := hB K hKD hK
    ⟨M, fun _ ht _ hz ↦ hB.norm_extendMotion_le hH hD_open hD_conn hKD hM ht hz⟩

/-- **Mañé–Sad–Sullivan $\lambda$-lemma (part 2a: holomorphic motion on $\overline{E}$)**:
`PaperLib.Dynamics.extendMotion H D E` is a holomorphic motion of $\overline{E}$ over
$(D, t_0)$. -/
theorem IsHolomorphicMotion.extendMotion (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D) :
    IsHolomorphicMotion (extendMotion H D E) D t₀ (closure E) := by
  refine ⟨hH.base_mem, fun z hz ↦ ?_, fun t ht z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun z hz ↦
    (hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz).1⟩
  · have : (𝓝[E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    have h1 := (hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz).2.tendsto_at
      hH.base_mem
    have h2 : Tendsto (fun w ↦ H t₀ w) (𝓝[E] z) (𝓝 z) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hwE; exact (hH.base_eq hwE).symm
    exact tendsto_nhds_unique h1 h2
  · by_contra hne
    obtain ⟨u₁, hu₁E, hu₁_lim⟩ := mem_closure_iff_seq_limit.mp hz₁
    obtain ⟨u₂, hu₂E, hu₂_lim⟩ := mem_closure_iff_seq_limit.mp hz₂
    have hconv₁ := tendstoLocallyUniformlyOn_comp_filter hD_open
      (hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz₁).2
      (tendsto_nhdsWithin_iff.mpr ⟨hu₁_lim, Eventually.of_forall hu₁E⟩)
    have hconv₂ := tendstoLocallyUniformlyOn_comp_filter hD_open
      (hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz₂).2
      (tendsto_nhdsWithin_iff.mpr ⟨hu₂_lim, Eventually.of_forall hu₂E⟩)
    exact hH.hurwitz_ne_of_ne hD_open hD_conn hu₁E hu₂E hu₁_lim hu₂_lim hconv₁ hconv₂ hne t ht heq

/-- Spatial slice continuity of $z \mapsto \overline{H}(t, z)$ ($t \in D$) on $\overline{E}$. -/
@[fun_prop]
theorem IsHolomorphicMotion.continuousOn_extendMotion_right (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {t : ℂ} (ht : t ∈ D) : ContinuousOn (Dynamics.extendMotion H D E t) (closure E) := by
  rw [Metric.continuousOn_iff]
  intro z₀ hz₀ ε hε
  have hpt := (hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz₀).2.tendsto_at ht
  obtain ⟨U, hUo, hz₀U, hUsub⟩ :=
    mem_nhdsWithin.mp (Metric.tendsto_nhds.mp hpt (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀U
  refine ⟨δ, hδ, fun z hz hd ↦ ?_⟩
  have hpt_z := (hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz).2.tendsto_at ht
  have : (𝓝[E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hmemE : ∀ᶠ w in 𝓝[E] z, w ∈ E := self_mem_nhdsWithin
  have hball_nhds : ∀ᶠ w in 𝓝[E] z, w ∈ ball z₀ δ := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hd)
  have hclose_nhds : ∀ᶠ w in 𝓝[E] z, dist (H t w) (Dynamics.extendMotion H D E t z) < ε / 2 :=
    Metric.tendsto_nhds.mp hpt_z (ε / 2) (half_pos hε)
  obtain ⟨w, ⟨⟨hwE, hw_ball⟩, hw_close⟩⟩ := ((hmemE.and hball_nhds).and hclose_nhds).exists
  have htri := dist_triangle (Dynamics.extendMotion H D E t z) (H t w)
    (Dynamics.extendMotion H D E t z₀)
  rw [dist_comm _ (H t w)] at htri
  have hw_z₀ : dist (H t w) (Dynamics.extendMotion H D E t z₀) < ε / 2 := hUsub ⟨hball hw_ball, hwE⟩
  linarith

/-- **Mañé–Sad–Sullivan $\lambda$-lemma (part 3: joint continuity)**: the uncurried extension
$(t, z) \mapsto \overline{H}(t, z)$ is continuous on $D \times \overline{E}$. -/
theorem IsHolomorphicMotion.continuousOn_uncurry_extendMotion (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D) :
    ContinuousOn (uncurry (Dynamics.extendMotion H D E)) (D ×ˢ closure E) := by
  have hH_bar := hH.extendMotion hB hD_open hD_conn
  have hequi : EquicontinuousOn (fun z : closure E ↦ fun t ↦ Dynamics.extendMotion H D E t z.1) D :=
    (hB.extendMotion hH hD_open hD_conn).isLocallyBoundedOn_subtype.equicontinuousOn hD_open
      fun z ↦ hH_bar.differentiableOn z.2
  rw [Metric.continuousOn_iff]
  rintro ⟨t₁, z₁⟩ ⟨ht₁, hz₁⟩ ε hε
  have hequi_at : ∀ᶠ t in 𝓝[D] t₁, ∀ z : closure E,
      dist (Dynamics.extendMotion H D E t₁ z.1) (Dynamics.extendMotion H D E t z.1) < ε / 2 :=
    (hequi t₁ ht₁) {p : ℂ × ℂ | dist p.1 p.2 < ε / 2} (Metric.dist_mem_uniformity (half_pos hε))
  obtain ⟨U, hUo, ht₁U, hUsub⟩ := mem_nhdsWithin.mp hequi_at
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hUo t₁ ht₁U
  obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousOn_iff.mp
    (hH.continuousOn_extendMotion_right hB hD_open hD_conn ht₁) z₁ hz₁ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨t, z⟩ ⟨htD, hzCl⟩ hdist
  have ht_dist := (le_max_left _ (dist z z₁)).trans_lt (hdist.trans_le (min_le_left _ _))
  have hz_dist := (le_max_right (dist t t₁) _).trans_lt (hdist.trans_le (min_le_right _ _))
  have h1 : dist (Dynamics.extendMotion H D E t z) (Dynamics.extendMotion H D E t₁ z) < ε / 2 := by
    rw [dist_comm]; exact hUsub ⟨hball₁ ht_dist, htD⟩ ⟨z, hzCl⟩
  dsimp only [uncurry]
  linarith [dist_triangle (Dynamics.extendMotion H D E t z) (Dynamics.extendMotion H D E t₁ z)
    (Dynamics.extendMotion H D E t₁ z₁), hcont₂ z hzCl hz_dist]

/-- Inclusion $\overline{H}(t, \overline{E}) \subseteq \overline{H(t, E)}$ for every $t \in D$. -/
theorem IsHolomorphicMotion.image_extendMotion_closure_subset (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {t : ℂ} (ht : t ∈ D) : Dynamics.extendMotion H D E t '' closure E ⊆ closure (H t '' E) := by
  rw [← image_congr fun z hz ↦ hH.extendMotion_eq_on hB hD_open hD_conn t hz]
  exact (hH.continuousOn_extendMotion_right hB hD_open hD_conn ht).image_closure

/-- When $\overline{E}$ is compact, $\overline{H}(t, \overline{E}) = \overline{H(t, E)}$ for all
$t \in D$. -/
theorem IsHolomorphicMotion.image_extendMotion_closure_eq_of_isCompact
    (hH : IsHolomorphicMotion H D t₀ E) (hB : IsLocallyBoundedMotion H D E)
    (hD_open : IsOpen D) (hD_conn : IsPreconnected D) (hK : IsCompact (closure E))
    {t : ℂ} (ht : t ∈ D) : Dynamics.extendMotion H D E t '' closure E = closure (H t '' E) := by
  refine Subset.antisymm (hH.image_extendMotion_closure_subset hB hD_open hD_conn ht) ?_
  refine closure_minimal ?_
    (hK.image_of_continuousOn (hH.continuousOn_extendMotion_right hB hD_open hD_conn ht)).isClosed
  rintro _ ⟨z, hzE, rfl⟩
  exact ⟨z, subset_closure hzE, hH.extendMotion_eq_on hB hD_open hD_conn t hzE⟩

private lemma continuous_sliceHomeomorph_inv (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {t : ℂ} (ht : t ∈ D) :
    Continuous ((hH.extendMotion hB hD_open hD_conn |>.injOn ht).bijOn_image.equiv).symm := by
  -- Step 1: Re-base the extended motion `Hbar` to basepoint `t` on `F₁ = Hbar(t, closure E)`.
  let Hbar := extendMotion H D E
  let F₁ : Set ℂ := Hbar t '' closure E
  have hH_bar : IsHolomorphicMotion Hbar D t₀ (closure E) := hH.extendMotion hB hD_open hD_conn
  let e : closure E ≃ F₁ := (hH_bar.injOn ht).bijOn_image.equiv
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  let H₁ := rebaseMotion Hbar (closure E) t
  have hH₁ : IsHolomorphicMotion H₁ D t F₁ := hH_bar.rebaseMotion ht
  have hB₁ : IsLocallyBoundedMotion H₁ D F₁ := (hB.extendMotion hH hD_open hD_conn).rebaseMotion t
  -- Step 2: Apply slice continuity to `extendMotion H₁` at `t₀` (agrees with `e.symm` on `F₁`).
  have hdom : Continuous (F₁.domRestrict (extendMotion H₁ D F₁ t₀)) :=
    ((hH₁.continuousOn_extendMotion_right hB₁ hD_open hD_conn hH_bar.base_mem).mono
      subset_closure).domRestrict
  refine hdom.congr fun w ↦ ?_
  obtain ⟨z, hz, hzw⟩ := w.2
  rw [show w = ⟨Hbar t z, ⟨z, hz, rfl⟩⟩ from Subtype.ext hzw.symm]
  dsimp only [Set.domRestrict, Function.comp_apply]
  have h1 : extendMotion H₁ D F₁ t₀ (Hbar t z) = z := by
    rw [hH₁.extendMotion_eq_on hB₁ hD_open hD_conn t₀ ⟨z, hz, rfl⟩]
    dsimp only [H₁]
    rw [hH_bar.rebaseMotion_apply_image ht t₀ hz, hH_bar.base_eq hz]
  have happ : e ⟨z, hz⟩ = ⟨Hbar t z, ⟨z, hz, rfl⟩⟩ := rfl
  exact h1.trans (congrArg Subtype.val (happ ▸ e.symm_apply_apply ⟨z, hz⟩)).symm

/-- **Mañé–Sad–Sullivan $\lambda$-lemma (part 4: homeomorphic slices)**: for $t \in D$,
$\overline{H}(t, -)$ restricts to $\overline{E} \simeq_t \overline{H}(t, \overline{E})$ without
compactness on $\overline{E}$, proved by re-basing $\overline{H}$ to $t$. -/
noncomputable def sliceHomeomorph (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {t : ℂ} (ht : t ∈ D) : closure E ≃ₜ (extendMotion H D E t '' closure E) where
  toEquiv := ((hH.extendMotion hB hD_open hD_conn).injOn ht).bijOn_image.equiv
  continuous_toFun :=
    (hH.continuousOn_extendMotion_right hB hD_open hD_conn ht).mapsToRestrict
      (mapsTo_image (extendMotion H D E t) (closure E))
  continuous_invFun := continuous_sliceHomeomorph_inv hH hB hD_open hD_conn ht

/-- Coerced forward evaluation of `PaperLib.Dynamics.sliceHomeomorph`. -/
@[simp, grind =] theorem coe_sliceHomeomorph_apply (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {t : ℂ} (ht : t ∈ D) (z : closure E) :
    ((sliceHomeomorph hH hB hD_open hD_conn ht z : extendMotion H D E t '' closure E) : ℂ) =
      extendMotion H D E t z.1 := by rfl

/-- Subtype-valued forward evaluation of `PaperLib.Dynamics.sliceHomeomorph`. -/
theorem sliceHomeomorph_apply (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {t : ℂ} (ht : t ∈ D) (z : closure E) :
    sliceHomeomorph hH hB hD_open hD_conn ht z =
      ⟨extendMotion H D E t z.1, mem_image_of_mem _ z.2⟩ := by rfl

/-- Inverse evaluation of `PaperLib.Dynamics.sliceHomeomorph` at $\overline{H}(t, z)$. -/
@[simp, grind =] theorem coe_sliceHomeomorph_symm_apply_image (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    {t : ℂ} (ht : t ∈ D) {z : ℂ} (hz : z ∈ closure E) :
    (((sliceHomeomorph hH hB hD_open hD_conn ht).symm
        ⟨extendMotion H D E t z, mem_image_of_mem _ hz⟩ : closure E) : ℂ) = z :=
  congrArg Subtype.val ((sliceHomeomorph hH hB hD_open hD_conn ht).symm_apply_apply ⟨z, hz⟩)

/-- At $t_0 \in D$, `PaperLib.Dynamics.sliceHomeomorph` acts as the identity in $\mathbb{C}$. -/
theorem sliceHomeomorph_base_apply (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (z : closure E) : ((sliceHomeomorph hH hB hD_open hD_conn hH.base_mem z :
        extendMotion H D E t₀ '' closure E) : ℂ) = z.1 := by
  rw [coe_sliceHomeomorph_apply]
  exact (hH.extendMotion hB hD_open hD_conn).base_eq z.2

/-- **Mañé–Sad–Sullivan $\lambda$-Lemma**: `extendMotion H D E` extends $H$ uniquely with locally
uniform $\mathcal{N}_E(z)$ limits, is a jointly continuous locally bounded holomorphic motion on
$\overline{E}$, with slice homeomorphisms $\overline{E} \simeq_t \overline{H}(t, \overline{E})$. -/
theorem IsHolomorphicMotion.lambda_lemma (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D) :
    (∀ t ∈ D, ∀ z ∈ E, Dynamics.extendMotion H D E t z = H t z) ∧
      (∀ z ∈ closure E, TendstoLocallyUniformlyOn (fun w t ↦ H t w)
        (fun t ↦ Dynamics.extendMotion H D E t z) (𝓝[E] z) D) ∧
      (∀ G : ℂ → ℂ → ℂ, (∀ t ∈ D, ∀ z ∈ E, G t z = H t z) →
        (∀ t ∈ D, ContinuousOn (G t) (closure E)) →
        ∀ t ∈ D, ∀ z ∈ closure E, G t z = Dynamics.extendMotion H D E t z) ∧
      IsHolomorphicMotion (Dynamics.extendMotion H D E) D t₀ (closure E) ∧
      IsLocallyBoundedMotion (Dynamics.extendMotion H D E) D (closure E) ∧
      ContinuousOn (uncurry (Dynamics.extendMotion H D E)) (D ×ˢ closure E) ∧
      ∀ t ∈ D, ∃ h : closure E ≃ₜ (Dynamics.extendMotion H D E t '' closure E),
        ∀ z : closure E, (h z : ℂ) = Dynamics.extendMotion H D E t z.1 :=
  ⟨fun t _ _ hz ↦ hH.extendMotion_eq_on hB hD_open hD_conn t hz,
    fun _ hz ↦ (hH.tendstoLocallyUniformlyOn_extendMotion hB hD_open hD_conn hz).2,
    fun _ hGE hGc _ ht _ hz ↦ hH.extendMotion_unique hB hD_open hD_conn hGE hGc ht hz,
    hH.extendMotion hB hD_open hD_conn, hB.extendMotion hH hD_open hD_conn,
    hH.continuousOn_uncurry_extendMotion hB hD_open hD_conn,
    fun _ ht ↦ ⟨sliceHomeomorph hH hB hD_open hD_conn ht,
      coe_sliceHomeomorph_apply hH hB hD_open hD_conn ht⟩⟩

/-- Connected-domain specialization of `PaperLib.Dynamics.IsHolomorphicMotion.lambda_lemma`. -/
theorem IsHolomorphicMotion.lambda_lemma_of_isConnected (hH : IsHolomorphicMotion H D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsConnected D) :
    (∀ t ∈ D, ∀ z ∈ E, Dynamics.extendMotion H D E t z = H t z) ∧
      (∀ z ∈ closure E, TendstoLocallyUniformlyOn (fun w t ↦ H t w)
        (fun t ↦ Dynamics.extendMotion H D E t z) (𝓝[E] z) D) ∧
      (∀ G : ℂ → ℂ → ℂ, (∀ t ∈ D, ∀ z ∈ E, G t z = H t z) →
        (∀ t ∈ D, ContinuousOn (G t) (closure E)) →
        ∀ t ∈ D, ∀ z ∈ closure E, G t z = Dynamics.extendMotion H D E t z) ∧
      IsHolomorphicMotion (Dynamics.extendMotion H D E) D t₀ (closure E) ∧
      IsLocallyBoundedMotion (Dynamics.extendMotion H D E) D (closure E) ∧
      ContinuousOn (uncurry (Dynamics.extendMotion H D E)) (D ×ˢ closure E) ∧
      ∀ t ∈ D, ∃ h : closure E ≃ₜ (Dynamics.extendMotion H D E t '' closure E),
        ∀ z : closure E, (h z : ℂ) = Dynamics.extendMotion H D E t z.1 :=
  hH.lambda_lemma hB hD_open hD_conn.isPreconnected

end LambdaLemma

/-! ### Equivariant Dynamical Conjugacy Extension and Examples -/

section EquivariantConjugacyAndWitnesses

variable {H f : ℂ → ℂ → ℂ} {D E : Set ℂ} {t₀ : ℂ}

/-- Forward invariance of $\overline{E}$ under continuous $f(t_0, -)$ for equivariant $H$. -/
theorem IsEquivariantMotion.mapsTo_closure (hE : IsEquivariantMotion H f D t₀ E)
    (hf₀ : ContinuousOn (f t₀) (_root_.closure E)) :
    MapsTo (f t₀) (_root_.closure E) (_root_.closure E) :=
  hE.mapsTo_base.closure_of_continuousOn hf₀

/-- **Equivariant dynamical conjugacy extension (part 1)**: if $H$ is equivariant for $f$ on $E$,
$f(t_0, -)$ is continuous on $\overline{E}$, and each $f(t, -)$ ($t \in D$) is continuous on
$\overline{H}(t, \overline{E})$, then $\overline{H}$ is equivariant for $f$ on $\overline{E}$. -/
theorem IsEquivariantMotion.closure (hE : IsEquivariantMotion H f D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hf₀ : ContinuousOn (f t₀) (_root_.closure E))
    (hft : ∀ t ∈ D, ContinuousOn (f t) (extendMotion H D E t '' _root_.closure E)) :
    IsEquivariantMotion (extendMotion H D E) f D t₀ (_root_.closure E) := by
  have hH := hE.isHolomorphicMotion
  have hmaps₀ := hE.mapsTo_closure hf₀
  refine ⟨hH.extendMotion hB hD_open hD_conn, hmaps₀, fun t ht z hz ↦ ?_⟩
  have : (𝓝[E] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hcont_H := hH.continuousOn_extendMotion_right hB hD_open hD_conn ht
  have hlhs : ContinuousOn (fun w ↦ extendMotion H D E t (f t₀ w)) (_root_.closure E) :=
    hcont_H.comp hf₀ hmaps₀
  have hrhs : ContinuousOn (fun w ↦ f t (extendMotion H D E t w)) (_root_.closure E) :=
    (hft t ht).comp hcont_H (mapsTo_image (extendMotion H D E t) (_root_.closure E))
  have ht2 : Tendsto (fun w ↦ extendMotion H D E t (f t₀ w)) (𝓝[E] z)
      (𝓝 (f t (extendMotion H D E t z))) := by
    refine ((hrhs z hz).mono subset_closure).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hwE
    rw [hH.extendMotion_eq_on hB hD_open hD_conn t (hE.mapsTo_base hwE),
      hH.extendMotion_eq_on hB hD_open hD_conn t hwE, hE.equivariant ht hwE]
  exact tendsto_nhds_unique ((hlhs z hz).mono subset_closure) ht2

/-- **Forward invariance of deformed closure slices**: $f(t, \overline{H}(t, \overline{E}))
\subseteq \overline{H}(t, \overline{E})$ for every $t \in D$. -/
theorem IsEquivariantMotion.mapsTo_slice_closure (hE : IsEquivariantMotion H f D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hf₀ : ContinuousOn (f t₀) (_root_.closure E))
    (hft : ∀ t ∈ D, ContinuousOn (f t) (extendMotion H D E t '' _root_.closure E))
    {t : ℂ} (ht : t ∈ D) : MapsTo (f t) (extendMotion H D E t '' _root_.closure E)
      (extendMotion H D E t '' _root_.closure E) := by
  rintro _ ⟨z, hz, rfl⟩
  have hext := hE.closure hB hD_open hD_conn hf₀ hft
  exact ⟨f t₀ z, hext.mapsTo_base hz, hext.equivariant ht hz⟩

/-- **Equivariant dynamical conjugacy extension (part 2)**: for every $t \in D$,
`PaperLib.Dynamics.sliceHomeomorph` topologically conjugates $f(t_0, -)|_{\overline{E}}$ to
$f(t, -)|_{\overline{H}(t, \overline{E})}$. -/
theorem IsEquivariantMotion.semiconj_sliceHomeomorph (hE : IsEquivariantMotion H f D t₀ E)
    (hB : IsLocallyBoundedMotion H D E) (hD_open : IsOpen D) (hD_conn : IsPreconnected D)
    (hf₀ : ContinuousOn (f t₀) (_root_.closure E))
    (hft : ∀ t ∈ D, ContinuousOn (f t) (extendMotion H D E t '' _root_.closure E))
    {t : ℂ} (ht : t ∈ D) :
    Semiconj (sliceHomeomorph hE.isHolomorphicMotion hB hD_open hD_conn ht)
      ((hE.mapsTo_closure hf₀).restrict (f t₀) (_root_.closure E) (_root_.closure E))
      ((hE.mapsTo_slice_closure hB hD_open hD_conn hf₀ hft ht).restrict (f t) _ _) :=
  fun z ↦ Subtype.ext ((hE.closure hB hD_open hD_conn hf₀ hft).equivariant ht z.2)

private lemma one_add_ne_zero_of_mem_ball {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) : 1 + t ≠ 0 := by
  intro h0
  have hlt : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma not_differentiableAt_star_zero : ¬ DifferentiableAt ℂ (star : ℂ → ℂ) 0 := by
  intro hd
  let d := deriv (star : ℂ → ℂ) 0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hd.hasDerivAt).def (half_pos zero_lt_one))
  let δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδ_lt : δ < r := half_lt_self hr
  have h1 := hball (y := (δ : ℂ)) (by simpa [Complex.norm_real, abs_of_pos hδ] using hδ_lt)
  have h2 := hball (y := (δ : ℂ) * I) (by simpa [Complex.norm_real, abs_of_pos hδ] using hδ_lt)
  simp only [zero_add, star_zero, sub_zero, smul_eq_mul] at h1 h2
  have h1' : ‖(δ : ℂ) * (1 - d)‖ ≤ 1 / 2 * ‖(δ : ℂ)‖ := by
    rwa [← show star (δ : ℂ) - (δ : ℂ) * d = (δ : ℂ) * (1 - d) by
      rw [Complex.star_def, Complex.conj_ofReal]; ring]
  have h2' : ‖(δ : ℂ) * I * (-1 - d)‖ ≤ 1 / 2 * ‖(δ : ℂ) * I‖ := by
    rwa [← show star ((δ : ℂ) * I) - (δ : ℂ) * I * d = (δ : ℂ) * I * (-1 - d) by
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h1'
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_I, mul_one] at h2'
  have hd1 : ‖1 - d‖ ≤ 1 / 2 := le_of_mul_le_mul_left (by linarith) hδ
  have hd2 : ‖-1 - d‖ ≤ 1 / 2 := le_of_mul_le_mul_left (by linarith) hδ
  have htri : (2 : ℝ) ≤ ‖1 - d‖ + ‖-1 - d‖ := by
    simpa only [Complex.norm_ofNat] using
      (show ‖(2 : ℂ)‖ ≤ ‖1 - d‖ + ‖-1 - d‖ from
        (congrArg norm (by ring : (2 : ℂ) = (1 - d) - (-1 - d))).trans_le (norm_sub_le _ _))
  linarith

private lemma isHolomorphicMotion_affineScale :
    IsHolomorphicMotion (fun t z : ℂ ↦ (1 + t) * z) (ball 0 1) 0 (ball 0 1) := by
  refine ⟨mem_ball_self zero_lt_one, fun z _ ↦ by simp, fun t ht _ _ _ _ heq ↦ ?_, fun z _ ↦
    ((differentiable_const (1 : ℂ)).add differentiable_id).mul_const z |>.differentiableOn⟩
  exact mul_left_cancel₀ (one_add_ne_zero_of_mem_ball ht) heq

/-- Non-vacuity and non-tautology witnesses for `PaperLib.Dynamics.IsHolomorphicMotion` on
$B(0, 1)$: $(1 + t) z$ is a holomorphic motion, while $t z$ and $(1 + \overline{t} / 2) z$ are not.
-/
theorem exists_isHolomorphicMotion_and_not_isHolomorphicMotion :
    IsHolomorphicMotion (fun t z : ℂ ↦ (1 + t) * z) (ball 0 1) 0 (ball 0 1) ∧
      ¬ IsHolomorphicMotion (fun t z : ℂ ↦ t * z) (ball 0 1) 0 (ball 0 1) ∧
      ¬ IsHolomorphicMotion (fun t z : ℂ ↦ (1 + star t / 2) * z) (ball 0 1) 0 (ball 0 1) := by
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp only [mem_ball_zero_iff]; norm_num
  refine ⟨isHolomorphicMotion_affineScale, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h.base_eq hhalf; norm_num at h0
  · have hd := (h.differentiableOn hhalf 0 (mem_ball_self zero_lt_one)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    refine not_differentiableAt_star_zero (((hd.sub_const (1 / 2 : ℂ)).mul_const
      (4 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_))
    dsimp only; ring

/-- Non-vacuity and non-tautology witnesses for `PaperLib.Dynamics.IsLocallyBoundedMotion` on
$B(0, 1)$: $(t, z) \mapsto (1 + t) z$ is locally bounded with respect to $B(0, 1)$, but not
$\mathbb{C}$. -/
theorem exists_isLocallyBoundedMotion_and_not_isLocallyBoundedMotion :
    IsLocallyBoundedMotion (fun t z : ℂ ↦ (1 + t) * z) (ball 0 1) (ball 0 1) ∧
      ¬ IsLocallyBoundedMotion (fun t z : ℂ ↦ (1 + t) * z) (ball 0 1) univ := by
  refine ⟨isLocallyBoundedMotion_of_forall_norm_le (M := 2) fun t ht z hz ↦ ?_, fun hB ↦ ?_⟩
  · have ht1 : ‖1 + t‖ ≤ 2 := (norm_add_le 1 t).trans
      (by linarith [norm_one (α := ℂ), (mem_ball_zero_iff.mp ht).le])
    simpa only [norm_mul, mul_one] using
      mul_le_mul ht1 (mem_ball_zero_iff.mp hz).le (norm_nonneg z) (by positivity)
  · obtain ⟨M, hM⟩ := hB.exists_forall_norm_le (mem_ball_self zero_lt_one)
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hle := hM (N : ℂ) (mem_univ _)
    simp only [add_zero, one_mul, Complex.norm_natCast] at hle; linarith

/-- Non-vacuity and non-tautology witnesses for `PaperLib.Dynamics.IsEquivariantMotion` on
$B(0, 1)$: $(1 + t) z$ is equivariant for $(1 + t)^{-1} w^2$, but not for $(t, w) \mapsto w^2$. -/
theorem exists_isEquivariantMotion_and_not_isEquivariantMotion :
    IsEquivariantMotion (fun t z : ℂ ↦ (1 + t) * z) (fun t w : ℂ ↦ (1 + t)⁻¹ * w ^ 2)
        (ball 0 1) 0 (ball 0 1) ∧
      ¬ IsEquivariantMotion (fun t z : ℂ ↦ (1 + t) * z) (fun _ w : ℂ ↦ w ^ 2)
        (ball 0 1) 0 (ball 0 1) := by
  refine ⟨⟨isHolomorphicMotion_affineScale, fun z hz ↦ ?_, fun t ht z _ ↦ ?_⟩, fun h ↦ ?_⟩
  · simp only [add_zero, inv_one, one_mul, mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
  · have hne : 1 + t ≠ 0 := one_add_ne_zero_of_mem_ball ht
    dsimp only
    rw [add_zero, inv_one, one_mul, mul_pow, ← mul_assoc, sq (1 + t), ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  · have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp only [mem_ball_zero_iff]; norm_num
    have heq := h.equivariant hhalf hhalf; norm_num at heq

end EquivariantConjugacyAndWitnesses

end PaperLib.Dynamics
