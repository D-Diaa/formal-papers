/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.BottleneckMatching.Distance

import Mathlib.Tactic.FinCases

/-!
# Sublevel-Set Interleavings and Finite Minimax Critical-Value Stability

This module develops $\varepsilon$-interleavings of $\mathbb{R}$-indexed set filtrations,
finite support entry thresholds and minimax critical values, bundled `MinimaxCyclePair`
structures, Lipschitz bottleneck stability for indexed and reindexed minimax persistence
diagrams, and the hollow-triangle cycle-filling pair on `Fin 3`.

## Main definitions

- `AlgebraicTopology.AreSublevelInterleaved`: $\varepsilon$-interleaving predicate for
  $\mathbb{R}$-indexed set filtrations.
- `AlgebraicTopology.supportThreshold`, `AlgebraicTopology.minimaxCriticalValue`: finite support
  entry threshold $\max_{x \in S} f(x)$ and minimax critical value
  $\min_{S \in C} \max_{x \in S} f(x)$.
- `AlgebraicTopology.MinimaxCyclePair`, `AlgebraicTopology.MinimaxCyclePair.birthValue`,
  `AlgebraicTopology.MinimaxCyclePair.deathValue`,
  `AlgebraicTopology.MinimaxCyclePair.persistencePoint`: bundled finite minimax cycle-filling pairs
  and their planar persistence points.
- `AlgebraicTopology.triangleBoundarySupport`, `AlgebraicTopology.triangleFillingSupport`,
  `AlgebraicTopology.triangleMinimaxPair`: hollow-triangle cycle-filling pair on `Fin 3`.

## Main results

- `AlgebraicTopology.areSublevelInterleaved_preimage_Iic_iff`,
  `AlgebraicTopology.areSublevelInterleaved_preimage_Iic_iff_dist_le`: exact characterization of
  $\varepsilon$-interleavings on sublevel-set preimages.
- `AlgebraicTopology.coe_subset_sublevel_iff_supportThreshold_le`,
  `AlgebraicTopology.isBirthDeathPair_persistencePoint`: sublevel entry characterization and
  birth-death ordering.
- `AlgebraicTopology.abs_supportThreshold_sub_le`,
  `AlgebraicTopology.abs_minimaxCriticalValue_sub_le`,
  `AlgebraicTopology.MinimaxCyclePair.dist_persistencePoint_le`: $1$-Lipschitz stability of
  thresholds, minimax critical values, and planar persistence points.
- `AlgebraicTopology.bijectionBottleneckDist_persistencePoint_le`,
  `AlgebraicTopology.isBijectionMatched_persistencePoint_dist`,
  `AlgebraicTopology.isDiagBottleneckMatched_persistencePoint_dist`,
  `AlgebraicTopology.isLifespanMatched_persistencePoint_dist`,
  `AlgebraicTopology.isBijectionMatched_reindexed_dist`,
  `AlgebraicTopology.isDiagBottleneckMatched_reindexed_dist`,
  `AlgebraicTopology.isLifespanMatched_reindexed_dist`: supremum-metric and pointwise bottleneck
  and lifespan stability theorems.
- `AlgebraicTopology.birthValue_triangleMinimaxPair_card`,
  `AlgebraicTopology.deathValue_triangleMinimaxPair_card`,
  `AlgebraicTopology.birthValue_triangleMinimaxPair_lt_deathValue`: explicit birth and death values
  for the hollow triangle under simplex cardinality.

## References

- D. Cohen-Steiner, H. Edelsbrunner, and J. Harer, *Stability of Persistence Diagrams*, Discrete
  Comput. Geom. 37 (2007), no. 1, 103–120, doi:10.1007/s00454-006-1276-5.
- H. Edelsbrunner and J. L. Harer, *Computational Topology: An Introduction*, American Mathematical
  Society, Providence, RI, 2010, ISBN 978-0-8218-4925-5.

## Tags

persistent homology, bottleneck distance, sublevel-set interleaving, minimax critical value,
stability
-/

public section

namespace AlgebraicTopology

/-! ### Sublevel-set interleavings and finite minimax critical-value stability -/

section MinimaxStability

variable {X ι : Type*}

/-- Predicate asserting that $F, G : \mathbb{R} \to \mathrm{Set}\,X$ are $\varepsilon$-interleaved:
$\varepsilon \ge 0$ and $F(t) \subseteq G(t + \varepsilon)$, $G(t) \subseteq F(t + \varepsilon)$
for all $t \in \mathbb{R}$. -/
@[expose] def AreSublevelInterleaved (F G : ℝ → Set X) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ t : ℝ, F t ⊆ G (t + ε) ∧ G t ⊆ F (t + ε)

/-- Unfolding characterization of `AreSublevelInterleaved`. -/
lemma areSublevelInterleaved_iff (F G : ℝ → Set X) (ε : ℝ) :
    AreSublevelInterleaved F G ε ↔ 0 ≤ ε ∧ ∀ t : ℝ, F t ⊆ G (t + ε) ∧ G t ⊆ F (t + ε) := Iff.rfl

/-- Nonnegativity of any sublevel interleaving shift $\varepsilon$. -/
lemma AreSublevelInterleaved.nonneg {F G : ℝ → Set X} {ε : ℝ} (h : AreSublevelInterleaved F G ε) :
    0 ≤ ε := h.1

/-- Reflexivity of `AreSublevelInterleaved` at shift $0$. -/
lemma AreSublevelInterleaved.refl (F : ℝ → Set X) : AreSublevelInterleaved F F 0 :=
  ⟨le_rfl, fun _ ↦ by simp⟩

/-- Symmetry of `AreSublevelInterleaved`. -/
lemma AreSublevelInterleaved.symm {F G : ℝ → Set X} {ε : ℝ} (h : AreSublevelInterleaved F G ε) :
    AreSublevelInterleaved G F ε :=
  ⟨h.1, fun t ↦ ⟨(h.2 t).2, (h.2 t).1⟩⟩

/-- Additivity of `AreSublevelInterleaved` under composition of shifts. -/
lemma AreSublevelInterleaved.trans {F G H : ℝ → Set X} {ε₁ ε₂ : ℝ}
    (h₁₂ : AreSublevelInterleaved F G ε₁) (h₂₃ : AreSublevelInterleaved G H ε₂) :
    AreSublevelInterleaved F H (ε₁ + ε₂) := by
  refine ⟨add_nonneg h₁₂.1 h₂₃.1, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [← add_assoc]; exact (h₁₂.2 t).1.trans (h₂₃.2 (t + ε₁)).1
  · rw [add_comm ε₁ ε₂, ← add_assoc]; exact (h₂₃.2 t).2.trans (h₁₂.2 (t + ε₂)).2

/-- Shift monotonicity of `AreSublevelInterleaved` for monotone set filtrations. -/
lemma AreSublevelInterleaved.mono {F G : ℝ → Set X} {ε₁ ε₂ : ℝ}
    (hF : Monotone F) (hG : Monotone G) (h : AreSublevelInterleaved F G ε₁) (hε : ε₁ ≤ ε₂) :
    AreSublevelInterleaved F G ε₂ :=
  ⟨h.1.trans hε, fun t ↦
    ⟨(h.2 t).1.trans (hG (add_le_add_right hε t)),
      (h.2 t).2.trans (hF (add_le_add_right hε t))⟩⟩

/-- Exact characterization of $\varepsilon$-interleaving of sublevel filtrations
$t \mapsto f^{-1}((-\infty, t])$ and $t \mapsto g^{-1}((-\infty, t])$. -/
theorem areSublevelInterleaved_preimage_Iic_iff (f g : X → ℝ) (ε : ℝ) :
    AreSublevelInterleaved (fun t ↦ f ⁻¹' Set.Iic t) (fun t ↦ g ⁻¹' Set.Iic t) ε ↔
      0 ≤ ε ∧ ∀ x : X, |f x - g x| ≤ ε := by
  constructor
  · rintro ⟨hε, hsub⟩
    refine ⟨hε, fun x ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
    · have hx : x ∈ f ⁻¹' Set.Iic (g x + ε) := (hsub (g x)).2 le_rfl; linarith [Set.mem_Iic.mp hx]
    · have hx : x ∈ g ⁻¹' Set.Iic (f x + ε) := (hsub (f x)).1 le_rfl; linarith [Set.mem_Iic.mp hx]
  · rintro ⟨hε, hfg⟩
    refine ⟨hε, fun t ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · change g x ≤ t + ε; linarith [(abs_sub_le_iff.mp (hfg x)).2, Set.mem_Iic.mp hx]
    · change f x ≤ t + ε; linarith [(abs_sub_le_iff.mp (hfg x)).1, Set.mem_Iic.mp hx]

/-- On a finite domain $X$, the sublevel filtrations of $f, g : X \to \mathbb{R}$ are
$\varepsilon$-interleaved if and only if $\mathrm{dist}(f, g) \le \varepsilon$. -/
theorem areSublevelInterleaved_preimage_Iic_iff_dist_le [Fintype X] (f g : X → ℝ) (ε : ℝ) :
    AreSublevelInterleaved (fun t ↦ f ⁻¹' Set.Iic t) (fun t ↦ g ⁻¹' Set.Iic t) ε ↔
      dist f g ≤ ε := by
  rw [areSublevelInterleaved_preimage_Iic_iff]
  refine ⟨fun ⟨hε, hfg⟩ ↦ (dist_pi_le_iff hε).mpr fun x ↦ by simpa [Real.dist_eq] using hfg x,
    fun h ↦ ⟨dist_nonneg.trans h,
      fun x ↦ Real.dist_eq (f x) (g x) ▸ (dist_le_pi_dist f g x).trans h⟩⟩

/-- On a finite domain $X$, the sublevel filtrations of $f, g : X \to \mathbb{R}$ are
$\mathrm{dist}(f, g)$-interleaved. -/
theorem areSublevelInterleaved_preimage_Iic_dist [Fintype X] (f g : X → ℝ) :
    AreSublevelInterleaved (fun t ↦ f ⁻¹' Set.Iic t) (fun t ↦ g ⁻¹' Set.Iic t) (dist f g) :=
  (areSublevelInterleaved_preimage_Iic_iff_dist_le f g (dist f g)).mpr le_rfl

/-- Entry threshold $\max_{x \in S} f(x)$ of a nonempty finite support $S \subseteq X$. -/
@[expose] def supportThreshold (f : X → ℝ) (S : Finset X) (hS : S.Nonempty) : ℝ := S.sup' hS f

/-- Definitional formula for `supportThreshold`. -/
lemma supportThreshold_def (f : X → ℝ) (S : Finset X) (hS : S.Nonempty) :
    supportThreshold f S hS = S.sup' hS f := rfl

/-- Every element of $S$ has value at most `supportThreshold f S hS`. -/
lemma le_supportThreshold (f : X → ℝ) {S : Finset X} (hS : S.Nonempty) {x : X} (hx : x ∈ S) :
    f x ≤ supportThreshold f S hS := Finset.le_sup' f hx

/-- Upper-bound characterization of `supportThreshold f S hS ≤ r`. -/
lemma supportThreshold_le_iff (f : X → ℝ) (S : Finset X) (hS : S.Nonempty) (r : ℝ) :
    supportThreshold f S hS ≤ r ↔ ∀ x ∈ S, f x ≤ r := Finset.sup'_le_iff hS f

/-- On a singleton support `{x}`, `supportThreshold` evaluates to `f x`. -/
@[simp]
lemma supportThreshold_singleton (f : X → ℝ) (x : X) (hS : ({x} : Finset X).Nonempty) :
    supportThreshold f {x} hS = f x := by simp [supportThreshold_def]

/-- Sublevel entry characterization: $(S : \mathrm{Set}\,X) \subseteq \{x \mid f(x) \le r\}$ iff
`supportThreshold f S hS ≤ r`. -/
theorem coe_subset_sublevel_iff_supportThreshold_le (f : X → ℝ) (S : Finset X) (hS : S.Nonempty)
    (r : ℝ) : (S : Set X) ⊆ {x : X | f x ≤ r} ↔ supportThreshold f S hS ≤ r := by
  rw [supportThreshold_le_iff]; exact ⟨fun h x hx ↦ h hx, fun h x hx ↦ h x hx⟩

/-- Finite minimax critical value $\min_{S \in C} \max_{x \in S} f(x)$ of a nonempty finite family
$C$ of nonempty finite supports in $X$. -/
@[expose] def minimaxCriticalValue (f : X → ℝ) (C : Finset {S : Finset X // S.Nonempty})
    (hC : C.Nonempty) : ℝ := C.inf' hC fun S ↦ supportThreshold f S.1 S.2

/-- Definitional formula for `minimaxCriticalValue`. -/
lemma minimaxCriticalValue_def (f : X → ℝ) (C : Finset {S : Finset X // S.Nonempty})
    (hC : C.Nonempty) :
    minimaxCriticalValue f C hC = C.inf' hC fun S ↦ supportThreshold f S.1 S.2 := rfl

/-- Lower-bound characterization of `r ≤ minimaxCriticalValue f C hC`. -/
lemma le_minimaxCriticalValue_iff (f : X → ℝ) (C : Finset {S : Finset X // S.Nonempty})
    (hC : C.Nonempty) (r : ℝ) :
    r ≤ minimaxCriticalValue f C hC ↔ ∀ S ∈ C, r ≤ supportThreshold f S.1 S.2 :=
  Finset.le_inf'_iff hC _

/-- On a singleton family `{S}`, `minimaxCriticalValue` equals `supportThreshold f S.1 S.2`. -/
@[simp]
lemma minimaxCriticalValue_singleton (f : X → ℝ) (S : {S : Finset X // S.Nonempty})
    (hC : ({S} : Finset {S : Finset X // S.Nonempty}).Nonempty) :
    minimaxCriticalValue f {S} hC = supportThreshold f S.1 S.2 := by simp [minimaxCriticalValue_def]

/-- `minimaxCriticalValue` is bounded above by the `supportThreshold` of each member support. -/
lemma minimaxCriticalValue_le_supportThreshold (f : X → ℝ)
    {C : Finset {S : Finset X // S.Nonempty}} (hC : C.Nonempty)
    {S : {S : Finset X // S.Nonempty}} (hS : S ∈ C) :
    minimaxCriticalValue f C hC ≤ supportThreshold f S.1 S.2 :=
  Finset.inf'_le (f := fun T : {S : Finset X // S.Nonempty} ↦ supportThreshold f T.1 T.2) hS

/-- Attainment of `minimaxCriticalValue` on some member support $S \in C$. -/
lemma exists_mem_eq_minimaxCriticalValue (f : X → ℝ) (C : Finset {S : Finset X // S.Nonempty})
    (hC : C.Nonempty) : ∃ S ∈ C, minimaxCriticalValue f C hC = supportThreshold f S.1 S.2 :=
  Finset.exists_mem_eq_inf' hC fun S ↦ supportThreshold f S.1 S.2

/-- A bundled finite minimax cycle-filling pair on $X$, consisting of nonempty finite families of
nonempty finite candidate birth supports and candidate filling supports. -/
@[ext]
structure MinimaxCyclePair (X : Type*) where
  /-- The nonempty finite family of candidate cycle birth supports. -/
  birthSupports : {C : Finset {S : Finset X // S.Nonempty} // C.Nonempty}
  /-- The nonempty finite family of candidate filling supports. -/
  fillingSupports : {C : Finset {S : Finset X // S.Nonempty} // C.Nonempty}

/-- Minimax birth critical value $b(\gamma, f)$ of $\gamma$ under $f : X \to \mathbb{R}$. -/
@[expose] def MinimaxCyclePair.birthValue (γ : MinimaxCyclePair X) (f : X → ℝ) : ℝ :=
  minimaxCriticalValue f γ.birthSupports.1 γ.birthSupports.2

/-- Definitional formula for `MinimaxCyclePair.birthValue`. -/
lemma MinimaxCyclePair.birthValue_def (γ : MinimaxCyclePair X) (f : X → ℝ) :
    γ.birthValue f = minimaxCriticalValue f γ.birthSupports.1 γ.birthSupports.2 := rfl

/-- Evaluation of `birthValue` on `MinimaxCyclePair.mk B D`. -/
@[simp]
lemma MinimaxCyclePair.birthValue_mk
    (B D : {C : Finset {S : Finset X // S.Nonempty} // C.Nonempty}) (f : X → ℝ) :
    (MinimaxCyclePair.mk B D).birthValue f = minimaxCriticalValue f B.1 B.2 := rfl

/-- Lower-bound characterization of `r ≤ γ.birthValue f`. -/
lemma MinimaxCyclePair.le_birthValue_iff (γ : MinimaxCyclePair X) (f : X → ℝ) (r : ℝ) :
    r ≤ γ.birthValue f ↔ ∀ S ∈ γ.birthSupports.1, r ≤ supportThreshold f S.1 S.2 :=
  le_minimaxCriticalValue_iff f γ.birthSupports.1 γ.birthSupports.2 r

/-- Minimax death critical value $d(\gamma, f) = \max(b(\gamma, f), \mu(f, \mathcal{D}_\gamma))$. -/
@[expose] def MinimaxCyclePair.deathValue (γ : MinimaxCyclePair X) (f : X → ℝ) : ℝ :=
  max (γ.birthValue f) (minimaxCriticalValue f γ.fillingSupports.1 γ.fillingSupports.2)

/-- Definitional formula for `MinimaxCyclePair.deathValue`. -/
lemma MinimaxCyclePair.deathValue_def (γ : MinimaxCyclePair X) (f : X → ℝ) :
    γ.deathValue f =
      max (γ.birthValue f) (minimaxCriticalValue f γ.fillingSupports.1 γ.fillingSupports.2) := rfl

/-- Evaluation of `deathValue` on `MinimaxCyclePair.mk B D`. -/
@[simp]
lemma MinimaxCyclePair.deathValue_mk
    (B D : {C : Finset {S : Finset X // S.Nonempty} // C.Nonempty}) (f : X → ℝ) :
    (MinimaxCyclePair.mk B D).deathValue f =
      max (minimaxCriticalValue f B.1 B.2) (minimaxCriticalValue f D.1 D.2) := rfl

/-- Upper-bound characterization of `γ.deathValue f ≤ r`. -/
@[simp]
lemma MinimaxCyclePair.deathValue_le_iff (γ : MinimaxCyclePair X) (f : X → ℝ) (r : ℝ) :
    γ.deathValue f ≤ r ↔
      γ.birthValue f ≤ r ∧ minimaxCriticalValue f γ.fillingSupports.1 γ.fillingSupports.2 ≤ r :=
  max_le_iff

/-- For every `MinimaxCyclePair`, `γ.birthValue f ≤ γ.deathValue f`. -/
lemma MinimaxCyclePair.birthValue_le_deathValue (γ : MinimaxCyclePair X) (f : X → ℝ) :
    γ.birthValue f ≤ γ.deathValue f := le_max_left _ _

/-- Planar persistence point $(b(\gamma, f), d(\gamma, f)) \in \mathbb{R} \times \mathbb{R}$. -/
@[expose] def MinimaxCyclePair.persistencePoint (γ : MinimaxCyclePair X) (f : X → ℝ) : ℝ × ℝ :=
  (γ.birthValue f, γ.deathValue f)

/-- Definitional formula for `MinimaxCyclePair.persistencePoint`. -/
lemma MinimaxCyclePair.persistencePoint_def (γ : MinimaxCyclePair X) (f : X → ℝ) :
    γ.persistencePoint f = (γ.birthValue f, γ.deathValue f) := rfl

/-- First coordinate of `γ.persistencePoint f` is `γ.birthValue f`. -/
@[simp, grind =]
lemma MinimaxCyclePair.persistencePoint_fst (γ : MinimaxCyclePair X) (f : X → ℝ) :
    (γ.persistencePoint f).1 = γ.birthValue f := rfl

/-- Second coordinate of `γ.persistencePoint f` is `γ.deathValue f`. -/
@[simp, grind =]
lemma MinimaxCyclePair.persistencePoint_snd (γ : MinimaxCyclePair X) (f : X → ℝ) :
    (γ.persistencePoint f).2 = γ.deathValue f := rfl

/-- Every `MinimaxCyclePair.persistencePoint` is a birth-death pair. -/
lemma isBirthDeathPair_persistencePoint (γ : MinimaxCyclePair X) (f : X → ℝ) :
    IsBirthDeathPair (γ.persistencePoint f) := γ.birthValue_le_deathValue f

private lemma supportThreshold_le_add_of_forall_abs_sub_le {f g : X → ℝ} {ε : ℝ}
    (S : Finset X) (hS : S.Nonempty) (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    supportThreshold f S hS ≤ supportThreshold g S hS + ε :=
  (supportThreshold_le_iff f S hS _).mpr fun x hx ↦ by
    linarith [(le_abs_self (f x - g x)).trans (hfg x), le_supportThreshold g hS hx]

/-- Pointwise stability of `supportThreshold` under $|f(x) - g(x)| \le \varepsilon$. -/
theorem abs_supportThreshold_sub_le_of_forall_abs_sub_le {f g : X → ℝ} {ε : ℝ}
    (S : Finset X) (hS : S.Nonempty) (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    |supportThreshold f S hS - supportThreshold g S hS| ≤ ε := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [supportThreshold_le_add_of_forall_abs_sub_le S hS hfg], ?_⟩
  linarith [supportThreshold_le_add_of_forall_abs_sub_le S hS
    fun x ↦ abs_sub_comm (f x) (g x) ▸ hfg x]

/-- Supremum-metric stability of `supportThreshold` on a finite domain $X$. -/
theorem abs_supportThreshold_sub_le [Fintype X] (f g : X → ℝ) (S : Finset X) (hS : S.Nonempty) :
    |supportThreshold f S hS - supportThreshold g S hS| ≤ dist f g :=
  abs_supportThreshold_sub_le_of_forall_abs_sub_le S hS fun x ↦
    Real.dist_eq (f x) (g x) ▸ dist_le_pi_dist f g x

private lemma minimaxCriticalValue_le_add_of_forall_abs_sub_le {f g : X → ℝ} {ε : ℝ}
    (C : Finset {S : Finset X // S.Nonempty}) (hC : C.Nonempty) (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    minimaxCriticalValue f C hC ≤ minimaxCriticalValue g C hC + ε := by
  obtain ⟨S, hSC, hSeq⟩ := exists_mem_eq_minimaxCriticalValue g C hC
  linarith [minimaxCriticalValue_le_supportThreshold f hC hSC,
    supportThreshold_le_add_of_forall_abs_sub_le S.1 S.2 hfg]

/-- Pointwise stability of `minimaxCriticalValue` under $|f(x) - g(x)| \le \varepsilon$. -/
theorem abs_minimaxCriticalValue_sub_le_of_forall_abs_sub_le {f g : X → ℝ} {ε : ℝ}
    (C : Finset {S : Finset X // S.Nonempty}) (hC : C.Nonempty) (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    |minimaxCriticalValue f C hC - minimaxCriticalValue g C hC| ≤ ε := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [minimaxCriticalValue_le_add_of_forall_abs_sub_le C hC hfg], ?_⟩
  linarith [minimaxCriticalValue_le_add_of_forall_abs_sub_le C hC
    fun x ↦ abs_sub_comm (f x) (g x) ▸ hfg x]

/-- Supremum-metric stability of `minimaxCriticalValue` on a finite domain $X$. -/
theorem abs_minimaxCriticalValue_sub_le [Fintype X] (f g : X → ℝ)
    (C : Finset {S : Finset X // S.Nonempty}) (hC : C.Nonempty) :
    |minimaxCriticalValue f C hC - minimaxCriticalValue g C hC| ≤ dist f g :=
  abs_minimaxCriticalValue_sub_le_of_forall_abs_sub_le C hC fun x ↦
    Real.dist_eq (f x) (g x) ▸ dist_le_pi_dist f g x

/-- Pointwise stability of `MinimaxCyclePair.birthValue` under $|f(x) - g(x)| \le \varepsilon$. -/
theorem MinimaxCyclePair.abs_birthValue_sub_le_of_forall_abs_sub_le (γ : MinimaxCyclePair X)
    {f g : X → ℝ} {ε : ℝ} (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    |γ.birthValue f - γ.birthValue g| ≤ ε :=
  abs_minimaxCriticalValue_sub_le_of_forall_abs_sub_le γ.birthSupports.1 γ.birthSupports.2 hfg

/-- Supremum-metric stability of `MinimaxCyclePair.birthValue` on a finite domain $X$. -/
theorem MinimaxCyclePair.abs_birthValue_sub_le [Fintype X] (γ : MinimaxCyclePair X) (f g : X → ℝ) :
    |γ.birthValue f - γ.birthValue g| ≤ dist f g :=
  abs_minimaxCriticalValue_sub_le f g γ.birthSupports.1 γ.birthSupports.2

/-- Pointwise stability of `MinimaxCyclePair.deathValue` under $|f(x) - g(x)| \le \varepsilon$. -/
theorem MinimaxCyclePair.abs_deathValue_sub_le_of_forall_abs_sub_le (γ : MinimaxCyclePair X)
    {f g : X → ℝ} {ε : ℝ} (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    |γ.deathValue f - γ.deathValue g| ≤ ε :=
  (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le (γ.abs_birthValue_sub_le_of_forall_abs_sub_le hfg)
      (abs_minimaxCriticalValue_sub_le_of_forall_abs_sub_le
        γ.fillingSupports.1 γ.fillingSupports.2 hfg))

/-- Supremum-metric stability of `MinimaxCyclePair.deathValue` on a finite domain $X$. -/
theorem MinimaxCyclePair.abs_deathValue_sub_le [Fintype X] (γ : MinimaxCyclePair X) (f g : X → ℝ) :
    |γ.deathValue f - γ.deathValue g| ≤ dist f g :=
  γ.abs_deathValue_sub_le_of_forall_abs_sub_le fun x ↦
    Real.dist_eq (f x) (g x) ▸ dist_le_pi_dist f g x

/-- Pointwise planar $L^\infty$ stability of `MinimaxCyclePair.persistencePoint`. -/
theorem MinimaxCyclePair.dist_persistencePoint_le_of_forall_abs_sub_le (γ : MinimaxCyclePair X)
    {f g : X → ℝ} {ε : ℝ} (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    dist (γ.persistencePoint f) (γ.persistencePoint g) ≤ ε := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, persistencePoint_fst, persistencePoint_fst,
    persistencePoint_snd, persistencePoint_snd]
  exact max_le (γ.abs_birthValue_sub_le_of_forall_abs_sub_le hfg)
    (γ.abs_deathValue_sub_le_of_forall_abs_sub_le hfg)

/-- Supremum-metric planar $L^\infty$ stability of `MinimaxCyclePair.persistencePoint`. -/
theorem MinimaxCyclePair.dist_persistencePoint_le [Fintype X] (γ : MinimaxCyclePair X)
    (f g : X → ℝ) : dist (γ.persistencePoint f) (γ.persistencePoint g) ≤ dist f g :=
  γ.dist_persistencePoint_le_of_forall_abs_sub_le fun x ↦
    Real.dist_eq (f x) (g x) ▸ dist_le_pi_dist f g x

/-- On finite domain and index types, `bijectionBottleneckDist` between indexed minimax persistence
diagrams is bounded by `dist f g`. -/
theorem bijectionBottleneckDist_persistencePoint_le [Fintype X] [Fintype ι]
    (Φ : ι → MinimaxCyclePair X) (f g : X → ℝ) :
    bijectionBottleneckDist dist (fun i ↦ (Φ i).persistencePoint f)
      (fun i ↦ (Φ i).persistencePoint g) ≤ dist f g :=
  (bijectionBottleneckDist_le_bijectionMatchingCost dist _ _ (Equiv.refl ι)).trans
    (bijectionMatchingCost_le dist_nonneg fun i ↦ (Φ i).dist_persistencePoint_le f g)

/-- Pointwise fixed-index bottleneck stability of indexed minimax persistence diagrams. -/
theorem isBijectionMatched_persistencePoint_of_forall_abs_sub_le (Φ : ι → MinimaxCyclePair X)
    {f g : X → ℝ} {ε : ℝ} (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    IsBijectionMatched (fun i ↦ (Φ i).persistencePoint f)
      (fun i ↦ (Φ i).persistencePoint g) ε :=
  ⟨Equiv.refl ι, fun i ↦ (Φ i).dist_persistencePoint_le_of_forall_abs_sub_le hfg⟩

/-- Supremum-metric fixed-index bottleneck stability of indexed minimax persistence diagrams. -/
theorem isBijectionMatched_persistencePoint_dist [Fintype X] (Φ : ι → MinimaxCyclePair X)
    (f g : X → ℝ) :
    IsBijectionMatched (fun i ↦ (Φ i).persistencePoint f)
      (fun i ↦ (Φ i).persistencePoint g) (dist f g) :=
  ⟨Equiv.refl ι, fun i ↦ (Φ i).dist_persistencePoint_le f g⟩

/-- Pointwise diagonal-padded bottleneck stability of indexed minimax persistence diagrams. -/
theorem isDiagBottleneckMatched_persistencePoint_of_forall_abs_sub_le (Φ : ι → MinimaxCyclePair X)
    {f g : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    IsDiagBottleneckMatched (fun i ↦ (Φ i).persistencePoint f)
      (fun i ↦ (Φ i).persistencePoint g) ε :=
  (isBijectionMatched_persistencePoint_of_forall_abs_sub_le Φ hfg).isDiagBottleneckMatched hε

/-- Supremum-metric diagonal-padded bottleneck stability of indexed minimax persistence diagrams. -/
theorem isDiagBottleneckMatched_persistencePoint_dist [Fintype X] (Φ : ι → MinimaxCyclePair X)
    (f g : X → ℝ) :
    IsDiagBottleneckMatched (fun i ↦ (Φ i).persistencePoint f)
      (fun i ↦ (Φ i).persistencePoint g) (dist f g) :=
  (isBijectionMatched_persistencePoint_dist Φ f g).isDiagBottleneckMatched dist_nonneg

/-- Pointwise lifespan stability of indexed minimax persistence diagrams within $2\varepsilon$. -/
theorem isLifespanMatched_persistencePoint_of_forall_abs_sub_le (Φ : ι → MinimaxCyclePair X)
    {f g : X → ℝ} {ε : ℝ} (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    IsLifespanMatched (fun i ↦ persistenceLifespan ((Φ i).persistencePoint f))
      (fun i ↦ persistenceLifespan ((Φ i).persistencePoint g)) (2 * ε) :=
  (isBijectionMatched_persistencePoint_of_forall_abs_sub_le Φ hfg).lifespanMatched_two_mul

/-- Supremum-metric lifespan stability of indexed minimax persistence diagrams. -/
theorem isLifespanMatched_persistencePoint_dist [Fintype X] (Φ : ι → MinimaxCyclePair X)
    (f g : X → ℝ) :
    IsLifespanMatched (fun i ↦ persistenceLifespan ((Φ i).persistencePoint f))
      (fun i ↦ persistenceLifespan ((Φ i).persistencePoint g)) (2 * dist f g) :=
  (isBijectionMatched_persistencePoint_dist Φ f g).lifespanMatched_two_mul

/-- Pointwise bottleneck stability of function-reindexed minimax persistence diagrams. -/
theorem isBijectionMatched_reindexed_of_forall_abs_sub_le (Φ : ι → MinimaxCyclePair X)
    (π : (X → ℝ) → Equiv.Perm ι) {f g : X → ℝ} {ε : ℝ} (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    IsBijectionMatched (fun i ↦ (Φ (π f i)).persistencePoint f)
      (fun i ↦ (Φ (π g i)).persistencePoint g) ε :=
  ⟨(π f).trans (π g).symm, fun i ↦ by
    simpa using (Φ (π f i)).dist_persistencePoint_le_of_forall_abs_sub_le hfg⟩

/-- Supremum-metric bottleneck stability of function-reindexed minimax persistence diagrams. -/
theorem isBijectionMatched_reindexed_dist [Fintype X] (Φ : ι → MinimaxCyclePair X)
    (π : (X → ℝ) → Equiv.Perm ι) (f g : X → ℝ) :
    IsBijectionMatched (fun i ↦ (Φ (π f i)).persistencePoint f)
      (fun i ↦ (Φ (π g i)).persistencePoint g) (dist f g) :=
  ⟨(π f).trans (π g).symm, fun i ↦ by simpa using (Φ (π f i)).dist_persistencePoint_le f g⟩

/-- Pointwise diagonal-padded bottleneck stability of reindexed minimax persistence diagrams. -/
theorem isDiagBottleneckMatched_reindexed_of_forall_abs_sub_le (Φ : ι → MinimaxCyclePair X)
    (π : (X → ℝ) → Equiv.Perm ι) {f g : X → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    IsDiagBottleneckMatched (fun i ↦ (Φ (π f i)).persistencePoint f)
      (fun i ↦ (Φ (π g i)).persistencePoint g) ε :=
  (isBijectionMatched_reindexed_of_forall_abs_sub_le Φ π hfg).isDiagBottleneckMatched hε

/-- Supremum-metric diagonal-padded bottleneck stability of reindexed minimax diagrams. -/
theorem isDiagBottleneckMatched_reindexed_dist [Fintype X] (Φ : ι → MinimaxCyclePair X)
    (π : (X → ℝ) → Equiv.Perm ι) (f g : X → ℝ) :
    IsDiagBottleneckMatched (fun i ↦ (Φ (π f i)).persistencePoint f)
      (fun i ↦ (Φ (π g i)).persistencePoint g) (dist f g) :=
  (isBijectionMatched_reindexed_dist Φ π f g).isDiagBottleneckMatched dist_nonneg

/-- Pointwise lifespan stability of reindexed minimax persistence diagrams within $2\varepsilon$. -/
theorem isLifespanMatched_reindexed_of_forall_abs_sub_le (Φ : ι → MinimaxCyclePair X)
    (π : (X → ℝ) → Equiv.Perm ι) {f g : X → ℝ} {ε : ℝ} (hfg : ∀ x : X, |f x - g x| ≤ ε) :
    IsLifespanMatched (fun i ↦ persistenceLifespan ((Φ (π f i)).persistencePoint f))
      (fun i ↦ persistenceLifespan ((Φ (π g i)).persistencePoint g)) (2 * ε) :=
  (isBijectionMatched_reindexed_of_forall_abs_sub_le Φ π hfg).lifespanMatched_two_mul

/-- Supremum-metric lifespan stability of reindexed minimax persistence diagrams. -/
theorem isLifespanMatched_reindexed_dist [Fintype X] (Φ : ι → MinimaxCyclePair X)
    (π : (X → ℝ) → Equiv.Perm ι) (f g : X → ℝ) :
    IsLifespanMatched (fun i ↦ persistenceLifespan ((Φ (π f i)).persistencePoint f))
      (fun i ↦ persistenceLifespan ((Φ (π g i)).persistencePoint g)) (2 * dist f g) :=
  (isBijectionMatched_reindexed_dist Φ π f g).lifespanMatched_two_mul

/-- Nonempty simplex support $\{\{0, 1\}, \{1, 2\}, \{0, 2\}\}$ of the hollow triangle $1$-cycle. -/
@[expose] def triangleBoundarySupport : {S : Finset (Finset (Fin 3)) // S.Nonempty} :=
  ⟨{{0, 1}, {1, 2}, {0, 2}}, by simp⟩

/-- Definitional formula for `triangleBoundarySupport`. -/
lemma triangleBoundarySupport_def :
    triangleBoundarySupport = ⟨{{0, 1}, {1, 2}, {0, 2}}, by simp⟩ := rfl

/-- Underlying finset of `triangleBoundarySupport`. -/
@[simp, grind =]
lemma triangleBoundarySupport_val : triangleBoundarySupport.1 = {{0, 1}, {1, 2}, {0, 2}} := rfl

/-- Nonempty simplex support $\{\{0, 1, 2\}\}$ of the filling $2$-simplex on $\mathrm{Fin}\,3$. -/
@[expose] def triangleFillingSupport : {S : Finset (Finset (Fin 3)) // S.Nonempty} :=
  ⟨{{0, 1, 2}}, by simp⟩

/-- Definitional formula for `triangleFillingSupport`. -/
lemma triangleFillingSupport_def : triangleFillingSupport = ⟨{{0, 1, 2}}, by simp⟩ := rfl

/-- Underlying finset of `triangleFillingSupport`. -/
@[simp, grind =]
lemma triangleFillingSupport_val : triangleFillingSupport.1 = {{0, 1, 2}} := rfl

/-- Simplicial `MinimaxCyclePair` on $\mathrm{Finset}(\mathrm{Fin}\,3)$ encoding the hollow triangle
boundary $1$-cycle $\{\{0, 1\}, \{1, 2\}, \{0, 2\}\}$ and its filling $2$-simplex
$\{\{0, 1, 2\}\}$. -/
@[expose] def triangleMinimaxPair : MinimaxCyclePair (Finset (Fin 3)) where
  birthSupports := ⟨{triangleBoundarySupport}, by simp⟩
  fillingSupports := ⟨{triangleFillingSupport}, by simp⟩

/-- Definitional formula for `triangleMinimaxPair`. -/
lemma triangleMinimaxPair_def :
    triangleMinimaxPair =
      ⟨⟨{triangleBoundarySupport}, by simp⟩, ⟨{triangleFillingSupport}, by simp⟩⟩ := rfl

/-- Candidate birth supports of `triangleMinimaxPair`. -/
@[simp, grind =]
lemma triangleMinimaxPair_birthSupports :
    triangleMinimaxPair.birthSupports = ⟨{triangleBoundarySupport}, by simp⟩ := rfl

/-- Candidate filling supports of `triangleMinimaxPair`. -/
@[simp, grind =]
lemma triangleMinimaxPair_fillingSupports :
    triangleMinimaxPair.fillingSupports = ⟨{triangleFillingSupport}, by simp⟩ := rfl

/-- Under simplex cardinality $\sigma \mapsto |\sigma|$ on $\mathrm{Fin}\,3$, `triangleMinimaxPair`
has birth critical value $2$. -/
theorem birthValue_triangleMinimaxPair_card :
    triangleMinimaxPair.birthValue (fun σ : Finset (Fin 3) ↦ (σ.card : ℝ)) = 2 := by
  have hc : ∀ σ ∈ triangleBoundarySupport.1, σ.card = 2 := by decide
  rw [MinimaxCyclePair.birthValue_def, triangleMinimaxPair_birthSupports,
    minimaxCriticalValue_singleton]
  refine le_antisymm
    ((supportThreshold_le_iff _ _ _ _).mpr fun σ hσ ↦ by exact_mod_cast (hc σ hσ).le) ?_
  simpa [hc {0, 1} (by simp)] using
    le_supportThreshold (fun σ : Finset (Fin 3) ↦ (σ.card : ℝ)) triangleBoundarySupport.2
      (x := {0, 1}) (by simp)

/-- Under simplex cardinality $\sigma \mapsto |\sigma|$ on $\mathrm{Fin}\,3$, `triangleMinimaxPair`
has death critical value $3$. -/
theorem deathValue_triangleMinimaxPair_card :
    triangleMinimaxPair.deathValue (fun σ : Finset (Fin 3) ↦ (σ.card : ℝ)) = 3 := by
  have hc012 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [MinimaxCyclePair.deathValue_def, birthValue_triangleMinimaxPair_card,
    triangleMinimaxPair_fillingSupports, minimaxCriticalValue_singleton]
  have hfill : supportThreshold (fun σ : Finset (Fin 3) ↦ (σ.card : ℝ))
      triangleFillingSupport.1 triangleFillingSupport.2 = 3 := by simp [hc012]
  rw [hfill]
  norm_num

/-- Under simplex cardinality $\sigma \mapsto |\sigma|$ on $\mathrm{Fin}\,3$, `triangleMinimaxPair`
has strictly positive lifespan ($2 < 3$). -/
theorem birthValue_triangleMinimaxPair_lt_deathValue :
    triangleMinimaxPair.birthValue (fun σ : Finset (Fin 3) ↦ (σ.card : ℝ)) <
      triangleMinimaxPair.deathValue (fun σ : Finset (Fin 3) ↦ (σ.card : ℝ)) := by
  linarith [birthValue_triangleMinimaxPair_card, deathValue_triangleMinimaxPair_card]

end MinimaxStability

example : AreSublevelInterleaved
    (fun t ↦ (![(0 : ℝ), 2] : Fin 2 → ℝ) ⁻¹' Set.Iic t)
    (fun t ↦ (![(1 : ℝ), 3] : Fin 2 → ℝ) ⁻¹' Set.Iic t) 1 :=
  (areSublevelInterleaved_preimage_Iic_iff _ _ 1).mpr
    ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩

example : ¬ AreSublevelInterleaved
    (fun t ↦ (![(0 : ℝ), 2] : Fin 2 → ℝ) ⁻¹' Set.Iic t)
    (fun t ↦ (![(1 : ℝ), 3] : Fin 2 → ℝ) ⁻¹' Set.Iic t) 0 := by
  rw [areSublevelInterleaved_preimage_Iic_iff]; rintro ⟨_, h⟩; have h0 := h 0; norm_num at h0

end AlgebraicTopology
