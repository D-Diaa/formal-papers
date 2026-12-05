module

public import PaperLib.Geometry.Metric.MorseStability
public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import PaperLib.Topology.MetricSpace.GromovBoundary.QuasiGeodesicRay
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Analysis.Normed.Lp.ProdLp

import PaperLib.Geometry.Metric.HopfRinow

/-!
# Integral Quasi-Geodesics, Sequence-vs-Ray Extraction, and Existence of Geodesic Rays

This module develops discrete integral $(q, Q)$-quasi-geodesic segments and rays indexed on
$\{1, \dots, n\}$ and $\{1, 2, \dots\}$ in arbitrary pseudometric spaces, together with
quasi-geodesic fans, threads, cones, boundedly approaching sequences, products, quasi-isometry
invariance, the Sequence-vs-Ray extraction lemmas, and the existence of isometric geodesic rays
on proper geodesic spaces.

## Main declarations

- `Metric.IsIntegralQuasiGeodesicOn`, `Metric.IsIntegralQuasiGeodesicSeg`,
  `Metric.IsIntegralQuasiGeodesicRay`, `Metric.IsIntegrallyQuasiGeodesicWith`,
  `Metric.IsIntegrallyQuasiGeodesic`: integral $(q, Q)$-quasi-geodesic predicates, basic
  monotonicity and step bounds, bridge
  `Metric.isIntegralQuasiGeodesicSeg_iff_isDiscreteQuasiGeodesic_shift`, geodesic discretization
  `Metric.isGeodesicSpace_isIntegrallyQuasiGeodesicWith_one_one`, and quasi-isometry invariance
  `Metric.isIntegrallyQuasiGeodesic_iff_of_isQuasiIsometric`.
- `Metric.qgFan`, `Metric.qgThread`, `Metric.qgCone`: fans, $m$-threads, and $m$-cones of
  integral quasi-geodesic segments based at a point $x_0$.
- `Metric.BoundedlyApproachesWith`, `Metric.BoundedlyApproaches`,
  `Metric.BoundedlyApproachesWith.isIntegralQuasiGeodesicRay`: boundedly approaching sequences of
  $(k, k)$-segments converge to a $(k, k + 2C)$-integral quasi-geodesic ray.
- `Metric.IsIntegrallyQuasiGeodesicWith.withLp_one_prod`,
  `Metric.IsIntegrallyQuasiGeodesic.withLp_one_prod`,
  `Metric.IsIntegrallyQuasiGeodesicWith.withLp_two_prod`,
  `Metric.IsIntegrallyQuasiGeodesic.withLp_two_prod`,
  `Metric.IsIntegrallyQuasiGeodesic.withLp_prod`: closure under $L^1$, $L^2$, and general $L^p$
  products of pseudometric spaces.
- `Metric.sequenceVsRayLemma`, `Metric.sequenceVsRayLemma_eq`,
  `Metric.sequenceVsRayLemma_discrete_proper`: diagonal extraction of a limiting integral
  quasi-geodesic ray and thread-aligned segments in the $(k, k + 2M + 1/k)$, $(k, k + 2M)$, and
  discrete proper $(k, k)$ settings.
- `Metric.exists_isGeodesicRay_boundedlyApproached`,
  `Metric.exists_isGeodesicRay_of_tendsto_dist`,
  `Metric.exists_isGeodesicRay_of_not_boundedSpace`,
  `Metric.exists_isGeodesicRay_of_isLengthSpace`: Arzelà–Ascoli extraction of an isometric
  geodesic ray boundedly approached (with $C = 1$) by integral $(1, 1)$-quasi-geodesic segments.
-/

public section

open Filter Set TauCeti
open scoped ENNReal Topology

namespace Metric

/-! ### Private Arithmetic, Discretization, and Diagonalization Helpers -/

section Helpers

private lemma dist_bounds_of_approx {X : Type*} [PseudoMetricSpace X]
    {a a' b b' : X} {q Q C d : ℝ}
    (ha : dist a a' ≤ C) (hb : dist b b' ≤ C)
    (hlo : q⁻¹ * d - Q ≤ dist a' b') (hhi : dist a' b' ≤ q * d + Q) :
    q⁻¹ * d - (Q + 2 * C) ≤ dist a b ∧ dist a b ≤ q * d + (Q + 2 * C) := by
  have h1 := dist_triangle4 a a' b' b
  have h2 := dist_triangle4 a' a b b'
  rw [dist_comm a' a] at h2; rw [dist_comm b' b] at h1
  exact ⟨by linarith, by linarith⟩

private lemma abs_cast_sub_eq {a b : ℕ} (hab : a ≤ b) :
    |(a : ℝ) - (b : ℝ)| = (b : ℝ) - (a : ℝ) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]

private lemma exists_mem_infinite_fiber {α β : Type*} {A : Set α} (hA : A.Infinite)
    (𝒰 : Finset (Set β)) (f : α → β) (hcov : ∀ a ∈ A, ∃ U ∈ 𝒰, f a ∈ U) :
    ∃ U ∈ 𝒰, {a ∈ A | f a ∈ U}.Infinite := by
  by_contra! hfin
  have hsub : A ⊆ ⋃ U ∈ 𝒰, {a ∈ A | f a ∈ U} := fun a ha ↦ by
    obtain ⟨U, hU, hfa⟩ := hcov a ha; exact mem_iUnion₂.2 ⟨U, hU, ha, hfa⟩
  exact hA ((𝒰.finite_toSet.biUnion fun U hU ↦ hfin U hU).subset hsub)

private lemma exists_eq_infinite_fiber {α β : Type*} {A : Set α} (hA : A.Infinite)
    {F : Set β} (hF : F.Finite) (f : α → β) (hcov : ∀ a ∈ A, f a ∈ F) :
    ∃ b ∈ F, {a ∈ A | f a = b}.Infinite := by
  by_contra! hfin
  have hsub : A ⊆ ⋃ b ∈ F, {a ∈ A | f a = b} := fun a ha ↦
    mem_iUnion₂.2 ⟨f a, hcov a ha, ha, rfl⟩
  exact hA ((hF.biUnion fun b hb ↦ hfin b hb).subset hsub)

private lemma infinite_inter_len_ge {A : Set ℕ} (hA : A.Infinite)
    {len : ℕ → ℕ} (hlen : Tendsto len atTop atTop) (m : ℕ) :
    {n ∈ A | m ≤ len n}.Infinite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlen.eventually_ge_atTop m)
  exact (hA.sdiff (Set.finite_lt_nat N)).mono fun n hn ↦ by
    rw [Set.mem_sdiff] at hn; exact ⟨hn.1, hN n (not_lt.mp hn.2)⟩

private lemma exists_strictMono_le_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, (n : ℝ) ≤ f (φ n) := by
  classical
  let h := fun n : ℕ ↦ tendsto_atTop_atTop.1 hf (n : ℝ)
  let rec' : ℕ → ℕ := Nat.rec (Classical.choose (h 0))
    (fun n acc ↦ max (acc + 1) (Classical.choose (h (n + 1))))
  refine ⟨rec', strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · dsimp only [rec']; omega
  · cases n with
    | zero => exact Classical.choose_spec (h 0) _ le_rfl
    | succ n => exact Classical.choose_spec (h (n + 1)) _ (le_max_right _ _)

private lemma exists_diag_subseq_of_pred (P : ℕ → Set ℕ → Prop)
    (hstep : ∀ m : ℕ, 1 ≤ m → ∀ A : Set ℕ, A.Infinite →
      ∃ B : Set ℕ, B.Infinite ∧ B ⊆ A ∧ P m B) :
    ∃ (S : ℕ → Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ m ≥ 1, P m (S m)) ∧ (∀ m n : ℕ, 1 ≤ m → m ≤ n + 1 → φ n ∈ S m) := by
  classical
  let state : ℕ → {A : Set ℕ // A.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun m prev ↦
      ⟨Classical.choose (hstep (m + 1) (by omega) prev.1 prev.2),
        (Classical.choose_spec (hstep (m + 1) (by omega) prev.1 prev.2)).1⟩
  let S : ℕ → Set ℕ := fun m ↦ (state m).1
  have hS_anti : ∀ m, S (m + 1) ⊆ S m := fun m ↦
    (Classical.choose_spec (hstep (m + 1) (by omega) (state m).1 (state m).2)).2.1
  let stepNat : ℕ → ℕ → ℕ := fun m k ↦
    Classical.choose (((state (m + 1)).2).sdiff (Set.finite_le_nat k)).nonempty
  have hstep_mem : ∀ m k, stepNat m k ∈ S (m + 1) ∧ k < stepNat m k := fun m k ↦
    let hs := Classical.choose_spec (((state (m + 1)).2).sdiff (Set.finite_le_nat k)).nonempty
    ⟨hs.1, not_le.mp hs.2⟩
  let φ : ℕ → ℕ :=
    Nat.rec (Classical.choose (state 1).2.nonempty) (fun n acc ↦ stepNat (n + 1) acc)
  have hS_sub : ∀ {a b : ℕ}, a ≤ b → S b ⊆ S a := fun {a b} hab ↦ by
    induction hab with
    | refl => exact Subset.rfl
    | @step b _ ih => exact (hS_anti b).trans ih
  refine ⟨S, φ, strictMono_nat_of_lt_succ fun n ↦ (hstep_mem (n + 1) (φ n)).2, fun m hm ↦ ?_,
    fun m n _ hmn ↦ hS_sub hmn ?_⟩
  · cases m with
    | zero => omega
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (by omega) (state m).1 (state m).2)).2.2
  · cases n with
    | zero => exact Classical.choose_spec (state 1).2.nonempty
    | succ n => exact (hstep_mem (n + 1) (φ n)).1

private noncomputable def geodesicDiscretize {X : Type*} [PseudoMetricSpace X]
    (σ : ℝ → X) (x y : X) (i : ℕ) : X :=
  if dist x y = 0 then (if i ≤ 1 then x else y)
  else if i ≤ ⌊dist x y⌋₊ + 1 then σ (((i : ℝ) - 1) / dist x y) else y

end Helpers

/-! ### Integral Quasi-Geodesics on Subsets, Segments, Rays, and Spaces -/

section IntegralQuasiGeodesics

variable {X : Type*} [PseudoMetricSpace X]

/-- A map $g : \mathbb{N} \to X$ is an *integral $(q, Q)$-quasi-geodesic on $D \subseteq
\mathbb{N}$* if $1 \le q$, $0 \le Q$, and
$q^{-1}|i - j| - Q \le \mathrm{dist}(g(i), g(j)) \le q|i - j| + Q$ for all $i, j \in D$. -/
def IsIntegralQuasiGeodesicOn (q Q : ℝ) (D : Set ℕ) (g : ℕ → X) : Prop :=
  1 ≤ q ∧ 0 ≤ Q ∧ ∀ i ∈ D, ∀ j ∈ D,
    q⁻¹ * |(i : ℝ) - (j : ℝ)| - Q ≤ dist (g i) (g j) ∧
      dist (g i) (g j) ≤ q * |(i : ℝ) - (j : ℝ)| + Q

theorem isIntegralQuasiGeodesicOn_def (q Q : ℝ) (D : Set ℕ) (g : ℕ → X) :
    IsIntegralQuasiGeodesicOn q Q D g = (1 ≤ q ∧ 0 ≤ Q ∧ ∀ i ∈ D, ∀ j ∈ D,
      q⁻¹ * |(i : ℝ) - (j : ℝ)| - Q ≤ dist (g i) (g j) ∧
        dist (g i) (g j) ≤ q * |(i : ℝ) - (j : ℝ)| + Q) := by rfl

@[simp, grind =] theorem isIntegralQuasiGeodesicOn_iff {q Q : ℝ} {D : Set ℕ} {g : ℕ → X} :
    IsIntegralQuasiGeodesicOn q Q D g ↔ 1 ≤ q ∧ 0 ≤ Q ∧ ∀ i ∈ D, ∀ j ∈ D,
      q⁻¹ * |(i : ℝ) - (j : ℝ)| - Q ≤ dist (g i) (g j) ∧
        dist (g i) (g j) ≤ q * |(i : ℝ) - (j : ℝ)| + Q := Iff.rfl

/-- A map $g : \mathbb{N} \to X$ is an *integral $(q, Q)$-quasi-geodesic segment of length $n$*
if $n \ge 1$ and $g$ is an integral $(q, Q)$-quasi-geodesic on $\{1, \dots, n\}$. -/
def IsIntegralQuasiGeodesicSeg (q Q : ℝ) (n : ℕ) (g : ℕ → X) : Prop :=
  1 ≤ n ∧ IsIntegralQuasiGeodesicOn q Q (Icc 1 n) g

theorem isIntegralQuasiGeodesicSeg_def (q Q : ℝ) (n : ℕ) (g : ℕ → X) :
    IsIntegralQuasiGeodesicSeg q Q n g = (1 ≤ n ∧ IsIntegralQuasiGeodesicOn q Q (Icc 1 n) g) := by
  rfl

@[simp, grind =] theorem isIntegralQuasiGeodesicSeg_iff {q Q : ℝ} {n : ℕ} {g : ℕ → X} :
    IsIntegralQuasiGeodesicSeg q Q n g ↔
      1 ≤ n ∧ IsIntegralQuasiGeodesicOn q Q (Icc 1 n) g := Iff.rfl

/-- A map $g : \mathbb{N} \to X$ is an *integral $(q, Q)$-quasi-geodesic ray* if it is an
integral $(q, Q)$-quasi-geodesic on $\{1, 2, \dots\}$. -/
def IsIntegralQuasiGeodesicRay (q Q : ℝ) (g : ℕ → X) : Prop :=
  IsIntegralQuasiGeodesicOn q Q (Ici 1) g

theorem isIntegralQuasiGeodesicRay_def (q Q : ℝ) (g : ℕ → X) :
    IsIntegralQuasiGeodesicRay q Q g = IsIntegralQuasiGeodesicOn q Q (Ici 1) g := by rfl

@[simp, grind =] theorem isIntegralQuasiGeodesicRay_iff {q Q : ℝ} {g : ℕ → X} :
    IsIntegralQuasiGeodesicRay q Q g ↔ IsIntegralQuasiGeodesicOn q Q (Ici 1) g := Iff.rfl

variable {q Q : ℝ} {D : Set ℕ} {g : ℕ → X}

theorem IsIntegralQuasiGeodesicOn.one_le (h : IsIntegralQuasiGeodesicOn q Q D g) : 1 ≤ q := h.1

theorem IsIntegralQuasiGeodesicOn.pos (h : IsIntegralQuasiGeodesicOn q Q D g) : 0 < q :=
  zero_lt_one.trans_le h.1

theorem IsIntegralQuasiGeodesicOn.nonneg (h : IsIntegralQuasiGeodesicOn q Q D g) : 0 ≤ Q := h.2.1

theorem IsIntegralQuasiGeodesicOn.le_dist (h : IsIntegralQuasiGeodesicOn q Q D g) {i j : ℕ}
    (hi : i ∈ D) (hj : j ∈ D) : q⁻¹ * |(i : ℝ) - (j : ℝ)| - Q ≤ dist (g i) (g j) :=
  (h.2.2 i hi j hj).1

theorem IsIntegralQuasiGeodesicOn.dist_le (h : IsIntegralQuasiGeodesicOn q Q D g) {i j : ℕ}
    (hi : i ∈ D) (hj : j ∈ D) : dist (g i) (g j) ≤ q * |(i : ℝ) - (j : ℝ)| + Q :=
  (h.2.2 i hi j hj).2

/-- Consecutive-step bound $\mathrm{dist}(g(i), g(i + 1)) \le q + Q$. -/
theorem IsIntegralQuasiGeodesicOn.dist_step_le (h : IsIntegralQuasiGeodesicOn q Q D g) {i : ℕ}
    (hi : i ∈ D) (hi1 : i + 1 ∈ D) : dist (g i) (g (i + 1)) ≤ q + Q := by
  have h1 := h.dist_le hi hi1
  have habs : |(i : ℝ) - ((i + 1 : ℕ) : ℝ)| = 1 := by
    push_cast; rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
  rwa [habs, mul_one] at h1

/-- Monotonicity of `Metric.IsIntegralQuasiGeodesicOn` in both constants $q$ and $Q$. -/
theorem IsIntegralQuasiGeodesicOn.mono {q' Q' : ℝ} (h : IsIntegralQuasiGeodesicOn q Q D g)
    (hq : q ≤ q') (hQ : Q ≤ Q') : IsIntegralQuasiGeodesicOn q' Q' D g := by
  refine ⟨h.1.trans hq, h.2.1.trans hQ, fun i hi j hj ↦ ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right (inv_anti₀ h.pos hq) (abs_nonneg ((i : ℝ) - (j : ℝ)))
    linarith [h.le_dist hi hj]
  · linarith [h.dist_le hi hj, mul_le_mul_of_nonneg_right hq (abs_nonneg ((i : ℝ) - (j : ℝ)))]

/-- Domain antitonicity of `Metric.IsIntegralQuasiGeodesicOn`. -/
theorem IsIntegralQuasiGeodesicOn.mono_domain {D' : Set ℕ} (h : IsIntegralQuasiGeodesicOn q Q D g)
    (hD : D' ⊆ D) : IsIntegralQuasiGeodesicOn q Q D' g :=
  ⟨h.1, h.2.1, fun _ hi _ hj ↦ h.2.2 _ (hD hi) _ (hD hj)⟩

/-- Pushforward of an integral $(q, Q)$-quasi-geodesic along an $(L, C)$-quasi-isometric
embedding. -/
theorem IsIntegralQuasiGeodesicOn.comp_isQuasiIsometricEmbedding {Y : Type*}
    [PseudoMetricSpace Y] {L C : ℝ} {f : X → Y} (hg : IsIntegralQuasiGeodesicOn q Q D g)
    (hf : IsQuasiIsometricEmbedding L C f) :
    IsIntegralQuasiGeodesicOn (L * q) (L * Q + C) D (f ∘ g) := by
  have hLpos := hf.pos
  have hinv_le : L⁻¹ ≤ L := (inv_le_one_of_one_le₀ hf.one_le).trans hf.one_le
  refine ⟨one_le_mul_of_one_le_of_one_le hf.one_le hg.one_le,
    add_nonneg (mul_nonneg hLpos.le hg.nonneg) hf.nonneg, fun i hi j hj ↦ ⟨?_, ?_⟩⟩
  · have h1 := hf.le_dist (g i) (g j)
    have h2 := mul_le_mul_of_nonneg_left (hg.le_dist hi hj) (inv_nonneg.mpr hLpos.le)
    have hQ : L⁻¹ * Q ≤ L * Q := mul_le_mul_of_nonneg_right hinv_le hg.nonneg
    have hinv : (L * q)⁻¹ * |(i : ℝ) - (j : ℝ)| = L⁻¹ * (q⁻¹ * |(i : ℝ) - (j : ℝ)|) := by
      rw [mul_inv_rev, mul_left_comm, mul_assoc]
    simp only [Function.comp_apply]; linarith
  · have h1 := hf.dist_le (g i) (g j)
    have h2 := mul_le_mul_of_nonneg_left (hg.dist_le hi hj) hLpos.le
    simp only [Function.comp_apply]; linarith

variable {n : ℕ}

theorem IsIntegralQuasiGeodesicSeg.one_le_len (h : IsIntegralQuasiGeodesicSeg q Q n g) : 1 ≤ n :=
  h.1

theorem IsIntegralQuasiGeodesicSeg.isIntegralQuasiGeodesicOn
    (h : IsIntegralQuasiGeodesicSeg q Q n g) : IsIntegralQuasiGeodesicOn q Q (Icc 1 n) g := h.2

theorem IsIntegralQuasiGeodesicSeg.one_le (h : IsIntegralQuasiGeodesicSeg q Q n g) : 1 ≤ q :=
  h.2.one_le

theorem IsIntegralQuasiGeodesicSeg.pos (h : IsIntegralQuasiGeodesicSeg q Q n g) : 0 < q := h.2.pos

theorem IsIntegralQuasiGeodesicSeg.nonneg (h : IsIntegralQuasiGeodesicSeg q Q n g) : 0 ≤ Q :=
  h.2.nonneg

theorem IsIntegralQuasiGeodesicSeg.le_dist (h : IsIntegralQuasiGeodesicSeg q Q n g) {i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    q⁻¹ * |(i : ℝ) - (j : ℝ)| - Q ≤ dist (g i) (g j) := h.2.le_dist ⟨hi1, hin⟩ ⟨hj1, hjn⟩

theorem IsIntegralQuasiGeodesicSeg.dist_le (h : IsIntegralQuasiGeodesicSeg q Q n g) {i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    dist (g i) (g j) ≤ q * |(i : ℝ) - (j : ℝ)| + Q := h.2.dist_le ⟨hi1, hin⟩ ⟨hj1, hjn⟩

theorem IsIntegralQuasiGeodesicSeg.dist_step_le (h : IsIntegralQuasiGeodesicSeg q Q n g) {i : ℕ}
    (hi1 : 1 ≤ i) (hin : i < n) : dist (g i) (g (i + 1)) ≤ q + Q :=
  h.2.dist_step_le ⟨hi1, hin.le⟩ ⟨by omega, hin⟩

/-- Monotonicity of `Metric.IsIntegralQuasiGeodesicSeg` in both $q$ and $Q$. -/
theorem IsIntegralQuasiGeodesicSeg.mono {q' Q' : ℝ} (h : IsIntegralQuasiGeodesicSeg q Q n g)
    (hq : q ≤ q') (hQ : Q ≤ Q') : IsIntegralQuasiGeodesicSeg q' Q' n g := ⟨h.1, h.2.mono hq hQ⟩

/-- Restricting an integral quasi-geodesic segment of length $n$ to length $m \in [1, n]$. -/
theorem IsIntegralQuasiGeodesicSeg.of_le (h : IsIntegralQuasiGeodesicSeg q Q n g) {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) : IsIntegralQuasiGeodesicSeg q Q m g :=
  ⟨hm1, h.2.mono_domain (Icc_subset_Icc_right hmn)⟩

/-- Exact equivalence between `Metric.IsIntegralQuasiGeodesicSeg` on $\{1, \dots, n\}$ and the
shifted `Metric.IsDiscreteQuasiGeodesic` on $\{0, \dots, n - 1\}$. -/
theorem isIntegralQuasiGeodesicSeg_iff_isDiscreteQuasiGeodesic_shift :
    IsIntegralQuasiGeodesicSeg q Q n g ↔
      1 ≤ n ∧ IsDiscreteQuasiGeodesic q Q (n - 1) (fun i ↦ g (i + 1)) := by
  rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff, isDiscreteQuasiGeodesic_iff]
  constructor
  · rintro ⟨hn, hq, hQ, hdist⟩; refine ⟨hn, hq, hQ, fun i hi j hj ↦ ?_⟩
    have hsub := hdist (i + 1) ⟨by omega, by omega⟩ (j + 1) ⟨by omega, by omega⟩
    have heq : |((i + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)| = |(i : ℝ) - (j : ℝ)| := by
      push_cast; ring_nf
    rwa [heq] at hsub
  · rintro ⟨hn, hq, hQ, hdist⟩; refine ⟨hn, hq, hQ, fun i hi j hj ↦ ?_⟩
    have hi1 := hi.1; have hin := hi.2; have hj1 := hj.1; have hjn := hj.2
    have hsub := hdist (i - 1) (by omega) (j - 1) (by omega)
    have hi_eq : i - 1 + 1 = i := by omega
    have hj_eq : j - 1 + 1 = j := by omega
    have heq : |((i - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ)| = |(i : ℝ) - (j : ℝ)| := by
      rw [← hi_eq, ← hj_eq]; push_cast; ring_nf
    rwa [hi_eq, hj_eq, heq] at hsub

/-- Shifting an integral $(q, Q)$-quasi-geodesic segment down by $1$ produces a discrete
$(q, Q)$-quasi-geodesic on $\{0, \dots, n - 1\}$. -/
theorem IsIntegralQuasiGeodesicSeg.isDiscreteQuasiGeodesic_shift
    (h : IsIntegralQuasiGeodesicSeg q Q n g) :
    IsDiscreteQuasiGeodesic q Q (n - 1) (fun i ↦ g (i + 1)) :=
  (isIntegralQuasiGeodesicSeg_iff_isDiscreteQuasiGeodesic_shift.mp h).2

/-- Shifting a discrete $(q, Q)$-quasi-geodesic on $\{0, \dots, N\}$ up by $1$ produces an
integral $(q, Q)$-quasi-geodesic segment of length $N + 1$. -/
theorem IsDiscreteQuasiGeodesic.isIntegralQuasiGeodesicSeg_shift {N : ℕ} {f : ℕ → X}
    (h : IsDiscreteQuasiGeodesic q Q N f) :
    IsIntegralQuasiGeodesicSeg q Q (N + 1) (fun i ↦ f (i - 1)) :=
  isIntegralQuasiGeodesicSeg_iff_isDiscreteQuasiGeodesic_shift.mpr ⟨by omega, by simpa using h⟩

/-- Pushforward of an integral quasi-geodesic segment along an $(L, C)$-quasi-isometric
embedding. -/
theorem IsIntegralQuasiGeodesicSeg.comp_isQuasiIsometricEmbedding {Y : Type*}
    [PseudoMetricSpace Y] {L C : ℝ} {f : X → Y} (hg : IsIntegralQuasiGeodesicSeg q Q n g)
    (hf : IsQuasiIsometricEmbedding L C f) :
    IsIntegralQuasiGeodesicSeg (L * q) (L * Q + C) n (f ∘ g) :=
  ⟨hg.1, hg.2.comp_isQuasiIsometricEmbedding hf⟩

theorem IsIntegralQuasiGeodesicRay.isIntegralQuasiGeodesicOn
    (h : IsIntegralQuasiGeodesicRay q Q g) : IsIntegralQuasiGeodesicOn q Q (Ici 1) g := h

theorem IsIntegralQuasiGeodesicRay.one_le (h : IsIntegralQuasiGeodesicRay q Q g) : 1 ≤ q := h.1

theorem IsIntegralQuasiGeodesicRay.pos (h : IsIntegralQuasiGeodesicRay q Q g) : 0 < q :=
  h.isIntegralQuasiGeodesicOn.pos

theorem IsIntegralQuasiGeodesicRay.nonneg (h : IsIntegralQuasiGeodesicRay q Q g) : 0 ≤ Q := h.2.1

theorem IsIntegralQuasiGeodesicRay.le_dist (h : IsIntegralQuasiGeodesicRay q Q g) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) : q⁻¹ * |(i : ℝ) - (j : ℝ)| - Q ≤ dist (g i) (g j) :=
  h.isIntegralQuasiGeodesicOn.le_dist hi hj

theorem IsIntegralQuasiGeodesicRay.dist_le (h : IsIntegralQuasiGeodesicRay q Q g) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) : dist (g i) (g j) ≤ q * |(i : ℝ) - (j : ℝ)| + Q :=
  h.isIntegralQuasiGeodesicOn.dist_le hi hj

theorem IsIntegralQuasiGeodesicRay.dist_step_le (h : IsIntegralQuasiGeodesicRay q Q g) {i : ℕ}
    (hi : 1 ≤ i) : dist (g i) (g (i + 1)) ≤ q + Q :=
  h.isIntegralQuasiGeodesicOn.dist_step_le hi (by omega : 1 ≤ i + 1)

/-- Monotonicity of `Metric.IsIntegralQuasiGeodesicRay` in both $q$ and $Q$. -/
theorem IsIntegralQuasiGeodesicRay.mono {q' Q' : ℝ} (h : IsIntegralQuasiGeodesicRay q Q g)
    (hq : q ≤ q') (hQ : Q ≤ Q') : IsIntegralQuasiGeodesicRay q' Q' g :=
  h.isIntegralQuasiGeodesicOn.mono hq hQ

/-- Restricting an integral quasi-geodesic ray to `[1, n]` gives a segment of length $n$. -/
theorem IsIntegralQuasiGeodesicRay.isIntegralQuasiGeodesicSeg
    (h : IsIntegralQuasiGeodesicRay q Q g) {n : ℕ} (hn : 1 ≤ n) :
    IsIntegralQuasiGeodesicSeg q Q n g :=
  ⟨hn, h.isIntegralQuasiGeodesicOn.mono_domain (fun _ hx ↦ hx.1)⟩

/-- Shifting an integral $(q, Q)$-quasi-geodesic ray forward by $m$ yields an integral
$(q, Q)$-quasi-geodesic ray. -/
theorem IsIntegralQuasiGeodesicRay.shift (h : IsIntegralQuasiGeodesicRay q Q g) (m : ℕ) :
    IsIntegralQuasiGeodesicRay q Q (fun i ↦ g (i + m)) := by
  refine ⟨h.one_le, h.nonneg, fun i hi j hj ↦ ?_⟩
  have hsub := h.isIntegralQuasiGeodesicOn.2.2 (i + m) (Nat.le_add_right_of_le hi)
    (j + m) (Nat.le_add_right_of_le hj)
  have heq : |((i + m : ℕ) : ℝ) - ((j + m : ℕ) : ℝ)| = |(i : ℝ) - (j : ℝ)| := by
    push_cast; ring_nf
  rwa [heq] at hsub

/-- Every integral quasi-geodesic ray diverges to infinity from any basepoint $x_0 \in X$. -/
theorem IsIntegralQuasiGeodesicRay.tendsto_dist_atTop (h : IsIntegralQuasiGeodesicRay q Q g)
    (x₀ : X) : Tendsto (fun n ↦ dist x₀ (g n)) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun B ↦ ?_
  have hqinv : 0 < q⁻¹ := inv_pos.mpr h.pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + Q + dist x₀ (g 1)) * q + 1)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hlow := h.le_dist hn1 le_rfl
  rw [abs_sub_comm, abs_cast_sub_eq hn1, Nat.cast_one] at hlow
  have htri := dist_triangle (g n) x₀ (g 1); rw [dist_comm (g n) x₀] at htri
  have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left N 1).trans hn)
  have hmul := mul_lt_mul_of_pos_left (show (B + Q + dist x₀ (g 1)) * q < (n : ℝ) - 1 by
    linarith) hqinv
  rw [mul_comm (B + Q + dist x₀ (g 1)) q, ← mul_assoc, inv_mul_cancel₀ h.pos.ne', one_mul] at hmul
  linarith

/-- Pushforward of an integral quasi-geodesic ray along an $(L, C)$-quasi-isometric
embedding. -/
theorem IsIntegralQuasiGeodesicRay.comp_isQuasiIsometricEmbedding {Y : Type*}
    [PseudoMetricSpace Y] {L C : ℝ} {f : X → Y} (hg : IsIntegralQuasiGeodesicRay q Q g)
    (hf : IsQuasiIsometricEmbedding L C f) :
    IsIntegralQuasiGeodesicRay (L * q) (L * Q + C) (f ∘ g) :=
  hg.isIntegralQuasiGeodesicOn.comp_isQuasiIsometricEmbedding hf

/-- Restricting an isometric geodesic ray $\gamma : \mathbb{R} \to X$ to $i \mapsto \gamma(i - 1)$
yields a $(1, 0)$-integral quasi-geodesic ray. -/
theorem IsGeodesicRay.isIntegralQuasiGeodesicRay {γ : ℝ → X} (hγ : IsGeodesicRay γ) :
    IsIntegralQuasiGeodesicRay 1 0 (fun i ↦ γ ((i : ℝ) - 1)) := by
  refine ⟨le_rfl, le_rfl, fun i hi j hj ↦ ?_⟩
  rw [hγ _ (sub_nonneg.mpr (by exact_mod_cast hi)) _ (sub_nonneg.mpr (by exact_mod_cast hj))]
  rw [show |(i : ℝ) - 1 - ((j : ℝ) - 1)| = |(i : ℝ) - (j : ℝ)| by ring_nf, inv_one, one_mul,
    sub_zero, add_zero]
  exact ⟨le_rfl, le_rfl⟩

end IntegralQuasiGeodesics

section SpaceIntegralQuasiGeodesic

private lemma isIntegralQuasiGeodesicSeg_geodesicDiscretize {X : Type*} [PseudoMetricSpace X]
    {σ : ℝ → X} {x y : X} (hσ : IsGeodesicSegment σ x y) :
    IsIntegralQuasiGeodesicSeg 1 1 (⌊dist x y⌋₊ + 2) (geodesicDiscretize σ x y) ∧
      geodesicDiscretize σ x y 1 = x ∧ geodesicDiscretize σ x y (⌊dist x y⌋₊ + 2) = y := by
  have hbound : ∀ {a b : ℕ}, a ∈ Icc 1 (⌊dist x y⌋₊ + 2) → b ∈ Icc 1 (⌊dist x y⌋₊ + 2) →
      a ≤ b → |(a : ℝ) - (b : ℝ)| - 1 ≤
          dist (geodesicDiscretize σ x y a) (geodesicDiscretize σ x y b) ∧
        dist (geodesicDiscretize σ x y a) (geodesicDiscretize σ x y b) ≤
          |(a : ℝ) - (b : ℝ)| + 1 := by
    intro a b ha hb hab; rw [abs_cast_sub_eq hab]
    by_cases hL0 : dist x y = 0
    · have hN : ⌊dist x y⌋₊ = 0 := by simp [hL0]
      have ha1 := ha.1; have ha2 : a ≤ 2 := by simpa [hN] using ha.2
      have hb2 : b ≤ 2 := by simpa [hN] using hb.2
      have hd0 : dist (geodesicDiscretize σ x y a) (geodesicDiscretize σ x y b) = 0 := by
        simp only [geodesicDiscretize, hL0, ↓reduceIte]; split_ifs <;> simp [hL0, dist_comm]
      have hba : (b : ℝ) - (a : ℝ) ≤ 1 := by
        rw [← Nat.cast_sub hab]; exact_mod_cast (by omega : b - a ≤ 1)
      rw [hd0]; exact ⟨by linarith, by linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]⟩
    · have hLpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hL0)
      let p : ℕ → ℝ := fun k ↦ if k ≤ ⌊dist x y⌋₊ + 1 then ((k : ℝ) - 1) / dist x y else 1
      let s : ℕ → ℝ := fun k ↦ if k ≤ ⌊dist x y⌋₊ + 1 then (k : ℝ) - 1 else dist x y
      have hp_mem : ∀ k ∈ Icc 1 (⌊dist x y⌋₊ + 2), p k ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
        dsimp only [p]; split_ifs with hkn
        · refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk.1)) hLpos.le,
            (div_le_one hLpos).2 ?_⟩
          have hk1 : (k : ℝ) - 1 ≤ (⌊dist x y⌋₊ : ℝ) := by
            rw [← Nat.cast_one, ← Nat.cast_sub hk.1]
            exact_mod_cast (by omega : k - 1 ≤ ⌊dist x y⌋₊)
          exact hk1.trans (Nat.floor_le dist_nonneg)
        · exact ⟨zero_le_one, le_rfl⟩
      have hg_eq : ∀ k, geodesicDiscretize σ x y k = σ (p k) := fun k ↦ by
        simp only [geodesicDiscretize, p, hL0, ↓reduceIte]
        split_ifs <;> [rfl; exact hσ.target.symm]
      have hsp : ∀ k, p k * dist x y = s k := fun k ↦ by
        dsimp only [p, s]; split_ifs; exacts [div_mul_cancel₀ _ hLpos.ne', one_mul _]
      rw [hg_eq a, hg_eq b, hσ.dist_eq _ (hp_mem a ha) _ (hp_mem b hb),
        ← abs_of_nonneg hLpos.le, ← abs_mul, sub_mul, hsp a, hsp b]
      have hN_le := Nat.floor_le (dist_nonneg (x := x) (y := y))
      have hL_lt := Nat.lt_floor_add_one (dist x y)
      by_cases hbn : b ≤ ⌊dist x y⌋₊ + 1
      · have han : a ≤ ⌊dist x y⌋₊ + 1 := hab.trans hbn
        simp only [s, han, hbn, ↓reduceIte, sub_sub_sub_cancel_right]
        rw [abs_cast_sub_eq hab]; exact ⟨by linarith, by linarith⟩
      · obtain rfl : b = ⌊dist x y⌋₊ + 2 := by have := hb.2; omega
        by_cases han : a ≤ ⌊dist x y⌋₊ + 1
        · have ha_le_N : (a : ℝ) - 1 ≤ dist x y := by
            have hcast : (a : ℝ) - 1 ≤ (⌊dist x y⌋₊ : ℝ) := by
              rw [← Nat.cast_one, ← Nat.cast_sub ha.1]
              exact_mod_cast (by omega : a - 1 ≤ ⌊dist x y⌋₊)
            exact hcast.trans hN_le
          simp only [s, han, show ¬ (⌊dist x y⌋₊ + 2 ≤ ⌊dist x y⌋₊ + 1) by omega, ↓reduceIte]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha_le_N)]
          push_cast; exact ⟨by linarith, by linarith⟩
        · obtain rfl : a = ⌊dist x y⌋₊ + 2 := by have := ha.2; omega
          simp [s]
  refine ⟨⟨by omega, le_rfl, zero_le_one, fun i hi j hj ↦ ?_⟩, ?_, ?_⟩
  · rcases le_total i j with hij | hji
    · simpa only [inv_one, one_mul] using hbound hi hj hij
    · rw [dist_comm, abs_sub_comm]; simpa only [inv_one, one_mul] using hbound hj hi hji
  · by_cases hL0 : dist x y = 0 <;>
      simp [geodesicDiscretize, hL0, show 1 ≤ ⌊dist x y⌋₊ + 1 by omega, hσ.source]
  · by_cases hL0 : dist x y = 0 <;> simp [geodesicDiscretize, hL0]

/-- A pseudometric space $X$ is *$(q, Q)$-integrally quasi-geodesic* if $1 \le q$, $0 \le Q$, and
every pair of points $x, y \in X$ can be joined by an integral $(q, Q)$-quasi-geodesic segment. -/
def IsIntegrallyQuasiGeodesicWith (q Q : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  1 ≤ q ∧ 0 ≤ Q ∧ ∀ x y : X, ∃ (n : ℕ) (g : ℕ → X),
    IsIntegralQuasiGeodesicSeg q Q n g ∧ g 1 = x ∧ g n = y

theorem isIntegrallyQuasiGeodesicWith_def (q Q : ℝ) (X : Type*) [PseudoMetricSpace X] :
    IsIntegrallyQuasiGeodesicWith q Q X = (1 ≤ q ∧ 0 ≤ Q ∧ ∀ x y : X,
      ∃ (n : ℕ) (g : ℕ → X), IsIntegralQuasiGeodesicSeg q Q n g ∧ g 1 = x ∧ g n = y) := by
  rfl

@[simp, grind =] theorem isIntegrallyQuasiGeodesicWith_iff {q Q : ℝ} {X : Type*}
    [PseudoMetricSpace X] : IsIntegrallyQuasiGeodesicWith q Q X ↔ 1 ≤ q ∧ 0 ≤ Q ∧
      ∀ x y : X, ∃ (n : ℕ) (g : ℕ → X), IsIntegralQuasiGeodesicSeg q Q n g ∧ g 1 = x ∧ g n = y :=
  Iff.rfl

section SpaceAPI

variable {q Q : ℝ} {X : Type*} [PseudoMetricSpace X]

theorem IsIntegrallyQuasiGeodesicWith.one_le (h : IsIntegrallyQuasiGeodesicWith q Q X) : 1 ≤ q :=
  h.1

theorem IsIntegrallyQuasiGeodesicWith.nonneg (h : IsIntegrallyQuasiGeodesicWith q Q X) : 0 ≤ Q :=
  h.2.1

theorem IsIntegrallyQuasiGeodesicWith.exists_seg (h : IsIntegrallyQuasiGeodesicWith q Q X)
    (x y : X) :
    ∃ (n : ℕ) (g : ℕ → X), IsIntegralQuasiGeodesicSeg q Q n g ∧ g 1 = x ∧ g n = y := h.2.2 x y

/-- Monotonicity of `Metric.IsIntegrallyQuasiGeodesicWith` in both $q$ and $Q$. -/
theorem IsIntegrallyQuasiGeodesicWith.mono {q' Q' : ℝ} (h : IsIntegrallyQuasiGeodesicWith q Q X)
    (hq : q ≤ q') (hQ : Q ≤ Q') : IsIntegrallyQuasiGeodesicWith q' Q' X :=
  ⟨h.1.trans hq, h.2.1.trans hQ, fun x y ↦
    let ⟨n, g, hseg, h1, hn⟩ := h.exists_seg x y; ⟨n, g, hseg.mono hq hQ, h1, hn⟩⟩

end SpaceAPI

/-- A pseudometric space $X$ is *integrally quasi-geodesic* if it is $(q, Q)$-integrally
quasi-geodesic for some constants $q, Q \in \mathbb{R}$. -/
def IsIntegrallyQuasiGeodesic (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ q Q : ℝ, IsIntegrallyQuasiGeodesicWith q Q X

theorem isIntegrallyQuasiGeodesic_def (X : Type*) [PseudoMetricSpace X] :
    IsIntegrallyQuasiGeodesic X = ∃ q Q : ℝ, IsIntegrallyQuasiGeodesicWith q Q X := by rfl

@[simp, grind =] theorem isIntegrallyQuasiGeodesic_iff {X : Type*} [PseudoMetricSpace X] :
    IsIntegrallyQuasiGeodesic X ↔ ∃ q Q : ℝ, IsIntegrallyQuasiGeodesicWith q Q X := Iff.rfl

/-- Witnessing `Metric.IsIntegrallyQuasiGeodesic` from `Metric.IsIntegrallyQuasiGeodesicWith`. -/
theorem IsIntegrallyQuasiGeodesicWith.isIntegrallyQuasiGeodesic
    {q Q : ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsIntegrallyQuasiGeodesicWith q Q X) : IsIntegrallyQuasiGeodesic X := ⟨q, Q, h⟩

/-- Every geodesic space is $(1, 1)$-integrally quasi-geodesic. -/
theorem isGeodesicSpace_isIntegrallyQuasiGeodesicWith_one_one {X : Type*} [PseudoMetricSpace X]
    [IsGeodesicSpace X] : IsIntegrallyQuasiGeodesicWith 1 1 X := by
  refine ⟨le_rfl, zero_le_one, fun x y ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨hseg, hg1, hgn⟩ := isIntegralQuasiGeodesicSeg_geodesicDiscretize hσ
  exact ⟨⌊dist x y⌋₊ + 2, geodesicDiscretize σ x y, hseg, hg1, hgn⟩

/-- Every $c$-roughly geodesic space is $(1, c)$-integrally quasi-geodesic. -/
theorem isRoughlyGeodesicWith_isIntegrallyQuasiGeodesicWith {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} (h : IsRoughlyGeodesicWith c X) : IsIntegrallyQuasiGeodesicWith 1 c X := by
  refine ⟨le_rfl, h.nonneg, fun x y ↦ ?_⟩
  obtain ⟨N, γ, h0, hN, hdist⟩ := h.2 x y
  refine ⟨N + 1, fun i ↦ γ (i - 1), ⟨by omega, le_rfl, h.nonneg, fun i hi j hj ↦ ?_⟩,
    by simpa using h0, by simpa using hN⟩
  have hsub : ∀ {a b : ℕ}, a ∈ Icc 1 (N + 1) → b ∈ Icc 1 (N + 1) → a ≤ b →
      |(a : ℝ) - (b : ℝ)| - c ≤ dist (γ (a - 1)) (γ (b - 1)) ∧
        dist (γ (a - 1)) (γ (b - 1)) ≤ |(a : ℝ) - (b : ℝ)| + c := by
    intro a b ha hb hab
    have ha1 := ha.1; have hb1 := hb.1; have hbN := hb.2
    have hbd := abs_le.mp (hdist (by omega : a - 1 ≤ b - 1) (by omega : b - 1 ≤ N))
    rw [show ((b - 1 : ℕ) : ℝ) - ((a - 1 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) by
      rw [Nat.cast_sub ha1, Nat.cast_sub hb1]; ring] at hbd
    rw [abs_cast_sub_eq hab]; exact ⟨by linarith, by linarith⟩
  rcases le_total i j with hij | hji
  · simpa only [inv_one, one_mul] using hsub hi hj hij
  · rw [dist_comm, abs_sub_comm]; simpa only [inv_one, one_mul] using hsub hj hi hji

/-- Pushforward of `Metric.IsIntegrallyQuasiGeodesicWith` along an $(L, C)$-quasi-isometry. -/
theorem IsQuasiIsometry.isIntegrallyQuasiGeodesicWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {q Q L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f)
    (hX : IsIntegrallyQuasiGeodesicWith q Q X) :
    IsIntegrallyQuasiGeodesicWith (L * q) (L * Q + 3 * C + 1) Y := by
  have hLpos := hf.1.pos; have hC0 := hf.1.nonneg; have hQ0 := hX.nonneg
  have hLq1 : 1 ≤ L * q := one_le_mul_of_one_le_of_one_le hf.1.one_le hX.one_le
  have hQ'0 : 0 ≤ L * Q + 3 * C + 1 := by positivity
  refine ⟨hLq1, hQ'0, fun y₁ y₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := hf.exists_dist_le y₁; obtain ⟨x₂, hx₂⟩ := hf.exists_dist_le y₂
  obtain ⟨n, g, hg, hg1, hgn⟩ := hX.exists_seg x₁ x₂
  rcases eq_or_lt_of_le hg.one_le_len with hn1 | hn2
  · rw [show x₁ = x₂ by rw [← hg1, ← hgn, ← hn1]] at hx₁
    have hdy : dist y₁ y₂ ≤ 2 * C := by
      have htri := dist_triangle y₁ (f x₂) y₂; rw [dist_comm y₁ (f x₂)] at htri; linarith
    let h : ℕ → Y := fun i ↦ if i ≤ 1 then y₁ else y₂
    refine ⟨2, h, ⟨by omega, hLq1, hQ'0, fun i hi j hj ↦ ?_⟩, rfl, rfl⟩
    have hij : |(i : ℝ) - (j : ℝ)| ≤ 1 := abs_le.2 ⟨by
      linarith [show (1 : ℝ) ≤ i from by exact_mod_cast hi.1,
        show (j : ℝ) ≤ 2 from by exact_mod_cast hj.2],
      by linarith [show (i : ℝ) ≤ 2 from by exact_mod_cast hi.2,
        show (1 : ℝ) ≤ j from by exact_mod_cast hj.1]⟩
    have hinv : (L * q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLq1
    have hlo : (L * q)⁻¹ * |(i : ℝ) - (j : ℝ)| - (L * Q + 3 * C + 1) ≤ 0 := by
      nlinarith [abs_nonneg ((i : ℝ) - (j : ℝ)), mul_nonneg hLpos.le hQ0]
    have hhi : dist (h i) (h j) ≤ 2 * C := by
      dsimp only [h]; split_ifs; exacts [by simp [hC0], hdy, by rw [dist_comm]; exact hdy,
        by simp [hC0]]
    exact ⟨hlo.trans dist_nonneg,
      hhi.trans (by nlinarith [abs_nonneg ((i : ℝ) - (j : ℝ)), mul_nonneg hLpos.le hQ0])⟩
  · let h : ℕ → Y := fun i ↦ if i ≤ 1 then y₁ else if i < n then f (g i) else y₂
    have hfg : ∀ i ∈ Icc 1 n, dist (h i) (f (g i)) ≤ C := fun i hi ↦ by
      have hi1 := hi.1; have hin := hi.2; dsimp only [h]; split_ifs
      · rw [show i = 1 by omega, hg1, dist_comm]; exact hx₁
      · simp [hC0]
      · rw [show i = n by omega, hgn, dist_comm]; exact hx₂
    have hcomp := hg.comp_isQuasiIsometricEmbedding hf.isQuasiIsometricEmbedding
    refine ⟨n, h, ⟨hg.one_le_len, hLq1, hQ'0, fun i hi j hj ↦ ?_⟩,
      by simp [h], by simp [h, show ¬ n ≤ 1 by omega]⟩
    have hbd := dist_bounds_of_approx (hfg i hi) (hfg j hj)
      (hcomp.le_dist hi.1 hi.2 hj.1 hj.2) (hcomp.dist_le hi.1 hi.2 hj.1 hj.2)
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

/-- Quasi-isometry invariance of `Metric.IsIntegrallyQuasiGeodesic` via an explicit
quasi-isometry. -/
theorem IsQuasiIsometry.isIntegrallyQuasiGeodesic_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f) :
    IsIntegrallyQuasiGeodesic X ↔ IsIntegrallyQuasiGeodesic Y := by
  refine ⟨fun ⟨q, Q, hX⟩ ↦ (hf.isIntegrallyQuasiGeodesicWith hX).isIntegrallyQuasiGeodesic,
    fun ⟨q, Q, hY⟩ ↦ ?_⟩
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact (hg.isIntegrallyQuasiGeodesicWith hY).isIntegrallyQuasiGeodesic

/-- Quasi-isometric invariance of `Metric.IsIntegrallyQuasiGeodesic`. -/
theorem isIntegrallyQuasiGeodesic_iff_of_isQuasiIsometric {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (h : IsQuasiIsometric X Y) :
    IsIntegrallyQuasiGeodesic X ↔ IsIntegrallyQuasiGeodesic Y := by
  obtain ⟨L, C, f, hf⟩ := h
  exact hf.isIntegrallyQuasiGeodesic_iff

end SpaceIntegralQuasiGeodesic

/-! ### Quasi-Geodesic Fans, Threads, Cones, and Bounded Approach -/

section FansThreadsCones

variable {X : Type*} [PseudoMetricSpace X]

/-- The $(q, Q)$-quasi-geodesic fan based at $x_0 \in X$: the set of all pairs $(n, h)$ where
$h$ is an integral $(q, Q)$-quasi-geodesic segment of length $n$ starting at $h(1) = x_0$. -/
def qgFan (x₀ : X) (q Q : ℝ) : Set (ℕ × (ℕ → X)) :=
  {p | IsIntegralQuasiGeodesicSeg q Q p.1 p.2 ∧ p.2 1 = x₀}

theorem qgFan_def (x₀ : X) (q Q : ℝ) :
    qgFan x₀ q Q = {p | IsIntegralQuasiGeodesicSeg q Q p.1 p.2 ∧ p.2 1 = x₀} := by rfl

@[simp, grind =] theorem mem_qgFan_iff {x₀ : X} {q Q : ℝ} {p : ℕ × (ℕ → X)} :
    p ∈ qgFan x₀ q Q ↔ IsIntegralQuasiGeodesicSeg q Q p.1 p.2 ∧ p.2 1 = x₀ := Iff.rfl

/-- The $m$-thread of a sequence $g : \mathbb{N} \to X$ in the $(q, Q)$-fan at $x_0$: segments
$(n, h)$ in `qgFan x₀ q Q` of length $n \ge m$ agreeing with $g$ on $\{1, \dots, m\}$. -/
def qgThread (x₀ : X) (q Q : ℝ) (g : ℕ → X) (m : ℕ) : Set (ℕ × (ℕ → X)) :=
  {p ∈ qgFan x₀ q Q | m ≤ p.1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → p.2 i = g i}

theorem qgThread_def (x₀ : X) (q Q : ℝ) (g : ℕ → X) (m : ℕ) :
    qgThread x₀ q Q g m =
      {p ∈ qgFan x₀ q Q | m ≤ p.1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → p.2 i = g i} := by rfl

@[simp, grind =] theorem mem_qgThread_iff {x₀ : X} {q Q : ℝ} {g : ℕ → X} {m : ℕ}
    {p : ℕ × (ℕ → X)} : p ∈ qgThread x₀ q Q g m ↔
      p ∈ qgFan x₀ q Q ∧ m ≤ p.1 ∧ ∀ i : ℕ, 1 ≤ i → i ≤ m → p.2 i = g i := Iff.rfl

/-- The $m$-cone of a sequence $g : \mathbb{N} \to X$ in the $(q, Q)$-fan at $x_0$: the set of
endpoints $h(n)$ of segments $(n, h)$ belonging to `qgThread x₀ q Q g m`. -/
def qgCone (x₀ : X) (q Q : ℝ) (g : ℕ → X) (m : ℕ) : Set X :=
  {x | ∃ p ∈ qgThread x₀ q Q g m, p.2 p.1 = x}

theorem qgCone_def (x₀ : X) (q Q : ℝ) (g : ℕ → X) (m : ℕ) :
    qgCone x₀ q Q g m = {x | ∃ p ∈ qgThread x₀ q Q g m, p.2 p.1 = x} := by rfl

@[simp, grind =] theorem mem_qgCone_iff {x₀ : X} {q Q : ℝ} {g : ℕ → X} {m : ℕ} {x : X} :
    x ∈ qgCone x₀ q Q g m ↔ ∃ p ∈ qgThread x₀ q Q g m, p.2 p.1 = x := Iff.rfl

theorem qgFan_mono {x₀ : X} {q q' Q Q' : ℝ} (hq : q ≤ q') (hQ : Q ≤ Q') :
    qgFan x₀ q Q ⊆ qgFan x₀ q' Q' := fun _ hp ↦ ⟨hp.1.mono hq hQ, hp.2⟩

theorem qgThread_subset_qgFan (x₀ : X) (q Q : ℝ) (g : ℕ → X) (m : ℕ) :
    qgThread x₀ q Q g m ⊆ qgFan x₀ q Q := fun _ hp ↦ hp.1

theorem qgThread_antitone (x₀ : X) (q Q : ℝ) (g : ℕ → X) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    qgThread x₀ q Q g m₂ ⊆ qgThread x₀ q Q g m₁ := fun _ hp ↦
  ⟨hp.1, hm.trans hp.2.1, fun i hi1 him ↦ hp.2.2 i hi1 (him.trans hm)⟩

theorem qgThread_mono {x₀ : X} {q q' Q Q' : ℝ} {g : ℕ → X} {m : ℕ} (hq : q ≤ q') (hQ : Q ≤ Q') :
    qgThread x₀ q Q g m ⊆ qgThread x₀ q' Q' g m := fun _ hp ↦ ⟨qgFan_mono hq hQ hp.1, hp.2⟩

theorem qgCone_antitone (x₀ : X) (q Q : ℝ) (g : ℕ → X) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    qgCone x₀ q Q g m₂ ⊆ qgCone x₀ q Q g m₁ := fun _ ⟨p, hp, hpx⟩ ↦
  ⟨p, qgThread_antitone x₀ q Q g hm hp, hpx⟩

/-- A point $x$ lies in `qgCone x₀ q Q g m` if and only if $x = h(i)$ for some segment
$(n, h) \in \mathrm{qgThread}(x_0, q, Q, g, m)$ and some index $i$ with $1 \le i$, $m \le i$, and
$i \le n$. -/
theorem mem_qgCone_iff_exists_index {x₀ : X} {q Q : ℝ} {g : ℕ → X} {m : ℕ} {x : X} :
    x ∈ qgCone x₀ q Q g m ↔
      ∃ p ∈ qgThread x₀ q Q g m, ∃ i : ℕ, 1 ≤ i ∧ m ≤ i ∧ i ≤ p.1 ∧ p.2 i = x :=
  ⟨fun ⟨p, hp, hpx⟩ ↦ ⟨p, hp, p.1, hp.1.1.one_le_len, hp.2.1, le_rfl, hpx⟩,
   fun ⟨p, hp, i, hi1, hmi, hip, hix⟩ ↦ ⟨(i, p.2), ⟨⟨hp.1.1.of_le hi1 hip, hp.1.2⟩, hmi, hp.2.2⟩,
     hix⟩⟩

/-- Every suffix point $g(k)$ ($k \ge m \ge 1$) of an integral quasi-geodesic ray starting at
$x_0$ belongs to `qgCone x₀ q Q g m`. -/
theorem IsIntegralQuasiGeodesicRay.mem_qgCone {x₀ : X} {q Q : ℝ} {g : ℕ → X}
    (hg : IsIntegralQuasiGeodesicRay q Q g) (hg1 : g 1 = x₀) {m k : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) : g k ∈ qgCone x₀ q Q g m :=
  ⟨(k, g), ⟨⟨hg.isIntegralQuasiGeodesicSeg (hm.trans hmk), hg1⟩, hmk, fun _ _ _ ↦ rfl⟩, rfl⟩

/-- A sequence of integral $(k, k)$-quasi-geodesic segments `gseq n` of lengths `len n`
*boundedly approaches* $g : \mathbb{N} \to X$ with bound $C > 0$ if $0 < C$, $\mathrm{len}(n) \to
\infty$, each `gseq n` is a $(k, k)$-segment of length `len n`, and on every initial block
$\{1, \dots, m\}$, `dist (gseq n i) (g i) < C` for all sufficiently large $n$. -/
def BoundedlyApproachesWith (k C : ℝ) (gseq : ℕ → ℕ → X) (len : ℕ → ℕ) (g : ℕ → X) : Prop :=
  0 < C ∧ Tendsto len atTop atTop ∧
    (∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n)) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℕ, 1 ≤ i → i ≤ m → dist (gseq n i) (g i) < C

theorem boundedlyApproachesWith_def (k C : ℝ) (gseq : ℕ → ℕ → X) (len : ℕ → ℕ) (g : ℕ → X) :
    BoundedlyApproachesWith k C gseq len g = (0 < C ∧ Tendsto len atTop atTop ∧
      (∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n)) ∧
      ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℕ, 1 ≤ i → i ≤ m → dist (gseq n i) (g i) < C) := by
  rfl

@[simp, grind =] theorem boundedlyApproachesWith_iff {k C : ℝ} {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    {g : ℕ → X} : BoundedlyApproachesWith k C gseq len g ↔ 0 < C ∧ Tendsto len atTop atTop ∧
      (∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n)) ∧
      ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℕ, 1 ≤ i → i ≤ m → dist (gseq n i) (g i) < C :=
  Iff.rfl

/-- A sequence of integral $(k, k)$-quasi-geodesic segments `gseq n` of lengths `len n`
*boundedly approaches* $g : \mathbb{N} \to X$ if $\mathrm{len}(n) \to \infty$ and there exists
$C > 0$ witnessing `Metric.BoundedlyApproachesWith k C gseq len g`. -/
def BoundedlyApproaches (k : ℝ) (gseq : ℕ → ℕ → X) (len : ℕ → ℕ) (g : ℕ → X) : Prop :=
  Tendsto len atTop atTop ∧
    (∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n)) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℕ, 1 ≤ i → i ≤ m → dist (gseq n i) (g i) < C

theorem boundedlyApproaches_def (k : ℝ) (gseq : ℕ → ℕ → X) (len : ℕ → ℕ) (g : ℕ → X) :
    BoundedlyApproaches k gseq len g = (Tendsto len atTop atTop ∧
      (∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n)) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℕ, 1 ≤ i → i ≤ m → dist (gseq n i) (g i) < C) := by
  rfl

@[simp, grind =] theorem boundedlyApproaches_iff {k : ℝ} {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    {g : ℕ → X} : BoundedlyApproaches k gseq len g ↔ Tendsto len atTop atTop ∧
      (∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n)) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℕ, 1 ≤ i → i ≤ m → dist (gseq n i) (g i) < C :=
  Iff.rfl

/-- Characterization of `Metric.BoundedlyApproaches` in terms of
`Metric.BoundedlyApproachesWith`. -/
theorem boundedlyApproaches_iff_exists_boundedlyApproachesWith {k : ℝ} {gseq : ℕ → ℕ → X}
    {len : ℕ → ℕ} {g : ℕ → X} :
    BoundedlyApproaches k gseq len g ↔ ∃ C : ℝ, BoundedlyApproachesWith k C gseq len g :=
  ⟨fun ⟨hl, hs, C, hC, hb⟩ ↦ ⟨C, hC, hl, hs, hb⟩, fun ⟨C, hC, hl, hs, hb⟩ ↦ ⟨hl, hs, C, hC, hb⟩⟩

/-- Drops the explicit constant $C$ from `Metric.BoundedlyApproachesWith` to obtain
`Metric.BoundedlyApproaches`. -/
theorem BoundedlyApproachesWith.boundedlyApproaches {k C : ℝ} {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    {g : ℕ → X} (h : BoundedlyApproachesWith k C gseq len g) :
    BoundedlyApproaches k gseq len g :=
  boundedlyApproaches_iff_exists_boundedlyApproachesWith.mpr ⟨C, h⟩

/-- Explicit observation on bounded approach: if $(k, k)$-segments `gseq n` of lengths
`len n → ∞` stay within distance $C > 0$ of $g$ on every finite initial segment, then $g$ is an
integral $(k, k + 2C)$-quasi-geodesic ray. -/
theorem BoundedlyApproachesWith.isIntegralQuasiGeodesicRay {k C : ℝ} {gseq : ℕ → ℕ → X}
    {len : ℕ → ℕ} {g : ℕ → X} (h : BoundedlyApproachesWith k C gseq len g) :
    IsIntegralQuasiGeodesicRay k (k + 2 * C) g := by
  rcases h with ⟨hC, hlen, hseg, hbd⟩
  refine ⟨(hseg 0).one_le, by linarith [(hseg 0).one_le], fun i hi j hj ↦ ?_⟩
  set m : ℕ := max i j
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlen.eventually_ge_atTop m)
  obtain ⟨N₂, hN₂⟩ := hbd m (hi.trans (le_max_left i j))
  let n : ℕ := max N₁ N₂
  have hlen_n : m ≤ len n := hN₁ n (le_max_left N₁ N₂)
  have hdi : dist (g i) (gseq n i) ≤ C := by
    rw [dist_comm]; exact (hN₂ n (le_max_right N₁ N₂) i hi (le_max_left i j)).le
  have hdj : dist (g j) (gseq n j) ≤ C := by
    rw [dist_comm]; exact (hN₂ n (le_max_right N₁ N₂) j hj (le_max_right i j)).le
  exact dist_bounds_of_approx hdi hdj
    ((hseg n).le_dist hi ((le_max_left i j).trans hlen_n) hj ((le_max_right i j).trans hlen_n))
    ((hseg n).dist_le hi ((le_max_left i j).trans hlen_n) hj ((le_max_right i j).trans hlen_n))

/-- If integral $(k, k)$-quasi-geodesic segments boundedly approach $g$, then $g$ is an integral
$(k, k + 2C)$-quasi-geodesic ray for some $C > 0$. -/
theorem BoundedlyApproaches.isIntegralQuasiGeodesicRay {k : ℝ} {gseq : ℕ → ℕ → X}
    {len : ℕ → ℕ} {g : ℕ → X} (h : BoundedlyApproaches k gseq len g) :
    ∃ C > 0, IsIntegralQuasiGeodesicRay k (k + 2 * C) g := by
  obtain ⟨C, hC⟩ := boundedlyApproaches_iff_exists_boundedlyApproachesWith.mp h
  exact ⟨C, hC.1, hC.isIntegralQuasiGeodesicRay⟩

end FansThreadsCones

/-! ### Products of Integrally Quasi-Geodesic Spaces -/

section Products

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
private lemma withLp_prod_ext {p : ℝ≥0∞} {a b : WithLp p (X × Y)}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  (WithLp.equiv p (X × Y)).injective (Prod.ext h1 h2)

private lemma dist_withLp_one_eq (u v : WithLp 1 (X × Y)) :
    dist u v = dist u.fst v.fst + dist u.snd v.snd := by
  rw [WithLp.prod_dist_eq_add (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]; simp

private lemma dist_withLp_two_bounds (u v : X × Y) :
    (Real.sqrt 2)⁻¹ * dist (WithLp.toLp 1 u) (WithLp.toLp 1 v) ≤
        dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) ∧
      dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) ≤ dist (WithLp.toLp 1 u) (WithLp.toLp 1 v) := by
  have hd1 : dist (WithLp.toLp 1 u) (WithLp.toLp 1 v) = dist u.1 v.1 + dist u.2 v.2 := by
    rw [dist_withLp_one_eq]; simp
  have hd2 : dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) =
      Real.sqrt (dist u.1 v.1 ^ 2 + dist u.2 v.2 ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal), Real.sqrt_eq_rpow]
    simp
  rw [hd1, hd2]
  set a : ℝ := dist u.1 v.1; set b : ℝ := dist u.2 v.2
  have ha : 0 ≤ a := dist_nonneg; have hb : 0 ≤ b := dist_nonneg
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have hle : a + b ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (add_nonneg ha hb)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsqrt_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul] at hmul
  · rw [← Real.sqrt_sq (add_nonneg ha hb)]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ha hb])

/-- The $L^1$ product `WithLp 1 (X × Y)` of a $(q_1, Q_1)$-integrally quasi-geodesic space and a
$(q_2, Q_2)$-integrally quasi-geodesic space is $(\max(q_1, q_2), Q_1 + Q_2)$-integrally
quasi-geodesic, without requiring properness. -/
theorem IsIntegrallyQuasiGeodesicWith.withLp_one_prod {q₁ Q₁ q₂ Q₂ : ℝ}
    (hX : IsIntegrallyQuasiGeodesicWith q₁ Q₁ X) (hY : IsIntegrallyQuasiGeodesicWith q₂ Q₂ Y) :
    IsIntegrallyQuasiGeodesicWith (max q₁ q₂) (Q₁ + Q₂) (WithLp 1 (X × Y)) := by
  set q : ℝ := max q₁ q₂; set Q : ℝ := Q₁ + Q₂
  have hq1 : 1 ≤ q := hX.one_le.trans (le_max_left q₁ q₂)
  have hQ0 : 0 ≤ Q := add_nonneg hX.nonneg hY.nonneg
  have hinv₁ : q⁻¹ ≤ q₁⁻¹ := inv_anti₀ (zero_lt_one.trans_le hX.one_le) (le_max_left q₁ q₂)
  have hinv₂ : q⁻¹ ≤ q₂⁻¹ := inv_anti₀ (zero_lt_one.trans_le hY.one_le) (le_max_right q₁ q₂)
  refine ⟨hq1, hQ0, fun p₁ p₂ ↦ ?_⟩
  obtain ⟨n₁, g₁, hg₁, hg₁1, hg₁n⟩ := hX.exists_seg p₁.fst p₂.fst
  obtain ⟨n₂, g₂, hg₂, hg₂1, hg₂n⟩ := hY.exists_seg p₁.snd p₂.snd
  have hn₁ := hg₁.one_le_len; have hn₂ := hg₂.one_le_len
  let h : ℕ → WithLp 1 (X × Y) := fun i ↦
    if i ≤ n₁ then WithLp.toLp 1 (g₁ i, p₁.snd) else WithLp.toLp 1 (p₂.fst, g₂ (i - n₁ + 1))
  have hpair : ∀ {i j : ℕ}, i ∈ Icc 1 (n₁ + n₂ - 1) → j ∈ Icc 1 (n₁ + n₂ - 1) → i ≤ j →
      q⁻¹ * |(i : ℝ) - (j : ℝ)| - Q ≤ dist (h i) (h j) ∧
        dist (h i) (h j) ≤ q * |(i : ℝ) - (j : ℝ)| + Q := by
    intro i j hi hj hij
    rw [abs_cast_sub_eq hij, dist_withLp_one_eq]
    by_cases hjn : j ≤ n₁
    · have hin : i ≤ n₁ := hij.trans hjn
      simp only [h, hin, hjn, ↓reduceIte, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, add_zero]
      have hsub := hg₁.mono (le_max_left q₁ q₂) (le_add_of_nonneg_right hY.nonneg)
      rw [← abs_cast_sub_eq hij]
      exact ⟨hsub.le_dist hi.1 hin hj.1 hjn, hsub.dist_le hi.1 hin hj.1 hjn⟩
    · by_cases hin : n₁ ≤ i
      · have hfi : (h i).fst = p₂.fst := by
          dsimp only [h]; split_ifs; exacts [by simp [show i = n₁ by omega, hg₁n], rfl]
        have hsi : (h i).snd = g₂ (i - n₁ + 1) := by
          dsimp only [h]; split_ifs; exacts [by simp [show i = n₁ by omega, hg₂1], rfl]
        rw [hfi, hsi, show (h j).fst = p₂.fst by simp [h, hjn],
          show (h j).snd = g₂ (j - n₁ + 1) by simp [h, hjn], dist_self, zero_add]
        have hi2 := hi.2; have hj2 := hj.2
        have hsub := hg₂.mono (le_max_right q₁ q₂) (le_add_of_nonneg_left hX.nonneg)
        have hd_eq : |((i - n₁ + 1 : ℕ) : ℝ) - ((j - n₁ + 1 : ℕ) : ℝ)| = (j : ℝ) - (i : ℝ) := by
          rw [abs_cast_sub_eq (by omega)]
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hin, Nat.cast_sub (hin.trans hij)]
          ring
        dsimp only [q, Q]; rw [← hd_eq]
        exact ⟨hsub.le_dist (by omega) (by omega) (by omega) (by omega),
          hsub.dist_le (by omega) (by omega) (by omega) (by omega)⟩
      · have hin_le : i ≤ n₁ := by omega
        have hj2 := hj.2
        rw [show (h i).fst = g₁ i by simp [h, hin_le],
          show (h i).snd = g₂ 1 by simp [h, hin_le, hg₂1],
          show (h j).fst = g₁ n₁ by simp [h, hjn, hg₁n],
          show (h j).snd = g₂ (j - n₁ + 1) by simp [h, hjn]]
        have h1_lo := hg₁.le_dist hi.1 hin_le hn₁ le_rfl
        have h1_hi := hg₁.dist_le hi.1 hin_le hn₁ le_rfl
        have h2_lo := hg₂.le_dist le_rfl hn₂ (by omega) (by omega : j - n₁ + 1 ≤ n₂)
        have h2_hi := hg₂.dist_le le_rfl hn₂ (by omega) (by omega : j - n₁ + 1 ≤ n₂)
        rw [abs_cast_sub_eq hin_le] at h1_lo h1_hi
        rw [abs_cast_sub_eq (by omega : 1 ≤ j - n₁ + 1), Nat.cast_one, Nat.cast_add,
          Nat.cast_one, Nat.cast_sub (by omega : n₁ ≤ j)] at h2_lo h2_hi
        have hni : (0 : ℝ) ≤ (n₁ : ℝ) - (i : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hin_le)
        have hnj : (0 : ℝ) ≤ (j : ℝ) - (n₁ : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (by omega))
        have hq_lo1 := mul_le_mul_of_nonneg_right hinv₁ hni
        have hq_lo2 := mul_le_mul_of_nonneg_right hinv₂ hnj
        have hq_hi1 := mul_le_mul_of_nonneg_right (le_max_left q₁ q₂) hni
        have hq_hi2 := mul_le_mul_of_nonneg_right (le_max_right q₁ q₂) hnj
        rw [show (j : ℝ) - (i : ℝ) = ((n₁ : ℝ) - (i : ℝ)) + ((j : ℝ) - (n₁ : ℝ)) by ring]
        exact ⟨by linarith, by linarith⟩
  refine ⟨n₁ + n₂ - 1, h, ⟨by omega, hq1, hQ0, fun i hi j hj ↦ ?_⟩, ?_, ?_⟩
  · rcases le_total i j with hij | hji
    · exact hpair hi hj hij
    · rw [dist_comm, abs_sub_comm]; exact hpair hj hi hji
  · apply withLp_prod_ext <;> simp [h, hn₁, hg₁1]
  · dsimp only [h]; split_ifs with hle
    · obtain rfl : n₂ = 1 := by omega
      apply withLp_prod_ext <;> simp [hg₁n, ← hg₂1, hg₂n]
    · apply withLp_prod_ext <;> simp [show n₁ + n₂ - 1 - n₁ + 1 = n₂ by omega, hg₂n]

/-- The $L^1$ product of two integrally quasi-geodesic spaces is integrally quasi-geodesic. -/
theorem IsIntegrallyQuasiGeodesic.withLp_one_prod
    (hX : IsIntegrallyQuasiGeodesic X) (hY : IsIntegrallyQuasiGeodesic Y) :
    IsIntegrallyQuasiGeodesic (WithLp 1 (X × Y)) := by
  obtain ⟨q₁, Q₁, hX'⟩ := hX; obtain ⟨q₂, Q₂, hY'⟩ := hY
  exact (hX'.withLp_one_prod hY').isIntegrallyQuasiGeodesic

/-- The $L^2$ product `WithLp 2 (X × Y)` of a $(q_1, Q_1)$-integrally quasi-geodesic space and a
$(q_2, Q_2)$-integrally quasi-geodesic space is $(\sqrt{2}\max(q_1, q_2), Q_1 + Q_2)$-integrally
quasi-geodesic, without requiring properness. -/
theorem IsIntegrallyQuasiGeodesicWith.withLp_two_prod {q₁ Q₁ q₂ Q₂ : ℝ}
    (hX : IsIntegrallyQuasiGeodesicWith q₁ Q₁ X) (hY : IsIntegrallyQuasiGeodesicWith q₂ Q₂ Y) :
    IsIntegrallyQuasiGeodesicWith (Real.sqrt 2 * max q₁ q₂) (Q₁ + Q₂) (WithLp 2 (X × Y)) := by
  have hL1 := hX.withLp_one_prod hY
  have hsqrt_ge : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 2 := zero_lt_one.trans_le hsqrt_ge
  refine ⟨one_le_mul_of_one_le_of_one_le hsqrt_ge hL1.one_le,
    add_nonneg hX.nonneg hY.nonneg, fun p₁ p₂ ↦ ?_⟩
  obtain ⟨n, g, hg, hg1, hgn⟩ :=
    hL1.exists_seg (WithLp.toLp 1 (WithLp.ofLp p₁)) (WithLp.toLp 1 (WithLp.ofLp p₂))
  let h : ℕ → WithLp 2 (X × Y) := fun i ↦ WithLp.toLp 2 (WithLp.ofLp (g i))
  refine ⟨n, h, ⟨hg.one_le_len, one_le_mul_of_one_le_of_one_le hsqrt_ge hL1.one_le,
    add_nonneg hX.nonneg hY.nonneg, fun i hi j hj ↦ ?_⟩,
    by apply withLp_prod_ext <;> simp [h, hg1], by apply withLp_prod_ext <;> simp [h, hgn]⟩
  obtain ⟨h2_lo, h2_hi⟩ := dist_withLp_two_bounds (WithLp.ofLp (g i)) (WithLp.ofLp (g j))
  have hmul_lo := mul_le_mul_of_nonneg_left (hg.le_dist hi.1 hi.2 hj.1 hj.2)
    (inv_nonneg.mpr hsqrt_pos.le)
  have hQ_le : (Real.sqrt 2)⁻¹ * (Q₁ + Q₂) ≤ Q₁ + Q₂ :=
    mul_le_of_le_one_left (add_nonneg hX.nonneg hY.nonneg) (inv_le_one_of_one_le₀ hsqrt_ge)
  have hinv_eq : (Real.sqrt 2 * max q₁ q₂)⁻¹ * |(i : ℝ) - (j : ℝ)| =
      (Real.sqrt 2)⁻¹ * ((max q₁ q₂)⁻¹ * |(i : ℝ) - (j : ℝ)|) := by
    rw [mul_inv_rev, mul_left_comm, mul_assoc]
  have hmul_hi : max q₁ q₂ * |(i : ℝ) - (j : ℝ)| ≤
      Real.sqrt 2 * max q₁ q₂ * |(i : ℝ) - (j : ℝ)| := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hL1.one_le) (abs_nonneg _)) hsqrt_ge
  exact ⟨by linarith, by linarith [hg.dist_le hi.1 hi.2 hj.1 hj.2]⟩

/-- The $L^2$ product of two integrally quasi-geodesic spaces is integrally quasi-geodesic. -/
theorem IsIntegrallyQuasiGeodesic.withLp_two_prod
    (hX : IsIntegrallyQuasiGeodesic X) (hY : IsIntegrallyQuasiGeodesic Y) :
    IsIntegrallyQuasiGeodesic (WithLp 2 (X × Y)) := by
  obtain ⟨q₁, Q₁, hX'⟩ := hX; obtain ⟨q₂, Q₂, hY'⟩ := hY
  exact (hX'.withLp_two_prod hY').isIntegrallyQuasiGeodesic

/-- Every $L^p$ product `WithLp p (X × Y)` ($1 \le p \le \infty$) of two integrally quasi-geodesic
spaces is integrally quasi-geodesic. -/
theorem IsIntegrallyQuasiGeodesic.withLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hX : IsIntegrallyQuasiGeodesic X) (hY : IsIntegrallyQuasiGeodesic Y) :
    IsIntegrallyQuasiGeodesic (WithLp p (X × Y)) := by
  have hqi_prod : ∀ (r : ℝ≥0∞) [Fact (1 ≤ r)], IsQuasiIsometric (WithLp r (X × Y)) (X × Y) := by
    intro r _
    let e : WithLp r (X × Y) → X × Y := WithLp.ofLp
    have hbi : BiLipschitzWith (2 ^ (1 / r).toReal) 1 e :=
      ⟨WithLp.prod_antilipschitzWith_ofLp r X Y, WithLp.prod_lipschitzWith_ofLp r X Y⟩
    exact (isQuasiIsometry_iff.mpr
      ⟨hbi.isQuasiIsometricEmbedding, fun p ↦ ⟨WithLp.toLp r p, by simp [e]⟩⟩).isQuasiIsometric
  have h1p : IsQuasiIsometric (WithLp 1 (X × Y)) (WithLp p (X × Y)) :=
    (hqi_prod 1).trans (hqi_prod p).symm
  exact (isIntegrallyQuasiGeodesic_iff_of_isQuasiIsometric h1p).mp (hX.withLp_one_prod hY)

end Products

/-! ### Sequence vs. Ray Lemmas -/

section SequenceVsRay

variable {X : Type*} [PseudoMetricSpace X]

/-- In a proper pseudometric space, every bounded set can be covered by finitely many sets of
diameter strictly less than $M > 0$. -/
theorem exists_finset_cover_lt_of_properSpace [ProperSpace X] {M : ℝ} (hM : 0 < M)
    {S : Set X} (hS : Bornology.IsBounded S) :
    ∃ 𝒰 : Finset (Set X), S ⊆ ⋃ U ∈ 𝒰, U ∧ ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y < M := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · exact ⟨∅, by simp, fun _ hU ↦ by simp at hU⟩
  · obtain ⟨R, hSR⟩ := hS.subset_closedBall x₀
    obtain ⟨F, -, hFcov⟩ := (isCompact_closedBall x₀ R).elim_nhds_subcover (fun z ↦ ball z (M / 3))
      fun z _ ↦ ball_mem_nhds z (by positivity)
    refine ⟨F.image (fun z ↦ ball z (M / 3)), hSR.trans fun x hx ↦ ?_, fun U hU x hx y hy ↦ ?_⟩
    · obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.1 (hFcov hx)
      exact mem_iUnion₂.2 ⟨ball z (M / 3), Finset.mem_image_of_mem _ hzF, hxz⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hU
      rw [mem_ball] at hx hy; rw [dist_comm] at hy
      linarith [dist_triangle x z y]

private lemma tendsto_len_of_tendsto_dist {k : ℝ} {x₀ : X} {x : ℕ → X}
    {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop)
    (hg : ∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n))
    (hstart : ∀ n : ℕ, gseq n 1 = x₀) (hend : ∀ n : ℕ, gseq n (len n) = x n) :
    Tendsto len atTop atTop := by
  refine tendsto_atTop_atTop.2 fun N ↦ ?_
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.1 hx (k * (N : ℝ) + k + 1)
  refine ⟨K, fun n hn ↦ ?_⟩
  have h1 := hK n hn; have hk_pos : 0 < k := (hg 0).pos
  have h2 := (hg n).dist_le le_rfl (hg n).one_le_len (hg n).one_le_len le_rfl
  rw [hstart n, hend n, abs_cast_sub_eq (hg n).one_le_len, Nat.cast_one] at h2
  exact Nat.le_of_lt (Nat.cast_lt.1 (by nlinarith : (N : ℝ) < (len n : ℝ)))

private lemma mem_closedBall_of_seg {k : ℝ} {x₀ : X} {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    (hg : ∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n))
    (hstart : ∀ n : ℕ, gseq n 1 = x₀) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ len n) :
    gseq n m ∈ closedBall x₀ (k * (m : ℝ)) := by
  rw [mem_closedBall, dist_comm, ← hstart n]
  have hseg := (hg n).dist_le le_rfl (hg n).one_le_len hm hmn
  rw [abs_cast_sub_eq hm, Nat.cast_one] at hseg
  have hk_pos : 0 < k := (hg 0).pos; linarith

private lemma sequenceVsRay_extract {k M : ℝ} {x₀ : X} {x : ℕ → X}
    {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    (hcov : ∀ S : Set X, Bornology.IsBounded S →
      ∃ 𝒰 : Finset (Set X), S ⊆ ⋃ U ∈ 𝒰, U ∧ ∀ U ∈ 𝒰, ∀ u ∈ U, ∀ v ∈ U, dist u v < M)
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop)
    (hg : ∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n))
    (hstart : ∀ n : ℕ, gseq n 1 = x₀) (hend : ∀ n : ℕ, gseq n (len n) = x n) :
    ∃ (g : ℕ → X) (φ : ℕ → ℕ),
      0 < M ∧ StrictMono φ ∧ g 1 = x₀ ∧ (∀ n : ℕ, n + 1 ≤ len (φ n)) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, m ≤ n + 1 → dist (gseq (φ n) m) (g m) < M) ∧
      BoundedlyApproachesWith k M (fun n ↦ gseq (φ n)) (fun n ↦ len (φ n)) g := by
  have hM : 0 < M := by
    obtain ⟨𝒰, hsub, hdiam⟩ := hcov {x₀} Bornology.isBounded_singleton
    obtain ⟨U, hU, hx₀U⟩ := mem_iUnion₂.1 (hsub (mem_singleton x₀))
    simpa only [dist_self] using hdiam U hU x₀ hx₀U x₀ hx₀U
  have hlen_top := tendsto_len_of_tendsto_dist hx hg hstart hend
  let P : ℕ → Set ℕ → Prop := fun m B ↦
    ∃ U : Set X, (∀ n ∈ B, m ≤ len n ∧ gseq n m ∈ U) ∧ ∀ u ∈ U, ∀ v ∈ U, dist u v < M
  obtain ⟨S, φ, hφ_strict, hS_P, hφ_mem⟩ := exists_diag_subseq_of_pred P fun m hm A hA ↦ by
    obtain ⟨𝒰, hsub, hdiam⟩ := hcov (closedBall x₀ (k * (m : ℝ))) isBounded_closedBall
    obtain ⟨U, hU, hfib⟩ := exists_mem_infinite_fiber (infinite_inter_len_ge hA hlen_top m) 𝒰
      (fun n ↦ gseq n m) fun n hn ↦ by
        obtain ⟨U, hU, hmem⟩ := mem_iUnion₂.1 (hsub (mem_closedBall_of_seg hg hstart hm hn.2))
        exact ⟨U, hU, hmem⟩
    exact ⟨{n ∈ {n ∈ A | m ≤ len n} | gseq n m ∈ U}, hfib, fun _ hn ↦ hn.1.1, U,
      fun _ hn ↦ ⟨hn.1.2, hn.2⟩, hdiam U hU⟩
  let g : ℕ → X := fun m ↦ gseq (φ (m - 1)) m
  have hlen_ge : ∀ n : ℕ, n + 1 ≤ len (φ n) := fun n ↦
    ((hS_P (n + 1) (by omega)).choose_spec.1 (φ n) (hφ_mem (n + 1) n (by omega) le_rfl)).1
  have hdist_lt : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, m ≤ n + 1 → dist (gseq (φ n) m) (g m) < M :=
    fun m hm n hmn ↦ by
      obtain ⟨U, hU, hdiam⟩ := hS_P m hm
      exact hdiam _ (hU _ (hφ_mem m n hm hmn)).2 _ (hU _ (hφ_mem m (m - 1) hm (by omega))).2
  refine ⟨g, φ, hM, hφ_strict, by simp [g, hstart], hlen_ge, hdist_lt,
    hM, tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun n hn ↦ hn.trans ((Nat.le_succ n).trans
      (hlen_ge n))⟩, fun n ↦ hg (φ n), fun m hm ↦ ⟨m - 1, fun n hn i hi him ↦
      hdist_lt i hi n (by omega)⟩⟩

private lemma isIntegralQuasiGeodesicSeg_of_approx {k M : ℝ} {L : ℕ} {f h : ℕ → X}
    (hM : 0 ≤ M) (hf : IsIntegralQuasiGeodesicSeg k k L f)
    (happrox : ∀ i ∈ Icc 1 L, dist (h i) (f i) ≤ M) :
    IsIntegralQuasiGeodesicSeg k (k + 2 * M) L h :=
  ⟨hf.one_le_len, hf.one_le, by linarith [hf.nonneg], fun i hi j hj ↦
    dist_bounds_of_approx (happrox i hi) (happrox j hj)
      (hf.le_dist hi.1 hi.2 hj.1 hj.2) (hf.dist_le hi.1 hi.2 hj.1 hj.2)⟩

/-- **Sequence vs. Ray Lemma (repaired general form)**: if every bounded set in $X$ admits a
finite cover by sets of diameter strictly less than $M$, $(x_n)$ diverges from $x_0$,
$\mathrm{dist}(x_n, y_n) < M$, and $g_n$ are integral $(k, k)$-quasi-geodesic segments from $x_0$
to $x_n$, then there exist a subsequence $\varphi$, an integral $(k, k + 2M + 1/k)$-quasi-geodesic
ray $g$ from $x_0$ boundedly approached by $g_{\varphi(n)}$ with bound $M$, and integral
$(k, k + 2M + 1/k)$-quasi-geodesic segments $h_n$ of length $\mathrm{len}(\varphi(n)) + 1$ joining
$x_0$ through $x_{\varphi(n)}$ to $y_{\varphi(n)}$ that eventually belong to every $m$-thread of
$g$. -/
theorem sequenceVsRayLemma {k M : ℝ} {x₀ : X} {x y : ℕ → X}
    {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    (hcov : ∀ S : Set X, Bornology.IsBounded S →
      ∃ 𝒰 : Finset (Set X), S ⊆ ⋃ U ∈ 𝒰, U ∧ ∀ U ∈ 𝒰, ∀ u ∈ U, ∀ v ∈ U, dist u v < M)
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop)
    (hy : ∀ n : ℕ, dist (x n) (y n) < M)
    (hg : ∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n))
    (hstart : ∀ n : ℕ, gseq n 1 = x₀)
    (hend : ∀ n : ℕ, gseq n (len n) = x n) :
    ∃ (g : ℕ → X) (φ : ℕ → ℕ) (hseq : ℕ → ℕ → X),
      StrictMono φ ∧
      g 1 = x₀ ∧
      IsIntegralQuasiGeodesicRay k (k + 2 * M + 1 / k) g ∧
      BoundedlyApproachesWith k M (fun n ↦ gseq (φ n)) (fun n ↦ len (φ n)) g ∧
      (∀ n : ℕ, IsIntegralQuasiGeodesicSeg k (k + 2 * M + 1 / k) (len (φ n) + 1) (hseq n)) ∧
      (∀ n : ℕ, hseq n 1 = x₀) ∧
      (∀ n : ℕ, hseq n (len (φ n)) = x (φ n)) ∧
      (∀ n : ℕ, hseq n (len (φ n) + 1) = y (φ n)) ∧
      (∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        (len (φ n) + 1, hseq n) ∈ qgThread x₀ k (k + 2 * M + 1 / k) g m) := by
  obtain ⟨g, φ, hM, hφ_strict, hg1, hlen_ge, hdist_lt, hbd_app⟩ :=
    sequenceVsRay_extract hcov hx hg hstart hend
  have hk1 : 1 ≤ k := (hg 0).one_le; have hkpos : 0 < k := (hg 0).pos
  have h1k : 0 ≤ 1 / k := by positivity
  have hray : IsIntegralQuasiGeodesicRay k (k + 2 * M + 1 / k) g :=
    hbd_app.isIntegralQuasiGeodesicRay.mono le_rfl (by linarith)
  let hseq : ℕ → ℕ → X := fun n i ↦
    if i ≤ n then g i else if i ≤ len (φ n) then gseq (φ n) i else y (φ n)
  have hseq_approx : ∀ n, ∀ i ∈ Icc 1 (len (φ n)), dist (hseq n i) (gseq (φ n) i) ≤ M :=
    fun n i hi ↦ by
      dsimp only [hseq]; split_ifs with hin hil
      · rw [dist_comm]; exact (hdist_lt i hi.1 n (by omega)).le
      · simp [hM.le]
      · exact absurd hi.2 hil
  have hseq_seg : ∀ n : ℕ,
      IsIntegralQuasiGeodesicSeg k (k + 2 * M + 1 / k) (len (φ n) + 1) (hseq n) := by
    intro n; set L : ℕ := len (φ n); have hL1 : 1 ≤ L := (hg (φ n)).one_le_len
    have hpre := (isIntegralQuasiGeodesicSeg_of_approx hM.le (hg (φ n)) (hseq_approx n)).mono
      le_rfl (by linarith : k + 2 * M ≤ k + 2 * M + 1 / k)
    refine ⟨by omega, hk1, by positivity, fun i hi j hj ↦ ?_⟩
    have hpair : ∀ {a b : ℕ}, a ∈ Icc 1 (L + 1) → b ∈ Icc 1 (L + 1) → a ≤ b →
        k⁻¹ * |(a : ℝ) - (b : ℝ)| - (k + 2 * M + 1 / k) ≤ dist (hseq n a) (hseq n b) ∧
          dist (hseq n a) (hseq n b) ≤ k * |(a : ℝ) - (b : ℝ)| + (k + 2 * M + 1 / k) := by
      intro a b ha hb hab
      by_cases hbL : b ≤ L
      · exact ⟨hpre.le_dist ha.1 (hab.trans hbL) hb.1 hbL,
          hpre.dist_le ha.1 (hab.trans hbL) hb.1 hbL⟩
      · obtain rfl : b = L + 1 := by have := hb.2; omega
        by_cases ha_eq : a = L + 1
        · subst ha_eq; simp only [sub_self, abs_zero, mul_zero, zero_sub, dist_self]
          exact ⟨by linarith [hM, hkpos], by positivity⟩
        · have haL : a ≤ L := by have := ha.2; omega
          have hha := hseq_approx n a ⟨ha.1, haL⟩
          rw [show hseq n (L + 1) = y (φ n) by
            simp [hseq, show ¬ (L + 1 ≤ n) by have := hlen_ge n; omega,
              show ¬ (L + 1 ≤ len (φ n)) by simp [L]]]
          have hxy : dist (x (φ n)) (y (φ n)) ≤ M := (hy (φ n)).le
          have hlo := (hg (φ n)).le_dist ha.1 haL hL1 le_rfl
          have hhi := (hg (φ n)).dist_le ha.1 haL hL1 le_rfl
          rw [hend (φ n), abs_cast_sub_eq haL] at hlo hhi
          rw [abs_cast_sub_eq hab, Nat.cast_add, Nat.cast_one]
          have htri1 := dist_triangle4 (hseq n a) (gseq (φ n) a) (x (φ n)) (y (φ n))
          have htri2 := dist_triangle4 (gseq (φ n) a) (hseq n a) (y (φ n)) (x (φ n))
          rw [dist_comm (gseq (φ n) a) (hseq n a), dist_comm (y (φ n)) (x (φ n))] at htri2
          have hmul : k⁻¹ * ((L : ℝ) + 1 - (a : ℝ)) - (k + 2 * M + 1 / k) =
              k⁻¹ * ((L : ℝ) - (a : ℝ)) - k - 2 * M := by rw [one_div k]; ring
          have hhi_step : k * ((L : ℝ) - (a : ℝ)) + k + 2 * M =
              k * ((L : ℝ) + 1 - (a : ℝ)) + 2 * M := by ring
          exact ⟨by linarith, by linarith⟩
    rcases le_total i j with hij | hji
    · exact hpair hi hj hij
    · rw [dist_comm, abs_sub_comm]; exact hpair hj hi hji
  have h1 : ∀ n, hseq n 1 = x₀ := fun n ↦ by
    dsimp only [hseq]; split_ifs with h1n h1l
    exacts [hg1, hstart (φ n), False.elim (h1l (hg (φ n)).one_le_len)]
  refine ⟨g, φ, hseq, hφ_strict, hg1, hray, hbd_app, hseq_seg, h1, ?_, ?_, ?_⟩
  · intro n; have hlt := hlen_ge n
    simp [hseq, show ¬ (len (φ n) ≤ n) by omega, hend (φ n)]
  · intro n; have hlt := hlen_ge n; simp [hseq, show ¬ (len (φ n) + 1 ≤ n) by omega]
  · intro m; refine ⟨m, fun n hn ↦ ?_⟩; have hlt := hlen_ge n
    exact ⟨⟨hseq_seg n, h1 n⟩, by omega, fun i hi him ↦ by simp [hseq, show i ≤ n by omega]⟩

/-- **Sequence vs. Ray Lemma ($y_n = x_n$ form)**: when $y_n = x_n$, the extracted ray $g$ and
thread-aligned segments $h_n$ of length $\mathrm{len}(\varphi(n))$ ending at $x_{\varphi(n)}$
achieve the exact $(k, k + 2M)$ constants without the $+ 1/k$ endpoint penalty. -/
theorem sequenceVsRayLemma_eq {k M : ℝ} {x₀ : X} {x : ℕ → X}
    {gseq : ℕ → ℕ → X} {len : ℕ → ℕ}
    (hcov : ∀ S : Set X, Bornology.IsBounded S →
      ∃ 𝒰 : Finset (Set X), S ⊆ ⋃ U ∈ 𝒰, U ∧ ∀ U ∈ 𝒰, ∀ u ∈ U, ∀ v ∈ U, dist u v < M)
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop)
    (hg : ∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n))
    (hstart : ∀ n : ℕ, gseq n 1 = x₀)
    (hend : ∀ n : ℕ, gseq n (len n) = x n) :
    ∃ (g : ℕ → X) (φ : ℕ → ℕ) (hseq : ℕ → ℕ → X),
      StrictMono φ ∧
      g 1 = x₀ ∧
      IsIntegralQuasiGeodesicRay k (k + 2 * M) g ∧
      BoundedlyApproachesWith k M (fun n ↦ gseq (φ n)) (fun n ↦ len (φ n)) g ∧
      (∀ n : ℕ, IsIntegralQuasiGeodesicSeg k (k + 2 * M) (len (φ n)) (hseq n)) ∧
      (∀ n : ℕ, hseq n 1 = x₀) ∧
      (∀ n : ℕ, hseq n (len (φ n)) = x (φ n)) ∧
      (∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, (len (φ n), hseq n) ∈ qgThread x₀ k (k + 2 * M) g m) := by
  obtain ⟨g, φ, hM, hφ_strict, hg1, hlen_ge, hdist_lt, hbd_app⟩ :=
    sequenceVsRay_extract hcov hx hg hstart hend
  let hseq : ℕ → ℕ → X := fun n i ↦ if i ≤ n then g i else gseq (φ n) i
  have hseq_seg : ∀ n : ℕ,
      IsIntegralQuasiGeodesicSeg k (k + 2 * M) (len (φ n)) (hseq n) := fun n ↦
    isIntegralQuasiGeodesicSeg_of_approx hM.le (hg (φ n)) fun i hi ↦ by
      dsimp only [hseq]; split_ifs with hin
      · rw [dist_comm]; exact (hdist_lt i hi.1 n (by omega)).le
      · simp [hM.le]
  have h1 : ∀ n, hseq n 1 = x₀ := fun n ↦ by
    dsimp only [hseq]; split_ifs; exacts [hg1, hstart (φ n)]
  refine ⟨g, φ, hseq, hφ_strict, hg1, hbd_app.isIntegralQuasiGeodesicRay, hbd_app, hseq_seg,
    h1, fun n ↦ ?_, fun m ↦ ⟨m, fun n hn ↦ ?_⟩⟩
  · have hlt := hlen_ge n; simp [hseq, show ¬ (len (φ n) ≤ n) by omega, hend (φ n)]
  · have hlt := hlen_ge n
    exact ⟨⟨hseq_seg n, h1 n⟩, by omega, fun i hi him ↦ by simp [hseq, show i ≤ n by omega]⟩

/-- **Sequence vs. Ray Lemma (discrete proper form)**: in a discrete proper metric space,
bounded sets are finite, so diagonalization yields exact pointwise stabilization
`gseq (φ n) i = g i` and preserves the exact $(k, k)$ constants for both $g$ and
$g_{\varphi(n)}$. -/
theorem sequenceVsRayLemma_discrete_proper {Y : Type*} [MetricSpace Y] [DiscreteTopology Y]
    [ProperSpace Y] {k : ℝ} {x₀ : Y} {x : ℕ → Y} {gseq : ℕ → ℕ → Y} {len : ℕ → ℕ}
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop)
    (hg : ∀ n : ℕ, IsIntegralQuasiGeodesicSeg k k (len n) (gseq n))
    (hstart : ∀ n : ℕ, gseq n 1 = x₀)
    (hend : ∀ n : ℕ, gseq n (len n) = x n) :
    ∃ (g : ℕ → Y) (φ : ℕ → ℕ),
      StrictMono φ ∧
      g 1 = x₀ ∧
      IsIntegralQuasiGeodesicRay k k g ∧
      (∀ C : ℝ, 0 < C → BoundedlyApproachesWith k C (fun n ↦ gseq (φ n)) (fun n ↦ len (φ n)) g) ∧
      (∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, (len (φ n), gseq (φ n)) ∈ qgThread x₀ k k g m) := by
  have hk1 : 1 ≤ k := (hg 0).one_le
  have hlen_top := tendsto_len_of_tendsto_dist hx hg hstart hend
  let P : ℕ → Set ℕ → Prop := fun m B ↦ ∃ y : Y, ∀ n ∈ B, m ≤ len n ∧ gseq n m = y
  obtain ⟨S, φ, hφ_strict, hS_P, hφ_mem⟩ := exists_diag_subseq_of_pred P fun m hm A hA ↦ by
    have hB_fin : (closedBall x₀ (k * (m : ℝ))).Finite :=
      (isCompact_closedBall x₀ (k * (m : ℝ))).finite_of_discrete
    obtain ⟨y, -, hfib⟩ := exists_eq_infinite_fiber (infinite_inter_len_ge hA hlen_top m) hB_fin
      (fun n ↦ gseq n m) fun n hn ↦ mem_closedBall_of_seg hg hstart hm hn.2
    exact ⟨{n ∈ {n ∈ A | m ≤ len n} | gseq n m = y}, hfib, fun _ hn ↦ hn.1.1, y,
      fun _ hn ↦ ⟨hn.1.2, hn.2⟩⟩
  let g : ℕ → Y := fun m ↦ gseq (φ (m - 1)) m
  have hg_eq : ∀ m ≥ 1, ∀ n : ℕ, m ≤ n + 1 → gseq (φ n) m = g m := fun m hm n hmn ↦ by
    obtain ⟨y, hy⟩ := hS_P m hm
    exact (hy _ (hφ_mem m n hm hmn)).2.trans (hy _ (hφ_mem m (m - 1) hm (by omega))).2.symm
  have hlen_ge : ∀ n : ℕ, n + 1 ≤ len (φ n) := fun n ↦
    ((hS_P (n + 1) (by omega)).choose_spec (φ n) (hφ_mem (n + 1) n (by omega) le_rfl)).1
  have hray : IsIntegralQuasiGeodesicRay k k g := ⟨hk1, by positivity, fun i hi j hj ↦ by
    let n : ℕ := max i j
    have hil : i ≤ len (φ n) := (le_max_left i j).trans ((Nat.le_succ n).trans (hlen_ge n))
    have hjl : j ≤ len (φ n) := (le_max_right i j).trans ((Nat.le_succ n).trans (hlen_ge n))
    rw [← hg_eq i hi n (by omega), ← hg_eq j hj n (by omega)]
    exact ⟨(hg (φ n)).le_dist hi hil hj hjl, (hg (φ n)).dist_le hi hil hj hjl⟩⟩
  have hbd_app : ∀ C : ℝ, 0 < C →
      BoundedlyApproachesWith k C (fun n ↦ gseq (φ n)) (fun n ↦ len (φ n)) g := fun C hC ↦
    ⟨hC, tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun n hn ↦ hn.trans ((Nat.le_succ n).trans
      (hlen_ge n))⟩, fun n ↦ hg (φ n), fun m hm ↦ ⟨m - 1, fun n hn i hi him ↦ by
      dsimp only; rw [hg_eq i hi n (by omega), dist_self]; exact hC⟩⟩
  refine ⟨g, φ, hφ_strict, by simp [g, hstart], hray, hbd_app, fun m ↦ ⟨m, fun n hn ↦ ?_⟩⟩
  exact ⟨⟨hg (φ n), hstart (φ n)⟩, hn.trans ((Nat.le_succ n).trans (hlen_ge n)),
    fun i hi him ↦ hg_eq i hi n (by omega)⟩

end SequenceVsRay

/-! ### Existence of Geodesic Rays in Proper Geodesic Spaces -/

section ExistenceOfGeodesicRays

/-- **Existence of Geodesic Rays**: in a proper geodesic metric space, every sequence $(x_n)$
diverging from a basepoint $x_0$ admits a subsequence $(x_{\varphi(n)})$, an isometric geodesic ray
$\gamma : \mathbb{R} \to X$ starting at $\gamma(0) = x_0$, and integral $(1, 1)$-quasi-geodesic
segments from $x_0$ to $x_{\varphi(n)}$ that boundedly approach the $(1, 0)$-integral
quasi-geodesic ray $i \mapsto \gamma(i - 1)$ with constant $C = 1$. -/
theorem exists_isGeodesicRay_boundedlyApproached {X : Type*} [MetricSpace X] [ProperSpace X]
    [IsGeodesicSpace X] {x₀ : X} {x : ℕ → X}
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop) :
    ∃ (γ : ℝ → X) (φ : ℕ → ℕ) (gseq : ℕ → ℕ → X) (len : ℕ → ℕ),
      StrictMono φ ∧
      γ 0 = x₀ ∧
      IsGeodesicRay γ ∧
      IsIntegralQuasiGeodesicRay 1 0 (fun i ↦ γ ((i : ℝ) - 1)) ∧
      (∀ n : ℕ, gseq n 1 = x₀) ∧
      (∀ n : ℕ, gseq n (len n) = x (φ n)) ∧
      BoundedlyApproachesWith 1 1 gseq len (fun i ↦ γ ((i : ℝ) - 1)) ∧
      BoundedlyApproaches 1 gseq len (fun i ↦ γ ((i : ℝ) - 1)) := by
  classical
  choose σ hσ using fun n : ℕ ↦ IsGeodesicSpace.exists_isGeodesicSegment x₀ (x n)
  let L : ℕ → ℝ := fun n ↦ dist x₀ (x n)
  let γn : ℕ → ℝ → X := fun n t ↦ if L n = 0 then x₀ else σ n (t / L n)
  have hγn0 : ∀ n, γn n 0 = x₀ := fun n ↦ by
    dsimp only [γn]; split_ifs; exacts [rfl, by rw [zero_div, (hσ n).source]]
  have hγn_dist : ∀ n {s t : ℝ}, 0 ≤ s → s ≤ L n → 0 ≤ t → t ≤ L n →
      dist (γn n s) (γn n t) = |s - t| := by
    intro n s t hs0 hsL ht0 htL
    by_cases hL0 : L n = 0
    · simp [γn, hL0, le_antisymm (hsL.trans hL0.le) hs0, le_antisymm (htL.trans hL0.le) ht0]
    · have hLpos : 0 < L n := lt_of_le_of_ne dist_nonneg (Ne.symm hL0)
      simp only [γn, hL0, ↓reduceIte]
      rw [(hσ n).dist_eq _ ⟨div_nonneg hs0 hLpos.le, (div_le_one hLpos).2 hsL⟩
        _ ⟨div_nonneg ht0 hLpos.le, (div_le_one hLpos).2 htL⟩]
      change |s / L n - t / L n| * L n = |s - t|
      rw [← sub_div, abs_div, abs_of_nonneg hLpos.le, div_mul_cancel₀ _ hLpos.ne']
  obtain ⟨φ₀, hφ₀_strict, hφ₀_L⟩ := exists_strictMono_le_of_tendsto_atTop hx
  let γn' : ℕ → ℝ → X := fun n ↦ γn (φ₀ n)
  let q : ℕ → ℝ := fun m ↦ (m.unpair.1 : ℝ) / ((m.unpair.2 : ℝ) + 1)
  have hq0 : ∀ m : ℕ, 0 ≤ q m := fun m ↦ by positivity
  have hstep_sub : ∀ (m : ℕ) (prev : {f : ℕ → ℕ // StrictMono f}),
      ∃ (z : X) (α : ℕ → ℕ), StrictMono α ∧
        Tendsto (fun n ↦ γn' (prev.1 (⌈q m⌉₊ + α n)) (q m)) atTop (𝓝 z) := by
    intro m prev; set N : ℕ := ⌈q m⌉₊
    have hball : ∀ n : ℕ, γn' (prev.1 (N + n)) (q m) ∈ closedBall x₀ (q m) := fun n ↦ by
      have hq_le : q m ≤ L (φ₀ (prev.1 (N + n))) := (Nat.le_ceil (q m)).trans
        ((Nat.cast_le.2 ((Nat.le_add_right N n).trans (prev.2.id_le (N + n)))).trans (hφ₀_L _))
      rw [mem_closedBall, dist_comm, ← hγn0 (φ₀ (prev.1 (N + n))),
        hγn_dist (φ₀ (prev.1 (N + n))) le_rfl (le_trans (Nat.cast_nonneg _) (hφ₀_L _))
          (hq0 m) hq_le, zero_sub, abs_neg, abs_of_nonneg (hq0 m)]
    obtain ⟨z, _, α, hα_strict, hz⟩ := (isCompact_closedBall x₀ (q m)).tendsto_subseq hball
    exact ⟨z, α, hα_strict, hz⟩
  let step : ℕ → {f : ℕ → ℕ // StrictMono f} → {f : ℕ → ℕ // StrictMono f} × X := fun m prev ↦
    let hex := hstep_sub m prev
    (⟨fun n ↦ prev.1 (⌈q m⌉₊ + Classical.choose (Classical.choose_spec hex) n),
      prev.2.comp ((strictMono_nat_of_lt_succ fun _ ↦ by omega).comp
        (Classical.choose_spec (Classical.choose_spec hex)).1)⟩, Classical.choose hex)
  let state : ℕ → {f : ℕ → ℕ // StrictMono f} × X :=
    Nat.rec (⟨id, strictMono_id⟩, x₀) (fun m acc ↦ step m acc.1)
  let ψ : ℕ → ℕ → ℕ := fun m ↦ (state m).1.1; let z : ℕ → X := fun m ↦ (state m).2
  have hψ_strict : ∀ m, StrictMono (ψ m) := fun m ↦ (state m).1.2
  have hz_lim : ∀ m : ℕ, Tendsto (fun n ↦ γn' (ψ (m + 1) n) (q m)) atTop (𝓝 (z (m + 1))) :=
    fun m ↦ (Classical.choose_spec (Classical.choose_spec (hstep_sub m (state m).1))).2
  have hψ_factor : ∀ m d : ℕ, ∃ β : ℕ → ℕ, StrictMono β ∧ ∀ n, ψ (m + d) n = ψ m (β n) := by
    intro m d; induction d with
    | zero => exact ⟨id, strictMono_id, fun _ ↦ rfl⟩
    | succ d ih =>
      obtain ⟨β, hβ_strict, hβ_eq⟩ := ih
      let hex := hstep_sub (m + d) (state (m + d)).1
      refine ⟨fun n ↦ β (⌈q (m + d)⌉₊ + Classical.choose (Classical.choose_spec hex) n),
        hβ_strict.comp ((strictMono_nat_of_lt_succ fun _ ↦ by omega).comp
          (Classical.choose_spec (Classical.choose_spec hex)).1), fun n ↦ ?_⟩
      change (step (m + d) (state (m + d)).1).1.1 n =
        ψ m (β (⌈q (m + d)⌉₊ + Classical.choose (Classical.choose_spec hex) n))
      rw [← hβ_eq]
  let φ₁ : ℕ → ℕ := fun n ↦ ψ n n
  have hφ₁_strict : StrictMono φ₁ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨β, hβ_strict, hβ_eq⟩ := hψ_factor n 1
    change ψ n n < ψ (n + 1) (n + 1); rw [hβ_eq (n + 1)]
    exact hψ_strict n (lt_of_lt_of_le (Nat.lt_succ_self n) (hβ_strict.id_le (n + 1)))
  let φ : ℕ → ℕ := fun n ↦ φ₀ (φ₁ n)
  have hφ_strict : StrictMono φ := hφ₀_strict.comp hφ₁_strict
  have hφ₁_lim : ∀ m : ℕ, Tendsto (fun n ↦ γn' (φ₁ n) (q m)) atTop (𝓝 (z (m + 1))) := by
    intro m
    let f : ℕ → ℕ := fun n ↦ Classical.choose (hψ_factor (m + 1) n) (m + 1 + n)
    have hf_top : Tendsto f atTop atTop := tendsto_atTop_atTop.2 fun K ↦ ⟨K, fun n hn ↦ by
      have hle := (Classical.choose_spec (hψ_factor (m + 1) n)).1.id_le (m + 1 + n)
      change m + 1 + n ≤ f n at hle; omega⟩
    have htail : Tendsto (fun n ↦ γn' (φ₁ (n + (m + 1))) (q m)) atTop (𝓝 (z (m + 1))) := by
      have hf_eq : ∀ n, φ₁ (n + (m + 1)) = ψ (m + 1) (f n) := fun n ↦ by
        rw [add_comm n (m + 1)]; exact (Classical.choose_spec (hψ_factor (m + 1) n)).2 (m + 1 + n)
      simp_rw [hf_eq]; exact (hz_lim m).comp hf_top
    exact (tendsto_add_atTop_iff_nat (m + 1) (f := fun k ↦ γn' (φ₁ k) (q m))).mp htail
  have hz_dist : ∀ m₁ m₂ : ℕ, dist (z (m₁ + 1)) (z (m₂ + 1)) = |q m₁ - q m₂| := by
    intro m₁ m₂; have hlim := (hφ₁_lim m₁).dist (hφ₁_lim m₂)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_natCast_atTop_atTop.comp hφ₁_strict.tendsto_atTop).eventually_ge_atTop
        (max (q m₁) (q m₂)))
    have hev : ∀ᶠ n in atTop,
        |q m₁ - q m₂| = dist (γn' (φ₁ n) (q m₁)) (γn' (φ₁ n) (q m₂)) :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ (hγn_dist (φ n) (hq0 m₁)
        (((le_max_left _ _).trans (hN n hn)).trans (hφ₀_L (φ₁ n)))
        (hq0 m₂) (((le_max_right _ _).trans (hN n hn)).trans (hφ₀_L (φ₁ n)))).symm⟩
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)
  let approx : ℝ → ℕ → ℕ := fun t j ↦ Nat.pair ⌊t * ((j : ℝ) + 1)⌋₊ j
  have happrox_dist : ∀ {t : ℝ}, 0 ≤ t → ∀ j : ℕ, |q (approx t j) - t| ≤ 1 / ((j : ℝ) + 1) := by
    intro t ht j
    have hq_eq : q (approx t j) = (⌊t * ((j : ℝ) + 1)⌋₊ : ℝ) / ((j : ℝ) + 1) := by
      simp [q, approx, Nat.unpair_pair]
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [hq_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hj_pos).2
      (Nat.floor_le (mul_nonneg ht hj_pos.le)))), sub_le_iff_le_add, ← add_div, le_div_iff₀ hj_pos]
    linarith [Nat.lt_floor_add_one (t * ((j : ℝ) + 1))]
  have happrox_lim : ∀ {t : ℝ}, 0 ≤ t → Tendsto (fun j ↦ q (approx t j)) atTop (𝓝 t) :=
    fun ht ↦ tendsto_iff_dist_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun _ ↦ dist_nonneg) fun j ↦ by simpa only [Real.dist_eq] using happrox_dist ht j)
  have happrox_cauchy : ∀ {t : ℝ}, 0 ≤ t → CauchySeq (fun j ↦ z (approx t j + 1)) := by
    intro t ht; refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun j hj k hk ↦ ?_⟩; rw [hz_dist]
    have hle : ∀ r ≥ N, 1 / ((r : ℝ) + 1) < ε / 2 := fun r hr ↦ lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hr)) hN
    have htri := abs_sub_le (q (approx t j)) t (q (approx t k))
    rw [abs_sub_comm t (q (approx t k))] at htri
    linarith [happrox_dist ht j, happrox_dist ht k, hle j hj, hle k hk]
  have hγ_ex : ∀ t : ℝ, ∃ w : X,
      (0 ≤ t → Tendsto (fun j ↦ z (approx t j + 1)) atTop (𝓝 w)) := fun t ↦ by
    by_cases ht : 0 ≤ t
    · obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (happrox_cauchy ht); exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨x₀, fun h ↦ absurd h ht⟩
  let γ : ℝ → X := fun t ↦ if t = 0 then x₀ else Classical.choose (hγ_ex t)
  have hγ_lim : ∀ {t : ℝ}, 0 ≤ t → Tendsto (fun j ↦ z (approx t j + 1)) atTop (𝓝 (γ t)) := by
    intro t ht; by_cases ht0 : t = 0
    · subst ht0
      have hconst : ∀ j : ℕ, z (approx 0 j + 1) = x₀ := fun j ↦ tendsto_nhds_unique
        (hφ₁_lim (approx 0 j)) (by simp [q, approx, Nat.unpair_pair, γn', hγn0])
      simp only [γ, ↓reduceIte, hconst, tendsto_const_nhds]
    · simp only [γ, ht0, ↓reduceIte]; exact Classical.choose_spec (hγ_ex t) ht
  have hγ_dist : IsGeodesicRay γ := fun s hs t ht ↦ by
    have hlim1 := (hγ_lim hs).dist (hγ_lim ht)
    rw [show (fun j ↦ dist (z (approx s j + 1)) (z (approx t j + 1))) =
      fun j ↦ |q (approx s j) - q (approx t j)| from funext fun _ ↦ hz_dist _ _] at hlim1
    exact tendsto_nhds_unique hlim1 ((happrox_lim hs).sub (happrox_lim ht)).abs
  have hγ_pt : ∀ {t : ℝ}, 0 ≤ t → Tendsto (fun n ↦ γn (φ n) t) atTop (𝓝 (γ t)) := by
    intro t ht; refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
    have hqj_close : |q (approx t j) - t| < ε / 3 := lt_of_le_of_lt (happrox_dist ht j)
      (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj)
    have hz_close : dist (z (approx t j + 1)) (γ t) ≤ |q (approx t j) - t| := by
      have hlim1 := (tendsto_const_nhds (x := z (approx t j + 1))).dist (hγ_lim ht)
      rw [show (fun k ↦ dist (z (approx t j + 1)) (z (approx t k + 1))) =
        fun k ↦ |q (approx t j) - q (approx t k)| from funext fun _ ↦ hz_dist _ _] at hlim1
      exact (tendsto_nhds_unique hlim1
        ((tendsto_const_nhds (x := q (approx t j))).sub (happrox_lim ht)).abs).le
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      ((tendsto_natCast_atTop_atTop.comp hφ₁_strict.tendsto_atTop).eventually_ge_atTop
        (max t (q (approx t j))))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hφ₁_lim (approx t j)) (ε / 3) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hL1 := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hd1 := hγn_dist (φ n) ht (((le_max_left _ _).trans hL1).trans (hφ₀_L (φ₁ n)))
      (hq0 _) (((le_max_right _ _).trans hL1).trans (hφ₀_L (φ₁ n)))
    have hd2 := hN₂ n ((le_max_right N₁ N₂).trans hn)
    have htri := dist_triangle4 (γn (φ n) t) (γn (φ n) (q (approx t j)))
      (z (approx t j + 1)) (γ t)
    rw [hd1, abs_sub_comm] at htri; linarith
  let len : ℕ → ℕ := fun n ↦ ⌊L (φ n)⌋₊ + 2
  let gseq : ℕ → ℕ → X := fun n ↦ geodesicDiscretize (σ (φ n)) x₀ (x (φ n))
  have hgseq_spec : ∀ n, IsIntegralQuasiGeodesicSeg 1 1 (len n) (gseq n) ∧
      gseq n 1 = x₀ ∧ gseq n (len n) = x (φ n) := fun n ↦
    isIntegralQuasiGeodesicSeg_geodesicDiscretize (hσ (φ n))
  have hbd_app : BoundedlyApproachesWith 1 1 gseq len (fun i ↦ γ ((i : ℝ) - 1)) := by
    refine ⟨zero_lt_one, tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun n hn ↦ ?_⟩,
      fun n ↦ (hgseq_spec n).1, fun m hm ↦ ?_⟩
    · have hN_fl : N ≤ ⌊L (φ n)⌋₊ := Nat.le_floor ((Nat.cast_le.2 (hn.trans
        (hφ₁_strict.id_le n))).trans (hφ₀_L (φ₁ n)))
      dsimp only [len]; omega
    · have hpt_i : ∀ i : ℕ, ∃ N : ℕ,
          (1 ≤ i → ∀ n ≥ N, dist (γn (φ n) ((i : ℝ) - 1)) (γ ((i : ℝ) - 1)) < 1) := fun i ↦ by
        by_cases hi : 1 ≤ i
        · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
            (hγ_pt (sub_nonneg.2 (by exact_mod_cast hi : (1 : ℝ) ≤ (i : ℝ)))) 1 zero_lt_one
          exact ⟨N, fun _ n hn ↦ hN n hn⟩
        · exact ⟨0, fun h ↦ absurd h hi⟩
      choose N_i hN_i using hpt_i
      refine ⟨max ((Finset.Icc 1 m).sup N_i) m, fun n hn i hi him ↦ ?_⟩
      have hm_le : (m : ℝ) ≤ L (φ n) := (Nat.cast_le.2 ((le_max_right _ m).trans
        (hn.trans (hφ₁_strict.id_le n)))).trans (hφ₀_L (φ₁ n))
      have hL_pos : dist x₀ (x (φ n)) ≠ 0 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        change (m : ℝ) ≤ dist x₀ (x (φ n)) at hm_le; linarith
      have hi_fl : i ≤ ⌊dist x₀ (x (φ n))⌋₊ + 1 := by
        have : m ≤ ⌊dist x₀ (x (φ n))⌋₊ := Nat.le_floor hm_le; omega
      have heq : gseq n i = γn (φ n) ((i : ℝ) - 1) := by
        dsimp only [gseq, geodesicDiscretize, γn, L]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL_pos,
          ite_eq_left_iff.mpr fun h ↦ absurd hi_fl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hL_pos]
      rw [heq]
      exact hN_i i hi n ((Finset.le_sup (Finset.mem_Icc.2 ⟨hi, him⟩)).trans
        ((le_max_left _ m).trans hn))
  exact ⟨γ, φ, gseq, len, hφ_strict, by simp [γ], hγ_dist, hγ_dist.isIntegralQuasiGeodesicRay,
    fun n ↦ (hgseq_spec n).2.1, fun n ↦ (hgseq_spec n).2.2, hbd_app, hbd_app.boundedlyApproaches⟩

/-- Every diverging sequence $(x_n)$ from $x_0$ in a proper geodesic metric space extracts an
isometric geodesic ray $\gamma : \mathbb{R} \to X$ starting at $\gamma(0) = x_0$. -/
theorem exists_isGeodesicRay_of_tendsto_dist {X : Type*} [MetricSpace X] [ProperSpace X]
    [IsGeodesicSpace X] (x₀ : X) {x : ℕ → X}
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop) :
    ∃ γ : ℝ → X, γ 0 = x₀ ∧ IsGeodesicRay γ := by
  obtain ⟨γ, _, _, _, _, hγ0, hγ, -⟩ := exists_isGeodesicRay_boundedlyApproached hx
  exact ⟨γ, hγ0, hγ⟩

/-- Every unbounded proper geodesic metric space contains an isometric geodesic ray starting at
any basepoint $x_0 \in X$. -/
theorem exists_isGeodesicRay_of_not_boundedSpace {X : Type*} [MetricSpace X] [ProperSpace X]
    [IsGeodesicSpace X] (hunb : ¬ Bornology.IsBounded (Set.univ : Set X)) (x₀ : X) :
    ∃ γ : ℝ → X, γ 0 = x₀ ∧ IsGeodesicRay γ := by
  have hx : ∀ n : ℕ, ∃ y : X, (n : ℝ) ≤ dist x₀ y := fun n ↦ by
    by_contra! hle
    refine hunb (isBounded_iff.2 ⟨2 * (n : ℝ), fun u _ v _ ↦ ?_⟩)
    have htri := dist_triangle u x₀ v; rw [dist_comm u x₀] at htri
    linarith [(hle u).le, (hle v).le]
  choose x hxn using hx
  exact exists_isGeodesicRay_of_tendsto_dist x₀ (tendsto_atTop_mono hxn tendsto_natCast_atTop_atTop)

/-- Every diverging sequence $(x_n)$ from $x_0$ in a complete, locally compact length space
admits an isometric geodesic ray starting at $x_0$. -/
theorem exists_isGeodesicRay_of_isLengthSpace {X : Type*} [MetricSpace X] [CompleteSpace X]
    [LocallyCompactSpace X] [IsLengthSpace X] (x₀ : X) {x : ℕ → X}
    (hx : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop) :
    ∃ γ : ℝ → X, γ 0 = x₀ ∧ IsGeodesicRay γ := by
  have hhr := IsLengthSpace.hopf_rinow (X := X)
  have : ProperSpace X := hhr.1
  have : IsGeodesicSpace X := hhr.2
  exact exists_isGeodesicRay_of_tendsto_dist x₀ hx

end ExistenceOfGeodesicRays

end Metric
