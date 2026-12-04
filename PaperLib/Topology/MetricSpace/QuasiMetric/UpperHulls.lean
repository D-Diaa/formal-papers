module

public import PaperLib.Topology.MetricSpace.QuasiMetric.HyperconvexHull
public import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity

import Mathlib.Analysis.Real.Cardinality

/-!
# Coordinatewise Upper $q$-Hyperconvexity and Bi-Unbounded Real Hulls

This module establishes $q$-hyperconvexity of the coordinatewise upper $T_0$-quasi-metric spaces
$(\mathrm{Fin}\,n \to \mathbb{R}, u_n)$ and $(\mathbb{R} \times \mathbb{R}, u_{\times})$, proves
$c$-crowdedness of $\mathrm{Fin}\,n \to \mathbb{R}$ for $n > 0$ together with compact-subspace
$q$-plasticity and dense $q$-rigidity for `Metric.upperQuasiMetricPi`, and gives the explicit
minimal-pair classification and minimal-pair $q$-hyperconvex hull identification
$(\mathbb{R}, u) \simeq Q(A, u|_A)$ for arbitrary bi-unbounded subsets $A \subseteq \mathbb{R}$,
yielding bicomplete $q$-plastic and Euclidean-dense $q$-rigid subspaces of $(\mathbb{R}, u)$ whose
$q$-hyperconvex hulls fail to be $q$-plastic.

## Main declarations

- `Metric.isQHyperconvex_upperQuasiMetricPi`, `Metric.upperQuasiMetricProdEquivPiTwo`,
  `Metric.isQHyperconvex_upperQuasiMetricProd`: $q$-hyperconvexity of coordinatewise upper spaces
  `Fin n → ℝ` and `ℝ × ℝ`, linked by a directed isometric equivalence.
- `Metric.isCCrowded_pi_real`, `Metric.isQPlastic_restrict_upperQuasiMetricPi_of_isCompact`,
  `Metric.exists_dense_isQRigid_upperQuasiMetricPi`: $c$-crowdedness of `Fin n → ℝ` for $n > 0$,
  $q$-plasticity of compact subspaces of `(Fin n → ℝ, upperQuasiMetricPi n)`, and existence of
  Euclidean-dense $q$-rigid subspaces.
- `Metric.nonempty_of_not_bddAbove`, `Metric.isTightExtension_upperQuasiMetric_of_not_bdd`,
  `Metric.hullEquivUpperQuasiMetric`, `Metric.eq_hullEquivUpperQuasiMetric_of_apply_coe`:
  nonemptiness of unbounded-above real subsets, tightness of `(A, u|_A) ↪ (ℝ, u)` for bi-unbounded
  $A \subseteq \mathbb{R}$, and unique directed isometric equivalence with `QuasiHyperconvexHull`.
- `Metric.upperLineAmplePair`, `Metric.isMinimalAmplePair_upperLineAmplePair`,
  `Metric.upperLineParam`, `Metric.bddAbove_range_upperLineParam`,
  `Metric.upperLineParam_hullEquivUpperQuasiMetric`,
  `Metric.hullEquivUpperQuasiMetric_upperLineParam`,
  `Metric.isMinimalAmplePair_restrict_upperQuasiMetric_iff`: explicit one-parameter classification
  of minimal ample pairs on bi-unbounded subsets $A \subseteq \mathbb{R}$ and explicit inverse
  parameter recovery $f \mapsto \sup_{y \in A} (y - f_1(y))$.
- `Metric.not_isQPlastic_hullDist_upperQuasiMetricInt`,
  `Metric.exists_dense_isQRigid_and_not_isQPlastic_hull_upperQuasiMetric`: failure of
  $q$-plasticity on the $q$-hyperconvex hull of $(\mathbb{Z}, u_{\mathbb{Z}})$ and on the
  $q$-hyperconvex hull of a Euclidean-dense $q$-rigid subspace of $(\mathbb{R}, u)$.
-/

public section

open Function Set
open scoped Cardinal

open Metric

namespace PaperLib.Metric

/-! ### $q$-Hyperconvexity of Coordinatewise Upper Quasi-Metric Spaces -/

section UpperPiHyperconvexity

/-- For every $n \in \mathbb{N}$, the coordinatewise upper $T_0$-quasi-metric space
$(\mathrm{Fin}\,n \to \mathbb{R}, u_n)$ is $q$-hyperconvex. -/
theorem isQHyperconvex_upperQuasiMetricPi (n : ℕ) :
    IsQHyperconvex (upperQuasiMetricPi n) := by
  rw [isQHyperconvex_iff]
  intro I x r s hr hs hcompat
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    have hcoord : ∀ i j : I, ∀ k : Fin n, x j k - s j ≤ x i k + r i := fun i j k ↦ by
      have hle : max (x j k - x i k) 0 ≤ upperQuasiMetricPi n (x i) (x j) := by
        rw [upperQuasiMetricPi_apply]
        exact (Finset.le_fold_max _).mpr (Or.inr ⟨k, Finset.mem_univ k, le_rfl⟩)
      linarith [le_max_left (x j k - x i k) 0, hle, hcompat i j]
    have hbdd : ∀ k : Fin n, BddAbove (Set.range fun j : I ↦ x j k - s j) := fun k ↦
      ⟨x i₀ k + r i₀, Set.forall_mem_range.mpr fun j ↦ hcoord i₀ j k⟩
    let w : Fin n → ℝ := fun k ↦ ⨆ j : I, (x j k - s j)
    refine ⟨w, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_inter_iff, mem_closedForwardBall, mem_closedBackwardBall,
      upperQuasiMetricPi_apply, upperQuasiMetricPi_apply]
    have : Nonempty I := ⟨i⟩
    refine ⟨(Finset.fold_max_le _).mpr ⟨hr i, fun k _ ↦ ?_⟩,
      (Finset.fold_max_le _).mpr ⟨hs i, fun k _ ↦ ?_⟩⟩
    · have hw_le : w k ≤ x i k + r i := ciSup_le fun j ↦ hcoord i j k
      exact max_le (by linarith) (hr i)
    · have hle_w : x i k - s i ≤ w k := le_ciSup (hbdd k) i
      exact max_le (by linarith) (hs i)
  · exact ⟨fun _ ↦ 0, Set.mem_iInter.mpr fun i ↦ False.elim (hI ⟨i⟩)⟩

/-- Canonical directed isometric equivalence between $(\mathbb{R} \times \mathbb{R}, u_{\times})$
and $(\mathrm{Fin}\,2 \to \mathbb{R}, u_2)$. -/
@[expose]
def upperQuasiMetricProdEquivPiTwo :
    QuasiMetricEquiv upperQuasiMetricProd (upperQuasiMetricPi 2) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun x := (x 0, x 1)
  left_inv p := by ext <;> simp
  right_inv x := by
    ext ⟨i, hi⟩
    rcases i with _ | _ | i
    · rfl
    · rfl
    · omega
  map_dist' p q := by
    refine le_antisymm ?_ ?_
    · rw [upperQuasiMetricPi_apply, upperQuasiMetricProd_apply, Finset.fold_max_le]
      refine ⟨(le_max_right _ _).trans (le_max_left _ _), fun ⟨i, hi⟩ _ ↦ ?_⟩
      rcases i with _ | _ | i
      · exact le_max_left _ _
      · exact le_max_right _ _
      · omega
    · rw [upperQuasiMetricProd_apply, upperQuasiMetricPi_apply]
      exact max_le
        ((Finset.le_fold_max _).mpr (Or.inr ⟨0, Finset.mem_univ 0, le_rfl⟩))
        ((Finset.le_fold_max _).mpr (Or.inr ⟨1, Finset.mem_univ 1, le_rfl⟩))

@[simp, grind =]
theorem upperQuasiMetricProdEquivPiTwo_apply (p : ℝ × ℝ) (i : Fin 2) :
    upperQuasiMetricProdEquivPiTwo p i = if i = 0 then p.1 else p.2 := rfl

@[simp, grind =]
theorem upperQuasiMetricProdEquivPiTwo_symm_apply (x : Fin 2 → ℝ) :
    upperQuasiMetricProdEquivPiTwo.symm x = (x 0, x 1) := rfl

/-- The product upper $T_0$-quasi-metric space $(\mathbb{R} \times \mathbb{R}, u_{\times})$ is
$q$-hyperconvex. -/
theorem isQHyperconvex_upperQuasiMetricProd : IsQHyperconvex upperQuasiMetricProd :=
  upperQuasiMetricProdEquivPiTwo.isQHyperconvex_iff.mpr (isQHyperconvex_upperQuasiMetricPi 2)

end UpperPiHyperconvexity

/-! ### $c$-Crowdedness, Compact $q$-Plasticity, and Dense $q$-Rigidity on $(\mathbb{R}^n, u_n)$ -/

section UpperPiPlasticityAndRigidity

/-- For every $n > 0$, the coordinate space $\mathrm{Fin}\,n \to \mathbb{R}$ is $c$-crowded. -/
theorem isCCrowded_pi_real {n : ℕ} (hn : 0 < n) : IsCCrowded (Fin n → ℝ) := by
  rw [isCCrowded_iff]
  intro U hUo ⟨x₀, hx₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hr_lt : r < ε := half_lt_self hε
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun k : Fin n ↦ Set.Icc (x₀ k - r) (x₀ k + r)
  refine ⟨K, fun y hy ↦ hball ?_, isCompact_univ_pi fun _ ↦ isCompact_Icc, fun hcnt ↦ ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k
    have hyk : y k ∈ Set.Icc (x₀ k - r) (x₀ k + r) := hy k (Set.mem_univ k)
    rw [Set.mem_Icc] at hyk
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · let k₀ : Fin n := ⟨0, hn⟩
    let φ : Set.Icc (x₀ k₀ - r) (x₀ k₀ + r) → K := fun t ↦
      ⟨Function.update x₀ k₀ t.1, fun k _ ↦ by
        by_cases hk : k = k₀
        · subst hk; simpa only [Function.update_self] using t.2
        · rw [Function.update_of_ne hk, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩⟩
    have hinj : Injective φ := fun t₁ t₂ h ↦ Subtype.ext <| by
      simpa only [φ, Function.update_self] using congrFun (congrArg Subtype.val h) k₀
    have hle : #↥(Set.Icc (x₀ k₀ - r) (x₀ k₀ + r)) ≤ #↥K := Cardinal.mk_le_of_injective hinj
    have hcnt_le : #↥K ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    have hlt : (Cardinal.aleph0 : Cardinal.{0}) < #↥(Set.Icc (x₀ k₀ - r) (x₀ k₀ + r)) := by
      rw [Cardinal.mk_Icc_real (by linarith : x₀ k₀ - r < x₀ k₀ + r)]
      exact Cardinal.aleph0_lt_continuum
    exact not_le_of_gt hlt (hle.trans hcnt_le)

/-- Restricting `Metric.upperQuasiMetricPi n` to any compact subset
$K \subseteq \mathrm{Fin}\,n \to \mathbb{R}$ yields a $q$-plastic $T_0$-quasi-metric space. -/
theorem isQPlastic_restrict_upperQuasiMetricPi_of_isCompact {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) : IsQPlastic (restrictQuasiMetric (upperQuasiMetricPi n) K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ᵢ Symmetrized (restrictQuasiMetric (upperQuasiMetricPi n) K) :=
    isometryEquivSymmetrized (restrictQuasiMetric (upperQuasiMetricPi n) K) fun a b ↦ by
      rw [Subtype.dist_eq, ← symmetrizeDist_upperQuasiMetricPi_eq_dist n a.1 b.1,
        symmetrizeDist_apply, symmetrizeDist_apply, restrictQuasiMetric_apply,
        restrictQuasiMetric_apply]
  have : CompactSpace (Symmetrized (restrictQuasiMetric (upperQuasiMetricPi n) K)) :=
    e.toHomeomorph.compactSpace
  exact IsQPlastic.of_compactSpace_symmetrized (restrictQuasiMetric (upperQuasiMetricPi n) K)

/-- For every $n > 0$, $(\mathrm{Fin}\,n \to \mathbb{R}, u_n)$ contains a Euclidean-dense $q$-rigid
subspace. -/
theorem exists_dense_isQRigid_upperQuasiMetricPi {n : ℕ} (hn : 0 < n) :
    ∃ A : Set (Fin n → ℝ), Dense A ∧ IsQRigid (restrictQuasiMetric (upperQuasiMetricPi n) A) := by
  let φ : (Fin n → ℝ) ≃ₜ Symmetrized (upperQuasiMetricPi n) :=
    (upperQuasiMetricPiSymmIsometryEquiv n).toHomeomorph
  obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense (Fin n → ℝ)
  have hφD : Dense (φ '' D) := dense_iff_inter_open.mpr fun U hUo ⟨y, hy⟩ ↦
    let ⟨x, hxU, hxD⟩ := dense_iff_inter_open.mp hDdense (φ ⁻¹' U) (hUo.preimage φ.continuous)
      ⟨φ.symm y, by simpa only [Set.mem_preimage, φ.apply_symm_apply] using hy⟩
    ⟨φ x, hxU, x, hxD, rfl⟩
  have : TopologicalSpace.SeparableSpace (Symmetrized (upperQuasiMetricPi n)) :=
    ⟨⟨φ '' D, hDcnt.image φ, hφD⟩⟩
  have hc : IsCCrowded (Symmetrized (upperQuasiMetricPi n)) :=
    (PaperLib.Homeomorph.isCCrowded_iff φ).mp (isCCrowded_pi_real hn)
  obtain ⟨A, hAdense, hArigid⟩ := exists_dense_isQRigid_of_isCCrowded (upperQuasiMetricPi n) hc
  refine ⟨A, Metric.dense_iff.mpr fun x ε hε ↦ ?_, hArigid⟩
  obtain ⟨p, hp_ball, a, haA, rfl⟩ :=
    Metric.dense_iff.mp hAdense (toSymm (upperQuasiMetricPi n) x) ε hε
  refine ⟨a, ?_, haA⟩
  rw [Metric.mem_ball, dist_toSymm, symmetrizeDist_upperQuasiMetricPi_eq_dist] at hp_ball
  exact Metric.mem_ball.mpr hp_ball

end UpperPiPlasticityAndRigidity

/-! ### Minimal-Pair Classification and $q$-Hyperconvex Hull of Bi-Unbounded Real Subsets -/

section BiUnboundedRealHull

/-- Every subset $A \subseteq \mathbb{R}$ that is not bounded above is nonempty. -/
theorem nonempty_of_not_bddAbove {A : Set ℝ} (habove : ¬ BddAbove A) : Nonempty A := by
  obtain ⟨a, ha, -⟩ := not_bddAbove_iff.mp habove 0
  exact ⟨⟨a, ha⟩⟩

/-- For every bi-unbounded subset $A \subseteq \mathbb{R}$, the subtype inclusion
$(A, u|_A) \hookrightarrow (\mathbb{R}, u)$ is a tight extension. -/
theorem isTightExtension_upperQuasiMetric_of_not_bdd {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) :
    IsTightExtension (restrictQuasiMetric upperQuasiMetric A) upperQuasiMetric
      (Subtype.val : A → ℝ) := by
  rw [isTightExtension_iff]
  refine ⟨isQuasiMetricEmbedding_subtypeVal upperQuasiMetric A, fun δ hδ hle heq ↦ ?_⟩
  funext s t
  refine le_antisymm (hle s t) ?_
  rcases le_or_gt t s with hts | hst
  · have hu : upperQuasiMetric s t = 0 := by
      rw [upperQuasiMetric_apply]
      exact max_eq_right (sub_nonpos.mpr hts)
    exact hu ▸ hδ.isPremetric.nonneg s t
  · obtain ⟨a, haA, has⟩ := not_bddBelow_iff.mp hbelow s
    obtain ⟨b, hbA, htb⟩ := not_bddAbove_iff.mp habove t
    have hab : δ a b = b - a := by
      simpa only [upperQuasiMetric_apply, max_eq_left (by linarith : 0 ≤ b - a)] using
        heq ⟨a, haA⟩ ⟨b, hbA⟩
    have has' : δ a s ≤ s - a := by
      simpa only [upperQuasiMetric_apply, max_eq_left (by linarith : 0 ≤ s - a)] using hle a s
    have htb' : δ t b ≤ b - t := by
      simpa only [upperQuasiMetric_apply, max_eq_left (by linarith : 0 ≤ b - t)] using hle t b
    have htri : δ a b ≤ δ a s + δ s t + δ t b := by
      linarith [hδ.triangle a s b, hδ.triangle s t b]
    rw [upperQuasiMetric_apply, max_eq_left (by linarith : 0 ≤ t - s)]
    linarith

/-- Canonical `Metric.QuasiMetricEquiv` identifying $(\mathbb{R}, u)$ with the minimal-pair
$q$-hyperconvex hull $Q(A, u|_A)$ of any bi-unbounded subset $A \subseteq \mathbb{R}$. -/
@[expose]
noncomputable def hullEquivUpperQuasiMetric {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) :
    QuasiMetricEquiv upperQuasiMetric (hullDist (restrictQuasiMetric upperQuasiMetric A)) :=
  have : Nonempty A := nonempty_of_not_bddAbove habove
  QuasiMetricEquiv.ofIsQHyperconvexTightExtension isQHyperconvex_upperQuasiMetric
    (isTightExtension_upperQuasiMetric_of_not_bdd hbelow habove)

lemma hullEquivUpperQuasiMetric_def {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) :
    hullEquivUpperQuasiMetric hbelow habove =
      @QuasiMetricEquiv.ofIsQHyperconvexTightExtension A ℝ (nonempty_of_not_bddAbove habove)
        (restrictQuasiMetric upperQuasiMetric A) _ upperQuasiMetric _ Subtype.val
        isQHyperconvex_upperQuasiMetric
        (isTightExtension_upperQuasiMetric_of_not_bdd hbelow habove) := rfl

@[simp, grind =]
theorem hullEquivUpperQuasiMetric_fst {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) (t : ℝ) (x : A) :
    (hullEquivUpperQuasiMetric hbelow habove t).fst x = max (x.1 - t) 0 := by
  have : Nonempty A := nonempty_of_not_bddAbove habove
  rw [hullEquivUpperQuasiMetric_def, QuasiMetricEquiv.ofIsQHyperconvexTightExtension_fst,
    upperQuasiMetric_apply]

@[simp, grind =]
theorem hullEquivUpperQuasiMetric_snd {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) (t : ℝ) (x : A) :
    (hullEquivUpperQuasiMetric hbelow habove t).snd x = max (t - x.1) 0 := by
  have : Nonempty A := nonempty_of_not_bddAbove habove
  rw [hullEquivUpperQuasiMetric_def, QuasiMetricEquiv.ofIsQHyperconvexTightExtension_snd,
    upperQuasiMetric_apply]

@[simp]
theorem hullEquivUpperQuasiMetric_apply_coe {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) (x : A) :
    hullEquivUpperQuasiMetric hbelow habove x.1 =
      hullEmbedding (restrictQuasiMetric upperQuasiMetric A) x := by
  have : Nonempty A := nonempty_of_not_bddAbove habove
  rw [hullEquivUpperQuasiMetric_def]
  exact QuasiMetricEquiv.ofIsQHyperconvexTightExtension_apply_coe
    isQHyperconvex_upperQuasiMetric
    (isTightExtension_upperQuasiMetric_of_not_bdd hbelow habove) x

@[simp]
theorem image_range_hullEquivUpperQuasiMetric {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) :
    (hullEquivUpperQuasiMetric hbelow habove) '' A =
      Set.range (hullEmbedding (restrictQuasiMetric upperQuasiMetric A)) := by
  rw [hullEquivUpperQuasiMetric_def]
  have himg := @QuasiMetricEquiv.image_range_ofIsQHyperconvexTightExtension A ℝ
    (nonempty_of_not_bddAbove habove) (restrictQuasiMetric upperQuasiMetric A) _
    upperQuasiMetric _ Subtype.val isQHyperconvex_upperQuasiMetric
    (isTightExtension_upperQuasiMetric_of_not_bdd hbelow habove)
  rwa [Subtype.range_coe] at himg

/-- `Metric.hullEquivUpperQuasiMetric` is the unique `Metric.QuasiMetricEquiv` from
$(\mathbb{R}, u)$ to $Q(A, u|_A)$ sending every $x \in A$ to `Metric.hullEmbedding _ x`. -/
theorem eq_hullEquivUpperQuasiMetric_of_apply_coe {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A)
    {Φ : QuasiMetricEquiv upperQuasiMetric (hullDist (restrictQuasiMetric upperQuasiMetric A))}
    (hΦ : ∀ x : A, Φ x.1 = hullEmbedding (restrictQuasiMetric upperQuasiMetric A) x) :
    Φ = hullEquivUpperQuasiMetric hbelow habove := by
  have : Nonempty A := nonempty_of_not_bddAbove habove
  exact (existsUnique_quasiMetricEquiv_of_isQHyperconvexTightExtension
    isQHyperconvex_upperQuasiMetric
    (isTightExtension_upperQuasiMetric_of_not_bdd hbelow habove)).unique hΦ
    (hullEquivUpperQuasiMetric_apply_coe hbelow habove)

/-- Explicit distance-profile pair $t \mapsto \bigl(x \mapsto \max(x - t, 0),\,
x \mapsto \max(t - x, 0)\bigr)$ on $A \subseteq \mathbb{R}$ associated to $t \in \mathbb{R}$. -/
@[expose]
def upperLineAmplePair (A : Set ℝ) (t : ℝ) : (A → ℝ) × (A → ℝ) :=
  (fun x ↦ max (x.1 - t) 0, fun x ↦ max (t - x.1) 0)

lemma upperLineAmplePair_def (A : Set ℝ) (t : ℝ) :
    upperLineAmplePair A t = (fun x ↦ max (x.1 - t) 0, fun x ↦ max (t - x.1) 0) := rfl

@[simp, grind =]
lemma upperLineAmplePair_fst (A : Set ℝ) (t : ℝ) (x : A) :
    (upperLineAmplePair A t).1 x = max (x.1 - t) 0 := rfl

@[simp, grind =]
lemma upperLineAmplePair_snd (A : Set ℝ) (t : ℝ) (x : A) :
    (upperLineAmplePair A t).2 x = max (t - x.1) 0 := rfl

/-- When $A \subseteq \mathbb{R}$ is unbounded both below and above, `Metric.upperLineAmplePair A t`
is a minimal ample pair on $(A, u|_A)$ for every $t \in \mathbb{R}$. -/
theorem isMinimalAmplePair_upperLineAmplePair {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) (t : ℝ) :
    IsMinimalAmplePair (restrictQuasiMetric upperQuasiMetric A) (upperLineAmplePair A t) := by
  have : Nonempty A := nonempty_of_not_bddAbove habove
  have hmin := isMinimalAmplePair_distance_profile isQHyperconvex_upperQuasiMetric
    (isTightExtension_upperQuasiMetric_of_not_bdd hbelow habove) t
  have heq : (fun x : A ↦ upperQuasiMetric t x.1, fun x : A ↦ upperQuasiMetric x.1 t) =
      upperLineAmplePair A t := by
    ext x <;> simp [upperQuasiMetric_apply]
  exact heq ▸ hmin

/-- Real coordinate parameter $\sup_{y \in A} (y - f_1(y))$ recovering the point of $\mathbb{R}$
corresponding to $f \in Q(A, u|_A)$. Boundedness above on nonempty $A$ is given by
`Metric.bddAbove_range_upperLineParam`. -/
@[expose]
noncomputable def upperLineParam {A : Set ℝ}
    (f : QuasiHyperconvexHull (restrictQuasiMetric upperQuasiMetric A)) : ℝ :=
  ⨆ y : A, (y.1 - f.fst y)

lemma upperLineParam_def {A : Set ℝ}
    (f : QuasiHyperconvexHull (restrictQuasiMetric upperQuasiMetric A)) :
    upperLineParam f = ⨆ y : A, (y.1 - f.fst y) := rfl

/-- For every nonempty subset $A \subseteq \mathbb{R}$ and every
$f \in Q(A, u|_A)$, the range $\{y - f_1(y) \mid y \in A\}$ is bounded above. -/
theorem bddAbove_range_upperLineParam {A : Set ℝ} [Nonempty A]
    (f : QuasiHyperconvexHull (restrictQuasiMetric upperQuasiMetric A)) :
    BddAbove (Set.range fun y : A ↦ y.1 - f.fst y) := by
  obtain ⟨x₀⟩ := ‹Nonempty A›
  refine ⟨x₀.1 + f.snd x₀, Set.forall_mem_range.mpr fun y ↦ ?_⟩
  have hle := f.le_add x₀ y
  rw [restrictQuasiMetric_apply, upperQuasiMetric_apply] at hle
  linarith [le_max_left (y.1 - x₀.1) 0]

/-- Evaluating `Metric.upperLineParam` on `Metric.hullEquivUpperQuasiMetric hbelow habove t`
recovers $t$. -/
@[simp]
theorem upperLineParam_hullEquivUpperQuasiMetric {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) (t : ℝ) :
    upperLineParam (hullEquivUpperQuasiMetric hbelow habove t) = t := by
  have : Nonempty A := nonempty_of_not_bddAbove habove
  rw [upperLineParam_def]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun y ↦ ?_
    rw [hullEquivUpperQuasiMetric_fst]
    linarith [le_max_left (y.1 - t) 0]
  · obtain ⟨b, hbA, htb⟩ := not_bddAbove_iff.mp habove t
    have hle := le_ciSup
      (bddAbove_range_upperLineParam (hullEquivUpperQuasiMetric hbelow habove t)) ⟨b, hbA⟩
    dsimp only at hle
    rw [hullEquivUpperQuasiMetric_fst, max_eq_left (by linarith : 0 ≤ b - t)] at hle
    linarith

/-- `Metric.hullEquivUpperQuasiMetric` and `Metric.upperLineParam` are mutual inverses:
`hullEquivUpperQuasiMetric hbelow habove (upperLineParam f) = f` for every $f \in Q(A, u|_A)$. -/
theorem hullEquivUpperQuasiMetric_upperLineParam {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A)
    (f : QuasiHyperconvexHull (restrictQuasiMetric upperQuasiMetric A)) :
    hullEquivUpperQuasiMetric hbelow habove (upperLineParam f) = f := by
  obtain ⟨t, rfl⟩ := EquivLike.surjective (hullEquivUpperQuasiMetric hbelow habove) f
  rw [upperLineParam_hullEquivUpperQuasiMetric]

/-- Explicit classification of minimal ample pairs on $(A, u|_A)$ for a bi-unbounded subset
$A \subseteq \mathbb{R}$: a pair $g$ is minimal ample if and only if $g$ has the form
`Metric.upperLineAmplePair A t` for some $t \in \mathbb{R}$. -/
theorem isMinimalAmplePair_restrict_upperQuasiMetric_iff {A : Set ℝ}
    (hbelow : ¬ BddBelow A) (habove : ¬ BddAbove A) {g : (A → ℝ) × (A → ℝ)} :
    IsMinimalAmplePair (restrictQuasiMetric upperQuasiMetric A) g ↔
      ∃ t : ℝ, g = upperLineAmplePair A t := by
  refine ⟨fun hg ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ isMinimalAmplePair_upperLineAmplePair hbelow habove t⟩
  let f : QuasiHyperconvexHull (restrictQuasiMetric upperQuasiMetric A) := ⟨g.1, g.2, hg⟩
  refine ⟨upperLineParam f, ?_⟩
  have hf := hullEquivUpperQuasiMetric_upperLineParam hbelow habove f
  ext x
  · simpa only [f, hullEquivUpperQuasiMetric_fst, upperLineAmplePair_fst] using
      (congrFun (congrArg QuasiHyperconvexHull.fst hf) x).symm
  · simpa only [f, hullEquivUpperQuasiMetric_snd, upperLineAmplePair_snd] using
      (congrFun (congrArg QuasiHyperconvexHull.snd hf) x).symm

/-- Although $(\mathbb{Z}, u_{\mathbb{Z}})$ is bicomplete and $q$-plastic, its minimal-pair
$q$-hyperconvex hull $Q(\mathbb{Z}, u_{\mathbb{Z}})$ is not $q$-plastic. -/
theorem not_isQPlastic_hullDist_upperQuasiMetricInt :
    ¬ IsQPlastic (hullDist upperQuasiMetricInt) :=
  fun h ↦ not_isQPlastic_upperQuasiMetric (hullEquivUpperQuasiMetricInt.isQPlastic_iff.mpr h)

/-- There exists a Euclidean-dense nonempty subspace $A \subseteq \mathbb{R}$ such that
$(A, u|_A)$ is $q$-rigid whereas its minimal-pair $q$-hyperconvex hull $Q(A, u|_A)$ is not
$q$-plastic. -/
theorem exists_dense_isQRigid_and_not_isQPlastic_hull_upperQuasiMetric :
    ∃ A : Set ℝ, Dense A ∧ Nonempty A ∧ IsQRigid (restrictQuasiMetric upperQuasiMetric A) ∧
      ¬ IsQPlastic (hullDist (restrictQuasiMetric upperQuasiMetric A)) := by
  obtain ⟨A, hAdense, hArigid⟩ := exists_dense_isRigid_real
  have hbelow : ¬ BddBelow A := fun ⟨m, hm⟩ ↦ by
    obtain ⟨a, ham, haA⟩ := dense_iff_inter_open.mp hAdense (Set.Iio m) isOpen_Iio
      ⟨m - 1, Set.mem_Iio.mpr (by linarith)⟩
    linarith [Set.mem_Iio.mp ham, hm haA]
  have habove : ¬ BddAbove A := fun ⟨M, hM⟩ ↦ by
    obtain ⟨a, haM, haA⟩ := dense_iff_inter_open.mp hAdense (Set.Ioi M) isOpen_Ioi
      ⟨M + 1, Set.mem_Ioi.mpr (by linarith)⟩
    linarith [Set.mem_Ioi.mp haM, hM haA]
  have hne : Nonempty A := nonempty_of_not_bddAbove habove
  let e : A ≃ᵢ Symmetrized (restrictQuasiMetric upperQuasiMetric A) :=
    isometryEquivSymmetrized (restrictQuasiMetric upperQuasiMetric A) fun a b ↦ by
      rw [Subtype.dist_eq, ← symmetrizeDist_upperQuasiMetric_eq_dist a.1 b.1,
        symmetrizeDist_apply, symmetrizeDist_apply, restrictQuasiMetric_apply,
        restrictQuasiMetric_apply]
  have hqrigid : IsQRigid (restrictQuasiMetric upperQuasiMetric A) :=
    IsQRigid.of_isRigid_symmetrized ((PaperLib.IsometryEquiv.isRigid_iff e).mp hArigid)
  have hnot_plast : ¬ IsQPlastic (hullDist (restrictQuasiMetric upperQuasiMetric A)) :=
    fun h ↦ not_isQPlastic_upperQuasiMetric
      ((hullEquivUpperQuasiMetric hbelow habove).isQPlastic_iff.mpr h)
  exact ⟨A, hAdense, hne, hqrigid, hnot_plast⟩

end BiUnboundedRealHull

end PaperLib.Metric

end
