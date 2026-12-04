module

public import PaperLib.Geometry.Group.HyperbolicInvariants
public import PaperLib.Geometry.Metric.HyperbolicIsometry
public import PaperLib.Geometry.Metric.ThinIsometry
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Geometry.Group.HyperbolicLengthAction

/-!
# Approximate Fixed Sets and Local-to-Global Thinness on Hyperbolic Length Spaces

This module extends hyperbolic isometry estimates, approximate fixed-set bounds, and local-to-global
thinness criteria from geodesic spaces to arbitrary Gromov hyperbolic length spaces
(`TauCeti.IsLengthSpace`):

1. **Translation length vs. stable translation length**:
   $\tau(\gamma) \le \tau_{\mathrm{st}}(\gamma, x_0) + 8\delta$ on any nonempty $\delta$-hyperbolic
   length space (`Metric.translationLength_le_stableTranslationLength_add_eight_delta`).
2. **Axis union and cylinder**: `Metric.isometryAxisUnion` ($U_\gamma$) and
   `Metric.isometryCylinder` ($Y_\gamma$) for loxodromic isometries, with unfolding lemmas and
   inclusion $U_\gamma \subseteq Y_\gamma$ for $\delta > 0$.
3. **General-set approximate fixed sets on length spaces**: displacement lower bounds
   `Metric.edist_sup_ge_of_notMem_approxFix` and
   `Metric.edist_sup_ge_of_notMem_approxFix_ten_delta`, $8\delta$-quasi-convexity
   `Metric.isAlphaQuasiConvex_approxFix`, and the $\ell^\infty$-energy specialization
   `MulAction.homEnergyLInfAt_ge_of_notMem_actionApproxFix`.
4. **Singleton approximate fixed sets and local-to-global thinness on length spaces**:
   length-space versions of the $10\delta$ displacement bound, $8\delta$-quasi-convexity, and
   elliptic/loxodromic local-to-global thinness criteria without assuming
   `TauCeti.IsGeodesicSpace`.
5. **Concrete witnesses on $\mathbb{R}$**: 0-axiom positive and negative witnesses under standard
   Lean axioms.

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ENNReal

namespace Metric

private lemma exists_eps_point_on_segment {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsLengthSpace X] (x y : X) (r : ℝ) {ε : ℝ}
    (hr0 : 0 ≤ r) (hry : r ≤ dist x y) (hε : 0 < ε) :
    ∃ q : X, dist x q = r ∧ dist q y ≤ dist x y - r + ε := by
  obtain ⟨q, q', hxq, _, hchain⟩ :=
    MulAction.exists_two_points_on_eps_geodesic x y (sa := r) (sb := r) hr0 le_rfl hry hε
  have htri := dist_triangle q q' y
  have hqq' : 0 ≤ dist q q' := dist_nonneg
  exact ⟨q, hxq, by linarith⟩

/-! ### 1. Translation Length and Stable Translation Length on Length Spaces -/

section TranslationLength

open scoped Metric.IsometryAction

/-- On a nonempty $\delta$-hyperbolic length space, the translation length $\tau(\gamma)$ exceeds
the stable translation length $\tau_{\mathrm{st}}(\gamma, x_0)$ by at most $8\delta$. -/
theorem translationLength_le_stableTranslationLength_add_eight_delta
    {X : Type*} [PseudoMetricSpace X] [TauCeti.IsLengthSpace X] [Nonempty X]
    {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X) (γ : X ≃ᵢ X) (x₀ : X) :
    translationLength γ ≤ isometryStableTranslationLength γ x₀ + 8 * δ := by
  let τ : ℝ := translationLength γ
  rcases le_or_gt τ (8 * δ) with hle | hlt
  · exact hle.trans (le_add_of_nonneg_left (isometryStableTranslationLength_nonneg γ x₀))
  · have hδ_nn : 0 ≤ δ := hδ.nonneg
    have h6δ : 6 * δ < τ := by dsimp only [τ] at hlt ⊢; linarith
    refine le_of_forall_pos_lt_add fun ε₀ hε₀ ↦ ?_
    let ε : ℝ := min (ε₀ / 3) ((τ - 6 * δ) / 5)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_0 : 2 * ε < ε₀ := by
      have : ε ≤ ε₀ / 3 := min_le_left _ _
      linarith
    have hε_τ : 4 * ε < τ - 6 * δ := by
      have : ε ≤ (τ - 6 * δ) / 5 := min_le_right _ _
      linarith
    have hτ_lt : sInf (Set.range fun x : X ↦ dist x (γ x)) < τ + ε := by
      rw [← translationLength_def γ]
      exact lt_add_of_pos_right τ hε_pos
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hτ_lt
    dsimp only at hx
    let d : ℝ := dist x (γ x)
    have hd_ge : τ ≤ d := translationLength_le_dist γ x
    have hd_nn : 0 ≤ d := dist_nonneg
    obtain ⟨m, hxm, hmgx⟩ := exists_eps_point_on_segment x (γ x) (d / 2)
      (by linarith) (by linarith) hε_pos
    have hgm_ge : τ ≤ dist m (γ m) := translationLength_le_dist γ m
    have h4pt1 := hδ.dist_add_dist_le x (γ x) m (γ m)
    have hiso1 : dist (γ x) (γ m) = d / 2 := by rw [γ.dist_eq x m, hxm]
    have h4pt1' : dist x (γ x) + dist m (γ m) - 2 * δ ≤
        max (dist x m + dist (γ x) (γ m)) (dist x (γ m) + dist (γ x) m) :=
      sub_le_iff_le_add.mpr h4pt1
    have hxgm : d / 2 + τ - 2 * δ - ε ≤ dist x (γ m) := by
      rcases le_max_iff.mp h4pt1' with hA | hB
      · exfalso
        dsimp only [d] at hiso1
        linarith
      · rw [dist_comm (γ x) m] at hB
        linarith
    have h4pt2 := hδ.dist_add_dist_le x (γ m) (γ x) ((γ ^ 2) x)
    have hiso2 : dist (γ x) ((γ ^ 2) x) = d := by
      rw [sq, IsometryEquiv.mul_apply, γ.dist_eq]
    have hiso3 : dist (γ m) ((γ ^ 2) x) = dist m (γ x) := by
      rw [sq, IsometryEquiv.mul_apply, γ.dist_eq]
    have hiso4 : dist (γ m) (γ x) = d / 2 := by
      rw [dist_comm, hiso1]
    have h4pt2' : dist x (γ m) + dist (γ x) ((γ ^ 2) x) - 2 * δ ≤
        max (dist x (γ x) + dist (γ m) ((γ ^ 2) x))
          (dist x ((γ ^ 2) x) + dist (γ m) (γ x)) :=
      sub_le_iff_le_add.mpr h4pt2
    have hsq_ge : d + τ - 4 * δ - 2 * ε ≤ dist x ((γ ^ 2) x) := by
      rcases le_max_iff.mp h4pt2' with hA | hB
      · exfalso
        dsimp only [d] at hiso2
        linarith
      · dsimp only [d] at hiso2 hB
        linarith
    have hgt : dist x ((γ ^ 2) x) > dist x (γ x) + 2 * δ := by
      dsimp only [d] at hsq_ge
      linarith
    have hstab := isometryStableTranslationLength_ge_of_dist_sq_gt hδ γ x hgt
    rw [isometryStableTranslationLength_eq_of_points γ x₀ x]
    dsimp only [d, τ] at hsq_ge hstab ⊢
    linarith

end TranslationLength

/-! ### 2. Axis Union and Cylinder of a Loxodromic Isometry -/

section AxisUnionAndCylinder

variable {X : Type*} [PseudoMetricSpace X]

/-- The union $U_\gamma$ of images of all $L$-local $(1, \delta)$-quasi-geodesic lines
($L > 12\delta$) connecting $\gamma^-$ to $\gamma^+$. -/
def isometryAxisUnion (δ : ℝ) (γ : X ≃ᵢ X)
    (_hγ : IsLoxodromicIsometry γ) : Set X :=
  {x : X | ∃ (L : ℝ) (c : ℝ → X) (o : X),
    12 * δ < L ∧ IsLocalQuasiGeodesic L 1 δ Set.univ c ∧
      GromovSeqEquiv o (fun n : ℕ ↦ (γ⁻¹ ^ n) o) (fun n : ℕ ↦ c (-(n : ℝ))) ∧
      GromovSeqEquiv o (fun n : ℕ ↦ (γ ^ n) o) (fun n : ℕ ↦ c (n : ℝ)) ∧
      x ∈ Set.range c}

/-- Definitional unfolding of `Metric.isometryAxisUnion`. -/
theorem isometryAxisUnion_def (δ : ℝ) (γ : X ≃ᵢ X)
    (hγ : IsLoxodromicIsometry γ) :
    isometryAxisUnion δ γ hγ =
      {x : X | ∃ (L : ℝ) (c : ℝ → X) (o : X),
        12 * δ < L ∧ IsLocalQuasiGeodesic L 1 δ Set.univ c ∧
          GromovSeqEquiv o (fun n : ℕ ↦ (γ⁻¹ ^ n) o) (fun n : ℕ ↦ c (-(n : ℝ))) ∧
          GromovSeqEquiv o (fun n : ℕ ↦ (γ ^ n) o) (fun n : ℕ ↦ c (n : ℝ)) ∧
          x ∈ Set.range c} := by rfl

/-- Membership characterization for `Metric.isometryAxisUnion`. -/
@[simp]
theorem mem_isometryAxisUnion_iff {δ : ℝ} {γ : X ≃ᵢ X}
    {hγ : IsLoxodromicIsometry γ} {x : X} :
    x ∈ isometryAxisUnion δ γ hγ ↔
      ∃ (L : ℝ) (c : ℝ → X) (o : X),
        12 * δ < L ∧ IsLocalQuasiGeodesic L 1 δ Set.univ c ∧
          GromovSeqEquiv o (fun n : ℕ ↦ (γ⁻¹ ^ n) o) (fun n : ℕ ↦ c (-(n : ℝ))) ∧
          GromovSeqEquiv o (fun n : ℕ ↦ (γ ^ n) o) (fun n : ℕ ↦ c (n : ℝ)) ∧
          x ∈ Set.range c := Iff.rfl

/-- The $20\delta$-cylinder $Y_\gamma = \{x \in X \mid \mathrm{infEDist}(x, U_\gamma) <
\mathrm{ofReal}(20\delta)\}$ around the axis union of a loxodromic isometry. -/
noncomputable def isometryCylinder (δ : ℝ) (γ : X ≃ᵢ X)
    (hγ : IsLoxodromicIsometry γ) : Set X :=
  {x : X | Metric.infEDist x (isometryAxisUnion δ γ hγ) < ENNReal.ofReal (20 * δ)}

/-- Definitional unfolding of `Metric.isometryCylinder`. -/
theorem isometryCylinder_def (δ : ℝ) (γ : X ≃ᵢ X)
    (hγ : IsLoxodromicIsometry γ) :
    isometryCylinder δ γ hγ =
      {x : X | Metric.infEDist x (isometryAxisUnion δ γ hγ) < ENNReal.ofReal (20 * δ)} := by rfl

/-- Membership characterization for `Metric.isometryCylinder`. -/
@[simp]
theorem mem_isometryCylinder_iff {δ : ℝ} {γ : X ≃ᵢ X}
    {hγ : IsLoxodromicIsometry γ} {x : X} :
    x ∈ isometryCylinder δ γ hγ ↔
      Metric.infEDist x (isometryAxisUnion δ γ hγ) < ENNReal.ofReal (20 * δ) := Iff.rfl

/-- For $\delta > 0$, the axis union $U_\gamma$ is contained in the cylinder $Y_\gamma$. -/
theorem isometryAxisUnion_subset_isometryCylinder
    {δ : ℝ} (hδ : 0 < δ) (γ : X ≃ᵢ X) (hγ : IsLoxodromicIsometry γ) :
    isometryAxisUnion δ γ hγ ⊆ isometryCylinder δ γ hγ := by
  intro x hx
  rw [mem_isometryCylinder_iff, Metric.infEDist_zero_of_mem hx, ENNReal.ofReal_pos]
  linarith

end AxisUnionAndCylinder

/-! ### 3. General-Set Approximate Fixed Sets on Length Spaces -/

section GeneralApproxFix

variable {X : Type*} [PseudoMetricSpace X]

/-- **Displacement Outside General Approximate Fixed Sets on Length Spaces**:
if $\mathrm{energy}(U) + 2\delta < d$ and $3\delta < d$ on a $\delta$-hyperbolic length
space, then for every $x \notin \mathrm{approxFix}(U, d)$,
$\mathrm{ofReal}(2\,\mathrm{infDist}(x, \mathrm{approxFix}(U, d)) + d - 6\delta) \le
\sup_{\gamma \in U} \mathrm{edist}(\gamma x, x)$. -/
theorem edist_sup_ge_of_notMem_approxFix [TauCeti.IsLengthSpace X] {δ d : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (U : Set (X ≃ᵢ X))
    (hE : isometrySetEnergy U + ENNReal.ofReal (2 * δ) < ENNReal.ofReal d)
    (hd : 3 * δ < d) {x : X} (hx : x ∉ approxFix U d) :
    ENNReal.ofReal (2 * Metric.infDist x (approxFix U d) + d - 6 * δ) ≤
      ⨆ γ ∈ U, edist (γ x) x := by
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  have hd_pos : 0 < d := by linarith
  have hE_lt : isometrySetEnergy U < ENNReal.ofReal d :=
    (le_self_add (a := isometrySetEnergy U) (b := ENNReal.ofReal (2 * δ))).trans_lt hE
  have hE_ne_top : isometrySetEnergy U ≠ ⊤ := hE_lt.ne_top
  let r : ℝ := (isometrySetEnergy U).toReal
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  have hr_eq : isometrySetEnergy U = ENNReal.ofReal r := (ENNReal.ofReal_toReal hE_ne_top).symm
  have hr_add : r + 2 * δ < d := by
    rw [hr_eq, ← ENNReal.ofReal_add hr_nn (by linarith), ENNReal.ofReal_lt_ofReal_iff hd_pos] at hE
    exact hE
  let d' : ℝ := (r + (d - 2 * δ)) / 2
  have hd'_gt : r < d' := by dsimp only [d']; linarith
  have hd'_pos : 0 < d' := hr_nn.trans_lt hd'_gt
  have hd'_lt : d' + 2 * δ < d := by dsimp only [d']; linarith
  have hinf_lt : (⨅ y : X, ⨆ γ ∈ U, edist (γ y) y) < ENNReal.ofReal d' := by
    rw [← isometrySetEnergy_def, hr_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hd'_pos).mpr hd'_gt
  obtain ⟨o, ho_lt⟩ := iInf_lt_iff.mp hinf_lt
  have ho_disp : ∀ γ ∈ U, dist (γ o) o ≤ d' := fun γ hγ ↦ by
    have h1 : edist (γ o) o ≤ ENNReal.ofReal d' :=
      (le_iSup₂ (f := fun γ (_ : γ ∈ U) ↦ edist (γ o) o) γ hγ).trans ho_lt.le
    rw [edist_dist] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hd'_pos.le).mp h1
  have hoF : o ∈ approxFix U d := by
    rw [mem_approxFix]
    intro γ hγ
    exact (ho_disp γ hγ).trans (by linarith)
  let F : Set X := approxFix U d
  let D : ℝ := Metric.infDist x F
  have hD_nn : 0 ≤ D := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · have hD0' : Metric.infDist x (approxFix U d) = 0 := hD0.symm
    rw [hD0', mul_zero, zero_add]
    have hex : ∃ γ ∈ U, d < dist (γ x) x := by
      by_contra! hall
      exact hx (mem_approxFix.mpr hall)
    obtain ⟨γ, hγ, hgx⟩ := hex
    have hle1 : ENNReal.ofReal (d - 6 * δ) ≤ ENNReal.ofReal d :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hle2 : ENNReal.ofReal d ≤ edist (γ x) x := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hgx.le
    exact (hle1.trans hle2).trans (le_iSup₂ (f := fun γ (_ : γ ∈ U) ↦ edist (γ x) x) γ hγ)
  · by_cases htop : (⨆ γ' ∈ U, edist (γ' x) x) = ⊤
    · exact htop ▸ le_top
    · refine ENNReal.ofReal_le_of_le_toReal ?_
      refine le_of_forall_pos_lt_add fun ε₀ hε₀ ↦ ?_
      let gap : ℝ := min (d - (d' + 2 * δ)) (d - 3 * δ)
      have hgap_pos : 0 < gap := lt_min (by linarith) (by linarith)
      let ε : ℝ := min (ε₀ / 3) (min (D / 2) (gap / 2))
      have hε_pos : 0 < ε :=
        lt_min (by positivity) (lt_min (by linarith) (by linarith))
      have hε_0 : 3 * ε ≤ ε₀ := by
        have : ε ≤ ε₀ / 3 := min_le_left _ _
        linarith
      have hε_D : ε ≤ D / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_gap : ε < gap := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
        (by linarith)
      let t : ℝ := min (D / 2) (ε / 2)
      have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
      have ht_D : t < D := (min_le_left _ _).trans_lt (by linarith)
      have ht_ε : t ≤ ε / 2 := min_le_right _ _
      have hDxo : D ≤ dist x o := Metric.infDist_le_dist_of_mem hoF
      obtain ⟨m, hxm, hmo⟩ := exists_eps_point_on_segment x o (D - t)
        (by linarith) (by linarith) hε_pos
      have hgp : gromovProduct m x o ≤ ε / 2 := by
        rw [gromovProduct_eq, dist_comm m x]
        linarith
      have hmF : m ∉ F := by
        intro hm
        have hle : D ≤ dist x m := Metric.infDist_le_dist_of_mem hm
        linarith
      obtain ⟨γ, hγ, hmgm⟩ : ∃ γ ∈ U, d < dist (γ m) m := by
        by_contra! hall
        exact hmF (mem_approxFix.mpr hall)
      rw [dist_comm (γ m) m] at hmgm
      have hogo : dist o (γ o) ≤ d' := by
        rw [dist_comm]
        exact ho_disp γ hγ
      have hm_gt : dist m (γ m) > max (dist o (γ o) + 2 * δ + ε) (3 * δ + ε) := by
        have h1 : gap ≤ d - (d' + 2 * δ) := min_le_left _ _
        have h2 : gap ≤ d - 3 * δ := min_le_right _ _
        exact max_lt (by linarith) (by linarith)
      have hxgx := dist_isometry_ge_of_gromovProduct_le hδ γ hgp hm_gt
      rw [dist_comm x (γ x)] at hxgx
      have hsup : ENNReal.ofReal (dist (γ x) x) ≤ ⨆ γ' ∈ U, edist (γ' x) x := by
        rw [← edist_dist]
        exact le_iSup₂ (f := fun γ' (_ : γ' ∈ U) ↦ edist (γ' x) x) γ hγ
      have hdist_le : dist (γ x) x ≤ (⨆ γ' ∈ U, edist (γ' x) x).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal htop).mp hsup
      change 2 * D + d - 6 * δ < (⨆ γ' ∈ U, edist (γ' x) x).toReal + ε₀
      linarith

/-- Weakened $10\delta$ displacement bound outside general approximate fixed sets on length
spaces. -/
theorem edist_sup_ge_of_notMem_approxFix_ten_delta [TauCeti.IsLengthSpace X]
    {δ d : ℝ} (hδ : IsGromovHyperbolicWith δ X) (U : Set (X ≃ᵢ X))
    (hE : isometrySetEnergy U + ENNReal.ofReal (2 * δ) < ENNReal.ofReal d)
    (hd : 3 * δ < d) {x : X} (hx : x ∉ approxFix U d) :
    ENNReal.ofReal (2 * Metric.infDist x (approxFix U d) + d - 10 * δ) ≤
      ⨆ γ ∈ U, edist (γ x) x := by
  have hle : 2 * Metric.infDist x (approxFix U d) + d - 10 * δ ≤
      2 * Metric.infDist x (approxFix U d) + d - 6 * δ := by
    linarith [hδ.nonneg]
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (edist_sup_ge_of_notMem_approxFix hδ U hE hd hx)

/-- **$8\delta$-Quasi-Convexity of General Approximate Fixed Sets on Length Spaces**:
if $\mathrm{energy}(U) + 2\delta < d$ and $3\delta < d$ on a $\delta$-hyperbolic length
space, then $\mathrm{approxFix}(U, d)$ is $8\delta$-quasi-convex. -/
theorem isAlphaQuasiConvex_approxFix [TauCeti.IsLengthSpace X] {δ d : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (U : Set (X ≃ᵢ X))
    (hE : isometrySetEnergy U + ENNReal.ofReal (2 * δ) < ENNReal.ofReal d)
    (hd : 3 * δ < d) :
    IsAlphaQuasiConvex (8 * δ) (approxFix U d) := by
  let F : Set X := approxFix U d
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  intro x y hy y' hy'
  by_cases hxF : x ∈ F
  · exact (Metric.infEDist_le_edist_of_mem hxF).trans (by rw [edist_self]; exact bot_le)
  · have hFne : F.Nonempty := ⟨y, hy⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε₀ hε₀ _ ↦ ?_
    let ε : ℝ := (ε₀ : ℝ) / 3
    have hε_pos : 0 < ε := by positivity
    obtain ⟨m, hym, hmy'⟩ := exists_eps_point_on_segment y y' (gromovProduct y x y')
      (gromovProduct_nonneg y x y') (gromovProduct_le_dist_right y x y') hε_pos
    have hxm : dist x m ≤ gromovProduct x y y' + 2 * δ + ε := by
      have hgp_yy'm : gromovProduct y x y' - ε / 2 ≤ gromovProduct y y' m := by
        rw [gromovProduct_eq, gromovProduct_eq, dist_comm y' m]
        rw [gromovProduct_eq] at hym hmy'
        linarith
      have hhyp := hδ.le_gromovProduct y x y' m
      have hmin : gromovProduct y x y' - ε / 2 ≤
          min (gromovProduct y x y') (gromovProduct y y' m) :=
        le_min (by linarith) hgp_yy'm
      have h1 : gromovProduct y x y' - ε / 2 - δ ≤ gromovProduct y x m :=
        (sub_le_sub_right hmin δ).trans hhyp
      rw [gromovProduct_eq, gromovProduct_eq] at h1
      have hsum := gromovProduct_add_gromovProduct₁₂ x y y'
      rw [gromovProduct_eq, gromovProduct_eq, dist_comm y x] at hsum
      rw [dist_comm y x] at h1
      rw [gromovProduct_eq, dist_comm y x] at hym
      rw [gromovProduct_eq]
      linarith
    have hgp_myy' : gromovProduct m y y' ≤ ε / 2 := by
      rw [gromovProduct_eq, dist_comm m y]
      linarith
    have hm_sup : (⨆ γ ∈ U, edist (γ m) m) ≤ ENNReal.ofReal (d + 2 * δ + ε) := by
      refine iSup₂_le fun γ hγ ↦ ?_
      have hy_disp : dist y (γ y) ≤ d := by
        rw [dist_comm]
        exact mem_approxFix.mp hy γ hγ
      have hy'_disp : dist y' (γ y') ≤ d := by
        rw [dist_comm]
        exact mem_approxFix.mp hy' γ hγ
      have hhyp := hδ.le_gromovProduct m y (γ m) y'
      have hm_disp : dist (γ m) m ≤ d + 2 * δ + ε := by
        rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
        · have h1 : gromovProduct m y (γ m) ≤ δ + ε / 2 := hA.trans (by linarith)
          rw [gromovProduct_eq] at h1
          have htri := dist_triangle y (γ y) (γ m)
          have hiso : dist (γ y) (γ m) = dist y m := γ.dist_eq y m
          rw [dist_comm m y] at h1
          rw [dist_comm (γ m) m]
          linarith
        · have h1 : gromovProduct m (γ m) y' ≤ δ + ε / 2 := hB.trans (by linarith)
          rw [gromovProduct_eq] at h1
          have htri := dist_triangle y' (γ y') (γ m)
          have hiso : dist (γ y') (γ m) = dist y' m := γ.dist_eq y' m
          rw [dist_comm m y'] at h1
          rw [dist_comm y' (γ m)] at htri
          rw [dist_comm (γ m) m]
          linarith
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hm_disp
    have hm_inf : Metric.infDist m F ≤ 4 * δ + ε / 2 := by
      by_cases hmF : m ∈ F
      · rw [Metric.infDist_zero_of_mem hmF]
        positivity
      · have hdisp := (edist_sup_ge_of_notMem_approxFix hδ U hE hd hmF).trans hm_sup
        have hnn : 0 ≤ d + 2 * δ + ε := by linarith
        have hle := (ENNReal.ofReal_le_ofReal_iff hnn).mp hdisp
        linarith
    have hx_inf : Metric.infDist x F ≤ gromovProduct x y y' + 8 * δ + (3 / 2) * ε := by
      have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := m) (s := F)
      linarith
    obtain ⟨w, hwF, hxw⟩ := (Metric.infDist_lt_iff hFne).mp
      (lt_add_of_pos_right (Metric.infDist x F) hε_pos)
    refine (Metric.infEDist_le_edist_of_mem hwF).trans ?_
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    have hnn : 0 ≤ gromovProduct x y y' + 8 * δ :=
      add_nonneg (gromovProduct_nonneg _ _ _) (mul_nonneg (by norm_num) hδ_nn)
    rw [← ENNReal.ofReal_add hnn (NNReal.coe_nonneg ε₀)]
    exact ENNReal.ofReal_le_ofReal
      (by dsimp only [ε] at hx_inf hxw; linarith [NNReal.coe_nonneg ε₀])

end GeneralApproxFix

/-! ### 4. Singleton Approximate Fixed Sets and Local-to-Global Thinness on Length Spaces -/

section SingletonLengthThinness

variable {X : Type*} [PseudoMetricSpace X]

private lemma approxFixSingle_endpoint_gp_le_length [TauCeti.IsLengthSpace X]
    {δ t d' D ε η : ℝ} (hδ : IsGromovHyperbolicWith δ X) {u p₁ p₂ : X}
    (hp_le : d' ≤ t) (hp_eq : dist p₁ p₂ = d') (hη_pos : 0 < η)
    (hD_gt : ε < D) (hgap : 4 * ε + 4 * η ≤ t - 4 * δ)
    (hp_ball : ∀ q : X, dist p₁ q + dist q p₂ ≤ d' + η →
      ∀ w : X, dist w q ≤ (t - d') / 2 → D - ε ≤ dist u w)
    (huv : dist u p₁ < D + ε) :
    gromovProduct p₁ u p₂ ≤ 2 * δ - (t - d') / 2 + 2 * ε + 2 * η := by
  let a : ℝ := gromovProduct p₁ u p₂
  let c : ℝ := t - d'
  have hc_nn : 0 ≤ c := sub_nonneg.mpr hp_le
  have hd'_nn : 0 ≤ d' := hp_eq ▸ dist_nonneg
  let r : ℝ := min a (d' / 2)
  have hr_nn : 0 ≤ r := le_min (gromovProduct_nonneg _ _ _) (by linarith)
  have hr_le : r ≤ dist p₁ p₂ := hp_eq.symm ▸ (min_le_right _ _).trans (by linarith)
  obtain ⟨q, hqp₁, hqp₂⟩ := exists_eps_point_on_segment p₁ p₂ r hr_nn hr_le hη_pos
  have hq_ball : ∀ w : X, dist w q ≤ c / 2 → D - ε ≤ dist u w :=
    hp_ball q (by linarith)
  have huq_gt : c / 2 < dist u q := by
    by_contra! hle
    have h0 := hq_ball u hle
    rw [dist_self] at h0
    linarith
  obtain ⟨w, hqw, hwu⟩ := exists_eps_point_on_segment q u (c / 2)
    (by linarith) (dist_comm u q ▸ huq_gt.le) hη_pos
  have hDw : D - ε ≤ dist u w := hq_ball w (by rw [dist_comm]; exact hqw.le)
  have huq_ge : D - ε + c / 2 - η ≤ dist u q := by
    rw [dist_comm w u, dist_comm q u] at hwu
    linarith
  have hgp_pq : r - η / 2 ≤ gromovProduct p₁ p₂ q := by
    rw [gromovProduct_eq, dist_comm p₂ q]
    linarith
  have hhyp := hδ.le_gromovProduct p₁ u p₂ q
  have hmin_le : r - η / 2 - δ ≤ gromovProduct p₁ u q :=
    (sub_le_sub_right
      (le_min (by have : r ≤ a := min_le_left _ _; linarith) hgp_pq) δ).trans hhyp
  have hpuq : gromovProduct p₁ u q < (r + 2 * ε - c / 2 + η) / 2 := by
    have hpu : dist p₁ u = dist u p₁ := dist_comm p₁ u
    rw [gromovProduct_eq]
    linarith
  have hr_lt : r < 2 * δ - c / 2 + 2 * ε + 2 * η := by linarith
  rcases le_or_gt a (d' / 2) with ha_le | ha_gt
  · have hr_eq : r = a := min_eq_left ha_le
    change a ≤ 2 * δ - c / 2 + 2 * ε + 2 * η
    linarith
  · exfalso
    have hr_eq : r = d' / 2 := min_eq_right ha_gt.le
    dsimp only [c] at hr_lt
    linarith

/-- **Displacement Outside Approximate Fixed Sets on Length Spaces**: in a nonempty
$\delta$-hyperbolic length space, if $d > \max(\tau(\gamma), 5\delta)$ and
$x \notin \mathrm{approxFix}(\gamma, d)$, then
$\mathrm{dist}(\gamma x, x) \ge 2\,\mathrm{infDist}(x, \mathrm{approxFix}(\gamma, d)) + d -
10\delta$. -/
theorem dist_ge_of_notMem_approxFixSingle_length [TauCeti.IsLengthSpace X] [Nonempty X] {δ d : ℝ}
    (hδ : IsGromovHyperbolicWith δ X) (γ : X ≃ᵢ X)
    (hd : max (translationLength γ) (5 * δ) < d) {x : X}
    (hx : x ∉ approxFixSingle γ d) :
    2 * Metric.infDist x (approxFixSingle γ d) + d - 10 * δ ≤ dist (γ x) x := by
  have hδ_nn : 0 ≤ δ := hδ.nonneg
  let F : Set X := approxFixSingle γ d
  have hx_gt : d < dist (γ x) x := by
    by_contra! hle
    exact hx (mem_approxFixSingle_iff.mpr hle)
  let D : ℝ := Metric.infDist x F
  rcases le_or_gt D (5 * δ) with hD_le | hD_gt
  · linarith
  · refine le_of_forall_pos_lt_add fun ε₀ hε₀ ↦ ?_
    let gap : ℝ := d - max (translationLength γ) (5 * δ)
    have hgap_pos : 0 < gap := sub_pos.mpr hd
    let ε : ℝ := min (ε₀ / 18) (min (gap / 10) (D / 2))
    have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hε_0 : 17 * ε < ε₀ := by
      have : ε ≤ ε₀ / 18 := min_le_left _ _
      linarith
    have hε_gap : 9 * ε < gap := by
      have : ε ≤ gap / 10 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hε_D : ε < D := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    let D_fn : ℝ → ℝ := fun s ↦ Metric.infDist x (approxFixSingle γ s)
    have hD_anti : ∀ {s₁ s₂ : ℝ}, translationLength γ < s₁ → s₁ ≤ s₂ → D_fn s₂ ≤ D_fn s₁ := by
      intro s₁ s₂ hs₁ hle
      have hne : (approxFixSingle γ s₁).Nonempty :=
        approxFixSingle_nonempty_of_translationLength_lt hs₁
      refine le_of_forall_pos_lt_add fun ζ hζ ↦ ?_
      obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (D_fn s₁) hζ)
      have hy2 : y ∈ approxFixSingle γ s₂ :=
        mem_approxFixSingle_iff.mpr ((mem_approxFixSingle_iff.mp hy).trans hle)
      exact (Metric.infDist_le_dist_of_mem hy2).trans_lt hxy
    obtain ⟨N, hN_ge⟩ := exists_nat_ge (D_fn (d - ε) / ε + 1)
    have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by
      have h0 : 0 ≤ D_fn (d - ε) / ε := div_nonneg Metric.infDist_nonneg hε_pos.le
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN_mul : D_fn (d - ε) < (N : ℝ) * ε := by
      have h1 : D_fn (d - ε) / ε < (N : ℝ) := by linarith
      exact (div_lt_iff₀ hε_pos).mp h1
    let s : ℕ → ℝ := fun k ↦ (d - ε) + (k : ℝ) / (N : ℝ) * ε
    have hs0 : s 0 = d - ε := by simp [s]
    have hsN : s N = d := by
      simp only [s, div_self hN_pos.ne', one_mul]
      ring
    have htele : ∑ k ∈ Finset.range N, (D_fn (s k) - D_fn (s (k + 1))) =
        D_fn (d - ε) - D_fn d := by
      rw [Finset.sum_range_sub' (fun k ↦ D_fn (s k)) N, hs0, hsN]
    have hex_k : ∃ k ∈ Finset.range N, D_fn (s k) - D_fn (s (k + 1)) < ε := by
      by_contra! hall
      have hsum_ge : (N : ℝ) * ε ≤ ∑ k ∈ Finset.range N, (D_fn (s k) - D_fn (s (k + 1))) := by
        calc (N : ℝ) * ε
            = ∑ _k ∈ Finset.range N, ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range N, (D_fn (s k) - D_fn (s (k + 1))) := Finset.sum_le_sum hall
      have hDd_nn : 0 ≤ D_fn d := Metric.infDist_nonneg
      linarith
    obtain ⟨k, hk_mem, hk_lt⟩ := hex_k
    have hk_lt_N : k < N := Finset.mem_range.mp hk_mem
    let t : ℝ := s k
    let η : ℝ := ε / (N : ℝ)
    have hη_pos : 0 < η := div_pos hε_pos hN_pos
    have hη_le : η ≤ ε := div_le_self hε_pos.le hN_ge_one
    have ht_step : t + η = s (k + 1) := by
      dsimp only [t, η, s]
      push_cast
      rw [add_div]
      ring
    have ht_ge : d - ε ≤ t := by
      have hnn : 0 ≤ (k : ℝ) / (N : ℝ) * ε := by positivity
      dsimp only [t, s]
      linarith
    have ht_add_le : t + η ≤ d := by
      rw [ht_step]
      have hk1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast Nat.succ_le_of_lt hk_lt_N
      dsimp only [s]
      nlinarith
    have hτ_le_max : translationLength γ ≤ max (translationLength γ) (5 * δ) := le_max_left _ _
    have h5δ_le_max : 5 * δ ≤ max (translationLength γ) (5 * δ) := le_max_right _ _
    have hτ_t : translationLength γ < t := by dsimp only [gap] at hε_gap; linarith
    have hgap_t : 4 * ε + 4 * η < t - 5 * δ := by dsimp only [gap] at hε_gap; linarith
    have hDt_step : D_fn t - ε < D_fn (t + η) := by rw [ht_step]; linarith
    have hD_le_Dt : D ≤ D_fn t := hD_anti hτ_t (by linarith)
    have hFt_ne : (approxFixSingle γ t).Nonempty :=
      approxFixSingle_nonempty_of_translationLength_lt hτ_t
    obtain ⟨p, hpF, hxp⟩ := (Metric.infDist_lt_iff hFt_ne).mp (lt_add_of_pos_right (D_fn t) hε_pos)
    have hp_disp : dist p (γ p) ≤ t := by
      rw [dist_comm]
      exact mem_approxFixSingle_iff.mp hpF
    let d' : ℝ := dist p (γ p)
    let c : ℝ := t - d'
    have hq_mem : ∀ q : X, dist p q + dist q (γ p) ≤ d' + η →
        ∀ w : X, dist w q ≤ c / 2 → w ∈ approxFixSingle γ (t + η) := fun q hq w hw ↦ by
      rw [mem_approxFixSingle_iff]
      have h1 := dist_triangle4 (γ w) (γ q) (γ p) q
      have h2 := dist_triangle (γ w) q w
      have hgw : dist (γ w) (γ q) = dist w q := γ.dist_eq w q
      have hgq : dist (γ q) (γ p) = dist q p := γ.dist_eq q p
      rw [dist_comm q p] at hgq
      rw [dist_comm (γ p) q] at h1
      rw [dist_comm q w] at h2
      dsimp only [c] at hw
      linarith
    have hq_ball_x : ∀ q : X, dist p q + dist q (γ p) ≤ d' + η →
        ∀ w : X, dist w q ≤ (t - d') / 2 → D_fn t - ε ≤ dist x w := fun q hq w hw ↦ by
      have hwF := hq_mem q hq w hw
      have hle : D_fn (t + η) ≤ dist x w := Metric.infDist_le_dist_of_mem hwF
      linarith
    have ha_le : gromovProduct p x (γ p) ≤ 2 * δ - c / 2 + 2 * ε + 2 * η :=
      approxFixSingle_endpoint_gp_le_length hδ hp_disp rfl hη_pos
        (by linarith) (by linarith) hq_ball_x hxp
    have hgginv : ∀ z : X, γ (γ⁻¹ z) = z := fun z ↦ by
      rw [← IsometryEquiv.mul_apply, mul_inv_cancel, IsometryEquiv.coe_one, id_eq]
    have hq_ball_gx : ∀ q : X, dist (γ p) q + dist q p ≤ d' + η →
        ∀ w : X, dist w q ≤ (t - d') / 2 → D_fn t - ε ≤ dist (γ x) w := fun q hq w hw ↦ by
      have hwF := hq_mem q (by rw [dist_comm q (γ p), dist_comm p q]; linarith) w hw
      have hwinv : γ⁻¹ w ∈ approxFixSingle γ (t + η) := by
        rw [mem_approxFixSingle_iff] at hwF ⊢
        have hiso : dist (γ (γ⁻¹ w)) (γ⁻¹ w) = dist (γ w) w := by
          rw [hgginv w, ← γ.dist_eq w (γ⁻¹ w), hgginv w, dist_comm]
        linarith
      have hdist_eq : dist (γ x) w = dist x (γ⁻¹ w) := by
        rw [← γ.dist_eq x (γ⁻¹ w), hgginv w]
      have hle : D_fn (t + η) ≤ dist x (γ⁻¹ w) := Metric.infDist_le_dist_of_mem hwinv
      linarith
    have hb_le : gromovProduct (γ p) (γ x) p ≤ 2 * δ - c / 2 + 2 * ε + 2 * η :=
      approxFixSingle_endpoint_gp_le_length hδ hp_disp (dist_comm (γ p) p) hη_pos
        (by linarith) (by linarith) hq_ball_gx (by rw [γ.dist_eq x p]; exact hxp)
    have hDx : D_fn t ≤ dist x p := Metric.infDist_le_dist_of_mem hpF
    have hhyp := hδ.le_gromovProduct x p (γ p) (γ x)
    rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
    · rw [gromovProduct_eq, gromovProduct_eq] at hA
      rw [gromovProduct_eq, dist_comm p x] at ha_le
      rw [gromovProduct_eq, dist_comm (γ p) (γ x), γ.dist_eq x p, dist_comm (γ p) p,
        dist_comm (γ x) p] at hb_le
      dsimp only [c, d'] at ha_le hb_le
      have hgx_eq : dist (γ x) x = dist x (γ x) := dist_comm _ _
      linarith
    · exfalso
      rw [gromovProduct_eq, gromovProduct_eq] at hB
      rw [gromovProduct_eq, dist_comm p x] at ha_le
      rw [gromovProduct_eq, dist_comm (γ p) (γ x), γ.dist_eq x p, dist_comm (γ p) p,
        dist_comm (γ x) p] at hb_le
      dsimp only [c, d'] at ha_le hb_le
      have hiso : dist (γ p) (γ x) = dist p x := γ.dist_eq p x
      rw [dist_comm p x] at hiso
      linarith

/-- **$8\delta$-Quasi-Convexity of Approximate Fixed Sets on Length Spaces**: in a nonempty
$\delta$-hyperbolic length space, if $d > \max(\tau(\gamma), 5\delta)$, then
$\mathrm{approxFix}(\gamma, d)$ is $8\delta$-quasi-convex. -/
theorem isAlphaQuasiConvex_approxFixSingle_length [TauCeti.IsLengthSpace X] [Nonempty X]
    {δ d : ℝ} (hδ : IsGromovHyperbolicWith δ X) (γ : X ≃ᵢ X)
    (hd : max (translationLength γ) (5 * δ) < d) :
    IsAlphaQuasiConvex (8 * δ) (approxFixSingle γ d) := by
  let F : Set X := approxFixSingle γ d
  intro x y hy y' hy'
  by_cases hxF : x ∈ F
  · exact (Metric.infEDist_le_edist_of_mem hxF).trans (by rw [edist_self]; exact bot_le)
  · have hFne : F.Nonempty := ⟨y, hy⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε₀ hε₀ _ ↦ ?_
    let ε : ℝ := (ε₀ : ℝ) / 3
    have hε_pos : 0 < ε := by positivity
    obtain ⟨m, hym, hmy'⟩ := exists_eps_point_on_segment y y' (gromovProduct y x y')
      (gromovProduct_nonneg y x y') (gromovProduct_le_dist_right y x y') hε_pos
    have hxm : dist x m ≤ gromovProduct x y y' + 2 * δ + ε := by
      have hgp_yy'm : gromovProduct y x y' - ε / 2 ≤ gromovProduct y y' m := by
        rw [gromovProduct_eq, gromovProduct_eq, dist_comm y' m]
        rw [gromovProduct_eq] at hym hmy'
        linarith
      have hhyp := hδ.le_gromovProduct y x y' m
      have h1 : gromovProduct y x y' - ε / 2 - δ ≤ gromovProduct y x m :=
        (sub_le_sub_right (le_min (by linarith) hgp_yy'm) δ).trans hhyp
      rw [gromovProduct_eq, gromovProduct_eq] at h1
      have hsum := gromovProduct_add_gromovProduct₁₂ x y y'
      rw [gromovProduct_eq, gromovProduct_eq, dist_comm y x] at hsum
      rw [dist_comm y x] at h1
      rw [gromovProduct_eq, dist_comm y x] at hym
      rw [gromovProduct_eq]
      linarith
    have hgp_m_yy' : gromovProduct m y y' ≤ ε / 2 := by
      rw [gromovProduct_eq, dist_comm m y]
      linarith
    have hm_disp : dist m (γ m) ≤ d + 2 * δ + ε := by
      have hhyp := hδ.le_gromovProduct m y (γ m) y'
      have hy_disp : dist y (γ y) ≤ d := by
        rw [dist_comm]; exact mem_approxFixSingle_iff.mp hy
      have hy'_disp : dist y' (γ y') ≤ d := by
        rw [dist_comm]; exact mem_approxFixSingle_iff.mp hy'
      rcases min_le_iff.mp (sub_le_iff_le_add.mp hhyp) with hA | hB
      · have h1 : gromovProduct m y (γ m) ≤ δ + ε / 2 := hA.trans (by linarith)
        rw [gromovProduct_eq] at h1
        have htri := dist_triangle y (γ y) (γ m)
        have hiso : dist (γ y) (γ m) = dist y m := γ.dist_eq y m
        rw [dist_comm m y] at h1
        linarith
      · have h1 : gromovProduct m (γ m) y' ≤ δ + ε / 2 := hB.trans (by linarith)
        rw [gromovProduct_eq] at h1
        have htri := dist_triangle y' (γ y') (γ m)
        have hiso : dist (γ y') (γ m) = dist y' m := γ.dist_eq y' m
        rw [dist_comm m y'] at h1
        rw [dist_comm y' (γ m)] at htri
        linarith
    have hm_inf : Metric.infDist m F ≤ 6 * δ + ε / 2 := by
      by_cases hmF : m ∈ F
      · rw [Metric.infDist_zero_of_mem hmF]
        linarith [hδ.nonneg]
      · have h28 := dist_ge_of_notMem_approxFixSingle_length hδ γ hd hmF
        rw [dist_comm (γ m) m] at h28
        linarith
    have hx_inf : Metric.infDist x F ≤ gromovProduct x y y' + 8 * δ + (3 / 2) * ε :=
      (Metric.infDist_le_infDist_add_dist (x := x) (y := m) (s := F)).trans (by linarith)
    obtain ⟨w, hwF, hxw⟩ := (Metric.infDist_lt_iff hFne).mp
      (lt_add_of_pos_right (Metric.infDist x F) hε_pos)
    refine (Metric.infEDist_le_edist_of_mem hwF).trans ?_
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    have hnn : 0 ≤ gromovProduct x y y' + 8 * δ :=
      add_nonneg (gromovProduct_nonneg _ _ _) (mul_nonneg (by norm_num) hδ.nonneg)
    rw [← ENNReal.ofReal_add hnn (NNReal.coe_nonneg ε₀)]
    exact ENNReal.ofReal_le_ofReal
      (by dsimp only [ε] at hx_inf hxw; linarith [NNReal.coe_nonneg ε₀])

/-- **Local-to-Global Thinness (Elliptic Case on Length Spaces)**: on a $\delta$-hyperbolic proper
length space ($\delta > 0$), if $\gamma$ is elliptic and
$\mathrm{approxFix}(\gamma, 6\delta) \subseteq B(x, \alpha)$, then $\gamma$ is
$(\alpha + 2\delta)$-thin elliptic at $x$. -/
theorem IsThinEllipticAt.of_approxFixSingle_subset_ball_length [ProperSpace X]
    [TauCeti.IsLengthSpace X] {δ α : ℝ} (hδ_pos : 0 < δ)
    (hδ : IsGromovHyperbolicWith δ X) {γ : X ≃ᵢ X} (hγ : IsEllipticIsometry γ) {x : X}
    (hsub : approxFixSingle γ (6 * δ) ⊆ Metric.ball x α) :
    IsThinEllipticAt γ (α + 2 * δ) x := by
  have : Nonempty X := ⟨x⟩
  refine ⟨hγ, fun d hd y hy ↦ ?_⟩
  rw [Metric.mem_ball]
  by_cases hy6 : y ∈ approxFixSingle γ (6 * δ)
  · have hball : dist y x < α := Metric.mem_ball.mp (hsub hy6)
    linarith
  · have hτ : translationLength γ ≤ 4 * δ :=
      translationLength_le_four_mul_delta_of_isElliptic hδ hγ
    have h6δ : max (translationLength γ) (5 * δ) < 6 * δ := max_lt (by linarith) (by linarith)
    have h28 := dist_ge_of_notMem_approxFixSingle_length hδ γ h6δ hy6
    have hy_disp : dist (γ y) y ≤ d := mem_approxFixSingle_iff.mp hy
    have hinf_le : Metric.infDist y (approxFixSingle γ (6 * δ)) ≤ d / 2 + 2 * δ := by linarith
    have hFne : (approxFixSingle γ (6 * δ)).Nonempty :=
      approxFixSingle_nonempty_of_translationLength_lt (by linarith)
    obtain ⟨w, hwF, hinf_eq⟩ :=
      (isClosed_approxFixSingle γ (6 * δ)).exists_infDist_eq_dist hFne y
    have hwx : dist w x < α := Metric.mem_ball.mp (hsub hwF)
    have htri := dist_triangle y w x
    linarith

/-- Non-proper length-space variant of
`Metric.IsThinEllipticAt.of_approxFixSingle_subset_ball_length` whenever the translation length
satisfies $\tau(\gamma) < 4\delta$: no `ProperSpace X` assumption is needed because
`edist_sup_ge_of_notMem_approxFix` yields
$\mathrm{infDist}(y, \mathrm{Fix}(\gamma, 6\delta)) \le d / 2 < d / 2 + 2\delta$. -/
theorem IsThinEllipticAt.of_approxFixSingle_subset_ball_length_of_lt [TauCeti.IsLengthSpace X]
    {δ α : ℝ} (hδ_pos : 0 < δ) (hδ : IsGromovHyperbolicWith δ X) {γ : X ≃ᵢ X}
    (hγ : IsEllipticIsometry γ) (hτ : translationLength γ < 4 * δ) {x : X}
    (hsub : approxFixSingle γ (6 * δ) ⊆ Metric.ball x α) :
    IsThinEllipticAt γ (α + 2 * δ) x := by
  have : Nonempty X := ⟨x⟩
  refine ⟨hγ, fun d hd y hy ↦ ?_⟩
  rw [Metric.mem_ball]
  by_cases hy6 : y ∈ approxFixSingle γ (6 * δ)
  · have hball : dist y x < α := Metric.mem_ball.mp (hsub hy6)
    linarith
  · have hE : isometrySetEnergy ({γ} : Set (X ≃ᵢ X)) + ENNReal.ofReal (2 * δ) <
        ENNReal.ofReal (6 * δ) := by
      let r : ℝ := (translationLength γ + 4 * δ) / 2
      have hτr : translationLength γ < r := by dsimp only [r]; linarith
      have hr4 : r < 4 * δ := by dsimp only [r]; linarith
      obtain ⟨z, hz⟩ := approxFixSingle_nonempty_of_translationLength_lt hτr
      have hle_r : isometrySetEnergy ({γ} : Set (X ≃ᵢ X)) ≤ ENNReal.ofReal r := by
        rw [isometrySetEnergy_singleton]
        refine (iInf_le (fun w : X ↦ edist (γ w) w) z).trans ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (mem_approxFixSingle_iff.mp hz)
      have hlt_4 : isometrySetEnergy ({γ} : Set (X ≃ᵢ X)) < ENNReal.ofReal (4 * δ) :=
        hle_r.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hr4)
      have hadd : ENNReal.ofReal (4 * δ) + ENNReal.ofReal (2 * δ) = ENNReal.ofReal (6 * δ) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      exact hadd ▸ ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt_4
    have hy6' : y ∉ approxFix ({γ} : Set (X ≃ᵢ X)) (6 * δ) := by
      simpa [approxFixSingle_def] using hy6
    have hdisp := edist_sup_ge_of_notMem_approxFix hδ ({γ} : Set (X ≃ᵢ X)) hE (by linarith) hy6'
    have hsup_eq :
        (⨆ γ' ∈ ({γ} : Set (X ≃ᵢ X)), edist (γ' y) y) = ENNReal.ofReal (dist (γ y) y) := by
      simp [edist_dist]
    rw [hsup_eq, ← approxFixSingle_def] at hdisp
    have hinf_le : Metric.infDist y (approxFixSingle γ (6 * δ)) ≤ dist (γ y) y / 2 := by
      have hle := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hdisp
      linarith
    have hy_disp : dist (γ y) y ≤ d := mem_approxFixSingle_iff.mp hy
    have hFne : (approxFixSingle γ (6 * δ)).Nonempty :=
      approxFixSingle_nonempty_of_translationLength_lt (by linarith)
    obtain ⟨w, hwF, hyw⟩ := (Metric.infDist_lt_iff hFne).mp
      (lt_of_le_of_lt hinf_le (show dist (γ y) y / 2 < d / 2 + 2 * δ by linarith))
    have hwx : dist w x < α := Metric.mem_ball.mp (hsub hwF)
    have htri := dist_triangle y w x
    linarith

/-- Strict-radius variant of `Metric.IsThinEllipticAt.of_approxFixSingle_subset_ball_length`
without `ProperSpace X`. -/
theorem IsThinEllipticAt.of_approxFixSingle_subset_ball_lt_length [TauCeti.IsLengthSpace X]
    {δ α' α : ℝ} (hδ_pos : 0 < δ) (hδ : IsGromovHyperbolicWith δ X) {γ : X ≃ᵢ X}
    (hγ : IsEllipticIsometry γ) (hα' : α' < α) {x : X}
    (hsub : approxFixSingle γ (6 * δ) ⊆ Metric.ball x α') :
    IsThinEllipticAt γ (α + 2 * δ) x := by
  refine ⟨hγ, fun d hd y hy ↦ ?_⟩
  rw [Metric.mem_ball]
  by_cases hy6 : y ∈ approxFixSingle γ (6 * δ)
  · have hball : dist y x < α' := Metric.mem_ball.mp (hsub hy6)
    linarith
  · have : Nonempty X := ⟨x⟩
    have hτ : translationLength γ ≤ 4 * δ :=
      translationLength_le_four_mul_delta_of_isElliptic hδ hγ
    have h6δ : max (translationLength γ) (5 * δ) < 6 * δ := max_lt (by linarith) (by linarith)
    have h28 := dist_ge_of_notMem_approxFixSingle_length hδ γ h6δ hy6
    have hy_disp : dist (γ y) y ≤ d := mem_approxFixSingle_iff.mp hy
    have hinf_le : Metric.infDist y (approxFixSingle γ (6 * δ)) ≤ d / 2 + 2 * δ := by linarith
    have hFne : (approxFixSingle γ (6 * δ)).Nonempty :=
      approxFixSingle_nonempty_of_translationLength_lt (by linarith)
    obtain ⟨w, hwF, hyw⟩ := (Metric.infDist_lt_iff hFne).mp
      (lt_of_le_of_lt hinf_le (show d / 2 + 2 * δ < d / 2 + 2 * δ + (α - α') by linarith))
    have hwx : dist w x < α' := Metric.mem_ball.mp (hsub hwF)
    have htri := dist_triangle y w x
    linarith

/-- Non-proper closed-ball variant of
`Metric.IsThinEllipticAt.of_approxFixSingle_subset_ball_length`: without `ProperSpace X`,
`approxFixSingle γ d ⊆ Metric.closedBall x (d / 2 + (α + 2 * δ))`. -/
theorem IsThinEllipticAt.subset_closedBall_of_approxFixSingle_subset_ball_length
    [TauCeti.IsLengthSpace X] {δ α : ℝ} (hδ_pos : 0 < δ) (hδ : IsGromovHyperbolicWith δ X)
    {γ : X ≃ᵢ X} (hγ : IsEllipticIsometry γ) {x : X}
    (hsub : approxFixSingle γ (6 * δ) ⊆ Metric.ball x α) {d : ℝ} (hd : 0 ≤ d) :
    approxFixSingle γ d ⊆ Metric.closedBall x (d / 2 + (α + 2 * δ)) := fun y hy ↦ by
  rw [Metric.mem_closedBall]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hlt := (IsThinEllipticAt.of_approxFixSingle_subset_ball_lt_length hδ_pos hδ hγ
    (show α < α + ε by linarith) hsub).subset_ball hd hy
  rw [Metric.mem_ball] at hlt
  linarith

private lemma gromovProduct_sub_basepoint_le' (o₁ o₂ x y : X) :
    gromovProduct o₁ x y - gromovProduct o₂ x y ≤ dist o₁ o₂ := by
  rw [gromovProduct_eq, gromovProduct_eq]
  have h1 := dist_triangle o₁ o₂ x
  have h2 := dist_triangle o₁ o₂ y
  linarith

private lemma gromovProduct_sub_left_le' (o x₁ x₂ y : X) :
    gromovProduct o x₁ y - gromovProduct o x₂ y ≤ dist x₁ x₂ := by
  rw [gromovProduct_eq, gromovProduct_eq]
  have h1 := dist_triangle o x₂ x₁
  have h2 := dist_triangle x₂ x₁ y
  rw [dist_comm x₂ x₁] at h1 h2
  linarith

private lemma gromovSeqEquiv_change_bp' {o₁ o₂ : X} {u v : ℕ → X}
    (huv : GromovSeqEquiv o₁ u v) : GromovSeqEquiv o₂ u v := fun M ↦
  let ⟨N, hN⟩ := huv (M + dist o₁ o₂)
  ⟨N, fun m hm n hn ↦ by
    have h := gromovProduct_sub_basepoint_le' o₁ o₂ (u m) (v n)
    linarith [hN m hm n hn]⟩

private lemma gromovSeqEquiv_trans'' {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {u v w : ℕ → X} (huv : GromovSeqEquiv o u v) (hvw : GromovSeqEquiv o v w) :
    GromovSeqEquiv o u w := fun M ↦ by
  obtain ⟨N₁, hN₁⟩ := huv (M + δ)
  obtain ⟨N₂, hN₂⟩ := hvw (M + δ)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have h1 := hN₁ m ((le_max_left N₁ N₂).trans hm) m ((le_max_left N₁ N₂).trans hm)
  have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
  have hgp := hδ.le_gromovProduct o (u m) (v m) (w n)
  linarith [le_min h1 h2]

private lemma gromovSeqEquiv_pow_of_points [IsGromovHyperbolic X] {γ : X ≃ᵢ X}
    (hγ : IsLoxodromicIsometry γ) (x o : X) :
    GromovSeqEquiv o (fun n : ℕ ↦ (γ ^ n) x) (fun n : ℕ ↦ (γ ^ n) o) := fun M ↦ by
  obtain ⟨N, hN⟩ := hγ.isGromovSeq_pow o (M + dist x o)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := gromovProduct_sub_left_le' o ((γ ^ m) o) ((γ ^ m) x) ((γ ^ n) o)
  have hiso : dist ((γ ^ m) o) ((γ ^ m) x) = dist o x := (γ ^ m).dist_eq o x
  rw [dist_comm o x] at hiso
  linarith [hN m hm n hn]

/-- **Local-to-Global Thinness (Loxodromic Case on Length Spaces)**: on a $\delta$-hyperbolic
length space ($\delta > 0$), if $\mathrm{approxFix}(\gamma, \tau(\gamma) + 5\delta)$ is contained
in the $\alpha$-thickening of an $L$-local $(1, \delta)$-quasi-geodesic $c$ joining $\gamma^-$ to
$\gamma^+$ ($L > 12\delta$), then $\gamma$ is $(\alpha + 6\delta)$-thin loxodromic. -/
theorem IsThinLoxodromic.of_approxFixSingle_subset_thickening_length
    [TauCeti.IsLengthSpace X] [IsGromovHyperbolic X] {δ α L : ℝ}
    (hδ_pos : 0 < δ) (hδ : IsGromovHyperbolicWith δ X)
    {γ : X ≃ᵢ X} (hγ : IsLoxodromicIsometry γ)
    {c : ℝ → X} (hc : IsLocalQuasiGeodesic L 1 δ Set.univ c) (hL : 12 * δ < L) (o : X)
    (hc_neg : GromovSeqEquiv o (fun n : ℕ ↦ (γ⁻¹ ^ n) o) (fun n : ℕ ↦ c (-(n : ℝ))))
    (hc_pos : GromovSeqEquiv o (fun n : ℕ ↦ (γ ^ n) o) (fun n : ℕ ↦ c (n : ℝ)))
    (hsub : approxFixSingle γ (translationLength γ + 5 * δ) ⊆
      Metric.thickening α (Set.range c)) :
    IsThinLoxodromic γ (α + 6 * δ) := by
  have : Nonempty X := hγ.nonempty
  have heqv : ∀ (z : X) (t : ℝ),
      GromovSeqEquiv (c t) (fun n : ℕ ↦ (γ⁻¹ ^ n) z) (fun n : ℕ ↦ c (-(n : ℝ))) ∧
        GromovSeqEquiv (c t) (fun n : ℕ ↦ (γ ^ n) z) (fun n : ℕ ↦ c (n : ℝ)) := fun z t ↦
    ⟨gromovSeqEquiv_change_bp' (gromovSeqEquiv_trans'' hδ
        (gromovSeqEquiv_pow_of_points hγ.inv z o) hc_neg),
      gromovSeqEquiv_change_bp' (gromovSeqEquiv_trans'' hδ
        (gromovSeqEquiv_pow_of_points hγ z o) hc_pos)⟩
  refine ⟨hγ, fun d _ y hy ↦ ?_⟩
  let d₀ : ℝ := translationLength γ + 5 * δ
  let F : Set X := approxFixSingle γ d₀
  have hτ_pos : 0 < translationLength γ := hγ.translationLength_pos
  have hτ_lt : translationLength γ < d₀ := by dsimp only [d₀]; linarith
  have hd₀ : max (translationLength γ) (5 * δ) < d₀ :=
    max_lt hτ_lt (by dsimp only [d₀]; linarith)
  have hτ_le : translationLength γ ≤ d :=
    (translationLength_le_dist γ y).trans (by rw [dist_comm]; exact mem_approxFixSingle_iff.mp hy)
  by_cases hyF : y ∈ F
  · obtain ⟨_, ⟨t, rfl⟩, hyt⟩ := Metric.mem_thickening_iff.mp (hsub hyF)
    have hext := extGromovProduct_le_of_isLocalQuasiGeodesic hδ hc hL t y
      (hγ.inv.isGromovSeq_pow y) (hγ.isGromovSeq_pow y) (heqv y t).1 (heqv y t).2
    exact hext.trans (ENNReal.ofReal_le_ofReal (by linarith))
  · have h28 := dist_ge_of_notMem_approxFixSingle_length hδ γ hd₀ hyF
    have hy_disp : dist (γ y) y ≤ d := mem_approxFixSingle_iff.mp hy
    have hinf_le : Metric.infDist y F ≤ (d - translationLength γ) / 2 + (5 / 2) * δ := by
      dsimp only [d₀] at h28; linarith
    obtain ⟨z₀, hz₀F⟩ := approxFixSingle_nonempty_of_translationLength_lt hτ_lt
    have hFne : F.Nonempty := ⟨z₀, hz₀F⟩
    obtain ⟨_, ⟨t₀, rfl⟩, hz₀t₀⟩ := Metric.mem_thickening_iff.mp (hsub hz₀F)
    have hα_pos : 0 < α := dist_nonneg.trans_lt hz₀t₀
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨z, hzF, hyz⟩ := (Metric.infDist_lt_iff hFne).mp
      (lt_add_of_pos_right (Metric.infDist y F) (NNReal.coe_pos.mpr hε))
    obtain ⟨_, ⟨t, rfl⟩, hzt⟩ := Metric.mem_thickening_iff.mp (hsub hzF)
    have hext := extGromovProduct_le_of_isLocalQuasiGeodesic hδ hc hL t y
      (hγ.inv.isGromovSeq_pow y) (hγ.isGromovSeq_pow y) (heqv y t).1 (heqv y t).2
    have htri := dist_triangle y z (c t)
    have hnn : 0 ≤ (d - translationLength γ) / 2 + (α + 6 * δ) :=
      add_nonneg (by linarith) (add_nonneg hα_pos.le (mul_nonneg (by norm_num) hδ.nonneg))
    refine hext.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hnn (NNReal.coe_nonneg ε)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end SingletonLengthThinness

end Metric

namespace MulAction

open Metric

private def smulIsometryEquiv (Γ X : Type*) [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] (g : Γ) : X ≃ᵢ X where
  toEquiv := MulAction.toPerm g
  isometry_toFun := isometry_smul X g

@[simp]
private lemma smulIsometryEquiv_apply (Γ X : Type*) [Group Γ] [PseudoMetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] (g : Γ) (x : X) :
    smulIsometryEquiv Γ X g x = g • x := rfl

/-- Pointwise $\ell^\infty$-energy lower bound outside $\mathrm{Fix}(\varphi(U), d)$ on a
nonempty $\delta$-hyperbolic length space. -/
theorem homEnergyLInfAt_ge_of_notMem_actionApproxFix {G Γ X : Type*}
    [Group G] [Group Γ] [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    [TauCeti.IsLengthSpace X] [Nonempty X] {δ d : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (φ : G →* Γ) (U : Finset G)
    (hE : homEnergyLInf X φ U + 2 * δ < d) (hd : 3 * δ < d) {x : X}
    (hx : x ∉ actionApproxFix Γ X (φ '' (U : Set G)) d) :
    2 * Metric.infDist x (actionApproxFix Γ X (φ '' (U : Set G)) d) + d - 6 * δ ≤
      homEnergyLInfAt φ U x := by
  let V : Set (X ≃ᵢ X) := (fun u : G ↦ smulIsometryEquiv Γ X (φ u)) '' (U : Set G)
  have hfix : Metric.approxFix V d = actionApproxFix Γ X (φ '' (U : Set G)) d := by
    ext y
    simp only [Metric.mem_approxFix, mem_actionApproxFix, V, Set.mem_image, Finset.mem_coe,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, smulIsometryEquiv_apply]
  have hxV : x ∉ Metric.approxFix V d := hfix ▸ hx
  have hsup_le : ∀ y : X, (⨆ γ ∈ V, edist (γ y) y) ≤ ENNReal.ofReal (homEnergyLInfAt φ U y) :=
    fun y ↦ by
      refine iSup₂_le ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [smulIsometryEquiv_apply, edist_dist]
      exact ENNReal.ofReal_le_ofReal (le_homEnergyLInfAt φ y hu)
  have hEV : isometrySetEnergy V + ENNReal.ofReal (2 * δ) < ENNReal.ofReal d := by
    have hδ_nn : 0 ≤ δ := hδ.nonneg
    let r : ℝ := (homEnergyLInf X φ U + (d - 2 * δ)) / 2
    have hr_gt : homEnergyLInf X φ U < r := by dsimp only [r]; linarith
    have hr_lt : r + 2 * δ < d := by dsimp only [r]; linarith
    rw [homEnergyLInf_def] at hr_gt
    obtain ⟨_, ⟨o, rfl⟩, ho⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hr_gt
    dsimp only at ho
    have hr_pos : 0 < r := (homEnergyLInfAt_nonneg φ U o).trans_lt ho
    have hE_le : isometrySetEnergy V ≤ ENNReal.ofReal (homEnergyLInfAt φ U o) := by
      rw [isometrySetEnergy_def]
      exact iInf_le_of_le o (hsup_le o)
    have hE_lt : isometrySetEnergy V < ENNReal.ofReal r :=
      hE_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr ho)
    have hadd : ENNReal.ofReal r + ENNReal.ofReal (2 * δ) < ENNReal.ofReal d := by
      rw [← ENNReal.ofReal_add hr_pos.le (by linarith)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hr_lt
    exact (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hE_lt).trans hadd
  have hbound := (Metric.edist_sup_ge_of_notMem_approxFix hδ V hEV hd hxV).trans (hsup_le x)
  rw [hfix] at hbound
  by_cases hneg : 2 * Metric.infDist x (actionApproxFix Γ X (φ '' (U : Set G)) d) + d - 6 * δ ≤ 0
  · exact hneg.trans (homEnergyLInfAt_nonneg φ U x)
  · push Not at hneg
    exact (ENNReal.ofReal_le_ofReal_iff (homEnergyLInfAt_nonneg φ U x)).mp hbound

/-- Weakened $10\delta$ pointwise $\ell^\infty$-energy lower bound outside
$\mathrm{Fix}(\varphi(U), d)$ on a nonempty $\delta$-hyperbolic length space. -/
theorem homEnergyLInfAt_ge_of_notMem_actionApproxFix_ten_delta {G Γ X : Type*}
    [Group G] [Group Γ] [PseudoMetricSpace X] [MulAction Γ X] [IsIsometricSMul Γ X]
    [TauCeti.IsLengthSpace X] [Nonempty X] {δ d : ℝ}
    (hδ : Metric.IsGromovHyperbolicWith δ X) (φ : G →* Γ) (U : Finset G)
    (hE : homEnergyLInf X φ U + 2 * δ < d) (hd : 3 * δ < d) {x : X}
    (hx : x ∉ actionApproxFix Γ X (φ '' (U : Set G)) d) :
    2 * Metric.infDist x (actionApproxFix Γ X (φ '' (U : Set G)) d) + d - 10 * δ ≤
      homEnergyLInfAt φ U x := by
  have h6 := homEnergyLInfAt_ge_of_notMem_actionApproxFix hδ φ U hE hd hx
  linarith [hδ.nonneg]

end MulAction

/-! ### 5. Concrete 0-Axiom Positive and Negative Witnesses on $\mathbb{R}$ -/

section RealWitnesses

namespace Metric

open scoped Metric.IsometryAction

private lemma addRight_one_pow_zero (n : ℕ) :
    ((IsometryEquiv.addRight (1 : ℝ)) ^ n) 0 = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [add_comm m 1, pow_add, pow_one, IsometryEquiv.mul_apply, ih]
    simp [add_comm]

private lemma addRight_one_inv_pow_zero (n : ℕ) :
    ((IsometryEquiv.addRight (1 : ℝ))⁻¹ ^ n) 0 = -(n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [add_comm m 1, pow_add, pow_one, IsometryEquiv.mul_apply, ih]
    have h1 : (IsometryEquiv.addRight (1 : ℝ)) (-(m : ℝ) - 1) = -(m : ℝ) := by
      change -(m : ℝ) - 1 + 1 = -(m : ℝ)
      ring
    have h2 : (IsometryEquiv.addRight (1 : ℝ))⁻¹ (-(m : ℝ)) = -(m : ℝ) - 1 :=
      (IsometryEquiv.addRight (1 : ℝ)).symm_apply_eq.mpr h1.symm
    rw [h2]
    push_cast
    ring

/-- Positive witness on $\mathbb{R}$: the unit translation $\gamma(x) = x + 1$ has translation
length $1$ and stable translation length $1$ at $0$, saturating
`Metric.translationLength_le_stableTranslationLength_add_eight_delta` at $\delta = 0$. -/
theorem translationLength_addRight_real :
    translationLength (IsometryEquiv.addRight (1 : ℝ)) = 1 ∧
      isometryStableTranslationLength (IsometryEquiv.addRight (1 : ℝ)) 0 = 1 := by
  let γ : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight (1 : ℝ)
  have hdist : ∀ x : ℝ, dist x (γ x) = 1 := fun x ↦ by
    rw [Real.dist_eq]
    change |x - (x + 1)| = 1
    norm_num
  have hτ : translationLength γ = 1 := by
    rw [translationLength_def]
    have hrange : (Set.range fun x : ℝ ↦ dist x (γ x)) = {1} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff, hdist]
      exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, hr.symm⟩⟩
    rw [hrange, csInf_singleton]
  have hstab : isometryStableTranslationLength γ 0 = 1 := by
    rw [isometryStableTranslationLength_def]
    have hrange :
        (Set.range fun n : ℕ ↦ dist (0 : ℝ) ((γ ^ (n + 1)) 0) / ((n + 1 : ℕ) : ℝ)) = {1} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨0, ?_⟩⟩
      · rintro ⟨n, rfl⟩
        rw [addRight_one_pow_zero, Real.dist_eq, zero_sub, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _),
          div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
      · rw [hr, zero_add, pow_one, Real.dist_eq]
        change |(0 : ℝ) - (0 + 1)| / ((1 : ℕ) : ℝ) = 1
        norm_num
    rw [hrange, csInf_singleton]
  exact ⟨hτ, hstab⟩

/-- Positive witness for `Metric.isometryAxisUnion` and `Metric.isometryCylinder`: for unit
translation on $\mathbb{R}$ and $\delta = 1$, $0$ lies in both $U_\gamma$ and $Y_\gamma$. -/
theorem zero_mem_isometryAxisUnion_and_cylinder_addRight_real :
    let γ : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight (1 : ℝ)
    let hγ : IsLoxodromicIsometry γ :=
      ⟨0, by rw [translationLength_addRight_real.2]; exact zero_lt_one⟩
    (0 : ℝ) ∈ isometryAxisUnion 1 γ hγ ∧ (0 : ℝ) ∈ isometryCylinder 1 γ hγ := by
  dsimp only
  let γ : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight (1 : ℝ)
  have hγ : IsLoxodromicIsometry γ :=
    ⟨0, by rw [translationLength_addRight_real.2]; exact zero_lt_one⟩
  have hc : IsLocalQuasiGeodesic 13 1 1 Set.univ (id : ℝ → ℝ) := fun a b _ _ _ ↦
    ⟨le_rfl, zero_le_one, fun s t ↦ by
      simp only [Subtype.dist_eq, Real.dist_eq, id_eq, inv_one, one_mul]
      exact ⟨by linarith [abs_nonneg (s.1 - t.1)], by linarith⟩⟩
  have hneg : GromovSeqEquiv (0 : ℝ) (fun n : ℕ ↦ (γ⁻¹ ^ n) (0 : ℝ))
      (fun n : ℕ ↦ (id : ℝ → ℝ) (-(n : ℝ))) := fun M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (max M 0)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmR : max M 0 ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
    have hnR : max M 0 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    dsimp only [γ]
    rw [addRight_one_inv_pow_zero]
    simp only [id_eq, gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    rcases le_total m n with hmn | hnm
    · have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      rw [show -(m : ℝ) - -(n : ℝ) = (n : ℝ) - m by ring, abs_of_nonneg (by linarith)]
      linarith [le_max_left M 0]
    · have hle : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      rw [show -(m : ℝ) - -(n : ℝ) = -((m : ℝ) - n) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      linarith [le_max_left M 0]
  have hpos : GromovSeqEquiv (0 : ℝ) (fun n : ℕ ↦ (γ ^ n) (0 : ℝ))
      (fun n : ℕ ↦ (id : ℝ → ℝ) (n : ℝ)) := fun M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (max M 0)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmR : max M 0 ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
    have hnR : max M 0 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    dsimp only [γ]
    rw [addRight_one_pow_zero]
    simp only [id_eq, gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    rcases le_total m n with hmn | hnm
    · have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      rw [show (m : ℝ) - n = -((n : ℝ) - m) by ring, abs_neg, abs_of_nonneg (by linarith)]
      linarith [le_max_left M 0]
    · have hle : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      rw [abs_of_nonneg (by linarith)]
      linarith [le_max_left M 0]
  have hU : (0 : ℝ) ∈ isometryAxisUnion 1 γ hγ :=
    ⟨13, id, 0, by norm_num, hc, hneg, hpos, ⟨0, rfl⟩⟩
  exact ⟨hU, isometryAxisUnion_subset_isometryCylinder zero_lt_one γ hγ hU⟩

/-- Negative witness for `Metric.isometryCylinder`: at $\delta = 0$, the cylinder $Y_\gamma$ is
empty, showing positivity $0 < \delta$ is necessary in
`Metric.isometryAxisUnion_subset_isometryCylinder`. -/
theorem zero_notMem_isometryCylinder_zero_addRight_real :
    let γ : ℝ ≃ᵢ ℝ := IsometryEquiv.addRight (1 : ℝ)
    let hγ : IsLoxodromicIsometry γ :=
      ⟨0, by rw [translationLength_addRight_real.2]; exact zero_lt_one⟩
    (0 : ℝ) ∉ isometryCylinder 0 γ hγ := by
  intro γ hγ h
  rw [mem_isometryCylinder_iff, mul_zero, ENNReal.ofReal_zero] at h
  exact (not_lt_of_ge bot_le) h

/-- Positive and negative witnesses on $\mathbb{R}$ for `Metric.approxFix` and
`Metric.edist_sup_ge_of_notMem_approxFix`: for reflection $\gamma(x) = -x$,
$\mathrm{approxFix}(\{\gamma\}, 2) = [-1, 1]$, $0 \in \mathrm{approxFix}(\{\gamma\}, 2)$,
$3 \notin \mathrm{approxFix}(\{\gamma\}, 2)$, and
$\sup_{\gamma' \in \{\gamma\}} \mathrm{edist}(\gamma' 3, 3) = \mathrm{ofReal}(6) \ge
\mathrm{ofReal}(2\,\mathrm{infDist}(3, [-1, 1]) + 2 - 6 \cdot 0)$. -/
theorem approxFix_neg_real_witnesses :
    let U : Set (ℝ ≃ᵢ ℝ) := {IsometryEquiv.neg ℝ}
    approxFix U 2 = Set.Icc (-1 : ℝ) 1 ∧
      (0 : ℝ) ∈ approxFix U 2 ∧
      (3 : ℝ) ∉ approxFix U 2 ∧
      ENNReal.ofReal (2 * Metric.infDist (3 : ℝ) (approxFix U 2) + 2 - 6 * 0) ≤
        ⨆ γ ∈ U, edist (γ (3 : ℝ)) 3 := by
  dsimp only
  let U : Set (ℝ ≃ᵢ ℝ) := {IsometryEquiv.neg ℝ}
  have hfix : approxFix U 2 = Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [U, mem_approxFix, Set.mem_singleton_iff, forall_eq, Real.dist_eq, Set.mem_Icc]
    change |-x - x| ≤ 2 ↔ -1 ≤ x ∧ x ≤ 1
    rw [show -x - x = -(2 * x) by ring, abs_neg, abs_mul, abs_two]
    constructor
    · intro h
      have hx : |x| ≤ 1 := by linarith
      exact abs_le.mp hx
    · rintro ⟨h1, h2⟩
      have hx : |x| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
      linarith
  have h0 : (0 : ℝ) ∈ approxFix U 2 := by
    rw [hfix]; norm_num
  have h3 : (3 : ℝ) ∉ approxFix U 2 := by
    rw [hfix]; norm_num
  have hE : isometrySetEnergy U + ENNReal.ofReal (2 * 0) < ENNReal.ofReal 2 := by
    have hE0 : isometrySetEnergy U = 0 := by
      rw [isometrySetEnergy_singleton]
      refine le_antisymm ?_ bot_le
      refine iInf_le_of_le (0 : ℝ) ?_
      simp
    rw [hE0, mul_zero, ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_pos]
    norm_num
  have hbound := edist_sup_ge_of_notMem_approxFix isGromovHyperbolicWith_zero_real U hE
    (by norm_num : (3 : ℝ) * 0 < 2) h3
  exact ⟨hfix, h0, h3, hbound⟩

/-- Positive witness for `Metric.IsThinEllipticAt.of_approxFixSingle_subset_ball_lt_length` on
$\mathbb{R}$ (with $\delta = 1$): reflection $x \mapsto -x$ satisfies
$\mathrm{approxFix}(\gamma, 6) = [-3, 3] \subseteq B(0, 4)$, hence is $7$-thin elliptic at $0$. -/
theorem isThinEllipticAt_neg_real_seven_of_length :
    IsThinEllipticAt (IsometryEquiv.neg ℝ) (5 + 2 * 1) 0 := by
  have hδ : IsGromovHyperbolicWith 1 ℝ := isGromovHyperbolicWith_zero_real.mono zero_le_one
  have hell : IsEllipticIsometry (IsometryEquiv.neg ℝ) :=
    (isThinEllipticAt_neg_real zero_lt_one).isEllipticIsometry
  have hsub : approxFixSingle (IsometryEquiv.neg ℝ) (6 * 1) ⊆ Metric.ball (0 : ℝ) 4 := by
    intro y hy
    rw [mem_approxFixSingle_iff, Real.dist_eq] at hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    change |-y - y| ≤ 6 * 1 at hy
    rw [show -y - y = -(2 * y) by ring, abs_neg, abs_mul, abs_two] at hy
    have hy' : |y| ≤ 3 := by linarith
    have h1 := (abs_le.mp hy').1
    have h2 := (abs_le.mp hy').2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact IsThinEllipticAt.of_approxFixSingle_subset_ball_lt_length (δ := 1) (α' := 4) (α := 5)
    zero_lt_one hδ hell (by norm_num) hsub

end Metric

namespace MulAction

open Metric
open scoped Metric.IsometryAction

/-- Positive and negative witnesses on $\mathbb{R}$ for
`MulAction.homEnergyLInfAt_ge_of_notMem_actionApproxFix`: for the reflection representation
$\varphi : \mathrm{Multiplicative}\,\mathbb{Z} \to^* (\mathbb{R} \simeq_i \mathbb{R})$ sending
$1 \mapsto (x \mapsto -x)$ and $U = \{1\}$, $3 \notin \mathrm{Fix}(\varphi(U), 2)$ and
$2\,\mathrm{infDist}(3, \mathrm{Fix}(\varphi(U), 2)) + 2 - 6 \cdot 0 \le
\lambda_\infty(\varphi, U, 3)$. -/
theorem homEnergyLInfAt_neg_real_three :
    let φ : Multiplicative ℤ →* (ℝ ≃ᵢ ℝ) := isometryZPowHom (IsometryEquiv.neg ℝ)
    let U : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
    (3 : ℝ) ∉ actionApproxFix (ℝ ≃ᵢ ℝ) ℝ (φ '' (U : Set (Multiplicative ℤ))) 2 ∧
      2 * Metric.infDist (3 : ℝ)
        (actionApproxFix (ℝ ≃ᵢ ℝ) ℝ (φ '' (U : Set (Multiplicative ℤ))) 2) + 2 - 6 * 0 ≤
        homEnergyLInfAt φ U (3 : ℝ) := by
  dsimp only
  let φ : Multiplicative ℤ →* (ℝ ≃ᵢ ℝ) := isometryZPowHom (IsometryEquiv.neg ℝ)
  let U : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  have himg : φ '' (U : Set (Multiplicative ℤ)) = {IsometryEquiv.neg ℝ} := by
    ext γ
    simp only [U, Finset.coe_singleton, Set.image_singleton, Set.mem_singleton_iff, φ,
      isometryZPowHom_ofAdd, zpow_one]
  have hfix : actionApproxFix (ℝ ≃ᵢ ℝ) ℝ (φ '' (U : Set (Multiplicative ℤ))) 2 =
      Set.Icc (-1 : ℝ) 1 := by
    rw [himg]
    ext x
    simp only [mem_actionApproxFix, Set.mem_singleton_iff, forall_eq, Set.mem_Icc]
    change dist ((IsometryEquiv.neg ℝ) x) x ≤ 2 ↔ -1 ≤ x ∧ x ≤ 1
    rw [Real.dist_eq]
    change |-x - x| ≤ 2 ↔ -1 ≤ x ∧ x ≤ 1
    rw [show -x - x = -(2 * x) by ring, abs_neg, abs_mul, abs_two]
    constructor
    · intro h
      have hx : |x| ≤ 1 := by linarith
      exact abs_le.mp hx
    · rintro ⟨h1, h2⟩
      have hx : |x| ≤ 1 := abs_le.mpr ⟨h1, h2⟩
      linarith
  have h3 : (3 : ℝ) ∉ actionApproxFix (ℝ ≃ᵢ ℝ) ℝ (φ '' (U : Set (Multiplicative ℤ))) 2 := by
    rw [hfix]; norm_num
  have hE : homEnergyLInf ℝ φ U + 2 * 0 < 2 := by
    have h0 : homEnergyLInfAt φ U (0 : ℝ) = 0 := by
      rw [homEnergyLInfAt_def]
      simp only [U, φ, Finset.sup'_singleton, isometryZPowHom_ofAdd, zpow_one]
      change dist ((IsometryEquiv.neg ℝ) 0) (0 : ℝ) = 0
      simp
    have hle : homEnergyLInf ℝ φ U ≤ 0 := h0 ▸ homEnergyLInf_le_at φ U (0 : ℝ)
    linarith
  exact ⟨h3, homEnergyLInfAt_ge_of_notMem_actionApproxFix
    isGromovHyperbolicWith_zero_real φ U hE (by norm_num : (3 : ℝ) * 0 < 2) h3⟩

end MulAction

end RealWitnesses
