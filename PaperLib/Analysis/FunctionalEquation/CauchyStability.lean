module

public import PaperLib.Analysis.Convex.ConvexEnvelope
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Real.CauchyFunctional
import PaperLib.Topology.EMetricSpace.ScalingContraction
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Local and Multivariate Hyers–Skof–Kominek Stability

Foundational stability theory for Cauchy's additive functional equation on global, half-line,
bounded-interval, box, and $\ell_1$-ball domains with values in real Banach spaces, following
Hyers (1941), Skof (1983), and Kominek (1989).

## Main declarations

- `Analysis.IsThetaAdditiveOn`, `Analysis.isThetaAdditiveOn_def`, `Analysis.isThetaAdditiveOn_iff`,
  `Analysis.IsThetaAdditiveOn.mono`, `Analysis.IsThetaAdditiveOn.mono_bound`,
  `Analysis.IsThetaAdditiveOn.norm_zero_le`, `Analysis.IsThetaAdditiveOn.of_addMonoidHom`,
  `Analysis.IsThetaAdditiveOn.comp_addMonoidHom`:
  $\theta$-additivity predicate on a subset `E` of an additive domain and its functorial API.
- `Analysis.eq_smul_one_of_bddAbove_norm_Ioo`,
  `Analysis.continuousLinearMap_of_addMonoidHom_near_continuousAt`:
  Darboux–Hahn–Banach automatic `ℝ`-linearity for additive maps `ℝ →+ X` bounded on an open
  interval or near a continuity point of an approximating function.
- `Analysis.hyers_additive_stability_real`, `Analysis.skof_additive_stability_Ici`,
  `Analysis.skofExtension`, `Analysis.skofExtension_def`, `Analysis.skofExtension_apply`,
  `Analysis.norm_sub_skofExtension_le`, `Analysis.skofExtension_isThetaAdditiveOn`,
  `Analysis.skof_additive_stability_Ico`, `Analysis.skof_additive_stability_Icc`:
  Hyers stability on `ℝ`, Skof stability on `[0, ∞)`, Skof tiling extension and local stability
  on `[-T, T)` (with bound `3 * θ`), and closed-interval extension on `[-T, T]`.
- `Analysis.norm_sum_single_sub_le`, `Analysis.kominek_additive_stability_box`,
  `Analysis.kominek_additive_stability_univ`, `Analysis.kominek_additive_stability_closed_l1Ball`,
  `Analysis.kominek_additive_stability_l1Ball`,
  `EuclideanSpace.kominek_additive_stability_box`,
  `EuclideanSpace.kominek_additive_stability_univ`,
  `EuclideanSpace.kominek_additive_stability_closed_l1Ball`,
  `EuclideanSpace.kominek_additive_stability_l1Ball`:
  Kominek's multivariate stability on boxes `[-T, T)^d`, global `ℝ^d`, and open/closed
  $\ell_1$-balls (using `Convex.l1Norm` on `Fin d → ℝ` and `EuclideanSpace.l1Norm` on
  `EuclideanSpace ℝ (Fin d)`) with bound `(4 * d - 1) * θ` (`0 < d`).
- `Analysis.kominek_additive_stability_witness`, `Analysis.not_kominek_additive_bound_zero_dim`,
  `Analysis.exists_zero_additive_not_bdd_from_continuousLinear`:
  positive continuous witness, `d = 0` dimension-positivity sharpness witness, and Hamel
  discontinuity sharpness witness.

-
  (`\label{sec:cauchy-stab:main}`):
  - `\label{def:cauchy-stab:theta-additive}`: `Analysis.IsThetaAdditiveOn`,
    `Analysis.isThetaAdditiveOn_def`, `Analysis.isThetaAdditiveOn_iff`,
    `Analysis.IsThetaAdditiveOn.mono`, `Analysis.IsThetaAdditiveOn.mono_bound`,
    `Analysis.IsThetaAdditiveOn.norm_zero_le`, `Analysis.IsThetaAdditiveOn.of_addMonoidHom`,
    `Analysis.IsThetaAdditiveOn.comp_addMonoidHom`.
  - `\label{lem:cauchy-stab:darboux-linearity}`: `Analysis.eq_smul_one_of_bddAbove_norm_Ioo`,
    `Analysis.continuousLinearMap_of_addMonoidHom_near_continuousAt`
    (Darboux, *Math. Ann.* 9 (1875), 563–571; Kuczma, *An Introduction to the Theory of Functional
    Equations and Inequalities*, 2nd ed., 2009).
  - `\label{thm:cauchy-stab:hyers-real}`: `Analysis.hyers_additive_stability_real`
    (Hyers, *Proc. Nat. Acad. Sci. U.S.A.* 27 (1941), 222–224).
  - `\label{thm:cauchy-stab:skof-half-line}`: `Analysis.skof_additive_stability_Ici`
    (Skof, *Atti Accad. Sci. Torino Cl. Sci. Fis. Mat. Natur.* 117 (1983), 377–389).
  - `\label{thm:cauchy-stab:skof-interval}`: `Analysis.skofExtension`,
    `Analysis.skofExtension_def`, `Analysis.skofExtension_apply`,
    `Analysis.norm_sub_skofExtension_le`, `Analysis.skofExtension_isThetaAdditiveOn`,
    `Analysis.skof_additive_stability_Ico` (Skof, 1983).
  - `\label{cor:cauchy-stab:skof-closed-interval}`: `Analysis.skof_additive_stability_Icc`.
  - `\label{thm:cauchy-stab:kominek-box}`: `Analysis.norm_sum_single_sub_le`,
    `Analysis.kominek_additive_stability_box`, `Analysis.kominek_additive_stability_univ`,
    `EuclideanSpace.kominek_additive_stability_box`,
    `EuclideanSpace.kominek_additive_stability_univ`
    (Kominek, *Demonstratio Math.* 22 (1989), 499–507).
  - `\label{thm:cauchy-stab:kominek-l1ball}`:
    `Analysis.kominek_additive_stability_closed_l1Ball`,
    `Analysis.kominek_additive_stability_l1Ball`,
    `EuclideanSpace.kominek_additive_stability_closed_l1Ball`,
    `EuclideanSpace.kominek_additive_stability_l1Ball` (Kominek, 1989).
  - `\label{prop:cauchy-stab:witnesses}`: `Analysis.kominek_additive_stability_witness`,
    `Analysis.not_kominek_additive_bound_zero_dim`,
    `Analysis.exists_zero_additive_not_bdd_from_continuousLinear`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Analysis

section Predicates

/-- A function `g : V → X` is `θ`-additive on `E : Set V` if `‖g (x + y) - g x - g y‖ ≤ θ`
whenever `x ∈ E`, `y ∈ E`, and `x + y ∈ E`. -/
def IsThetaAdditiveOn {V X : Type*} [Add V] [NormedAddCommGroup X]
    (θ : ℝ) (E : Set V) (g : V → X) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E → ‖g (x + y) - g x - g y‖ ≤ θ

/-- Definitional unfolding of `Analysis.IsThetaAdditiveOn`. -/
theorem isThetaAdditiveOn_def {V X : Type*} [Add V] [NormedAddCommGroup X]
    (θ : ℝ) (E : Set V) (g : V → X) :
    IsThetaAdditiveOn θ E g =
      ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E → ‖g (x + y) - g x - g y‖ ≤ θ :=
  rfl

/-- Characterization of `Analysis.IsThetaAdditiveOn` by pairwise defect bounds on `E`. -/
@[simp, grind =]
theorem isThetaAdditiveOn_iff {V X : Type*} [Add V] [NormedAddCommGroup X]
    (θ : ℝ) (E : Set V) (g : V → X) :
    IsThetaAdditiveOn θ E g ↔
      ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E → ‖g (x + y) - g x - g y‖ ≤ θ :=
  Iff.rfl

/-- Restricting the domain preserves `Analysis.IsThetaAdditiveOn`. -/
theorem IsThetaAdditiveOn.mono {V X : Type*} [Add V] [NormedAddCommGroup X]
    {θ : ℝ} {E₁ E₂ : Set V} {g : V → X} (h : IsThetaAdditiveOn θ E₂ g) (hsub : E₁ ⊆ E₂) :
    IsThetaAdditiveOn θ E₁ g :=
  fun x hx y hy hxy ↦ h x (hsub hx) y (hsub hy) (hsub hxy)

/-- Increasing the defect bound preserves `Analysis.IsThetaAdditiveOn`. -/
theorem IsThetaAdditiveOn.mono_bound {V X : Type*} [Add V] [NormedAddCommGroup X]
    {θ₁ θ₂ : ℝ} {E : Set V} {g : V → X} (h : IsThetaAdditiveOn θ₁ E g) (hle : θ₁ ≤ θ₂) :
    IsThetaAdditiveOn θ₂ E g :=
  fun x hx y hy hxy ↦ (h x hx y hy hxy).trans hle

/-- If `0 ∈ E` and `g` is `θ`-additive on `E`, then `‖g 0‖ ≤ θ`. -/
theorem IsThetaAdditiveOn.norm_zero_le {V X : Type*} [AddZeroClass V] [NormedAddCommGroup X]
    {θ : ℝ} {E : Set V} {g : V → X} (h : IsThetaAdditiveOn θ E g) (h0 : (0 : V) ∈ E) :
    ‖g 0‖ ≤ θ := by
  have h00 := h 0 h0 0 h0 (by simpa only [add_zero] using h0)
  simpa only [add_zero, sub_self, zero_sub, norm_neg] using h00

/-- Every additive homomorphism `G : V →+ X` is `θ`-additive on any set `E` for `0 ≤ θ`. -/
theorem IsThetaAdditiveOn.of_addMonoidHom {V X : Type*} [AddZeroClass V] [NormedAddCommGroup X]
    {θ : ℝ} (hθ : 0 ≤ θ) (E : Set V) (G : V →+ X) :
    IsThetaAdditiveOn θ E G := by
  intro x _ y _ _
  simpa only [map_add, add_sub_cancel_left, sub_self, norm_zero] using hθ

/-- Precomposing a `θ`-additive map with an `AddMonoidHom` preserves `θ`-additivity on preimages
of `E`. -/
theorem IsThetaAdditiveOn.comp_addMonoidHom {W V X : Type*} [AddZeroClass W] [AddZeroClass V]
    [NormedAddCommGroup X] {θ : ℝ} {E : Set V} {E' : Set W} {g : V → X}
    (hg : IsThetaAdditiveOn θ E g) (φ : W →+ V) (hmaps : MapsTo φ E' E) :
    IsThetaAdditiveOn θ E' (g ∘ φ) := by
  intro x hx y hy hxy
  simp only [Function.comp_apply, map_add]
  exact hg (φ x) (hmaps hx) (φ y) (hmaps hy) (by simpa only [map_add] using hmaps hxy)

private lemma l1Norm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (t : ℝ) :
    Convex.l1Norm (Pi.single i t) = |t| := by
  rw [Convex.l1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma abs_apply_le_l1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    |x i| ≤ Convex.l1Norm x := by
  rw [Convex.l1Norm_def]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

private lemma l1Norm_prefix_le {d : ℕ} (x : Fin d → ℝ) (k : ℕ) :
    Convex.l1Norm (fun j : Fin d ↦ if (j : ℕ) < k then x j else 0) ≤ Convex.l1Norm x := by
  rw [Convex.l1Norm_def, Convex.l1Norm_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs
  · exact le_rfl
  · simp [abs_nonneg]

end Predicates

section AutomaticLinearity

/-- **Darboux–Hahn–Banach Automatic Linearity.** An additive homomorphism `G : ℝ →+ X` into a real
normed space that is norm-bounded on a non-degenerate open interval `Set.Ioo a b` (`a < b`)
satisfies `G x = x • G 1` for all `x : ℝ`. -/
theorem eq_smul_one_of_bddAbove_norm_Ioo {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : ℝ →+ X} {a b M : ℝ} (hab : a < b) (hbdd : ∀ x ∈ Set.Ioo a b, ‖G x‖ ≤ M) (x : ℝ) :
    G x = x • G 1 := by
  have hdual : ∀ L : StrongDual ℝ X, L (G x - x • G 1) = 0 := by
    intro L
    let φ : ℝ →+ ℝ := L.toAddMonoidHom.comp G
    have hφ_bdd : ∀ t ∈ Set.Ioo a b, φ t ≤ ‖L‖ * max M 0 := fun t ht ↦ by
      have h1 : φ t ≤ |L (G t)| := le_abs_self _
      have h2 : |L (G t)| ≤ ‖L‖ * ‖G t‖ := L.le_opNorm (G t)
      have h3 : ‖L‖ * ‖G t‖ ≤ ‖L‖ * max M 0 :=
        mul_le_mul_of_nonneg_left ((hbdd t ht).trans (le_max_left M 0)) (norm_nonneg L)
      exact h1.trans (h2.trans h3)
    have hφ_eq := Real.eq_mul_one_of_bddAbove_Ioo hab hφ_bdd x
    have hL : L (G x) = x * L (G 1) := by simpa [φ, mul_comm] using hφ_eq
    rw [map_sub, map_smul, smul_eq_mul, hL, sub_self]
  obtain ⟨L, -, hLx⟩ := exists_dual_vector'' ℝ (G x - x • G 1)
  rw [hdual L] at hLx
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hLx.symm))

/-- An additive map `G : ℝ →+ X` within uniform distance `B` of a function `g : ℝ → X` on a
neighborhood of a continuity point `x₀` of `g` extends uniquely to a continuous `ℝ`-linear map
`ℝ →L[ℝ] X`. -/
theorem continuousLinearMap_of_addMonoidHom_near_continuousAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {G : ℝ →+ X} {g : ℝ → X} {x₀ : ℝ} (B : ℝ) (hcont : ContinuousAt g x₀)
    (hnear : ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ, ‖g x - G x‖ ≤ B) :
    ∃ G_lin : ℝ →L[ℝ] X, ∀ x : ℝ, G x = G_lin x := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hnear
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let r : ℝ := min δ η
  have hr_pos : 0 < r := lt_min hδ_pos hη_pos
  have hbdd : ∀ x ∈ Set.Ioo (x₀ - r) (x₀ + r), ‖G x‖ ≤ ‖g x₀‖ + 1 + B := by
    intro x hx
    have hx_dist : dist x x₀ < r := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hx_ball_δ : x ∈ Metric.ball x₀ δ :=
      Metric.mem_ball.mpr (hx_dist.trans_le (min_le_left _ _))
    have hx_g : ‖g x - g x₀‖ < 1 := by
      simpa only [dist_eq_norm] using hη (hx_dist.trans_le (min_le_right _ _))
    have hx_norm_g : ‖g x‖ ≤ ‖g x₀‖ + 1 := by
      have htri := norm_add_le (g x - g x₀) (g x₀)
      rw [sub_add_cancel] at htri
      linarith
    have hx_norm_G : ‖G x‖ ≤ ‖g x‖ + ‖g x - G x‖ := by
      have htri := norm_add_le (g x) (-(g x - G x))
      rw [norm_neg, show g x + -(g x - G x) = G x by abel] at htri
      exact htri
    linarith [hδ x hx_ball_δ]
  refine ⟨(ContinuousLinearMap.id ℝ ℝ).smulRight (G 1), fun x ↦ ?_⟩
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
    eq_smul_one_of_bddAbove_norm_Ioo (by linarith : x₀ - r < x₀ + r) hbdd x

end AutomaticLinearity

section OneDimensional

/-- **Hyers' Stability Theorem on `ℝ`.** If `g : ℝ → X` is `θ`-additive on all of `ℝ` (`0 ≤ θ`)
with values in a real Banach space `X`, then the dyadic limit `G x = lim_{n→∞} 2⁻ⁿ • g (2ⁿ * x)`
exists for every `x : ℝ`, defines the unique additive map `G : ℝ →+ X` satisfying
`‖g x - G x‖ ≤ θ` everywhere, and upgrades to a continuous `ℝ`-linear map `ℝ →L[ℝ] X` whenever `g`
is continuous at at least one point. -/
theorem hyers_additive_stability_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {θ : ℝ} (hθ : 0 ≤ θ) {g : ℝ → X}
    (hg : IsThetaAdditiveOn θ Set.univ g) :
    ∃ G : ℝ →+ X,
      (∀ x : ℝ, Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n • g (2 ^ n * x)) atTop (𝓝 (G x))) ∧
      (∀ x : ℝ, ‖g x - G x‖ ≤ θ) ∧
      (∀ G' : ℝ →+ X, (∀ x : ℝ, ‖g x - G' x‖ ≤ θ) → G' = G) ∧
      ((∃ x₀ : ℝ, ContinuousAt g x₀) → ∃ G_lin : ℝ →L[ℝ] X, ∀ x : ℝ, G x = G_lin x) := by
  have hg' : ∀ x y : ℝ, ‖g (x + y) - (g x + g y)‖ ≤ θ := fun x y ↦ by
    rw [sub_add_eq_sub_sub]
    exact hg x trivial y trivial trivial
  obtain ⟨G, hlim, herr, huniq⟩ := WeightedFunctionSpace.exists_addMonoidHom_hyers hθ hg'
  refine ⟨G, ?_, herr, ?_, ?_⟩
  · intro x
    refine (hlim x).congr fun n ↦ ?_
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  · intro G' hG'
    exact huniq G' ⟨θ, hG'⟩
  · rintro ⟨x₀, hcont⟩
    exact continuousLinearMap_of_addMonoidHom_near_continuousAt θ hcont
      ⟨1, zero_lt_one, fun x _ ↦ herr x⟩

/-- **Skof's Stability Theorem on `[0, ∞)`.** If `g : ℝ → X` is `θ`-additive on `Set.Ici 0`
(`0 ≤ θ`) with values in a real Banach space `X`, there exists an additive homomorphism
`G : ℝ →+ X` such that `‖g x - G x‖ ≤ θ` for all `x ≥ 0`. Moreover, if `g` is continuous at at
least one point `x₀ > 0`, then `G` extends to a continuous `ℝ`-linear map `ℝ →L[ℝ] X`. -/
theorem skof_additive_stability_Ici {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {θ : ℝ} (hθ : 0 ≤ θ) {g : ℝ → X}
    (hg : IsThetaAdditiveOn θ (Set.Ici 0) g) :
    ∃ G : ℝ →+ X,
      (∀ x : ℝ, 0 ≤ x → ‖g x - G x‖ ≤ θ) ∧
      ((∃ x₀ ∈ Set.Ioi (0 : ℝ), ContinuousAt g x₀) →
        ∃ G_lin : ℝ →L[ℝ] X, ∀ x : ℝ, G x = G_lin x) := by
  let gt : ℝ → X := fun x ↦ if 0 ≤ x then g x else -g (-x)
  have hgt_nonneg : ∀ x : ℝ, 0 ≤ x → gt x = g x :=
    fun x hx ↦ ite_eq_left_of_eq_true _ _ (eq_true hx)
  have hgt_neg : ∀ x : ℝ, x < 0 → gt x = -g (-x) :=
    fun x hx ↦ ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hx))
  have hgt_odd : ∀ x y : ℝ, 0 ≤ x → y < 0 → ‖gt (x + y) - gt x - gt y‖ ≤ θ := by
    intro x y hx hy
    rw [hgt_nonneg x hx, hgt_neg y hy]
    by_cases hxy : 0 ≤ x + y
    · rw [hgt_nonneg (x + y) hxy]
      have h := hg (-y) (Set.mem_Ici.mpr (by linarith)) (x + y) hxy
        (Set.mem_Ici.mpr (by linarith))
      rw [show (-y) + (x + y) = x by ring] at h
      have hnorm : ‖g (x + y) - g x - -g (-y)‖ = ‖g x - g (-y) - g (x + y)‖ := by
        rw [← norm_neg]
        congr 1
        abel
      rwa [hnorm]
    · have hxy_lt : x + y < 0 := not_le.mp hxy
      rw [hgt_neg (x + y) hxy_lt]
      have h := hg x hx (-(x + y)) (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith))
      rw [show x + -(x + y) = -y by ring] at h
      have hnorm : ‖-g (-(x + y)) - g x - -g (-y)‖ = ‖g (-y) - g x - g (-(x + y))‖ := by
        congr 1
        abel
      rwa [hnorm]
  have hgt_add : IsThetaAdditiveOn θ Set.univ gt := by
    intro x _ y _ _
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · rw [hgt_nonneg x hx, hgt_nonneg y hy, hgt_nonneg (x + y) (add_nonneg hx hy)]
      exact hg x hx y hy (add_nonneg hx hy)
    · exact hgt_odd x y hx hy
    · have h := hgt_odd y x hy hx
      rwa [add_comm y x, show gt (x + y) - gt y - gt x = gt (x + y) - gt x - gt y by abel] at h
    · rw [hgt_neg x hx, hgt_neg y hy, hgt_neg (x + y) (add_neg hx hy)]
      have h := hg (-x) (Set.mem_Ici.mpr (by linarith)) (-y) (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr (by linarith))
      rw [show (-x) + (-y) = -(x + y) by ring] at h
      have hnorm : ‖-g (-(x + y)) - -g (-x) - -g (-y)‖ = ‖g (-(x + y)) - g (-x) - g (-y)‖ := by
        rw [← norm_neg]
        congr 1
        abel
      rwa [hnorm]
  obtain ⟨G, -, herr, -, _⟩ := hyers_additive_stability_real hθ hgt_add
  refine ⟨G, fun x hx ↦ ?_, ?_⟩
  · simpa only [hgt_nonneg x hx] using herr x
  · rintro ⟨x₀, hx₀, hcont⟩
    exact continuousLinearMap_of_addMonoidHom_near_continuousAt θ hcont
      ⟨x₀, hx₀, fun x hx ↦ by
        have hx_pos : 0 ≤ x := by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
          linarith [hx.2]
        simpa only [hgt_nonneg x hx_pos] using herr x⟩

/-- Skof's periodic tiling extension of `g : ℝ → X` from `[-T, T)` to `ℝ`, defined by
`skofExtension T g x = (-⌊x / T⌋) • g (-T) + g (x - ⌊x / T⌋ * T)`. -/
noncomputable def skofExtension {X : Type*} [AddCommGroup X] [Module ℝ X]
    (T : ℝ) (g : ℝ → X) (x : ℝ) : X :=
  (-(⌊x / T⌋ : ℝ)) • g (-T) + g (x - (⌊x / T⌋ : ℝ) * T)

/-- Definitional unfolding of `Analysis.skofExtension`. -/
theorem skofExtension_def {X : Type*} [AddCommGroup X] [Module ℝ X] (T : ℝ) (g : ℝ → X) (x : ℝ) :
    skofExtension T g x = (-(⌊x / T⌋ : ℝ)) • g (-T) + g (x - (⌊x / T⌋ : ℝ) * T) :=
  rfl

/-- Pointwise evaluation of `Analysis.skofExtension`. -/
@[simp, grind =]
theorem skofExtension_apply {X : Type*} [AddCommGroup X] [Module ℝ X] (T : ℝ) (g : ℝ → X)
    (x : ℝ) :
    skofExtension T g x = (-(⌊x / T⌋ : ℝ)) • g (-T) + g (x - (⌊x / T⌋ : ℝ) * T) :=
  rfl

private lemma floor_div_rem_mem_Ico {T : ℝ} (hT : 0 < T) (x : ℝ) :
    x - (⌊x / T⌋ : ℝ) * T ∈ Set.Ico 0 T := by
  have h1 : (⌊x / T⌋ : ℝ) ≤ x / T := Int.floor_le (x / T)
  have h2 : x / T < (⌊x / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (x / T)
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right h1 hT.le
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith
  · have := mul_lt_mul_of_pos_right h2 hT
    rw [div_mul_cancel₀ _ hT.ne'] at this
    linarith

private lemma floor_div_eq_zero_of_mem_Ico {T x : ℝ} (hT : 0 < T) (hx : x ∈ Set.Ico 0 T) :
    ⌊x / T⌋ = 0 :=
  Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx.1 hT.le, (div_lt_one hT).mpr hx.2⟩

private lemma floor_div_eq_neg_one_of_mem_Ico {T x : ℝ} (hT : 0 < T) (hx : x ∈ Set.Ico (-T) 0) :
    ⌊x / T⌋ = -1 := by
  rw [Int.floor_eq_iff]
  norm_num
  exact ⟨(le_div_iff₀ hT).mpr (by linarith [hx.1]), (div_lt_iff₀ hT).mpr (by linarith [hx.2])⟩

/-- On `[-T, T)`, `skofExtension T g` stays within `θ` of `g`. -/
theorem norm_sub_skofExtension_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ) {g : ℝ → X}
    (hg : IsThetaAdditiveOn θ (Set.Ico (-T) T) g) {x : ℝ} (hx : x ∈ Set.Ico (-T) T) :
    ‖g x - skofExtension T g x‖ ≤ θ := by
  by_cases hx0 : 0 ≤ x
  · have hk : ⌊x / T⌋ = 0 := floor_div_eq_zero_of_mem_Ico hT ⟨hx0, hx.2⟩
    simpa only [skofExtension_apply, hk, Int.cast_zero, neg_zero, zero_smul, zero_mul, sub_zero,
      zero_add, sub_self, norm_zero] using hθ
  · have hx_lt : x < 0 := not_le.mp hx0
    have hk : ⌊x / T⌋ = -1 := floor_div_eq_neg_one_of_mem_Ico hT ⟨hx.1, hx_lt⟩
    have hrem : x + T ∈ Set.Ico (-T) T := ⟨by linarith [hx.1], by linarith⟩
    have hnegT : (-T : ℝ) ∈ Set.Ico (-T) T := ⟨le_rfl, by linarith⟩
    have hadd_mem : (-T : ℝ) + (x + T) ∈ Set.Ico (-T) T :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hadd := hg (-T) hnegT (x + T) hrem hadd_mem
    rw [show (-T : ℝ) + (x + T) = x by ring] at hadd
    simpa only [skofExtension_apply, hk, Int.cast_neg, Int.cast_one, neg_neg, one_smul, neg_one_mul,
      sub_neg_eq_add, sub_sub] using hadd

/-- If `g` is `θ`-additive on `[-T, T)`, then `skofExtension T g` is `(2 * θ)`-additive on all of
`ℝ`. -/
theorem skofExtension_isThetaAdditiveOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T θ : ℝ} (hT : 0 < T) {g : ℝ → X} (hg : IsThetaAdditiveOn θ (Set.Ico (-T) T) g) :
    IsThetaAdditiveOn (2 * θ) Set.univ (skofExtension T g) := by
  intro x _ y _ _
  let kx : ℤ := ⌊x / T⌋
  let ky : ℤ := ⌊y / T⌋
  let rx : ℝ := x - (kx : ℝ) * T
  let ry : ℝ := y - (ky : ℝ) * T
  have hrx : rx ∈ Set.Ico 0 T := floor_div_rem_mem_Ico hT x
  have hry : ry ∈ Set.Ico 0 T := floor_div_rem_mem_Ico hT y
  have hrx_big : rx ∈ Set.Ico (-T) T := ⟨by linarith [hrx.1], hrx.2⟩
  have hry_big : ry ∈ Set.Ico (-T) T := ⟨by linarith [hry.1], hry.2⟩
  have hnegT : (-T : ℝ) ∈ Set.Ico (-T) T := ⟨le_rfl, by linarith⟩
  have hθ : 0 ≤ θ := by
    have h0 := hg.norm_zero_le ⟨by linarith, hT⟩
    exact (norm_nonneg _).trans h0
  by_cases hsum : rx + ry < T
  · have hxy_div : (x + y) / T = (rx + ry) / T + ((kx + ky : ℤ) : ℝ) := by
      dsimp [rx, ry]
      push_cast
      field_simp [hT.ne']
      ring
    have hkxy : ⌊(x + y) / T⌋ = kx + ky := by
      rw [hxy_div, Int.floor_add_intCast,
        floor_div_eq_zero_of_mem_Ico hT ⟨add_nonneg hrx.1 hry.1, hsum⟩, zero_add]
    have hrem_xy : x + y - ((kx + ky : ℤ) : ℝ) * T = rx + ry := by
      dsimp [rx, ry]; push_cast; ring
    have hdiff : skofExtension T g (x + y) - skofExtension T g x - skofExtension T g y =
        g (rx + ry) - g rx - g ry := by
      rw [skofExtension_apply, skofExtension_apply, skofExtension_apply, hkxy, hrem_xy]
      change (-(kx + ky : ℤ) : ℝ) • g (-T) + g (rx + ry) -
          ((-(kx : ℝ)) • g (-T) + g rx) - ((-(ky : ℝ)) • g (-T) + g ry) =
        g (rx + ry) - g rx - g ry
      push_cast
      rw [neg_add, add_smul]
      abel
    rw [hdiff]
    have hadd_sum : rx + ry ∈ Set.Ico (-T) T := ⟨by linarith [hrx.1, hry.1], hsum⟩
    exact (hg rx hrx_big ry hry_big hadd_sum).trans (by linarith)
  · have hs_ge : T ≤ rx + ry := not_lt.mp hsum
    let s : ℝ := rx + ry - T
    have hs_mem : s ∈ Set.Ico 0 T := ⟨by linarith, by linarith [hrx.2, hry.2]⟩
    have hs_big : s ∈ Set.Ico (-T) T := ⟨by linarith [hs_mem.1], hs_mem.2⟩
    have hxy_div : (x + y) / T = s / T + ((kx + ky + 1 : ℤ) : ℝ) := by
      dsimp [s, rx, ry]
      push_cast
      field_simp [hT.ne']
      ring
    have hkxy : ⌊(x + y) / T⌋ = kx + ky + 1 := by
      rw [hxy_div, Int.floor_add_intCast, floor_div_eq_zero_of_mem_Ico hT hs_mem, zero_add]
    have hrem_xy : x + y - ((kx + ky + 1 : ℤ) : ℝ) * T = s := by
      dsimp [s, rx, ry]; push_cast; ring
    have hdiff : skofExtension T g (x + y) - skofExtension T g x - skofExtension T g y =
        (g s - g (rx - T) - g ry) + (g (rx - T) - g (-T) - g rx) := by
      rw [skofExtension_apply, skofExtension_apply, skofExtension_apply, hkxy, hrem_xy]
      change (-(kx + ky + 1 : ℤ) : ℝ) • g (-T) + g s -
          ((-(kx : ℝ)) • g (-T) + g rx) - ((-(ky : ℝ)) • g (-T) + g ry) =
        (g s - g (rx - T) - g ry) + (g (rx - T) - g (-T) - g rx)
      push_cast
      module
    have hrxT_big : rx - T ∈ Set.Ico (-T) T := ⟨by linarith [hrx.1], by linarith [hrx.2]⟩
    have h1 := hg (rx - T) hrxT_big ry hry_big (by simpa only [s, sub_add_eq_add_sub] using hs_big)
    rw [show (rx - T) + ry = s by dsimp [s]; ring] at h1
    have h2 := hg (-T) hnegT rx hrx_big (by simpa only [neg_add_eq_sub] using hrxT_big)
    rw [show (-T : ℝ) + rx = rx - T by ring] at h2
    rw [hdiff]
    exact (norm_add_le _ _).trans (by linarith)

/-- **Skof's Local Stability Theorem on `[-T, T)`.** If `T > 0`, `0 ≤ θ`, and `g : ℝ → X` is
`θ`-additive on `Set.Ico (-T) T` with values in a real Banach space `X`, then there exists an
additive homomorphism `G : ℝ →+ X` such that `‖g x - G x‖ ≤ 3 * θ` for all `x ∈ Set.Ico (-T) T`.
Moreover, if `g` is continuous at at least one point `x₀ ∈ Set.Ioo (-T) T`, then `G` extends to a
continuous `ℝ`-linear map `ℝ →L[ℝ] X`. -/
theorem skof_additive_stability_Ico {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ) {g : ℝ → X}
    (hg : IsThetaAdditiveOn θ (Set.Ico (-T) T) g) :
    ∃ G : ℝ →+ X,
      (∀ x ∈ Set.Ico (-T) T, ‖g x - G x‖ ≤ 3 * θ) ∧
      ((∃ x₀ ∈ Set.Ioo (-T) T, ContinuousAt g x₀) →
        ∃ G_lin : ℝ →L[ℝ] X, ∀ x : ℝ, G x = G_lin x) := by
  obtain ⟨G, -, herr, -, _⟩ :=
    hyers_additive_stability_real (by linarith : 0 ≤ 2 * θ) (skofExtension_isThetaAdditiveOn hT hg)
  have hbound : ∀ x ∈ Set.Ico (-T) T, ‖g x - G x‖ ≤ 3 * θ := fun x hx ↦ by
    have htri := norm_add_le (g x - skofExtension T g x) (skofExtension T g x - G x)
    rw [sub_add_sub_cancel] at htri
    linarith [norm_sub_skofExtension_le hT hθ hg hx, herr x]
  refine ⟨G, hbound, ?_⟩
  rintro ⟨x₀, hx₀, hcont⟩
  let δ : ℝ := min (x₀ + T) (T - x₀)
  have hδ : 0 < δ := lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2])
  refine continuousLinearMap_of_addMonoidHom_near_continuousAt (3 * θ) hcont
    ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
  have hx_mem : x ∈ Set.Ico (-T) T :=
    ⟨by linarith [hx.2, min_le_left (x₀ + T) (T - x₀)],
      by linarith [hx.1, min_le_right (x₀ + T) (T - x₀)]⟩
  exact hbound x hx_mem

/-- **Closed-Interval Extension of Skof's Stability Theorem.** If `T > 0`, `0 ≤ θ`, `g : ℝ → X` is
`θ`-additive on `Set.Icc (-T) T`, and `g` is continuous on `Set.Icc (-T) T`, then there exists a
continuous `ℝ`-linear map `G : ℝ →L[ℝ] X` such that `‖g x - G x‖ ≤ 3 * θ` for all
`x ∈ Set.Icc (-T) T`. -/
theorem skof_additive_stability_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ) {g : ℝ → X}
    (hg : IsThetaAdditiveOn θ (Set.Icc (-T) T) g) (hcont : ContinuousOn g (Set.Icc (-T) T)) :
    ∃ G : ℝ →L[ℝ] X, ∀ x ∈ Set.Icc (-T) T, ‖g x - G x‖ ≤ 3 * θ := by
  have hg_ico : IsThetaAdditiveOn θ (Set.Ico (-T) T) g := hg.mono Set.Ico_subset_Icc_self
  obtain ⟨G, hbound, hlin⟩ := skof_additive_stability_Ico hT hθ hg_ico
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-T) T := ⟨by linarith, hT⟩
  have hcont0 : ContinuousAt g 0 := hcont.continuousAt (Icc_mem_nhds (by linarith) hT)
  obtain ⟨G_lin, hG_eq⟩ := hlin ⟨0, h0_mem, hcont0⟩
  refine ⟨G_lin, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.2 with hxT | hx_lt
  · rw [hxT]
    have hlim_g : Tendsto (fun t : ℝ ↦ g (t * T)) (𝓝[<] 1) (𝓝 (g T)) := by
      have hcw : ContinuousWithinAt g (Set.Icc (-T) T) T := hcont T ⟨by linarith, le_rfl⟩
      refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : ContinuousAt (fun t : ℝ ↦ t * T) 1 := by fun_prop
        simpa only [one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hlim_G : Tendsto (fun t : ℝ ↦ G_lin (t * T)) (𝓝[<] 1) (𝓝 (G_lin T)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ G_lin (t * T)) 1 := by fun_prop
      simpa only [one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_norm : Tendsto (fun t : ℝ ↦ ‖g (t * T) - G_lin (t * T)‖) (𝓝[<] 1)
        (𝓝 ‖g T - G_lin T‖) :=
      (hlim_g.sub hlim_G).norm
    refine le_of_tendsto hlim_norm ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have htT : t * T ∈ Set.Ico (-T) T := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    simpa only [hG_eq (t * T)] using hbound (t * T) htT
  · simpa only [hG_eq x] using hbound x ⟨hx.1, hx_lt⟩

end OneDimensional

section Multivariate

/-- Telescopic coordinate decomposition bound: on any domain `E ⊆ (Fin d → ℝ)` (`0 < d`) closed
under coordinate projections and prefix truncations, `‖(∑ i, g (Pi.single i (x i))) - g x‖ ≤
(d - 1) * θ` whenever `g` is `θ`-additive on `E` and `x ∈ E`. -/
theorem norm_sum_single_sub_le {d : ℕ} {X : Type*} [NormedAddCommGroup X] (hd : 0 < d) {θ : ℝ}
    {E : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → X} (hg : IsThetaAdditiveOn θ E g)
    (hsingle : ∀ x ∈ E, ∀ i : Fin d, Pi.single i (x i) ∈ E)
    (hprefix : ∀ x ∈ E, ∀ k : ℕ, k ≤ d →
      (fun j : Fin d ↦ if (j : ℕ) < k then x j else 0) ∈ E)
    {x : Fin d → ℝ} (hx : x ∈ E) :
    ‖(∑ i : Fin d, g (Pi.single i (x i))) - g x‖ ≤ ((d : ℝ) - 1) * θ := by
  let p : ℕ → Fin d → ℝ := fun k j ↦ if (j : ℕ) < k then x j else 0
  have hp_mem : ∀ k ≤ d, p k ∈ E := fun k hk ↦ hprefix x hx k hk
  have hp_ind : ∀ k : ℕ, 1 ≤ k → k ≤ d →
      ‖(∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < k), g (Pi.single i (x i))) -
          g (p k)‖ ≤ ((k : ℝ) - 1) * θ := by
    intro k hk1 hkd
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hp1 : p 1 = Pi.single ⟨0, hd⟩ (x ⟨0, hd⟩) := by
          ext j
          rcases eq_or_ne j ⟨0, hd⟩ with rfl | hj
          · simp [p]
          · have hjn : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
            simp [p, hj, show ¬ (j : ℕ) < 1 by omega]
        have hsum1 :
            (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < 1), g (Pi.single i (x i))) =
              g (Pi.single ⟨0, hd⟩ (x ⟨0, hd⟩)) := by
          rw [Finset.sum_eq_single ⟨0, hd⟩]
          · intro j hj hne
            rw [Finset.mem_filter] at hj
            exact absurd (Fin.ext (Nat.lt_one_iff.mp hj.2)) hne
          · intro hmem
            exfalso
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩)
        rw [hsum1, hp1, sub_self, norm_zero]
        norm_num
      · let mFin : Fin d := ⟨m, by omega⟩
        have ih_m := ih hm_pos (by omega)
        have hsum_succ :
            (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m + 1), g (Pi.single i (x i))) =
              (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m), g (Pi.single i (x i))) +
                g (Pi.single mFin (x mFin)) := by
          have hfilt : (Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m + 1)) =
              insert mFin (Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, mFin]
            omega
          rw [hfilt, Finset.sum_insert (by simp [mFin]), add_comm]
        have hp_succ : p (m + 1) = p m + Pi.single mFin (x mFin) := by
          ext j
          simp only [Pi.add_apply, p]
          rcases lt_trichotomy (j : ℕ) m with hlt | heq | hgt
          · have hne : j ≠ mFin := fun h ↦ by simp [h, mFin] at hlt
            rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
              ite_eq_left_of_eq_true _ _ (eq_true hlt), Pi.single_eq_of_ne hne, add_zero]
          · have hjeq : j = mFin := Fin.ext heq
            subst hjeq
            simp [mFin]
          · have hne : j ≠ mFin := fun h ↦ by simp [h, mFin] at hgt
            rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              Pi.single_eq_of_ne hne, add_zero]
        have hstep := hg (p m) (hp_mem m (by omega)) (Pi.single mFin (x mFin))
          (hsingle x hx mFin) (hp_succ ▸ hp_mem (m + 1) hkd)
        rw [← hp_succ] at hstep
        have hsplit :
            (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m + 1), g (Pi.single i (x i))) -
                g (p (m + 1)) =
              ((∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m),
                  g (Pi.single i (x i))) - g (p m)) -
                (g (p (m + 1)) - g (p m) - g (Pi.single mFin (x mFin))) := by
          rw [hsum_succ]
          abel
        rw [hsplit]
        have htri := norm_sub_le
          ((∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m),
              g (Pi.single i (x i))) - g (p m))
          (g (p (m + 1)) - g (p m) - g (Pi.single mFin (x mFin)))
        calc
          ‖((∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m),
                g (Pi.single i (x i))) - g (p m)) -
              (g (p (m + 1)) - g (p m) - g (Pi.single mFin (x mFin)))‖
              ≤ ‖(∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < m),
                    g (Pi.single i (x i))) - g (p m)‖ +
                ‖g (p (m + 1)) - g (p m) - g (Pi.single mFin (x mFin))‖ := htri
          _ ≤ ((m : ℝ) - 1) * θ + θ := add_le_add ih_m hstep
          _ = (((m + 1 : ℕ) : ℝ) - 1) * θ := by push_cast; ring
  have hfull := hp_ind d hd le_rfl
  have hfilt_d : (Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < d)) = Finset.univ := by
    ext i; simp
  have hp_d : p d = x := by
    ext j; simp [p, j.isLt]
  rwa [hfilt_d, hp_d] at hfull

private lemma kominek_from_domain {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hd : 0 < d) {T θ : ℝ} {E : Set (Fin d → ℝ)}
    {g : (Fin d → ℝ) → X} (hg : IsThetaAdditiveOn θ E g)
    (hsingle : ∀ x ∈ E, ∀ i : Fin d, Pi.single i (x i) ∈ E)
    (hprefix : ∀ x ∈ E, ∀ k : ℕ, k ≤ d →
      (fun j : Fin d ↦ if (j : ℕ) < k then x j else 0) ∈ E)
    (hcoord : ∀ x ∈ E, ∀ i : Fin d, x i ∈ Set.Ico (-T) T)
    (G_coord : Fin d → ℝ →+ X)
    (hG_bound : ∀ i : Fin d, ∀ t ∈ Set.Ico (-T) T, ‖g (Pi.single i t) - G_coord i t‖ ≤ 3 * θ) :
    ∃ G : (Fin d → ℝ) →+ X,
      (∀ x ∈ E, ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) ∧
      ((∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun t ↦ g (Pi.single i t)) t₀) →
        ∃ G_lin : (Fin d → ℝ) →L[ℝ] X, ∀ x, G x = G_lin x) := by
  let G : (Fin d → ℝ) →+ X :=
    { toFun := fun x ↦ ∑ i : Fin d, G_coord i (x i)
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib] }
  refine ⟨G, fun x hx ↦ ?_, fun hcont ↦ ?_⟩
  · have h1 : ‖g x - ∑ i : Fin d, g (Pi.single i (x i))‖ ≤ ((d : ℝ) - 1) * θ := by
      rw [norm_sub_rev]
      exact norm_sum_single_sub_le hd hg hsingle hprefix hx
    have h2 : ‖(∑ i : Fin d, g (Pi.single i (x i))) - G x‖ ≤ 3 * (d : ℝ) * θ := by
      have hsum : (∑ i : Fin d, g (Pi.single i (x i))) - G x =
          ∑ i : Fin d, (g (Pi.single i (x i)) - G_coord i (x i)) := by
        simp [G, Finset.sum_sub_distrib]
      rw [hsum]
      calc
        ‖∑ i : Fin d, (g (Pi.single i (x i)) - G_coord i (x i))‖
            ≤ ∑ i : Fin d, ‖g (Pi.single i (x i)) - G_coord i (x i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, 3 * θ := Finset.sum_le_sum fun i _ ↦ hG_bound i (x i) (hcoord x hx i)
        _ = 3 * (d : ℝ) * θ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have htri := norm_add_le (g x - ∑ i : Fin d, g (Pi.single i (x i)))
      ((∑ i : Fin d, g (Pi.single i (x i))) - G x)
    rw [sub_add_sub_cancel] at htri
    linarith
  · have hlin_coord : ∀ i : Fin d, ∃ L_i : ℝ →L[ℝ] X, ∀ t, G_coord i t = L_i t := by
      intro i
      obtain ⟨t₀, ht₀, hct⟩ := hcont i
      let δ : ℝ := min (t₀ + T) (T - t₀)
      have hδ : 0 < δ := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
      refine continuousLinearMap_of_addMonoidHom_near_continuousAt (3 * θ) hct
        ⟨δ, hδ, fun t ht ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
      have ht_mem : t ∈ Set.Ico (-T) T :=
        ⟨by linarith [ht.2, min_le_left (t₀ + T) (T - t₀)],
          by linarith [ht.1, min_le_right (t₀ + T) (T - t₀)]⟩
      exact hG_bound i t ht_mem
    choose L hL using hlin_coord
    let G_lin : (Fin d → ℝ) →L[ℝ] X :=
      ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (L i 1)
    refine ⟨G_lin, fun x ↦ ?_⟩
    have hL_eq : ∀ i : Fin d, ∀ t : ℝ, L i t = t • L i 1 := fun i t ↦ by
      simpa only [smul_eq_mul, mul_one] using (L i).map_smul t (1 : ℝ)
    simp only [G, AddMonoidHom.coe_mk, ZeroHom.coe_mk, G_lin, FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hL i (x i), hL_eq i (x i)]

/-- **Kominek's Local Multivariate Stability Theorem on `[-T, T)^d`.** For `d > 0`, `T > 0`, and
`0 ≤ θ`, any `θ`-additive map `g : (Fin d → ℝ) → X` on the box `[-T, T)^d` into a real Banach space
`X` admits an additive homomorphism `G : (Fin d → ℝ) →+ X` with
`‖g x - G x‖ ≤ (4 * d - 1) * θ` on `[-T, T)^d`. Moreover, if each coordinate slice
`t ↦ g (Pi.single i t)` has a continuity point in `(-T, T)`, `G` extends to a continuous `ℝ`-linear
map `(Fin d → ℝ) →L[ℝ] X`. -/
theorem kominek_additive_stability_box {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    {g : (Fin d → ℝ) → X} (hg : IsThetaAdditiveOn θ {x | ∀ i, x i ∈ Set.Ico (-T) T} g) :
    ∃ G : (Fin d → ℝ) →+ X,
      (∀ x, (∀ i, x i ∈ Set.Ico (-T) T) → ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) ∧
      ((∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T, ContinuousAt (fun t ↦ g (Pi.single i t)) t₀) →
        ∃ G_lin : (Fin d → ℝ) →L[ℝ] X, ∀ x, G x = G_lin x) := by
  have hsingle_box : ∀ i : Fin d, ∀ t ∈ Set.Ico (-T) T,
      ∀ j : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ) i t j ∈ Set.Ico (-T) T := by
    intro i t ht j
    rcases eq_or_ne j i with rfl | hji
    · simpa using ht
    · rw [Pi.single_eq_of_ne hji]
      exact ⟨by linarith, hT⟩
  have hcoord_skof : ∀ i : Fin d, ∃ G_i : ℝ →+ X,
      ∀ t ∈ Set.Ico (-T) T, ‖g (Pi.single i t) - G_i t‖ ≤ 3 * θ := by
    intro i
    let ι_i : ℝ →+ (Fin d → ℝ) :=
      { toFun := fun t ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) i t
        map_zero' := Pi.single_zero i
        map_add' := fun a b ↦ Pi.single_add (f := fun _ : Fin d ↦ ℝ) i a b }
    have hgi : IsThetaAdditiveOn θ (Set.Ico (-T) T) (fun t ↦ g (Pi.single i t)) :=
      hg.comp_addMonoidHom ι_i (hsingle_box i)
    obtain ⟨G_i, hbd, _⟩ := skof_additive_stability_Ico hT hθ hgi
    exact ⟨G_i, hbd⟩
  choose G_coord hG_bound using hcoord_skof
  exact kominek_from_domain hd hg (fun x hx i ↦ hsingle_box i (x i) (hx i))
    (fun x hx k _ j ↦ by
      dsimp only
      split_ifs
      · exact hx j
      · exact ⟨by linarith, hT⟩)
    (fun _ hx i ↦ hx i) G_coord hG_bound

/-- **Global Multivariate Hyers–Kominek Stability on `Fin d → ℝ`** (`T = ∞` case). Any
globally `θ`-additive map `g : (Fin d → ℝ) → X` (`0 ≤ θ`) into a real Banach space `X` admits a
unique additive homomorphism `G : (Fin d → ℝ) →+ X` at bounded distance from `g` (satisfying
`‖g x - G x‖ ≤ θ` everywhere), and `G` is continuous and `ℝ`-linear if each coordinate slice has a
continuity point. -/
theorem kominek_additive_stability_univ {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {θ : ℝ} (hθ : 0 ≤ θ) {g : (Fin d → ℝ) → X}
    (hg : IsThetaAdditiveOn θ Set.univ g) :
    ∃ G : (Fin d → ℝ) →+ X,
      (∀ x, ‖g x - G x‖ ≤ θ) ∧
      (∀ G' : (Fin d → ℝ) →+ X, (∃ B : ℝ, ∀ x, ‖g x - G' x‖ ≤ B) → G' = G) ∧
      ((∀ i : Fin d, ∃ t₀ : ℝ, ContinuousAt (fun t ↦ g (Pi.single i t)) t₀) →
        ∃ G_lin : (Fin d → ℝ) →L[ℝ] X, ∀ x, G x = G_lin x) := by
  have hg' : ∀ x y : Fin d → ℝ, ‖g (x + y) - (g x + g y)‖ ≤ θ := fun x y ↦ by
    rw [sub_add_eq_sub_sub]
    exact hg x trivial y trivial trivial
  obtain ⟨G, -, herr, huniq⟩ := WeightedFunctionSpace.exists_addMonoidHom_hyers hθ hg'
  refine ⟨G, herr, huniq, fun hcont ↦ ?_⟩
  have hlin_coord : ∀ i : Fin d, ∃ L_i : ℝ →L[ℝ] X, ∀ t, G (Pi.single i t) = L_i t := by
    intro i
    obtain ⟨t₀, hct⟩ := hcont i
    let φ_i : ℝ →+ X := G.comp (AddMonoidHom.single (fun _ : Fin d ↦ ℝ) i)
    have hnear : ∃ δ > 0, ∀ t ∈ Metric.ball t₀ δ, ‖g (Pi.single i t) - φ_i t‖ ≤ θ :=
      ⟨1, zero_lt_one, fun t _ ↦ herr (Pi.single i t)⟩
    exact continuousLinearMap_of_addMonoidHom_near_continuousAt θ hct hnear
  choose L hL using hlin_coord
  let G_lin : (Fin d → ℝ) →L[ℝ] X :=
    ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (L i 1)
  refine ⟨G_lin, fun x ↦ ?_⟩
  have hx_sum : x = ∑ i : Fin d, Pi.single i (x i) := (Finset.univ_sum_single x).symm
  have hG_sum : G x = ∑ i : Fin d, G (Pi.single i (x i)) := by
    conv_lhs => rw [hx_sum]
    exact map_sum G _ Finset.univ
  have hL_eq : ∀ i : Fin d, ∀ t : ℝ, L i t = t • L i 1 := fun i t ↦ by
    simpa only [smul_eq_mul, mul_one] using (L i).map_smul t (1 : ℝ)
  rw [hG_sum]
  simp only [G_lin, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hL i (x i), hL_eq i (x i)]

/-- **Kominek's Stability on the Closed $\ell_1$-Ball** (valid in arbitrary real Banach spaces `X`).
If `g : (Fin d → ℝ) → X` (`0 < d`, `0 < T`, `0 ≤ θ`) is `θ`-additive on `{x | Convex.l1Norm x ≤ T}`,
then there exists `G : (Fin d → ℝ) →+ X` with `‖g x - G x‖ ≤ (4 * d - 1) * θ` on
`{x | Convex.l1Norm x < T}`. If each coordinate slice has a continuity point in `(-T, T)`, `G` is
continuous and `ℝ`-linear; if `g` is continuous on `{x | Convex.l1Norm x ≤ T}`, the bound extends
to `{x | Convex.l1Norm x ≤ T}`. -/
theorem kominek_additive_stability_closed_l1Ball {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    {g : (Fin d → ℝ) → X} (hg : IsThetaAdditiveOn θ {x | Convex.l1Norm x ≤ T} g) :
    ∃ G : (Fin d → ℝ) →+ X,
      (∀ x, Convex.l1Norm x < T → ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) ∧
      ((∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T, ContinuousAt (fun t ↦ g (Pi.single i t)) t₀) →
        ∃ G_lin : (Fin d → ℝ) →L[ℝ] X, ∀ x, G x = G_lin x) ∧
      (ContinuousOn g {x | Convex.l1Norm x ≤ T} →
        ∃ G_lin : (Fin d → ℝ) →L[ℝ] X,
          (∀ x, G x = G_lin x) ∧
            ∀ x, Convex.l1Norm x ≤ T → ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) := by
  have hsingle_closed : ∀ i : Fin d, ∀ t ∈ Set.Ico (-T) T,
      Convex.l1Norm (Pi.single i t) ≤ T := by
    intro i t ht
    rw [l1Norm_single]
    exact abs_le.mpr ⟨ht.1, ht.2.le⟩
  have hcoord_skof : ∀ i : Fin d, ∃ G_i : ℝ →+ X,
      ∀ t ∈ Set.Ico (-T) T, ‖g (Pi.single i t) - G_i t‖ ≤ 3 * θ := by
    intro i
    have hgi : IsThetaAdditiveOn θ (Set.Ico (-T) T) (fun t ↦ g (Pi.single i t)) :=
      hg.comp_addMonoidHom (AddMonoidHom.single (fun _ ↦ ℝ) i) (hsingle_closed i)
    obtain ⟨G_i, hbd, _⟩ := skof_additive_stability_Ico hT hθ hgi
    exact ⟨G_i, hbd⟩
  choose G_coord hG_bound using hcoord_skof
  have hg_open : IsThetaAdditiveOn θ {x | Convex.l1Norm x < T} g :=
    hg.mono fun x (hx : Convex.l1Norm x < T) ↦ le_of_lt hx
  have hsingle_open : ∀ x : Fin d → ℝ, Convex.l1Norm x < T →
      ∀ i : Fin d, Convex.l1Norm (Pi.single i (x i)) < T :=
    fun x hx i ↦ by
      rw [l1Norm_single]
      exact (abs_apply_le_l1Norm x i).trans_lt hx
  have hprefix_open : ∀ x : Fin d → ℝ, Convex.l1Norm x < T → ∀ k : ℕ, k ≤ d →
      Convex.l1Norm (fun j : Fin d ↦ if (j : ℕ) < k then x j else 0) < T :=
    fun x hx k _ ↦ (l1Norm_prefix_le x k).trans_lt hx
  have hcoord_Ico : ∀ x : Fin d → ℝ, Convex.l1Norm x < T →
      ∀ i : Fin d, x i ∈ Set.Ico (-T) T := by
    intro x hx i
    have hle := (abs_apply_le_l1Norm x i).trans_lt hx
    exact ⟨(abs_lt.mp hle).1.le, (abs_lt.mp hle).2⟩
  obtain ⟨G, hG_bd, hG_lin⟩ := kominek_from_domain hd hg_open hsingle_open hprefix_open
    hcoord_Ico G_coord hG_bound
  refine ⟨G, hG_bd, hG_lin, fun hcont ↦ ?_⟩
  have hct_coord : ∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T,
      ContinuousAt (fun t ↦ g (Pi.single i t)) t₀ := by
    intro i
    refine ⟨0, ⟨by linarith, hT⟩, ?_⟩
    have hcw : ContinuousWithinAt g {x | Convex.l1Norm x ≤ T} 0 := hcont 0 (by simp [hT.le])
    have h0_nhds : {x : Fin d → ℝ | Convex.l1Norm x ≤ T} ∈ 𝓝 (0 : Fin d → ℝ) := by
      have hopen : IsOpen {x : Fin d → ℝ | Convex.l1Norm x < T} := by
        refine isOpen_lt ?_ continuous_const
        change Continuous (fun x : Fin d → ℝ ↦ ∑ j : Fin d, |x j|)
        fun_prop
      exact Filter.mem_of_superset (hopen.mem_nhds (by simpa [Convex.l1Norm_zero] using hT))
        fun y (hy : Convex.l1Norm y < T) ↦ le_of_lt hy
    have hg0 : ContinuousAt g 0 := hcw.continuousAt h0_nhds
    have hcomp : Continuous (fun t : ℝ ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) i t) :=
      continuous_pi fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simpa only [Pi.single_eq_same] using continuous_id'
        · simp only [Pi.single_eq_of_ne hji]
          exact continuous_const
    have hcomp0 : ContinuousAt (fun t : ℝ ↦ Pi.single (M := fun _ : Fin d ↦ ℝ) i t) 0 :=
      hcomp.continuousAt
    rw [← Pi.single_zero (M := fun _ : Fin d ↦ ℝ) i] at hg0
    exact hg0.comp hcomp0
  obtain ⟨G_lin, hG_eq⟩ := hG_lin hct_coord
  refine ⟨G_lin, hG_eq, fun x hx ↦ ?_⟩
  have hlim_g : Tendsto (fun t : ℝ ↦ g (t • x)) (𝓝[<] 1) (𝓝 (g x)) := by
    have hcw : ContinuousWithinAt g {y | Convex.l1Norm y ≤ T} x := hcont x hx
    refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : ContinuousAt (fun t : ℝ ↦ t • x) 1 := by fun_prop
      simpa only [one_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [Convex.l1Norm_smul, abs_of_pos ht.1]
      nlinarith [ht.1, ht.2, Convex.l1Norm_nonneg x]
  have hlim_G : Tendsto (fun t : ℝ ↦ G_lin (t • x)) (𝓝[<] 1) (𝓝 (G_lin x)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ G_lin (t • x)) 1 :=
      G_lin.continuous.continuousAt.comp
        ((continuousAt_id (x := (1 : ℝ))).smul (continuousAt_const (y := x)))
    simpa only [one_smul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hG_eq x]
  refine le_of_tendsto (hlim_g.sub hlim_G).norm ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hlt : Convex.l1Norm (t • x) < T := by
    rw [Convex.l1Norm_smul, abs_of_pos ht.1]
    calc
      t * Convex.l1Norm x ≤ t * T := mul_le_mul_of_nonneg_left hx ht.1.le
      _ < 1 * T := mul_lt_mul_of_pos_right ht.2 hT
      _ = T := one_mul T
  simpa only [hG_eq (t • x)] using hG_bd (t • x) hlt

/-- **Kominek's Stability on the Open $\ell_1$-Ball** (under `[ProperSpace X]`, covering `ℝ`, `ℂ`,
and all finite-dimensional targets). If `g : (Fin d → ℝ) → X` (`0 < d`, `0 < T`, `0 ≤ θ`) is
`θ`-additive on `{x | Convex.l1Norm x < T}`, then there exists `G : (Fin d → ℝ) →+ X` with
`‖g x - G x‖ ≤ (4 * d - 1) * θ` on `{x | Convex.l1Norm x < T}`, upgrading to `ℝ →L[ℝ] X` (i.e.
`(Fin d → ℝ) →L[ℝ] X`) when each coordinate slice has a continuity point in `(-T, T)`. -/
theorem kominek_additive_stability_l1Ball {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [ProperSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T)
    (hθ : 0 ≤ θ) {g : (Fin d → ℝ) → X} (hg : IsThetaAdditiveOn θ {x | Convex.l1Norm x < T} g) :
    ∃ G : (Fin d → ℝ) →+ X,
      (∀ x, Convex.l1Norm x < T → ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) ∧
      ((∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T, ContinuousAt (fun t ↦ g (Pi.single i t)) t₀) →
        ∃ G_lin : (Fin d → ℝ) →L[ℝ] X, ∀ x, G x = G_lin x) := by
  let r : ℕ → ℝ := fun n ↦ T * ((n + 1 : ℝ) / (n + 2 : ℝ))
  have hr_pos : ∀ n, 0 < r n := fun n ↦ mul_pos hT (by positivity)
  have hr_lt : ∀ n, r n < T := fun n ↦
    mul_lt_of_lt_one_right hT ((div_lt_one (by positivity)).mpr (by linarith))
  have hsub : ∀ n, ∃ G_n : (Fin d → ℝ) →+ X,
      ∀ x, Convex.l1Norm x < r n → ‖g x - G_n x‖ ≤ (4 * (d : ℝ) - 1) * θ := by
    intro n
    have hg_n : IsThetaAdditiveOn θ {x | Convex.l1Norm x ≤ r n} g :=
      hg.mono fun x hx ↦ hx.trans_lt (hr_lt n)
    obtain ⟨G_n, hbd, _, _⟩ := kominek_additive_stability_closed_l1Ball hd (hr_pos n) hθ hg_n
    exact ⟨G_n, hbd⟩
  choose G_seq hG_seq using hsub
  let r₀ : ℝ := r 0
  have hr₀_pos : 0 < r₀ := hr_pos 0
  have hr_lim : Tendsto r atTop (𝓝 T) := by
    have hfrac : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ))) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ))) =
          fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := by
        funext n
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hn2]
        ring
      rw [heq]
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp [add_assoc]; norm_num
      simpa only [sub_zero] using tendsto_const_nhds.sub h1
    simpa only [mul_one] using tendsto_const_nhds.mul hfrac
  have hdiff_bdd : ∀ n : ℕ, ∀ x : Fin d → ℝ, Convex.l1Norm x < r₀ →
      ‖G_seq n x - G_seq 0 x‖ ≤ 2 * (4 * (d : ℝ) - 1) * θ := by
    intro n x hx
    have hxn : Convex.l1Norm x < r n := by
      refine hx.trans_le ?_
      dsimp [r₀, r]
      refine mul_le_mul_of_nonneg_left ?_ hT.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have htri := norm_add_le (G_seq n x - g x) (g x - G_seq 0 x)
    rw [sub_add_sub_cancel] at htri
    have h1 : ‖G_seq n x - g x‖ ≤ (4 * (d : ℝ) - 1) * θ := by
      rw [norm_sub_rev]; exact hG_seq n x hxn
    linarith [hG_seq 0 x hx]
  have hdiff_lin : ∀ n : ℕ, ∀ x : Fin d → ℝ,
      G_seq n x - G_seq 0 x = ∑ i : Fin d, x i •
        (G_seq n (Pi.single i 1) - G_seq 0 (Pi.single i 1)) := by
    intro n x
    have hcoord : ∀ i : Fin d, ∀ t : ℝ,
        G_seq n (Pi.single i t) - G_seq 0 (Pi.single i t) =
          t • (G_seq n (Pi.single i 1) - G_seq 0 (Pi.single i 1)) := by
      intro i t
      let φ : ℝ →+ X := (G_seq n - G_seq 0).comp (AddMonoidHom.single (fun _ : Fin d ↦ ℝ) i)
      have hφ_bdd : ∀ s ∈ Set.Ioo (-r₀) r₀, ‖φ s‖ ≤ 2 * (4 * (d : ℝ) - 1) * θ := fun s hs ↦ by
        have hs_l1 : Convex.l1Norm (Pi.single (M := fun _ : Fin d ↦ ℝ) i s) < r₀ := by
          rw [l1Norm_single]
          exact abs_lt.mpr ⟨hs.1, hs.2⟩
        exact hdiff_bdd n _ hs_l1
      exact eq_smul_one_of_bddAbove_norm_Ioo (by linarith : -r₀ < r₀) hφ_bdd t
    have hx_sum : x = ∑ i : Fin d, Pi.single i (x i) := (Finset.univ_sum_single x).symm
    conv_lhs => rw [hx_sum, map_sum (G_seq n), map_sum (G_seq 0), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i (x i)
  let R : ℝ := 2 / r₀ * (2 * (4 * (d : ℝ) - 1) * θ)
  have hvec_bdd : ∀ n : ℕ, ∀ i : Fin d,
      ‖G_seq n (Pi.single i 1) - G_seq 0 (Pi.single i 1)‖ ≤ R := by
    intro n i
    have h_half : Convex.l1Norm (Pi.single (M := fun _ : Fin d ↦ ℝ) i (r₀ / 2)) < r₀ := by
      rw [l1Norm_single, abs_of_pos (by linarith)]
      linarith
    have h1 := hdiff_bdd n _ h_half
    have hlin := hdiff_lin n (Pi.single i (r₀ / 2))
    have hsingle_eq : (∑ j : Fin d, (Pi.single (M := fun _ : Fin d ↦ ℝ) i (r₀ / 2)) j •
        (G_seq n (Pi.single j 1) - G_seq 0 (Pi.single j 1))) =
        (r₀ / 2) • (G_seq n (Pi.single i 1) - G_seq 0 (Pi.single i 1)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hlin, hsingle_eq, norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    have hr₀2 : 0 < r₀ / 2 := by linarith
    calc
      ‖G_seq n (Pi.single i 1) - G_seq 0 (Pi.single i 1)‖
          = (2 / r₀) * ((r₀ / 2) * ‖G_seq n (Pi.single i 1) - G_seq 0 (Pi.single i 1)‖) := by
            field_simp [hr₀_pos.ne']
      _ ≤ (2 / r₀) * (2 * (4 * (d : ℝ) - 1) * θ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  let W : ℕ → (Fin d → X) := fun n i ↦ G_seq n (Pi.single i 1) - G_seq 0 (Pi.single i 1)
  have hR_nonneg : 0 ≤ R := by
    have hd1 : (0 : ℝ) ≤ 4 * (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    dsimp [R]; positivity
  have hW_mem : ∀ n : ℕ, W n ∈ Metric.closedBall (0 : Fin d → X) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    exact hvec_bdd n
  obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : Fin d → X) R).tendsto_subseq hW_mem
  let G : (Fin d → ℝ) →+ X :=
    { toFun := fun x ↦ G_seq 0 x + ∑ i : Fin d, x i • w i
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel }
  have hG_lim : ∀ x : Fin d → ℝ, Tendsto (fun n : ℕ ↦ G_seq (φ n) x) atTop (𝓝 (G x)) := by
    intro x
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ i : Fin d, x i • W (φ n) i) atTop
        (𝓝 (∑ i : Fin d, x i • w i)) :=
      (show Continuous (fun v : Fin d → X ↦ ∑ i : Fin d, x i • v i) by
        fun_prop).continuousAt.tendsto.comp hφ_lim
    have heq : (fun n : ℕ ↦ G_seq (φ n) x) =
        fun n : ℕ ↦ G_seq 0 x + ∑ i : Fin d, x i • W (φ n) i := by
      funext n
      have h := hdiff_lin (φ n) x
      calc
        G_seq (φ n) x = G_seq 0 x + (G_seq (φ n) x - G_seq 0 x) := by abel
        _ = G_seq 0 x + ∑ i : Fin d, x i • W (φ n) i := by rw [h]
    rw [heq]
    exact tendsto_const_nhds.add hsum_lim
  refine ⟨G, fun x hx ↦ ?_, fun hct ↦ ?_⟩
  · have hx_ev : ∀ᶠ n in atTop, Convex.l1Norm x < r (φ n) :=
      (hr_lim.comp hφ_mono.tendsto_atTop).eventually (Ioi_mem_nhds hx)
    refine le_of_tendsto (tendsto_const_nhds.sub (hG_lim x)).norm ?_
    filter_upwards [hx_ev] with n hn
    exact hG_seq (φ n) x hn
  · have hlin_coord : ∀ i : Fin d, ∃ L_i : ℝ →L[ℝ] X, ∀ t, G (Pi.single i t) = L_i t := by
      intro i
      obtain ⟨t₀, ht₀, hct⟩ := hct i
      let δ : ℝ := min (t₀ + T) (T - t₀)
      have hδ : 0 < δ := lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])
      let ψ_i : ℝ →+ X := G.comp (AddMonoidHom.single (fun _ : Fin d ↦ ℝ) i)
      refine continuousLinearMap_of_addMonoidHom_near_continuousAt ((4 * (d : ℝ) - 1) * θ) hct
        (G := ψ_i) ⟨δ, hδ, fun t ht ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
      have ht_mem : t ∈ Set.Ioo (-T) T :=
        ⟨by linarith [ht.2, min_le_left (t₀ + T) (T - t₀)],
          by linarith [ht.1, min_le_right (t₀ + T) (T - t₀)]⟩
      have ht_l1 : Convex.l1Norm (Pi.single (M := fun _ : Fin d ↦ ℝ) i t) < T := by
        rw [l1Norm_single]
        exact abs_lt.mpr ht_mem
      refine le_of_tendsto (tendsto_const_nhds.sub (hG_lim (Pi.single i t))).norm ?_
      filter_upwards [(hr_lim.comp hφ_mono.tendsto_atTop).eventually (Ioi_mem_nhds ht_l1)] with
        n hn
      exact hG_seq (φ n) (Pi.single i t) hn
    choose L hL using hlin_coord
    let G_lin : (Fin d → ℝ) →L[ℝ] X :=
      ∑ i : Fin d, (ContinuousLinearMap.proj i).smulRight (L i 1)
    refine ⟨G_lin, fun x ↦ ?_⟩
    have hx_sum : x = ∑ i : Fin d, Pi.single i (x i) := (Finset.univ_sum_single x).symm
    have hG_sum : G x = ∑ i : Fin d, G (Pi.single i (x i)) := by
      conv_lhs => rw [hx_sum]
      exact map_sum G _ Finset.univ
    have hL_eq : ∀ i : Fin d, ∀ t : ℝ, L i t = t • L i 1 := fun i t ↦ by
      simpa only [smul_eq_mul, mul_one] using (L i).map_smul t (1 : ℝ)
    rw [hG_sum]
    simp only [G_lin, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hL i (x i), hL_eq i (x i)]

end Multivariate

end Analysis

namespace EuclideanSpace

open Analysis

private lemma equiv_symm_single {d : ℕ} (i : Fin d) (t : ℝ) :
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single i t) = EuclideanSpace.single i t := by
  ext j
  simp [PiLp.single_apply]

/-- **Kominek's Local Multivariate Stability on `EuclideanSpace ℝ (Fin d)` (Box `[-T, T)^d`).** -/
theorem kominek_additive_stability_box {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    {g : EuclideanSpace ℝ (Fin d) → X}
    (hg : IsThetaAdditiveOn θ {x | ∀ i, x i ∈ Set.Ico (-T) T} g) :
    ∃ G : EuclideanSpace ℝ (Fin d) →+ X,
      (∀ x, (∀ i, x i ∈ Set.Ico (-T) T) → ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) ∧
      ((∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun t ↦ g (EuclideanSpace.single i t)) t₀) →
        ∃ G_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] X, ∀ x, G x = G_lin x) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hg_pi : IsThetaAdditiveOn θ {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ico (-T) T}
      (fun x ↦ g (e.symm x)) :=
    hg.comp_addMonoidHom e.symm.toAddMonoidHom fun x hx i ↦ by simpa [e] using hx i
  obtain ⟨G_pi, hbd, hlin⟩ := Analysis.kominek_additive_stability_box hd hT hθ hg_pi
  refine ⟨G_pi.comp e.toAddMonoidHom, fun x hx ↦ ?_, fun hct ↦ ?_⟩
  · simpa [e] using hbd (e x) fun i ↦ by simpa [e] using hx i
  · have hct_pi : ∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T,
        ContinuousAt (fun t ↦ g (e.symm (Pi.single i t))) t₀ := fun i ↦ by
      simpa only [e, equiv_symm_single] using hct i
    obtain ⟨L_pi, hL_pi⟩ := hlin hct_pi
    exact ⟨L_pi.comp e.toContinuousLinearMap, fun x ↦ by
      simpa [e] using hL_pi (e x)⟩

/-- **Global Multivariate Hyers–Kominek Stability on `EuclideanSpace ℝ (Fin d)`.** -/
theorem kominek_additive_stability_univ {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {θ : ℝ} (hθ : 0 ≤ θ)
    {g : EuclideanSpace ℝ (Fin d) → X} (hg : IsThetaAdditiveOn θ Set.univ g) :
    ∃ G : EuclideanSpace ℝ (Fin d) →+ X,
      (∀ x, ‖g x - G x‖ ≤ θ) ∧
      (∀ G' : EuclideanSpace ℝ (Fin d) →+ X, (∃ B : ℝ, ∀ x, ‖g x - G' x‖ ≤ B) → G' = G) ∧
      ((∀ i : Fin d, ∃ t₀ : ℝ, ContinuousAt (fun t ↦ g (EuclideanSpace.single i t)) t₀) →
        ∃ G_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] X, ∀ x, G x = G_lin x) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hg_pi : IsThetaAdditiveOn θ Set.univ (fun x ↦ g (e.symm x)) :=
    hg.comp_addMonoidHom e.symm.toAddMonoidHom fun _ _ ↦ trivial
  obtain ⟨G_pi, hbd, huniq, hlin⟩ := Analysis.kominek_additive_stability_univ hθ hg_pi
  refine ⟨G_pi.comp e.toAddMonoidHom, fun x ↦ ?_, fun G' ⟨B, hB⟩ ↦ ?_, fun hct ↦ ?_⟩
  · simpa [e] using hbd (e x)
  · have hG' : G'.comp e.symm.toAddMonoidHom = G_pi :=
      huniq (G'.comp e.symm.toAddMonoidHom) ⟨B, fun x ↦ hB (e.symm x)⟩
    ext x
    simpa [e] using DFunLike.congr_fun hG' (e x)
  · have hct_pi : ∀ i : Fin d, ∃ t₀ : ℝ, ContinuousAt (fun t ↦ g (e.symm (Pi.single i t))) t₀ :=
      fun i ↦ by simpa only [e, equiv_symm_single] using hct i
    obtain ⟨L_pi, hL_pi⟩ := hlin hct_pi
    exact ⟨L_pi.comp e.toContinuousLinearMap, fun x ↦ by simpa [e] using hL_pi (e x)⟩

private lemma l1Norm_eq_convex {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x.l1Norm = Convex.l1Norm (WithLp.ofLp x) :=
  rfl

/-- **Kominek's Stability on the Closed $\ell_1$-Ball in `EuclideanSpace ℝ (Fin d)`.** -/
theorem kominek_additive_stability_closed_l1Ball {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    {g : EuclideanSpace ℝ (Fin d) → X}
    (hg : IsThetaAdditiveOn θ {x : EuclideanSpace ℝ (Fin d) | x.l1Norm ≤ T} g) :
    ∃ G : EuclideanSpace ℝ (Fin d) →+ X,
      (∀ x : EuclideanSpace ℝ (Fin d), x.l1Norm < T → ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) ∧
      ((∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun t ↦ g (EuclideanSpace.single i t)) t₀) →
        ∃ G_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] X, ∀ x, G x = G_lin x) ∧
      (ContinuousOn g {x : EuclideanSpace ℝ (Fin d) | x.l1Norm ≤ T} →
        ∃ G_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] X,
          (∀ x, G x = G_lin x) ∧ ∀ x : EuclideanSpace ℝ (Fin d),
            x.l1Norm ≤ T → ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hg_pi : IsThetaAdditiveOn θ {x : Fin d → ℝ | Convex.l1Norm x ≤ T}
      (fun x ↦ g (e.symm x)) :=
    hg.comp_addMonoidHom e.symm.toAddMonoidHom fun x (hx : Convex.l1Norm x ≤ T) ↦ by
      change (e.symm x).l1Norm ≤ T
      rw [l1Norm_eq_convex]
      exact hx
  obtain ⟨G_pi, hbd, hlin, hcont_ext⟩ :=
    Analysis.kominek_additive_stability_closed_l1Ball hd hT hθ hg_pi
  refine ⟨G_pi.comp e.toAddMonoidHom, fun x hx ↦ ?_, fun hct ↦ ?_, fun hcont ↦ ?_⟩
  · exact hbd (e x) (by change Convex.l1Norm (WithLp.ofLp x) < T; rwa [← l1Norm_eq_convex])
  · have hct_pi : ∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T,
        ContinuousAt (fun t ↦ g (e.symm (Pi.single i t))) t₀ := fun i ↦ by
      simpa only [e, equiv_symm_single] using hct i
    obtain ⟨L_pi, hL_pi⟩ := hlin hct_pi
    exact ⟨L_pi.comp e.toContinuousLinearMap, fun x ↦ by simpa [e] using hL_pi (e x)⟩
  · have hcont_pi : ContinuousOn (fun x : Fin d → ℝ ↦ g (e.symm x))
        {x | Convex.l1Norm x ≤ T} :=
      hcont.comp e.symm.continuous.continuousOn fun x (hx : Convex.l1Norm x ≤ T) ↦ by
        change (e.symm x).l1Norm ≤ T
        rw [l1Norm_eq_convex]
        exact hx
    obtain ⟨L_pi, hL_pi, hbd_closed⟩ := hcont_ext hcont_pi
    exact ⟨L_pi.comp e.toContinuousLinearMap,
      fun x ↦ by simpa [e] using hL_pi (e x),
      fun x hx ↦ by
        simpa [e] using hbd_closed (e x)
          (by change Convex.l1Norm (WithLp.ofLp x) ≤ T; rwa [← l1Norm_eq_convex])⟩

/-- **Kominek's Stability on the Open $\ell_1$-Ball in `EuclideanSpace ℝ (Fin d)`** (under
`[ProperSpace X]`). -/
theorem kominek_additive_stability_l1Ball {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [ProperSpace X] (hd : 0 < d) {T θ : ℝ} (hT : 0 < T)
    (hθ : 0 ≤ θ) {g : EuclideanSpace ℝ (Fin d) → X}
    (hg : IsThetaAdditiveOn θ {x : EuclideanSpace ℝ (Fin d) | x.l1Norm < T} g) :
    ∃ G : EuclideanSpace ℝ (Fin d) →+ X,
      (∀ x : EuclideanSpace ℝ (Fin d), x.l1Norm < T → ‖g x - G x‖ ≤ (4 * (d : ℝ) - 1) * θ) ∧
      ((∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T,
          ContinuousAt (fun t ↦ g (EuclideanSpace.single i t)) t₀) →
        ∃ G_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] X, ∀ x, G x = G_lin x) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hg_pi : IsThetaAdditiveOn θ {x : Fin d → ℝ | Convex.l1Norm x < T}
      (fun x ↦ g (e.symm x)) :=
    hg.comp_addMonoidHom e.symm.toAddMonoidHom fun x (hx : Convex.l1Norm x < T) ↦ by
      change (e.symm x).l1Norm < T
      rw [l1Norm_eq_convex]
      exact hx
  obtain ⟨G_pi, hbd, hlin⟩ := Analysis.kominek_additive_stability_l1Ball hd hT hθ hg_pi
  refine ⟨G_pi.comp e.toAddMonoidHom, fun x hx ↦ ?_, fun hct ↦ ?_⟩
  · exact hbd (e x) (by change Convex.l1Norm (WithLp.ofLp x) < T; rwa [← l1Norm_eq_convex])
  · have hct_pi : ∀ i : Fin d, ∃ t₀ ∈ Set.Ioo (-T) T,
        ContinuousAt (fun t ↦ g (e.symm (Pi.single i t))) t₀ := fun i ↦ by
      simpa only [e, equiv_symm_single] using hct i
    obtain ⟨L_pi, hL_pi⟩ := hlin hct_pi
    exact ⟨L_pi.comp e.toContinuousLinearMap, fun x ↦ by simpa [e] using hL_pi (e x)⟩

end EuclideanSpace

namespace Analysis

section Witnesses

/-- **Positive Witness for Kominek Stability.** The genuinely non-additive continuous map
`g x = (x 0 + 2 * x 1 : ℂ) + ((1 / 3 : ℝ) * Real.sin (x 0)) * Complex.I` on
`EuclideanSpace ℝ (Fin 2)` is `1`-additive globally (hence on `[-1, 1)^2`), and its linear
approximation `G x = (x 0 + 2 * x 1 : ℂ)` satisfies `‖g x - G x‖ ≤ (4 * 2 - 1) * 1` while `g`
fails exact additivity. -/
theorem kominek_additive_stability_witness :
    let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
      ((x 0 + 2 * x 1 : ℝ) : ℂ) + (((1 / 3 : ℝ) * Real.sin (x 0) : ℝ) : ℂ) * Complex.I
    let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
        (2 : ℝ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))
    IsThetaAdditiveOn 1 {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Ico (-1 : ℝ) 1} g ∧
      (¬ IsThetaAdditiveOn 0 Set.univ g) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (∀ i, x i ∈ Set.Ico (-1 : ℝ) 1) → ‖g x - G x‖ ≤ (4 * ((2 : ℕ) : ℝ) - 1) * 1) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    ((x 0 + 2 * x 1 : ℝ) : ℂ) + (((1 / 3 : ℝ) * Real.sin (x 0) : ℝ) : ℂ) * Complex.I
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
      (2 : ℝ) • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))
  refine ⟨?_, ?_, ?_⟩
  · intro x _ y _ _
    have hdiff : g (x + y) - g x - g y =
        (((1 / 3 : ℝ) * (Real.sin (x 0 + y 0) - Real.sin (x 0) - Real.sin (y 0)) : ℝ) : ℂ) *
          Complex.I := by
      simp only [g, PiLp.add_apply]
      push_cast
      ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hsin : |Real.sin (x 0 + y 0) - Real.sin (x 0) - Real.sin (y 0)| ≤ 3 := by
      calc
        |Real.sin (x 0 + y 0) - Real.sin (x 0) - Real.sin (y 0)|
            ≤ |Real.sin (x 0 + y 0) - Real.sin (x 0)| + |Real.sin (y 0)| := abs_sub _ _
        _ ≤ (|Real.sin (x 0 + y 0)| + |Real.sin (x 0)|) + |Real.sin (y 0)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ (1 + 1) + 1 := add_le_add (add_le_add (Real.abs_sin_le_one _)
            (Real.abs_sin_le_one _)) (Real.abs_sin_le_one _)
        _ = 3 := by norm_num
    linarith
  · intro h0
    have h := h0 (EuclideanSpace.single 0 (Real.pi / 2)) trivial
      (EuclideanSpace.single 0 (Real.pi / 2)) trivial trivial
    have hpi : Real.sin (Real.pi / 2 + Real.pi / 2) = 0 := by
      rw [add_halves, Real.sin_pi]
    have hpi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
    have hdiff : g (EuclideanSpace.single 0 (Real.pi / 2) + EuclideanSpace.single 0 (Real.pi / 2)) -
        g (EuclideanSpace.single 0 (Real.pi / 2)) - g (EuclideanSpace.single 0 (Real.pi / 2)) =
        ((-(2 / 3 : ℝ) : ℝ) : ℂ) * Complex.I := by
      simp only [g, PiLp.add_apply, PiLp.single_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        add_zero, mul_zero, hpi, hpi2]
      push_cast
      ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    norm_num at h
  · intro x _
    have hG : (G x : ℂ) = ((x 0 + 2 * x 1 : ℝ) : ℂ) := by
      simp only [G, add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, Complex.ofRealCLM_apply, EuclideanSpace.coe_proj, Complex.real_smul]
      push_cast
      ring
    have hdiff : g x - G x = (((1 / 3 : ℝ) * Real.sin (x 0) : ℝ) : ℂ) * Complex.I := by
      rw [hG]; simp only [g]; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have hsin := Real.abs_sin_le_one (x 0)
    linarith

/-- **Dimension-Positivity Sharpness Witness (`d = 0`).** At dimension `d = 0`, the zero map
`Fin 0 → ℝ → ℝ` is `1`-additive on `[-1, 1)^0`, yet no additive homomorphism can satisfy
`‖g x - G x‖ ≤ (4 * 0 - 1) * 1 = -1`. Hence `0 < d` in Kominek's stability bound is sharp. -/
theorem not_kominek_additive_bound_zero_dim :
    IsThetaAdditiveOn 1 {x : Fin 0 → ℝ | ∀ i, x i ∈ Set.Ico (-1 : ℝ) 1} (fun _ ↦ (0 : ℝ)) ∧
      ¬ ∃ G : (Fin 0 → ℝ) →+ ℝ,
        ∀ x : Fin 0 → ℝ, (∀ i, x i ∈ Set.Ico (-1 : ℝ) 1) →
          ‖(0 : ℝ) - G x‖ ≤ (4 * ((0 : ℕ) : ℝ) - 1) * 1 := by
  refine ⟨fun _ _ _ _ _ ↦ by norm_num, ?_⟩
  rintro ⟨G, hG⟩
  have h0 := hG 0 fun i ↦ Fin.elim0 i
  norm_num at h0

/-- **Continuity-Point Sharpness Witness.** For every `d > 0` and `T > 0`, there exists a
`0`-additive map `g : (Fin d → ℝ) → ℝ` (hence `θ`-additive for every `θ ≥ 0`) that is not within
any finite uniform bound of any continuous `ℝ`-linear map `(Fin d → ℝ) →L[ℝ] ℝ` on either the box
`[-T, T)^d` or the open $\ell_1$-ball `{x | Convex.l1Norm x < T}`. -/
theorem exists_zero_additive_not_bdd_from_continuousLinear {d : ℕ} (hd : 0 < d) {T : ℝ}
    (hT : 0 < T) :
    ∃ g : (Fin d → ℝ) → ℝ,
      IsThetaAdditiveOn 0 Set.univ g ∧
      (∀ G_lin : (Fin d → ℝ) →L[ℝ] ℝ, ∀ M : ℝ,
        ¬ ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Ico (-T) T) → ‖g x - G_lin x‖ ≤ M) ∧
      (∀ G_lin : (Fin d → ℝ) →L[ℝ] ℝ, ∀ M : ℝ,
        ¬ ∀ x : Fin d → ℝ, Convex.l1Norm x < T → ‖g x - G_lin x‖ ≤ M) := by
  obtain ⟨f, hf1, hfsqrt⟩ := Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  let idx₀ : Fin d := ⟨0, hd⟩
  let g : (Fin d → ℝ) → ℝ := fun x ↦ f (x idx₀)
  have hg0 : IsThetaAdditiveOn 0 Set.univ g := by
    intro x _ y _ _
    simp [g, map_add]
  have hno_lin : ∀ G_lin : (Fin d → ℝ) →L[ℝ] ℝ, ∀ M : ℝ,
      (∀ t ∈ Set.Ioo (-T) T, ‖g (Pi.single idx₀ t) - G_lin (Pi.single idx₀ t)‖ ≤ M) → False := by
    intro G_lin M hM
    let φ : ℝ →+ ℝ :=
      { toFun := fun t ↦ f t - t * G_lin (Pi.single idx₀ 1)
        map_zero' := by simp [map_zero]
        map_add' := fun a b ↦ by simp only [map_add, add_mul]; ring }
    have hbdd : ∀ t ∈ Set.Ioo (-T) T, φ t ≤ M := fun t ht ↦ by
      have hsingle_smul : Pi.single (M := fun _ : Fin d ↦ ℝ) idx₀ t =
          t • Pi.single (M := fun _ : Fin d ↦ ℝ) idx₀ 1 := by
        ext j
        rcases eq_or_ne j idx₀ with rfl | hj
        · simp
        · simp [Pi.single_eq_of_ne hj]
      have hle := hM t ht
      have hGeq : G_lin (Pi.single idx₀ t) = t * G_lin (Pi.single idx₀ 1) := by
        rw [hsingle_smul, G_lin.map_smul, smul_eq_mul]
      have hgeq : g (Pi.single idx₀ t) = f t := by simp [g]
      rw [hgeq, hGeq, Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans hle
    have hsqrt := Real.eq_mul_one_of_bddAbove_Ioo (by linarith : -T < T) hbdd (√2)
    have h1 : φ 1 = -G_lin (Pi.single idx₀ 1) := by simp [φ, hf1]
    have h2 : φ (√2) = 1 - √2 * G_lin (Pi.single idx₀ 1) := by simp [φ, hfsqrt]
    rw [h1, h2] at hsqrt
    linarith
  refine ⟨g, hg0, fun G_lin M hM ↦ hno_lin G_lin M fun t ht ↦ hM _ fun j ↦ ?_,
      fun G_lin M hM ↦ hno_lin G_lin M fun t ht ↦ hM _ ?_⟩
  · rcases eq_or_ne j idx₀ with rfl | hj
    · exact ⟨ht.1.le, ht.2⟩
    · rw [Pi.single_eq_of_ne hj]; exact ⟨by linarith, hT⟩
  · rw [l1Norm_single]
    exact abs_lt.mpr ht

end Witnesses

end Analysis
