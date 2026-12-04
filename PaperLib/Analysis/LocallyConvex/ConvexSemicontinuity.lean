module

public import PaperLib.Analysis.Subadditive.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Upper Semicontinuity, Continuity, and Sublinearity of Convex Functionals

This module develops the foundational regularity theory of real-valued convex functionals on real
topological vector spaces, together with the equivalence between subadditive convex functionals
vanishing at zero and sublinear functionals, and concrete sharpness and infinite-dimensional
counterexamples under standard Lean axioms:

1. **Convexity and local upper semicontinuity criteria**: open-unit-interval convexity
   characterization (`ConvexOn.univ_iff_lt_one`), midpoint inequality
   (`ConvexOn.two_mul_le_add_sub`), neighborhood-basis and balanced-neighborhood
   characterizations of upper semicontinuity at a point
   (`UpperSemicontinuousAt.iff_hasBasis_zero`, `UpperSemicontinuousAt.iff_exists_balanced`), and
   the pointwise-to-set characterization of upper semicontinuity on open sets
   (`UpperSemicontinuousOn.iff_forall_upperSemicontinuousAt_of_isOpen`).
2. **Automatic regularity of convex functionals on topological vector spaces**: upper
   semicontinuity from local boundedness from above on an open set
   (`ConvexOn.upperSemicontinuousAt_of_bddAbove_of_isOpen`,
   `ConvexOn.upperSemicontinuousOn_of_bddAbove_of_isOpen`), global upper semicontinuity from an
   upper bound on any nonempty open set (`ConvexOn.upperSemicontinuous_of_bddAbove_on_open`),
   continuity from upper semicontinuity (`ConvexOn.continuous_of_upperSemicontinuous`), and the
   full `TFAE` equivalence (`ConvexOn.continuous_tfae_of_tvs`).
3. **Subadditive–convex–sublinear equivalence and separation witnesses**: characterization of
   `Subadditive.IsSublinear` as subadditivity plus vanishing at zero plus convexity
   (`Subadditive.isSubadditiveConvex_iff_isSublinear`), sharpness witnesses on $\mathbb{R}$
   (`Subadditive.exists_convex_not_isSublinear`, `Subadditive.exists_zero_not_convexOn`,
   `ConvexOn.exists_zero_not_subadditive`), and a discontinuous linear functional (hence convex
   and sublinear) on $\ell^2(\mathbb{N}; \mathbb{R})$ unbounded above on every nonempty open set
   (`ConvexOn.exists_lp_sublinear_not_continuous_and_not_bddAbove_open`).

## Main declarations

* `ConvexOn.univ_iff_lt_one`, `ConvexOn.two_mul_le_add_sub`: open-interval convexity and midpoint
  inequality on `Set.univ`.
* `UpperSemicontinuousAt.iff_hasBasis_zero`, `UpperSemicontinuousAt.iff_exists_balanced`,
  `UpperSemicontinuousOn.iff_forall_upperSemicontinuousAt_of_isOpen`: neighborhood-basis,
  balanced-neighborhood, and open-set characterizations of upper semicontinuity.
* `ConvexOn.upperSemicontinuousAt_of_bddAbove_of_isOpen`,
  `ConvexOn.upperSemicontinuousOn_of_bddAbove_of_isOpen`,
  `ConvexOn.continuous_of_upperSemicontinuous`,
  `ConvexOn.upperSemicontinuous_of_bddAbove_on_open`, `ConvexOn.continuous_tfae_of_tvs`:
  automatic upper semicontinuity and continuity for convex functionals bounded above on a nonempty
  open set.
* `Subadditive.isSubadditiveConvex_iff_isSublinear`: equivalence of sublinearity with
  subadditivity, vanishing at `0`, and global convexity.
* `Subadditive.exists_convex_not_isSublinear`, `Subadditive.exists_zero_not_convexOn`,
  `ConvexOn.exists_zero_not_subadditive`,
  `ConvexOn.exists_lp_sublinear_not_continuous_and_not_bddAbove_open`: sharpness witnesses on
  $\mathbb{R}$ and an unbounded-on-every-open-set linear functional on $\ell^2(\mathbb{N};
  \mathbb{R})$.
-/

public section

open Filter Set
open scoped Pointwise Topology

/-! ### 1. Convexity characterizations and upper semicontinuity on topological vector spaces -/

section ConvexBasics

/-- A real-valued functional $\varphi : E \to \mathbb{R}$ on a real vector space is convex on
`Set.univ` if and only if $\varphi(t x + (1 - t) y) \le t \varphi(x) + (1 - t) \varphi(y)$ for all
$x, y \in E$ and $t \in (0, 1)$. -/
theorem ConvexOn.univ_iff_lt_one {E : Type*} [AddCommGroup E] [Module ℝ E] {φ : E → ℝ} :
    ConvexOn ℝ Set.univ φ ↔
      ∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 →
        φ (t • x + (1 - t) • y) ≤ t * φ x + (1 - t) * φ y := by
  constructor
  · intro hφ x y t ht0 ht1
    simpa only [smul_eq_mul] using
      hφ.2 (mem_univ x) (mem_univ y) ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
  · intro h
    rw [convexOn_iff_forall_pos]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    have ha1 : a < 1 := by linarith
    subst hb_eq
    simpa only [smul_eq_mul] using h x y a ha ha1

/-- Midpoint inequality for globally convex real-valued functionals:
$2 \varphi(x) \le \varphi(x + u) + \varphi(x - u)$. -/
theorem ConvexOn.two_mul_le_add_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x u : E) :
    2 * φ x ≤ φ (x + u) + φ (x - u) := by
  have hmid : (1 / 2 : ℝ) • (x + u) + (1 / 2 : ℝ) • (x - u) = x := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
    norm_num
  have hle := hφ.2 (mem_univ (x + u)) (mem_univ (x - u))
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hle
  linarith

end ConvexBasics

section UpperSemicontinuityCriteria

/-- Neighborhood-basis characterization of upper semicontinuity at $x_0$ in a topological additive
group: $\varphi : E \to \mathbb{R}$ is upper semicontinuous at $x_0$ if and only if for every
$\varepsilon > 0$ there is a basis element $b_i$ with
$\varphi(x_0 + u) < \varphi(x_0) + \varepsilon$ for all $u \in b_i$. -/
theorem UpperSemicontinuousAt.iff_hasBasis_zero {E ι : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p : ι → Prop} {b : ι → Set E}
    (hb : (𝓝 (0 : E)).HasBasis p b) (φ : E → ℝ) (x₀ : E) :
    UpperSemicontinuousAt φ x₀ ↔
      ∀ ε : ℝ, 0 < ε → ∃ i, p i ∧ ∀ u ∈ b i, φ (x₀ + u) < φ x₀ + ε := by
  rw [upperSemicontinuousAt_iff]
  have hshift : ∀ ε : ℝ,
      (∀ᶠ x' in 𝓝 x₀, φ x' < φ x₀ + ε) ↔
        ∃ i, p i ∧ ∀ u ∈ b i, φ (x₀ + u) < φ x₀ + ε := by
    intro ε
    constructor
    · intro h
      have h0 : Tendsto (fun u : E ↦ x₀ + u) (𝓝 (0 : E)) (𝓝 x₀) :=
        (continuous_const.add continuous_id).tendsto' 0 x₀ (add_zero x₀)
      exact hb.eventually_iff.mp (h0.eventually h)
    · rintro ⟨i, hpi, hi⟩
      have hu : ∀ᶠ u in 𝓝 (0 : E), φ (x₀ + u) < φ x₀ + ε :=
        hb.eventually_iff.mpr ⟨i, hpi, hi⟩
      have hsub : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 (0 : E)) :=
        (continuous_id.sub continuous_const).tendsto' x₀ 0 (sub_self x₀)
      exact (hsub.eventually hu).mono fun x hx ↦ by simpa only [add_sub_cancel] using hx
  constructor
  · intro h ε hε
    exact (hshift ε).mp (h (φ x₀ + ε) (lt_add_of_pos_right _ hε))
  · intro h y hy
    have hε : 0 < y - φ x₀ := sub_pos.mpr hy
    have hy_eq : φ x₀ + (y - φ x₀) = y := add_sub_cancel _ _
    simpa only [hy_eq] using (hshift (y - φ x₀)).mpr (h (y - φ x₀) hε)

/-- Balanced-neighborhood characterization of upper semicontinuity at $x_0$ in a real topological
vector space. -/
theorem UpperSemicontinuousAt.iff_exists_balanced {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (φ : E → ℝ) (x₀ : E) :
    UpperSemicontinuousAt φ x₀ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ U ∈ 𝓝 (0 : E), Balanced ℝ U ∧ ∀ u ∈ U, φ (x₀ + u) < φ x₀ + ε := by
  rw [UpperSemicontinuousAt.iff_hasBasis_zero (nhds_basis_balanced ℝ E) φ x₀]
  refine forall₂_congr fun _ _ ↦ ?_
  simp only [id_eq, and_assoc]

/-- On an open set $G$, upper semicontinuity on $G$ is equivalent to upper semicontinuity at every
point of $G$. -/
theorem UpperSemicontinuousOn.iff_forall_upperSemicontinuousAt_of_isOpen {α β : Type*}
    [TopologicalSpace α] [Preorder β] {φ : α → β} {G : Set α} (hG : IsOpen G) :
    UpperSemicontinuousOn φ G ↔ ∀ x ∈ G, UpperSemicontinuousAt φ x := by
  rw [upperSemicontinuousOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  simp only [UpperSemicontinuousWithinAt, SemicontinuousWithinAt, UpperSemicontinuousAt,
    SemicontinuousAt, nhdsWithin_eq_nhds.mpr (hG.mem_nhds hx)]

end UpperSemicontinuityCriteria

/-! ### 2. Automatic upper semicontinuity and continuity of convex functionals -/

section AutomaticRegularity

/-- A globally convex real-valued functional on a real topological vector space bounded above
on an open set $G$ is upper semicontinuous at every point $x_0 \in G$. -/
theorem ConvexOn.upperSemicontinuousAt_of_bddAbove_of_isOpen {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hG : IsOpen G)
    (hG_bdd : BddAbove (φ '' G)) {x₀ : E} (hx₀ : x₀ ∈ G) :
    UpperSemicontinuousAt φ x₀ := by
  rw [UpperSemicontinuousAt.iff_exists_balanced]
  obtain ⟨M₀, hM₀⟩ := hG_bdd
  intro ε hε
  set D : ℝ := max (M₀ - φ x₀) 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have htrans : ∀ᶠ u in 𝓝 (0 : E), x₀ + u ∈ G :=
    (continuous_const.add continuous_id).tendsto' 0 x₀ (add_zero x₀) (hG.mem_nhds hx₀)
  obtain ⟨B, ⟨hB_nhds, hB_bal⟩, hBG⟩ := (nhds_basis_balanced ℝ E).mem_iff.mp htrans
  set η : ℝ := min (1 / 2) (ε / (2 * D))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hD_pos))
  have hη_lt : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨η • B, (set_smul_mem_nhds_zero_iff hη_pos.ne').mpr hB_nhds, hB_bal.smul η, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hxu : x₀ + u ∈ G := hBG hu
  have hφ_xu : φ (x₀ + u) ≤ M₀ := hM₀ (mem_image_of_mem φ hxu)
  have hconv_id : x₀ + η • u = η • (x₀ + u) + (1 - η) • x₀ := by
    rw [smul_add, sub_smul, one_smul]
    abel
  have hconv := ConvexOn.univ_iff_lt_one.mp hφ (x₀ + u) x₀ η hη_pos hη_lt
  rw [← hconv_id] at hconv
  have hdiff_le : φ (x₀ + u) - φ x₀ ≤ D :=
    (sub_le_sub_right hφ_xu (φ x₀)).trans (le_max_left _ 1)
  have hη_le : η * D ≤ ε / 2 := by
    have h1 : η ≤ ε / (2 * D) := min_le_right _ _
    calc
      η * D ≤ (ε / (2 * D)) * D := mul_le_mul_of_nonneg_right h1 hD_pos.le
      _ = ε / 2 := by field_simp [hD_pos.ne']
  calc
    φ (x₀ + η • u) ≤ η * φ (x₀ + u) + (1 - η) * φ x₀ := hconv
    _ = φ x₀ + η * (φ (x₀ + u) - φ x₀) := by ring
    _ ≤ φ x₀ + η * D := add_le_add_right (mul_le_mul_of_nonneg_left hdiff_le hη_pos.le) (φ x₀)
    _ ≤ φ x₀ + ε / 2 := add_le_add_right hη_le (φ x₀)
    _ < φ x₀ + ε := by linarith

/-- A globally convex real-valued functional on a real topological vector space bounded above
on an open set $G$ is upper semicontinuous on $G$. -/
theorem ConvexOn.upperSemicontinuousOn_of_bddAbove_of_isOpen {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hG : IsOpen G)
    (hG_bdd : BddAbove (φ '' G)) :
    UpperSemicontinuousOn φ G :=
  (UpperSemicontinuousOn.iff_forall_upperSemicontinuousAt_of_isOpen hG).mpr
    fun _ hx ↦ hφ.upperSemicontinuousAt_of_bddAbove_of_isOpen hG hG_bdd hx

/-- Every globally convex upper semicontinuous real-valued functional on a real topological
vector space is continuous. -/
theorem ConvexOn.continuous_of_upperSemicontinuous {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (husc : UpperSemicontinuous φ) :
    Continuous φ := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU_nhds, hU_bal, hU_bound⟩ :=
    (UpperSemicontinuousAt.iff_exists_balanced φ x₀).mp (husc x₀) ε hε
  have hsub : Tendsto (fun x : E ↦ x - x₀) (𝓝 x₀) (𝓝 (0 : E)) :=
    (continuous_id.sub continuous_const).tendsto' x₀ 0 (sub_self x₀)
  refine (hsub.eventually hU_nhds).mono fun x hx ↦ ?_
  have hx_neg : -(x - x₀) ∈ U := hU_bal.neg_mem_iff.mpr hx
  have hplus : φ (x₀ + (x - x₀)) < φ x₀ + ε := hU_bound (x - x₀) hx
  have hminus : φ (x₀ - (x - x₀)) < φ x₀ + ε := by
    simpa only [sub_eq_add_neg] using hU_bound (-(x - x₀)) hx_neg
  have hmid : 2 * φ x₀ ≤ φ (x₀ + (x - x₀)) + φ (x₀ - (x - x₀)) :=
    hφ.two_mul_le_add_sub x₀ (x - x₀)
  have hx_eq : x₀ + (x - x₀) = x := add_sub_cancel x₀ x
  rw [hx_eq] at hplus hmid
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- A globally convex real-valued functional on a real topological vector space bounded above
on a nonempty open set $G$ is upper semicontinuous everywhere on $E$. -/
theorem ConvexOn.upperSemicontinuous_of_bddAbove_on_open {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {G : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hG_ne : G.Nonempty)
    (hG_open : IsOpen G) (hG_bdd : BddAbove (φ '' G)) :
    UpperSemicontinuous φ := by
  obtain ⟨y₀, hy₀⟩ := hG_ne
  obtain ⟨M₀, hM₀⟩ := hG_bdd
  intro x₀
  set w : E := (2 : ℝ) • x₀ - y₀
  have h21 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have h12 : (1 / 2 : ℝ) * (2 : ℝ) = 1 := by norm_num
  let h : E ≃ₜ E :=
    { toFun := fun y ↦ (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • w
      invFun := fun z ↦ (2 : ℝ) • z - w
      left_inv := fun y ↦ by
        dsimp only
        simp only [smul_add, smul_smul, h21, one_smul, add_sub_cancel_right]
      right_inv := fun z ↦ by
        dsimp only
        rw [smul_sub, smul_smul, h12, one_smul, sub_add_cancel]
      continuous_toFun := (continuous_id.const_smul (1 / 2 : ℝ)).add continuous_const
      continuous_invFun := (continuous_id.const_smul (2 : ℝ)).sub continuous_const }
  have hx₀ : x₀ ∈ h '' G := by
    refine ⟨y₀, hy₀, ?_⟩
    change (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • ((2 : ℝ) • x₀ - y₀) = x₀
    rw [smul_sub, smul_smul, h12, one_smul, add_sub_cancel]
  have hbdd : BddAbove (φ '' (h '' G)) := by
    refine ⟨(1 / 2 : ℝ) * M₀ + (1 / 2 : ℝ) * φ w, ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy_le : φ y ≤ M₀ := hM₀ (mem_image_of_mem φ hy)
    have hconv := hφ.2 (mem_univ y) (mem_univ w)
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [smul_eq_mul, smul_eq_mul] at hconv
    change φ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • w) ≤ (1 / 2 : ℝ) * M₀ + (1 / 2 : ℝ) * φ w
    linarith
  exact hφ.upperSemicontinuousAt_of_bddAbove_of_isOpen (h.isOpenMap G hG_open) hbdd hx₀

/-- Equivalence of continuity, upper semicontinuity, and boundedness from above on a nonempty
convex open set for globally convex functionals on a real topological vector space. -/
theorem ConvexOn.continuous_tfae_of_tvs {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    List.TFAE [Continuous φ, UpperSemicontinuous φ,
      ∃ G : Set E, G.Nonempty ∧ Convex ℝ G ∧ IsOpen G ∧ BddAbove (φ '' G)] := by
  tfae_have 1 → 2 := Continuous.upperSemicontinuous
  tfae_have 2 → 3 := by
    intro husc
    refine ⟨{x : E | φ x < φ 0 + 1}, ⟨0, lt_add_one (φ 0)⟩, ?_, ?_, ?_⟩
    · simpa only [mem_univ, true_and] using hφ.convex_lt (φ 0 + 1)
    · exact husc.isOpen_preimage (φ 0 + 1)
    · refine ⟨φ 0 + 1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact le_of_lt hx
  tfae_have 3 → 1 := by
    rintro ⟨G, hG_ne, _, hG_open, hG_bdd⟩
    exact hφ.continuous_of_upperSemicontinuous
      (hφ.upperSemicontinuous_of_bddAbove_on_open hG_ne hG_open hG_bdd)
  tfae_finish

end AutomaticRegularity

/-! ### 3. Subadditive–convex characterization of sublinearity -/

section SubadditiveConvexSublinear

/-- A real-valued functional $\varphi : E \to \mathbb{R}$ on a real vector space is subadditive,
vanishes at $0$, and is globally convex if and only if it is sublinear. -/
theorem Subadditive.isSubadditiveConvex_iff_isSublinear {E : Type*} [AddCommGroup E]
    [Module ℝ E] {φ : E → ℝ} :
    (Subadditive φ ∧ φ 0 = 0 ∧ ConvexOn ℝ Set.univ φ) ↔ Subadditive.IsSublinear φ := by
  constructor
  · rintro ⟨hsub, h0, hconv⟩
    have h_unit : ∀ (y : E) (s : ℝ), 0 ≤ s → s ≤ 1 → φ (s • y) ≤ s * φ y := by
      intro y s hs0 hs1
      have h := hconv.2 (mem_univ y) (mem_univ (0 : E)) hs0 (sub_nonneg.mpr hs1)
        (add_sub_cancel s 1)
      rw [smul_zero, add_zero, h0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h
      exact h
    have h_le : ∀ (d : ℝ), 0 ≤ d → ∀ y : E, φ (d • y) ≤ d * φ y := by
      intro d hd y
      set n : ℕ := Nat.floor d
      set r : ℝ := d - (n : ℝ)
      have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hd)
      have hr1 : r ≤ 1 := by linarith [Nat.lt_floor_add_one d]
      by_cases hn : n = 0
      · have hd1 : d ≤ 1 := by simpa only [r, hn, Nat.cast_zero, sub_zero] using hr1
        exact h_unit y d hd hd1
      · have hn_le : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hnat := hsub.map_natCast_smul_le hn_le y
        have hrem := h_unit y r hr0 hr1
        have hdecomp : d • y = (n : ℝ) • y + r • y := by rw [← add_smul, add_sub_cancel]
        calc
          φ (d • y) = φ ((n : ℝ) • y + r • y) := by rw [hdecomp]
          _ ≤ φ ((n : ℝ) • y) + φ (r • y) := hsub _ _
          _ ≤ (n : ℝ) * φ y + r * φ y := add_le_add hnat hrem
          _ = d * φ y := by ring
    refine ⟨hsub, fun c x hc ↦ ?_⟩
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [zero_smul, zero_mul, h0]
    · refine le_antisymm (h_le c hc x) ?_
      have hinv := h_le c⁻¹ (inv_nonneg.mpr hc) (c • x)
      rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at hinv
      calc
        c * φ x ≤ c * (c⁻¹ * φ (c • x)) := mul_le_mul_of_nonneg_left hinv hc
        _ = φ (c • x) := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  · intro h
    refine ⟨h.subadditive, h.map_zero, convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    calc
      φ (a • x + b • y) ≤ φ (a • x) + φ (b • y) := h.subadditive (a • x) (b • y)
      _ = a * φ x + b * φ y := by
          rw [h.map_smul_of_nonneg ha x, h.map_smul_of_nonneg hb y]
      _ = a • φ x + b • φ y := rfl

end SubadditiveConvexSublinear

/-! ### 4. Sharpness witnesses and an unbounded convex functional on `ℓ²` -/

section SharpnessWitnesses

/-- There exists a subadditive, globally convex function on $\mathbb{R}$ that is not sublinear
(witnessed by the constant function $1$). -/
theorem Subadditive.exists_convex_not_isSublinear :
    ∃ φ : ℝ → ℝ, Subadditive φ ∧ ConvexOn ℝ Set.univ φ ∧ ¬ Subadditive.IsSublinear φ :=
  ⟨fun _ ↦ 1, fun _ _ ↦ by norm_num, convexOn_const 1 convex_univ,
    Subadditive.not_isSublinear_const_one⟩

/-- There exists a subadditive function on $\mathbb{R}$ vanishing at $0$ that is not globally
convex (witnessed by $x \mapsto \sqrt{|x|}$). -/
theorem Subadditive.exists_zero_not_convexOn :
    ∃ φ : ℝ → ℝ, Subadditive φ ∧ φ 0 = 0 ∧ ¬ ConvexOn ℝ Set.univ φ := by
  refine ⟨fun x : ℝ ↦ Real.sqrt |x|, fun x y ↦ ?_, by simp, fun hconv ↦ ?_⟩
  · refine (Real.sqrt_le_sqrt (abs_add_le x y)).trans ?_
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq1 : Real.sqrt |x| ^ 2 = |x| := Real.sq_sqrt (abs_nonneg x)
    have hsq2 : Real.sqrt |y| ^ 2 = |y| := Real.sq_sqrt (abs_nonneg y)
    nlinarith [Real.sqrt_nonneg |x|, Real.sqrt_nonneg |y|]
  · have hle := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, abs_zero, Real.sqrt_zero] at hle
    have h1 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h1, abs_one, Real.sqrt_one, abs_two] at hle
    have hsqrt2 : 2 ≤ Real.sqrt 2 := by linarith
    have hsq : (2 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- There exists a globally convex function on $\mathbb{R}$ vanishing at $0$ that is not
subadditive (witnessed by $x \mapsto x^2$). -/
theorem ConvexOn.exists_zero_not_subadditive :
    ∃ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ ∧ φ 0 = 0 ∧ ¬ Subadditive φ := by
  refine ⟨fun x : ℝ ↦ x ^ 2, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    by norm_num, fun hsub ↦ ?_⟩
  · simp only [smul_eq_mul]
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc
        a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · have h1 := hsub 1 1
    norm_num at h1

/-- On the infinite-dimensional Hilbert sequence space $\ell^2(\mathbb{N}; \mathbb{R})$, there
exists a linear functional $f$ (hence globally convex and sublinear) that is discontinuous, not
upper semicontinuous, and unbounded above on every nonempty open subset. -/
theorem ConvexOn.exists_lp_sublinear_not_continuous_and_not_bddAbove_open :
    ∃ f : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] ℝ,
      ConvexOn ℝ Set.univ f ∧ Subadditive.IsSublinear f ∧ ¬ Continuous f ∧
        ¬ UpperSemicontinuous f ∧
        ∀ G : Set (lp (fun _ : ℕ ↦ ℝ) 2), G.Nonempty → IsOpen G → ¬ BddAbove (f '' G) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hi_eval := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v i) hg
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at hi_eval
    have hterm : ∀ j ∈ s, g j * e j i = if i = j then g j else 0 := fun j _ ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simp [e]
      · simp [e, lp.single_apply, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i g,
      ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hi_eval
    exact hi_eval
  let b := Module.Basis.span hli
  let φ₀ : Submodule.span ℝ (Set.range e) →ₗ[ℝ] ℝ :=
    b.constr ℝ (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2)
  obtain ⟨f, hf_ext⟩ := φ₀.exists_extend
  have hf_e : ∀ n : ℕ, f (e n) = ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    have h1 := DFunLike.congr_fun hf_ext ⟨e n, Submodule.subset_span (mem_range_self n)⟩
    rw [LinearMap.comp_apply, Submodule.coe_subtype] at h1
    have hb : (⟨e n, Submodule.subset_span (mem_range_self n)⟩ :
        Submodule.span ℝ (Set.range e)) = b n := by
      rw [Module.Basis.span_apply]
    rw [h1, hb, Module.Basis.constr_basis]
  have hconv : ConvexOn ℝ Set.univ (f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) := f.convexOn convex_univ
  have hsublin : Subadditive.IsSublinear (f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) :=
    ⟨fun x y ↦ (f.map_add x y).le, fun c x _ ↦ f.map_smul c x⟩
  have hunbdd :
      ∀ G : Set (lp (fun _ : ℕ ↦ ℝ) 2), G.Nonempty → IsOpen G → ¬ BddAbove (f '' G) := by
    rintro G ⟨x₀, hx₀⟩ hG_open ⟨M, hM⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hG_open x₀ hx₀
    obtain ⟨n, hn⟩ := exists_nat_gt ((M - f x₀) / (r / 2))
    have hu_mem : x₀ + (r / 2) • e n ∈ G := by
      refine hr_ball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr_pos)]
      have he_norm : ‖e n‖ = 1 := by
        simpa only [e, norm_one] using
          lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ENNReal) < 2) n (1 : ℝ)
      rw [he_norm, mul_one]
      exact half_lt_self hr_pos
    have hfu_le : f (x₀ + (r / 2) • e n) ≤ M := hM (mem_image_of_mem f hu_mem)
    have hfu_eq : f (x₀ + (r / 2) • e n) = f x₀ + (r / 2) * ((n : ℝ) + 1) ^ 2 := by
      rw [f.map_add, f.map_smul, smul_eq_mul, hf_e]
    have hhalf : 0 < r / 2 := half_pos hr_pos
    have hn_sq : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hmul_gt : M - f x₀ < (r / 2) * ((n : ℝ) + 1) ^ 2 := by
      have hdiv : (M - f x₀) / (r / 2) < ((n : ℝ) + 1) ^ 2 := hn.trans hn_sq
      calc
        M - f x₀ = (r / 2) * ((M - f x₀) / (r / 2)) := by field_simp [hhalf.ne']
        _ < (r / 2) * ((n : ℝ) + 1) ^ 2 := mul_lt_mul_of_pos_left hdiv hhalf
    linarith
  have hnot_usc : ¬ UpperSemicontinuous (f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) := by
    intro husc
    obtain ⟨G, hG_ne, _, hG_open, hG_bdd⟩ := (hconv.continuous_tfae_of_tvs.out 2 3).mp husc
    exact hunbdd G hG_ne hG_open hG_bdd
  have hnot_cont : ¬ Continuous (f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) :=
    fun hc ↦ hnot_usc hc.upperSemicontinuous
  exact ⟨f, hconv, hsublin, hnot_cont, hnot_usc, hunbdd⟩

end SharpnessWitnesses
