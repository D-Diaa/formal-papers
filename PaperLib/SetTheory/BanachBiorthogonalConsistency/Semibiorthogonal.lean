module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Compactum
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Topology.Compactification.OnePoint.Basic

import PaperLib.Topology.Connected.Lindenstrauss
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.UrysohnsLemma

/-!
# Scattered Spaces, Semibiorthogonal Systems, and Kunen Compacta

This module develops the topological, functional-analytic, and cardinal-invariant (in Lean with
standard axioms)
infrastructure bridging scattered compacta, semibiorthogonal and almost-biorthogonal systems, and
Kunen compacta:

1. **Scattered topological spaces**: we define `TopologicalSpace.IsScatteredSpace` (every nonempty
   subset has an isolated point in its subspace topology), prove stability under discrete
   topologies, topological embeddings, homeomorphisms, and one-point compactifications of discrete
   spaces, show that nonempty spaces without isolated points are non-scattered, and exhibit
   concrete positive (`Fin 2`, `OnePoint ℕ`) and negative (`[0, 1]`) witnesses.
2. **Semibiorthogonal and almost-biorthogonal systems**: we define
   `NormedSpace.IsSemibiorthogonal` (half-biorthogonal real systems with $f_i(x_j) \ge 0$ for
   $i < j$) and `NormedSpace.IsAlmostBiorthogonal` ($f_i(x_i) = 1$ and $\|f_i(x_j)\| < \varepsilon$
   for $i \ne j$), prove that linearly ordered half-biorthogonal and semibiorthogonal systems as
   well as $\varepsilon$-almost-biorthogonal systems with $\varepsilon < 1$ are countable in every
   separable normed space, and provide concrete separation witnesses on $\mathbb{R}^2$.
3. **Cardinal-invariant bridges**: we connect `SeparableSpace`, `IsHereditarilySeparable`,
   `SecondCountableTopology`, and `MetrizableSpace` to `topologicalDensity`, `hereditaryDensity`,
   and `topologicalWeight`, specialize the Stone–Weierstrass equality $d(C(K, \mathbb{R})) = w(K)$,
   and prove $d(C(K, \mathbb{R})^*) = \#K$ for every infinite compact Hausdorff space $K$ whose
   Dirac functionals have norm-dense real linear span.
4. **Kunen compactum predicate and structural consequences (under standard Lean axioms)**: we
   define `ContinuousMap.IsKunenCompactum` and derive its consequences under standard Lean axioms
   ($d(C(K, \mathbb{R})) =
   d(C(K, \mathbb{R})^*) = \aleph_1$, nonseparability of $C(K, \mathbb{R})$, non-metrizability of
   $K$, $hd(K^n) \le \aleph_0$, countability of every continuous biorthogonal system in
   $C(K, \mathbb{R})$, and existence of an $\omega_1$-indexed semibiorthogonal Dirac system) along
   with negative witnesses on second-countable spaces, $[0, 1]$, and `Fin 2`.
5. **Base-case and sharpness witnesses for $d(C(K, \mathbb{R})) > \aleph_1$**: on the one-point
   compactification $K = \mathrm{OnePoint}(\omega_2)$ of the discrete space $\omega_2$ we prove
   $\aleph_1 < d(C(K, \mathbb{R}))$ and construct an explicit $\omega_1$-indexed semibiorthogonal
   Dirac system in ZFC, contrasted with $d(C([0, 1], \mathbb{R})) \le \aleph_0$ and the absence of
   any $\omega_1$-indexed semibiorthogonal system in $C([0, 1], \mathbb{R})$.

## Main declarations

- `TopologicalSpace.IsScatteredSpace`, `TopologicalSpace.IsScatteredSpace.of_discreteTopology`,
  `Topology.IsEmbedding.isScatteredSpace`, `Homeomorph.isScatteredSpace_iff`,
  `TopologicalSpace.isScatteredSpace_onePoint_of_discreteTopology`,
  `TopologicalSpace.not_isScatteredSpace_of_perfect_nonempty`,
  `TopologicalSpace.not_isScatteredSpace_unitInterval`
- `NormedSpace.IsSemibiorthogonal`, `NormedSpace.IsBiorthogonal.isSemibiorthogonal`,
  `NormedSpace.IsSemibiorthogonal.comp_strictMono`,
  `NormedSpace.IsHalfBiorthogonal.countable_of_separableSpace`,
  `NormedSpace.IsSemibiorthogonal.countable_of_separableSpace`
- `NormedSpace.IsAlmostBiorthogonal`, `NormedSpace.IsBiorthogonal.isAlmostBiorthogonal`,
  `NormedSpace.IsAlmostBiorthogonal.countable_of_separableSpace`
- `TopologicalSpace.separableSpace_iff_topologicalDensity_le_aleph0`,
  `TopologicalSpace.aleph_one_le_topologicalDensity_iff_not_separableSpace`,
  `TopologicalSpace.isHereditarilySeparable_iff_hereditaryDensity_le_aleph0`,
  `TopologicalSpace.not_secondCountableTopology_of_aleph0_lt_topologicalWeight`,
  `TopologicalSpace.not_metrizableSpace_of_compact_aleph0_lt_topologicalWeight`,
  `ContinuousMap.topologicalDensity_strongDual_eq_mk_of_diracSpan_dense`
- `ContinuousMap.IsKunenCompactum`,
  `ContinuousMap.IsKunenCompactum.topologicalDensity_continuousMap`,
  `ContinuousMap.IsKunenCompactum.topologicalDensity_strongDual`,
  `ContinuousMap.IsKunenCompactum.not_separableSpace_continuousMap`,
  `ContinuousMap.IsKunenCompactum.not_metrizableSpace`,
  `ContinuousMap.IsKunenCompactum.hereditaryDensity_pi_le_aleph0`,
  `ContinuousMap.IsKunenCompactum.countable_of_isBiorthogonal`,
  `ContinuousMap.IsKunenCompactum.exists_omega_one_isSemibiorthogonal`,
  `ContinuousMap.not_isKunenCompactum_of_secondCountable`
- `ContinuousMap.aleph_one_lt_topologicalDensity_onePoint_omega_two`,
  `ContinuousMap.exists_omega_one_isSemibiorthogonal_onePoint_omega_two`,
  `ContinuousMap.topologicalDensity_continuousMap_unitInterval_le_aleph0`,
  `ContinuousMap.not_exists_omega_one_isSemibiorthogonal_unitInterval`
-/

@[expose] public section

open Cardinal Filter Set Topology

universe u v

/-! ### Scattered topological spaces -/

namespace TopologicalSpace

section Scattered

/-- A topological space `X` is **scattered** if every nonempty subset `s : Set X` contains a point
that is isolated in the subspace topology on `s`. -/
def IsScatteredSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x}

/-- Definitional unfolding of `TopologicalSpace.IsScatteredSpace`. -/
theorem isScatteredSpace_def (X : Type*) [TopologicalSpace X] :
    IsScatteredSpace X =
      ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x} := rfl

/-- Characterization of `TopologicalSpace.IsScatteredSpace`. -/
@[simp, grind =]
theorem isScatteredSpace_iff {X : Type*} [TopologicalSpace X] :
    IsScatteredSpace X ↔
      ∀ s : Set X, s.Nonempty → ∃ x ∈ s, ∃ U : Set X, IsOpen U ∧ U ∩ s = {x} := Iff.rfl

/-- Every discrete topological space is scattered. -/
theorem IsScatteredSpace.of_discreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : IsScatteredSpace X := by
  intro s ⟨x, hxs⟩
  refine ⟨x, hxs, {x}, isOpen_discrete {x}, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
  rintro rfl
  exact hxs

end Scattered

end TopologicalSpace

/-- Scatteredness pulls back along any topological embedding `f : X → Y`. -/
theorem Topology.IsEmbedding.isScatteredSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Topology.IsEmbedding f)
    (hY : TopologicalSpace.IsScatteredSpace Y) : TopologicalSpace.IsScatteredSpace X := by
  intro s hs
  obtain ⟨y, hy, V, hV_open, hV_inter⟩ := hY (f '' s) (hs.image f)
  obtain ⟨x, hxs, rfl⟩ := hy
  refine ⟨x, hxs, f ⁻¹' V, hV_open.preimage hf.continuous, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun ⟨hzV, hzs⟩ ↦ ?_, fun hzx ↦ ?_⟩
  · have hfz : f z ∈ V ∩ f '' s := ⟨hzV, z, hzs, rfl⟩
    rw [hV_inter, Set.mem_singleton_iff] at hfz
    exact hf.injective hfz
  · rw [hzx]
    exact ⟨(hV_inter.symm ▸ Set.mem_singleton (f x)).1, hxs⟩

/-- Scatteredness is invariant under homeomorphisms. -/
theorem Homeomorph.isScatteredSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.IsScatteredSpace X ↔ TopologicalSpace.IsScatteredSpace Y :=
  ⟨fun h ↦ e.symm.isEmbedding.isScatteredSpace h, fun h ↦ e.isEmbedding.isScatteredSpace h⟩

namespace TopologicalSpace

/-- The one-point compactification `OnePoint α` of any discrete space `α` is scattered. -/
theorem isScatteredSpace_onePoint_of_discreteTopology {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] : IsScatteredSpace (OnePoint α) := by
  intro s hs
  by_cases hfin : ∃ a : α, (a : OnePoint α) ∈ s
  · obtain ⟨a, has⟩ := hfin
    have hopen : IsOpen ({(a : OnePoint α)} : Set (OnePoint α)) := by
      rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
      exact isOpen_discrete _
    refine ⟨(a : OnePoint α), has, {(a : OnePoint α)}, hopen, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    exact has
  · push Not at hfin
    have hs_eq : s = {(OnePoint.infty : OnePoint α)} := by
      ext y
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hys ↦ ?_, fun hy ↦ ?_⟩
      · cases y with
        | infty => rfl
        | coe a => exact absurd hys (hfin a)
      · obtain ⟨z, hzs⟩ := hs
        cases z with
        | infty => exact hy ▸ hzs
        | coe a => exact absurd hzs (hfin a)
    exact ⟨OnePoint.infty, hs_eq.symm ▸ Set.mem_singleton _, Set.univ, isOpen_univ,
      by rw [Set.univ_inter, hs_eq]⟩

/-- A nonempty topological space with no isolated points is not scattered. -/
theorem not_isScatteredSpace_of_perfect_nonempty {X : Type*} [TopologicalSpace X] [Nonempty X]
    (h : ∀ x : X, ¬ IsOpen ({x} : Set X)) : ¬ IsScatteredSpace X := by
  intro hS
  obtain ⟨x, -, U, hU_open, hU_eq⟩ := hS Set.univ Set.univ_nonempty
  rw [Set.inter_univ] at hU_eq
  exact h x (hU_eq ▸ hU_open)

/-- Positive `[Nontrivial]` witness: the finite discrete space `Fin 2` is scattered. -/
theorem isScatteredSpace_fin_two : IsScatteredSpace (Fin 2) :=
  IsScatteredSpace.of_discreteTopology (Fin 2)

/-- Positive `[Nontrivial]` infinite witness: the one-point compactification `OnePoint ℕ` of the
discrete space `ℕ` is scattered. -/
theorem isScatteredSpace_onePoint_discrete : IsScatteredSpace (OnePoint ℕ) :=
  isScatteredSpace_onePoint_of_discreteTopology

/-- Negative sharpness witness: the closed unit interval `[0, 1] ⊆ ℝ` has no isolated points and
is therefore not scattered. -/
theorem not_isScatteredSpace_unitInterval : ¬ IsScatteredSpace (Set.Icc (0 : ℝ) 1) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  refine not_isScatteredSpace_of_perfect_nonempty fun x hopen ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x (Set.mem_singleton x)
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hstep : ∀ y : Set.Icc (0 : ℝ) 1, |y.1 - x.1| = δ → False := fun y hy ↦ by
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hy]; exact hδ_lt
    have hy_eq : y = x := Set.mem_singleton_iff.mp (hball hy_ball)
    subst hy_eq
    simp at hy
    linarith
  by_cases hx : x.1 ≤ 1 / 2
  · exact hstep ⟨x.1 + δ, by linarith [x.2.1], by linarith⟩
      (by rw [add_sub_cancel_left, abs_of_pos hδ_pos])
  · push Not at hx
    exact hstep ⟨x.1 - δ, by linarith, by linarith [x.2.2]⟩
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos])

end TopologicalSpace

/-! ### Semibiorthogonal and almost-biorthogonal systems -/

namespace NormedSpace

private lemma countable_of_norm_layered_sep {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    {x : ι → E} {f : ι → StrongDual 𝕜 E} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ i j : ι, i ≠ j → c ≤ ‖f i‖ * ‖x i - x j‖ ∨ c ≤ ‖f j‖ * ‖x i - x j‖) :
    Countable ι := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hD_cnt.to_subtype
  let B : ℕ → Set ι := fun n ↦ {i : ι | ‖f i‖ ≤ (n + 1 : ℝ)}
  have hcover : (⋃ n : ℕ, B n) = Set.univ := by
    ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖f i‖
    exact ⟨n, hn.trans (by linarith)⟩
  have hB_cnt : ∀ n : ℕ, (B n).Countable := fun n ↦ by
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    let δ : ℝ := c / (n + 1 : ℝ)
    have hδ : 0 < δ := div_pos hc hpos
    have hpick : ∀ i : B n, ∃ d : D, dist d.1 (x i.1) < δ / 2 := fun i ↦ by
      obtain ⟨d, hd_ball, hdD⟩ :=
        hD_dense.inter_open_nonempty (Metric.ball (x i.1) (δ / 2)) Metric.isOpen_ball
          ⟨x i.1, Metric.mem_ball_self (half_pos hδ)⟩
      exact ⟨⟨d, hdD⟩, Metric.mem_ball.mp hd_ball⟩
    choose φ hφ using hpick
    have hinj : Function.Injective φ := fun i j hij ↦ by
      by_contra hne
      have hdist : δ ≤ dist (x i.1) (x j.1) := by
        rw [dist_eq_norm, div_le_iff₀' hpos]
        rcases hsep i.1 j.1 (Subtype.coe_ne_coe.mpr hne) with h1 | h2
        · exact h1.trans (mul_le_mul_of_nonneg_right i.2 (norm_nonneg _))
        · exact h2.trans (mul_le_mul_of_nonneg_right j.2 (norm_nonneg _))
      have htri := dist_triangle (x i.1) (φ i).1 (x j.1)
      have h1 : dist (x i.1) (φ i).1 < δ / 2 := dist_comm (φ i).1 (x i.1) ▸ hφ i
      have h2 : dist (φ i).1 (x j.1) < δ / 2 := hij ▸ hφ j
      linarith
    have : Countable (B n) := hinj.countable
    exact Set.countable_coe_iff.mp inferInstance
  exact Set.countable_univ_iff.mp (hcover ▸ Set.countable_iUnion hB_cnt)

section Semibiorthogonal

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LT ι]

/-- An indexed pair `(x, f)` in `E × StrongDual ℝ E` over a type equipped with `<` is
**semibiorthogonal** if it is half-biorthogonal (`f i (x i) = 1` and `f i (x j) = 0` for `j < i`)
and satisfies `0 ≤ f i (x j)` whenever `i < j`. -/
def IsSemibiorthogonal (x : ι → E) (f : ι → StrongDual ℝ E) : Prop :=
  IsHalfBiorthogonal x f ∧ ∀ i j : ι, i < j → 0 ≤ f i (x j)

/-- Definitional unfolding of `NormedSpace.IsSemibiorthogonal`. -/
theorem isSemibiorthogonal_def (x : ι → E) (f : ι → StrongDual ℝ E) :
    IsSemibiorthogonal x f = (IsHalfBiorthogonal x f ∧ ∀ i j : ι, i < j → 0 ≤ f i (x j)) := rfl

/-- Characterization of `NormedSpace.IsSemibiorthogonal`. -/
@[simp, grind =]
theorem isSemibiorthogonal_iff {x : ι → E} {f : ι → StrongDual ℝ E} :
    IsSemibiorthogonal x f ↔ IsHalfBiorthogonal x f ∧ ∀ i j : ι, i < j → 0 ≤ f i (x j) := Iff.rfl

/-- Underlying half-biorthogonality of a semibiorthogonal system. -/
theorem IsSemibiorthogonal.isHalfBiorthogonal {x : ι → E} {f : ι → StrongDual ℝ E}
    (h : IsSemibiorthogonal x f) : IsHalfBiorthogonal x f := h.1

end Semibiorthogonal

/-- Pulling back a semibiorthogonal system along a strictly monotone map preserves
semibiorthogonality. -/
theorem IsSemibiorthogonal.comp_strictMono {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder ι] [Preorder κ] {x : ι → E} {f : ι → StrongDual ℝ E} (h : IsSemibiorthogonal x f)
    {g : κ → ι} (hg : StrictMono g) : IsSemibiorthogonal (x ∘ g) (f ∘ g) :=
  ⟨isHalfBiorthogonal_iff.mpr
    ⟨fun k ↦ (isHalfBiorthogonal_iff.mp h.1).1 (g k),
      fun _ _ hji ↦ (isHalfBiorthogonal_iff.mp h.1).2 _ _ (hg hji)⟩,
    fun _ _ hij ↦ h.2 _ _ (hg hij)⟩

/-- Every continuous real biorthogonal system over a preordered index type is semibiorthogonal. -/
theorem IsBiorthogonal.isSemibiorthogonal {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder ι] {x : ι → E} {f : ι → StrongDual ℝ E} (h : IsBiorthogonal x f) :
    IsSemibiorthogonal x f :=
  ⟨h.isHalfBiorthogonal, fun _ _ hij ↦ by rw [h.apply_ne hij.ne]⟩

/-- In any separable normed space over an `RCLike` field, every linearly ordered continuous
half-biorthogonal system has a countable index type. -/
theorem IsHalfBiorthogonal.countable_of_separableSpace {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LinearOrder ι] [TopologicalSpace.SeparableSpace E]
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsHalfBiorthogonal x f) : Countable ι :=
  countable_of_norm_layered_sep (x := x) (f := f) zero_lt_one fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inr (norm_sub_rev (x j) (x i) ▸ h.one_le_norm_mul_norm_sub_of_lt hlt)
    · exact Or.inl (h.one_le_norm_mul_norm_sub_of_lt hgt)

/-- In any separable real normed space, every linearly ordered continuous semibiorthogonal system
has a countable index type. -/
theorem IsSemibiorthogonal.countable_of_separableSpace {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LinearOrder ι] [TopologicalSpace.SeparableSpace E] {x : ι → E}
    {f : ι → StrongDual ℝ E} (h : IsSemibiorthogonal x f) : Countable ι :=
  h.isHalfBiorthogonal.countable_of_separableSpace

section AlmostBiorthogonal

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An indexed pair `(x, f)` in `E × StrongDual 𝕜 E` is **`ε`-almost-biorthogonal** if
`f i (x i) = 1` for every `i` and `‖f i (x j)‖ < ε` whenever `i ≠ j`. -/
def IsAlmostBiorthogonal (ε : ℝ) (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → ‖f i (x j)‖ < ε

/-- Definitional unfolding of `NormedSpace.IsAlmostBiorthogonal`. -/
theorem isAlmostBiorthogonal_def (ε : ℝ) (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsAlmostBiorthogonal ε x f = ((∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → ‖f i (x j)‖ < ε) := rfl

/-- Characterization of `NormedSpace.IsAlmostBiorthogonal`. -/
@[simp, grind =]
theorem isAlmostBiorthogonal_iff {ε : ℝ} {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsAlmostBiorthogonal ε x f ↔ (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → ‖f i (x j)‖ < ε := Iff.rfl

/-- Every continuous biorthogonal system is `ε`-almost-biorthogonal for every `0 < ε`. -/
theorem IsBiorthogonal.isAlmostBiorthogonal {ε : ℝ} (hε : 0 < ε) {x : ι → E}
    {f : ι → StrongDual 𝕜 E} (h : IsBiorthogonal x f) : IsAlmostBiorthogonal ε x f :=
  ⟨h.apply_same, fun _ _ hij ↦ by rw [h.apply_ne hij, norm_zero]; exact hε⟩

/-- In any separable normed space over an `RCLike` field, every `ε`-almost-biorthogonal system
with `ε < 1` has a countable index type. -/
theorem IsAlmostBiorthogonal.countable_of_separableSpace [TopologicalSpace.SeparableSpace E]
    {ε : ℝ} (hε : ε < 1) {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsAlmostBiorthogonal ε x f) : Countable ι :=
  countable_of_norm_layered_sep (x := x) (f := f) (sub_pos.mpr hε) fun i j hne ↦ by
    refine Or.inl <| le_trans ?_ ((f i).le_opNorm (x i - x j))
    rw [map_sub, h.1 i]
    have htri : ‖(1 : 𝕜)‖ - ‖f i (x j)‖ ≤ ‖(1 : 𝕜) - f i (x j)‖ := norm_sub_norm_le _ _
    rw [norm_one] at htri
    linarith [h.2 i j hne]

end AlmostBiorthogonal

section EuclideanWitnesses

private lemma inner_single_fin_two (i j : Fin 2) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if i = j then 1 else 0 := by
  have horth := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  have h : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ j) = if i = j then 1 else 0 := by
    split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq, horth.1 i, one_pow]
    · exact horth.2 hij
  simpa only [EuclideanSpace.basisFun_apply] using h

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: there exists a semibiorthogonal system that is
not biorthogonal. -/
theorem exists_isSemibiorthogonal_not_isBiorthogonal_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsSemibiorthogonal x f ∧ ¬ IsBiorthogonal x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then b 0 else b 0 + b 1
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ innerSL ℝ (b i)
  refine ⟨x, f, ⟨isHalfBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩, fun i j hij ↦ ?_⟩,
    fun hbi ↦ ?_⟩
  · fin_cases i <;> simp [x, f, b, inner_add_right, inner_single_fin_two]
  · fin_cases i <;> fin_cases j <;> simp_all [x, f, b, inner_single_fin_two]
  · fin_cases i <;> fin_cases j <;> simp_all [x, f, b, inner_add_right, inner_single_fin_two]
  · have h01 : f 0 (x 1) = 0 := hbi.apply_ne (by decide : (0 : Fin 2) ≠ 1)
    simp [x, f, b, inner_add_right, inner_single_fin_two] at h01

/-- Separation witness on `EuclideanSpace ℝ (Fin 2)`: there exists a half-biorthogonal system that
fails semibiorthogonality. -/
theorem exists_isHalfBiorthogonal_not_isSemibiorthogonal_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsHalfBiorthogonal x f ∧ ¬ IsSemibiorthogonal x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then b 0 else -b 0 + b 1
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ innerSL ℝ (b i)
  refine ⟨x, f, isHalfBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩, fun hsemi ↦ ?_⟩
  · fin_cases i <;> simp [x, f, b, inner_add_right, inner_single_fin_two]
  · fin_cases i <;> fin_cases j <;> simp_all [x, f, b, inner_single_fin_two]
  · have h01 : 0 ≤ f 0 (x 1) := hsemi.2 0 1 (by decide : (0 : Fin 2) < 1)
    simp [x, f, b, inner_add_right, inner_single_fin_two] at h01
    norm_num at h01

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: there exists a `(1 / 2)`-almost-biorthogonal
system that is not biorthogonal. -/
theorem exists_isAlmostBiorthogonal_not_isBiorthogonal_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsAlmostBiorthogonal (1 / 2) x f ∧ ¬ IsBiorthogonal x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then b 0 else (1 / 4 : ℝ) • b 0 + b 1
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ innerSL ℝ (b i)
  refine ⟨x, f, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, fun hbi ↦ ?_⟩
  · fin_cases i <;> simp [x, f, b, inner_add_right, inner_smul_right, inner_single_fin_two]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, one_ne_zero, ↓reduceIte,
        innerSL_apply_apply, inner_add_right, inner_smul_right, Real.norm_eq_abs, x, f, b,
        EuclideanSpace.basisFun_apply, inner_single_fin_two]
      norm_num
    · simp [x, f, b, inner_single_fin_two]
    · exact absurd rfl hij
  · have h01 : f 0 (x 1) = 0 := hbi.apply_ne (by decide : (0 : Fin 2) ≠ 1)
    simp [x, f, b, inner_add_right, inner_smul_right, inner_single_fin_two] at h01

/-- Sharpness witness for `ε < 1` in `IsAlmostBiorthogonal.countable_of_separableSpace`: at
`ε = 2`, the separable space `EuclideanSpace ℝ (Fin 2)` admits an uncountable `ℝ`-indexed
`2`-almost-biorthogonal system. -/
theorem exists_uncountable_isAlmostBiorthogonal_two_euclideanSpace_fin_two :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 2))
      (f : ℝ → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      ¬ Countable ℝ ∧ IsAlmostBiorthogonal 2 x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨fun _ ↦ b 0, fun _ ↦ innerSL ℝ (b 0),
    fun hcnt ↦ Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcnt),
    fun _ ↦ by simp [b], fun _ _ _ ↦ by simp [b]⟩

end EuclideanWitnesses

end NormedSpace

/-! ### Cardinal-invariant bridges -/

namespace TopologicalSpace

section CardinalBridges

variable {X : Type u} [TopologicalSpace X]

/-- A topological space `X` is separable if and only if its topological density satisfies
`topologicalDensity X ≤ ℵ₀`. -/
theorem separableSpace_iff_topologicalDensity_le_aleph0 :
    SeparableSpace X ↔ topologicalDensity X ≤ Cardinal.aleph0 := by
  refine ⟨fun hsep ↦ ?_, fun hd ↦ ?_⟩
  · have : SeparableSpace X := hsep
    obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense X
    exact (topologicalDensity_le_card_of_dense hD_dense).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hD_cnt)
  · obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity X
    exact ⟨⟨D, Cardinal.le_aleph0_iff_set_countable.mp (hD_card.trans_le hd), hD_dense⟩⟩

/-- A topological space `X` has density at least `ℵ₁` if and only if `X` is nonseparable. -/
theorem aleph_one_le_topologicalDensity_iff_not_separableSpace :
    Cardinal.aleph 1 ≤ topologicalDensity X ↔ ¬ SeparableSpace X := by
  rw [Cardinal.aleph_one_le_iff, ← not_le, separableSpace_iff_topologicalDensity_le_aleph0]

/-- A topological space `X` is hereditarily separable if and only if its hereditary density is at
most `ℵ₀`. -/
theorem isHereditarilySeparable_iff_hereditaryDensity_le_aleph0 :
    IsHereditarilySeparable X ↔ hereditaryDensity X ≤ Cardinal.aleph0 := by
  rw [isHereditarilySeparable_iff, hereditaryDensity_def,
    csSup_le_iff (bddAbove_hereditaryDensity_range X) (Set.range_nonempty _)]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    separableSpace_iff_topologicalDensity_le_aleph0]

/-- Any topological space with weight strictly greater than `ℵ₀` is not second-countable. -/
theorem not_secondCountableTopology_of_aleph0_lt_topologicalWeight
    (h : Cardinal.aleph0 < topologicalWeight X) : ¬ SecondCountableTopology X := by
  intro hsc
  have : SecondCountableTopology X := hsc
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := exists_countable_basis X
  have hle : topologicalWeight X ≤ Cardinal.aleph0 :=
    (topologicalWeight_le_card_of_isTopologicalBasis hB_basis).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt)
  exact not_le_of_gt h hle

/-- Any compact topological space with weight strictly greater than `ℵ₀` is not metrizable. -/
theorem not_metrizableSpace_of_compact_aleph0_lt_topologicalWeight [CompactSpace X]
    (h : Cardinal.aleph0 < topologicalWeight X) : ¬ MetrizableSpace X := by
  intro hmet
  have : MetrizableSpace X := hmet
  exact not_secondCountableTopology_of_aleph0_lt_topologicalWeight h inferInstance

end CardinalBridges

end TopologicalSpace

namespace ContinuousMap

section DensityBridges

/-- For every infinite compact Hausdorff space `K` whose Dirac evaluations have norm-dense real
linear span in `StrongDual ℝ C(K, ℝ)`, the topological density of `StrongDual ℝ C(K, ℝ)` equals
the cardinality `#K`. -/
theorem topologicalDensity_strongDual_eq_mk_of_diracSpan_dense {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K]
    (hspan : (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure = ⊤) :
    TopologicalSpace.topologicalDensity (StrongDual ℝ C(K, ℝ)) = #K := by
  let δ : K → StrongDual ℝ C(K, ℝ) := ContinuousMap.evalCLM ℝ
  have hδ_le : ∀ x : K, ‖δ x‖ ≤ 1 := fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]; exact f.norm_coe_le_norm x
  refine le_antisymm ?_ ?_
  · let Φ : List (ℚ × K) → StrongDual ℝ C(K, ℝ) := fun L ↦ (L.map fun p ↦ (p.1 : ℝ) • δ p.2).sum
    have hΦ_dense : Dense (Set.range Φ) := by
      rw [Metric.dense_iff]
      intro ψ ε hε
      have hmem_cl : ψ ∈ closure (Submodule.span ℝ (Set.range δ) : Set (StrongDual ℝ C(K, ℝ))) := by
        rw [← Submodule.topologicalClosure_coe, hspan]; trivial
      obtain ⟨g, hg_span, hg_dist⟩ := Metric.mem_closure_iff.mp hmem_cl (ε / 2) (half_pos hε)
      rw [dist_eq_norm] at hg_dist
      obtain ⟨n, c, w, hw_sum⟩ := Submodule.mem_span_set'.mp hg_span
      choose k hk using fun m : Fin n ↦ (w m).2
      have hη_pos : 0 < ε / (2 * (n + 1 : ℝ)) := by positivity
      have hrat : ∀ m : Fin n, ∃ qm : ℚ, |c m - (qm : ℝ)| < ε / (2 * (n + 1 : ℝ)) := fun m ↦ by
        obtain ⟨qm, hqm₁, hqm₂⟩ :=
          exists_rat_btwn (show c m - ε / (2 * (n + 1 : ℝ)) < c m by linarith)
        exact ⟨qm, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq using hrat
      let L : List (ℚ × K) := List.ofFn fun m : Fin n ↦ (q m, k m)
      have hΦL : Φ L = ∑ m : Fin n, (q m : ℝ) • δ (k m) := by
        simp [Φ, L, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
      have hg_sub : g - Φ L = ∑ m : Fin n, (c m - (q m : ℝ)) • δ (k m) := by
        have hg_eq : g = ∑ m : Fin n, c m • δ (k m) :=
          hw_sum.symm.trans (Finset.sum_congr rfl fun m _ ↦ by rw [hk m])
        rw [hg_eq, hΦL, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [sub_smul]
      have hsum_le : ‖g - Φ L‖ < ε / 2 := calc
        ‖g - Φ L‖ = ‖∑ m : Fin n, (c m - (q m : ℝ)) • δ (k m)‖ := by rw [hg_sub]
        _ ≤ ∑ m : Fin n, ‖(c m - (q m : ℝ)) • δ (k m)‖ := norm_sum_le _ _
        _ = ∑ m : Fin n, |c m - (q m : ℝ)| * ‖δ (k m)‖ :=
          Finset.sum_congr rfl fun m _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _m : Fin n, (ε / (2 * (n + 1 : ℝ))) := Finset.sum_le_sum fun m _ ↦ by
          simpa only [mul_one] using
            mul_le_mul (hq m).le (hδ_le (k m)) (norm_nonneg _) hη_pos.le
        _ = (n : ℝ) * (ε / (2 * (n + 1 : ℝ))) := by simp
        _ < ε / 2 := by
          have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith
      refine ⟨Φ L, ?_, Set.mem_range_self L⟩
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      calc
        ‖ψ - Φ L‖ = ‖(ψ - g) + (g - Φ L)‖ := by abel_nf
        _ ≤ ‖ψ - g‖ + ‖g - Φ L‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hg_dist hsum_le
        _ = ε := add_halves ε
    have hinfK : Cardinal.aleph0 ≤ #K := Cardinal.aleph0_le_mk K
    have hQ : Cardinal.lift.{u} #ℚ ≤ Cardinal.aleph0 :=
      Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0
    have hprod : #(ℚ × K) ≤ #K := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero]
      exact (mul_le_mul' hQ le_rfl).trans (Cardinal.aleph0_mul_eq hinfK).le
    exact (TopologicalSpace.topologicalDensity_le_card_of_dense hΦ_dense).trans
      (Cardinal.mk_range_le.trans ((Cardinal.mk_list_le_max (ℚ × K)).trans (max_le hinfK hprod)))
  · obtain ⟨D, hD_dense, hD_card⟩ :=
      TopologicalSpace.exists_dense_card_eq_topologicalDensity (StrongDual ℝ C(K, ℝ))
    rw [← hD_card]
    have hsep : ∀ x y : K, x ≠ y → 1 ≤ dist (δ x) (δ y) := fun x y hxy ↦ by
      obtain ⟨f, hfx, hfy, hfIcc⟩ := exists_continuous_zero_one_of_isClosed
        (isClosed_singleton : IsClosed ({x} : Set K))
        (isClosed_singleton : IsClosed ({y} : Set K)) (Set.disjoint_singleton.mpr hxy)
      have hfnorm : ‖f‖ ≤ 1 := (f.norm_le zero_le_one).mpr fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfIcc z).1]; exact (hfIcc z).2
      rw [dist_eq_norm]
      calc
        (1 : ℝ) = |(0 : ℝ) - 1| := by norm_num
        _ = ‖(δ x - δ y) f‖ := by
          rw [Real.norm_eq_abs, _root_.sub_apply]
          simp [δ, hfx (Set.mem_singleton x), hfy (Set.mem_singleton y)]
        _ ≤ ‖δ x - δ y‖ * ‖f‖ := (δ x - δ y).le_opNorm f
        _ ≤ ‖δ x - δ y‖ * 1 := mul_le_mul_of_nonneg_left hfnorm (norm_nonneg _)
        _ = ‖δ x - δ y‖ := mul_one _
    have hpick : ∀ x : K, ∃ d : D, dist d.1 (δ x) < 1 / 2 := fun x ↦ by
      obtain ⟨d, hd_ball, hdD⟩ :=
        hD_dense.inter_open_nonempty (Metric.ball (δ x) (1 / 2)) Metric.isOpen_ball
          ⟨δ x, Metric.mem_ball_self (by norm_num)⟩
      exact ⟨⟨d, hdD⟩, Metric.mem_ball.mp hd_ball⟩
    choose φ hφ using hpick
    refine Cardinal.mk_le_of_injective (f := φ) fun x y hxy ↦ ?_
    by_contra hne
    have h1 := hsep x y hne
    have h2 := dist_triangle (δ x) (φ x).1 (δ y)
    have h3 : dist (δ x) (φ x).1 < 1 / 2 := dist_comm (φ x).1 (δ x) ▸ hφ x
    have h4 : dist (φ x).1 (δ y) < 1 / 2 := hxy ▸ hφ y
    linarith

end DensityBridges

/-! ### Kunen compactum predicate and structural consequences (under standard Lean axioms) -/

section KunenCompactum

/-- A **Kunen compactum** is a compact Hausdorff scattered space `K` of weight and cardinality
`ℵ₁` whose Dirac evaluations have norm-dense real linear span in `StrongDual ℝ C(K, ℝ)`, all of
whose finite powers `Fin n → K` are hereditarily separable, and whose function space `C(K, ℝ)`
admits an `ω₁`-indexed semibiorthogonal system with Dirac functionals. -/
def IsKunenCompactum (K : Type u) [TopologicalSpace K] : Prop :=
  ∃ (_ : CompactSpace K),
    T2Space K ∧ TopologicalSpace.IsScatteredSpace K ∧
    TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 ∧
    #K = Cardinal.aleph 1 ∧
    (Submodule.span ℝ
      (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure = ⊤ ∧
    (∀ n : ℕ, TopologicalSpace.IsHereditarilySeparable (Fin n → K)) ∧
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
      NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α))

/-- Definitional unfolding of `ContinuousMap.IsKunenCompactum`. -/
theorem isKunenCompactum_def (K : Type u) [TopologicalSpace K] :
    IsKunenCompactum K =
      (∃ (_ : CompactSpace K),
        T2Space K ∧ TopologicalSpace.IsScatteredSpace K ∧
        TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 ∧ #K = Cardinal.aleph 1 ∧
        (Submodule.span ℝ
          (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure =
            ⊤ ∧ (∀ n : ℕ, TopologicalSpace.IsHereditarilySeparable (Fin n → K)) ∧
        ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
          (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
          NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α))) := rfl

/-- Characterization of `ContinuousMap.IsKunenCompactum`. -/
@[simp, grind =]
theorem isKunenCompactum_iff {K : Type u} [TopologicalSpace K] :
    IsKunenCompactum K ↔
      ∃ (_ : CompactSpace K),
        T2Space K ∧ TopologicalSpace.IsScatteredSpace K ∧
        TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 ∧ #K = Cardinal.aleph 1 ∧
        (Submodule.span ℝ
          (Set.range (ContinuousMap.evalCLM ℝ : K → StrongDual ℝ C(K, ℝ)))).topologicalClosure =
            ⊤ ∧ (∀ n : ℕ, TopologicalSpace.IsHereditarilySeparable (Fin n → K)) ∧
        ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
          (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
          NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) := Iff.rfl

section KunenCompactumProjections

variable {K : Type u} [TopologicalSpace K]

/-- Every Kunen compactum is compact. -/
theorem IsKunenCompactum.compactSpace (hK : IsKunenCompactum K) : CompactSpace K := hK.1

/-- Every Kunen compactum is Hausdorff. -/
theorem IsKunenCompactum.t2Space (hK : IsKunenCompactum K) : T2Space K :=
  let ⟨_, h⟩ := hK; h.1

/-- Every Kunen compactum is scattered. -/
theorem IsKunenCompactum.isScatteredSpace (hK : IsKunenCompactum K) :
    TopologicalSpace.IsScatteredSpace K :=
  let ⟨_, h⟩ := hK; h.2.1

/-- Every Kunen compactum has topological weight `ℵ₁`. -/
theorem IsKunenCompactum.topologicalWeight_eq (hK : IsKunenCompactum K) :
    TopologicalSpace.topologicalWeight K = Cardinal.aleph 1 :=
  let ⟨_, h⟩ := hK; h.2.2.1

/-- Every Kunen compactum has cardinality `ℵ₁`. -/
theorem IsKunenCompactum.mk_eq (hK : IsKunenCompactum K) : #K = Cardinal.aleph 1 :=
  let ⟨_, h⟩ := hK; h.2.2.2.1

/-- Every finite power `Fin n → K` of a Kunen compactum is hereditarily separable. -/
theorem IsKunenCompactum.isHereditarilySeparable_pi (hK : IsKunenCompactum K) (n : ℕ) :
    TopologicalSpace.IsHereditarilySeparable (Fin n → K) :=
  let ⟨_, h⟩ := hK; h.2.2.2.2.2.1 n

/-- Every Kunen compactum is infinite. -/
theorem IsKunenCompactum.infinite (hK : IsKunenCompactum K) : Infinite K :=
  Cardinal.infinite_iff.mpr <| (Cardinal.aleph0_le_aleph 1).trans_eq hK.mk_eq.symm

/-- For every Kunen compactum `K`, the function space `C(K, ℝ)` has topological density `ℵ₁`. -/
theorem IsKunenCompactum.topologicalDensity_continuousMap (hK : IsKunenCompactum K) :
    TopologicalSpace.topologicalDensity C(K, ℝ) = Cardinal.aleph 1 := by
  have : CompactSpace K := hK.compactSpace
  have : T2Space K := hK.t2Space
  have : Infinite K := hK.infinite
  rw [topologicalDensity_eq_topologicalWeight K, hK.topologicalWeight_eq]

/-- For every Kunen compactum `K`, the strong dual `StrongDual ℝ C(K, ℝ)` has topological density
`ℵ₁`. -/
theorem IsKunenCompactum.topologicalDensity_strongDual (hK : IsKunenCompactum K) :
    TopologicalSpace.topologicalDensity (StrongDual ℝ C(K, ℝ)) = Cardinal.aleph 1 := by
  have : CompactSpace K := hK.compactSpace
  obtain ⟨_, hT2, -, -, hmk, hspan, -, -⟩ := hK
  have : T2Space K := hT2
  have : Infinite K := Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_aleph 1).trans_eq hmk.symm)
  rw [topologicalDensity_strongDual_eq_mk_of_diracSpan_dense hspan, hmk]

/-- For every Kunen compactum `K`, the function space `C(K, ℝ)` is nonseparable. -/
theorem IsKunenCompactum.not_separableSpace_continuousMap (hK : IsKunenCompactum K) :
    ¬ TopologicalSpace.SeparableSpace C(K, ℝ) := by
  rw [← TopologicalSpace.aleph_one_le_topologicalDensity_iff_not_separableSpace,
    hK.topologicalDensity_continuousMap]

/-- No Kunen compactum is metrizable. -/
theorem IsKunenCompactum.not_metrizableSpace (hK : IsKunenCompactum K) :
    ¬ TopologicalSpace.MetrizableSpace K := by
  have : CompactSpace K := hK.compactSpace
  exact TopologicalSpace.not_metrizableSpace_of_compact_aleph0_lt_topologicalWeight
    (hK.topologicalWeight_eq.symm ▸ Cardinal.aleph0_lt_aleph_one)

/-- Every finite power `Fin n → K` of a Kunen compactum has hereditary density at most `ℵ₀`. -/
theorem IsKunenCompactum.hereditaryDensity_pi_le_aleph0 (hK : IsKunenCompactum K) (n : ℕ) :
    TopologicalSpace.hereditaryDensity (Fin n → K) ≤ Cardinal.aleph0 :=
  TopologicalSpace.isHereditarilySeparable_iff_hereditaryDensity_le_aleph0.mp
    (hK.isHereditarilySeparable_pi n)

/-- Every continuous biorthogonal system in `C(K, ℝ)` over a Kunen compactum `K` is countable. -/
theorem IsKunenCompactum.countable_of_isBiorthogonal [CompactSpace K] (hK : IsKunenCompactum K)
    {ι : Type*} {g : ι → C(K, ℝ)} {φ : ι → StrongDual ℝ C(K, ℝ)}
    (hbi : NormedSpace.IsBiorthogonal g φ) : Countable ι := by
  obtain ⟨_, hT2, -, -, -, hspan, hhs, -⟩ := hK
  have : T2Space K := hT2
  exact countable_of_isBiorthogonal_of_forall_isHereditarilySeparable_pi hspan
    (fun n _ ↦ hhs n) hbi

/-- Every Kunen compactum `K` admits an `ω₁`-indexed semibiorthogonal system in `C(K, ℝ)` paired
with Dirac evaluation functionals. -/
theorem IsKunenCompactum.exists_omega_one_isSemibiorthogonal [CompactSpace K]
    (hK : IsKunenCompactum K) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
      NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) :=
  let ⟨_, h⟩ := hK; h.2.2.2.2.2.2

/-- Negative sharpness witness: no second-countable topological space is a Kunen compactum. -/
theorem not_isKunenCompactum_of_secondCountable [SecondCountableTopology K] :
    ¬ IsKunenCompactum K := fun hK ↦
  TopologicalSpace.not_secondCountableTopology_of_aleph0_lt_topologicalWeight
    (hK.topologicalWeight_eq.symm ▸ Cardinal.aleph0_lt_aleph_one) inferInstance

end KunenCompactumProjections

/-- Negative sharpness witness: the closed unit interval `[0, 1] ⊆ ℝ` is not a Kunen compactum. -/
theorem not_isKunenCompactum_unitInterval : ¬ IsKunenCompactum (Set.Icc (0 : ℝ) 1) :=
  not_isKunenCompactum_of_secondCountable

/-- Negative sharpness witness: the finite discrete space `Fin 2` is not a Kunen compactum. -/
theorem not_isKunenCompactum_fin_two : ¬ IsKunenCompactum (Fin 2) :=
  not_isKunenCompactum_of_secondCountable

end KunenCompactum

/-! ### Base-case and sharpness witnesses for `d(C(K, ℝ)) > ℵ₁` semibiorthogonal systems -/

section TodorcevicWitnesses

/-- Base-case density witness: for the discrete space `Set.Iio (Ordinal.omega 2 : Ordinal.{u})`,
its one-point compactification `K` satisfies `ℵ₁ < d(C(K, ℝ))`. -/
theorem aleph_one_lt_topologicalDensity_onePoint_omega_two
    [TopologicalSpace (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))]
    [DiscreteTopology (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))] :
    Cardinal.aleph 1 <
      TopologicalSpace.topologicalDensity
        C(OnePoint (Set.Iio (Ordinal.omega 2 : Ordinal.{u})), ℝ) := by
  let α := Set.Iio (Ordinal.omega 2 : Ordinal.{u})
  have hcard : #α = Cardinal.aleph 2 := by
    change #(Set.Iio (Ordinal.omega 2 : Ordinal.{u})) = Cardinal.aleph 2
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega, Cardinal.lift_aleph, Ordinal.lift_ofNat]
  have hinf_α : Infinite α :=
    Cardinal.infinite_iff.mpr ((Cardinal.aleph0_le_aleph 2).trans_eq hcard.symm)
  have hinf_K : Infinite (OnePoint α) := OnePoint.infinite
  rw [topologicalDensity_eq_topologicalWeight (OnePoint α)]
  obtain ⟨B, hB_basis, hB_card⟩ :=
    TopologicalSpace.exists_isTopologicalBasis_card_eq_topologicalWeight (OnePoint α)
  rw [← hB_card]
  have hsing_mem : ∀ a : α, ({(a : OnePoint α)} : Set (OnePoint α)) ∈ B := fun a ↦ by
    have hopen : IsOpen ({(a : OnePoint α)} : Set (OnePoint α)) := by
      rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
      exact isOpen_discrete _
    obtain ⟨U, hUB, haU, hUsub⟩ :=
      hB_basis.exists_subset_of_mem_open (Set.mem_singleton (a : OnePoint α)) hopen
    have hUeq : U = {(a : OnePoint α)} :=
      Set.Subset.antisymm hUsub (Set.singleton_subset_iff.mpr haU)
    exact hUeq ▸ hUB
  have hα_le : #α ≤ #B := by
    refine Cardinal.mk_le_of_injective
      (f := fun a : α ↦ (⟨{(a : OnePoint α)}, hsing_mem a⟩ : B)) fun a₁ a₂ h ↦ ?_
    have hset : ({(a₁ : OnePoint α)} : Set (OnePoint α)) = {(a₂ : OnePoint α)} :=
      congrArg Subtype.val h
    exact OnePoint.coe_injective (Set.singleton_injective hset)
  have hlt : Cardinal.aleph 1 < Cardinal.aleph 2 :=
    Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact hlt.trans_le (hcard ▸ hα_le)

/-- Base-case semibiorthogonal witness: for the discrete space
`Set.Iio (Ordinal.omega 2 : Ordinal.{u})`, `C(OnePoint (Set.Iio ω₂), ℝ)` admits an explicit
`ω₁`-indexed semibiorthogonal (in fact biorthogonal) system with Dirac functionals in ZFC. -/
theorem exists_omega_one_isSemibiorthogonal_onePoint_omega_two
    [TopologicalSpace (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))]
    [DiscreteTopology (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))] :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) →
        C(OnePoint (Set.Iio (Ordinal.omega 2 : Ordinal.{u})), ℝ))
      (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) →
        OnePoint (Set.Iio (Ordinal.omega 2 : Ordinal.{u}))),
      NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) := by
  let α₂ := Set.Iio (Ordinal.omega 2 : Ordinal.{u})
  let K := OnePoint α₂
  have hω12 : (Ordinal.omega 1 : Ordinal.{u}) < Ordinal.omega 2 :=
    Ordinal.omega_lt_omega.mpr (by norm_num)
  let t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K := fun γ ↦
    ((⟨γ.1, γ.2.trans hω12⟩ : α₂) : K)
  have ht_inj : Function.Injective t := fun γ₁ γ₂ h ↦ by
    have h1 : (⟨γ₁.1, γ₁.2.trans hω12⟩ : α₂) = ⟨γ₂.1, γ₂.2.trans hω12⟩ :=
      OnePoint.coe_injective h
    exact Subtype.ext (congrArg (Subtype.val : α₂ → Ordinal.{u}) h1)
  have hclopen : ∀ γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u}), IsClopen ({t γ} : Set K) := by
    intro γ
    refine ⟨isClosed_singleton, ?_⟩
    rw [OnePoint.isOpen_iff_of_notMem (by simp [t, OnePoint.infty_ne_coe])]
    exact isOpen_discrete _
  let x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ) := fun γ ↦
    ⟨Set.indicator ({t γ} : Set K) (fun _ ↦ (1 : ℝ)),
      (hclopen γ).continuous_indicator continuous_const⟩
  have hbi : NormedSpace.IsBiorthogonal x (fun γ ↦ ContinuousMap.evalCLM ℝ (t γ)) :=
    NormedSpace.isBiorthogonal_iff.mpr ⟨fun γ ↦ by simp [x], fun γ₁ γ₂ hne ↦ by
      simp [x, ht_inj.ne hne]⟩
  exact ⟨x, t, hbi.isSemibiorthogonal⟩

/-- Sharpness witness: the function space `C([0, 1], ℝ)` has topological density at most `ℵ₀`. -/
theorem topologicalDensity_continuousMap_unitInterval_le_aleph0 :
    TopologicalSpace.topologicalDensity C(Set.Icc (0 : ℝ) 1, ℝ) ≤ Cardinal.aleph0 := by
  have hinf : Infinite (Set.Icc (0 : ℝ) 1) :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨1 / (n + 1 : ℝ), by positivity, by
      rw [div_le_one (by positivity)]
      linarith⟩ : Set.Icc (0 : ℝ) 1)) fun m n h ↦ by
      have hval : (1 : ℝ) / (m + 1 : ℝ) = 1 / (n + 1 : ℝ) := congrArg Subtype.val h
      have hmn : (m : ℝ) + 1 = (n : ℝ) + 1 := by
        have hm : (m : ℝ) + 1 ≠ 0 := by positivity
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp at hval
        exact hval.symm
      exact Nat.cast_injective (show (m : ℝ) = n by linarith)
  rw [topologicalDensity_eq_topologicalWeight (Set.Icc (0 : ℝ) 1)]
  obtain ⟨B, hB_cnt, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis (Set.Icc (0 : ℝ) 1)
  exact (TopologicalSpace.topologicalWeight_le_card_of_isTopologicalBasis hB_basis).trans
    (Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt)

/-- Sharpness witness: `C([0, 1], ℝ)` admits no `ω₁`-indexed semibiorthogonal system. -/
theorem not_exists_omega_one_isSemibiorthogonal_unitInterval :
    ¬ ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(Set.Icc (0 : ℝ) 1, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)),
      NormedSpace.IsSemibiorthogonal x f := by
  rintro ⟨x, f, hsemi⟩
  have : TopologicalSpace.SeparableSpace C(Set.Icc (0 : ℝ) 1, ℝ) :=
    TopologicalSpace.separableSpace_iff_topologicalDensity_le_aleph0.mpr
      topologicalDensity_continuousMap_unitInterval_le_aleph0
  have hcnt : Countable (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) :=
    hsemi.countable_of_separableSpace
  have hle : #(Set.Iio (Ordinal.omega 1 : Ordinal.{u})) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega, Cardinal.lift_aleph, Ordinal.lift_one] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_aleph_one hle

end TodorcevicWitnesses

end ContinuousMap

end
