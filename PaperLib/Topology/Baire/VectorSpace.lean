module

public import PaperLib.Topology.Baire.BaireClassOne
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Baire Category and Baire Class One Maps on Topological Vector Spaces

This module develops Baire category arguments and Baire class one stability tools for topological
vector spaces over a nontrivially normed field:

1. **Filter limits and positive reciprocals of Baire class one maps**: countably generated
   non-trivial filter limits of continuous maps are Baire class one
   (`IsBaireClassOne.of_tendsto_filter`), and positive reciprocals `x ↦ (f x)⁻¹` and shifted
   reciprocals `x ↦ (M - A x)⁻¹` preserve `IsBaireClassOne` (`IsBaireClassOne.inv_of_pos`,
   `IsBaireClassOne.inv_sub_of_lt`).
2. **Simultaneous non-vanishing on Baire topological vector spaces**: closed proper submodules of a
   topological module over a ring where zero is a limit of units are nowhere dense, so a countable
   family of nonzero continuous linear maps avoids simultaneous vanishing on a residual set
   (`mem_residual_setOf_forall_apply_ne_zero`), yielding a simultaneous non-vanishing point on any
   Baire topological vector space (`exists_forall_apply_ne_zero_of_baireSpace`,
   `exists_forall_clm_apply_ne_zero_of_baireSpace`).
3. **Boundedness and maximum attainment for ultrametric scale-invariant Baire class one maps**: any
   Baire class one function `A : X → ℝ` satisfying `A (x - y) ≤ max (A x) (A y)` and nonzero
   scale invariance `A (c • x) = A x` attains its global maximum at every continuity point
   (`isMaxOn_univ_of_continuousAt_of_sub_le_max`), hence on a residual set, and is therefore
   bounded above and attains a global maximum when `X` is a Baire space
   (`bddAbove_range_of_isBaireClassOne_sub_le_max`,
   `exists_isMaxOn_univ_of_isBaireClassOne_sub_le_max`).
4. **Sharpness and `[Nontrivial]` witnesses**: on the finite-support subspace
   `Submodule.finiteSupport ℕ ℝ ℝ` with the product subspace topology, Baireness fails
   (`not_baireSpace_finiteSupportReal`), coordinate projections refute simultaneous non-vanishing
   (`exists_not_exists_forall_proj_ne_zero_finiteSupportReal`), and `maxSupportPlusOne` refutes
   boundedness (`exists_isBaireClassOne_sub_le_max_not_bddAbove`), complemented by positive
   `[Nontrivial]` witnesses on `ℝ`.

## Main declarations

- `IsBaireClassOne.of_tendsto_filter`, `IsBaireClassOne.inv_of_pos`,
  `IsBaireClassOne.inv_sub_of_lt`.
- `Submodule.mem_residual_setOf_forall_notMem_of_isClosed`,
  `mem_residual_setOf_forall_apply_ne_zero`, `exists_forall_apply_ne_zero_of_baireSpace`,
  `mem_residual_setOf_forall_clm_apply_ne_zero`, `exists_forall_clm_apply_ne_zero_of_baireSpace`.
- `isMaxOn_univ_of_continuousAt_of_sub_le_max`,
  `mem_residual_setOf_isMaxOn_univ_of_isBaireClassOne_sub_le_max`,
  `exists_isMaxOn_univ_of_isBaireClassOne_sub_le_max`,
  `exists_forall_le_of_isBaireClassOne_sub_le_max`,
  `bddAbove_range_of_isBaireClassOne_sub_le_max`.
- `Submodule.finiteSupport`, `Submodule.finiteSupport_def`, `Submodule.mem_finiteSupport_iff`,
  `Submodule.instNontrivialFiniteSupport`,
  `not_baireSpace_finiteSupportReal`, `exists_not_exists_forall_proj_ne_zero_finiteSupportReal`,
  `exists_clm_ne_zero_not_exists_forall_apply_ne_zero`,
  `exists_isBaireClassOne_sub_le_max_not_bddAbove_finiteSupportReal`,
  `exists_isBaireClassOne_sub_le_max_not_bddAbove`,
  `exists_nontrivial_forall_clm_apply_ne_zero_real`,
  `isBaireClassOne_ite_eq_zero`, `not_continuous_ite_eq_zero`,
  `exists_nontrivial_isMaxOn_univ_ite_eq_zero_real`.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

/-! ### Filter limits and positive reciprocals of Baire class one maps -/

section BaireClassOneFilter

/-- Any pointwise limit of continuous maps along a countably generated, nontrivial filter is of
Baire class one. -/
theorem IsBaireClassOne.of_tendsto_filter {α X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]
    {g : α → X → Y} {f : X → Y} (hgc : ∀ a, Continuous (g a))
    (hgt : ∀ x, Tendsto (fun a ↦ g a x) l (𝓝 (f x))) :
    IsBaireClassOne f := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  exact isBaireClassOne_iff.2 ⟨fun n ↦ g (u n), fun n ↦ hgc (u n), fun x ↦ (hgt x).comp hu⟩

/-- The pointwise reciprocal `x ↦ (f x)⁻¹` of a strictly positive real-valued Baire class one
function is of Baire class one. -/
theorem IsBaireClassOne.inv_of_pos {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : IsBaireClassOne f) (hf_pos : ∀ x, 0 < f x) :
    IsBaireClassOne (fun x ↦ (f x)⁻¹) := by
  obtain ⟨g, hgc, hgt⟩ := isBaireClassOne_iff.1 hf
  refine isBaireClassOne_iff.2
    ⟨fun n x ↦ (max (g n x) (((n : ℝ) + 1)⁻¹))⁻¹, fun n ↦ ?_, fun x ↦ ?_⟩
  · refine Continuous.inv₀ ((hgc n).max continuous_const) fun x ↦ ?_
    exact (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne'
  · have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hmax_lim : Tendsto (fun n ↦ max (g n x) (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (max (f x) 0)) :=
      (hgt x).max hinv_lim
    rw [max_eq_left (hf_pos x).le] at hmax_lim
    exact hmax_lim.inv₀ (hf_pos x).ne'

/-- If `A : X → ℝ` is of Baire class one and satisfies `A x < M` everywhere, then
`x ↦ (M - A x)⁻¹` is of Baire class one. -/
theorem IsBaireClassOne.inv_sub_of_lt {X : Type*} [TopologicalSpace X] {A : X → ℝ} {M : ℝ}
    (hA : IsBaireClassOne A) (hM : ∀ x, A x < M) :
    IsBaireClassOne (fun x ↦ (M - A x)⁻¹) :=
  (isBaireClassOne_const.sub hA).inv_of_pos fun x ↦ sub_pos.mpr (hM x)

end BaireClassOneFilter

/-! ### Simultaneous non-vanishing on Baire topological vector spaces -/

section SimultaneousNonvanishing

/-- In a topological module over a ring where zero is a limit of units, the complement of a
countable union of proper closed submodules belongs to `residual M`. -/
theorem Submodule.mem_residual_setOf_forall_notMem_of_isClosed {R M ι : Type*}
    [Ring R] [TopologicalSpace R] [NeBot (𝓝[{x : R | IsUnit x}] 0)]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousSMul R M]
    [Countable ι] (p : ι → Submodule R M)
    (hc : ∀ i, IsClosed (p i : Set M)) (hp : ∀ i, p i ≠ ⊤) :
    {x : M | ∀ i, x ∉ p i} ∈ residual M := by
  have hres (i : ι) : {x : M | x ∉ p i} ∈ residual M := by
    have hint : interior (p i : Set M) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      exact hp i ((p i).eq_top_of_nonempty_interior' ⟨x, hx⟩)
    exact residual_of_dense_open (hc i).isOpen_compl
      (interior_eq_empty_iff_dense_compl.mp hint)
  simpa only [ofPred_forall] using countable_iInter_mem.2 hres

/-- For a sequence of nonzero continuous linear maps `f : ℕ → X →ₗ[𝕜] Y` from a topological
vector space over a nontrivially normed field into a $T_1$ topological vector space, the locus
`{x : X | ∀ n, f n x ≠ 0}` of simultaneous non-vanishing belongs to `residual X`. -/
theorem mem_residual_setOf_forall_apply_ne_zero {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [T1Space Y]
    {f : ℕ → X →ₗ[𝕜] Y} (hfc : ∀ n, Continuous (f n)) (hf0 : ∀ n, f n ≠ 0) :
    {x : X | ∀ n, f n x ≠ 0} ∈ residual X := by
  have hres := Submodule.mem_residual_setOf_forall_notMem_of_isClosed
    (fun n ↦ LinearMap.ker (f n))
    (fun n ↦ (isClosed_singleton (x := (0 : Y))).preimage (hfc n))
    (fun n ↦ mt LinearMap.ker_eq_top.1 (hf0 n))
  simpa only [SetLike.mem_coe, LinearMap.mem_ker] using hres

/-- On a Baire topological vector space over a nontrivially normed field, any sequence of nonzero
continuous linear maps into a $T_1$ topological vector space admits a point where all maps are
simultaneously nonzero. -/
theorem exists_forall_apply_ne_zero_of_baireSpace {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [BaireSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [T1Space Y]
    {f : ℕ → X →ₗ[𝕜] Y} (hfc : ∀ n, Continuous (f n)) (hf0 : ∀ n, f n ≠ 0) :
    ∃ x : X, ∀ n, f n x ≠ 0 :=
  (dense_of_mem_residual (mem_residual_setOf_forall_apply_ne_zero hfc hf0)).nonempty

/-- `ContinuousLinearMap` version of `mem_residual_setOf_forall_apply_ne_zero`: the locus of
simultaneous non-vanishing for a sequence of nonzero continuous linear maps `f : ℕ → X →L[𝕜] Y`
belongs to `residual X`. -/
theorem mem_residual_setOf_forall_clm_apply_ne_zero {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [T1Space Y]
    {f : ℕ → X →L[𝕜] Y} (hf0 : ∀ n, f n ≠ 0) :
    {x : X | ∀ n, f n x ≠ 0} ∈ residual X :=
  mem_residual_setOf_forall_apply_ne_zero (f := fun n ↦ (f n : X →ₗ[𝕜] Y))
    (fun n ↦ (f n).continuous)
    (fun n ↦ ContinuousLinearMap.coe_injective.ne (hf0 n))

/-- `ContinuousLinearMap` version of `exists_forall_apply_ne_zero_of_baireSpace`: on a Baire
topological vector space over a nontrivially normed field, any sequence of nonzero continuous linear
maps into a $T_1$ topological vector space admits a point of simultaneous non-vanishing. -/
theorem exists_forall_clm_apply_ne_zero_of_baireSpace {𝕜 X Y : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [BaireSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [T1Space Y]
    {f : ℕ → X →L[𝕜] Y} (hf0 : ∀ n, f n ≠ 0) :
    ∃ x : X, ∀ n, f n x ≠ 0 :=
  (dense_of_mem_residual (mem_residual_setOf_forall_clm_apply_ne_zero hf0)).nonempty

end SimultaneousNonvanishing

/-! ### Boundedness and maximum attainment for ultrametric scale-invariant Baire class one maps -/

section UltrametricScaleInvariant

/-- Any ultrametric scale-invariant function `A : X → ℝ` on a topological vector space over a
nontrivially normed field attains its global maximum at every point of continuity. -/
theorem isMaxOn_univ_of_continuousAt_of_sub_le_max {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    {A : X → ℝ} (hsub : ∀ x y, A (x - y) ≤ max (A x) (A y))
    (hscale : ∀ (c : 𝕜) (x : X), c ≠ 0 → A (c • x) = A x)
    {x₀ : X} (hcont : ContinuousAt A x₀) :
    IsMaxOn A Set.univ x₀ := by
  intro x _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hφ : Continuous (fun c : 𝕜 ↦ x₀ + c • x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun c : 𝕜 ↦ A (x₀ + c • x)) (𝓝[≠] (0 : 𝕜)) (𝓝 (A x₀)) := by
    have h0 : Tendsto (fun c : 𝕜 ↦ x₀ + c • x) (𝓝 (0 : 𝕜)) (𝓝 x₀) := by
      simpa only [zero_smul, add_zero] using hφ.tendsto (0 : 𝕜)
    exact hcont.tendsto.comp (h0.mono_left nhdsWithin_le_nhds)
  have hev : ∀ᶠ c in 𝓝[≠] (0 : 𝕜), c ≠ 0 := eventually_nhdsWithin_of_forall fun _ hc ↦ hc
  have hlt : ∀ᶠ c in 𝓝[≠] (0 : 𝕜), A (x₀ + c • x) < A x₀ + ε :=
    hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨c, hc0, hc⟩ := (hev.and hlt).exists
  calc
    A x = A (c • x) := (hscale c x hc0).symm
    _ = A ((x₀ + c • x) - x₀) := by rw [add_sub_cancel_left]
    _ ≤ max (A (x₀ + c • x)) (A x₀) := hsub _ _
    _ ≤ A x₀ + ε := max_le hc.le (le_add_of_nonneg_right hε.le)

/-- For an ultrametric scale-invariant Baire class one function `A : X → ℝ` on a topological
vector space over a nontrivially normed field, the set of global maximizers of `A` belongs to
`residual X`. -/
theorem mem_residual_setOf_isMaxOn_univ_of_isBaireClassOne_sub_le_max {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    {A : X → ℝ} (hA : IsBaireClassOne A)
    (hsub : ∀ x y, A (x - y) ≤ max (A x) (A y))
    (hscale : ∀ (c : 𝕜) (x : X), c ≠ 0 → A (c • x) = A x) :
    {x : X | IsMaxOn A Set.univ x} ∈ residual X :=
  mem_of_superset hA.mem_residual_continuousAt fun _ hx ↦
    isMaxOn_univ_of_continuousAt_of_sub_le_max hsub hscale hx

/-- Any ultrametric scale-invariant Baire class one function `A : X → ℝ` on a Baire topological
vector space over a nontrivially normed field attains its global maximum. -/
theorem exists_isMaxOn_univ_of_isBaireClassOne_sub_le_max {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [BaireSpace X] {A : X → ℝ} (hA : IsBaireClassOne A)
    (hsub : ∀ x y, A (x - y) ≤ max (A x) (A y))
    (hscale : ∀ (c : 𝕜) (x : X), c ≠ 0 → A (c • x) = A x) :
    ∃ x₀ : X, IsMaxOn A Set.univ x₀ :=
  (dense_of_mem_residual
    (mem_residual_setOf_isMaxOn_univ_of_isBaireClassOne_sub_le_max hA hsub hscale)).nonempty

/-- Quantifier form of `exists_isMaxOn_univ_of_isBaireClassOne_sub_le_max`: there exists `x₀ : X`
such that `A x ≤ A x₀` for all `x : X`. -/
theorem exists_forall_le_of_isBaireClassOne_sub_le_max {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [BaireSpace X] {A : X → ℝ} (hA : IsBaireClassOne A)
    (hsub : ∀ x y, A (x - y) ≤ max (A x) (A y))
    (hscale : ∀ (c : 𝕜) (x : X), c ≠ 0 → A (c • x) = A x) :
    ∃ x₀ : X, ∀ x : X, A x ≤ A x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_isMaxOn_univ_of_isBaireClassOne_sub_le_max hA hsub hscale
  exact ⟨x₀, fun x ↦ hx₀ (mem_univ x)⟩

/-- Any ultrametric scale-invariant Baire class one function `A : X → ℝ` on a Baire topological
vector space over a nontrivially normed field has bounded-above range. -/
theorem bddAbove_range_of_isBaireClassOne_sub_le_max {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    [BaireSpace X] {A : X → ℝ} (hA : IsBaireClassOne A)
    (hsub : ∀ x y, A (x - y) ≤ max (A x) (A y))
    (hscale : ∀ (c : 𝕜) (x : X), c ≠ 0 → A (c • x) = A x) :
    BddAbove (Set.range A) := by
  obtain ⟨x₀, hx₀⟩ := exists_isMaxOn_univ_of_isBaireClassOne_sub_le_max hA hsub hscale
  simpa only [image_univ] using hx₀.bddAbove

end UltrametricScaleInvariant

/-! ### Sharpness of `[BaireSpace X]` and positive `[Nontrivial]` witnesses -/

section Witnesses

/-- The `R`-submodule of finitely supported functions `α → M`. -/
@[expose] def Submodule.finiteSupport (α R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] : Submodule R (α → M) where
  carrier := {f : α → M | (Function.support f).Finite}
  add_mem' {f g} hf hg := (hf.union hg).subset (Function.support_add f g)
  zero_mem' := by simp
  smul_mem' c {f} hf := hf.subset (Function.support_const_smul_subset c f)

/-- Unfolds membership in `Submodule.finiteSupport`. -/
theorem Submodule.finiteSupport_def {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : α → M) :
    (f ∈ Submodule.finiteSupport α R M) = (Function.support f).Finite :=
  rfl

@[simp, grind =]
theorem Submodule.mem_finiteSupport_iff {α R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {f : α → M} :
    f ∈ Submodule.finiteSupport α R M ↔ (Function.support f).Finite :=
  Iff.rfl

/-- `Submodule.finiteSupport α R M` is nontrivial whenever `α` is nonempty and `M` is nontrivial. -/
instance Submodule.instNontrivialFiniteSupport {α R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [Nonempty α] [Nontrivial M] :
    Nontrivial (Submodule.finiteSupport α R M) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let v : Submodule.finiteSupport α R M :=
    ⟨Pi.single a m, (Set.finite_singleton a).subset fun b hb ↦ by
      simp only [mem_singleton_iff]
      by_contra hba
      exact hb (by simp [hba])⟩
  refine ⟨⟨v, 0, fun h ↦ hm (by simpa [v] using congrArg (fun x ↦ x.1 a) h)⟩⟩

private def finiteSupportBasisVec (n : ℕ) : Submodule.finiteSupport ℕ ℝ ℝ :=
  ⟨Pi.single n 1, (Set.finite_singleton n).subset fun m hm ↦ by
    simp only [mem_singleton_iff]
    by_contra hne
    exact hm (Pi.single_eq_of_ne hne 1)⟩

private lemma finiteSupportBasisVec_apply (n m : ℕ) :
    (finiteSupportBasisVec n).1 m = if m = n then 1 else 0 := by
  simp [finiteSupportBasisVec, Pi.single_apply]

private noncomputable def supportFinset (f : Submodule.finiteSupport ℕ ℝ ℝ) : Finset ℕ :=
  (Submodule.mem_finiteSupport_iff.1 f.2).toFinset

private lemma mem_supportFinset_iff (f : Submodule.finiteSupport ℕ ℝ ℝ) (n : ℕ) :
    n ∈ supportFinset f ↔ f.1 n ≠ 0 := by
  rw [supportFinset, Set.Finite.mem_toFinset, Function.mem_support]

/-- The topological vector space `Submodule.finiteSupport ℕ ℝ ℝ` of finitely supported real
sequences with the product subspace topology is not a Baire space. -/
theorem not_baireSpace_finiteSupportReal :
    ¬ BaireSpace (Submodule.finiteSupport ℕ ℝ ℝ) := by
  classical
  intro hbaire
  let F : ℕ → Submodule ℝ (Submodule.finiteSupport ℕ ℝ ℝ) := fun k ↦
    { carrier := {f : Submodule.finiteSupport ℕ ℝ ℝ | ∀ n, k ≤ n → f.1 n = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hf hg n hn ↦ by simp [hf n hn, hg n hn]
      smul_mem' := fun c {f} hf n hn ↦ by simp [hf n hn] }
  have hFc (k : ℕ) : IsClosed (F k : Set (Submodule.finiteSupport ℕ ℝ ℝ)) := by
    have heq : (F k : Set (Submodule.finiteSupport ℕ ℝ ℝ)) =
        ⋂ n ∈ Ici k, {f : Submodule.finiteSupport ℕ ℝ ℝ | f.1 n = 0} := by
      ext f
      simp [F]
    rw [heq]
    refine isClosed_biInter fun n _ ↦ ?_
    exact isClosed_eq ((continuous_apply n).comp continuous_subtype_val) continuous_const
  have hcov : ⋃ k, (F k : Set (Submodule.finiteSupport ℕ ℝ ℝ)) = univ := by
    refine eq_univ_of_forall fun f ↦ mem_iUnion.2 ⟨(supportFinset f).sup id + 1, fun n hn ↦ ?_⟩
    by_contra hfn
    have hle : n ≤ (supportFinset f).sup id :=
      Finset.le_sup (f := id) ((mem_supportFinset_iff f n).2 hfn)
    omega
  obtain ⟨k, hk⟩ := nonempty_interior_of_iUnion_of_closed hFc hcov
  have htop : F k = ⊤ := (F k).eq_top_of_nonempty_interior' hk
  have hmem : finiteSupportBasisVec k ∈ F k := htop.symm ▸ Submodule.mem_top
  have h1 : (finiteSupportBasisVec k).1 k = 0 := hmem k le_rfl
  simp [finiteSupportBasisVec_apply] at h1

/-- Sharpness of `[BaireSpace X]` for simultaneous non-vanishing: on the non-Baire topological
vector space `Submodule.finiteSupport ℕ ℝ ℝ`, the continuous nonzero coordinate projections
`n ↦ (f ↦ f.1 n)` vanish simultaneously on every element at some tail index. -/
theorem exists_not_exists_forall_proj_ne_zero_finiteSupportReal :
    ∃ f : ℕ → Submodule.finiteSupport ℕ ℝ ℝ →L[ℝ] ℝ,
      (∀ n, f n ≠ 0) ∧ ¬ ∃ x : Submodule.finiteSupport ℕ ℝ ℝ, ∀ n, f n x ≠ 0 := by
  classical
  let proj : ℕ → Submodule.finiteSupport ℕ ℝ ℝ →L[ℝ] ℝ := fun n ↦
    { toFun := fun x ↦ x.1 n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply n).comp continuous_subtype_val }
  refine ⟨proj, fun n h0 ↦ ?_, ?_⟩
  · have h1 : proj n (finiteSupportBasisVec n) = 0 := by rw [h0]; rfl
    change (finiteSupportBasisVec n).1 n = 0 at h1
    simp [finiteSupportBasisVec_apply] at h1
  · rintro ⟨x, hx⟩
    let k : ℕ := (supportFinset x).sup id + 1
    have hxk : x.1 k = 0 := by
      by_contra hne
      have hle : k ≤ (supportFinset x).sup id :=
        Finset.le_sup (f := id) ((mem_supportFinset_iff x k).2 hne)
      omega
    exact hx k hxk

/-- Existential sharpness of `[BaireSpace X]` for `exists_forall_clm_apply_ne_zero_of_baireSpace`:
there exist a nontrivial topological vector space `X` over `ℝ` (not a Baire space) and a sequence of
nonzero continuous linear functionals `f : ℕ → X →L[ℝ] ℝ` with no simultaneous non-vanishing
point. -/
theorem exists_clm_ne_zero_not_exists_forall_apply_ne_zero :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : TopologicalSpace X)
      (_ : ContinuousAdd X) (_ : ContinuousSMul ℝ X) (_ : Nontrivial X) (f : ℕ → X →L[ℝ] ℝ),
      (∀ n, f n ≠ 0) ∧ ¬ ∃ x : X, ∀ n, f n x ≠ 0 :=
  ⟨Submodule.finiteSupport ℕ ℝ ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, exists_not_exists_forall_proj_ne_zero_finiteSupportReal⟩

private noncomputable def maxSupportPlusOne (f : Submodule.finiteSupport ℕ ℝ ℝ) : ℝ :=
  (((supportFinset f).sup Nat.succ : ℕ) : ℝ)

private lemma maxSupportPlusOne_sub_le_max (f h : Submodule.finiteSupport ℕ ℝ ℝ) :
    maxSupportPlusOne (f - h) ≤ max (maxSupportPlusOne f) (maxSupportPlusOne h) := by
  dsimp only [maxSupportPlusOne]
  rw [← Nat.cast_max, Nat.cast_le, Finset.sup_le_iff]
  intro n hn
  have hsub : f.1 n - h.1 n ≠ 0 := (mem_supportFinset_iff (f - h) n).1 hn
  by_cases hfn : f.1 n = 0
  · have hhn : h.1 n ≠ 0 := fun hh0 ↦ hsub (by simp [hfn, hh0])
    exact le_max_of_le_right (Finset.le_sup (f := Nat.succ) ((mem_supportFinset_iff h n).2 hhn))
  · exact le_max_of_le_left (Finset.le_sup (f := Nat.succ) ((mem_supportFinset_iff f n).2 hfn))

private lemma maxSupportPlusOne_smul (c : ℝ) (f : Submodule.finiteSupport ℕ ℝ ℝ)
    (hc : c ≠ 0) :
    maxSupportPlusOne (c • f) = maxSupportPlusOne f := by
  dsimp only [maxSupportPlusOne]
  congr 1
  refine congrArg (Finset.sup · Nat.succ) ?_
  ext n
  simp [mem_supportFinset_iff, hc]

private lemma maxSupportPlusOne_isBaireClassOne :
    IsBaireClassOne maxSupportPlusOne := by
  let g : ℕ → Submodule.finiteSupport ℕ ℝ ℝ → ℝ := fun k f ↦
    (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
      fun n ↦ ((n : ℝ) + 1) * min 1 (((k : ℝ) + 1) * |f.1 n|)
  refine isBaireClassOne_iff.2 ⟨g, fun k ↦ ?_, fun f ↦ ?_⟩
  · refine Continuous.finset_sup'_apply (L := ℝ) Finset.nonempty_range_add_one fun n _ ↦ ?_
    exact continuous_const.mul (continuous_const.min (continuous_const.mul
      ((continuous_apply n).comp continuous_subtype_val).abs))
  · by_cases hs : (supportFinset f).Nonempty
    · let N : ℕ := (supportFinset f).max' hs
      have hNmem : N ∈ supportFinset f := Finset.max'_mem _ hs
      have hNne : f.1 N ≠ 0 := (mem_supportFinset_iff f N).1 hNmem
      have hsup : (supportFinset f).sup Nat.succ = N + 1 := by
        refine le_antisymm (Finset.sup_le fun n hn ↦ ?_) (Finset.le_sup (f := Nat.succ) hNmem)
        exact Nat.succ_le_succ (Finset.le_max' _ _ hn)
      have hAf : maxSupportPlusOne f = (N : ℝ) + 1 := by
        dsimp only [maxSupportPlusOne]
        exact (congrArg (Nat.cast : ℕ → ℝ) hsup).trans (by push_cast; rfl)
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge |f.1 N|⁻¹
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max N K₀, fun k hk ↦ ?_⟩)
      have hNk : N ≤ k := (le_max_left N K₀).trans hk
      have hK₀k : K₀ ≤ k := (le_max_right N K₀).trans hk
      have hN_range : N ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hNk)
      have hmin_N : min 1 (((k : ℝ) + 1) * |f.1 N|) = 1 := by
        refine min_eq_left ?_
        have h1 : |f.1 N|⁻¹ ≤ (k : ℝ) + 1 :=
          hK₀.trans (by exact_mod_cast Nat.le_succ_of_le hK₀k)
        have hpos : 0 < |f.1 N| := abs_pos.2 hNne
        exact (inv_le_iff_one_le_mul₀ hpos).1 h1
      have hle_sup : (N : ℝ) + 1 ≤ g k f := by
        calc
          (N : ℝ) + 1 = ((N : ℝ) + 1) * min 1 (((k : ℝ) + 1) * |f.1 N|) := by
            rw [hmin_N, mul_one]
          _ ≤ g k f := Finset.le_sup'
            (fun n : ℕ ↦ ((n : ℝ) + 1) * min 1 (((k : ℝ) + 1) * |f.1 n|)) hN_range
      have hsup_le : g k f ≤ (N : ℝ) + 1 := by
        refine Finset.sup'_le _ _ fun n _ ↦ ?_
        by_cases hn : n ≤ N
        · have hmin_le : min 1 (((k : ℝ) + 1) * |f.1 n|) ≤ 1 := min_le_left _ _
          have hn_real : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
          calc
            ((n : ℝ) + 1) * min 1 (((k : ℝ) + 1) * |f.1 n|) ≤ ((n : ℝ) + 1) * 1 := by
              gcongr
            _ = (n : ℝ) + 1 := mul_one _
            _ ≤ (N : ℝ) + 1 := hn_real
        · have hnot : n ∉ supportFinset f := fun hmem ↦ hn (Finset.le_max' _ _ hmem)
          have hfn0 : f.1 n = 0 := not_not.1 ((mem_supportFinset_iff f n).not.1 hnot)
          simp only [hfn0, abs_zero, mul_zero]
          have hmin0 : min (1 : ℝ) 0 = 0 := min_eq_right zero_le_one
          rw [hmin0, mul_zero]
          positivity
      rw [hAf]
      exact (le_antisymm hsup_le hle_sup).symm
    · have hemp : supportFinset f = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
      have hfn0 (n : ℕ) : f.1 n = 0 := by
        by_contra hne
        have hmem : n ∈ supportFinset f := (mem_supportFinset_iff f n).2 hne
        simp [hemp] at hmem
      have hg0 (k : ℕ) : g k f = 0 := by
        dsimp only [g]
        simp [hfn0]
      have hAf0 : maxSupportPlusOne f = 0 := by
        dsimp only [maxSupportPlusOne]
        simp [hemp]
      simp only [hg0, hAf0, tendsto_const_nhds]

private lemma maxSupportPlusOne_basisVec (n : ℕ) :
    maxSupportPlusOne (finiteSupportBasisVec n) = (n : ℝ) + 1 := by
  dsimp only [maxSupportPlusOne]
  have hsupp : supportFinset (finiteSupportBasisVec n) = {n} := by
    ext m
    simp [mem_supportFinset_iff, finiteSupportBasisVec_apply]
  have hsup : (supportFinset (finiteSupportBasisVec n)).sup Nat.succ = n + 1 := by
    rw [hsupp, Finset.sup_singleton]
  exact (congrArg (Nat.cast : ℕ → ℝ) hsup).trans (by push_cast; rfl)

/-- Sharpness of `[BaireSpace X]` on `Submodule.finiteSupport ℕ ℝ ℝ`: `maxSupportPlusOne` is
Baire class one, ultrametric, and nonzero scale-invariant, yet has unbounded range. -/
theorem exists_isBaireClassOne_sub_le_max_not_bddAbove_finiteSupportReal :
    ∃ A : Submodule.finiteSupport ℕ ℝ ℝ → ℝ,
      IsBaireClassOne A ∧
      (∀ x y, A (x - y) ≤ max (A x) (A y)) ∧
      (∀ (c : ℝ) (x : Submodule.finiteSupport ℕ ℝ ℝ), c ≠ 0 → A (c • x) = A x) ∧
      ¬ BddAbove (Set.range A) := by
  refine ⟨maxSupportPlusOne, maxSupportPlusOne_isBaireClassOne,
    maxSupportPlusOne_sub_le_max, fun c x hc ↦ maxSupportPlusOne_smul c x hc, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hle : (n : ℝ) + 1 ≤ M := by
    rw [← maxSupportPlusOne_basisVec n]
    exact hM (mem_range_self (finiteSupportBasisVec n))
  linarith

/-- Existential sharpness of `[BaireSpace X]` for `bddAbove_range_of_isBaireClassOne_sub_le_max`:
dropping `[BaireSpace X]` allows an unbounded ultrametric scale-invariant Baire class one
function on a nontrivial topological vector space over `ℝ`. -/
theorem exists_isBaireClassOne_sub_le_max_not_bddAbove :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : TopologicalSpace X)
      (_ : IsTopologicalAddGroup X) (_ : ContinuousSMul ℝ X) (_ : Nontrivial X) (A : X → ℝ),
      IsBaireClassOne A ∧
      (∀ x y, A (x - y) ≤ max (A x) (A y)) ∧
      (∀ (c : ℝ) (x : X), c ≠ 0 → A (c • x) = A x) ∧
      ¬ BddAbove (Set.range A) :=
  ⟨Submodule.finiteSupport ℕ ℝ ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, exists_isBaireClassOne_sub_le_max_not_bddAbove_finiteSupportReal⟩

/-- Positive `[Nontrivial]` witness for simultaneous non-vanishing on `ℝ`: the sequence
`n ↦ (n + 1) • id` of nonzero continuous linear functionals `ℝ →L[ℝ] ℝ` admits a simultaneous
non-vanishing point. -/
theorem exists_nontrivial_forall_clm_apply_ne_zero_real :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : TopologicalSpace X)
      (_ : ContinuousAdd X) (_ : ContinuousSMul ℝ X) (_ : BaireSpace X) (_ : Nontrivial X)
      (f : ℕ → X →L[ℝ] ℝ),
      (∀ n, f n ≠ 0) ∧ ∃ x : X, ∀ n, f n x ≠ 0 := by
  let f : ℕ → ℝ →L[ℝ] ℝ := fun n ↦ ((n : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ
  have hf0 (n : ℕ) : f n ≠ 0 := by
    intro h0
    have h1 : f n (1 : ℝ) = 0 := by rw [h0]; rfl
    simp only [f, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1
    linarith
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f, hf0, exists_forall_clm_apply_ne_zero_of_baireSpace hf0⟩

/-- Positive witness on `ℝ`: the complementary indicator `x ↦ if x = 0 then 0 else 1` is of
Baire class one. -/
theorem isBaireClassOne_ite_eq_zero :
    IsBaireClassOne (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) := by
  have heq : (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) =
      fun x : ℝ ↦ (1 : ℝ) - indicator {(0 : ℝ)} (1 : ℝ → ℝ) x := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [heq]
  exact isBaireClassOne_const.sub isBaireClassOne_indicator_singleton_zero

/-- The map `x ↦ if x = 0 then 0 else 1` on `ℝ` is discontinuous at `0`, hence not continuous. -/
theorem not_continuous_ite_eq_zero :
    ¬ Continuous (fun x : ℝ ↦ if x = 0 then (0 : ℝ) else 1) := by
  intro hc
  have heq : indicator {(0 : ℝ)} (1 : ℝ → ℝ) =
      fun x : ℝ ↦ (1 : ℝ) - if x = 0 then (0 : ℝ) else 1 := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  exact not_continuous_indicator_singleton_zero (heq ▸ continuous_const.sub hc)

/-- Positive `[Nontrivial]` non-continuous witness for maximum attainment on `ℝ`:
`x ↦ if x = 0 then 0 else 1` is non-continuous, Baire class one, ultrametric, and nonzero
scale-invariant, hence bounded above and attaining its global maximum on `ℝ`. -/
theorem exists_nontrivial_isMaxOn_univ_ite_eq_zero_real :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : TopologicalSpace X)
      (_ : IsTopologicalAddGroup X) (_ : ContinuousSMul ℝ X) (_ : BaireSpace X) (_ : Nontrivial X)
      (A : X → ℝ),
      IsBaireClassOne A ∧ ¬ Continuous A ∧
      (∀ x y, A (x - y) ≤ max (A x) (A y)) ∧
      (∀ (c : ℝ) (x : X), c ≠ 0 → A (c • x) = A x) ∧
      BddAbove (Set.range A) ∧ ∃ x₀ : X, IsMaxOn A Set.univ x₀ := by
  let A : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
  have hsub (x y : ℝ) : A (x - y) ≤ max (A x) (A y) := by
    by_cases hxy : x - y = 0
    · simp only [A, hxy, ↓reduceIte]
      exact le_max_iff.2 (Or.inl (by by_cases hx : x = 0 <;> simp [hx]))
    · have hne : x ≠ 0 ∨ y ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hxy (by simp [hboth.1, hboth.2])
      rcases hne with hx | hy
      · have hAx : A x = 1 := by simp [A, hx]
        calc
          A (x - y) ≤ 1 := by by_cases h : x - y = 0 <;> simp [A, h]
          _ = A x := hAx.symm
          _ ≤ max (A x) (A y) := le_max_left _ _
      · have hAy : A y = 1 := by simp [A, hy]
        calc
          A (x - y) ≤ 1 := by by_cases h : x - y = 0 <;> simp [A, h]
          _ = A y := hAy.symm
          _ ≤ max (A x) (A y) := le_max_right _ _
  have hscale (c x : ℝ) (hc : c ≠ 0) : A (c • x) = A x := by
    simp [A, smul_eq_mul, mul_eq_zero, hc]
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, A, isBaireClassOne_ite_eq_zero, not_continuous_ite_eq_zero,
    hsub, hscale,
    bddAbove_range_of_isBaireClassOne_sub_le_max isBaireClassOne_ite_eq_zero hsub hscale,
    exists_isMaxOn_univ_of_isBaireClassOne_sub_le_max isBaireClassOne_ite_eq_zero hsub hscale⟩

end Witnesses

end
