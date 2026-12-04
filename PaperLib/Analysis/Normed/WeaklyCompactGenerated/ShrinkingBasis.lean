module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Biorthogonal
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Shrinking Markushevich Bases and Markushevich's Separable-Dual Theorem

This module develops the theory of *shrinking Markushevich bases* in seminormed and Banach spaces
and proves Markushevich's existence and characterization theorem for separable normed spaces with
separable continuous dual:

1. **Shrinking Markushevich bases (`PaperLib.NormedSpace.IsShrinkingMarkushevichSystem`)**: a
   continuous biorthogonal system `(x, f)` in a seminormed `𝕜`-space `E` is a shrinking
   Markushevich basis if `(x, f)` is a Markushevich basis (`NormedSpace.IsMarkushevichBasis x f`)
   and the dual family `f : ι → StrongDual 𝕜 E` is fundamental in the norm topology of
   `StrongDual 𝕜 E` (`NormedSpace.IsFundamental 𝕜 f`). Over spaces with separating dual,
   fundamentality of `f` automatically implies `NormedSpace.IsTotalDual f`, and for classical
   `SchauderBasis` structures the property coincides with `SchauderBasis.IsShrinking`.
2. **Countable evaluation support and dual separability**: if `(x, f)` is a shrinking Markushevich
   basis, then for every `g : StrongDual 𝕜 E` the support `{j : ι | g (x j) ≠ 0}` is countable
   (`PaperLib.NormedSpace.IsShrinkingMarkushevichSystem.countable_support_eval`), and whenever
   `𝕜` is separable and either `ι` is countable or `E` is separable, `StrongDual 𝕜 E` is
   separable.
3. **Markushevich's theorem for separable spaces with separable dual**
   (`PaperLib.NormedSpace.exists_isShrinkingMarkushevichSystem_of_separableSpace`): every separable
   normed space `E` over `[RCLike 𝕜]` whose strong dual `StrongDual 𝕜 E` is separable admits a
   countable shrinking Markushevich basis indexed in `E`'s universe, built via finite coordinate
   bases in the finite-dimensional case and an alternating primal/dual Gram–Schmidt–Hahn–Banach
   biorthogonal recursion in the infinite-dimensional case. Consequently, a separable normed space
   over `[RCLike 𝕜]` admits a shrinking Markushevich basis if and only if its strong dual is
   separable
   (`PaperLib.NormedSpace.exists_isShrinkingMarkushevichSystem_iff_separableSpace_strongDual`).
4. **Canonical sequence-space witnesses**: on any discrete index type `ι`, the unit coordinate
   system of `C₀(ι, 𝕜)` (and concretely non-reflexive `C₀(ℕ, ℝ)`) is a shrinking Markushevich
   basis, as is the coordinate system of reflexive `ℓᵖ(ι, 𝕜)` for `1 < p < ∞`, whereas on
   `ℓ¹(ℕ, ℝ)` the coordinate system is a non-shrinking Markushevich basis and `ℓ¹(ℕ, ℝ)` admits no
   shrinking Markushevich basis over any index type.

## Main declarations

- `PaperLib.NormedSpace.IsShrinkingMarkushevichSystem`,
  `PaperLib.NormedSpace.isShrinkingMarkushevichSystem_iff`,
  `PaperLib.NormedSpace.IsShrinkingMarkushevichSystem.isMarkushevichBasis`,
  `PaperLib.NormedSpace.IsShrinkingMarkushevichSystem.isFundamental_dual`,
  `PaperLib.NormedSpace.IsShrinkingMarkushevichSystem.comp_equiv`,
  `PaperLib.NormedSpace.IsShrinkingMarkushevichSystem.map_continuousLinearEquiv`.
- `PaperLib.NormedSpace.IsFundamental.isTotalDual`,
  `PaperLib.NormedSpace.isShrinkingMarkushevichSystem_iff_of_separatingDual`,
  `PaperLib.NormedSpace.isShrinkingMarkushevichSystem_schauderBasis_iff`.
- `PaperLib.NormedSpace.IsShrinkingMarkushevichSystem.countable_support_eval`,
  `PaperLib.NormedSpace.IsShrinkingMarkushevichSystem.separableSpace_strongDual_of_countable`,
  `PaperLib.NormedSpace.IsShrinkingMarkushevichSystem.separableSpace_strongDual_of_separableSpace`.
- `PaperLib.NormedSpace.exists_isShrinkingMarkushevichSystem_of_separableSpace`,
  `PaperLib.NormedSpace.exists_isShrinkingMarkushevichSystem_iff_separableSpace_strongDual`.
- `PaperLib.ZeroAtInftyContinuousMap.isShrinkingMarkushevichSystem_single_evalCLM`,
  `PaperLib.ZeroAtInftyContinuousMap.isShrinkingMarkushevichSystem_single_evalCLM_nat_real`,
  `PaperLib.ZeroAtInftyContinuousMap.isShrinkingMarkushevichSystem_and_not_refl_nat_real`.
- `PaperLib.lp.isMarkushevichBasis_single_evalCLM`,
  `PaperLib.lp.isShrinkingMarkushevichSystem_single_evalCLM`,
  `PaperLib.lp.not_isShrinkingMarkushevichSystem_single_evalCLM_one`,
  `PaperLib.lp.isMarkushevichBasis_not_isShrinkingMarkushevichSystem_one_real`,
  `PaperLib.lp.forall_not_isShrinkingMarkushevichSystem_one`,
  `PaperLib.lp.not_exists_isShrinkingMarkushevichSystem_one_real`.
-/

public section

open Filter Function Set Topology
open scoped ENNReal ZeroAtInfty

namespace PaperLib

/-! ### Definition, Permanence, and Countable Support of Shrinking Markushevich Bases -/

namespace NormedSpace

open _root_.NormedSpace

section Defs

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [_root_.NormedSpace 𝕜 E]

/-- A continuous biorthogonal system `(x, f)` in a seminormed `𝕜`-space `E` is a **shrinking
Markushevich basis** if `(x, f)` is a Markushevich basis of `E` and the coordinate functionals
`f : ι → StrongDual 𝕜 E` have norm-dense linear span in `StrongDual 𝕜 E`
(`IsFundamental 𝕜 f`). -/
def IsShrinkingMarkushevichSystem (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  IsMarkushevichBasis x f ∧ IsFundamental 𝕜 f

@[grind =]
theorem isShrinkingMarkushevichSystem_iff {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsShrinkingMarkushevichSystem x f ↔ IsMarkushevichBasis x f ∧ IsFundamental 𝕜 f := by
  unfold IsShrinkingMarkushevichSystem
  rfl

/-- Underlying Markushevich-basis property of a shrinking Markushevich basis. -/
theorem IsShrinkingMarkushevichSystem.isMarkushevichBasis
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichSystem x f) :
    IsMarkushevichBasis x f :=
  (isShrinkingMarkushevichSystem_iff.mp h).1

/-- Norm-density (`IsFundamental 𝕜 f`) of the dual family of a shrinking Markushevich basis. -/
theorem IsShrinkingMarkushevichSystem.isFundamental_dual
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichSystem x f) :
    IsFundamental 𝕜 f :=
  (isShrinkingMarkushevichSystem_iff.mp h).2

/-- Underlying continuous biorthogonality of a shrinking Markushevich basis. -/
theorem IsShrinkingMarkushevichSystem.isBiorthogonal
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichSystem x f) :
    IsBiorthogonal x f := h.isMarkushevichBasis.isBiorthogonal

/-- Norm-density (`IsFundamental 𝕜 x`) of the primal family of a shrinking Markushevich basis. -/
theorem IsShrinkingMarkushevichSystem.isFundamental
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichSystem x f) :
    IsFundamental 𝕜 x := h.isMarkushevichBasis.isFundamental

/-- Point-separating totality (`IsTotalDual f`) of the dual family of a shrinking Markushevich
basis. -/
theorem IsShrinkingMarkushevichSystem.isTotalDual
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichSystem x f) :
    IsTotalDual f := h.isMarkushevichBasis.isTotalDual

/-- For any shrinking Markushevich basis `(x, f)` and any continuous linear functional
`g : StrongDual 𝕜 E`, the set of indices `{j : ι | g (x j) ≠ 0}` is countable. -/
theorem IsShrinkingMarkushevichSystem.countable_support_eval
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichSystem x f)
    (g : StrongDual 𝕜 E) : {j : ι | g (x j) ≠ 0}.Countable := by
  have hfin : ∀ ψ ∈ Submodule.span 𝕜 (Set.range f), {j : ι | ψ (x j) ≠ 0}.Finite := by
    intro ψ hψ
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hψ
    refine c.support.finite_toSet.subset fun j hj ↦ ?_
    by_contra hjc
    apply hj
    rw [Finsupp.sum, sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := fun heq ↦ hjc (heq ▸ hi)
    rw [smul_apply, h.isBiorthogonal.apply_ne hij, smul_zero]
  have hdense : Dense (Submodule.span 𝕜 (Set.range f) : Set (StrongDual 𝕜 E)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (isFundamental_iff.mp h.isFundamental_dual)
  have hex : ∀ n : ℕ, ∃ ψ ∈ Submodule.span 𝕜 (Set.range f),
      dist g ψ < ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦
    Metric.mem_closure_iff.mp (hdense g) (((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)
  choose ψ hψ_mem hψ_dist using hex
  refine (Set.countable_iUnion fun n ↦ (hfin (ψ n) (hψ_mem n)).countable).mono fun j hj ↦ ?_
  have hgj_pos : 0 < ‖g (x j)‖ := norm_pos_iff.mpr hj
  have hxj_pos : 0 < ‖x j‖ := h.isBiorthogonal.norm_pos_left j
  obtain ⟨n, hn⟩ := exists_nat_gt (‖x j‖ / ‖g (x j)‖)
  have hn_lt : ‖x j‖ / ‖g (x j)‖ < ((n + 1 : ℕ) : ℝ) := by
    exact hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  have hbound : ‖(g - ψ n) (x j)‖ < ‖g (x j)‖ := by
    have h1 : ‖g - ψ n‖ < ((n + 1 : ℕ) : ℝ)⁻¹ := by simpa [dist_eq_norm] using hψ_dist n
    have h2 : ((n + 1 : ℕ) : ℝ)⁻¹ * ‖x j‖ < ‖g (x j)‖ := by
      rw [inv_mul_lt_iff₀ (by positivity)]
      exact (div_lt_iff₀ hgj_pos).mp hn_lt
    exact ((g - ψ n).le_opNorm (x j)).trans_lt
      ((mul_lt_mul_of_pos_right h1 hxj_pos).trans h2)
  refine Set.mem_iUnion.mpr ⟨n, fun h0 ↦ ?_⟩
  simp only [sub_apply, h0, sub_zero] at hbound
  exact hbound.false

end Defs

section EquivTransfer

variable {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [_root_.NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [_root_.NormedSpace 𝕜 F]

private lemma isFundamental_comp_equiv {x : ι → E} (hx : IsFundamental 𝕜 x) (σ : κ ≃ ι) :
    IsFundamental 𝕜 (x ∘ σ) := by
  rw [isFundamental_iff, σ.surjective.range_comp x]
  exact isFundamental_iff.mp hx

private lemma isFundamental_map_surjective {x : ι → E} (hx : IsFundamental 𝕜 x)
    {T : E →L[𝕜] F} (hT : Surjective T) : IsFundamental 𝕜 (fun i ↦ T (x i)) := by
  rw [isFundamental_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
  have hdense : Dense (Submodule.span 𝕜 (Set.range x) : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (isFundamental_iff.mp hx)
  have hrange : Set.range (fun i ↦ T (x i)) = T '' Set.range x := Set.range_comp T x
  rw [hrange]
  exact (hT.denseRange.dense_image T.continuous hdense).mono
    (Submodule.image_span_subset_span T.toLinearMap _)

/-- Reindexing a Markushevich basis along an equivalence `σ : κ ≃ ι` preserves the
Markushevich-basis property. -/
theorem IsMarkushevichBasis.comp_equiv {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsMarkushevichBasis x f) (σ : κ ≃ ι) :
    IsMarkushevichBasis (x ∘ σ) (f ∘ σ) := by
  rw [isMarkushevichBasis_iff]
  refine ⟨h.isBiorthogonal.comp_injective σ.injective,
    isFundamental_comp_equiv h.isFundamental σ, isTotalDual_iff.mpr fun v hv ↦ ?_⟩
  exact isTotalDual_iff.mp h.isTotalDual v fun i ↦ by simpa using hv (σ.symm i)

/-- Reindexing a shrinking Markushevich basis along an equivalence `σ : κ ≃ ι` preserves the
shrinking Markushevich-basis property. -/
theorem IsShrinkingMarkushevichSystem.comp_equiv {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsShrinkingMarkushevichSystem x f) (σ : κ ≃ ι) :
    IsShrinkingMarkushevichSystem (x ∘ σ) (f ∘ σ) :=
  isShrinkingMarkushevichSystem_iff.mpr
    ⟨IsMarkushevichBasis.comp_equiv h.isMarkushevichBasis σ,
      isFundamental_comp_equiv h.isFundamental_dual σ⟩

/-- Transporting a Markushevich basis `(x, f)` of `E` along a continuous linear equivalence
`e : E ≃L[𝕜] F` produces a Markushevich basis of `F`. -/
theorem IsMarkushevichBasis.map_continuousLinearEquiv {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsMarkushevichBasis x f) (e : E ≃L[𝕜] F) :
    IsMarkushevichBasis (fun i ↦ e (x i)) (fun i ↦ (f i).comp (e.symm : F →L[𝕜] E)) := by
  rw [isMarkushevichBasis_iff]
  refine ⟨isBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    isFundamental_map_surjective (T := (e : E →L[𝕜] F)) h.isFundamental e.surjective,
    isTotalDual_iff.mpr fun w hw ↦ ?_⟩
  · simp [h.isBiorthogonal.apply_same i]
  · simp [h.isBiorthogonal.apply_ne hij]
  · have h0 : e.symm w = 0 :=
      isTotalDual_iff.mp h.isTotalDual (e.symm w) fun i ↦ by simpa using hw i
    simpa using congrArg e h0

/-- Transporting a shrinking Markushevich basis `(x, f)` of `E` along a continuous linear
equivalence `e : E ≃L[𝕜] F` produces a shrinking Markushevich basis of `F`. -/
theorem IsShrinkingMarkushevichSystem.map_continuousLinearEquiv
    {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsShrinkingMarkushevichSystem x f) (e : E ≃L[𝕜] F) :
    IsShrinkingMarkushevichSystem (fun i ↦ e (x i)) (fun i ↦ (f i).comp (e.symm : F →L[𝕜] E)) := by
  refine isShrinkingMarkushevichSystem_iff.mpr
    ⟨IsMarkushevichBasis.map_continuousLinearEquiv h.isMarkushevichBasis e, ?_⟩
  let T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 F :=
    ContinuousLinearMap.precomp 𝕜 (e.symm : F →L[𝕜] E)
  have hT_surj : Surjective T := fun ψ ↦ ⟨ψ.comp (e : E →L[𝕜] F), by ext y; simp [T]⟩
  exact isFundamental_map_surjective h.isFundamental_dual hT_surj

end EquivTransfer

section SeparatingAndSchauder

/-- In any seminormed `𝕜`-space with separating continuous dual (`[SeparatingDual 𝕜 E]`), every
norm-fundamental dual family `f : ι → StrongDual 𝕜 E` separates points of `E`. -/
theorem IsFundamental.isTotalDual {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [_root_.NormedSpace 𝕜 E] [SeparatingDual 𝕜 E]
    {f : ι → StrongDual 𝕜 E} (hf : IsFundamental 𝕜 f) : IsTotalDual f := by
  rw [isTotalDual_iff]
  intro v hv
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := 𝕜) v).mpr fun ψ ↦ ?_
  let ev : StrongDual 𝕜 E →L[𝕜] 𝕜 := ContinuousLinearMap.apply 𝕜 𝕜 v
  have hle : Submodule.span 𝕜 (Set.range f) ≤ LinearMap.ker (ev : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv i
  have htop : ψ ∈ (Submodule.span 𝕜 (Set.range f)).topologicalClosure := by
    rw [isFundamental_iff.mp hf]
    trivial
  exact Submodule.topologicalClosure_minimal _ hle ev.isClosed_ker htop

/-- When `E` has separating continuous dual, `(x, f)` is a shrinking Markushevich basis if and only
if it is biorthogonal and both `x` and `f` have dense linear spans. -/
theorem isShrinkingMarkushevichSystem_iff_of_separatingDual {𝕜 E ι : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [_root_.NormedSpace 𝕜 E]
    [SeparatingDual 𝕜 E] {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsShrinkingMarkushevichSystem x f ↔
      IsBiorthogonal x f ∧ IsFundamental 𝕜 x ∧ IsFundamental 𝕜 f := by
  rw [isShrinkingMarkushevichSystem_iff, isMarkushevichBasis_iff]
  exact ⟨fun ⟨⟨hb, hx, _⟩, hf⟩ ↦ ⟨hb, hx, hf⟩,
    fun ⟨hb, hx, hf⟩ ↦ ⟨⟨hb, hx, IsFundamental.isTotalDual hf⟩, hf⟩⟩

/-- For any classical `SchauderBasis` `b` of a normed space `E`, `(b, b.coord)` is a shrinking
Markushevich basis if and only if `b` is shrinking (`b.IsShrinking`). -/
theorem isShrinkingMarkushevichSystem_schauderBasis_iff {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [_root_.NormedSpace 𝕜 E]
    (b : SchauderBasis 𝕜 E) :
    IsShrinkingMarkushevichSystem b b.coord ↔ b.IsShrinking := by
  rw [isShrinkingMarkushevichSystem_iff, b.isShrinking_iff, ← isFundamental_iff]
  exact ⟨fun h ↦ h.2, fun hf ↦ ⟨b.isMarkushevichBasis, hf⟩⟩

/-- If `𝕜` is separable and `(x, f)` is a shrinking Markushevich basis indexed by a countable type
`ι`, then `StrongDual 𝕜 E` is separable. -/
theorem IsShrinkingMarkushevichSystem.separableSpace_strongDual_of_countable
    {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace.SeparableSpace 𝕜]
    [SeminormedAddCommGroup E] [_root_.NormedSpace 𝕜 E] [Countable ι]
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichSystem x f) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  have hsep : TopologicalSpace.IsSeparable
      (Submodule.span 𝕜 (Set.range f) : Set (StrongDual 𝕜 E)) :=
    (Set.countable_range f).isSeparable.span
  have hcl : closure (Submodule.span 𝕜 (Set.range f) : Set (StrongDual 𝕜 E)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, isFundamental_iff.mp h.isFundamental_dual,
      Submodule.top_coe]
  exact TopologicalSpace.isSeparable_univ_iff.mp (hcl ▸ hsep.closure)

/-- If `𝕜` and `E` are separable and `E` admits a shrinking Markushevich basis `(x, f)` over any
index type `ι`, then `StrongDual 𝕜 E` is separable (as `ι` is automatically countable). -/
theorem IsShrinkingMarkushevichSystem.separableSpace_strongDual_of_separableSpace
    {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace.SeparableSpace 𝕜]
    [SeminormedAddCommGroup E] [_root_.NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsShrinkingMarkushevichSystem x f) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  have : Countable ι := h.isBiorthogonal.countable_of_separableSpace
  exact h.separableSpace_strongDual_of_countable

end SeparatingAndSchauder

/-! ### Markushevich's Theorem for Separable Normed Spaces with Separable Strong Dual -/

section MarkushevichConstruction

private structure BiorthogonalPrefix (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [_root_.NormedSpace 𝕜 E] (m : ℕ) where
  u : Fin m → E
  g : Fin m → StrongDual 𝕜 E
  biorth : IsBiorthogonal u g

section PrefixHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [_root_.NormedSpace 𝕜 E]

private noncomputable def BiorthogonalPrefix.proj {m : ℕ} (P : BiorthogonalPrefix 𝕜 E m) :
    E →L[𝕜] E :=
  ∑ i : Fin m, (P.g i).smulRight (P.u i)

private lemma BiorthogonalPrefix.proj_apply {m : ℕ} (P : BiorthogonalPrefix 𝕜 E m) (x : E) :
    P.proj x = ∑ i : Fin m, P.g i x • P.u i := by
  simp [BiorthogonalPrefix.proj]

private lemma BiorthogonalPrefix.proj_mem_span {m : ℕ} (P : BiorthogonalPrefix 𝕜 E m) (x : E) :
    P.proj x ∈ Submodule.span 𝕜 (Set.range P.u) := by
  rw [P.proj_apply]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private lemma BiorthogonalPrefix.g_proj {m : ℕ} (P : BiorthogonalPrefix 𝕜 E m)
    (i : Fin m) (x : E) : P.g i (P.proj x) = P.g i x := by
  rw [P.proj_apply, map_sum, Finset.sum_eq_single i]
  · rw [map_smul, P.biorth.apply_same i, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [map_smul, P.biorth.apply_ne hji.symm, smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma BiorthogonalPrefix.proj_u {m : ℕ} (P : BiorthogonalPrefix 𝕜 E m) (j : Fin m) :
    P.proj (P.u j) = P.u j := by
  rw [P.proj_apply, Finset.sum_eq_single j]
  · rw [P.biorth.apply_same j, one_smul]
  · intro i _ hij
    rw [P.biorth.apply_ne hij, zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma BiorthogonalPrefix.comp_proj_eq_sum {m : ℕ} (P : BiorthogonalPrefix 𝕜 E m)
    (φ : StrongDual 𝕜 E) : φ.comp P.proj = ∑ i : Fin m, φ (P.u i) • P.g i := by
  ext x
  simp [P.proj_apply, map_sum, mul_comm]

private lemma BiorthogonalPrefix.comp_proj_mem_span {m : ℕ} (P : BiorthogonalPrefix 𝕜 E m)
    (φ : StrongDual 𝕜 E) : φ.comp P.proj ∈ Submodule.span 𝕜 (Set.range P.g) := by
  rw [P.comp_proj_eq_sum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private lemma BiorthogonalPrefix.snoc_isBiorthogonal {m : ℕ} (P : BiorthogonalPrefix 𝕜 E m)
    {u_new : E} {g_new : StrongDual 𝕜 E} (hdiag : g_new u_new = 1)
    (hg_u : ∀ i : Fin m, P.g i u_new = 0) (hu_g : ∀ i : Fin m, g_new (P.u i) = 0) :
    IsBiorthogonal (Fin.snoc P.u u_new) (Fin.snoc P.g g_new) := by
  refine isBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa using hdiag
    · simpa using P.biorth.apply_same k
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> refine Fin.lastCases ?_ (fun l ↦ ?_) j <;>
      intro hij
    · exact absurd rfl hij
    · simpa using hu_g l
    · simpa using hg_u k
    · have hkl : k ≠ l := fun h ↦ hij (congrArg Fin.castSucc h)
      simpa using P.biorth.apply_ne hkl

private lemma exists_not_mem_span_u (hinf : ¬ FiniteDimensional 𝕜 E) {m : ℕ}
    (P : BiorthogonalPrefix 𝕜 E m) :
    ∃ w : E, w ∉ Submodule.span 𝕜 (Set.range P.u) := by
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range P.u)
  have : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range P.u)
  by_contra! hall
  have htop : U = ⊤ := Submodule.eq_top_iff'.mpr hall
  exact hinf (Module.Finite.equiv (LinearEquiv.ofTop U htop))

private lemma primalStep_exists (hinf : ¬ FiniteDimensional 𝕜 E) {m : ℕ}
    (P : BiorthogonalPrefix 𝕜 E m) (target : E) :
    ∃ P' : BiorthogonalPrefix 𝕜 E (m + 1),
      (∀ i : Fin m, P'.u i.castSucc = P.u i ∧ P'.g i.castSucc = P.g i) ∧
      target ∈ Submodule.span 𝕜 (Set.range P'.u) := by
  classical
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range P.u)
  have : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range P.u)
  obtain ⟨w₀, hw₀⟩ := exists_not_mem_span_u hinf P
  let w : E := if target ∈ U then w₀ else target
  have hw : w ∉ U := by
    dsimp only [w]
    split_ifs with ht
    · exact hw₀
    · exact ht
  let u_new : E := w - P.proj w
  have hu_new_not_mem : u_new ∉ U := fun hmem ↦
    hw (by simpa [u_new] using U.add_mem hmem (P.proj_mem_span w))
  obtain ⟨g_new, hg_zero, hg_one⟩ :=
    Submodule.exists_dual_forall_mem_eq_zero_eq_one U.isClosed_of_finiteDimensional hu_new_not_mem
  have hg_u : ∀ i : Fin m, P.g i u_new = 0 := fun i ↦ by
    simp [u_new, map_sub, P.g_proj i w]
  have hu_g : ∀ i : Fin m, g_new (P.u i) = 0 := fun i ↦
    hg_zero (P.u i) (Submodule.subset_span (Set.mem_range_self i))
  let P' : BiorthogonalPrefix 𝕜 E (m + 1) :=
    ⟨Fin.snoc P.u u_new, Fin.snoc P.g g_new, P.snoc_isBiorthogonal hg_one hg_u hu_g⟩
  have hsub : U ≤ Submodule.span 𝕜 (Set.range P'.u) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, by simp [P']⟩
  have hu_mem : u_new ∈ Submodule.span 𝕜 (Set.range P'.u) :=
    Submodule.subset_span ⟨Fin.last m, by simp [P']⟩
  refine ⟨P', fun i ↦ by simp [P'], ?_⟩
  by_cases ht : target ∈ U
  · exact hsub ht
  · have htw : target = u_new + P.proj w := by simp [w, ht, u_new]
    rw [htw]
    exact Submodule.add_mem _ hu_mem (hsub (P.proj_mem_span w))

private lemma exists_not_mem_span_g (hinf : ¬ FiniteDimensional 𝕜 E) {m : ℕ}
    (P : BiorthogonalPrefix 𝕜 E m) :
    ∃ ψ : StrongDual 𝕜 E, ψ ∉ Submodule.span 𝕜 (Set.range P.g) := by
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range P.u)
  have : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range P.u)
  obtain ⟨x₀, hx₀⟩ := exists_not_mem_span_u hinf P
  obtain ⟨ψ, hψ_zero, hψ_one⟩ :=
    Submodule.exists_dual_forall_mem_eq_zero_eq_one U.isClosed_of_finiteDimensional hx₀
  refine ⟨ψ, fun hmem ↦ ?_⟩
  have hfix : ∀ φ ∈ Submodule.span 𝕜 (Set.range P.g), φ.comp P.proj = φ := by
    intro φ hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨i, rfl⟩
      ext x
      exact P.g_proj i x
    · ext x
      simp
    · intro φ₁ φ₂ _ _ h₁ h₂
      ext x
      simpa using congrArg₂ (· + ·) (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ x)
    · intro c φ₁ _ h₁
      ext x
      simpa using congrArg (c • ·) (DFunLike.congr_fun h₁ x)
  have h1 : ψ x₀ = ψ (P.proj x₀) := by
    simpa using (DFunLike.congr_fun (hfix ψ hmem) x₀).symm
  have h0 : ψ (P.proj x₀) = 0 := hψ_zero (P.proj x₀) (P.proj_mem_span x₀)
  exact one_ne_zero (hψ_one.symm.trans (h1.trans h0))

private lemma dualStep_exists (hinf : ¬ FiniteDimensional 𝕜 E) {m : ℕ}
    (P : BiorthogonalPrefix 𝕜 E m) (target : StrongDual 𝕜 E) :
    ∃ P' : BiorthogonalPrefix 𝕜 E (m + 1),
      (∀ i : Fin m, P'.u i.castSucc = P.u i ∧ P'.g i.castSucc = P.g i) ∧
      target ∈ Submodule.span 𝕜 (Set.range P'.g) := by
  classical
  let G : Submodule 𝕜 (StrongDual 𝕜 E) := Submodule.span 𝕜 (Set.range P.g)
  obtain ⟨ψ₀, hψ₀⟩ := exists_not_mem_span_g hinf P
  let φ : StrongDual 𝕜 E := if target ∈ G then ψ₀ else target
  have hφ : φ ∉ G := by
    dsimp only [φ]
    split_ifs with ht
    · exact hψ₀
    · exact ht
  let g_new : StrongDual 𝕜 E := φ - φ.comp P.proj
  have hg_new_ne : g_new ≠ 0 := fun h0 ↦
    hφ ((sub_eq_zero.mp h0).symm ▸ P.comp_proj_mem_span φ)
  have hex_z : ∃ z : E, g_new z ≠ 0 := by
    by_contra! hall
    exact hg_new_ne (ContinuousLinearMap.ext hall)
  obtain ⟨z, hz⟩ := hex_z
  have hu_g : ∀ i : Fin m, g_new (P.u i) = 0 := fun i ↦ by
    simp [g_new, P.proj_u i]
  have hker_U : ∀ y ∈ Submodule.span 𝕜 (Set.range P.u), g_new y = 0 := by
    intro y hy
    have hle : Submodule.span 𝕜 (Set.range P.u) ≤ LinearMap.ker (g_new : E →ₗ[𝕜] 𝕜) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hu_g i
    exact hle hy
  let z' : E := z - P.proj z
  have hz' : g_new z' ≠ 0 := by
    have h0 : g_new (P.proj z) = 0 := hker_U (P.proj z) (P.proj_mem_span z)
    simpa [z', map_sub, h0] using hz
  let u_new : E := (g_new z')⁻¹ • z'
  have hdiag : g_new u_new = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz']
  have hg_u : ∀ i : Fin m, P.g i u_new = 0 := fun i ↦ by
    simp [u_new, z', map_smul, map_sub, P.g_proj i z]
  let P' : BiorthogonalPrefix 𝕜 E (m + 1) :=
    ⟨Fin.snoc P.u u_new, Fin.snoc P.g g_new, P.snoc_isBiorthogonal hdiag hg_u hu_g⟩
  have hsub : G ≤ Submodule.span 𝕜 (Set.range P'.g) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, by simp [P']⟩
  have hg_mem : g_new ∈ Submodule.span 𝕜 (Set.range P'.g) :=
    Submodule.subset_span ⟨Fin.last m, by simp [P']⟩
  refine ⟨P', fun i ↦ by simp [P'], ?_⟩
  by_cases ht : target ∈ G
  · exact hsub ht
  · have htφ : target = g_new + φ.comp P.proj := by simp [φ, ht, g_new]
    rw [htφ]
    exact Submodule.add_mem _ hg_mem (hsub (P.comp_proj_mem_span φ))

private lemma exists_nat_isShrinkingMarkushevichSystem_of_not_finiteDimensional
    (hinf : ¬ FiniteDimensional 𝕜 E)
    [TopologicalSpace.SeparableSpace E]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)] :
    ∃ (x : ℕ → E) (f : ℕ → StrongDual 𝕜 E), IsShrinkingMarkushevichSystem x f := by
  classical
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq E
  obtain ⟨h, hh⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 E)
  let P0 : BiorthogonalPrefix 𝕜 E 0 :=
    ⟨Fin.elim0, Fin.elim0, isBiorthogonal_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  let step : ∀ m : ℕ, BiorthogonalPrefix 𝕜 E m → BiorthogonalPrefix 𝕜 E (m + 1) :=
    fun m P ↦
      if Even m then Classical.choose (primalStep_exists hinf P (v (m / 2)))
      else Classical.choose (dualStep_exists hinf P (h (m / 2)))
  let seq : ∀ m : ℕ, BiorthogonalPrefix 𝕜 E m := Nat.rec P0 step
  have hcoh : ∀ m : ℕ, ∀ i : Fin m,
      (seq (m + 1)).u i.castSucc = (seq m).u i ∧ (seq (m + 1)).g i.castSucc = (seq m).g i := by
    intro m i
    change (step m (seq m)).u i.castSucc = (seq m).u i ∧
      (step m (seq m)).g i.castSucc = (seq m).g i
    by_cases hm : Even m
    · simp only [step, hm, ↓reduceIte]
      exact (Classical.choose_spec (primalStep_exists hinf (seq m) (v (m / 2)))).1 i
    · simp only [step, hm, ↓reduceIte]
      exact (Classical.choose_spec (dualStep_exists hinf (seq m) (h (m / 2)))).1 i
  let x : ℕ → E := fun k ↦ (seq (k + 1)).u (Fin.last k)
  let f : ℕ → StrongDual 𝕜 E := fun k ↦ (seq (k + 1)).g (Fin.last k)
  have hprefix : ∀ (m k : ℕ) (hk : k < m),
      (seq m).u ⟨k, hk⟩ = x k ∧ (seq m).g ⟨k, hk⟩ = f k := by
    intro m
    induction m with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ m ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · have hcast : (⟨k, hk⟩ : Fin (m + 1)) = (⟨k, hlt⟩ : Fin m).castSucc := rfl
        rw [hcast, (hcoh m ⟨k, hlt⟩).1, (hcoh m ⟨k, hlt⟩).2]
        exact ih k hlt
      · exact ⟨rfl, rfl⟩
  have hbio : IsBiorthogonal x f := by
    refine isBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · exact (seq (i + 1)).biorth.apply_same (Fin.last i)
    · let M : ℕ := max i j + 1
      have hi : i < M := Nat.lt_succ_of_le (le_max_left i j)
      have hj : j < M := Nat.lt_succ_of_le (le_max_right i j)
      have hij' : (⟨i, hi⟩ : Fin M) ≠ ⟨j, hj⟩ := fun heq ↦ hij (Fin.ext_iff.mp heq)
      rw [← (hprefix M i hi).2, ← (hprefix M j hj).1]
      exact (seq M).biorth.apply_ne hij'
  have hrange_u : ∀ m : ℕ, Set.range (seq m).u ⊆ Set.range x := by
    rintro m _ ⟨⟨k, hk⟩, rfl⟩
    exact ⟨k, (hprefix m k hk).1.symm⟩
  have hrange_g : ∀ m : ℕ, Set.range (seq m).g ⊆ Set.range f := by
    rintro m _ ⟨⟨k, hk⟩, rfl⟩
    exact ⟨k, (hprefix m k hk).2.symm⟩
  have hv_mem : ∀ n : ℕ, v n ∈ Submodule.span 𝕜 (Set.range x) := by
    intro n
    have hm : Even (2 * n) := even_two_mul n
    have hdiv : (2 * n) / 2 = n := by omega
    have hstep : seq (2 * n + 1) =
        Classical.choose (primalStep_exists hinf (seq (2 * n)) (v ((2 * n) / 2))) := by
      simp [seq, step, hm]
    have hspec :=
      (Classical.choose_spec (primalStep_exists hinf (seq (2 * n)) (v ((2 * n) / 2)))).2
    rw [← hstep, hdiv] at hspec
    exact Submodule.span_mono (hrange_u (2 * n + 1)) hspec
  have hh_mem : ∀ n : ℕ, h n ∈ Submodule.span 𝕜 (Set.range f) := by
    intro n
    have hm : ¬ Even (2 * n + 1) := fun ⟨k, hk⟩ ↦ by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    have hstep : seq (2 * n + 2) =
        Classical.choose (dualStep_exists hinf (seq (2 * n + 1)) (h ((2 * n + 1) / 2))) := by
      simp [seq, step, hm]
    have hspec :=
      (Classical.choose_spec (dualStep_exists hinf (seq (2 * n + 1)) (h ((2 * n + 1) / 2)))).2
    rw [← hstep, hdiv] at hspec
    exact Submodule.span_mono (hrange_g (2 * n + 2)) hspec
  have hfund_x : IsFundamental 𝕜 x := by
    rw [isFundamental_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact hv.mono (Set.range_subset_iff.mpr hv_mem)
  have hfund_f : IsFundamental 𝕜 f := by
    rw [isFundamental_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact hh.mono (Set.range_subset_iff.mpr hh_mem)
  exact ⟨x, f, isShrinkingMarkushevichSystem_iff_of_separatingDual.mpr ⟨hbio, hfund_x, hfund_f⟩⟩

private lemma exists_fin_isShrinkingMarkushevichSystem_of_finiteDimensional
    [FiniteDimensional 𝕜 E] :
    ∃ (d : ℕ) (x : Fin d → E) (f : Fin d → StrongDual 𝕜 E),
      IsShrinkingMarkushevichSystem x f := by
  let d : ℕ := Module.finrank 𝕜 E
  let b : Module.Basis (Fin d) 𝕜 E := Module.finBasis 𝕜 E
  let f : Fin d → StrongDual 𝕜 E := fun i ↦ (b.coord i).toContinuousLinearMap
  have hbio : IsBiorthogonal b f := by
    refine isBiorthogonal_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [f]
    · simp [f, hij.symm]
  have hfund_b : IsFundamental 𝕜 b := by
    rw [isFundamental_iff, b.span_eq]
    exact top_unique (Submodule.le_topologicalClosure ⊤)
  have hfund_f : IsFundamental 𝕜 f := by
    rw [isFundamental_iff]
    refine top_unique fun ψ _ ↦ Submodule.le_topologicalClosure _ ?_
    have hψ : ψ = ∑ i : Fin d, ψ (b i) • f i := by
      ext v
      calc
        ψ v = ψ (∑ i : Fin d, b.repr v i • b i) := congrArg ψ (b.sum_equivFun v).symm
        _ = ∑ i : Fin d, ψ (b i) * b.repr v i := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        _ = (∑ i : Fin d, ψ (b i) • f i) v := by simp [f]
    rw [hψ]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨d, b, f, isShrinkingMarkushevichSystem_iff_of_separatingDual.mpr ⟨hbio, hfund_b, hfund_f⟩⟩

end PrefixHelpers

/-- **Markushevich's theorem for separable spaces with separable strong dual**: every separable
normed space `E` over `[RCLike 𝕜]` whose continuous dual `StrongDual 𝕜 E` is also separable admits
a shrinking Markushevich basis `(x, f)` indexed by a countable type in `E`'s universe. -/
theorem exists_isShrinkingMarkushevichSystem_of_separableSpace.{u}
    {𝕜 : Type*} [RCLike 𝕜] {E : Type u} [NormedAddCommGroup E] [_root_.NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)] :
    ∃ (ι : Type u) (_ : Countable ι) (x : ι → E) (f : ι → StrongDual 𝕜 E),
      IsShrinkingMarkushevichSystem x f := by
  by_cases hfin : FiniteDimensional 𝕜 E
  · obtain ⟨d, x, f, hxf⟩ :=
      exists_fin_isShrinkingMarkushevichSystem_of_finiteDimensional (𝕜 := 𝕜) (E := E)
    exact ⟨ULift.{u} (Fin d), inferInstance, x ∘ Equiv.ulift, f ∘ Equiv.ulift,
      hxf.comp_equiv Equiv.ulift⟩
  · obtain ⟨x, f, hxf⟩ :=
      exists_nat_isShrinkingMarkushevichSystem_of_not_finiteDimensional (𝕜 := 𝕜) (E := E) hfin
    exact ⟨ULift.{u} ℕ, inferInstance, x ∘ Equiv.ulift, f ∘ Equiv.ulift,
      hxf.comp_equiv Equiv.ulift⟩

/-- Characterization of separable dual via shrinking Markushevich bases: a separable normed space
`E` over `[RCLike 𝕜]` admits a shrinking Markushevich basis if and only if `StrongDual 𝕜 E` is
separable. -/
theorem exists_isShrinkingMarkushevichSystem_iff_separableSpace_strongDual.{u}
    {𝕜 : Type*} [RCLike 𝕜] {E : Type u} [NormedAddCommGroup E] [_root_.NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] :
    (∃ (ι : Type u) (_ : Countable ι) (x : ι → E) (f : ι → StrongDual 𝕜 E),
      IsShrinkingMarkushevichSystem x f) ↔
      TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  refine ⟨fun ⟨ι, _, x, f, hxf⟩ ↦ ?_,
    fun _ ↦ exists_isShrinkingMarkushevichSystem_of_separableSpace⟩
  have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  exact hxf.separableSpace_strongDual_of_countable

end MarkushevichConstruction

end NormedSpace

/-! ### Concrete Sequence-Space Witnesses on `C₀(ι, 𝕜)` and `ℓᵖ(ι, 𝕜)` -/

namespace ZeroAtInftyContinuousMap

open _root_.ZeroAtInftyContinuousMap

section General

variable {𝕜 ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] [DecidableEq ι] [RCLike 𝕜]

/-- On any discrete index type `ι` (including uncountable index types), the unit coordinate vectors
`single i 1` and evaluation functionals `evalCLM 𝕜 i` form a shrinking Markushevich basis of
`C₀(ι, 𝕜)`. -/
theorem isShrinkingMarkushevichSystem_single_evalCLM :
    NormedSpace.IsShrinkingMarkushevichSystem
      (fun i : ι ↦ single i (1 : 𝕜)) (evalCLM 𝕜) := by
  have hbasis : ⇑(unconditionalBasis (ι := ι) (𝕜 := 𝕜)) = fun i : ι ↦ single i (1 : 𝕜) :=
    funext unconditionalBasis_apply
  have hcoord : (unconditionalBasis (ι := ι) (𝕜 := 𝕜)).coord = evalCLM 𝕜 :=
    funext unconditionalBasis_coord
  refine NormedSpace.isShrinkingMarkushevichSystem_iff.mpr
    ⟨hbasis ▸ hcoord ▸ (unconditionalBasis (ι := ι) (𝕜 := 𝕜)).isMarkushevichBasis, ?_⟩
  rw [_root_.NormedSpace.isFundamental_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
  have hrange : Set.range (evalCLM 𝕜 : ι → StrongDual 𝕜 C₀(ι, 𝕜)) =
      dualEquiv 𝕜 ι ''
        Set.range (_root_.lp.unconditionalBasis (ι := ι) (𝕜 := 𝕜) ENNReal.one_ne_top) := by
    rw [← Set.range_comp]
    congr 1
    ext1 i
    simp [← dualEquiv_symm_evalCLM]
  rw [hrange]
  exact ((dualEquiv 𝕜 ι).surjective.denseRange.dense_image (dualEquiv 𝕜 ι).continuous
    (GeneralSchauderBasis.dense_span _)).mono
    (Submodule.image_span_subset_span (dualEquiv 𝕜 ι).toLinearEquiv.toLinearMap _)

end General

/-- Concrete shrinking Markushevich basis on `C₀(ℕ, ℝ)`: the unit coordinate vectors `single i 1`
and coordinate evaluations `evalCLM ℝ i` form a shrinking Markushevich basis. -/
theorem isShrinkingMarkushevichSystem_single_evalCLM_nat_real :
    NormedSpace.IsShrinkingMarkushevichSystem
      (fun i : ℕ ↦ single i (1 : ℝ)) (evalCLM ℝ) :=
  isShrinkingMarkushevichSystem_single_evalCLM

/-- Separation witness on `C₀(ℕ, ℝ)`: `C₀(ℕ, ℝ)` admits an explicit shrinking Markushevich basis
(and has separable dual) while failing to be reflexive. -/
theorem isShrinkingMarkushevichSystem_and_not_refl_nat_real :
    NormedSpace.IsShrinkingMarkushevichSystem
      (fun i : ℕ ↦ single i (1 : ℝ)) (evalCLM ℝ) ∧
    ¬ Surjective (_root_.NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)) :=
  ⟨isShrinkingMarkushevichSystem_single_evalCLM_nat_real, not_surjective_inclusionInDoubleDual⟩

end ZeroAtInftyContinuousMap

namespace lp

open _root_.lp

section General

/-- For `1 ≤ p < ∞` and any index type `ι` with decidable equality, the unit coordinate vectors
`lp.single p i 1` and evaluation functionals `lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p i` form a
Markushevich basis of `ℓᵖ(ι, 𝕜)`. -/
theorem isMarkushevichBasis_single_evalCLM {𝕜 ι : Type*} [DecidableEq ι]
    [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    _root_.NormedSpace.IsMarkushevichBasis
      (fun i : ι ↦ _root_.lp.single p i (1 : 𝕜)) (_root_.lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p) := by
  have hbasis : ⇑(unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp) =
      fun i : ι ↦ _root_.lp.single p i (1 : 𝕜) :=
    funext (unconditionalBasis_apply hp)
  have hcoord : (unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp).coord =
      _root_.lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p :=
    funext (unconditionalBasis_coord hp)
  exact hbasis ▸ hcoord ▸ (unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp).isMarkushevichBasis

/-- For `1 < p < ∞` and any index type `ι` with decidable equality (including uncountable index
sets), the unit coordinate vectors and evaluation functionals form a shrinking Markushevich basis
of `ℓᵖ(ι, 𝕜)` over `[RCLike 𝕜]`. -/
theorem isShrinkingMarkushevichSystem_single_evalCLM {𝕜 ι : Type*} [DecidableEq ι]
    [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₁ : 1 < p) (hp : p ≠ ∞) :
    NormedSpace.IsShrinkingMarkushevichSystem
      (fun i : ι ↦ _root_.lp.single p i (1 : 𝕜)) (_root_.lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq : p.conjExponent ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp₁).ne
  refine NormedSpace.isShrinkingMarkushevichSystem_iff.mpr
    ⟨isMarkushevichBasis_single_evalCLM hp, ?_⟩
  rw [_root_.NormedSpace.isFundamental_iff, ← Submodule.dense_iff_topologicalClosure_eq_top]
  let D := dualEquiv 𝕜 ι p.conjExponent p hp
  have hrange : Set.range (_root_.lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) p) =
      D '' Set.range (unconditionalBasis (ι := ι) (𝕜 := 𝕜) hq) := by
    rw [← Set.range_comp]
    congr 1
    ext1 i
    apply D.symm.injective
    ext j
    simp [D, _root_.lp.single_apply, Pi.single_apply, eq_comm]
  rw [hrange]
  exact (D.surjective.denseRange.dense_image D.continuous (GeneralSchauderBasis.dense_span _)).mono
    (Submodule.image_span_subset_span D.toLinearEquiv.toLinearMap _)

/-- On `ℓ¹(ℕ, 𝕜)` over `[RCLike 𝕜]`, the unit coordinate system is not a shrinking Markushevich
basis. -/
theorem not_isShrinkingMarkushevichSystem_single_evalCLM_one {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.IsShrinkingMarkushevichSystem
      (fun i : ℕ ↦ _root_.lp.single 1 i (1 : 𝕜)) (_root_.lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1) := by
  intro h
  let b := (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top).toSchauderBasis
  have hbasis : ⇑b = fun i : ℕ ↦ _root_.lp.single 1 i (1 : 𝕜) := by
    rw [UnconditionalSchauderBasis.coe_toSchauderBasis]
    exact funext (unconditionalBasis_apply ENNReal.one_ne_top)
  have hcoord : b.coord = _root_.lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 := by
    rw [UnconditionalSchauderBasis.toSchauderBasis_coord]
    exact funext (unconditionalBasis_coord ENNReal.one_ne_top)
  have hb : b.IsShrinking :=
    (NormedSpace.isShrinkingMarkushevichSystem_schauderBasis_iff b).mp (hbasis ▸ hcoord ▸ h)
  exact not_isShrinking_toSchauderBasis_unconditionalBasis_one hb

/-- Concrete non-shrinking Markushevich basis witness on `ℓ¹(ℕ, ℝ)`: the unit coordinate vectors
and coordinate evaluations form a Markushevich basis of `lp (fun _ : ℕ ↦ ℝ) 1` that is not
shrinking. -/
theorem isMarkushevichBasis_not_isShrinkingMarkushevichSystem_one_real :
    _root_.NormedSpace.IsMarkushevichBasis
      (fun i : ℕ ↦ _root_.lp.single 1 i (1 : ℝ)) (_root_.lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1) ∧
    ¬ NormedSpace.IsShrinkingMarkushevichSystem
      (fun i : ℕ ↦ _root_.lp.single 1 i (1 : ℝ)) (_root_.lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1) :=
  ⟨isMarkushevichBasis_single_evalCLM ENNReal.one_ne_top,
    not_isShrinkingMarkushevichSystem_single_evalCLM_one⟩

private lemma not_separableSpace_strongDual_lp_one {𝕜 : Type*} [RCLike 𝕜] :
    ¬ TopologicalSpace.SeparableSpace (StrongDual 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 1)) := by
  intro hsep
  let D := dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top
  have hsep_inf : TopologicalSpace.SeparableSpace (_root_.lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    D.symm.surjective.denseRange.separableSpace D.symm.continuous
  classical
  let ind : Set ℕ → _root_.lp (fun _ : ℕ ↦ 𝕜) ∞ := fun S ↦
    ⟨fun n ↦ if n ∈ S then (1 : 𝕜) else 0,
      memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; split_ifs <;> simp⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (_root_.lp (fun _ : ℕ ↦ 𝕜) ∞)
  choose idx hidx using fun S : Set ℕ ↦ hd.exists_mem_open Metric.isOpen_ball
    ⟨ind S, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
  have hinj : Injective idx := fun S T hST ↦ by
    by_contra hne
    have hex : ∃ n : ℕ, ¬ (n ∈ S ↔ n ∈ T) := by simpa [Set.ext_iff] using hne
    obtain ⟨n, hn⟩ := hex
    have hge : (1 : ℝ) ≤ dist (ind S) (ind T) := by
      rw [dist_eq_norm]
      have hcoord : ‖(ind S - ind T) n‖ = 1 := by
        change ‖(if n ∈ S then (1 : 𝕜) else 0) - (if n ∈ T then (1 : 𝕜) else 0)‖ = 1
        by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T <;> simp_all
      exact hcoord ▸ _root_.lp.norm_apply_le_norm ENNReal.top_ne_zero (ind S - ind T) n
    have h1 : dist (ind S) (d (idx S)) < 1 / 2 := by rw [dist_comm]; exact hidx S
    have h2 : dist (d (idx S)) (ind T) < 1 / 2 := by rw [hST]; exact hidx T
    linarith [dist_triangle (ind S) (d (idx S)) (ind T)]
  have hcnt : Countable (Set ℕ) := hinj.countable
  have hle : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcnt
  have hlt : Cardinal.aleph0 < Cardinal.mk (Set ℕ) := by
    simpa only [Cardinal.mk_set, Cardinal.mk_nat] using Cardinal.cantor Cardinal.aleph0
  exact hlt.not_ge hle

/-- Sharpness of the separable-dual hypothesis in Markushevich's shrinking-basis theorem: the
separable Banach space `ℓ¹(ℕ, 𝕜)` over `[RCLike 𝕜]` admits no shrinking Markushevich basis over
any index type `ι`. -/
theorem forall_not_isShrinkingMarkushevichSystem_one {𝕜 ι : Type*} [RCLike 𝕜]
    (x : ι → _root_.lp (fun _ : ℕ ↦ 𝕜) 1)
    (f : ι → StrongDual 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 1)) :
    ¬ NormedSpace.IsShrinkingMarkushevichSystem x f := by
  intro h
  have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  have : TopologicalSpace.SeparableSpace (_root_.lp (fun _ : ℕ ↦ 𝕜) 1) :=
    _root_.lp.separableSpace ENNReal.one_ne_top
  exact not_separableSpace_strongDual_lp_one h.separableSpace_strongDual_of_separableSpace

/-- Concrete sharpness witness on `ℓ¹(ℕ, ℝ)`: although `lp (fun _ : ℕ ↦ ℝ) 1` is separable, it
admits no shrinking Markushevich basis over any index type. -/
theorem not_exists_isShrinkingMarkushevichSystem_one_real.{u} :
    TopologicalSpace.SeparableSpace (_root_.lp (fun _ : ℕ ↦ ℝ) 1) ∧
    ¬ ∃ (ι : Type u)
        (x : ι → _root_.lp (fun _ : ℕ ↦ ℝ) 1)
        (f : ι → StrongDual ℝ (_root_.lp (fun _ : ℕ ↦ ℝ) 1)),
        NormedSpace.IsShrinkingMarkushevichSystem x f :=
  ⟨_root_.lp.separableSpace ENNReal.one_ne_top, fun ⟨_, x, f, h⟩ ↦
    forall_not_isShrinkingMarkushevichSystem_one x f h⟩

end General

end lp

end PaperLib
