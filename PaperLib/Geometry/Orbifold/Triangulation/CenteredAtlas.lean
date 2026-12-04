module

public import PaperLib.Geometry.Orbifold.Chart
public import PaperLib.Geometry.Orbifold.Triangulation.PolytopalSubdivision
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Equivariant Smooth Chart Transitions and Centered Polytopal Orbifold Atlases

This module develops smooth (`C^∞`) equivariant chart transitions between equal-dimension
orbifold charts, centered orthogonal ball charts, ball restriction, and finite centered polytopal
atlases on compact orbifolds:

1. **`ChartTransition`**: a smooth (`C^∞`) equivariant immersion and topological embedding between
   two equal-dimension orbifold charts `C₁, C₂`, automatically a `C^∞` local diffeomorphism and
   open embedding. Under `FaithfulSMul` and a linear orthogonal action on `C₂`, stabilizers are
   automatically surjective (`ChartTransition.exists_hom_eq_of_smul_eq`).
2. **Centered orthogonal ball charts & ball restriction**: around any point `x₀` in a linear
   orthogonal orbifold chart `C`, constructs a centered ball chart `centeredBallChart` on
   `Metric.ball 0 r` with isotropy group `MulAction.stabilizer C.IsotropyGroup x₀`, linear
   orthogonal action, `FaithfulSMul`, and canonical `ChartTransition` into `C`; plus
   `restrictBallChart` for shrinking the radius `0 < r' ≤ r`.
3. **Finite centered polytopal atlas**: on any compact space covered by linear orthogonal faithful
   orbifold charts, extracts a finite centered ball atlas `(C_j, r_j, ρ_j, e_j)` equipped with
   `H_j`-invariant compact convex polytopes `Q_j ⊆ Metric.ball 0 (r_j)` such that
   `⋃ j, (C_j).proj '' {z | z.1 ∈ interior ((1 / 2 : ℝ) • Q_j)} = Set.univ`.

## Main definitions

* `PaperLib.Geometry.Orbifold.ChartTransition`: smooth (`C^∞`) equivariant chart transition.
* `PaperLib.Geometry.Orbifold.centeredBallChart`: centered ball chart around a chart point `x₀`.
* `PaperLib.Geometry.Orbifold.centeredBallLinearAction`: restricted orthogonal representation on
  the stabilizer subgroup.
* `PaperLib.Geometry.Orbifold.centeredBallChartTransition`: canonical translation transition
  `centeredBallChart → C`.
* `PaperLib.Geometry.Orbifold.restrictBallChart`: shrunk ball chart on `Metric.ball 0 r'`.
* `PaperLib.Geometry.Orbifold.restrictBallChartTransition`: canonical inclusion transition.

## Main results

* `PaperLib.Geometry.Orbifold.ChartTransition.isLocalDiffeomorph`,
  `PaperLib.Geometry.Orbifold.ChartTransition.isOpenEmbedding`,
  `PaperLib.Geometry.Orbifold.ChartTransition.isOpen_range`: local diffeomorphism and open
  embedding properties of chart transitions.
* `PaperLib.Geometry.Orbifold.ChartTransition.exists_hom_eq_of_smul_eq`: automatic stabilizer
  surjectivity for transitions into faithful linear orthogonal charts.
* `PaperLib.Geometry.Orbifold.exists_centeredBallRadius`,
  `PaperLib.Geometry.Orbifold.exists_centeredBallChart`: existence of centered orthogonal ball
  charts around every point in a chart target.
* `PaperLib.Geometry.Orbifold.exists_finite_centered_polytope_atlas`: finite centered polytopal
  atlas covering a compact orbifold.

## References

* I. Satake, *On a generalization of the notion of manifold*, Proc. Nat. Acad. Sci. U.S.A. **42**
  (1956), 359–363.
* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293.
-/

public section

open Filter Function Set Topology TopologicalSpace PaperLib.Geometry
open scoped ContDiff Manifold Pointwise

namespace PaperLib.Geometry.Orbifold

universe u v v₁ v₂ v₃

/-! ### 1. Smooth Equivariant Chart Transitions -/

section ChartTransitionDef

/-- A smooth (`C^∞`) equivariant chart transition between two equal-dimension orbifold charts
`C₁` and `C₂` on `B`. -/
structure ChartTransition {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (C₁ : OrbifoldChart.{u, v₁} B dim) (C₂ : OrbifoldChart.{u, v₂} B dim) where
  /-- Underlying map `C₁.chartSet → C₂.chartSet`. -/
  toFun : C₁.chartSet → C₂.chartSet
  /-- Smoothness (`C^∞`) between the open Euclidean chart domains. -/
  contMDiff :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      (fun x : C₁.chartOpens ↦ (⟨(toFun x).1, (toFun x).2⟩ : C₂.chartOpens))
  /-- Injective differential (`mfderiv`) at every point of `C₁.chartOpens`. -/
  mfderiv_injective : ∀ x : C₁.chartOpens,
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      (fun y : C₁.chartOpens ↦ (⟨(toFun y).1, (toFun y).2⟩ : C₂.chartOpens)) x)
  /-- Topological embedding condition. -/
  isEmbedding : IsEmbedding toFun
  /-- Projection compatibility: `C₂.proj (toFun x) = C₁.proj x`. -/
  proj_apply : ∀ x : C₁.chartSet, C₂.proj (toFun x) = C₁.proj x
  /-- Group-equivariance via an injective isotropy homomorphism. -/
  equivariant : ∃ φ : C₁.IsotropyGroup →* C₂.IsotropyGroup,
    Function.Injective φ ∧ ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet),
      toFun (g • x) = φ g • toFun x

namespace ChartTransition

variable {B : Type u} [TopologicalSpace B] {dim : ℕ}
  {C₁ : OrbifoldChart.{u, v₁} B dim} {C₂ : OrbifoldChart.{u, v₂} B dim}
  {C₃ : OrbifoldChart.{u, v₃} B dim}

instance : CoeFun (ChartTransition C₁ C₂) (fun _ ↦ C₁.chartSet → C₂.chartSet) where
  coe := ChartTransition.toFun

/-- Two chart transitions are equal when their underlying functions agree pointwise. -/
@[ext]
theorem ext {f g : ChartTransition C₁ C₂} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext h

/-- A chart transition is injective. -/
theorem injective (f : ChartTransition C₁ C₂) : Function.Injective f :=
  f.isEmbedding.injective

/-- A chart transition restricts to a homeomorphism onto its range. -/
noncomputable def toHomeomorphRange (f : ChartTransition C₁ C₂) :
    C₁.chartSet ≃ₜ Set.range f :=
  f.isEmbedding.toHomeomorph

@[simp]
theorem toHomeomorphRange_apply (f : ChartTransition C₁ C₂) (x : C₁.chartSet) :
    (f.toHomeomorphRange x : C₂.chartSet) = f x := by rfl

@[simp]
theorem apply_toHomeomorphRange_symm (f : ChartTransition C₁ C₂) (y : Set.range f) :
    f (f.toHomeomorphRange.symm y) = y.1 := by
  simpa only [toHomeomorphRange_apply] using congrArg Subtype.val
    (f.toHomeomorphRange.apply_symm_apply y)

/-- The identity chart transition on `C₁`. -/
@[expose] def id (C₁ : OrbifoldChart.{u, v₁} B dim) : ChartTransition C₁ C₁ where
  toFun x := x
  contMDiff := contMDiff_id
  mfderiv_injective x := by
    change Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (_root_.id : C₁.chartOpens → C₁.chartOpens) x)
    rw [mfderiv_id]
    exact fun _ _ h ↦ h
  isEmbedding := IsEmbedding.id
  proj_apply _ := rfl
  equivariant := ⟨MonoidHom.id _, Function.injective_id, fun _ _ ↦ rfl⟩

@[simp]
theorem id_apply (C₁ : OrbifoldChart.{u, v₁} B dim) (x : C₁.chartSet) :
    ChartTransition.id C₁ x = x := rfl

/-- Composition of two chart transitions. -/
@[expose] def comp (g : ChartTransition C₂ C₃) (f : ChartTransition C₁ C₂) :
    ChartTransition C₁ C₃ where
  toFun := g ∘ f
  contMDiff := g.contMDiff.comp f.contMDiff
  mfderiv_injective x := by
    let f_op : C₁.chartOpens → C₂.chartOpens := fun y ↦ ⟨(f y).1, (f y).2⟩
    let g_op : C₂.chartOpens → C₃.chartOpens := fun z ↦ ⟨(g z).1, (g z).2⟩
    have hf_diff := (f.contMDiff x).mdifferentiableAt (by simp)
    have hg_diff := (g.contMDiff (f_op x)).mdifferentiableAt (by simp)
    change Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (g_op ∘ f_op) x)
    rw [mfderiv_comp x hg_diff hf_diff]
    exact (g.mfderiv_injective (f_op x)).comp (f.mfderiv_injective x)
  isEmbedding := g.isEmbedding.comp f.isEmbedding
  proj_apply x := by simp [g.proj_apply, f.proj_apply]
  equivariant := by
    obtain ⟨φ₁, hφ₁inj, hφ₁⟩ := f.equivariant
    obtain ⟨φ₂, hφ₂inj, hφ₂⟩ := g.equivariant
    refine ⟨φ₂.comp φ₁, hφ₂inj.comp hφ₁inj, fun h x ↦ ?_⟩
    change g (f (h • x)) = φ₂ (φ₁ h) • g (f x)
    rw [hφ₁, hφ₂]

@[simp]
theorem comp_apply (g : ChartTransition C₂ C₃) (f : ChartTransition C₁ C₂) (x : C₁.chartSet) :
    (g.comp f) x = g (f x) := rfl

/-- Every equal-dimension chart transition is a `C^∞` local diffeomorphism. -/
theorem isLocalDiffeomorph (f : ChartTransition C₁ C₂) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      (fun x : C₁.chartOpens ↦ (⟨(f x).1, (f x).2⟩ : C₂.chartOpens)) := by
  rw [isLocalDiffeomorph_iff]
  intro x
  have hIx : ModelWithCorners.IsInteriorPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) x := by
    rw [ModelWithCorners.isInteriorPoint_iff]
    simp [(chartAt _ x).open_target.interior_eq]
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv f.contMDiff.contMDiffOn
    isOpen_univ (Set.mem_univ x) hIx (by simp) (f.mfderiv_injective x) rfl

/-- Every chart transition is an open embedding. -/
theorem isOpenEmbedding (f : ChartTransition C₁ C₂) : IsOpenEmbedding f :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap f.isEmbedding.continuous f.injective
    f.isLocalDiffeomorph.isOpenMap

/-- The range of a chart transition is open in `C₂.chartSet`. -/
theorem isOpen_range (f : ChartTransition C₁ C₂) : IsOpen (Set.range f) :=
  f.isOpenEmbedding.isOpen_range

private lemma dense_compl_submodule_of_ne_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (hS : S ≠ ⊤) : Dense ((S : Set E)ᶜ) := by
  have ⟨v₀, hv₀⟩ : ∃ v₀ : E, v₀ ∉ S := by
    by_contra h; push Not at h; exact hS (eq_top_iff.2 fun v _ => h v)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 (fun h0 => hv₀ (h0 ▸ S.zero_mem))
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : x ∈ S
  · let t : ℝ := ε / (2 * ‖v₀‖)
    have ht_pos : 0 < t := div_pos hε (mul_pos two_pos hv₀_pos)
    refine ⟨x + t • v₀, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos two_pos hv₀_pos)]; nlinarith
    · intro hmem
      have htv : t • v₀ ∈ S := by simpa using S.sub_mem hmem hx
      have hv : v₀ ∈ S := by
        simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using S.smul_mem t⁻¹ htv
      exact hv₀ hv
  · exact ⟨x, Metric.mem_ball_self hε, hx⟩

private lemma dense_iInter_finset {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {U : ι → Set X} (hopen : ∀ i ∈ s, IsOpen (U i)) (hdense : ∀ i ∈ s, Dense (U i)) :
    Dense (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dense_univ]
  | @insert a s' _ ih =>
    rw [Finset.set_biInter_insert]
    rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨x, hxW, hxa⟩ := (hdense a (Finset.mem_insert_self a s')).inter_open_nonempty W hW hWne
    have hWa_open : IsOpen (W ∩ U a) := hW.inter (hopen a (Finset.mem_insert_self a s'))
    have hih := ih (fun i hi => hopen i (Finset.mem_insert_of_mem hi))
      (fun i hi => hdense i (Finset.mem_insert_of_mem hi))
    obtain ⟨y, ⟨hyW, hya⟩, hys⟩ := hih.inter_open_nonempty (W ∩ U a) hWa_open ⟨x, hxW, hxa⟩
    exact ⟨y, hyW, hya, hys⟩

private lemma exists_smul_eq_of_proj_eq {C : OrbifoldChart.{u, v} B dim}
    {x y : C.chartSet} (h : C.proj x = C.proj y) :
    ∃ g : C.IsotropyGroup, g • x = y := by
  have hq : Quotient.mk'' x = Quotient.mk'' y :=
    C.quotientHomeomorph.injective (Subtype.ext h)
  obtain ⟨g, hg⟩ := Quotient.exact' hq
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

/-- **Automatic stabilizer surjectivity**: if `e : ChartTransition C₁ C₂` is equivariant along
`φ : C₁.IsotropyGroup →* C₂.IsotropyGroup`, and `C₂` has a faithful linear orthogonal action `ρ₂`,
then any `h : C₂.IsotropyGroup` fixing `e z` lies in the image of `φ` and comes from an element
of `C₁.IsotropyGroup` fixing `z`. -/
theorem exists_hom_eq_of_smul_eq (e : ChartTransition C₁ C₂)
    {φ : C₁.IsotropyGroup →* C₂.IsotropyGroup}
    (hφ : ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), e (g • x) = φ g • e x)
    [FaithfulSMul C₂.IsotropyGroup C₂.chartSet]
    (ρ₂ : C₂.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ₂ : ∀ (g : C₂.IsotropyGroup) (x : C₂.chartSet), (g • x).1 = ρ₂ g x.1)
    {h : C₂.IsotropyGroup} {z : C₁.chartSet} (hh : h • e z = e z) :
    ∃ g : C₁.IsotropyGroup, h = φ g ∧ g • z = z := by
  classical
  let _ : Fintype C₁.IsotropyGroup := Fintype.ofFinite C₁.IsotropyGroup
  let V : Set C₁.chartSet := e ⁻¹' ((fun y : C₂.chartSet ↦ h • y) ⁻¹' Set.range e)
  have hV_open : IsOpen V :=
    (e.isOpen_range.preimage (continuous_const_smul h)).preimage e.isEmbedding.continuous
  have hzV : z ∈ V := ⟨z, hh.symm⟩
  let W : Set (EuclideanSpace ℝ (Fin dim)) := Subtype.val '' (e '' V)
  have hW_open : IsOpen W :=
    C₂.isOpen_chartSet.isOpenEmbedding_subtypeVal.isOpenMap _
      (e.isOpenEmbedding.isOpenMap _ hV_open)
  have hW_ne : W.Nonempty := ⟨(e z).1, ⟨e z, ⟨z, hzV, rfl⟩, rfl⟩⟩
  have hW_cov : ∀ y ∈ W, ∃ g : C₁.IsotropyGroup, ρ₂ ((φ g)⁻¹ * h) y = y := by
    rintro _ ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
    obtain ⟨x', hx'⟩ := hxV
    have hproj : C₁.proj x = C₁.proj x' := by
      rw [← e.proj_apply x, ← e.proj_apply x', hx', C₂.proj_smul]
    obtain ⟨g, hg⟩ := exists_smul_eq_of_proj_eq hproj
    refine ⟨g, ?_⟩
    have hfx : ((φ g)⁻¹ * h) • e x = e x := by
      dsimp only at hx'
      rw [mul_smul, ← hx', ← hg, hφ g x, inv_smul_smul]
    exact (hρ₂ ((φ g)⁻¹ * h) (e x)).symm.trans (congrArg Subtype.val hfx)
  suffices hex : ∃ g : C₁.IsotropyGroup, h = φ g by
    obtain ⟨g, rfl⟩ := hex
    exact ⟨g, rfl, e.injective ((hφ g z).trans hh)⟩
  by_contra hnone
  push Not at hnone
  let K : C₁.IsotropyGroup → Submodule ℝ (EuclideanSpace ℝ (Fin dim)) :=
    fun g ↦ LinearMap.ker ((ρ₂ ((φ g)⁻¹ * h)).toLinearMap - LinearMap.id)
  have hK_closed : ∀ g : C₁.IsotropyGroup, IsClosed (K g : Set (EuclideanSpace ℝ (Fin dim))) :=
    fun g ↦ isClosed_singleton.preimage
      ((ρ₂ ((φ g)⁻¹ * h)).continuous.sub continuous_id)
  have hK_ne_top : ∀ g : C₁.IsotropyGroup, K g ≠ ⊤ := by
    intro g htop
    have hk1 : (φ g)⁻¹ * h = 1 := by
      apply eq_of_smul_eq_smul (α := C₂.chartSet)
      intro u; apply Subtype.ext
      rw [hρ₂, one_smul]
      have hmem : u.1 ∈ K g := htop.symm ▸ Submodule.mem_top
      exact sub_eq_zero.1 hmem
    exact hnone g ((inv_mul_eq_one.1 hk1).symm)
  have hdense : Dense (⋂ g ∈ (Finset.univ : Finset C₁.IsotropyGroup),
      (K g : Set (EuclideanSpace ℝ (Fin dim)))ᶜ) :=
    dense_iInter_finset (fun g _ ↦ (hK_closed g).isOpen_compl)
      (fun g _ ↦ dense_compl_submodule_of_ne_top (K g) (hK_ne_top g))
  obtain ⟨y, hyW, hyCompl⟩ := hdense.inter_open_nonempty W hW_open hW_ne
  obtain ⟨g, hg⟩ := hW_cov y hyW
  have hynot : y ∉ K g := (Set.mem_iInter₂.1 hyCompl g (Finset.mem_univ g))
  exact hynot (sub_eq_zero.2 hg)

end ChartTransition

end ChartTransitionDef

/-! ### 2. Centered Orthogonal Ball Charts and Ball Restriction -/

section CenteredBallChart

variable {B : Type u} [TopologicalSpace B] {dim : ℕ}

private lemma faithfulSMul_of_ball {H : Type v} [Group H]
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    {r : ℝ} (hr : 0 < r)
    (hker : ∀ g : H, (∀ v : EuclideanSpace ℝ (Fin dim), ρ g v = v) → g = 1)
    [instAct : MulAction H (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r)]
    (hact : ∀ (g : H) (z : Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r),
      (g • z).1 = ρ g z.1) :
    FaithfulSMul H (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    suffices h1 : g₁⁻¹ * g₂ = 1 from inv_mul_eq_one.1 h1
    refine hker (g₁⁻¹ * g₂) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let t : ℝ := r / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hr (mul_pos two_pos hv_pos)
      have htv_mem : t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos two_pos hv_pos)]; nlinarith
      have h12 : ρ g₁ (t • v) = ρ g₂ (t • v) := by
        have := congrArg Subtype.val (h ⟨t • v, htv_mem⟩)
        rwa [hact, hact] at this
      have htv_eq : ρ (g₁⁻¹ * g₂) (t • v) = t • v := by
        rw [map_mul]; change (ρ g₁⁻¹) (ρ g₂ (t • v)) = t • v
        rw [← h12, map_inv]; exact (ρ g₁).symm_apply_apply (t • v)
      rw [map_smul] at htv_eq
      have := congrArg (t⁻¹ • ·) htv_eq
      simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using this

/-- The restricted orthogonal linear representation on `MulAction.stabilizer C.IsotropyGroup x₀`. -/
@[expose] noncomputable def centeredBallLinearAction (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (x₀ : C.chartSet) :
    MulAction.stabilizer C.IsotropyGroup x₀ →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)) :=
  ρ.comp (MulAction.stabilizer C.IsotropyGroup x₀).subtype

/-- Existence of a radius `r > 0` around `x₀ : C.chartSet` such that
`Metric.ball x₀.1 r ⊆ C.chartSet` and non-stabilizer elements move the ball off itself. -/
theorem exists_centeredBallRadius (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (x₀ : C.chartSet) :
    ∃ r > 0, Metric.ball x₀.1 r ⊆ C.chartSet ∧
      ∀ g : C.IsotropyGroup, g • x₀ ≠ x₀ →
        ∀ z₁ z₂ : EuclideanSpace ℝ (Fin dim),
          z₁ ∈ Metric.ball x₀.1 r → z₂ ∈ Metric.ball x₀.1 r → ρ g z₁ ≠ z₂ := by
  classical
  let _ : Fintype C.IsotropyGroup := Fintype.ofFinite C.IsotropyGroup
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 C.isOpen_chartSet x₀.1 x₀.2
  let S : Finset C.IsotropyGroup := Finset.univ.filter fun g ↦ g • x₀ ≠ x₀
  let radii : Finset ℝ := insert r₀ (S.image fun g ↦ ‖ρ g x₀.1 - x₀.1‖ / 2)
  have hradii_ne : radii.Nonempty := Finset.insert_nonempty _ _
  let r : ℝ := radii.min' hradii_ne
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | himg
    · exact hr₀
    · rcases Finset.mem_image.1 himg with ⟨g, hg, rfl⟩
      have hne : ρ g x₀.1 ≠ x₀.1 := fun heq ↦
        (Finset.mem_filter.1 hg).2 (Subtype.ext ((hρ g x₀).trans heq))
      exact half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hr_le₀ : r ≤ r₀ := Finset.min'_le radii r₀ (Finset.mem_insert_self _ _)
  refine ⟨r, hr_pos, (Metric.ball_subset_ball hr_le₀).trans hball₀, ?_⟩
  intro g hg z₁ z₂ hz₁ hz₂ heq
  have hgS : g ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩
  have hr_leg : r ≤ ‖ρ g x₀.1 - x₀.1‖ / 2 :=
    Finset.min'_le radii _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hgS))
  have hd1 : ‖ρ g x₀.1 - ρ g z₁‖ < r := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
    simpa [Metric.mem_ball, dist_eq_norm] using hz₁
  have hd2 : ‖z₂ - x₀.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz₂
  have htri : ‖ρ g x₀.1 - x₀.1‖ ≤ ‖ρ g x₀.1 - ρ g z₁‖ + ‖z₂ - x₀.1‖ := by
    calc
      ‖ρ g x₀.1 - x₀.1‖ = ‖(ρ g x₀.1 - ρ g z₁) + (z₂ - x₀.1)‖ := by rw [heq, sub_add_sub_cancel]
      _ ≤ ‖ρ g x₀.1 - ρ g z₁‖ + ‖z₂ - x₀.1‖ := norm_add_le _ _
  linarith

/-- The orthogonal linear action of a group `H` on `Metric.ball 0 r` via `ρ`. -/
@[expose, instance_reducible] noncomputable def ballOrthogonalMulAction {H : Type v} [Group H]
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim))) (r : ℝ) :
    MulAction H (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r) where
  smul g z := ⟨ρ g z.1, by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 z.2⟩
  one_smul z := Subtype.ext (by change ρ 1 z.1 = z.1; simp)
  mul_smul g₁ g₂ z := Subtype.ext (by
    change ρ (g₁ * g₂) z.1 = ρ g₁ (ρ g₂ z.1); rw [map_mul]; rfl)

/-- Continuity of `ballOrthogonalMulAction`. -/
theorem ballOrthogonalContinuousConstSMul
    {H : Type v} [Group H]
    (ρ : H →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim))) (r : ℝ) :
    @ContinuousConstSMul H (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r) _
      (ballOrthogonalMulAction ρ r).toSMul :=
  @ContinuousConstSMul.mk H (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r) _
    (ballOrthogonalMulAction ρ r).toSMul fun g ↦
      ((ρ g).continuous.comp continuous_subtype_val).subtype_mk _

/-- The orbit quotient homeomorphism for `centeredBallChart`. -/
noncomputable def centeredBallQuotientHomeomorph (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (x₀ : C.chartSet) {r : ℝ}
    (hr_sub : Metric.ball x₀.1 r ⊆ C.chartSet)
    (hr_sep : ∀ g : C.IsotropyGroup, g • x₀ ≠ x₀ →
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin dim),
        z₁ ∈ Metric.ball x₀.1 r → z₂ ∈ Metric.ball x₀.1 r → ρ g z₁ ≠ z₂) :
    Quotient (@MulAction.orbitRel (MulAction.stabilizer C.IsotropyGroup x₀)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r) _
        (ballOrthogonalMulAction (centeredBallLinearAction C ρ x₀) r)) ≃ₜ
      (C.proj '' {y : C.chartSet | y.1 ∈ Metric.ball x₀.1 r} : Set B) := by
  let H := MulAction.stabilizer C.IsotropyGroup x₀
  let act := ballOrthogonalMulAction (centeredBallLinearAction C ρ x₀) r
  let emb : Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r → C.chartSet := fun z ↦
    ⟨x₀.1 + z.1, hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.1 z.2)⟩
  let U : Set C.chartSet := {y : C.chartSet | y.1 ∈ Metric.ball x₀.1 r}
  let target : Set B := C.proj '' U
  have hemb_cont : Continuous emb :=
    (continuous_const.add continuous_subtype_val).subtype_mk _
  have hemb_open : IsOpenMap emb := by
    intro W hW
    obtain ⟨V, hVopen, hVW⟩ := isOpen_induced_iff.1 hW
    have himg : emb '' W = (Subtype.val : C.chartSet → _) ⁻¹'
        ((fun v ↦ x₀.1 + v) '' (V ∩ Metric.ball 0 r)) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]; constructor
      · rintro ⟨z, hzW, rfl⟩
        have hzV : z ∈ Subtype.val ⁻¹' V := hVW.symm ▸ hzW
        exact ⟨z.1, ⟨hzV, z.2⟩, rfl⟩
      · rintro ⟨v, ⟨hvV, hvB⟩, hvy⟩
        refine ⟨⟨v, hvB⟩, ?_, Subtype.ext hvy⟩
        rw [← hVW]; exact hvV
    rw [himg]
    exact ((Homeomorph.addLeft x₀.1).isOpenMap _ (hVopen.inter Metric.isOpen_ball)).preimage
      continuous_subtype_val
  have hemb_smul : ∀ (g : H) (z : Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r),
      emb (act.smul g z) = g.1 • emb z := fun g z ↦ Subtype.ext <| by
    change x₀.1 + ρ g.1 z.1 = (g.1 • emb z).1
    rw [hρ g.1 (emb z)]
    change x₀.1 + ρ g.1 z.1 = ρ g.1 (x₀.1 + z.1)
    rw [map_add]
    have hx₀ : ρ g.1 x₀.1 = x₀.1 := (hρ g.1 x₀).symm.trans (congrArg Subtype.val g.2)
    rw [hx₀]
  let f : Quotient (@MulAction.orbitRel H _ _ act) → target :=
    Quotient.lift (fun z ↦ ⟨C.proj (emb z), ⟨emb z, by
      change (emb z).1 ∈ Metric.ball x₀.1 r
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖x₀.1 + z.1 - x₀.1‖ < r
      rw [add_sub_cancel_left]
      exact mem_ball_zero_iff.1 z.2, rfl⟩⟩) fun z₁ z₂ ⟨g, hg⟩ ↦ by
      apply Subtype.ext
      change C.proj (emb z₁) = C.proj (emb z₂)
      have h1 : act.smul g z₂ = z₁ := hg
      rw [← h1, hemb_smul g z₂, C.proj_smul]
  have hf_cont : Continuous f :=
    Continuous.quotient_lift ((C.proj.continuous.comp hemb_cont).subtype_mk _) _
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quotient.ind with
      | _ z₁ =>
      induction b using Quotient.ind with
      | _ z₂ =>
      intro hab
      have hproj : C.proj (emb z₁) = C.proj (emb z₂) :=
        congrArg (Subtype.val : target → B) hab
      have hq : Quotient.mk'' (emb z₁) = Quotient.mk'' (emb z₂) :=
        C.quotientHomeomorph.injective (Subtype.ext hproj)
      obtain ⟨g, hg⟩ := Quotient.exact' hq
      have hgH : g • x₀ = x₀ := by
        by_contra hne
        have hz2 : (emb z₂).1 ∈ Metric.ball x₀.1 r := by
          rw [Metric.mem_ball, dist_eq_norm]
          change ‖x₀.1 + z₂.1 - x₀.1‖ < r
          rw [add_sub_cancel_left]
          exact mem_ball_zero_iff.1 z₂.2
        have hz1 : (emb z₁).1 ∈ Metric.ball x₀.1 r := by
          rw [Metric.mem_ball, dist_eq_norm]
          change ‖x₀.1 + z₁.1 - x₀.1‖ < r
          rw [add_sub_cancel_left]
          exact mem_ball_zero_iff.1 z₁.2
        exact hr_sep g hne (emb z₂).1 (emb z₁).1 hz2 hz1 ((hρ g (emb z₂)).symm.trans
          (congrArg Subtype.val hg))
      refine @Quotient.sound' _ (@MulAction.orbitRel H _ _ act) z₁ z₂ ⟨⟨g, hgH⟩, ?_⟩
      change act.smul ⟨g, hgH⟩ z₂ = z₁
      apply Subtype.ext
      have hEq : (emb (act.smul ⟨g, hgH⟩ z₂)).1 = (emb z₁).1 :=
        congrArg Subtype.val ((hemb_smul ⟨g, hgH⟩ z₂).trans hg)
      simpa [emb] using hEq
    · rintro ⟨b, ⟨y, hyU, rfl⟩⟩
      let z : Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r :=
        ⟨y.1 - x₀.1, mem_ball_zero_iff.2 (by
          have hy' : y.1 ∈ Metric.ball x₀.1 r := hyU
          rwa [Metric.mem_ball, dist_eq_norm] at hy')⟩
      refine ⟨@Quotient.mk'' _ (@MulAction.orbitRel H _ _ act) z, Subtype.ext ?_⟩
      change C.proj (emb z) = C.proj y
      congr 1; apply Subtype.ext; change x₀.1 + (y.1 - x₀.1) = y.1; abel
  have hf_open : IsOpenMap f := by
    intro W hW
    have hpre : IsOpen ((@Quotient.mk'' _ (@MulAction.orbitRel H _ _ act)) ⁻¹' W) :=
      hW.preimage continuous_quotient_mk'
    have hEq : (Subtype.val : target → B) '' (f '' W) =
        C.proj '' (emb '' ((@Quotient.mk'' _ (@MulAction.orbitRel H _ _ act)) ⁻¹' W)) := by
      ext b; simp only [Set.mem_image, Set.mem_preimage]; constructor
      · rintro ⟨_, ⟨a, haW, rfl⟩, rfl⟩
        obtain ⟨z, rfl⟩ := Quotient.exists_rep a
        exact ⟨emb z, ⟨z, haW, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hzW, rfl⟩, rfl⟩
        exact ⟨f (@Quotient.mk'' _ (@MulAction.orbitRel H _ _ act) z), ⟨_, hzW, rfl⟩, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨C.proj '' (emb '' ((@Quotient.mk'' _ (@MulAction.orbitRel H _ _ act)) ⁻¹' W)),
      C.isOpenMap_proj _ (hemb_open _ hpre), ?_⟩
    ext ⟨b, hb⟩
    simp only [Set.mem_preimage, ← hEq, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨_, _, hy, rfl⟩; exact hy
    · intro hbW; exact ⟨b, hb, hbW, rfl⟩
  let hOE := IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_bij.1 hf_open
  exact (hOE.toHomeomorph.trans (Homeomorph.setCongr hf_bij.2.range_eq)).trans
    (Homeomorph.Set.univ target)

/-- Centered orthogonal ball chart on `Metric.ball 0 r` around `x₀ : C.chartSet`, with isotropy
group `MulAction.stabilizer C.IsotropyGroup x₀` and linear orthogonal action `ρ`. -/
@[expose] noncomputable def centeredBallChart (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (x₀ : C.chartSet) {r : ℝ} (hr : 0 < r)
    (hr_sub : Metric.ball x₀.1 r ⊆ C.chartSet)
    (hr_sep : ∀ g : C.IsotropyGroup, g • x₀ ≠ x₀ →
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin dim),
        z₁ ∈ Metric.ball x₀.1 r → z₂ ∈ Metric.ball x₀.1 r → ρ g z₁ ≠ z₂) :
    OrbifoldChart.{u, v} B dim where
  chartSet := Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r
  isOpen_chartSet := Metric.isOpen_ball
  IsotropyGroup := MulAction.stabilizer C.IsotropyGroup x₀
  groupInst := inferInstance
  finiteGroup := inferInstance
  mulAction := ballOrthogonalMulAction (centeredBallLinearAction C ρ x₀) r
  faithfulSMul := by
    let _ := C.faithfulSMul
    exact faithfulSMul_of_ball (centeredBallLinearAction C ρ x₀) hr (fun g hg ↦ Subtype.ext <|
      eq_of_smul_eq_smul (α := C.chartSet) fun u ↦ Subtype.ext <| by
        change (g.1 • u).1 = ((1 : C.IsotropyGroup) • u).1
        rw [hρ, one_smul]; exact hg u.1)
      (instAct := ballOrthogonalMulAction (centeredBallLinearAction C ρ x₀) r)
      (fun _ _ ↦ rfl)
  contMDiff_smul g := by
    let Uo : Opens (EuclideanSpace ℝ (Fin dim)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r, Metric.isOpen_ball⟩
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff Uo _).1 ?_
    exact (centeredBallLinearAction C ρ x₀ g).toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_subtype_val
  targetSet := C.proj '' {y : C.chartSet | y.1 ∈ Metric.ball x₀.1 r}
  isOpen_targetSet := C.isOpenMap_proj _ (Metric.isOpen_ball.preimage continuous_subtype_val)
  quotientHomeomorph := centeredBallQuotientHomeomorph C ρ hρ x₀ hr_sub hr_sep

/-- The action of `centeredBallChart` on `Metric.ball 0 r` agrees with
`centeredBallLinearAction`. -/
theorem centeredBallChart_smul_val (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (x₀ : C.chartSet) {r : ℝ} (hr : 0 < r)
    (hr_sub : Metric.ball x₀.1 r ⊆ C.chartSet)
    (hr_sep : ∀ g : C.IsotropyGroup, g • x₀ ≠ x₀ →
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin dim),
        z₁ ∈ Metric.ball x₀.1 r → z₂ ∈ Metric.ball x₀.1 r → ρ g z₁ ≠ z₂)
    (g : (centeredBallChart C ρ hρ x₀ hr hr_sub hr_sep).IsotropyGroup)
    (z : (centeredBallChart C ρ hρ x₀ hr hr_sub hr_sep).chartSet) :
    (g • z).1 = centeredBallLinearAction C ρ x₀ g z.1 := rfl

/-- `centeredBallChart` inherits `FaithfulSMul` from `C`. -/
theorem centeredBallChart_faithfulSMul (C : OrbifoldChart.{u, v} B dim)
    [FaithfulSMul C.IsotropyGroup C.chartSet]
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (x₀ : C.chartSet) {r : ℝ} (hr : 0 < r)
    (hr_sub : Metric.ball x₀.1 r ⊆ C.chartSet)
    (hr_sep : ∀ g : C.IsotropyGroup, g • x₀ ≠ x₀ →
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin dim),
        z₁ ∈ Metric.ball x₀.1 r → z₂ ∈ Metric.ball x₀.1 r → ρ g z₁ ≠ z₂) :
    FaithfulSMul (centeredBallChart C ρ hρ x₀ hr hr_sub hr_sep).IsotropyGroup
      (centeredBallChart C ρ hρ x₀ hr hr_sub hr_sep).chartSet :=
  faithfulSMul_of_ball (centeredBallLinearAction C ρ x₀) hr (fun g hg ↦ Subtype.ext <|
    eq_of_smul_eq_smul (α := C.chartSet) fun u ↦ Subtype.ext <| by
      change (g.1 • u).1 = ((1 : C.IsotropyGroup) • u).1
      rw [hρ, one_smul]; exact hg u.1)
    (instAct := ballOrthogonalMulAction (centeredBallLinearAction C ρ x₀) r)
    (centeredBallChart_smul_val C ρ hρ x₀ hr hr_sub hr_sep)

/-- The canonical translation `ChartTransition` from `centeredBallChart` into `C`, sending
`z ↦ ⟨x₀.1 + z.1, _⟩`. -/
noncomputable def centeredBallChartTransition (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (x₀ : C.chartSet) {r : ℝ} (hr : 0 < r)
    (hr_sub : Metric.ball x₀.1 r ⊆ C.chartSet)
    (hr_sep : ∀ g : C.IsotropyGroup, g • x₀ ≠ x₀ →
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin dim),
        z₁ ∈ Metric.ball x₀.1 r → z₂ ∈ Metric.ball x₀.1 r → ρ g z₁ ≠ z₂) :
    ChartTransition (centeredBallChart C ρ hρ x₀ hr hr_sub hr_sep) C :=
  let Cb := centeredBallChart C ρ hρ x₀ hr hr_sub hr_sep
  let emb : Cb.chartSet → C.chartSet := fun z ↦
    ⟨x₀.1 + z.1, hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.1 z.2)⟩
  { toFun := emb
    contMDiff := by
      let f_op : Cb.chartOpens → C.chartOpens := fun z ↦ ⟨(emb z).1, (emb z).2⟩
      refine (TauCeti.ContMDiff.subtypeVal_comp_iff C.chartOpens f_op).1 ?_
      have hcomp : (Subtype.val : C.chartOpens → _) ∘ f_op =
          (fun v : EuclideanSpace ℝ (Fin dim) ↦ x₀.1 + v) ∘ (Subtype.val : Cb.chartOpens → _) := rfl
      rw [hcomp]
      exact (contMDiff_const.add contMDiff_id).comp contMDiff_subtype_val
    mfderiv_injective := fun z v w hvw ↦ by
      let f_op : Cb.chartOpens → C.chartOpens := fun y ↦ ⟨(emb y).1, (emb y).2⟩
      have hcomp : (Subtype.val : C.chartOpens → _) ∘ f_op =
          (fun y : EuclideanSpace ℝ (Fin dim) ↦ x₀.1 + y) ∘ (Subtype.val : Cb.chartOpens → _) := rfl
      have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)))
        (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))) (f := f_op) (x := z) v
      have h2 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)))
        (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))) (f := f_op) (x := z) w
      have heq : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
            ((Subtype.val : C.chartOpens → _) ∘ f_op) z v =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
            ((Subtype.val : C.chartOpens → _) ∘ f_op) z w := by
        rw [h1, h2]; exact hvw
      have hadd_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          (fun y : EuclideanSpace ℝ (Fin dim) ↦ x₀.1 + y) z.1 :=
        ((hasFDerivAt_id z.1).const_add x₀.1).hasMFDerivAt.mdifferentiableAt
      rw [hcomp, mfderiv_comp z hadd_diff
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)] at heq
      have hadd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          (fun y : EuclideanSpace ℝ (Fin dim) ↦ x₀.1 + y) z.1 =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin dim)) := by
        rw [mfderiv_eq_fderiv]
        exact ((hasFDerivAt_id z.1).const_add x₀.1).fderiv
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadd] at heq
      exact TauCeti.Manifold.mfderiv_subtype_val_injective z heq
    isEmbedding := by
      have hcomp : (Subtype.val : C.chartSet → _) ∘ emb =
          (fun v ↦ x₀.1 + v) ∘ (Subtype.val : Cb.chartSet → _) := rfl
      exact IsEmbedding.of_comp (continuous_const.add continuous_subtype_val |>.subtype_mk _)
        continuous_subtype_val (hcomp ▸ (Homeomorph.addLeft x₀.1).isEmbedding.comp
          IsEmbedding.subtypeVal)
    proj_apply := fun z ↦ rfl
    equivariant := by
      refine ⟨(MulAction.stabilizer C.IsotropyGroup x₀).subtype, Subtype.val_injective,
        fun g z ↦ ?_⟩
      apply Subtype.ext
      change x₀.1 + ρ g.1 z.1 = (g.1 • emb z).1
      rw [hρ g.1 (emb z)]
      change x₀.1 + ρ g.1 z.1 = ρ g.1 (x₀.1 + z.1)
      rw [map_add, (hρ g.1 x₀).symm.trans (congrArg Subtype.val g.2)] }

/-- The origin `0` of `centeredBallChart` projects to `C.proj x₀`. -/
theorem centeredBallChart_proj_zero (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (x₀ : C.chartSet) {r : ℝ} (hr : 0 < r)
    (hr_sub : Metric.ball x₀.1 r ⊆ C.chartSet)
    (hr_sep : ∀ g : C.IsotropyGroup, g • x₀ ≠ x₀ →
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin dim),
        z₁ ∈ Metric.ball x₀.1 r → z₂ ∈ Metric.ball x₀.1 r → ρ g z₁ ≠ z₂) :
    (centeredBallChart C ρ hρ x₀ hr hr_sub hr_sep).proj ⟨0, Metric.mem_ball_self hr⟩ =
      C.proj x₀ := by
  rw [← (centeredBallChartTransition C ρ hρ x₀ hr hr_sub hr_sep).proj_apply
    ⟨0, Metric.mem_ball_self hr⟩]
  congr 1; apply Subtype.ext; change x₀.1 + 0 = x₀.1; simp

/-- Existence of a centered orthogonal ball chart around any point `b ∈ C.targetSet`. -/
theorem exists_centeredBallChart (C : OrbifoldChart.{u, v} B dim)
    [FaithfulSMul C.IsotropyGroup C.chartSet]
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {b : B} (hb : b ∈ C.targetSet) :
    ∃ (r : ℝ) (hr : 0 < r) (Cb : OrbifoldChart.{u, v} B dim)
      (_ : FaithfulSMul Cb.IsotropyGroup Cb.chartSet)
      (ρb : Cb.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
      (_ : ChartTransition Cb C)
      (hcs : Cb.chartSet = Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r),
      (∀ (g : Cb.IsotropyGroup) (x : Cb.chartSet), (g • x).1 = ρb g x.1) ∧
      Cb.proj ⟨0, hcs.symm ▸ Metric.mem_ball_self hr⟩ = b := by
  obtain ⟨x₀, rfl⟩ := C.range_proj.symm ▸ hb
  obtain ⟨r, hr, hr_sub, hr_sep⟩ := exists_centeredBallRadius C ρ hρ x₀
  exact ⟨r, hr, centeredBallChart C ρ hρ x₀ hr hr_sub hr_sep,
    centeredBallChart_faithfulSMul C ρ hρ x₀ hr hr_sub hr_sep,
    centeredBallLinearAction C ρ x₀,
    centeredBallChartTransition C ρ hρ x₀ hr hr_sub hr_sep,
    rfl,
    centeredBallChart_smul_val C ρ hρ x₀ hr hr_sub hr_sep,
    centeredBallChart_proj_zero C ρ hρ x₀ hr hr_sub hr_sep⟩

/-- The orbit quotient homeomorphism for `restrictBallChart`. -/
noncomputable def restrictBallQuotientHomeomorph (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {r r' : ℝ} (hcs : C.chartSet = Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r)
    (hr'r : r' ≤ r) :
    Quotient (@MulAction.orbitRel C.IsotropyGroup
        (Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r') _
        (ballOrthogonalMulAction ρ r')) ≃ₜ
      (C.proj '' {y : C.chartSet | y.1 ∈ Metric.ball 0 r'} : Set B) := by
  let sub : Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r' ⊆ C.chartSet :=
    hcs.symm ▸ Metric.ball_subset_ball hr'r
  let inc : Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r' → C.chartSet :=
    fun z ↦ ⟨z.1, sub z.2⟩
  let act := ballOrthogonalMulAction ρ r'
  let U : Set C.chartSet := {y : C.chartSet | y.1 ∈ Metric.ball 0 r'}
  let target : Set B := C.proj '' U
  have hinc_smul : ∀ (g : C.IsotropyGroup) (z : Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r'),
      inc (act.smul g z) = g • inc z := fun g z ↦ Subtype.ext (hρ g (inc z)).symm
  have hinc_open : IsOpenMap inc := by
    intro W hW
    obtain ⟨V, hVopen, hVW⟩ := isOpen_induced_iff.1 hW
    have himg : inc '' W = (Subtype.val : C.chartSet → _) ⁻¹' (V ∩ Metric.ball 0 r') := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]; constructor
      · rintro ⟨z, hzW, rfl⟩
        have hzV : z ∈ Subtype.val ⁻¹' V := hVW.symm ▸ hzW
        exact ⟨hzV, z.2⟩
      · rintro ⟨hyV, hyB⟩; exact ⟨⟨y.1, hyB⟩, by rw [← hVW]; exact hyV, Subtype.ext rfl⟩
    rw [himg]; exact (hVopen.inter Metric.isOpen_ball).preimage continuous_subtype_val
  let f : Quotient (@MulAction.orbitRel C.IsotropyGroup _ _ act) → target :=
    Quotient.lift (fun z ↦ ⟨C.proj (inc z), ⟨inc z, z.2, rfl⟩⟩) fun z₁ z₂ ⟨g, hg⟩ ↦ by
      apply Subtype.ext
      change C.proj (inc z₁) = C.proj (inc z₂)
      have h1 : act.smul g z₂ = z₁ := hg
      rw [← h1, hinc_smul g z₂, C.proj_smul]
  have hf_cont : Continuous f :=
    Continuous.quotient_lift
      ((C.proj.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _) _
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quotient.ind with
      | _ z₁ =>
      induction b using Quotient.ind with
      | _ z₂ =>
      intro hab
      have hproj : C.proj (inc z₁) = C.proj (inc z₂) :=
        congrArg (Subtype.val : target → B) hab
      have hq : Quotient.mk'' (inc z₁) = Quotient.mk'' (inc z₂) :=
        C.quotientHomeomorph.injective (Subtype.ext hproj)
      obtain ⟨g, hg⟩ := Quotient.exact' hq
      refine @Quotient.sound' _ (@MulAction.orbitRel C.IsotropyGroup _ _ act) z₁ z₂ ⟨g, ?_⟩
      change act.smul g z₂ = z₁
      apply Subtype.ext
      have hEq : (inc (act.smul g z₂)).1 = (inc z₁).1 :=
        congrArg Subtype.val ((hinc_smul g z₂).trans hg)
      exact hEq
    · rintro ⟨b, ⟨y, hyU, rfl⟩⟩
      exact ⟨@Quotient.mk'' _ (@MulAction.orbitRel C.IsotropyGroup _ _ act) ⟨y.1, hyU⟩,
        Subtype.ext rfl⟩
  have hf_open : IsOpenMap f := by
    intro W hW
    have hpre : IsOpen ((@Quotient.mk'' _ (@MulAction.orbitRel C.IsotropyGroup _ _ act)) ⁻¹' W) :=
      hW.preimage continuous_quotient_mk'
    have hEq : (Subtype.val : target → B) '' (f '' W) =
        C.proj '' (inc ''
          ((@Quotient.mk'' _ (@MulAction.orbitRel C.IsotropyGroup _ _ act)) ⁻¹' W)) := by
      ext b; simp only [Set.mem_image, Set.mem_preimage]; constructor
      · rintro ⟨_, ⟨a, haW, rfl⟩, rfl⟩
        obtain ⟨z, rfl⟩ := Quotient.exists_rep a; exact ⟨inc z, ⟨z, haW, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hzW, rfl⟩, rfl⟩
        exact ⟨f (@Quotient.mk'' _ (@MulAction.orbitRel C.IsotropyGroup _ _ act) z),
          ⟨_, hzW, rfl⟩, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨C.proj '' (inc ''
        ((@Quotient.mk'' _ (@MulAction.orbitRel C.IsotropyGroup _ _ act)) ⁻¹' W)),
      C.isOpenMap_proj _ (hinc_open _ hpre), ?_⟩
    ext ⟨b, hb⟩
    simp only [Set.mem_preimage, ← hEq, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨_, _, hy, rfl⟩; exact hy
    · intro hbW; exact ⟨b, hb, hbW, rfl⟩
  let hOE := IsOpenEmbedding.of_continuous_injective_isOpenMap hf_cont hf_bij.1 hf_open
  exact (hOE.toHomeomorph.trans (Homeomorph.setCongr hf_bij.2.range_eq)).trans
    (Homeomorph.Set.univ target)

/-- Restricting a centered ball chart on `Metric.ball 0 r` to a smaller concentric ball
`Metric.ball 0 r'` (`0 < r' ≤ r`), keeping the same isotropy group and linear action. -/
@[expose] noncomputable def restrictBallChart (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {r r' : ℝ} (hr' : 0 < r')
    (hcs : C.chartSet = Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r)
    (hr'r : r' ≤ r) :
    OrbifoldChart.{u, v} B dim where
  chartSet := Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r'
  isOpen_chartSet := Metric.isOpen_ball
  IsotropyGroup := C.IsotropyGroup
  groupInst := C.groupInst
  finiteGroup := C.finiteGroup
  mulAction := ballOrthogonalMulAction ρ r'
  faithfulSMul := by
    let _ := C.faithfulSMul
    exact faithfulSMul_of_ball ρ hr' (fun g hg ↦ eq_of_smul_eq_smul (α := C.chartSet) fun u ↦
      Subtype.ext <| by rw [hρ, one_smul]; exact hg u.1)
      (instAct := ballOrthogonalMulAction ρ r')
      (fun _ _ ↦ rfl)
  contMDiff_smul g := by
    let Uo : Opens (EuclideanSpace ℝ (Fin dim)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r', Metric.isOpen_ball⟩
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff Uo _).1 ?_
    exact (ρ g).toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val
  targetSet := C.proj '' {y : C.chartSet | y.1 ∈ Metric.ball 0 r'}
  isOpen_targetSet := C.isOpenMap_proj _ (Metric.isOpen_ball.preimage continuous_subtype_val)
  quotientHomeomorph := restrictBallQuotientHomeomorph C ρ hρ hcs hr'r

/-- The action of `restrictBallChart` agrees with `ρ`. -/
theorem restrictBallChart_smul_val (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {r r' : ℝ} (hr' : 0 < r')
    (hcs : C.chartSet = Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r)
    (hr'r : r' ≤ r)
    (g : (restrictBallChart C ρ hρ hr' hcs hr'r).IsotropyGroup)
    (z : (restrictBallChart C ρ hρ hr' hcs hr'r).chartSet) :
    (g • z).1 = ρ g z.1 := rfl

/-- `restrictBallChart` inherits `FaithfulSMul` from `C`. -/
theorem restrictBallChart_faithfulSMul (C : OrbifoldChart.{u, v} B dim)
    [FaithfulSMul C.IsotropyGroup C.chartSet]
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {r r' : ℝ} (hr' : 0 < r')
    (hcs : C.chartSet = Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r)
    (hr'r : r' ≤ r) :
    FaithfulSMul (restrictBallChart C ρ hρ hr' hcs hr'r).IsotropyGroup
      (restrictBallChart C ρ hρ hr' hcs hr'r).chartSet :=
  faithfulSMul_of_ball ρ hr' (fun g hg ↦ eq_of_smul_eq_smul (α := C.chartSet) fun u ↦
    Subtype.ext <| by rw [hρ, one_smul]; exact hg u.1)
    (instAct := ballOrthogonalMulAction ρ r')
    (restrictBallChart_smul_val C ρ hρ hr' hcs hr'r)

/-- The canonical inclusion `ChartTransition` from `restrictBallChart` into `C`. -/
noncomputable def restrictBallChartTransition (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {r r' : ℝ} (hr' : 0 < r')
    (hcs : C.chartSet = Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r)
    (hr'r : r' ≤ r) :
    ChartTransition (restrictBallChart C ρ hρ hr' hcs hr'r) C :=
  let Cr := restrictBallChart C ρ hρ hr' hcs hr'r
  have hsub : Cr.chartSet ⊆ C.chartSet := hcs.symm ▸ Metric.ball_subset_ball hr'r
  have hsub_opens : Cr.chartOpens ≤ C.chartOpens := hsub
  { toFun := fun z ↦ ⟨z.1, hsub z.2⟩
    contMDiff := by
      let f_op : Cr.chartOpens → C.chartOpens := Opens.inclusion hsub_opens
      exact (TauCeti.ContMDiff.subtypeVal_comp_iff C.chartOpens f_op).1 contMDiff_subtype_val
    mfderiv_injective := fun z v w hvw ↦ by
      have h1 := TauCeti.Manifold.mfderiv_inclusion_apply hsub_opens z v
      have h2 := TauCeti.Manifold.mfderiv_inclusion_apply hsub_opens z w
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          (Opens.inclusion hsub_opens) z v =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          (Opens.inclusion hsub_opens) z w at hvw
      rwa [h1, h2] at hvw
    isEmbedding := IsEmbedding.inclusion hsub
    proj_apply := fun _ ↦ rfl
    equivariant := ⟨MonoidHom.id _, Function.injective_id, fun g z ↦
      Subtype.ext (hρ g ⟨z.1, hsub z.2⟩).symm⟩ }

/-- `restrictBallChartTransition` preserves the underlying Euclidean vector. -/
@[simp]
theorem restrictBallChartTransition_val (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {r r' : ℝ} (hr' : 0 < r')
    (hcs : C.chartSet = Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) r)
    (hr'r : r' ≤ r) (z : (restrictBallChart C ρ hρ hr' hcs hr'r).chartSet) :
    (restrictBallChartTransition C ρ hρ hr' hcs hr'r z).1 = z.1 := by rfl

end CenteredBallChart

/-! ### 3. Finite Centered Polytopal Atlas on a Compact Orbifold -/

section FinitePolytopeAtlas

/-- **Finite centered polytopal atlas**: on a compact space `B` covered by faithful linear
orthogonal orbifold charts, there exists a finite family of centered orthogonal ball charts
`(C_j, r_j, ρ_j, e_j)` and `H_j`-invariant compact convex polytopes `Q_j ⊆ Metric.ball 0 (r_j)`
with `0 ∈ interior (Q_j)` such that the projected interiors of `(1 / 2) • Q_j` cover `B`. -/
theorem exists_finite_centered_polytope_atlas {B : Type u} [TopologicalSpace B] [CompactSpace B]
    {dim : ℕ} {Index : Type*}
    (charts : Index → OrbifoldChart.{u, v} B dim)
    (cover : ⋃ i : Index, (charts i).targetSet = Set.univ)
    (faithfulSMul : ∀ i : Index, FaithfulSMul (charts i).IsotropyGroup (charts i).chartSet)
    (linearAction : ∀ i : Index, (charts i).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (linearAction_apply : ∀ (i : Index) (g : (charts i).IsotropyGroup) (x : (charts i).chartSet),
      (g • x).1 = linearAction i g x.1) :
    ∃ (m : ℕ)
      (r : Fin m → ℝ)
      (_ : ∀ j, 0 < r j)
      (C : Fin m → OrbifoldChart.{u, v} B dim)
      (_ : ∀ j, FaithfulSMul (C j).IsotropyGroup (C j).chartSet)
      (ρ : ∀ j, (C j).IsotropyGroup →*
        (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
      (idx : Fin m → Index)
      (_ : ∀ j, ChartTransition (C j) (charts (idx j)))
      (Q : Fin m → Set (EuclideanSpace ℝ (Fin dim))),
      (∀ j, (C j).chartSet = Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) (r j)) ∧
      (∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ j g x.1) ∧
      (∀ j, Cslib.Polyhedra.IsPolytope (Q j)) ∧
      (∀ j, Q j ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin dim)) (r j)) ∧
      (∀ j, (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior (Q j)) ∧
      (∀ j (g : (C j).IsotropyGroup), ρ j g '' Q j = Q j) ∧
      (⋃ j : Fin m, (C j).proj ''
        {z : (C j).chartSet | z.1 ∈ interior ((1 / 2 : ℝ) • Q j)} = Set.univ) ∧
      (⋃ j : Fin m, (C j).proj ''
        {z : (C j).chartSet | z.1 ∈ (1 / 2 : ℝ) • Q j} = Set.univ) := by
  classical
  have hpt : ∀ b : B,
      ∃ (i : Index) (r : ℝ) (hr : 0 < r) (Cb : OrbifoldChart.{u, v} B dim)
        (_ : FaithfulSMul Cb.IsotropyGroup Cb.chartSet)
        (ρb : Cb.IsotropyGroup →*
          (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
        (_ : ChartTransition Cb (charts i))
        (Qb : Set (EuclideanSpace ℝ (Fin dim))),
        Cb.chartSet = Metric.ball 0 r ∧
        (∀ (g : Cb.IsotropyGroup) (x : Cb.chartSet), (g • x).1 = ρb g x.1) ∧
        Cslib.Polyhedra.IsPolytope Qb ∧
        Qb ⊆ Metric.ball 0 r ∧
        (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Qb ∧
        (∀ g : Cb.IsotropyGroup, ρb g '' Qb = Qb) ∧
        b ∈ Cb.proj '' {z : Cb.chartSet | z.1 ∈ interior ((1 / 2 : ℝ) • Qb)} := by
    intro b
    have hb_cov : b ∈ ⋃ i : Index, (charts i).targetSet := cover.symm ▸ Set.mem_univ b
    obtain ⟨i, hbi⟩ := Set.mem_iUnion.1 hb_cov
    let _ := faithfulSMul i
    obtain ⟨r, hr, Cb, hF, ρb, e, hcs, hρb, hproj0⟩ :=
      exists_centeredBallChart (charts i) (linearAction i) (linearAction_apply i) hbi
    obtain ⟨Qb, hQb_poly, hQb_sub, hQb_zero, hQb_inv⟩ :=
      exists_equivariant_polytope_nhds ρb hr
    have h0_half : (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior ((1 / 2 : ℝ) • Qb) := by
      have hsm : (1 / 2 : ℝ) • interior Qb = interior ((1 / 2 : ℝ) • Qb) :=
        (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).image_interior Qb
      rw [← hsm]
      exact ⟨0, hQb_zero, smul_zero _⟩
    exact ⟨i, r, hr, Cb, hF, ρb, e, Qb, hcs, hρb, hQb_poly, hQb_sub, hQb_zero, hQb_inv,
      ⟨⟨0, hcs.symm ▸ Metric.mem_ball_self hr⟩, h0_half, hproj0⟩⟩
  let idx_b : B → Index := fun b ↦ (hpt b).choose
  let r_b : B → ℝ := fun b ↦ (hpt b).choose_spec.choose
  let hr_b : ∀ b, 0 < r_b b := fun b ↦ (hpt b).choose_spec.choose_spec.choose
  let C_b : B → OrbifoldChart.{u, v} B dim := fun b ↦
    (hpt b).choose_spec.choose_spec.choose_spec.choose
  let hF_b : ∀ b, FaithfulSMul (C_b b).IsotropyGroup (C_b b).chartSet := fun b ↦
    (hpt b).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let ρ_b : ∀ b, (C_b b).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)) := fun b ↦
    (hpt b).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let e_b : ∀ b, ChartTransition (C_b b) (charts (idx_b b)) := fun b ↦
    (hpt b).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let Q_b : B → Set (EuclideanSpace ℝ (Fin dim)) := fun b ↦
    (hpt b).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      |>.choose_spec.choose
  have hspec : ∀ b,
      (C_b b).chartSet = Metric.ball 0 (r_b b) ∧
      (∀ (g : (C_b b).IsotropyGroup) (x : (C_b b).chartSet), (g • x).1 = ρ_b b g x.1) ∧
      Cslib.Polyhedra.IsPolytope (Q_b b) ∧
      Q_b b ⊆ Metric.ball 0 (r_b b) ∧
      (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior (Q_b b) ∧
      (∀ g : (C_b b).IsotropyGroup, ρ_b b g '' Q_b b = Q_b b) ∧
      b ∈ (C_b b).proj '' {z : (C_b b).chartSet | z.1 ∈ interior ((1 / 2 : ℝ) • Q_b b)} :=
    fun b ↦
      (hpt b).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
        |>.choose_spec.choose_spec
  let U : B → Set B := fun b ↦
    (C_b b).proj '' {z : (C_b b).chartSet | z.1 ∈ interior ((1 / 2 : ℝ) • Q_b b)}
  have hU_open : ∀ b, IsOpen (U b) := fun b ↦
    (C_b b).isOpenMap_proj _ (isOpen_interior.preimage continuous_subtype_val)
  have hU_cov : (Set.univ : Set B) ⊆ ⋃ b : B, U b := fun b _ ↦
    Set.mem_iUnion.2 ⟨b, (hspec b).2.2.2.2.2.2⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let eFin : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let pt : Fin s.card → B := fun j ↦ (eFin j).1
  have hcov_int : ⋃ j : Fin s.card, U (pt j) = Set.univ := by
    refine Set.eq_univ_of_forall fun b ↦ ?_
    obtain ⟨b', hb's, hbb'⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ b))
    exact Set.mem_iUnion.2 ⟨eFin.symm ⟨b', hb's⟩, by simpa [pt] using hbb'⟩
  have hcov_cl : ⋃ j : Fin s.card,
      (C_b (pt j)).proj '' {z : (C_b (pt j)).chartSet | z.1 ∈ (1 / 2 : ℝ) • Q_b (pt j)} =
      Set.univ := by
    refine Set.eq_univ_of_forall fun b ↦ ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov_int.symm ▸ Set.mem_univ b)
    rcases hj with ⟨z, hz, rfl⟩
    exact Set.mem_iUnion.2 ⟨j, ⟨z, interior_subset (s := (1 / 2 : ℝ) • Q_b (pt j)) hz, rfl⟩⟩
  exact ⟨s.card, fun j ↦ r_b (pt j), fun j ↦ hr_b (pt j), fun j ↦ C_b (pt j),
    fun j ↦ hF_b (pt j), fun j ↦ ρ_b (pt j), fun j ↦ idx_b (pt j), fun j ↦ e_b (pt j),
    fun j ↦ Q_b (pt j),
    fun j ↦ (hspec (pt j)).1,
    fun j ↦ (hspec (pt j)).2.1,
    fun j ↦ (hspec (pt j)).2.2.1,
    fun j ↦ (hspec (pt j)).2.2.2.1,
    fun j ↦ (hspec (pt j)).2.2.2.2.1,
    fun j ↦ (hspec (pt j)).2.2.2.2.2.1,
    hcov_int, hcov_cl⟩

end FinitePolytopeAtlas

end PaperLib.Geometry.Orbifold
