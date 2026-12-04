module

public import PaperLib.Dynamics.Torus.KroneckerClosure
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Subgroup
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.ZLattice.DenseSubgroup
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Closed Subgroups and Non-Resonant Ergodicity on Unit Tori

This module develops four interrelated structural tools for translations and closed subgroups on
finite-dimensional real vector spaces and unit additive tori `UnitAddTorus d`:

1. **Ergodicity of non-resonant torus translations**: a translation `x ↦ torusMk α + x` on
   `UnitAddTorus d` (`[Fintype d]`) is ergodic for `volume` if and only if `IsNonResonantModZ α`
   (`UnitAddTorus.ergodic_add_left_torusMk_iff`), whence every a.e.-invariant measurable real
   function is a.e. constant (`UnitAddTorus.ae_eq_const_of_isNonResonantModZ_invariant`).
2. **Bourbaki decomposition of closed additive subgroups**: for any additive subgroup `H` of a real
   vector space `E`, `AddSubgroup.largestSubspace H` is the largest real subspace contained in `H`;
   when `E` is finite-dimensional normed and `H` is closed, `H` splits as
   `H.largestSubspace ⊔ (H ⊓ W)` for any complement `W` of `H.largestSubspace`, with discrete
   intersection `H ⊓ W` (`AddSubgroup.discreteTopology_inf_of_isCompl_largestSubspace`,
   `AddSubgroup.exists_pos_forall_mem_inf_eq_zero`).
3. **Closed subgroups of `UnitAddTorus d` and rational-coset linear lines**: lifting a closed
   subgroup `H ≤ UnitAddTorus d` to `Htilde = H.comap (torusMkAddMonoidHom d)` yields a positive
   integer `m` such that `m • x ∈ Htilde.largestSubspace + ℤ^d` for all `x ∈ Htilde`
   (`UnitAddTorus.exists_pos_nsmul_mem_largestSubspace_add_int`). Applied to the topological
   closure of `ℤ · (q • torusMk f)`, this decomposes `f = f₀ + v` with `f₀ : d → ℚ` and
   `torusMk (t • v)` inside the orbit closure for all `t : ℝ`
   (`UnitAddTorus.exists_rat_add_line_subset_closure_zsmul`).
4. **Primitive vectors in `ℤ²` and unimodular change of basis**: characterization of
   `Module.IsUnimodular ℤ h` by `Int.gcd (h 0) (h 1) = 1`
   (`Module.isUnimodular_fin_two_iff_gcd_eq_one`) and construction of `A : GL (Fin 2) ℤ` with
   `det A = 1` sending `h` to `![0, 1]` together with the induced dot-product and Fourier-mode
   reduction (`Matrix.exists_gl_fin_two_mulVec_eq_e1`,
   `Matrix.exists_gl_fin_two_transpose_mulVec_eq_e1`,
   `UnitAddTorus.exists_sl_fin_two_for_primitive`).

## Main declarations

- `UnitAddTorus.ergodic_add_left_torusMk_of_isNonResonantModZ`,
  `UnitAddTorus.ergodic_add_left_torusMk_iff`,
  `UnitAddTorus.ae_eq_const_of_isNonResonantModZ_invariant`,
  `UnitAddTorus.ergodic_add_left_torusMk_sqrt_two_fin_one`,
  `UnitAddTorus.not_ergodic_add_left_torusMk_zero`.
- `AddSubgroup.largestSubspace`, `AddSubgroup.mem_largestSubspace`,
  `AddSubgroup.largestSubspace_le_toAddSubgroup`, `AddSubgroup.le_largestSubspace_iff`,
  `AddSubgroup.isClosed_largestSubspace`, `AddSubgroup.eq_largestSubspace_sup_inf`,
  `AddSubgroup.discreteTopology_inf_of_isCompl_largestSubspace`,
  `AddSubgroup.exists_pos_forall_mem_inf_eq_zero`,
  `AddSubgroup.exists_isCompl_discreteTopology_and_eq_sup_inf`.
- `UnitAddTorus.isClosed_comap_torusMk`, `UnitAddTorus.intCast_mem_comap_torusMk`,
  `UnitAddTorus.closure_range_mul_zsmul_eq_topologicalClosure_zmultiples`,
  `UnitAddTorus.exists_pos_nsmul_mem_largestSubspace_add_int`,
  `UnitAddTorus.exists_rat_add_line_subset_closure_zsmul`.
- `Module.isUnimodular_fin_two_iff_gcd_eq_one`,
  `Matrix.dotProduct_map_mulVec_eq_of_transpose_mulVec_eq_e1`,
  `Matrix.exists_gl_fin_two_transpose_mulVec_eq_e1`,
  `Matrix.exists_gl_fin_two_mulVec_eq_e1`,
  `UnitAddTorus.exists_sl_fin_two_for_primitive`.
- Concrete witnesses and sharpness:
  `AddSubgroup.largestSubspace_zmultiples_one_real`,
  `AddSubgroup.largestSubspace_top_prod_zmultiples_one`,
  `AddSubgroup.largestSubspace_comap_proj_one_zmultiples_one`,
  `AddSubgroup.largestSubspace_ratCast_range`,
  `AddSubgroup.not_discreteTopology_ratCast_range`,
  `Matrix.exists_gl_fin_two_mulVec_eq_e1_two_three`,
  `Matrix.not_exists_gl_fin_two_mulVec_eq_e1_two_four`.
-/

@[expose] public section

namespace UnitAddTorus

section ErgodicTranslation

open MeasureTheory

variable {d : Type*} [Fintype d]

/-- Left translation by `torusMk α` on `UnitAddTorus d` is ergodic with respect to Haar `volume`
whenever `α : d → ℝ` satisfies `IsNonResonantModZ α`. -/
theorem ergodic_add_left_torusMk_of_isNonResonantModZ {α : d → ℝ} (hα : IsNonResonantModZ α) :
    Ergodic (fun x : UnitAddTorus d ↦ torusMk α + x) (volume : Measure (UnitAddTorus d)) :=
  ergodic_add_left_of_denseRange_nsmul (denseRange_nsmul_torusMk_of_isNonResonantModZ hα)
    (volume : Measure (UnitAddTorus d))

/-- Left translation by `torusMk α` on `UnitAddTorus d` is ergodic with respect to `volume` if and
only if `α : d → ℝ` is non-resonant modulo `ℤ^d`. -/
theorem ergodic_add_left_torusMk_iff {α : d → ℝ} :
    Ergodic (fun x : UnitAddTorus d ↦ torusMk α + x) (volume : Measure (UnitAddTorus d)) ↔
      IsNonResonantModZ α := by
  refine ⟨fun herg ↦ isNonResonantModZ_iff_mFourier_torusMk_ne_one.mpr fun k hk h1 ↦ ?_,
    ergodic_add_left_torusMk_of_isNonResonantModZ⟩
  have hinv :
      ((mFourier k : UnitAddTorus d → ℂ) ∘ fun x ↦ torusMk α + x) =ᵐ[volume]
        (mFourier k : UnitAddTorus d → ℂ) :=
    Filter.EventuallyEq.of_eq <| funext fun x ↦ by
      simp [Function.comp_apply, mFourier_apply_add, h1]
  obtain ⟨c, hc⟩ :=
    herg.ae_eq_const_of_ae_eq_comp_ae (mFourier k).continuous.aestronglyMeasurable hinv
  have hint : ∫ x : UnitAddTorus d, mFourier k x = c := by
    calc ∫ x : UnitAddTorus d, mFourier k x
        = ∫ _ : UnitAddTorus d, c := integral_congr_ae hc
      _ = c := by simp
  have hc0 : c = 0 := by
    rw [TauCeti.UnitAddTorus.integral_mFourier] at hint
    simpa [hk] using hint.symm
  have hzero : ∀ᵐ x : UnitAddTorus d ∂volume, mFourier k x = 0 := by
    filter_upwards [hc] with x hx
    simpa [hc0] using hx
  obtain ⟨x, hx⟩ := hzero.exists
  have hnorm : ‖mFourier k x‖ = 1 := norm_mFourier_apply k x
  simp [hx] at hnorm

/-- Any a.e.-measurable real function on `UnitAddTorus d` that is a.e. invariant under a
non-resonant translation `x ↦ torusMk α + x` is a.e. equal to a constant. -/
theorem ae_eq_const_of_isNonResonantModZ_invariant {α : d → ℝ} (hα : IsNonResonantModZ α)
    {f : UnitAddTorus d → ℝ} (hf : AEMeasurable f (volume : Measure (UnitAddTorus d)))
    (hinv : (fun x ↦ f (torusMk α + x)) =ᵐ[volume] f) :
    ∃ c : ℝ, f =ᵐ[volume] fun _ ↦ c :=
  (ergodic_add_left_torusMk_of_isNonResonantModZ hα).ae_eq_const_of_ae_eq_comp_ae
    hf.aestronglyMeasurable hinv

/-- Concrete ergodic witness: translation by `√2` on `UnitAddTorus (Fin 1)` is ergodic for
`volume`. -/
theorem ergodic_add_left_torusMk_sqrt_two_fin_one :
    Ergodic (fun x : UnitAddTorus (Fin 1) ↦ torusMk (fun _ ↦ √2) + x)
      (volume : Measure (UnitAddTorus (Fin 1))) :=
  ergodic_add_left_torusMk_of_isNonResonantModZ isNonResonantModZ_const_sqrt_two_fin_one

/-- Concrete non-ergodic witness: the trivial translation by `0` on `UnitAddTorus d` (`Nonempty d`)
is not ergodic for `volume`. -/
theorem not_ergodic_add_left_torusMk_zero [Nonempty d] :
    ¬ Ergodic (fun x : UnitAddTorus d ↦ torusMk (0 : d → ℝ) + x)
      (volume : Measure (UnitAddTorus d)) :=
  fun h ↦ not_isNonResonantModZ_zero (ergodic_add_left_torusMk_iff.mp h)

end ErgodicTranslation

end UnitAddTorus

namespace AddSubgroup

section LargestSubspaceAlgebraic

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The largest real vector subspace contained in an additive subgroup `H ≤ E`, namely
`{v : E | ∀ t : ℝ, t • v ∈ H}`. -/
def largestSubspace (H : AddSubgroup E) : Submodule ℝ E where
  carrier := {v : E | ∀ t : ℝ, t • v ∈ H}
  zero_mem' t := by simp
  add_mem' hv hw t := by simpa [smul_add] using H.add_mem (hv t) (hw t)
  smul_mem' c v hv t := by simpa [smul_smul] using hv (t * c)

/-- Underlying carrier set of `AddSubgroup.largestSubspace H`. -/
lemma coe_largestSubspace (H : AddSubgroup E) :
    (H.largestSubspace : Set E) = {v : E | ∀ t : ℝ, t • v ∈ H} := rfl

/-- Membership characterization of `AddSubgroup.largestSubspace H`. -/
@[simp, grind =] lemma mem_largestSubspace {H : AddSubgroup E} {v : E} :
    v ∈ H.largestSubspace ↔ ∀ t : ℝ, t • v ∈ H := Iff.rfl

/-- `H.largestSubspace` is contained in `H` as an additive subgroup. -/
theorem largestSubspace_le_toAddSubgroup (H : AddSubgroup E) :
    H.largestSubspace.toAddSubgroup ≤ H :=
  fun _ hv ↦ by simpa using hv 1

/-- Universal property of `H.largestSubspace`: a real subspace `V ≤ E` is contained in
`H.largestSubspace` iff `V.toAddSubgroup ≤ H`. -/
theorem le_largestSubspace_iff {H : AddSubgroup E} {V : Submodule ℝ E} :
    V ≤ H.largestSubspace ↔ V.toAddSubgroup ≤ H :=
  ⟨fun h _ hv ↦ H.largestSubspace_le_toAddSubgroup (h hv), fun h _ hv t ↦ h (V.smul_mem t hv)⟩

/-- The largest subspace of `⊤ : AddSubgroup E` is `⊤`. -/
@[simp] theorem largestSubspace_top : (⊤ : AddSubgroup E).largestSubspace = ⊤ := by
  ext v; simp

/-- The largest subspace of `⊥ : AddSubgroup E` is `⊥`. -/
@[simp] theorem largestSubspace_bot : (⊥ : AddSubgroup E).largestSubspace = ⊥ := by
  ext v
  simp only [mem_largestSubspace, mem_bot, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1, fun hv t ↦ by simp [hv]⟩

/-- `largestSubspace` commutes with binary infima. -/
theorem largestSubspace_inf (H₁ H₂ : AddSubgroup E) :
    (H₁ ⊓ H₂).largestSubspace = H₁.largestSubspace ⊓ H₂.largestSubspace := by
  ext v
  simp [forall_and]

/-- `largestSubspace` commutes with pullback along an `ℝ`-linear map. -/
theorem largestSubspace_comap (f : E →ₗ[ℝ] F) (K : AddSubgroup F) :
    (K.comap f.toAddMonoidHom).largestSubspace = K.largestSubspace.comap f := by
  ext v
  simp [map_smul]

/-- `largestSubspace` commutes with products of additive subgroups. -/
theorem largestSubspace_prod (H₁ : AddSubgroup E) (H₂ : AddSubgroup F) :
    (H₁.prod H₂).largestSubspace = H₁.largestSubspace.prod H₂.largestSubspace := by
  ext ⟨x, y⟩
  simp [AddSubgroup.mem_prod, forall_and]

/-- Algebraic splitting of an additive subgroup `H ≤ E` along any complementary subspace `W` of
`H.largestSubspace`: `H = H.largestSubspace ⊔ (H ⊓ W)`. -/
theorem eq_largestSubspace_sup_inf {H : AddSubgroup E} {W : Submodule ℝ E}
    (hW : IsCompl H.largestSubspace W) :
    H = H.largestSubspace.toAddSubgroup ⊔ (H ⊓ W.toAddSubgroup) := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le H.largestSubspace_le_toAddSubgroup inf_le_left)
  have hx_sup : x ∈ H.largestSubspace ⊔ W := by
    rw [hW.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hvH : v ∈ H := H.largestSubspace_le_toAddSubgroup hv
  have hwH : w ∈ H := by simpa using H.sub_mem hx hvH
  exact add_mem (AddSubgroup.mem_sup_left hv) (AddSubgroup.mem_sup_right ⟨hwH, hw⟩)

end LargestSubspaceAlgebraic

section LargestSubspaceTopological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- If `H ≤ E` is closed and scalar multiplication by `ℝ` is continuous, then `H.largestSubspace`
is closed. -/
theorem isClosed_largestSubspace {H : AddSubgroup E} (hH : IsClosed (H : Set E)) :
    IsClosed (H.largestSubspace : Set E) := by
  have heq : (H.largestSubspace : Set E) = ⋂ t : ℝ, (fun v : E ↦ t • v) ⁻¹' (H : Set E) := by
    ext v; simp
  rw [heq]
  exact isClosed_iInter fun t ↦ hH.preimage (continuous_const_smul t)

end LargestSubspaceTopological

section BourbakiClosedSubgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Bourbaki discreteness theorem on a complement**: if `H ≤ E` is a closed additive subgroup of
a finite-dimensional real normed space and `W` is a complementary subspace to `H.largestSubspace`,
then `H ⊓ W.toAddSubgroup` is discrete. -/
theorem discreteTopology_inf_of_isCompl_largestSubspace {H : AddSubgroup E}
    (hH : IsClosed (H : Set E)) {W : Submodule ℝ E} (hW : IsCompl H.largestSubspace W) :
    DiscreteTopology (H ⊓ W.toAddSubgroup : AddSubgroup E) := by
  refine discreteTopology_of_isClosed_of_forall_smul_mem
    (G := H ⊓ W.toAddSubgroup) (hH.inter W.isClosed_of_finiteDimensional) fun v hv ↦ ?_
  have hvV : v ∈ H.largestSubspace := fun t ↦ (hv t).1
  have hvW : v ∈ W := by simpa using (hv 1).2
  exact (Submodule.disjoint_def.mp hW.disjoint) v hvV hvW

/-- Metric isolation form of Bourbaki's discreteness theorem: if `H ≤ E` is closed and `W` is a
complement to `H.largestSubspace`, there exists `ε > 0` such that `0` is the only element of
`H ∩ W` of norm less than `ε`. -/
theorem exists_pos_forall_mem_inf_eq_zero {H : AddSubgroup E} (hH : IsClosed (H : Set E))
    {W : Submodule ℝ E} (hW : IsCompl H.largestSubspace W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ H, x ∈ W → ‖x‖ < ε → x = 0 := by
  have _ : DiscreteTopology (H ⊓ W.toAddSubgroup : AddSubgroup E) :=
    discreteTopology_inf_of_isCompl_largestSubspace hH hW
  have hopen : IsOpen ({(0 : (H ⊓ W.toAddSubgroup : AddSubgroup E))} :
      Set (H ⊓ W.toAddSubgroup : AddSubgroup E)) :=
    discreteTopology_iff_isOpen_singleton_zero.mp inferInstance
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_singleton_iff.mp hopen
  refine ⟨ε, hε, fun x hxH hxW hxnorm ↦ ?_⟩
  let y : (H ⊓ W.toAddSubgroup : AddSubgroup E) := ⟨x, hxH, hxW⟩
  have hdist : dist y 0 < ε := by
    simpa [y, Subtype.dist_eq, dist_zero_right] using hxnorm
  exact congrArg Subtype.val (hball y hdist)

/-- **Bourbaki classification of closed additive subgroups** of a finite-dimensional real normed
space `E`: every closed `H : AddSubgroup E` admits a complementary subspace `W` to
`H.largestSubspace` such that `H ⊓ W.toAddSubgroup` is discrete and
`H = H.largestSubspace.toAddSubgroup ⊔ (H ⊓ W.toAddSubgroup)`. -/
theorem exists_isCompl_discreteTopology_and_eq_sup_inf {H : AddSubgroup E}
    (hH : IsClosed (H : Set E)) :
    ∃ W : Submodule ℝ E,
      IsCompl H.largestSubspace W ∧
      DiscreteTopology (H ⊓ W.toAddSubgroup : AddSubgroup E) ∧
      H = H.largestSubspace.toAddSubgroup ⊔ (H ⊓ W.toAddSubgroup) := by
  obtain ⟨W, hW⟩ := H.largestSubspace.exists_isCompl
  exact ⟨W, hW, discreteTopology_inf_of_isCompl_largestSubspace hH hW,
    eq_largestSubspace_sup_inf hW⟩

end BourbakiClosedSubgroup

section LargestSubspaceWitnesses

/-- The largest real subspace contained in `ℤ = AddSubgroup.zmultiples (1 : ℝ)` is `⊥`. -/
theorem largestSubspace_zmultiples_one_real :
    (AddSubgroup.zmultiples (1 : ℝ)).largestSubspace = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hhalf : (1 / 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    have h := hv ((2 * v)⁻¹)
    have heq : (2 * v)⁻¹ • v = (1 / 2 : ℝ) := by
      rw [smul_eq_mul]
      field_simp [hv0]
    rwa [heq] at h
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hhalf
  simp only [zsmul_eq_mul, mul_one] at hz
  have h2z : (2 * z : ℤ) = 1 :=
    Int.cast_injective (by push_cast; linarith : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
  omega

/-- The largest real subspace of `ℝ × ℤ` inside `ℝ × ℝ` is `ℝ × {0}`. -/
theorem largestSubspace_top_prod_zmultiples_one :
    ((⊤ : AddSubgroup ℝ).prod (AddSubgroup.zmultiples (1 : ℝ))).largestSubspace =
      (⊤ : Submodule ℝ ℝ).prod ⊥ := by
  rw [largestSubspace_prod, largestSubspace_top, largestSubspace_zmultiples_one_real]

/-- The largest real subspace of `{x : Fin 2 → ℝ | ∃ z : ℤ, x 1 = z}` inside `Fin 2 → ℝ` is the
first coordinate axis `{x : Fin 2 → ℝ | x 1 = 0}`. -/
theorem largestSubspace_comap_proj_one_zmultiples_one :
    ((AddSubgroup.zmultiples (1 : ℝ)).comap
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
          (1 : Fin 2)).toAddMonoidHom).largestSubspace =
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) := by
  rw [largestSubspace_comap, largestSubspace_zmultiples_one_real, Submodule.comap_bot]

/-- The non-closed subgroup `ℚ ≤ ℝ` also has trivial largest real subspace `⊥`. -/
theorem largestSubspace_ratCast_range :
    ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ).largestSubspace = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hsqrt : √2 ∈ ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ) := by
    have h := hv (√2 / v)
    have heq : (√2 / v) • v = √2 := by
      rw [smul_eq_mul]
      field_simp [hv0]
    rwa [heq] at h
  obtain ⟨q, hq⟩ := hsqrt
  exact irrational_sqrt_two ⟨q, hq⟩

/-- Sharpness of the closedness hypothesis in Bourbaki's discreteness theorem: `ℚ ≤ ℝ` has
`largestSubspace = ⊥` (so `W = ⊤` is a complement) yet is not discrete. -/
theorem not_discreteTopology_ratCast_range :
    ¬ DiscreteTopology (((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ)) := by
  intro hdisc
  have hopen : IsOpen ({(0 : ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ))} :
      Set ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ)) :=
    discreteTopology_iff_isOpen_singleton_zero.mp hdisc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_singleton_iff.mp hopen
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let q : ℚ := (n + 1 : ℚ)⁻¹
  have hq_mem : (q : ℝ) ∈ ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ) := ⟨q, rfl⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have hpos : (0 : ℚ) < q := by positivity
    exact_mod_cast hpos
  have hq_lt : ‖(q : ℝ)‖ < ε := by
    rw [Real.norm_of_nonneg hq_pos.le]
    simpa [q, one_div] using hn
  have hq_zero : (⟨(q : ℝ), hq_mem⟩ : ((Rat.castHom ℝ).toAddMonoidHom.range : AddSubgroup ℝ)) =
      0 :=
    hball ⟨(q : ℝ), hq_mem⟩ (by simpa [Subtype.dist_eq, dist_zero_right] using hq_lt)
  exact hq_pos.ne' (congrArg Subtype.val hq_zero)

end LargestSubspaceWitnesses

end AddSubgroup

namespace UnitAddTorus

section ClosedSubgroupTorus

open Topology

/-- Pulling back a closed additive subgroup of `UnitAddTorus d` along `torusMkAddMonoidHom d`
yields a closed additive subgroup of `d → ℝ`. -/
theorem isClosed_comap_torusMk {d : Type*} {H : AddSubgroup (UnitAddTorus d)}
    (hH : IsClosed (H : Set (UnitAddTorus d))) :
    IsClosed ((H.comap (torusMkAddMonoidHom d) : AddSubgroup (d → ℝ)) : Set (d → ℝ)) :=
  hH.preimage continuous_torusMk

/-- Every integer coordinate vector lies in the pullback of any additive subgroup of
`UnitAddTorus d` along `torusMkAddMonoidHom d`. -/
theorem intCast_mem_comap_torusMk {d : Type*} (H : AddSubgroup (UnitAddTorus d)) (z : d → ℤ) :
    (fun i ↦ (z i : ℝ)) ∈ H.comap (torusMkAddMonoidHom d) := by
  change torusMk (fun i ↦ (z i : ℝ)) ∈ H
  simp

/-- The closure of `{ (n * q) • torusMk f | n : ℤ }` coincides with the underlying set of the
closed additive subgroup `(AddSubgroup.zmultiples ((q : ℤ) • torusMk f)).topologicalClosure`. -/
theorem closure_range_mul_zsmul_eq_topologicalClosure_zmultiples {d : Type*} (f : d → ℝ) (q : ℕ) :
    closure (Set.range fun n : ℤ ↦ (n * (q : ℤ)) • torusMk f) =
      ((AddSubgroup.zmultiples ((q : ℤ) • torusMk f)).topologicalClosure :
        Set (UnitAddTorus d)) := by
  rw [AddSubgroup.topologicalClosure_coe]
  congr 1
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, (mul_zsmul (torusMk f) n (q : ℤ)).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, mul_zsmul (torusMk f) n (q : ℤ)⟩

/-- **Finite-index structure theorem for lifted closed torus subgroups**: for any closed additive
subgroup `H ≤ UnitAddTorus d` (`[Finite d]`), letting `Htilde := H.comap (torusMkAddMonoidHom d)`,
there exists `m > 0` such that `m • x ∈ Htilde.largestSubspace + ℤ^d` for every `x ∈ Htilde`. -/
theorem exists_pos_nsmul_mem_largestSubspace_add_int {d : Type*} [Finite d]
    {H : AddSubgroup (UnitAddTorus d)} (hH : IsClosed (H : Set (UnitAddTorus d))) :
    ∃ m : ℕ, 0 < m ∧
      ∀ x ∈ H.comap (torusMkAddMonoidHom d),
        ∃ v ∈ (H.comap (torusMkAddMonoidHom d)).largestSubspace, ∃ z : d → ℤ,
          m • x = v + fun i ↦ (z i : ℝ) := by
  cases nonempty_fintype d
  let Htilde : AddSubgroup (d → ℝ) := H.comap (torusMkAddMonoidHom d)
  have hHtilde : IsClosed (Htilde : Set (d → ℝ)) := isClosed_comap_torusMk hH
  let V : Submodule ℝ (d → ℝ) := Htilde.largestSubspace
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let P : (d → ℝ) →ₗ[ℝ] (d → ℝ) := W.subtype.comp (W.projectionOnto V hVW.symm)
  have hP_mem_W : ∀ y : d → ℝ, P y ∈ W := fun y ↦ (W.projectionOnto V hVW.symm y).2
  have hsub_mem_V : ∀ y : d → ℝ, y - P y ∈ V := fun y ↦ by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hVW.symm, map_sub]
    have hPW : W.projectionOnto V hVW.symm (P y) = W.projectionOnto V hVW.symm y :=
      Submodule.projectionOnto_apply_left hVW.symm (W.projectionOnto V hVW.symm y)
    rw [hPW, sub_self]
  have hP_mem_Htilde : ∀ y ∈ Htilde, P y ∈ Htilde := fun y hy ↦ by
    have hV : y - P y ∈ Htilde := Htilde.largestSubspace_le_toAddSubgroup (hsub_mem_V y)
    simpa using Htilde.sub_mem hy hV
  let D : AddSubgroup (d → ℝ) := Htilde ⊓ W.toAddSubgroup
  have hD_closed : IsClosed (D : Set (d → ℝ)) := hHtilde.inter W.isClosed_of_finiteDimensional
  have hD_disc : DiscreteTopology D :=
    AddSubgroup.discreteTopology_inf_of_isCompl_largestSubspace hHtilde hVW
  let Q : Set (d → ℝ) := Set.pi Set.univ fun _ : d ↦ Set.Icc (0 : ℝ) 1
  have hQ_compact : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let K : Set (d → ℝ) := (D : Set (d → ℝ)) ∩ (P '' Q)
  have hK_compact : IsCompact K :=
    (hQ_compact.image (LinearMap.continuous_of_finiteDimensional P)).inter_left hD_closed
  have hK_disc : IsDiscrete K :=
    (isDiscrete_iff_discreteTopology.mpr hD_disc).mono Set.inter_subset_left
  have hK_fin : K.Finite := hK_compact.finite hK_disc
  have _ : Finite K := hK_fin.to_subtype
  let intHom : (d → ℤ) →+ (d → ℝ) :=
    { toFun := fun z i ↦ (z i : ℝ)
      map_zero' := by ext i; simp
      map_add' := fun a b ↦ by ext i; simp }
  let L : AddSubgroup (d → ℝ) := V.toAddSubgroup ⊔ intHom.range
  let L' : AddSubgroup Htilde := L.comap Htilde.subtype
  let φ : K → Htilde ⧸ L' := fun k ↦ QuotientAddGroup.mk ⟨k.1, k.2.1.1⟩
  have hφ_surj : Function.Surjective φ := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      let z : d → ℤ := fun i ↦ ⌊y.1 i⌋
      let r : d → ℝ := y.1 - intHom z
      have hr_Q : r ∈ Q := fun i _ ↦ by
        have hfr : r i = Int.fract (y.1 i) := rfl
        rw [hfr]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hr_Htilde : r ∈ Htilde := Htilde.sub_mem y.2 (intCast_mem_comap_torusMk H z)
      have hPr_K : P r ∈ K := ⟨⟨hP_mem_Htilde r hr_Htilde, hP_mem_W r⟩, ⟨r, hr_Q, rfl⟩⟩
      refine ⟨⟨P r, hPr_K⟩, ?_⟩
      change QuotientAddGroup.mk (⟨P r, hPr_K.1.1⟩ : Htilde) = QuotientAddGroup.mk y
      rw [QuotientAddGroup.eq]
      change -(P r) + y.1 ∈ L
      have hdecomp : -(P r) + y.1 = (r - P r) + intHom z := by
        dsimp [r]
        abel
      rw [hdecomp]
      exact add_mem (AddSubgroup.mem_sup_left (hsub_mem_V r))
        (AddSubgroup.mem_sup_right ⟨z, rfl⟩)
  have _ : Finite (Htilde ⧸ L') := Finite.of_surjective φ hφ_surj
  let m : ℕ := Nat.card (Htilde ⧸ L')
  refine ⟨m, Nat.card_pos, fun x hx ↦ ?_⟩
  have hm_zero : m • (QuotientAddGroup.mk' L' (⟨x, hx⟩ : Htilde)) = 0 := card_nsmul_eq_zero'
  rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hm_zero
  have hmx_L : m • x ∈ L := hm_zero
  obtain ⟨v, hv, w, hw, hvw⟩ := AddSubgroup.mem_sup.mp hmx_L
  obtain ⟨z, rfl⟩ := hw
  exact ⟨v, hv, z, hvw.symm⟩

/-- **Rational-coset linear line containment**: for any `f : d → ℝ` (`[Finite d]`) and `q > 0`,
there exist a rational vector `f₀ : d → ℚ` and a direction `v : d → ℝ` such that `f = f₀ + v`,
the entire toral line `t ↦ torusMk (t • v)` lies in the closed subgroup
`H := closure (Set.range fun n : ℤ ↦ (n * q) • torusMk f)`, and the affine line
`t ↦ torusMk (f₀ + t • v)` equals `torusMk f + torusMk ((t - 1) • v)` and stays in the coset
`torusMk f + H`. -/
theorem exists_rat_add_line_subset_closure_zsmul {d : Type*} [Finite d]
    (f : d → ℝ) {q : ℕ} (hq : 0 < q) :
    ∃ (f₀ : d → ℚ) (v : d → ℝ),
      f = (fun i ↦ (f₀ i : ℝ)) + v ∧
      (∀ t : ℝ, torusMk (t • v) ∈
        closure (Set.range fun n : ℤ ↦ (n * (q : ℤ)) • torusMk f)) ∧
      (∀ t : ℝ, torusMk ((fun i ↦ (f₀ i : ℝ)) + t • v) =
        torusMk f + torusMk ((t - 1) • v)) ∧
      (∀ t : ℝ, torusMk ((fun i ↦ (f₀ i : ℝ)) + t • v) ∈
        (fun h ↦ torusMk f + h) ''
          closure (Set.range fun n : ℤ ↦ (n * (q : ℤ)) • torusMk f)) := by
  let Hsub : AddSubgroup (UnitAddTorus d) :=
    (AddSubgroup.zmultiples ((q : ℤ) • torusMk f)).topologicalClosure
  have hH_eq :
      closure (Set.range fun n : ℤ ↦ (n * (q : ℤ)) • torusMk f) = (Hsub : Set (UnitAddTorus d)) :=
    closure_range_mul_zsmul_eq_topologicalClosure_zmultiples f q
  obtain ⟨m, hm, hdecomp⟩ := exists_pos_nsmul_mem_largestSubspace_add_int (H := Hsub)
    (AddSubgroup.zmultiples ((q : ℤ) • torusMk f)).isClosed_topologicalClosure
  have hqf_mem : q • f ∈ Hsub.comap (torusMkAddMonoidHom d) := by
    change torusMk (q • f) ∈ Hsub
    rw [torusMk_nsmul, ← natCast_zsmul]
    exact AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _)
  obtain ⟨v', hv', z, hmq⟩ := hdecomp (q • f) hqf_mem
  have hmq_pos : (0 : ℝ) < ((m * q : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hq)
  let f₀ : d → ℚ := fun i ↦ (z i : ℚ) / ((m * q : ℕ) : ℚ)
  let v : d → ℝ := (((m * q : ℕ) : ℝ)⁻¹) • v'
  have hf_eq : f = (fun i ↦ (f₀ i : ℝ)) + v := by
    ext i
    have hi := congr_fun hmq i
    simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₀, v, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_natCast]
    have hmul : ((m * q : ℕ) : ℝ) * f i = v' i + (z i : ℝ) := by
      simpa [Nat.cast_mul, mul_assoc] using hi
    have hne : ((m * q : ℕ) : ℝ) ≠ 0 := hmq_pos.ne'
    field_simp [hne]
    linarith
  have hv_line : ∀ t : ℝ, torusMk (t • v) ∈
      closure (Set.range fun n : ℤ ↦ (n * (q : ℤ)) • torusMk f) := by
    intro t
    rw [hH_eq]
    have hmem : t • v ∈ Hsub.comap (torusMkAddMonoidHom d) := by
      have hsmul : t • v = (t * ((m * q : ℕ) : ℝ)⁻¹) • v' := by
        simp [v, smul_smul]
      rw [hsmul]
      exact hv' (t * ((m * q : ℕ) : ℝ)⁻¹)
    exact hmem
  have hcoset_eq : ∀ t : ℝ,
      torusMk ((fun i ↦ (f₀ i : ℝ)) + t • v) = torusMk f + torusMk ((t - 1) • v) := by
    intro t
    rw [← torusMk_add]
    congr 1
    rw [hf_eq, add_assoc]
    congr 1
    rw [sub_smul, one_smul]
    abel
  refine ⟨f₀, v, hf_eq, hv_line, hcoset_eq, fun t ↦ ?_⟩
  exact ⟨torusMk ((t - 1) • v), hv_line (t - 1), (hcoset_eq t).symm⟩

end ClosedSubgroupTorus

end UnitAddTorus

namespace Module

/-- A vector `h : Fin 2 → ℤ` is `ℤ`-unimodular (primitive) if and only if `Int.gcd (h 0) (h 1) = 1`.
-/
theorem isUnimodular_fin_two_iff_gcd_eq_one (h : Fin 2 → ℤ) :
    Module.IsUnimodular ℤ h ↔ Int.gcd (h 0) (h 1) = 1 := by
  rw [Module.isUnimodular_int_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    have hdecomp : h = h 0 • Pi.single 0 (1 : ℤ) + h 1 • Pi.single 1 (1 : ℤ) := by
      ext i
      fin_cases i <;> simp
    have h1 : (1 : ℤ) = h 0 * φ (Pi.single 0 1) + h 1 * φ (Pi.single 1 1) := by
      calc (1 : ℤ) = φ h := hφ.symm
        _ = h 0 * φ (Pi.single 0 1) + h 1 * φ (Pi.single 1 1) := by
            conv_lhs => rw [hdecomp]
            rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id]
    have hdvd : (Int.gcd (h 0) (h 1) : ℤ) ∣ 1 := by
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hdvd)
  · intro hg
    let a : ℤ := Int.gcdA (h 0) (h 1)
    let b : ℤ := Int.gcdB (h 0) (h 1)
    have hbez : h 0 * a + h 1 * b = 1 := by
      have hEq := Int.gcd_eq_gcd_ab (h 0) (h 1)
      rw [hg] at hEq
      simpa [a, b] using hEq.symm
    let φ : (Fin 2 → ℤ) →+ ℤ :=
      { toFun := fun v ↦ v 0 * a + v 1 * b
        map_zero' := by simp
        map_add' := fun u v ↦ by simp; ring }
    exact ⟨φ, hbez⟩

end Module

namespace Matrix

/-- If an integer matrix `A : Matrix (Fin 2) (Fin 2) ℤ` satisfies `Aᵀ *ᵥ h = ![0, 1]`, then over
any commutative ring `R` the dot product of `h` with `A.map Int.cast *ᵥ x` extracts the second
coordinate `x 1`. -/
theorem dotProduct_map_mulVec_eq_of_transpose_mulVec_eq_e1 {R : Type*} [CommRing R]
    {A : Matrix (Fin 2) (Fin 2) ℤ} {h : Fin 2 → ℤ} (hA : Aᵀ *ᵥ h = ![0, 1]) (x : Fin 2 → R) :
    (fun i ↦ (h i : R)) ⬝ᵥ (A.map (Int.cast : ℤ → R) *ᵥ x) = x 1 := by
  have h0 : A 0 0 * h 0 + A 1 0 * h 1 = 0 := by
    have h' := congr_fun hA 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h'
  have h1 : A 0 1 * h 0 + A 1 1 * h 1 = 1 := by
    have h' := congr_fun hA 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h'
  have h0R : (A 0 0 : R) * (h 0 : R) + (A 1 0 : R) * (h 1 : R) = 0 := by
    have h0' : ((A 0 0 * h 0 + A 1 0 * h 1 : ℤ) : R) = 0 := by rw [h0, Int.cast_zero]
    push_cast at h0'
    exact h0'
  have h1R : (A 0 1 : R) * (h 0 : R) + (A 1 1 : R) * (h 1 : R) = 1 := by
    have h1' : ((A 0 1 * h 0 + A 1 1 * h 1 : ℤ) : R) = 1 := by rw [h1, Int.cast_one]
    push_cast at h1'
    exact h1'
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_two]
  calc (h 0 : R) * ((A 0 0 : R) * x 0 + (A 0 1 : R) * x 1) +
        (h 1 : R) * ((A 1 0 : R) * x 0 + (A 1 1 : R) * x 1)
      = ((A 0 0 : R) * (h 0 : R) + (A 1 0 : R) * (h 1 : R)) * x 0 +
          ((A 0 1 : R) * (h 0 : R) + (A 1 1 : R) * (h 1 : R)) * x 1 := by ring
    _ = 0 * x 0 + 1 * x 1 := by rw [h0R, h1R]
    _ = x 1 := by ring

/-- **Unimodular basis completion for primitive vectors in `ℤ²`** (transpose form): given
`h : Fin 2 → ℤ` with `Int.gcd (h 0) (h 1) = 1`, there exists `A : GL (Fin 2) ℤ` of determinant `1`
such that `A.valᵀ *ᵥ h = ![0, 1]`, the real pairing `h · (A x)` equals `x 1`, and the second
coordinate of `A⁻¹ x` equals `h · x`. -/
theorem exists_gl_fin_two_transpose_mulVec_eq_e1 {h : Fin 2 → ℤ} (hg : Int.gcd (h 0) (h 1) = 1) :
    ∃ A : GL (Fin 2) ℤ,
      A.val.det = 1 ∧
      A.valᵀ *ᵥ h = ![0, 1] ∧
      (∀ x : Fin 2 → ℝ, ∑ i : Fin 2, (h i : ℝ) * (A.val.map (Int.cast : ℤ → ℝ) *ᵥ x) i = x 1) ∧
      (∀ x : Fin 2 → ℝ, ((A⁻¹ : GL (Fin 2) ℤ).val.map (Int.cast : ℤ → ℝ) *ᵥ x) 1 =
        ∑ i : Fin 2, (h i : ℝ) * x i) := by
  let a : ℤ := Int.gcdA (h 0) (h 1)
  let b : ℤ := Int.gcdB (h 0) (h 1)
  have hbez : h 0 * a + h 1 * b = 1 := by
    have hEq := Int.gcd_eq_gcd_ab (h 0) (h 1)
    rw [hg] at hEq
    simpa [a, b] using hEq.symm
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![h 1, a], ![-h 0, b]]
  let Minv : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![b, -a], ![h 0, h 1]]
  have hM_mul : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hMinv_mul : Minv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  let A : GL (Fin 2) ℤ := Units.mk M Minv hM_mul hMinv_mul
  have hdet : A.val.det = 1 := by
    change M.det = 1
    simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hAt : A.valᵀ *ᵥ h = ![0, 1] := by
    ext i
    fin_cases i <;>
      simp [A, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  refine ⟨A, hdet, hAt, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact dotProduct_map_mulVec_eq_of_transpose_mulVec_eq_e1 (R := ℝ) hAt x
  · change (Minv.map (Int.cast : ℤ → ℝ) *ᵥ x) 1 = ∑ i : Fin 2, (h i : ℝ) * x i
    simp [Minv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Unimodular basis completion for primitive vectors in `ℤ²`** (direct form): given
`h : Fin 2 → ℤ` with `Int.gcd (h 0) (h 1) = 1`, there exists `A : GL (Fin 2) ℤ` of determinant `1`
such that `A.val *ᵥ h = ![0, 1]` and `h · (Aᵀ x) = x 1` for all `x : Fin 2 → ℝ`. -/
theorem exists_gl_fin_two_mulVec_eq_e1 {h : Fin 2 → ℤ} (hg : Int.gcd (h 0) (h 1) = 1) :
    ∃ A : GL (Fin 2) ℤ,
      A.val.det = 1 ∧
      A.val *ᵥ h = ![0, 1] ∧
      (∀ x : Fin 2 → ℝ,
        ∑ i : Fin 2, (h i : ℝ) * (A.valᵀ.map (Int.cast : ℤ → ℝ) *ᵥ x) i = x 1) := by
  obtain ⟨B, hdet, hBt, hdot, -⟩ := exists_gl_fin_two_transpose_mulVec_eq_e1 hg
  let A : GL (Fin 2) ℤ := Units.mk B.valᵀ (B⁻¹ : GL (Fin 2) ℤ).valᵀ
    (by rw [← Matrix.transpose_mul]; simp)
    (by rw [← Matrix.transpose_mul]; simp)
  refine ⟨A, ?_, hBt, fun x ↦ ?_⟩
  · change B.valᵀ.det = 1
    rw [Matrix.det_transpose, hdet]
  · simpa [A] using hdot x

/-- Positive witness for `Matrix.exists_gl_fin_two_mulVec_eq_e1` on the primitive vector `![2, 3]`.
-/
theorem exists_gl_fin_two_mulVec_eq_e1_two_three :
    ∃ A : GL (Fin 2) ℤ, A.val.det = 1 ∧ A.val *ᵥ ![2, 3] = ![0, 1] := by
  obtain ⟨A, hdet, hmul, -⟩ := exists_gl_fin_two_mulVec_eq_e1 (h := ![2, 3]) (by decide)
  exact ⟨A, hdet, hmul⟩

/-- Sharpness witness for primitivity: no `A : GL (Fin 2) ℤ` satisfies `A.val *ᵥ ![2, 4] = ![0, 1]`.
-/
theorem not_exists_gl_fin_two_mulVec_eq_e1_two_four :
    ¬ ∃ A : GL (Fin 2) ℤ, A.val *ᵥ ![2, 4] = ![0, 1] := by
  rintro ⟨A, hA⟩
  have h1 := congr_fun hA 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1
  omega

end Matrix

namespace UnitAddTorus

open Matrix

/-- Unimodular toral change of coordinates aligning a primitive frequency `h : Fin 2 → ℤ`
(`Int.gcd (h 0) (h 1) = 1`) with the second coordinate mode `mFourier ![0, 1]`. -/
theorem exists_sl_fin_two_for_primitive {h : Fin 2 → ℤ} (hg : Int.gcd (h 0) (h 1) = 1) :
    ∃ A : GL (Fin 2) ℤ,
      A.val.det = 1 ∧
      A.valᵀ *ᵥ h = ![0, 1] ∧
      (∀ x : Fin 2 → ℝ, ∑ i : Fin 2, (h i : ℝ) * (A.val.map (Int.cast : ℤ → ℝ) *ᵥ x) i = x 1) ∧
      (∀ x : Fin 2 → ℝ,
        mFourier h (torusMk (A.val.map (Int.cast : ℤ → ℝ) *ᵥ x)) =
          mFourier ![0, 1] (torusMk x)) := by
  obtain ⟨A, hdet, hAt, hdot, -⟩ := Matrix.exists_gl_fin_two_transpose_mulVec_eq_e1 hg
  refine ⟨A, hdet, hAt, hdot, fun x ↦ ?_⟩
  rw [mFourier_torusMk, mFourier_torusMk]
  congr 1
  have hsum :
      (∑ j : Fin 2, (h j : ℂ) * ((A.val.map (Int.cast : ℤ → ℝ) *ᵥ x) j : ℂ)) =
        (∑ j : Fin 2, ((![0, 1] : Fin 2 → ℤ) j : ℂ) * (x j : ℂ)) := by
    have hL :
        (∑ j : Fin 2, (h j : ℂ) * ((A.val.map (Int.cast : ℤ → ℝ) *ᵥ x) j : ℂ)) =
          ((∑ j : Fin 2, (h j : ℝ) * (A.val.map (Int.cast : ℤ → ℝ) *ᵥ x) j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hL, hdot x]
    simp [Fin.sum_univ_two]
  rw [hsum]

end UnitAddTorus
