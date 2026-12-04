module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.Center

import PaperLib.Geometry.Lie.BiInvariantSplitting
import PaperLib.Geometry.Lie.CompactLieAlgebra
import PaperLib.Geometry.Lie.SecondTheorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Exponential.LocalInverse
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.Geometry.Lie.Subgroup.Torus.Centralizer
import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
import TauCeti.Geometry.Lie.UniversalCover
import TauCeti.Geometry.Manifold.Topology

/-!
# Gotô's Single-Commutator Theorem and Semisimple Subalgebra Integration

This module proves Morikuni Gotô's theorem (1949) for compact connected smooth real Lie groups with
trivial Lie-algebra center, together with compact simply connected integration of centerless Lie
subalgebras and kernel finiteness under injective Lie differentials:

1. **Gotô's single-commutator theorem**
   (`TopologicalGroup.goto_exists_commutatorElement_eq_of_center_eq_bot`): in any compact connected
   finite-dimensional smooth real Lie group whose Lie algebra has trivial center, every group
   element is a single commutator `⁅a, b⁆`.
2. **Compact simply connected semisimple subalgebra integration**
   (`TopologicalGroup.lie_exists_compact_connected_hom_of_center_eq_bot`): every centerless Lie
   subalgebra of a compact smooth real Lie group is the Lie-map image of a smooth homomorphism from
   a compact, connected, simply connected smooth real Lie group.
3. **Kernel finiteness under injective Lie differential**
   (`TopologicalGroup.lie_finite_ker_of_lieMap_injective`): any smooth Lie group homomorphism out
   of a compact smooth real Lie group with injective `lieMap` has finite kernel.

## Main declarations

- `TopologicalGroup.goto_exists_commutatorElement_eq_of_center_eq_bot`
- `TopologicalGroup.lie_exists_compact_connected_hom_of_center_eq_bot`
- `TopologicalGroup.lie_finite_ker_of_lieMap_injective`
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open TauCeti TauCeti.Lie
open scoped ContDiff Manifold Module Pointwise commutatorElement

universe u

namespace TopologicalGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section ReflectionLinearAlgebra

private def orthoRefl {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (v : V) : V →ₗ[ℝ] V where
  toFun x := x - (2 * B x v / B v v) • v
  map_add' x y := by
    have hlin : 2 * B (x + y) v / B v v = 2 * B x v / B v v + 2 * B y v / B v v := by
      rw [map_add, LinearMap.add_apply]
      ring
    rw [hlin, add_smul]
    abel
  map_smul' r x := by
    have hlin : 2 * B (r • x) v / B v v = r * (2 * B x v / B v v) := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    simp only [RingHom.id_apply, hlin, smul_sub, mul_smul]

private theorem orthoRefl_involutive {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) {v : V} (hv : B v v ≠ 0) (x : V) :
    orthoRefl B v (orthoRefl B v x) = x := by
  dsimp only [orthoRefl, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : B (x - (2 * B x v / B v v) • v) v = -B x v := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hv]
    ring
  rw [h1]
  have h2 : 2 * (-B x v) / B v v = -(2 * B x v / B v v) := by ring
  rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem orthoRefl_list_sub_mem_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) :
    ∀ (l : List V) (x : V),
      (l.foldr (fun v acc ↦ orthoRefl B v acc) x) - x ∈ Submodule.span ℝ {v | v ∈ l}
  | [], x => by simp
  | v :: tl, x => by
    let y := tl.foldr (fun w acc ↦ orthoRefl B w acc) x
    have hy : y - x ∈ Submodule.span ℝ {w | w ∈ tl} := orthoRefl_list_sub_mem_span B tl x
    have hy' : y - x ∈ Submodule.span ℝ {w | w ∈ v :: tl} :=
      Submodule.span_mono (fun w hw ↦ List.mem_cons_of_mem v hw) hy
    have hv_mem : v ∈ Submodule.span ℝ {w | w ∈ v :: tl} :=
      Submodule.subset_span List.mem_cons_self
    have hstep : orthoRefl B v y - y = -((2 * B y v / B v v) • v) := by
      dsimp only [orthoRefl, LinearMap.coe_mk, AddHom.coe_mk]
      abel
    have hsum : orthoRefl B v y - x = (orthoRefl B v y - y) + (y - x) := by abel
    rw [List.foldr_cons, hsum, hstep]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hv_mem)) hy'

private theorem orthoRefl_basis_fixed_orthog {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hpos : ∀ v : V, v ≠ 0 → 0 < B v v) :
    ∀ {m : ℕ} {f : Fin m → V}, LinearIndependent ℝ f →
      ∀ {x : V}, ((List.ofFn f).foldr (fun v acc ↦ orthoRefl B v acc) x) = x →
        ∀ i : Fin m, B x (f i) = 0
  | 0, _, _, _, _, i => Fin.elim0 i
  | m + 1, f, hli, x, hfix, i => by
    have hv0_ne : f 0 ≠ 0 := hli.ne_zero 0
    have hBv0 : B (f 0) (f 0) ≠ 0 := (hpos (f 0) hv0_ne).ne'
    let f' : Fin m → V := fun j ↦ f j.succ
    have hli' : LinearIndependent ℝ f' := hli.comp Fin.succ (Fin.succ_injective m)
    let y : V := (List.ofFn f').foldr (fun v acc ↦ orthoRefl B v acc) x
    have hcons : List.ofFn f = f 0 :: List.ofFn f' := List.ofFn_succ
    rw [hcons, List.foldr_cons] at hfix
    have hy_eq : y = orthoRefl B (f 0) x := by
      have h := congrArg (orthoRefl B (f 0)) hfix
      rwa [orthoRefl_involutive B hBv0 y] at h
    have hy_span : y - x ∈ Submodule.span ℝ (Set.range f') := by
      have hmem := orthoRefl_list_sub_mem_span B (List.ofFn f') x
      have hset : {v | v ∈ List.ofFn f'} = Set.range f' := by
        ext z
        exact List.mem_ofFn
      rwa [hset] at hmem
    have hy_diff : y - x = -((2 * B x (f 0) / B (f 0) (f 0)) • f 0) := by
      rw [hy_eq]
      dsimp only [orthoRefl, LinearMap.coe_mk, AddHom.coe_mk]
      abel
    have hdisj : Disjoint (Submodule.span ℝ {f 0}) (Submodule.span ℝ (Set.range f')) := by
      have h0_not : (0 : Fin (m + 1)) ∉ Set.range (Fin.succ : Fin m → Fin (m + 1)) := by
        rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j hj
      have hd := hli.disjoint_span_image (s := {(0 : Fin (m + 1))})
        (t := Set.range (Fin.succ : Fin m → Fin (m + 1)))
        (Set.disjoint_singleton_left.mpr h0_not)
      have hs : f '' {(0 : Fin (m + 1))} = {f 0} := Set.image_singleton
      have ht : f '' Set.range Fin.succ = Set.range f' := by
        rw [← Set.range_comp]
        rfl
      rwa [hs, ht] at hd
    have hyx0 : y - x = 0 := by
      have hm1 : y - x ∈ Submodule.span ℝ {f 0} := by
        rw [hy_diff]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      exact (Submodule.mem_bot ℝ).mp (hdisj.le_bot ⟨hm1, hy_span⟩)
    have hBx0 : B x (f 0) = 0 := by
      have hsmul : (2 * B x (f 0) / B (f 0) (f 0)) • f 0 = 0 :=
        neg_eq_zero.mp (hy_diff.symm.trans hyx0)
      rcases smul_eq_zero.mp hsmul with hsc | hf0
      · have h2 : 2 * B x (f 0) = 0 := (div_eq_zero_iff.mp hsc).resolve_right hBv0
        linarith
      · exact (hv0_ne hf0).elim
    have hy_fix : y = x := sub_eq_zero.mp hyx0
    refine Fin.cases hBx0 (fun j ↦ ?_) i
    exact orthoRefl_basis_fixed_orthog B hpos hli' hy_fix j

end ReflectionLinearAlgebra

section RootPlanesAndGoto

private theorem exists_symm_eigenvalue {P : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [Nontrivial P]
    (BP : LinearMap.BilinForm ℝ P) (hsymm : BP.IsSymm)
    (hpos : ∀ u : P, u ≠ 0 → 0 < BP u u)
    (T : P →ₗ[ℝ] P) (hTsymm : ∀ u v : P, BP (T u) v = BP u (T v)) :
    ∃ μ : ℝ, ∃ u : P, u ≠ 0 ∧ T u = μ • u := by
  let n := Module.finrank ℝ P
  let b := Module.finBasis ℝ P
  have hn : 0 < n := Module.finrank_pos
  let S_sph : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_ne : S_sph.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
    simp [S_sph]
  let vecOf : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] P :=
    b.equivFun.symm.toLinearMap.comp (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have hvec_inj : Function.Injective vecOf :=
    b.equivFun.symm.injective.comp (EuclideanSpace.equiv (Fin n) ℝ).injective
  let fB : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ BP (vecOf z) (vecOf z)
  let fT : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ BP (T (vecOf z)) (vecOf z)
  have hcont_bilin : ∀ L : LinearMap.BilinForm ℝ P,
      Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ L (vecOf z) (vecOf z)) := fun L ↦ by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ L (vecOf z) (vecOf z)) =
        fun z ↦ ∑ i : Fin n, ∑ j : Fin n, z i * z j * L (b j) (b i) := by
      funext z
      have hz : vecOf z = ∑ i : Fin n, z i • b i := by
        dsimp only [vecOf]
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, b.equivFun_symm_apply]
        rfl
      rw [hz]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j)).mul continuous_const
  have hfB_cont : Continuous fB := hcont_bilin BP
  have hfT_cont : Continuous fT := hcont_bilin (BP.compl₁₂ T LinearMap.id)
  have hfB_pos : ∀ z ∈ S_sph, 0 < fB z := fun z hz ↦ by
    refine hpos (vecOf z) fun h0 ↦ ?_
    have hz0 : z = 0 := hvec_inj (h0.trans (map_zero vecOf).symm)
    rw [Metric.mem_sphere, dist_zero_right, hz0, norm_zero] at hz
    exact zero_ne_one hz
  have hQ_cont : ContinuousOn (fun z ↦ fT z / fB z) S_sph :=
    hfT_cont.continuousOn.div hfB_cont.continuousOn fun z hz ↦ (hfB_pos z hz).ne'
  obtain ⟨z₀, hz₀S, hz₀max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn
    hS_ne hQ_cont
  let u₀ : P := vecOf z₀
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hz0 : z₀ = 0 := hvec_inj (h0.trans (map_zero vecOf).symm)
    rw [Metric.mem_sphere, dist_zero_right, hz0, norm_zero] at hz₀S
    exact zero_ne_one hz₀S
  let μ : ℝ := BP (T u₀) u₀ / BP u₀ u₀
  have hBu₀_pos : 0 < BP u₀ u₀ := hpos u₀ hu₀_ne
  have hquad_le : ∀ w : P, BP (T w) w ≤ μ * BP w w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · let y : EuclideanSpace ℝ (Fin n) :=
        (EuclideanSpace.equiv (Fin n) ℝ).symm (b.equivFun w)
      have hy_vec : vecOf y = w := by simp [y, vecOf]
      have hy_ne : y ≠ 0 := fun hy0 ↦ hw (hy_vec ▸ hy0 ▸ map_zero vecOf)
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      let ys : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
      have hysS : ys ∈ S_sph := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']
      have hle : fT ys / fB ys ≤ μ := hz₀max hysS
      have hvec_ys : vecOf ys = ‖y‖⁻¹ • w := by rw [map_smul, hy_vec]
      have hfT_ys : fT ys = ‖y‖⁻¹ ^ 2 * BP (T w) w := by
        simp only [fT, hvec_ys, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      have hfB_ys : fB ys = ‖y‖⁻¹ ^ 2 * BP w w := by
        simp only [fB, hvec_ys, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      have hinv2_pos : 0 < ‖y‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hny)
      have hBw_pos : 0 < BP w w := hpos w hw
      rw [hfT_ys, hfB_ys, mul_div_mul_left _ _ hinv2_pos.ne'] at hle
      exact (div_le_iff₀ hBw_pos).mp hle
  refine ⟨μ, u₀, hu₀_ne, ?_⟩
  have horth : ∀ v : P, BP (T u₀ - μ • u₀) v = 0 := fun v ↦ by
    set A : ℝ := μ * BP v v - BP (T v) v
    set C : ℝ := 2 * BP (T u₀ - μ • u₀) v
    have hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * A - t * C := fun t ↦ by
      dsimp only [A, C]
      have h1 := hquad_le (u₀ + t • v)
      have hTu0 : BP (T u₀) u₀ = μ * BP u₀ u₀ := (div_mul_cancel₀ _ hBu₀_pos.ne').symm
      have hTv_symm : BP (T v) u₀ = BP (T u₀) v := (hTsymm v u₀).trans (hsymm.eq v (T u₀))
      have hBv_symm : BP v u₀ = BP u₀ v := hsymm.eq v u₀
      have hexp1 : BP (T (u₀ + t • v)) (u₀ + t • v) =
          BP (T u₀) u₀ + 2 * t * BP (T u₀) v + t ^ 2 * BP (T v) v := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hTv_symm]
        ring
      have hexp2 : BP (u₀ + t • v) (u₀ + t • v) =
          BP u₀ u₀ + 2 * t * BP u₀ v + t ^ 2 * BP v v := by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hBv_symm]
        ring
      have hexp3 : BP (T u₀ - μ • u₀) v = BP (T u₀) v - μ * BP u₀ v := by
        simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hexp1, hexp2, hTu0] at h1
      rw [hexp3]
      nlinarith
    by_contra hne
    have hC_ne : C ≠ 0 := mul_ne_zero two_ne_zero hne
    by_cases hA : A = 0
    · have h1 := hpoly C
      rw [hA, mul_zero, zero_sub] at h1
      exact hC_ne (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg C)))
    · by_cases hApos : 0 < A
      · let t₀ : ℝ := C / (2 * A)
        have ht := hpoly t₀
        have hval : t₀ ^ 2 * A - t₀ * C = -(C ^ 2 / (4 * A)) := by
          dsimp only [t₀]
          field_simp [hApos.ne']
          ring
        rw [hval] at ht
        have hpos_div : 0 < C ^ 2 / (4 * A) := div_pos (sq_pos_of_ne_zero hC_ne) (by linarith)
        linarith
      · have hAneg : A < 0 := lt_of_le_of_ne (le_of_not_gt hApos) hA
        have h1 := hpoly 1
        have hm1 := hpoly (-1)
        linarith
  have hself := horth (T u₀ - μ • u₀)
  by_contra hdiff
  exact (hpos _ (sub_ne_zero.mpr hdiff)).ne' hself

private theorem exists_root_plane_of_orthog
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    (B : LinearMap.BilinForm ℝ 𝔤) (hsymm : B.IsSymm)
    (hpos : ∀ x : 𝔤, x ≠ 0 → 0 < B x x) (hinv : B.lieInvariant 𝔤)
    (𝔥 : LieSubalgebra ℝ 𝔤) [IsLieAbelian 𝔥]
    (hmax : ∀ x : 𝔤, (∀ y ∈ 𝔥, ⁅x, y⁆ = 0) → x ∈ 𝔥)
    {H₀ : 𝔤} (hH₀_mem : H₀ ∈ 𝔥) (hH₀_not_cent : ∃ z : 𝔤, ⁅H₀, z⁆ ≠ 0) :
    ∃ (X Y H_α : 𝔤) (α : 𝔥 →ₗ[ℝ] ℝ),
      B X X = 1 ∧ B Y Y = 1 ∧
      H_α = ⁅X, Y⁆ ∧ H_α ∈ 𝔥 ∧
      (∀ H : 𝔥, ⁅(H : 𝔤), X⁆ = α H • Y) ∧
      (∀ H : 𝔥, B H_α (H : 𝔤) = α H) ∧
      0 < α ⟨H₀, hH₀_mem⟩ := by
  let hPerp : Submodule ℝ 𝔤 :=
    { carrier := {z : 𝔤 | ∀ y ∈ 𝔥, B y z = 0}
      zero_mem' := fun _ _ ↦ map_zero _
      add_mem' := fun {a b} ha hb y hy ↦ by rw [map_add, ha y hy, hb y hy, add_zero]
      smul_mem' := fun r {a} ha y hy ↦ by rw [map_smul, ha y hy, smul_zero] }
  have hcompl : IsCompl 𝔥.toSubmodule hPerp := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      rw [Submodule.mem_bot]
      by_contra hne
      exact (hpos x hne).ne' (hx2 x hx1)
    · rw [eq_top_iff]
      intro x _
      let BH := B.restrict 𝔥.toSubmodule
      have hnd : BH.Nondegenerate := BH.nondegenerate_of_anisotropic fun u h0 ↦
        Subtype.ext (by_contra fun hne ↦ (hpos u.1 hne).ne' h0)
      let f : Module.Dual ℝ 𝔥.toSubmodule :=
        { toFun := fun y ↦ B x y.1
          map_add' := fun u v ↦ by simp
          map_smul' := fun r u ↦ by simp }
      let p : 𝔥.toSubmodule := (BH.toDual hnd).symm f
      have hp : ∀ y : 𝔥.toSubmodule, B p.1 y.1 = B x y.1 := fun y ↦
        BH.apply_toDual_symm_apply (hB := hnd) f y
      have hdiff_perp : x - p.1 ∈ hPerp := fun y hy ↦ by
        rw [hsymm.eq y (x - p.1), map_sub, LinearMap.sub_apply, hp ⟨y, hy⟩, sub_self]
      exact (add_sub_cancel p.1 x) ▸ Submodule.add_mem_sup p.2 hdiff_perp
  have hPerp_inv : ∀ y ∈ 𝔥, ∀ z ∈ hPerp, ⁅y, z⁆ ∈ hPerp := fun y hy z hz w hw ↦ by
    have h1 := hinv y w z
    have hwy : ⁅y, w⁆ = 0 :=
      congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨y, hy⟩ : 𝔥) ⟨w, hw⟩)
    rw [hwy, map_zero, LinearMap.zero_apply] at h1
    linarith
  have hH0_perp : ∃ z ∈ hPerp, ⁅H₀, z⁆ ≠ 0 := by
    obtain ⟨z, hz⟩ := hH₀_not_cent
    have hz_sup : z ∈ 𝔥.toSubmodule ⊔ hPerp := hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz_sup
    have hu0 : ⁅H₀, u⁆ = 0 :=
      congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨H₀, hH₀_mem⟩ : 𝔥) ⟨u, hu⟩)
    refine ⟨v, hv, fun hv0 ↦ hz ?_⟩
    rw [lie_add, hu0, hv0, zero_add]
  let Good (U : Submodule ℝ 𝔤) : Prop :=
    U ≤ hPerp ∧ (∀ y ∈ 𝔥, ∀ u ∈ U, ⁅y, u⁆ ∈ U) ∧ ∃ u ∈ U, ⁅H₀, u⁆ ≠ 0
  have hGood_ex : ∃ k : ℕ, ∃ U : Submodule ℝ 𝔤, Good U ∧ Module.finrank ℝ U = k :=
    ⟨Module.finrank ℝ hPerp, hPerp, ⟨le_rfl, hPerp_inv, hH0_perp⟩, rfl⟩
  classical
  let k_min : ℕ := Nat.find hGood_ex
  obtain ⟨P, ⟨hP_le, hP_inv, hP_H0⟩, hP_dim⟩ := Nat.find_spec hGood_ex
  have hP_min : ∀ U : Submodule ℝ 𝔤, Good U → k_min ≤ Module.finrank ℝ U := fun U hU ↦
    Nat.find_min' hGood_ex ⟨U, hU, rfl⟩
  obtain ⟨u_nz, hu_nz_P, hu_nz⟩ := hP_H0
  let u₀_P : P := ⟨u_nz, hu_nz_P⟩
  have hu₀_ne : u₀_P ≠ 0 := fun h ↦ hu_nz (by
    have hval : u_nz = 0 := congrArg Subtype.val h
    rw [hval, lie_zero])
  have _ : Nontrivial P := ⟨⟨u₀_P, 0, hu₀_ne⟩⟩
  let actH (H : 𝔥) : P →ₗ[ℝ] P :=
    { toFun := fun u ↦ ⟨⁅(H : 𝔤), u.1⁆, hP_inv H.1 H.2 u.1 u.2⟩
      map_add' := fun u v ↦ Subtype.ext (lie_add (H : 𝔤) u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (lie_smul r (H : 𝔤) u.1) }
  have hact_comm : ∀ H₁ H₂ : 𝔥, (actH H₁).comp (actH H₂) = (actH H₂).comp (actH H₁) :=
    fun H₁ H₂ ↦ LinearMap.ext fun u ↦ Subtype.ext <| by
      change ⁅(H₁ : 𝔤), ⁅(H₂ : 𝔤), u.1⁆⁆ = ⁅(H₂ : 𝔤), ⁅(H₁ : 𝔤), u.1⁆⁆
      have hjac := leibniz_lie (H₁ : 𝔤) (H₂ : 𝔤) u.1
      have hcommH : ⁅(H₁ : 𝔤), (H₂ : 𝔤)⁆ = 0 :=
        congrArg Subtype.val (LieModule.IsTrivial.trivial H₁ H₂)
      rw [hcommH, zero_lie, zero_add] at hjac
      exact hjac
  let BP : LinearMap.BilinForm ℝ P := B.restrict P
  have hBP_symm : BP.IsSymm := ⟨fun u v ↦ hsymm.eq u.1 v.1⟩
  have hBP_pos : ∀ u : P, u ≠ 0 → 0 < BP u u := fun u hu ↦
    hpos u.1 (fun h0 ↦ hu (Subtype.ext h0))
  have hact_skew : ∀ (H : 𝔥) (u v : P), BP (actH H u) v = -BP u (actH H v) := fun H u v ↦
    hinv H.1 u.1 v.1
  have hirred : ∀ W : Submodule ℝ P, (∀ H : 𝔥, ∀ w ∈ W, actH H w ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW_inv
    let W' : Submodule ℝ P :=
      { carrier := {z : P | ∀ w ∈ W, BP w z = 0}
        zero_mem' := fun _ _ ↦ map_zero _
        add_mem' := fun {a b} ha hb w hw ↦ by rw [map_add, ha w hw, hb w hw, add_zero]
        smul_mem' := fun r {a} ha w hw ↦ by rw [map_smul, ha w hw, smul_zero] }
    have hW'_inv : ∀ H : 𝔥, ∀ z ∈ W', actH H z ∈ W' := fun H z hz w hw ↦ by
      have h1 := hact_skew H w z
      have h2 : BP (actH H w) z = 0 := hz (actH H w) (hW_inv H w hw)
      linarith
    have hWW'_compl : IsCompl W W' := by
      refine IsCompl.of_eq ?_ ?_
      · rw [eq_bot_iff]
        intro u ⟨hu1, hu2⟩
        rw [Submodule.mem_bot]
        by_contra hne
        exact (hBP_pos u hne).ne' (hu2 u hu1)
      · rw [eq_top_iff]
        intro u _
        let BPW := BP.restrict W
        have hndW : BPW.Nondegenerate := BPW.nondegenerate_of_anisotropic fun w h0 ↦
          Subtype.ext (by_contra fun hne ↦ (hBP_pos w.1 hne).ne' h0)
        let fW : Module.Dual ℝ W :=
          { toFun := fun w ↦ BP u w.1
            map_add' := fun a b ↦ by simp
            map_smul' := fun r a ↦ by simp }
        let p : W := (BPW.toDual hndW).symm fW
        have hp : ∀ w : W, BP p.1 w.1 = BP u w.1 := fun w ↦
          BPW.apply_toDual_symm_apply (hB := hndW) fW w
        have hperp : u - p.1 ∈ W' := fun w hw ↦ by
          rw [hBP_symm.eq w (u - p.1), map_sub, LinearMap.sub_apply, hp ⟨w, hw⟩, sub_self]
        exact (add_sub_cancel p.1 u) ▸ Submodule.add_mem_sup p.2 hperp
    by_cases hW_bot : W = ⊥
    · exact Or.inl hW_bot
    by_cases hW_top : W = ⊤
    · exact Or.inr hW_top
    exfalso
    have hW'_bot : W' ≠ ⊥ := fun h0 ↦ hW_top (by simpa [h0] using hWW'_compl.sup_eq_top)
    have hdim_sum : Module.finrank ℝ W + Module.finrank ℝ W' = k_min :=
      (Submodule.finrank_add_eq_of_isCompl hWW'_compl).trans hP_dim
    have hW_pos : 0 < Module.finrank ℝ W :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW_bot)
    have hW'_pos : 0 < Module.finrank ℝ W' :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW'_bot)
    have hH0_split : (∃ w ∈ W, actH ⟨H₀, hH₀_mem⟩ w ≠ 0) ∨
        (∃ z ∈ W', actH ⟨H₀, hH₀_mem⟩ z ≠ 0) := by
      by_contra! hall
      have hu_sup : u₀_P ∈ W ⊔ W' := hWW'_compl.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hu_sup
      have h0 : actH ⟨H₀, hH₀_mem⟩ u₀_P = 0 := by
        rw [← hwz, map_add, hall.1 w hw, hall.2 z hz, add_zero]
      exact hu_nz (congrArg Subtype.val h0)
    rcases hH0_split with ⟨w, hw, hwnz⟩ | ⟨z, hz, hznz⟩
    · let UW := W.map P.subtype
      have hUW_good : Good UW :=
        ⟨by
          rintro _ ⟨u, _, rfl⟩
          exact hP_le u.2,
         by
          rintro y hy _ ⟨u, hu, rfl⟩
          exact ⟨actH ⟨y, hy⟩ u, hW_inv ⟨y, hy⟩ u hu, rfl⟩,
         w.1, ⟨w, hw, rfl⟩, fun h0 ↦ hwnz (Subtype.ext h0)⟩
      have hle := hP_min UW hUW_good
      rw [(W.equivMapOfInjective P.subtype Subtype.val_injective).finrank_eq.symm] at hle
      omega
    · let UW' := W'.map P.subtype
      have hUW'_good : Good UW' :=
        ⟨by
          rintro _ ⟨u, _, rfl⟩
          exact hP_le u.2,
         by
          rintro y hy _ ⟨u, hu, rfl⟩
          exact ⟨actH ⟨y, hy⟩ u, hW'_inv ⟨y, hy⟩ u hu, rfl⟩,
         z.1, ⟨z, hz, rfl⟩, fun h0 ↦ hznz (Subtype.ext h0)⟩
      have hle := hP_min UW' hUW'_good
      rw [(W'.equivMapOfInjective P.subtype Subtype.val_injective).finrank_eq.symm] at hle
      omega
  have hsq_scalar : ∀ H : 𝔥, ∃ μ : ℝ, 0 ≤ μ ∧ (actH H).comp (actH H) = -(μ • LinearMap.id) := by
    intro H
    let T : P →ₗ[ℝ] P := -((actH H).comp (actH H))
    have hTsymm : ∀ u v : P, BP (T u) v = BP u (T v) := fun u v ↦ by
      have hTu : BP (T u) v = -BP (actH H (actH H u)) v := by simp [T]
      have hTv : BP u (T v) = -BP u (actH H (actH H v)) := by simp [T]
      have h1 : BP (actH H (actH H u)) v = -BP (actH H u) (actH H v) :=
        hact_skew H (actH H u) v
      have h2 : BP u (actH H (actH H v)) = -BP (actH H v) (actH H u) :=
        (hBP_symm.eq u (actH H (actH H v))).trans (hact_skew H (actH H v) u)
      linarith [hTu, hTv, h1, h2, hBP_symm.eq (actH H u) (actH H v)]
    obtain ⟨μ, v₀, hv₀_ne, hTv₀⟩ := exists_symm_eigenvalue BP hBP_symm hBP_pos T hTsymm
    let Eμ : Submodule ℝ P := LinearMap.ker (T - μ • LinearMap.id)
    have hEμ_ne : Eμ ≠ ⊥ := fun hbot ↦ hv₀_ne <| (Submodule.mem_bot ℝ).mp <| hbot ▸ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        hTv₀, sub_self]
    have hEμ_inv : ∀ H' : 𝔥, ∀ w ∈ Eμ, actH H' w ∈ Eμ := fun H' w hw ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hw ⊢
      have hcommT : T (actH H' w) = actH H' (T w) := by
        dsimp only [T, LinearMap.neg_apply, LinearMap.comp_apply]
        have hc1 := LinearMap.congr_fun (hact_comm H H') w
        have hc2 := LinearMap.congr_fun (hact_comm H H') (actH H w)
        simp only [LinearMap.comp_apply] at hc1 hc2
        rw [map_neg, hc1, hc2]
      rw [hcommT, sub_eq_zero.mp hw, map_smul, sub_self]
    have hEμ_top : Eμ = ⊤ := (hirred Eμ hEμ_inv).resolve_left hEμ_ne
    have hTeq : T = μ • LinearMap.id := LinearMap.ext fun u ↦ sub_eq_zero.mp <|
      LinearMap.mem_ker.mp (hEμ_top ▸ Submodule.mem_top)
    have hμ_nn : 0 ≤ μ := by
      have h1 : BP (T v₀) v₀ = BP (actH H v₀) (actH H v₀) := by
        dsimp only [T, LinearMap.neg_apply, LinearMap.comp_apply]
        rw [map_neg, LinearMap.neg_apply, hact_skew H (actH H v₀) v₀, neg_neg]
      have h2 : 0 ≤ BP (actH H v₀) (actH H v₀) := by
        by_cases h0 : actH H v₀ = 0
        · simp [h0]
        · exact (hBP_pos _ h0).le
      have h3 : BP (T v₀) v₀ = μ * BP v₀ v₀ := by
        rw [hTv₀, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact nonneg_of_mul_nonneg_left (h3 ▸ h1 ▸ h2) (hBP_pos v₀ hv₀_ne)
    refine ⟨μ, hμ_nn, ?_⟩
    simpa [T] using congrArg Neg.neg hTeq
  obtain ⟨μ₀, hμ₀_nn, hH0_sq⟩ := hsq_scalar ⟨H₀, hH₀_mem⟩
  have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne hμ₀_nn fun h0 ↦ by
    subst h0
    have hsq0 : (actH ⟨H₀, hH₀_mem⟩).comp (actH ⟨H₀, hH₀_mem⟩) = 0 := by simpa using hH0_sq
    have hB0 : BP (actH ⟨H₀, hH₀_mem⟩ u₀_P) (actH ⟨H₀, hH₀_mem⟩ u₀_P) = 0 := by
      rw [hact_skew ⟨H₀, hH₀_mem⟩]
      have hz := LinearMap.congr_fun hsq0 u₀_P
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz
      rw [hz, map_zero, neg_zero]
    exact (hBP_pos _ (fun h ↦ hu_nz (congrArg Subtype.val h))).ne' hB0
  let r₀ : ℝ := Real.sqrt μ₀
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hμ₀_pos
  let J : P →ₗ[ℝ] P := r₀⁻¹ • actH ⟨H₀, hH₀_mem⟩
  have hJ_sq : J.comp J = -LinearMap.id := by
    dsimp only [J]
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, hH0_sq, smul_neg, smul_smul]
    have hmul : r₀⁻¹ * r₀⁻¹ * μ₀ = 1 := by
      have hr2 : r₀ * r₀ = μ₀ := Real.mul_self_sqrt hμ₀_nn
      field_simp [hr₀_pos.ne']
      linarith
    rw [hmul, one_smul]
  have hprop_J : ∀ H : 𝔥, ∃ c : ℝ, actH H = c • J := fun H ↦ by
    obtain ⟨μ, hμ_nn, hH_sq⟩ := hsq_scalar H
    by_cases hμ0 : μ = 0
    · refine ⟨0, LinearMap.ext fun u ↦ ?_⟩
      rw [zero_smul, LinearMap.zero_apply]
      by_contra hne
      have hsq0 : actH H (actH H u) = 0 := by
        have h := LinearMap.congr_fun hH_sq u
        simpa [hμ0] using h
      have hB0 : BP (actH H u) (actH H u) = 0 := by
        rw [hact_skew H u (actH H u), hsq0, map_zero, neg_zero]
      exact (hBP_pos _ hne).ne' hB0
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
      let s : ℝ := Real.sqrt μ
      let K_plus : Submodule ℝ P := LinearMap.ker (actH H - s • J)
      have hK_plus_inv : ∀ H' : 𝔥, ∀ u ∈ K_plus, actH H' u ∈ K_plus := fun H' u hu ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply] at hu ⊢
        have hc1 := LinearMap.congr_fun (hact_comm H H') u
        have hc2 := LinearMap.congr_fun (hact_comm ⟨H₀, hH₀_mem⟩ H') u
        simp only [LinearMap.comp_apply] at hc1 hc2
        have hJ_comm : J (actH H' u) = actH H' (J u) := by
          dsimp only [J]
          rw [LinearMap.smul_apply, LinearMap.smul_apply, hc2, map_smul]
        rw [hc1, hJ_comm, sub_eq_zero.mp hu, map_smul, sub_self]
      have hprod_zero : ∀ u : P, (actH H - s • J) ((actH H + s • J) u) = 0 := fun u ↦ by
        have hc := LinearMap.congr_fun (hact_comm H ⟨H₀, hH₀_mem⟩) u
        simp only [LinearMap.comp_apply] at hc
        have hAJ : actH H (J u) = J (actH H u) := by
          dsimp only [J]
          rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hc]
        have hJJ : J (J u) = -u := LinearMap.congr_fun hJ_sq u
        have hAA : actH H (actH H u) = -(μ • u) := LinearMap.congr_fun hH_sq u
        have hs2 : s • (s • u) = μ • u := by rw [smul_smul, Real.mul_self_sqrt hμ_nn]
        calc
          (actH H - s • J) ((actH H + s • J) u)
              = actH H (actH H u) + s • actH H (J u) -
                  (s • J (actH H u) + s • (s • J (J u))) := by
                simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
                  map_add, map_smul, smul_sub]
                abel
          _ = -(μ • u) + s • J (actH H u) - (s • J (actH H u) + -(μ • u)) := by
                rw [hAA, hAJ, hJJ, smul_neg, smul_neg, hs2]
          _ = 0 := by abel
      rcases hirred K_plus hK_plus_inv with hbot | htop
      · refine ⟨-s, LinearMap.ext fun u ↦ ?_⟩
        have hmem : (actH H + s • J) u ∈ K_plus := LinearMap.mem_ker.mpr (hprod_zero u)
        rw [hbot, Submodule.mem_bot, LinearMap.add_apply, LinearMap.smul_apply] at hmem
        simp only [neg_smul, LinearMap.neg_apply, LinearMap.smul_apply]
        exact eq_neg_of_add_eq_zero_left hmem
      · refine ⟨s, LinearMap.ext fun u ↦ ?_⟩
        have hmem : u ∈ K_plus := htop ▸ Submodule.mem_top
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
  have hBP_J_norm : ∀ u : P, BP (J u) (J u) = BP u u := fun u ↦ by
    have h1 : BP (J u) (J u) = -BP u (J (J u)) := by
      dsimp only [J]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      rw [hact_skew ⟨H₀, hH₀_mem⟩ u (actH ⟨H₀, hH₀_mem⟩ u)]
      ring
    have hJJ : J (J u) = -u := LinearMap.congr_fun hJ_sq u
    rw [h1, hJJ, map_neg, neg_neg]
  have hBu0_pos : 0 < BP u₀_P u₀_P := hBP_pos u₀_P hu₀_ne
  let nrm : ℝ := Real.sqrt (BP u₀_P u₀_P)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hBu0_pos
  let XP : P := nrm⁻¹ • u₀_P
  let YP : P := J XP
  have hBXP : BP XP XP = 1 := by
    simp only [XP, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hn2 : nrm * nrm = BP u₀_P u₀_P := Real.mul_self_sqrt hBu0_pos.le
    field_simp [hnrm_pos.ne']
    linarith
  have hBYP : BP YP YP = 1 := (hBP_J_norm XP).trans hBXP
  let α : 𝔥 →ₗ[ℝ] ℝ :=
    { toFun := fun H ↦ BP (actH H XP) YP
      map_add' := fun H₁ H₂ ↦ by
        have h1 : actH (H₁ + H₂) XP = actH H₁ XP + actH H₂ XP :=
          Subtype.ext (add_lie H₁.1 H₂.1 XP.1)
        rw [h1, map_add, LinearMap.add_apply]
      map_smul' := fun r H ↦ by
        have h1 : actH (r • H) XP = r • actH H XP :=
          Subtype.ext (smul_lie r H.1 XP.1)
        rw [h1, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hact_eq_α : ∀ H : 𝔥, actH H = α H • J := fun H ↦ by
    obtain ⟨c, hc⟩ := hprop_J H
    have hαc : α H = c := by
      change BP (actH H XP) YP = c
      rw [hc, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hBYP, mul_one]
    rwa [hαc]
  have hα_H0 : α ⟨H₀, hH₀_mem⟩ = r₀ := by
    change BP (actH ⟨H₀, hH₀_mem⟩ XP) YP = r₀
    have hJXP : actH ⟨H₀, hH₀_mem⟩ XP = r₀ • YP := by
      dsimp only [YP, J]
      rw [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
    rw [hJXP, map_smul, LinearMap.smul_apply, smul_eq_mul, hBYP, mul_one]
  let X : 𝔤 := XP.1
  let Y : 𝔤 := YP.1
  let H_α : 𝔤 := ⁅X, Y⁆
  have hHX : ∀ H : 𝔥, ⁅(H : 𝔤), X⁆ = α H • Y := fun H ↦
    congrArg Subtype.val (LinearMap.congr_fun (hact_eq_α H) XP)
  have hHY : ∀ H : 𝔥, ⁅(H : 𝔤), Y⁆ = -(α H • X) := fun H ↦ by
    have h1 := LinearMap.congr_fun (hact_eq_α H) YP
    have hJJ : J YP = -XP := LinearMap.congr_fun hJ_sq XP
    rw [LinearMap.smul_apply, hJJ, smul_neg] at h1
    exact congrArg Subtype.val h1
  have hHα_mem : H_α ∈ 𝔥 := by
    refine hmax H_α fun y hy ↦ ?_
    have hjac := leibniz_lie y X Y
    rw [hHX ⟨y, hy⟩, hHY ⟨y, hy⟩, smul_lie, lie_self, smul_zero, lie_neg, lie_smul, lie_self,
      smul_zero, neg_zero, add_zero] at hjac
    rw [← lie_skew, hjac, neg_zero]
  have hBHα : ∀ H : 𝔥, B H_α (H : 𝔤) = α H := fun H ↦ by
    dsimp only [H_α]
    have h1 : B ⁅X, Y⁆ H.1 = -B Y ⁅X, H.1⁆ := hinv X Y H.1
    have h2 : ⁅X, H.1⁆ = -(α H • Y) := by
      have hsk : ⁅X, H.1⁆ = -⁅H.1, X⁆ := (lie_skew X H.1).symm
      rw [hsk, hHX H]
    have hBYY : B Y Y = 1 := hBYP
    rw [h1, h2, map_neg, map_smul, smul_eq_mul, neg_neg, hBYY, mul_one]
  exact ⟨X, Y, H_α, α, hBXP, hBYP, rfl, hHα_mem, hHX, hBHα, hα_H0 ▸ hr₀_pos⟩

private theorem Ad_lieExp_pi_root_reflection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G]
    (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm)
    (hpos : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) G, x ≠ 0 → 0 < B x x)
    (hinv : B.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) G))
    {T : Subgroup G} (hT : IsMaximalTorus T)
    {X Y H_α : LeftInvariantDerivation 𝓘(ℝ, E) G}
    {α : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T →ₗ[ℝ] ℝ}
    (hHα_def : H_α = ⁅X, Y⁆)
    (hHα_mem : H_α ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)
    (hHX : ∀ H : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T, ⁅(H : _), X⁆ = α H • Y)
    (hBHα : ∀ H : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T, B H_α (H : _) = α H)
    (hHα_ne : H_α ≠ 0) :
    ∃ n ∈ Subgroup.normalizer (T : Set G),
      ∀ H : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T,
        Ad (I := 𝓘(ℝ, E)) n (H : _) = orthoRefl B H_α (H : _) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) G
  let 𝔥 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  have hBHα_pos : 0 < B H_α H_α := hpos H_α hHα_ne
  let c : ℝ := (Real.sqrt (B H_α H_α))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hBHα_pos)
  have hc2 : c ^ 2 * B H_α H_α = 1 := by
    have hs : Real.sqrt (B H_α H_α) ^ 2 = B H_α H_α := Real.sq_sqrt hBHα_pos.le
    dsimp only [c]
    rw [inv_pow, hs, inv_mul_cancel₀ hBHα_pos.ne']
  let e₁ : 𝔤 := c • X
  let e₂ : 𝔤 := c • Y
  let e₃ : 𝔤 := (c ^ 2) • H_α
  have h_e1_e2 : ⁅e₁, e₂⁆ = e₃ := by
    dsimp only [e₁, e₂, e₃]
    rw [smul_lie, lie_smul, smul_smul, ← sq, hHα_def]
  have h_e1_e3 : ⁅e₁, e₃⁆ = -e₂ := by
    dsimp only [e₁, e₃, e₂]
    have hHα_X : ⁅H_α, X⁆ = α ⟨H_α, hHα_mem⟩ • Y := hHX ⟨H_α, hHα_mem⟩
    have hBHα_self : B H_α H_α = α ⟨H_α, hHα_mem⟩ := hBHα ⟨H_α, hHα_mem⟩
    have hsk : ⁅X, H_α⁆ = -⁅H_α, X⁆ := (lie_skew X H_α).symm
    rw [smul_lie, lie_smul, hsk, smul_neg, smul_neg, hHα_X,
      ← hBHα_self, smul_smul, smul_smul, mul_assoc, hc2, mul_one]
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
    BoundarylessManifold.isInteriorPoint
  let e₁' : GroupLieAlgebra 𝓘(ℝ, E) G := eLie e₁
  let e₂' : GroupLieAlgebra 𝓘(ℝ, E) G := eLie e₂
  let e₃' : GroupLieAlgebra 𝓘(ℝ, E) G := eLie e₃
  let eMod : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ[ℝ] E :=
    groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, E)) (G := G)
  let v₂ : E := eMod e₂'
  let v₃ : E := eMod e₃'
  have h_e1'_e2' : ⁅e₁', e₂'⁆ = e₃' := by
    dsimp only [e₁', e₂', e₃']
    rw [← eLie.map_lie, h_e1_e2]
  have h_e1'_e3' : ⁅e₁', e₃'⁆ = -e₂' := by
    dsimp only [e₁', e₂', e₃']
    rw [← eLie.map_lie, h_e1_e3, map_neg]
  let B_tan : LinearMap.BilinForm ℝ E :=
    B.compl₁₂ (eLie.symm.toLinearMap.comp eMod.symm.toLinearMap)
      (eLie.symm.toLinearMap.comp eMod.symm.toLinearMap)
  let b_clm : E →L[ℝ] E →L[ℝ] ℝ := B_tan.toContinuousBilinearMap
  let A_op : E →L[ℝ] E := (Module.End.toContinuousLinearMap E)
    (eMod.conj (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) e₁'))
  have hA_apply : ∀ y : GroupLieAlgebra 𝓘(ℝ, E) G,
      A_op (eMod y) = eMod ⁅e₁', y⁆ := fun y ↦ by
    change (eMod.conj (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) e₁')) (eMod y) = eMod ⁅e₁', y⁆
    simp [LinearEquiv.conj_apply]
  have hA_skew : ∀ v : E, b_clm (A_op v) v = 0 := fun v ↦ by
    let y : GroupLieAlgebra 𝓘(ℝ, E) G := eMod.symm v
    have hv : v = eMod y := (eMod.apply_symm_apply v).symm
    have hval : b_clm (A_op v) v = B_tan (A_op v) v := rfl
    rw [hval, hv]
    dsimp only [B_tan, LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hA_apply y, eMod.symm_apply_apply, eMod.symm_apply_apply]
    change B (eLie.symm ⁅e₁', y⁆) (eLie.symm y) = 0
    rw [eLie.symm.map_lie, eLie.symm_apply_apply]
    have hi := hinv e₁ (eLie.symm y) (eLie.symm y)
    linarith [hsymm.eq ⁅e₁, eLie.symm y⁆ (eLie.symm y)]
  let f_orb : ℝ → E := fun s ↦
    (show E from tangentAd (I := 𝓘(ℝ, E))
      (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (s • e₁')) e₃')
  let g_trig : ℝ → E := fun s ↦ Real.cos s • v₃ - Real.sin s • v₂
  let diff_fn : ℝ → E := fun s ↦ f_orb s - g_trig s
  have hdiff_deriv : ∀ s : ℝ, HasDerivAt diff_fn (A_op (diff_fn s)) s := fun s ↦ by
    have hf := hasDerivAt_tangentAd_mulInvariantExp_smul_apply (I := 𝓘(ℝ, E)) (G := G) e₁' e₃' s
    have hg1 := (Real.hasDerivAt_cos s).smul_const v₃
    have hg2 := (Real.hasDerivAt_sin s).smul_const v₂
    have hg := hg1.sub hg2
    have ha3 : A_op v₃ = -v₂ := by
      dsimp only [v₃, v₂]
      rw [hA_apply e₃', h_e1'_e3', map_neg]
    have ha2 : A_op v₂ = v₃ := by
      dsimp only [v₂, v₃]
      rw [hA_apply e₂', h_e1'_e2']
    have hAg : A_op (g_trig s) = -(Real.sin s) • v₃ - Real.cos s • v₂ := by
      dsimp only [g_trig]
      rw [map_sub, map_smul, map_smul, ha3, ha2, smul_neg, neg_smul]
      abel
    have hsub := hf.sub (hg.congr_deriv hAg.symm)
    rwa [← map_sub A_op (f_orb s) (g_trig s)] at hsub
  let E_fn : ℝ → ℝ := fun s ↦ b_clm (diff_fn s) (diff_fn s)
  have hE_deriv : ∀ s : ℝ, HasDerivAt E_fn 0 s := fun s ↦ by
    have hd := (ContinuousLinearMap.isBoundedBilinearMap b_clm).hasFDerivAt (diff_fn s, diff_fn s)
    have hp := (hdiff_deriv s).hasFDerivAt.prodMk (hdiff_deriv s).hasFDerivAt
    have hc := (hd.comp s hp).hasDerivAt
    refine hc.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    change b_clm (diff_fn s) (A_op (diff_fn s)) + b_clm (A_op (diff_fn s)) (diff_fn s) = 0
    have hsymm_b : b_clm (diff_fn s) (A_op (diff_fn s)) = b_clm (A_op (diff_fn s)) (diff_fn s) :=
      hsymm.eq (eLie.symm (eMod.symm (diff_fn s))) (eLie.symm (eMod.symm (A_op (diff_fn s))))
    linarith [hA_skew (diff_fn s)]
  have hE_const : E_fn Real.pi = E_fn 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
      (fun s ↦ (hE_deriv s).deriv) Real.pi 0
  have hdiff0 : diff_fn 0 = 0 := by
    have hf0 : f_orb 0 = v₃ := by
      dsimp only [f_orb]
      rw [zero_smul, mulInvariantExp_zero, tangentAd_one, LieEquiv.refl_apply]
      rfl
    have hg0 : g_trig 0 = v₃ := by simp [g_trig]
    change f_orb 0 - g_trig 0 = 0
    rw [hf0, hg0, sub_self]
  have hE_pi : E_fn Real.pi = 0 := by
    rw [hE_const]
    simp [E_fn, hdiff0]
  have hdiff_pi : diff_fn Real.pi = 0 := by
    by_contra hne
    have hne' : eLie.symm (eMod.symm (diff_fn Real.pi)) ≠ 0 := fun h0 ↦
      hne (eMod.symm.injective (eLie.symm.injective (h0.trans (map_zero _).symm)))
    exact (hpos _ hne').ne' hE_pi
  let n : G := lieExp (I := 𝓘(ℝ, E)) (Real.pi • e₁)
  have hn_eq_mul : n = mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (Real.pi • e₁') := by
    dsimp only [n, e₁']
    rw [lieExp_eq_mulInvariantExp,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply BoundarylessManifold.isInteriorPoint,
      map_smul]
  have hAd_e3 : Ad (I := 𝓘(ℝ, E)) n e₃ = -e₃ := by
    have htan : f_orb Real.pi = g_trig Real.pi := sub_eq_zero.mp hdiff_pi
    dsimp only [g_trig] at htan
    rw [Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, sub_zero] at htan
    have htan' : tangentAd (I := 𝓘(ℝ, E))
        (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (Real.pi • e₁')) e₃' = -e₃' := htan
    refine EquivLike.injective eLie ?_
    rw [map_neg]
    dsimp only [eLie]
    rw [leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, hn_eq_mul]
    exact htan'
  have hAd_Hα : Ad (I := 𝓘(ℝ, E)) n H_α = -H_α := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have h1 : (c ^ 2) • Ad (I := 𝓘(ℝ, E)) n H_α = -((c ^ 2) • H_α) := by
      rw [← map_smul]
      exact hAd_e3
    have h2 := congrArg (fun z : 𝔤 ↦ (c ^ 2)⁻¹ • z) h1
    simpa [smul_smul, inv_mul_cancel₀ hc2_pos.ne'] using h2
  have hAd_refl : ∀ H : 𝔥, Ad (I := 𝓘(ℝ, E)) n H.1 = orthoRefl B H_α H.1 := fun H ↦ by
    let r : ℝ := B H.1 H_α / B H_α H_α
    let K : 𝔤 := H.1 - r • H_α
    have hK_mem : K ∈ 𝔥 := 𝔥.sub_mem H.2 (𝔥.smul_mem r hHα_mem)
    have hBK0 : B H_α K = 0 := by
      dsimp only [K, r]
      rw [map_sub, map_smul, smul_eq_mul, hsymm.eq H_α H.1,
        div_mul_cancel₀ _ hBHα_pos.ne', sub_self]
    have hαK0 : α ⟨K, hK_mem⟩ = 0 := (hBHα ⟨K, hK_mem⟩).symm.trans hBK0
    have hlie_e1_K : ⁅e₁, K⁆ = 0 := by
      dsimp only [e₁]
      have hsk : ⁅X, K⁆ = -⁅K, X⁆ := (lie_skew X K).symm
      have hKX : ⁅K, X⁆ = α ⟨K, hK_mem⟩ • Y := hHX ⟨K, hK_mem⟩
      rw [smul_lie, hsk, hKX, hαK0, zero_smul, neg_zero, smul_zero]
    have hAd_K : Ad (I := 𝓘(ℝ, E)) n K = K :=
      Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero hlie_e1_K Real.pi
    have hH_split : H.1 = r • H_α + K := by
      dsimp only [K]
      abel
    calc
      Ad (I := 𝓘(ℝ, E)) n H.1 = Ad (I := 𝓘(ℝ, E)) n (r • H_α + K) := by rw [← hH_split]
      _ = r • Ad (I := 𝓘(ℝ, E)) n H_α + Ad (I := 𝓘(ℝ, E)) n K := by rw [map_add, map_smul]
      _ = r • (-H_α) + K := by rw [hAd_Hα, hAd_K]
      _ = orthoRefl B H_α H.1 := by
        dsimp only [orthoRefl, LinearMap.coe_mk, AddHom.coe_mk, K, r]
        have h2r : 2 * B H.1 H_α / B H_α H_α =
            B H.1 H_α / B H_α H_α + B H.1 H_α / B H_α H_α := by ring
        rw [h2r, smul_neg, add_smul]
        abel
  have hrefl_mem : ∀ H : 𝔥, orthoRefl B H_α H.1 ∈ 𝔥 := fun H ↦
    𝔥.sub_mem H.2 (𝔥.smul_mem _ hHα_mem)
  have hn_norm : n ∈ Subgroup.normalizer (T : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · intro hg
      rw [← SetLike.mem_coe, ← hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E))]
        at hg ⊢
      obtain ⟨Z, hZ, rfl⟩ := hg
      refine ⟨Ad (I := 𝓘(ℝ, E)) n Z, ?_, (conj_lieExp (I := 𝓘(ℝ, E)) n Z).symm⟩
      rw [hAd_refl ⟨Z, hZ⟩]
      exact hrefl_mem ⟨Z, hZ⟩
    · intro hng
      rw [← SetLike.mem_coe, ← hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E))]
        at hng ⊢
      obtain ⟨Z, hZ, hZeq⟩ := hng
      let W : 𝔤 := orthoRefl B H_α Z
      have hW_mem : W ∈ 𝔥 := hrefl_mem ⟨Z, hZ⟩
      have hAdW : Ad (I := 𝓘(ℝ, E)) n W = Z := by
        rw [hAd_refl ⟨W, hW_mem⟩]
        exact orthoRefl_involutive B hBHα_pos.ne' Z
      have hexpW : n * lieExp (I := 𝓘(ℝ, E)) W * n⁻¹ = n * g * n⁻¹ := by
        rw [conj_lieExp, hAdW, hZeq]
      refine ⟨W, hW_mem, ?_⟩
      calc
        lieExp (I := 𝓘(ℝ, E)) W = n⁻¹ * (n * lieExp (I := 𝓘(ℝ, E)) W * n⁻¹) * n := by group
        _ = n⁻¹ * (n * g * n⁻¹) * n := by rw [hexpW]
        _ = g := by group
  exact ⟨n, hn_norm, hAd_refl⟩

/-- **Gotô's single-commutator theorem (1949)**: in any compact connected smooth real Lie group `G`
modeled without boundary on `E` whose Lie algebra `LeftInvariantDerivation 𝓘(ℝ, E) G` has trivial
center, every element `g : G` is a single commutator `⁅a, b⁆`. -/
theorem goto_exists_commutatorElement_eq_of_center_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (hcenter : LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) = ⊥) (g : G) :
    ∃ a b : G, ⁅a, b⁆ = g := by
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) G
  have hcomp_lie : LieAlgebra.IsCompact 𝔤 :=
    LieGroup.isCompact_lieAlgebra_of_compactSpace (I := 𝓘(ℝ, E)) (G := G)
  have _ : FiniteDimensional ℝ 𝔤 := hcomp_lie.finiteDimensional
  obtain ⟨B, hsymm, hpos_q, hinv⟩ := hcomp_lie.exists_posDef_lieInvariant
  have hpos : ∀ x : 𝔤, x ≠ 0 → 0 < B x x := B.posDef_toQuadraticMap_iff.mp hpos_q
  obtain ⟨T, hT⟩ := exists_isMaximalTorus 𝓘(ℝ, E) (G := G)
  let _ : IsMulCommutative T := hT.isTorus.isMulCommutative
  let 𝔥 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  have _ : IsLieAbelian 𝔥 := isLieAbelian_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (K := T)
  let BH : LinearMap.BilinForm ℝ 𝔥 := B.restrict 𝔥.toSubmodule
  have hBH_pos : ∀ v : 𝔥, v ≠ 0 → 0 < BH v v := fun v hv ↦
    hpos v.1 (fun h0 ↦ hv (Subtype.ext h0))
  let S_refl : Set 𝔥 :=
    {v : 𝔥 | v ≠ 0 ∧ ∃ n ∈ Subgroup.normalizer (T : Set G),
      ∀ H : 𝔥, Ad (I := 𝓘(ℝ, E)) n H.1 = orthoRefl B v.1 H.1}
  have hspan_top : Submodule.span ℝ S_refl = ⊤ := by
    by_contra hne_top
    let U := Submodule.span ℝ S_refl
    let BHU := BH.restrict U
    have hndU : BHU.Nondegenerate := BHU.nondegenerate_of_anisotropic fun u h0 ↦
      Subtype.ext (by_contra fun hne ↦ (hBH_pos u.1 hne).ne' h0)
    have hU_compl : ∃ H₀ : 𝔥, H₀ ≠ 0 ∧ ∀ u ∈ U, BH u H₀ = 0 := by
      have hne_all : ∃ x : 𝔥, x ∉ U := by
        by_contra! hall
        exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      obtain ⟨x, hxU⟩ := hne_all
      let fU : Module.Dual ℝ U :=
        { toFun := fun u ↦ BH x u.1
          map_add' := fun a b ↦ by simp
          map_smul' := fun r a ↦ by simp }
      let p : U := (BHU.toDual hndU).symm fU
      have hp : ∀ u : U, BH p.1 u.1 = BH x u.1 := fun u ↦
        BHU.apply_toDual_symm_apply (hB := hndU) fU u
      refine ⟨x - p.1, fun h0 ↦ hxU (sub_eq_zero.mp h0 ▸ p.2), fun u hu ↦ ?_⟩
      change B u.1 (x.1 - p.1.1) = 0
      have hp' : B p.1.1 u.1 = B x.1 u.1 := hp ⟨u, hu⟩
      rw [hsymm.eq u.1 (x.1 - p.1.1), map_sub, LinearMap.sub_apply, hp', sub_self]
    obtain ⟨H₀, hH₀_ne, hH₀_orth⟩ := hU_compl
    have hH₀_not_cent : ∃ z : 𝔤, ⁅H₀.1, z⁆ ≠ 0 := by
      by_contra! hcent
      have hmem : H₀.1 ∈ LieAlgebra.center ℝ 𝔤 := by
        rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]
        exact hcent
      rw [hcenter, LieSubmodule.mem_bot] at hmem
      exact hH₀_ne (Subtype.ext hmem)
    obtain ⟨X, Y, H_α, α, _, _, hHα_def, hHα_mem, hHX, hBHα, hα_pos⟩ :=
      exists_root_plane_of_orthog B hsymm hpos hinv 𝔥
        (fun x hx ↦ hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero hx) H₀.2 hH₀_not_cent
    have hHα_ne : H_α ≠ 0 := fun h0 ↦ by
      have hB0 : B H_α H₀.1 = 0 := by rw [h0, map_zero, LinearMap.zero_apply]
      exact hα_pos.ne' ((hBHα H₀).symm.trans hB0)
    obtain ⟨n, hn_norm, hAd_n⟩ := Ad_lieExp_pi_root_reflection B hsymm hpos hinv hT
      hHα_def hHα_mem hHX hBHα hHα_ne
    have hv_mem : (⟨H_α, hHα_mem⟩ : 𝔥) ∈ S_refl :=
      ⟨fun h0 ↦ hHα_ne (congrArg Subtype.val h0), n, hn_norm, hAd_n⟩
    have horth := hH₀_orth ⟨H_α, hHα_mem⟩ (Submodule.subset_span hv_mem)
    exact hα_pos.ne' ((hBHα H₀).symm.trans horth)
  obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ S_refl
  rw [hspan_top] at hb_span
  have _ : Finite b_set := hb_li.finite
  let _ : Fintype b_set := Fintype.ofFinite b_set
  let m : ℕ := Fintype.card b_set
  let e_idx : Fin m ≃ b_set := (Fintype.equivFin b_set).symm
  let f_vec : Fin m → 𝔥 := fun i ↦ (e_idx i).1
  have hf_li : LinearIndependent ℝ f_vec := hb_li.comp e_idx e_idx.injective
  have hf_span : Submodule.span ℝ (Set.range f_vec) = ⊤ := by
    have hrng : Set.range f_vec = b_set := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact (e_idx i).2
      · intro hv
        exact ⟨e_idx.symm ⟨v, hv⟩, by simp [f_vec]⟩
    rwa [hrng]
  have hf_mem : ∀ i : Fin m, f_vec i ∈ S_refl := fun i ↦ hb_sub (e_idx i).2
  choose n_fn hn_norm hn_refl using fun i : Fin m ↦ (hf_mem i).2
  let w : G := ((List.ofFn n_fn).prod : G)
  have hw_norm : w ∈ Subgroup.normalizer (T : Set G) :=
    (Subgroup.normalizer (T : Set G)).list_prod_mem fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hn_norm i
  have hAd_prod : ∀ {k : ℕ} (ns : Fin k → G) (vs : Fin k → 𝔥),
      (∀ i, ∀ H : 𝔥, Ad (I := 𝓘(ℝ, E)) (ns i) H.1 = orthoRefl B (vs i).1 H.1) →
      ∀ H : 𝔥,
        Ad (I := 𝓘(ℝ, E)) (List.ofFn ns).prod H.1 =
          ((List.ofFn vs).foldr (fun v acc ↦ orthoRefl BH v acc) H).1 := by
    intro k
    induction k with
    | zero =>
      intro ns vs _ H
      simp
    | succ k ih =>
      intro ns vs hns H
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.foldr_cons, Ad_mul,
        LieEquiv.trans_apply]
      let ns' : Fin k → G := fun j ↦ ns j.succ
      let vs' : Fin k → 𝔥 := fun j ↦ vs j.succ
      let H' : 𝔥 := (List.ofFn vs').foldr (fun v acc ↦ orthoRefl BH v acc) H
      have hrec := ih ns' vs' (fun j H₀ ↦ hns j.succ H₀) H
      rw [hrec, hns 0 H']
      rfl
  let L_end : 𝔥 →ₗ[ℝ] 𝔥 :=
    { toFun := fun H ↦ ⟨Ad (I := 𝓘(ℝ, E)) w H.1 - H.1,
        𝔥.sub_mem (Ad_mem_lieSubalgebraOfSubgroup hw_norm H.2) H.2⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [map_add, add_sub_add_comm])
      map_smul' := fun r u ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
  have hL_inj : Function.Injective L_end := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro H hH
    rw [Submodule.mem_bot]
    have hfix1 : Ad (I := 𝓘(ℝ, E)) w H.1 = H.1 :=
      sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hH))
    have hfix2 : (List.ofFn f_vec).foldr (fun v acc ↦ orthoRefl BH v acc) H = H :=
      Subtype.ext ((hAd_prod n_fn f_vec hn_refl H).symm.trans hfix1)
    have horth_all := orthoRefl_basis_fixed_orthog BH hBH_pos hf_li hfix2
    have hBH_zero : ∀ z ∈ Submodule.span ℝ (Set.range f_vec), BH H z = 0 := fun z hz ↦ by
      refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero _)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
      obtain ⟨i, rfl⟩ := hy
      exact horth_all i
    have hself : BH H H = 0 := hBH_zero H (hf_span ▸ Submodule.mem_top)
    by_contra hne
    exact (hBH_pos H hne).ne' hself
  have hL_surj : Function.Surjective L_end := LinearMap.injective_iff_surjective.mp hL_inj
  have hcov : g ∈ ⋃ a : G, (T.map (MulAut.conj a).toMonoidHom : Set G) := by
    rw [hT.iUnion_map_conj_eq_univ 𝓘(ℝ, E)]
    exact Set.mem_univ g
  obtain ⟨a, t, ht, rfl⟩ := Set.mem_iUnion.mp hcov
  have ht_exp : t ∈ lieExp (I := 𝓘(ℝ, E)) '' (𝔥 : Set 𝔤) := by
    rw [hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E))]
    exact ht
  obtain ⟨Y, hY, rfl⟩ := ht_exp
  obtain ⟨X, hX⟩ := hL_surj ⟨Y, hY⟩
  let s : G := lieExp (I := 𝓘(ℝ, E)) X.1
  have hcomm_ws : ⁅w, s⁆ = lieExp (I := 𝓘(ℝ, E)) Y := by
    have hAdX_mem : Ad (I := 𝓘(ℝ, E)) w X.1 ∈ 𝔥 := Ad_mem_lieSubalgebraOfSubgroup hw_norm X.2
    have hlie0 : ⁅Ad (I := 𝓘(ℝ, E)) w X.1, -X.1⁆ = 0 :=
      lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hAdX_mem (𝔥.neg_mem X.2)
    have hexp_add := lieExp_add_of_lie_eq_zero (I := 𝓘(ℝ, E)) hlie0
    have hY_eq : Ad (I := 𝓘(ℝ, E)) w X.1 + -X.1 = Y := by
      rw [← sub_eq_add_neg]
      exact congrArg Subtype.val hX
    rw [hY_eq] at hexp_add
    dsimp only [commutatorElement_def, s]
    rw [hexp_add, conj_lieExp, lieExp_neg]
  refine ⟨a * w * a⁻¹, a * s * a⁻¹, ?_⟩
  change (a * w * a⁻¹) * (a * s * a⁻¹) * (a * w * a⁻¹)⁻¹ * (a * s * a⁻¹)⁻¹ =
    MulAut.conj a (lieExp (I := 𝓘(ℝ, E)) Y)
  rw [MulAut.conj_apply, ← hcomm_ws]
  dsimp only [commutatorElement_def]
  group

end RootPlanesAndGoto

section CompactLieLeviMalcev

/-- Every centerless Lie subalgebra `𝔥` of a compact smooth real Lie group `G` integrates to a
smooth homomorphism `φ : ContMDiffMonoidMorphism 𝓘(ℝ, ES) 𝓘(ℝ, E) ∞ K G` out of a compact,
connected, simply connected smooth real Lie group `K` whose Lie map is a Lie-algebra isomorphism
onto `𝔥`. -/
theorem lie_exists_compact_connected_hom_of_center_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G]
    (𝔥 : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    (hcenter : LieAlgebra.center ℝ 𝔥 = ⊥) :
    ∃ (ES : Type) (_ : NormedAddCommGroup ES) (_ : NormedSpace ℝ ES) (_ : FiniteDimensional ℝ ES)
      (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace ES K) (_ : Group K)
      (_ : LieGroup 𝓘(ℝ, ES) ∞ K) (_ : CompactSpace K) (_ : ConnectedSpace K)
      (_ : SimplyConnectedSpace K)
      (φ : ContMDiffMonoidMorphism 𝓘(ℝ, ES) 𝓘(ℝ, E) ∞ K G)
      (eK : LeftInvariantDerivation 𝓘(ℝ, ES) K ≃ₗ⁅ℝ⁆ 𝔥),
      lieMap φ = 𝔥.incl.comp eK.toLieHom := by
  have hcompG : LieAlgebra.IsCompact (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    LieGroup.isCompact_lieAlgebra_of_compactSpace (I := 𝓘(ℝ, E)) (G := G)
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) := hcompG.finiteDimensional
  obtain ⟨BG, hsymmG, hposG, hinvG⟩ := hcompG.exists_posDef_lieInvariant
  have hcompH : LieAlgebra.IsCompact 𝔥 :=
    ⟨inferInstance, BG.restrict 𝔥.toSubmodule, ⟨fun u v ↦ hsymmG.eq u.1 v.1⟩,
     (BG.restrict 𝔥.toSubmodule).posDef_toQuadraticMap_iff.mpr fun u hu ↦
       (BG.posDef_toQuadraticMap_iff.mp hposG) u.1 (fun h0 ↦ hu (Subtype.ext h0)),
     fun u v w ↦ hinvG u.1 v.1 w.1⟩
  obtain ⟨ES, _, _, _, K₀, _, _, _, _, _, _, ⟨e₀⟩⟩ :=
    LieGroup.exists_compact_lieGroup_of_isCompact (𝔤 := 𝔥)
  let _ : T2Space K₀ := (𝓘(ℝ, ES)).t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup K₀ := topologicalGroup_of_lieGroup 𝓘(ℝ, ES) ∞
  let _ : LocallyPathConnectedSpace K₀ := ChartedSpace.locallyPathConnectedSpace ES K₀
  let _ : SemilocallySimplyConnectedSpace K₀ := (𝓘(ℝ, ES)).semilocallySimplyConnectedSpace K₀
  let K := UniversalCover (1 : K₀)
  let eCov : LeftInvariantDerivation 𝓘(ℝ, ES) K ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, ES) K₀ :=
    TauCeti.UniversalCover.lieEquivProjHom 𝓘(ℝ, ES) K₀
  let eK : LeftInvariantDerivation 𝓘(ℝ, ES) K ≃ₗ⁅ℝ⁆ 𝔥 := eCov.trans e₀
  let _ : T2Space K := (𝓘(ℝ, ES)).t2Space_of_lieGroup ∞
  let eGrp : GroupLieAlgebra 𝓘(ℝ, ES) K ≃ₗ⁅ℝ⁆ 𝔥 :=
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, ES)) (G := K)
      BoundarylessManifold.isInteriorPoint).symm.trans eK
  have hcentK : LieAlgebra.center ℝ (GroupLieAlgebra 𝓘(ℝ, ES) K) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker] at hx
    have hx' : eGrp x ∈ LieAlgebra.center ℝ 𝔥 := by
      rw [← LieAlgebra.self_module_ker_eq_center, LieModule.mem_ker]
      intro y
      rw [← eGrp.apply_symm_apply y, ← eGrp.map_lie, hx (eGrp.symm y), map_zero]
    rw [hcenter, LieSubmodule.mem_bot] at hx'
    exact eGrp.injective (hx'.trans (map_zero eGrp).symm)
  obtain ⟨BH, hsymmH, hposH, hinvH⟩ := hcompH.exists_posDef_lieInvariant
  have hcompK : CompactSpace K :=
    compactSpace_of_center_eq_bot_of_exists_posDef_lieInvariant (I := 𝓘(ℝ, ES)) (G := K) hcentK
      ⟨BH.compl₁₂ eGrp.toLinearMap eGrp.toLinearMap, hsymmH.compl₁₂ eGrp.toLinearMap,
       BH.posDef_toQuadraticMap_compl₁₂ hposH eGrp.toLinearMap eGrp.injective,
       hinvH.compl₁₂ eGrp.toLieHom⟩
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  obtain ⟨φ, hφ_lie, -⟩ := LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
    (I := 𝓘(ℝ, ES)) (I' := 𝓘(ℝ, E)) (G := K) (G' := G) (𝔥.incl.comp eK.toLieHom)
  exact ⟨ES, inferInstance, inferInstance, inferInstance, K, inferInstance, inferInstance,
    inferInstance, inferInstance, hcompK, inferInstance, inferInstance, φ, eK, hφ_lie⟩

/-- Any smooth Lie group homomorphism out of a compact smooth real Lie group whose Lie differential
`lieMap φ` is injective has finite kernel `Finite φ.toMonoidHom.ker`. -/
theorem lie_finite_ker_of_lieMap_injective
    {ES E : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Type*} [TopologicalSpace K] [ChartedSpace ES K] [Group K] [LieGroup 𝓘(ℝ, ES) ∞ K]
    [CompactSpace K]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (φ : ContMDiffMonoidMorphism 𝓘(ℝ, ES) 𝓘(ℝ, E) ∞ K G)
    (hinj : Function.Injective (lieMap φ)) :
    Finite φ.toMonoidHom.ker := by
  let _ : T2Space K := (𝓘(ℝ, ES)).t2Space_of_lieGroup ∞
  let _ : T2Space G := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, ES) ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, ES) K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hcl : IsClosed (φ.toMonoidHom.ker : Set K) :=
    isClosed_singleton.preimage φ.contMDiff_toFun.continuous
  have hcl_bot : IsClosed ((⊥ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have _ : Finite (⊥ : Subgroup G) := inferInstance
  have _ : DiscreteTopology (⊥ : Subgroup G) := Finite.instDiscreteTopology
  have hbot_lie : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (⊥ : Subgroup G) = ⊥ :=
    (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := 𝓘(ℝ, E)) hcl_bot).mp inferInstance
  have hker_lie : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, ES)) φ.toMonoidHom.ker = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    rw [LieSubalgebra.mem_bot]
    rw [mem_lieSubalgebraOfSubgroup hcl] at hX
    have himg : lieMap φ X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (⊥ : Subgroup G) := by
      rw [mem_lieSubalgebraOfSubgroup hcl_bot]
      intro t
      rw [← map_smul, ← map_lieExp φ (t • X)]
      exact Subgroup.mem_bot.mpr (hX t)
    rw [hbot_lie, LieSubalgebra.mem_bot] at himg
    exact hinj (himg.trans (map_zero (lieMap φ)).symm)
  have _ : CompactSpace φ.toMonoidHom.ker := isCompact_iff_compactSpace.mp hcl.isCompact
  have _ : DiscreteTopology φ.toMonoidHom.ker :=
    (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := 𝓘(ℝ, ES)) hcl).mpr hker_lie
  exact Finite.of_finite_univ isCompact_univ.finite_of_discrete

end CompactLieLeviMalcev

end TopologicalGroup
