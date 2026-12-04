module

public import PaperLib.Geometry.HypersurfaceRigidity.SupportUmbilicity
public import Mathlib.Topology.Covering.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.Homotopy.Covering

/-!
# Spherical Gauss Covering and Barbosa–do Carmo Rigidity of Stable CMC Immersions

Completes the standard-axiom proof of Barbosa–do Carmo's sphere rigidity theorem
(`isEmbeddedSphereImage_of_isVolumePreservingStableImmersion`) for all dimensions `n ≥ 1` from the
total umbilicity theorem (`umbilic_of_isVolumePreservingStableImmersion`):
1. **Path-connectedness & constant sphere center (`n ≥ 1`)**:
   - Every connected `C^2` oriented immersion domain is path-connected
     (`pathConnectedSpace_of_isC2OrientedImmersion`).
   - On a connected `C^2` immersion with nonzero constant mean curvature `c` and umbilic shape
     operator `S = (c / n) • id`, the center map `p ↦ ι p - (n / c) • N p` has zero chart
     derivative, hence is locally constant and globally equal to a fixed center `x₀`
     (`exists_sphere_center_of_umbilic_cmc`).
2. **Signed Gauss covering map (`n ≥ 1`) and simple-connectivity injectivity (`n ≥ 2`)**:
   - Writing `ι p = x₀ + r • q(p)` with `r = |n / c| > 0` and unit signed Gauss map
     `q : M → S^n`, hemisphere projection and `ContDiffAt.toOpenPartialHomeomorph` prove that `q`
     is a local homeomorphism and hence a surjective covering map onto `S^n`
     (`isCoveringMap_signedGauss_of_sphere_eq`), yielding `Set.range ι = sphere x₀ r`.
   - When `n ≥ 2`, `S^n` is simply connected (`TauCeti.simplyConnectedSpace_sphere`), so the
     covering map `q` from path-connected `M` is injective (`IsCoveringMap.injective`).
3. **One-dimensional covering degree `k = 1` from stability (`n = 1`)**:
   - Lifting the universal angular map `ℝ → S^1` through `q` classifies `M ≃ₜ S^1` as a `k`-sheeted
     circular covering (`k ≥ 1`); testing `IsVolumePreservingStableImmersion` against the
     pulled-back first coordinate `ζ(p) = (Φ⁻¹ p)_0` yields `0 ≤ (π / (r k)) (1 - k^2)`, forcing
     `k = 1` and injectivity (`injective_of_isVolumePreservingStableImmersion_dim_one`).

## Main declarations

* `HypersurfaceRigidity.pathConnectedSpace_of_isC2OrientedImmersion`:
  every connected `C^2` oriented immersion domain is path-connected.
* `HypersurfaceRigidity.exists_sphere_center_of_umbilic_cmc`:
  an umbilic `C^2` immersion with constant nonzero mean curvature `c` satisfies
  `ι p = x₀ + (n / c) • N p` for a single ambient center `x₀`.
* `HypersurfaceRigidity.isCoveringMap_signedGauss_of_sphere_eq`:
  the signed unit Gauss map of a compact connected spherical `C^2` immersion is a surjective
  covering map onto `S^n`, giving `Set.range ι = sphere x₀ r`.
* `HypersurfaceRigidity.injective_of_isVolumePreservingStableImmersion_dim_one`:
  one-dimensional volume-preserving stable compact connected CMC immersions are injective.
* `HypersurfaceRigidity.isEmbeddedSphereImage_of_isVolumePreservingStableImmersion`:
  Barbosa–do Carmo sphere rigidity for all `n ≥ 1`.
-/

public section

namespace HypersurfaceRigidity

open Filter Function MeasureTheory Metric Set Topology
open scoped ContinuousMap

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### Section 1: Path-Connectedness, Sphere Center, and Signed Gauss Covering -/

private lemma isOpen_chart_inter_preimage {n : ℕ} {M : Type*} [TopologicalSpace M]
    {ι N : M → Euc[n + 1]} {U : Set Euc[n]} {V : Set M} {φ : Euc[n] → M} {ψ : M → Euc[n]}
    (hchart : IsC2ImmersionChart n ι N U V φ ψ) {W : Set Euc[n]} (hW : IsOpen W) :
    IsOpen (V ∩ ψ ⁻¹' W) :=
  isOpen_iff_mem_nhds.mpr fun q ⟨hqV, hqW⟩ ↦
    Filter.inter_mem (hchart.2.1.mem_nhds hqV)
      (((hchart.2.2.2.2.2.2.2.1 q hqV).continuousAt
        (hchart.2.1.mem_nhds hqV)).preimage_mem_nhds (hW.mem_nhds hqW))

/-- Every connected topological space admitting a `C^2` oriented immersion into `ℝ^{n+1}` is
path-connected. -/
theorem pathConnectedSpace_of_isC2OrientedImmersion {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ConnectedSpace M] {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N) :
    PathConnectedSpace M := by
  have hloc : ∀ p : M, ∃ O : Set M, IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O, Joined p q := fun p ↦ by
    rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
    have hu : ψ p ∈ U := hchart.2.2.2.1 hpV
    rcases Metric.isOpen_iff.mp hchart.1 (ψ p) hu with ⟨ε, hε, hball⟩
    refine ⟨V ∩ ψ ⁻¹' Metric.ball (ψ p) ε,
      isOpen_chart_inter_preimage hchart Metric.isOpen_ball,
      ⟨hpV, Metric.mem_ball_self hε⟩, fun q ⟨hqV, hqB⟩ ↦ ?_⟩
    let seg : unitInterval → Euc[n] := fun t ↦ (1 - (t : ℝ)) • ψ p + (t : ℝ) • ψ q
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hseg_mem : ∀ t : unitInterval, seg t ∈ U := fun t ↦
      hball ((convex_ball (ψ p) ε) (Metric.mem_ball_self hε) hqB
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ)))
    refine ⟨{
      toFun := φ ∘ seg
      continuous_toFun := hchart.2.2.2.2.2.2.1.comp_continuous hseg_cont hseg_mem
      source' := by
        change φ ((1 - (0 : ℝ)) • ψ p + (0 : ℝ) • ψ q) = p
        simp [hchart.2.2.2.2.2.1 hpV]
      target' := by
        change φ ((1 - (1 : ℝ)) • ψ p + (1 : ℝ) • ψ q) = q
        simp [hchart.2.2.2.2.2.1 hqV] }⟩
  let p₀ : M := Classical.arbitrary M
  let S : Set M := {q : M | Joined p₀ q}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    rcases hloc p with ⟨O, hO, hpO, hjoin⟩
    exact Filter.mem_of_superset (hO.mem_nhds hpO) fun q hq ↦ hp.trans (hjoin q hq)
  have hSc_open : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun p hp ↦ by
    rcases hloc p with ⟨O, hO, hpO, hjoin⟩
    exact Filter.mem_of_superset (hO.mem_nhds hpO) fun q hq hqS ↦ hp (hqS.trans (hjoin q hq).symm)
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩ ⟨p₀, Joined.refl p₀⟩
  have hS_all : ∀ x : M, Joined p₀ x := fun x ↦ by
    have hx : x ∈ S := hS_univ ▸ Set.mem_univ x
    exact hx
  exact { nonempty := ⟨p₀⟩, joined := fun x y ↦ (hS_all x).symm.trans (hS_all y) }

/-- On a connected `C^2` oriented immersion with nonzero constant mean curvature `c` whose shape
operator in every chart equals `(c / n) • id`, the point `ι p - (n / c) • N p` is independent of
`p : M`. -/
theorem exists_sphere_center_of_umbilic_cmc {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N)
    {c : ℝ} (hc : c ≠ 0)
    (humb : ∀ (U : Set Euc[n]) (V : Set M) (φ : Euc[n] → M) (ψ : M → Euc[n]),
      IsC2ImmersionChart n ι N U V φ ψ → ∀ u ∈ U,
        ∀ v : Euc[n], fderiv ℝ (N ∘ φ) u v = (c / (n : ℝ)) • fderiv ℝ (ι ∘ φ) u v) :
    ∃ x₀ : Euc[n + 1], ∀ p : M, ι p = x₀ + ((n : ℝ) / c) • N p := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let centerMap : M → Euc[n + 1] := fun p ↦ ι p - ((n : ℝ) / c) • N p
  have hlc : IsLocallyConstant centerMap := (IsLocallyConstant.iff_exists_open centerMap).mpr
    fun p ↦ by
      rcases himm.2.2.2 p with ⟨U, V, φ, ψ, hpV, hchart⟩
      have hu : ψ p ∈ U := hchart.2.2.2.1 hpV
      rcases Metric.isOpen_iff.mp hchart.1 (ψ p) hu with ⟨ε, hε, hball⟩
      let B : Set Euc[n] := Metric.ball (ψ p) ε
      have hdiff_on : DifferentiableOn ℝ (centerMap ∘ φ) B := fun u huB ↦ by
        have huU : u ∈ U := hball huB
        have hf_d : DifferentiableAt ℝ (ι ∘ φ) u :=
          (hchart.2.2.2.2.2.2.2.2.1.contDiffAt (hchart.1.mem_nhds huU)).differentiableAt
            (by norm_num)
        have hN_d : DifferentiableAt ℝ (N ∘ φ) u :=
          (hchart.2.2.2.2.2.2.2.2.2.1.contDiffAt (hchart.1.mem_nhds huU)).differentiableAt
            one_ne_zero
        exact (hf_d.sub (hN_d.const_smul ((n : ℝ) / c))).differentiableWithinAt
      have hfderiv_zero : ∀ u ∈ B, fderivWithin ℝ (centerMap ∘ φ) B u = 0 := fun u huB ↦ by
        have huU : u ∈ U := hball huB
        have hf_d : DifferentiableAt ℝ (ι ∘ φ) u :=
          (hchart.2.2.2.2.2.2.2.2.1.contDiffAt (hchart.1.mem_nhds huU)).differentiableAt
            (by norm_num)
        have hN_d : DifferentiableAt ℝ (N ∘ φ) u :=
          (hchart.2.2.2.2.2.2.2.2.2.1.contDiffAt (hchart.1.mem_nhds huU)).differentiableAt
            one_ne_zero
        have hfd : HasFDerivAt (centerMap ∘ φ)
            (fderiv ℝ (ι ∘ φ) u - ((n : ℝ) / c) • fderiv ℝ (N ∘ φ) u) u :=
          hf_d.hasFDerivAt.sub (hN_d.hasFDerivAt.const_smul ((n : ℝ) / c))
        rw [fderivWithin_of_isOpen Metric.isOpen_ball huB, hfd.fderiv]
        ext v i
        simp only [sub_apply, smul_apply, zero_apply, humb U V φ ψ hchart u huU v, smul_smul]
        have hmul : (n : ℝ) / c * (c / (n : ℝ)) = 1 := by field_simp [hc, hn_ne]
        rw [hmul, one_smul, sub_self]
      refine ⟨V ∩ ψ ⁻¹' B, isOpen_chart_inter_preimage hchart Metric.isOpen_ball,
        ⟨hpV, Metric.mem_ball_self hε⟩, fun q ⟨hqV, hqB⟩ ↦ ?_⟩
      have heq := (convex_ball (ψ p) ε).is_const_of_fderivWithin_eq_zero hdiff_on hfderiv_zero
        hqB (Metric.mem_ball_self hε)
      simpa only [Function.comp_apply, hchart.2.2.2.2.2.1 hqV, hchart.2.2.2.2.2.1 hpV] using heq
  let p₀ : M := Classical.arbitrary M
  refine ⟨centerMap p₀, fun p ↦ ?_⟩
  have hconst_p : centerMap p = centerMap p₀ := IsLocallyConstant.iff_is_const.mp hlc p p₀
  dsimp [centerMap] at hconst_p ⊢
  rw [← hconst_p, sub_add_cancel]

private lemma clm_finset_sum_apply_uc {n : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Fin n → E →L[ℝ] F) (x : E) :
    (∑ i : Fin n, f i) x = ∑ i : Fin n, f i x := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_smul_single_apply_uc {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, c i • (e[i] : Euc[n])) j = c j := by
  simp [Pi.single_apply]

/-- If a compact connected Hausdorff `C^2` oriented immersion satisfies `ι p = x₀ + r • (s_c • N p)`
with `r > 0` and `s_c ∈ {1, -1}`, then the signed unit Gauss map `q(p) = s_c • N p : M → S^n` is a
surjective covering map, `Set.range ι = sphere x₀ r`, and `Function.Injective ι ↔ Injective q`. -/
theorem isCoveringMap_signedGauss_of_sphere_eq {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {ι N : M → Euc[n + 1]} (himm : IsC2OrientedImmersion n ι N)
    {x₀ : Euc[n + 1]} {r s_c : ℝ} (hr : 0 < r) (hsc : s_c = 1 ∨ s_c = -1)
    (hι_eq : ∀ p : M, ι p = x₀ + r • (s_c • N p)) :
    let q : M → sphere (0 : Euc[n + 1]) 1 := fun p ↦
      ⟨s_c • N p, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, himm.2.2.1 p, mul_one]
        rcases hsc with rfl | rfl <;> simp⟩
    IsCoveringMap q ∧ Set.range q = Set.univ ∧ Set.range ι = sphere x₀ r ∧
      (Function.Injective ι ↔ Function.Injective q) := by
  have hsc_abs : |s_c| = 1 := by rcases hsc with rfl | rfl <;> simp
  let q : M → sphere (0 : Euc[n + 1]) 1 := fun p ↦
    ⟨s_c • N p, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, hsc_abs, one_mul, himm.2.2.1 p]⟩
  have hq_cont : Continuous q :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr
      (by dsimp [Function.comp_def, q]; exact himm.2.1.const_smul s_c)
  have hq_loc : IsLocalHomeomorph q := IsLocalHomeomorph.mk q fun p₀ ↦ by
    rcases himm.2.2.2 p₀ with ⟨U, V, φ, ψ, hp₀V, hchart⟩
    let u₀ : Euc[n] := ψ p₀
    have hu₀ : u₀ ∈ U := hchart.2.2.2.1 hp₀V
    have hφu₀ : φ u₀ = p₀ := hchart.2.2.2.2.2.1 hp₀V
    have hinj : Function.Injective (fderiv ℝ (ι ∘ φ) u₀) := hchart.2.2.2.2.2.2.2.2.2.2.1 u₀ hu₀
    let P : Euc[n + 1] →L[ℝ] Euc[n] :=
      ∑ i : Fin n, (innerSL ℝ (chartDualFrame (ι ∘ φ) u₀ i)).smulRight e[i]
    have hP_apply : ∀ (y : Euc[n + 1]) (j : Fin n),
        P y j = inner ℝ (chartDualFrame (ι ∘ φ) u₀ j) y := fun y j ↦ by
      have hPy : P y = ∑ i : Fin n, inner ℝ (chartDualFrame (ι ∘ φ) u₀ i) y • e[i] := by
        dsimp [P]; rw [clm_finset_sum_apply_uc]; rfl
      change (P y) j = _
      rw [hPy, sum_smul_single_apply_uc]
    have hPL : P.comp (fderiv ℝ (ι ∘ φ) u₀) = ContinuousLinearMap.id ℝ Euc[n] := by
      ext v j
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hP_apply]
      conv_lhs => rw [euc_eq_sum_single v, map_sum, inner_sum]
      simp_rw [map_smul, real_inner_smul_right, inner_chartDualFrame_fderiv hinj, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    let g : Euc[n] → Euc[n] := P ∘ (ι ∘ φ)
    have hg_cd : ContDiffAt ℝ 2 g u₀ :=
      P.contDiff.contDiffAt.comp u₀ (hchart.2.2.2.2.2.2.2.2.1.contDiffAt (hchart.1.mem_nhds hu₀))
    have hf_diff : DifferentiableAt ℝ (ι ∘ φ) u₀ :=
      (hchart.2.2.2.2.2.2.2.2.1.contDiffAt (hchart.1.mem_nhds hu₀)).differentiableAt (by norm_num)
    have hg_fd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ Euc[n] : Euc[n] →L[ℝ] Euc[n]) u₀ :=
      (P.hasFDerivAt.comp u₀ hf_diff.hasFDerivAt).congr_fderiv hPL
    let eloc := hg_cd.toOpenPartialHomeomorph g hg_fd (by norm_num)
    have hu₀_src : u₀ ∈ eloc.source := hg_cd.mem_toOpenPartialHomeomorph_source hg_fd (by norm_num)
    let v₀ : Euc[n + 1] := (q p₀).1
    let Hpos : Set (sphere (0 : Euc[n + 1]) 1) := {z | 0 < inner ℝ z.1 v₀}
    have hHpos_open : IsOpen Hpos :=
      isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
    have hqp₀_Hpos : q p₀ ∈ Hpos := by
      change 0 < inner ℝ v₀ v₀
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (q p₀).2, one_pow]
      exact zero_lt_one
    let affProj : sphere (0 : Euc[n + 1]) 1 → Euc[n] := fun z ↦ P (x₀ + r • z.1)
    have haff_cont : Continuous affProj :=
      P.continuous.comp (continuous_const.add (continuous_subtype_val.const_smul r))
    have haff_comp : ∀ u : Euc[n], affProj (q (φ u)) = eloc u := fun u ↦ by
      change P (x₀ + r • (q (φ u)).1) = P (ι (φ u))
      rw [← hι_eq (φ u)]
    have hinj_Hpos : ∀ z₁ ∈ Hpos, ∀ z₂ ∈ Hpos, affProj z₁ = affProj z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hPz : P z₁.1 = P z₂.1 := by
        have hlin : P x₀ + r • P z₁.1 = P x₀ + r • P z₂.1 := by
          simpa only [affProj, map_add, map_smul] using hEq
        exact smul_right_inj hr.ne' |>.mp (add_left_cancel hlin)
      let tanPart : Euc[n + 1] → Euc[n + 1] := fun y ↦
        ∑ i : Fin n, (P y i) • fderiv ℝ (ι ∘ φ) u₀ e[i]
      have htan_eq : tanPart z₁.1 = tanPart z₂.1 := by dsimp [tanPart]; rw [hPz]
      have hdecomp : ∀ y : Euc[n + 1], y = tanPart y + inner ℝ y (N p₀) • N p₀ := fun y ↦ by
        have hd := (eq_sum_chartDualFrame_and_normal himm.2.2.1 hchart hu₀ y).1
        rw [hφu₀] at hd
        refine hd.trans ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm, ← hP_apply y i]
      have horth_tan : ∀ y : Euc[n + 1], inner ℝ (tanPart y) (N p₀) = 0 := fun y ↦ by
        dsimp [tanPart]
        rw [sum_inner]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [real_inner_smul_left, real_inner_comm, ← hφu₀,
          hchart.2.2.2.2.2.2.2.2.2.2.2 u₀ hu₀ e[i], mul_zero]
      have hnorm_sq : ∀ z : sphere (0 : Euc[n + 1]) 1,
          ‖tanPart z.1‖ ^ 2 + inner ℝ z.1 (N p₀) ^ 2 = 1 := fun z ↦ by
        have hz1 : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
        conv_rhs => rw [← hz1, hdecomp z.1]
        rw [norm_add_sq_real, real_inner_smul_right, horth_tan z.1, mul_zero, mul_zero, add_zero,
          norm_smul, Real.norm_eq_abs, himm.2.2.1 p₀, mul_one, sq_abs]
      have hsq_eq : inner ℝ z₁.1 (N p₀) ^ 2 = inner ℝ z₂.1 (N p₀) ^ 2 := by
        linarith [hnorm_sq z₁, hnorm_sq z₂, congrArg (fun w ↦ ‖w‖ ^ 2) htan_eq]
      have hpos₁ : 0 < s_c * inner ℝ z₁.1 (N p₀) := by
        simpa [Hpos, v₀, q, real_inner_smul_right] using hz₁
      have hpos₂ : 0 < s_c * inner ℝ z₂.1 (N p₀) := by
        simpa [Hpos, v₀, q, real_inner_smul_right] using hz₂
      have hsc_sq : (s_c * inner ℝ z₁.1 (N p₀)) ^ 2 = (s_c * inner ℝ z₂.1 (N p₀)) ^ 2 := by
        linear_combination s_c ^ 2 * hsq_eq
      have hsc_inn : s_c * inner ℝ z₁.1 (N p₀) = s_c * inner ℝ z₂.1 (N p₀) := by
        nlinarith [hpos₁, hpos₂, hsc_sq]
      have hsc_ne : s_c ≠ 0 := by rcases hsc with rfl | rfl <;> norm_num
      have hinn_eq : inner ℝ z₁.1 (N p₀) = inner ℝ z₂.1 (N p₀) := mul_left_cancel₀ hsc_ne hsc_inn
      apply Subtype.ext
      rw [hdecomp z₁.1, hdecomp z₂.1, htan_eq, hinn_eq]
    let U₀ : Set Euc[n] := (U ∩ eloc.source) ∩ (q ∘ φ) ⁻¹' Hpos
    have hU₀_open : IsOpen U₀ := by
      refine isOpen_iff_mem_nhds.mpr fun u ⟨⟨huU, huel⟩, huH⟩ ↦ ?_
      have hφ_at : ContinuousAt φ u :=
        (hchart.2.2.2.2.2.2.1 u huU).continuousAt (hchart.1.mem_nhds huU)
      exact Filter.inter_mem
        (Filter.inter_mem (hchart.1.mem_nhds huU) (eloc.open_source.mem_nhds huel))
        ((hq_cont.continuousAt.comp hφ_at).preimage_mem_nhds (hHpos_open.mem_nhds huH))
    have hu₀_U₀ : u₀ ∈ U₀ := ⟨⟨hu₀, hu₀_src⟩, by simpa [Function.comp_apply, hφu₀] using hqp₀_Hpos⟩
    let S_M : Set M := V ∩ ψ ⁻¹' U₀
    have hSM_open : IsOpen S_M := isOpen_chart_inter_preimage hchart hU₀_open
    have hp₀_SM : p₀ ∈ S_M := ⟨hp₀V, hu₀_U₀⟩
    let W₀ : Set Euc[n] := eloc '' U₀
    have hU₀_sub_src : U₀ ⊆ eloc.source := fun _ hu ↦ hu.1.2
    have hW₀_open : IsOpen W₀ := eloc.isOpen_image_of_subset_source hU₀_open hU₀_sub_src
    let T_S : Set (sphere (0 : Euc[n + 1]) 1) := Hpos ∩ affProj ⁻¹' W₀
    have hTS_open : IsOpen T_S := hHpos_open.inter (hW₀_open.preimage haff_cont)
    let inv_q : sphere (0 : Euc[n + 1]) 1 → M := fun z ↦ φ (eloc.symm (affProj z))
    have hsymm_maps : MapsTo eloc.symm W₀ U₀ := by
      rintro _ ⟨u, hu, rfl⟩
      rwa [eloc.left_inv (hU₀_sub_src hu)]
    have hmaps_to : MapsTo q S_M T_S := fun p ⟨hpV, hpU₀⟩ ↦ by
      have hφψ : φ (ψ p) = p := hchart.2.2.2.2.2.1 hpV
      refine ⟨by simpa [Function.comp_apply, hφψ] using hpU₀.2, ?_⟩
      change affProj (q p) ∈ eloc '' U₀
      rw [← hφψ, haff_comp (ψ p)]
      exact ⟨ψ p, hpU₀, rfl⟩
    have hmaps_inv : MapsTo inv_q T_S S_M := fun z ⟨_, hzW₀⟩ ↦ by
      have hu : eloc.symm (affProj z) ∈ U₀ := hsymm_maps hzW₀
      refine ⟨hchart.2.2.1 hu.1.1, ?_⟩
      change ψ (φ (eloc.symm (affProj z))) ∈ U₀
      rwa [hchart.2.2.2.2.1 hu.1.1]
    have hleft_inv : LeftInvOn inv_q q S_M := fun p ⟨hpV, hpU₀⟩ ↦ by
      dsimp [inv_q]
      have hφψ : φ (ψ p) = p := hchart.2.2.2.2.2.1 hpV
      rw [← hφψ, haff_comp (ψ p), eloc.left_inv hpU₀.1.2, hφψ]
    have hright_inv : RightInvOn inv_q q T_S := fun z ⟨hzH, hzW₀⟩ ↦ by
      rcases hzW₀ with ⟨u, huU₀, hu_eq⟩
      have hsymm_u : eloc.symm (affProj z) = u := by
        rw [← hu_eq, eloc.left_inv huU₀.1.2]
      have hinv_eq : inv_q z = φ u := by dsimp [inv_q]; rw [hsymm_u]
      rw [hinv_eq]
      exact hinj_Hpos (q (φ u)) huU₀.2 z hzH ((haff_comp u).trans hu_eq)
    have hinv_cont : ContinuousOn inv_q T_S := by
      have hW₀_sub_tgt : W₀ ⊆ eloc.target := fun _ ⟨u, hu, heq⟩ ↦
        heq ▸ eloc.map_source (hU₀_sub_src hu)
      have hsymm_cont : ContinuousOn eloc.symm W₀ := eloc.continuousOn_invFun.mono hW₀_sub_tgt
      exact hchart.2.2.2.2.2.2.1.comp
        (hsymm_cont.comp haff_cont.continuousOn fun _ hz ↦ hz.2)
        fun _ hz ↦ (hsymm_maps hz.2).1.1
    refine ⟨{
      toFun := q
      invFun := inv_q
      source := S_M
      target := T_S
      map_source' := hmaps_to
      map_target' := hmaps_inv
      left_inv' := hleft_inv
      right_inv' := hright_inv
      open_source := hSM_open
      open_target := hTS_open
      continuousOn_toFun := hq_cont.continuousOn
      continuousOn_invFun := hinv_cont }, hp₀_SM, fun _ _ ↦ rfl⟩
  have hcov : IsCoveringMap q := isLocalHomeomorph_iff_isCoveringMap.mp hq_loc
  have _ : ConnectedSpace (sphere (0 : Euc[n + 1]) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega : 1 < n + 1)
  have hrange_q : Set.range q = Set.univ :=
    IsClopen.eq_univ ⟨(isCompact_range hq_cont).isClosed, hq_loc.isOpenMap.isOpen_range⟩
      (Set.range_nonempty q)
  have hrange_ι : Set.range ι = sphere x₀ r := by
    ext y
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hp, hι_eq p, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp (q p).2, mul_one]
    · have hy_norm : ‖r⁻¹ • (y - x₀)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
          mem_sphere_iff_norm.mp hy, inv_mul_cancel₀ hr.ne']
      let z : sphere (0 : Euc[n + 1]) 1 := ⟨r⁻¹ • (y - x₀), mem_sphere_zero_iff_norm.mpr hy_norm⟩
      have hz_mem : z ∈ Set.range q := hrange_q ▸ Set.mem_univ z
      rcases hz_mem with ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rw [hι_eq p, show s_c • N p = (q p).1 from rfl, hp]
      dsimp [z]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hinj_iff : Function.Injective ι ↔ Function.Injective q := by
    refine ⟨fun hinj p₁ p₂ hqp ↦ hinj ?_, fun hinj p₁ p₂ hιp ↦ hinj ?_⟩
    · rw [hι_eq p₁, hι_eq p₂, show s_c • N p₁ = (q p₁).1 from rfl,
        show s_c • N p₂ = (q p₂).1 from rfl, hqp]
    · apply Subtype.ext
      have h1 : x₀ + r • (q p₁).1 = x₀ + r • (q p₂).1 := by
        simpa only [hι_eq] using hιp
      exact (smul_right_inj hr.ne').mp (add_left_cancel h1)
  exact ⟨hcov, hrange_q, hrange_ι, hinj_iff⟩

/-! ### Section 2: One-Dimensional Circular Covering Classification and Stability -/

private lemma ucNorm_sq_euc2 (x : Euc[2]) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma ucInner_euc2 (x y : Euc[2]) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private noncomputable def ucAngleCurve (θ : ℝ) : Euc[2] :=
  Real.cos θ • e[0] + Real.sin θ • e[1]

private lemma ucAngleCurve_zero (θ : ℝ) : ucAngleCurve θ 0 = Real.cos θ := by simp [ucAngleCurve]
private lemma ucAngleCurve_one (θ : ℝ) : ucAngleCurve θ 1 = Real.sin θ := by simp [ucAngleCurve]

private lemma norm_ucAngleCurve (θ : ℝ) : ‖ucAngleCurve θ‖ = 1 := by
  have hsq : ‖ucAngleCurve θ‖ ^ 2 = 1 := by
    rw [ucNorm_sq_euc2, ucAngleCurve_zero, ucAngleCurve_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (ucAngleCurve θ)]

private noncomputable def ucAngleToSphere (θ : ℝ) : sphere (0 : Euc[2]) 1 :=
  ⟨ucAngleCurve θ, mem_sphere_zero_iff_norm.mpr (norm_ucAngleCurve θ)⟩

private lemma continuous_ucAngleCurve : Continuous ucAngleCurve :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma continuous_ucAngleToSphere : Continuous ucAngleToSphere :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_ucAngleCurve

private def ucNegSphere (p : sphere (0 : Euc[2]) 1) : sphere (0 : Euc[2]) 1 :=
  ⟨-p.1, by rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp p.2]⟩

private lemma continuous_ucNegSphere : Continuous ucNegSphere :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr continuous_subtype_val.neg

private lemma ucNegSphere_ucNegSphere (p : sphere (0 : Euc[2]) 1) :
    ucNegSphere (ucNegSphere p) = p := by
  ext i; simp [ucNegSphere]

private lemma ucAngleToSphere_add_pi (θ : ℝ) :
    ucAngleToSphere (θ + Real.pi) = ucNegSphere (ucAngleToSphere θ) := by
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [ucAngleToSphere, ucNegSphere, ucAngleCurve, Real.cos_add_pi, Real.sin_add_pi]

private lemma ucAngleToSphere_add_int_two_pi (θ : ℝ) (z : ℤ) :
    ucAngleToSphere (θ + 2 * Real.pi * (z : ℝ)) = ucAngleToSphere θ := by
  apply Subtype.ext; ext i; fin_cases i
  · simp [ucAngleToSphere, ucAngleCurve,
      show θ + 2 * Real.pi * (z : ℝ) = θ + (z : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  · simp [ucAngleToSphere, ucAngleCurve,
      show θ + 2 * Real.pi * (z : ℝ) = θ + (z : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]

private lemma ucAngleToSphere_eq_iff (θ₁ θ₂ : ℝ) :
    ucAngleToSphere θ₁ = ucAngleToSphere θ₂ ↔ ∃ z : ℤ, θ₁ - θ₂ = 2 * Real.pi * (z : ℝ) := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hc : Real.cos θ₁ = Real.cos θ₂ := by
      have h0 := congrArg (fun p : sphere (0 : Euc[2]) 1 ↦ p.1 0) h
      simpa [ucAngleToSphere, ucAngleCurve] using h0
    have hs : Real.sin θ₁ = Real.sin θ₂ := by
      have h1 := congrArg (fun p : sphere (0 : Euc[2]) 1 ↦ p.1 1) h
      simpa [ucAngleToSphere, ucAngleCurve] using h1
    have hcos_sub : Real.cos (θ₁ - θ₂) = 1 := by
      rw [Real.cos_sub, hc, hs]
      linear_combination Real.cos_sq_add_sin_sq θ₂
    rcases (Real.cos_eq_one_iff (θ₁ - θ₂)).mp hcos_sub with ⟨z, hz⟩
    exact ⟨z, by linarith⟩
  · rw [show θ₁ = θ₂ + 2 * Real.pi * (z : ℝ) by linarith, ucAngleToSphere_add_int_two_pi]

private def ucEuc2ToComplex (x : Euc[2]) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

private lemma continuous_ucEuc2ToComplex : Continuous ucEuc2ToComplex :=
  (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)).mul continuous_const)

private lemma ucEuc2ToComplex_re (x : Euc[2]) : (ucEuc2ToComplex x).re = x 0 := by
  simp [ucEuc2ToComplex]
private lemma ucEuc2ToComplex_im (x : Euc[2]) : (ucEuc2ToComplex x).im = x 1 := by
  simp [ucEuc2ToComplex]

private lemma norm_ucEuc2ToComplex_sphere (p : sphere (0 : Euc[2]) 1) :
    ‖ucEuc2ToComplex p.1‖ = 1 := by
  have hp : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
    rw [← ucNorm_sq_euc2, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [Complex.norm_def, Complex.normSq_apply, ucEuc2ToComplex_re, ucEuc2ToComplex_im,
    show p.1 0 * p.1 0 + p.1 1 * p.1 1 = 1 by linear_combination hp, Real.sqrt_one]

private lemma ucAngleToSphere_arg (p : sphere (0 : Euc[2]) 1) :
    ucAngleToSphere (Complex.arg (ucEuc2ToComplex p.1)) = p := by
  have hnorm := norm_ucEuc2ToComplex_sphere p
  apply Subtype.ext; ext i; fin_cases i
  · change ucAngleCurve (Complex.arg (ucEuc2ToComplex p.1)) 0 = p.1 0
    rw [ucAngleCurve_zero]
    have hc := Complex.norm_mul_cos_arg (ucEuc2ToComplex p.1)
    rwa [hnorm, one_mul, ucEuc2ToComplex_re] at hc
  · change ucAngleCurve (Complex.arg (ucEuc2ToComplex p.1)) 1 = p.1 1
    rw [ucAngleCurve_one]
    have hs := Complex.norm_mul_sin_arg (ucEuc2ToComplex p.1)
    rwa [hnorm, one_mul, ucEuc2ToComplex_im] at hs

private noncomputable def ucSphereWest : sphere (0 : Euc[2]) 1 :=
  ⟨-e[0], by rw [mem_sphere_zero_iff_norm, norm_neg]; simp [PiLp.norm_single]⟩

private lemma ucSphereWest_ne_neg : ucSphereWest ≠ ucNegSphere ucSphereWest := by
  intro heq
  have h0 := congrArg (fun p : sphere (0 : Euc[2]) 1 ↦ p.1 0) heq
  simp [ucSphereWest, ucNegSphere] at h0
  norm_num at h0

private def ucAngleChartDom : Set Euc[1] := {u : Euc[1] | u 0 ∈ Ioo (-Real.pi) Real.pi}
private noncomputable def ucAngleChartPhi1 (u : Euc[1]) : sphere (0 : Euc[2]) 1 :=
  ucAngleToSphere (u 0)
private noncomputable def ucAngleChartPsi1 (p : sphere (0 : Euc[2]) 1) : Euc[1] :=
  Complex.arg (ucEuc2ToComplex p.1) • e[(0 : Fin 1)]

private lemma ucAngleChartPsi1_zero (p : sphere (0 : Euc[2]) 1) :
    ucAngleChartPsi1 p 0 = Complex.arg (ucEuc2ToComplex p.1) := by simp [ucAngleChartPsi1]

private lemma mem_compl_ucSphereWest_iff_slitPlane (p : sphere (0 : Euc[2]) 1) :
    p ∈ ({ucSphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1)) ↔
      ucEuc2ToComplex p.1 ∈ Complex.slitPlane := by
  rw [mem_compl_singleton_iff, Complex.mem_slitPlane_iff, ucEuc2ToComplex_re, ucEuc2ToComplex_im]
  refine ⟨fun hne ↦ ?_, fun h heq ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hp : p.1 0 ^ 2 + p.1 1 ^ 2 = 1 := by
      rw [← ucNorm_sq_euc2, mem_sphere_zero_iff_norm.mp p.2, one_pow]
    have hx0 : p.1 0 = -1 := by nlinarith [hnot.1, hnot.2]
    apply hne
    apply Subtype.ext; ext i; fin_cases i
    · simp [ucSphereWest, hx0]
    · simp [ucSphereWest, hnot.2]
  · subst heq
    rcases h with h0 | h1
    · simp [ucSphereWest] at h0; linarith
    · simp [ucSphereWest] at h1

private lemma continuousOn_arg_compl_ucSphereWest :
    ContinuousOn (fun p : sphere (0 : Euc[2]) 1 ↦ Complex.arg (ucEuc2ToComplex p.1))
      ({ucSphereWest}ᶜ) :=
  Complex.continuousOn_arg.comp
    (continuous_ucEuc2ToComplex.comp continuous_subtype_val).continuousOn
    fun p hp ↦ (mem_compl_ucSphereWest_iff_slitPlane p).mp hp

private lemma arg_mem_Ioo_of_ne_ucSphereWest {p : sphere (0 : Euc[2]) 1} (hp : p ≠ ucSphereWest) :
    Complex.arg (ucEuc2ToComplex p.1) ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦ hp ?_⟩
  rw [← ucAngleToSphere_arg p, hpi]
  apply Subtype.ext; ext i; fin_cases i <;>
    simp [ucAngleToSphere, ucAngleCurve, ucSphereWest, Real.cos_pi, Real.sin_pi]

private lemma ucAngleToSphere_ne_ucSphereWest_of_mem_Ioo {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) : ucAngleToSphere θ ≠ ucSphereWest := fun heq ↦ by
  have hc : Real.cos θ = -1 := by
    have h0 := congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 0) heq
    simpa [ucAngleToSphere, ucAngleCurve, ucSphereWest] using h0
  have hs : Real.sin θ = 0 := by
    have h1 := congrArg (fun q : sphere (0 : Euc[2]) 1 ↦ q.1 1) heq
    simpa [ucAngleToSphere, ucAngleCurve, ucSphereWest] using h1
  have harg := Complex.arg_cos_add_sin_mul_I (θ := θ) ⟨hθ.1, hθ.2.le⟩
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, Complex.arg_neg_one] at harg
  exact hθ.2.ne harg.symm

private lemma arg_ucAngleToSphere_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    Complex.arg (ucEuc2ToComplex (ucAngleToSphere θ).1) = θ := by
  simp only [ucAngleToSphere, ucEuc2ToComplex, ucAngleCurve_zero, ucAngleCurve_one,
    Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩

private lemma exists_open_image_ucAngleToSphere_Ioo (θ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioo (0 : ℝ) δ, IsOpen (ucAngleToSphere '' Ioo (θ₀ - ε) (θ₀ + ε)) := by
  have hcase1 : ∀ α₀ : ℝ, ucAngleToSphere α₀ ≠ ucSphereWest →
      ∃ ε ∈ Ioo (0 : ℝ) δ, IsOpen (ucAngleToSphere '' Ioo (α₀ - ε) (α₀ + ε)) := by
    intro α₀ hne
    let β₀ : ℝ := Complex.arg (ucEuc2ToComplex (ucAngleToSphere α₀).1)
    have hβ₀ : β₀ ∈ Ioo (-Real.pi) Real.pi := arg_mem_Ioo_of_ne_ucSphereWest hne
    have heq_αβ : ucAngleToSphere α₀ = ucAngleToSphere β₀ := (ucAngleToSphere_arg _).symm
    rcases (ucAngleToSphere_eq_iff α₀ β₀).mp heq_αβ with ⟨z, hz⟩
    let ε : ℝ := min (δ / 2) (min ((β₀ - -Real.pi) / 2) ((Real.pi - β₀) / 2))
    have hε_pos : 0 < ε := lt_min (half_pos hδ)
      (lt_min (half_pos (sub_pos.mpr hβ₀.1)) (half_pos (sub_pos.mpr hβ₀.2)))
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hsub_Ioo : Ioo (β₀ - ε) (β₀ + ε) ⊆ Ioo (-Real.pi) Real.pi := fun t ht ↦
      ⟨by linarith [ht.1, min_le_right (δ / 2) (min ((β₀ - -Real.pi) / 2) ((Real.pi - β₀) / 2)),
          min_le_left ((β₀ - -Real.pi) / 2) ((Real.pi - β₀) / 2)],
       by linarith [ht.2, min_le_right (δ / 2) (min ((β₀ - -Real.pi) / 2) ((Real.pi - β₀) / 2)),
          min_le_right ((β₀ - -Real.pi) / 2) ((Real.pi - β₀) / 2)]⟩
    have himg_shift : ucAngleToSphere '' Ioo (α₀ - ε) (α₀ + ε) =
        ucAngleToSphere '' Ioo (β₀ - ε) (β₀ + ε) := by
      ext y; refine ⟨fun ⟨t, ht, hty⟩ ↦ ?_, fun ⟨t, ht, hty⟩ ↦ ?_⟩
      · refine ⟨t - 2 * Real.pi * (z : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [← hty, ← ucAngleToSphere_add_int_two_pi (t - 2 * Real.pi * (z : ℝ)) z, sub_add_cancel]
      · refine ⟨t + 2 * Real.pi * (z : ℝ), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [← hty, ucAngleToSphere_add_int_two_pi]
    have himg_eq : ucAngleToSphere '' Ioo (β₀ - ε) (β₀ + ε) =
        ({ucSphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1)) ∩
          (fun p : sphere (0 : Euc[2]) 1 ↦ Complex.arg (ucEuc2ToComplex p.1)) ⁻¹'
            Ioo (β₀ - ε) (β₀ + ε) := by
      ext p; refine ⟨fun ⟨t, ht, htp⟩ ↦ ?_, fun ⟨hpW, hpI⟩ ↦ ?_⟩
      · rw [← htp]
        refine ⟨ucAngleToSphere_ne_ucSphereWest_of_mem_Ioo (hsub_Ioo ht), ?_⟩
        change Complex.arg (ucEuc2ToComplex (ucAngleToSphere t).1) ∈ Ioo (β₀ - ε) (β₀ + ε)
        rw [arg_ucAngleToSphere_of_mem_Ioo (hsub_Ioo ht)]
        exact ht
      · exact ⟨Complex.arg (ucEuc2ToComplex p.1), hpI, ucAngleToSphere_arg p⟩
    refine ⟨ε, ⟨hε_pos, hε_lt_δ⟩, ?_⟩
    rw [himg_shift, himg_eq]
    exact isOpen_iff_mem_nhds.mpr fun p ⟨hpW, hpI⟩ ↦
      Filter.inter_mem (isClosed_singleton.isOpen_compl.mem_nhds hpW)
        (((continuousOn_arg_compl_ucSphereWest p hpW).continuousAt
          (isClosed_singleton.isOpen_compl.mem_nhds hpW)).preimage_mem_nhds
            (isOpen_Ioo.mem_nhds hpI))
  by_cases hW : ucAngleToSphere θ₀ ≠ ucSphereWest
  · exact hcase1 θ₀ hW
  · push Not at hW
    have hshift_ne : ucAngleToSphere (θ₀ + Real.pi) ≠ ucSphereWest := by
      rw [ucAngleToSphere_add_pi, hW]
      exact ucSphereWest_ne_neg.symm
    rcases hcase1 (θ₀ + Real.pi) hshift_ne with ⟨ε, hε, hopen⟩
    refine ⟨ε, hε, ?_⟩
    have hpre : ucAngleToSphere '' Ioo (θ₀ - ε) (θ₀ + ε) =
        ucNegSphere ⁻¹' (ucAngleToSphere '' Ioo ((θ₀ + Real.pi) - ε) ((θ₀ + Real.pi) + ε)) := by
      ext p; simp only [mem_image, mem_preimage]
      refine ⟨fun ⟨t, ht, htp⟩ ↦ ⟨t + Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩,
        fun ⟨t, ht, htp⟩ ↦ ⟨t - Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩⟩
      · rw [ucAngleToSphere_add_pi, htp]
      · have h1 := congrArg ucNegSphere htp
        rw [ucNegSphere_ucNegSphere] at h1
        have h2 : ucAngleToSphere t = ucNegSphere (ucAngleToSphere (t - Real.pi)) := by
          conv_lhs => rw [show t = (t - Real.pi) + Real.pi by ring, ucAngleToSphere_add_pi]
        rw [h2, ucNegSphere_ucNegSphere] at h1
        exact h1
    rw [hpre]
    exact hopen.preimage continuous_ucNegSphere

private lemma exists_periodic_lift_of_circle_covering {M : Type*} [TopologicalSpace M]
    [CompactSpace M] {q : M → sphere (0 : Euc[2]) 1}
    (hcov : IsCoveringMap q) (hrange : Set.range q = Set.univ) :
    ∃ (γ : C(ℝ, M)) (k : ℕ), 1 ≤ k ∧ (∀ θ : ℝ, q (γ θ) = ucAngleToSphere θ) ∧
      (∀ θ₁ θ₂ : ℝ, γ θ₁ = γ θ₂ ↔ ∃ z : ℤ, θ₁ - θ₂ = 2 * Real.pi * (k : ℝ) * (z : ℝ)) := by
  classical
  have _ : LocallyPathConnectedSpace ℝ :=
    LocallyPathConnectedSpace.of_bases (fun x ↦ Metric.nhds_basis_ball)
      fun x r hr ↦ (convex_ball x r).isPathConnected (nonempty_ball.mpr hr)
  have he₀_mem : ucAngleToSphere 0 ∈ Set.range q := hrange ▸ Set.mem_univ _
  rcases he₀_mem with ⟨e₀, he₀⟩
  let fAng : C(ℝ, sphere (0 : Euc[2]) 1) := ⟨ucAngleToSphere, continuous_ucAngleToSphere⟩
  rcases hcov.existsUnique_continuousMap_lifts fAng (0 : ℝ) e₀ he₀ with ⟨γ, ⟨hγ0, hqγ_comp⟩, -⟩
  have hqγ : ∀ θ : ℝ, q (γ θ) = ucAngleToSphere θ := fun θ ↦ congrFun hqγ_comp θ
  have hdeck_shift : ∀ θ₁ θ₂ : ℝ, γ θ₁ = γ θ₂ → ∀ θ : ℝ, γ (θ + (θ₁ - θ₂)) = γ θ := by
    intro θ₁ θ₂ hγ12
    have hq12 : ucAngleToSphere θ₁ = ucAngleToSphere θ₂ := by rw [← hqγ, ← hqγ, hγ12]
    rcases (ucAngleToSphere_eq_iff θ₁ θ₂).mp hq12 with ⟨z₀, hz₀⟩
    let gBase : C(ℝ, sphere (0 : Euc[2]) 1) :=
      ⟨fun t ↦ ucAngleToSphere (θ₂ + t),
        continuous_ucAngleToSphere.comp (continuous_const.add continuous_id)⟩
    rcases hcov.existsUnique_continuousMap_lifts gBase (0 : ℝ) (γ θ₂)
        (by simp [gBase, hqγ]) with ⟨G, -, hG_uniq⟩
    let F₁ : C(ℝ, M) := ⟨fun t ↦ γ (θ₁ + t), γ.continuous.comp (continuous_const.add continuous_id)⟩
    let F₂ : C(ℝ, M) := ⟨fun t ↦ γ (θ₂ + t), γ.continuous.comp (continuous_const.add continuous_id)⟩
    have hF₁ : F₁ = G := hG_uniq F₁ ⟨by simp [F₁, hγ12], funext fun t ↦ by
      change q (γ (θ₁ + t)) = ucAngleToSphere (θ₂ + t)
      rw [hqγ, show θ₁ + t = (θ₂ + t) + 2 * Real.pi * (z₀ : ℝ) by linarith,
        ucAngleToSphere_add_int_two_pi]⟩
    have hF₂ : F₂ = G := hG_uniq F₂ ⟨by simp [F₂], funext fun t ↦ hqγ (θ₂ + t)⟩
    have hF12 : F₁ = F₂ := hF₁.trans hF₂.symm
    intro θ
    have ht := congrArg (fun H : C(ℝ, M) ↦ H (θ - θ₂)) hF12
    simpa [F₁, F₂, show θ₁ + (θ - θ₂) = θ + (θ₁ - θ₂) by ring, add_sub_cancel] using ht
  have hF₀_fin : (q ⁻¹' {ucAngleToSphere 0}).Finite :=
    (isClosed_singleton.preimage hcov.continuous).isCompact.finite
      (.of_openPartialHomeomorph q subset_rfl fun e _ ↦
        let ⟨φ, h1, h2⟩ := hcov.isLocalHomeomorph e; ⟨φ, h1, h2.symm⟩)
  have _ : Finite (q ⁻¹' {ucAngleToSphere 0}) := hF₀_fin.to_subtype
  let seq : ℕ → q ⁻¹' {ucAngleToSphere 0} := fun m ↦
    ⟨γ (2 * Real.pi * (m : ℝ)), by
      rw [mem_preimage, mem_singleton_iff, hqγ,
        show 2 * Real.pi * (m : ℝ) = 0 + 2 * Real.pi * ((m : ℤ) : ℝ) by simp,
        ucAngleToSphere_add_int_two_pi]⟩
  rcases Finite.exists_ne_map_eq_of_infinite seq with ⟨m₁, m₂, hne, hseq_eq⟩
  have hex_pos : ∃ m : ℕ, 1 ≤ m ∧ ∀ θ : ℝ, γ (θ + 2 * Real.pi * (m : ℝ)) = γ θ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨m₂ - m₁, by omega, fun θ ↦ ?_⟩
      have hcast : ((m₂ - m₁ : ℕ) : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := Nat.cast_sub hlt.le
      have heq_γ : γ (2 * Real.pi * (m₂ : ℝ)) = γ (2 * Real.pi * (m₁ : ℝ)) :=
        (congrArg Subtype.val hseq_eq).symm
      simpa [hcast, mul_sub] using hdeck_shift _ _ heq_γ θ
    · refine ⟨m₁ - m₂, by omega, fun θ ↦ ?_⟩
      have hcast : ((m₁ - m₂ : ℕ) : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := Nat.cast_sub hgt.le
      have heq_γ : γ (2 * Real.pi * (m₁ : ℝ)) = γ (2 * Real.pi * (m₂ : ℝ)) :=
        congrArg Subtype.val hseq_eq
      simpa [hcast, mul_sub] using hdeck_shift _ _ heq_γ θ
  let k : ℕ := Nat.find hex_pos
  have hk_spec := Nat.find_spec hex_pos
  have hk_pos : 1 ≤ k := hk_spec.1
  have hk_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi * (k : ℝ)) = γ θ := hk_spec.2
  have hk_per_nat : ∀ (m : ℕ) (θ : ℝ), γ (θ + 2 * Real.pi * (k : ℝ) * (m : ℝ)) = γ θ := by
    intro m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hk_per, ih]
  have hk_per_int : ∀ (z : ℤ) (θ : ℝ), γ (θ + 2 * Real.pi * (k : ℝ) * (z : ℝ)) = γ θ := by
    intro z θ
    rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
    · simpa using hk_per_nat m θ
    · symm
      simpa [Int.cast_neg, mul_neg, ← sub_eq_add_neg] using
        hk_per_nat m (θ + 2 * Real.pi * (k : ℝ) * -(m : ℝ))
  refine ⟨γ, k, hk_pos, hqγ, fun θ₁ θ₂ ↦ ⟨fun hγ12 ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩⟩
  · have hq12 : ucAngleToSphere θ₁ = ucAngleToSphere θ₂ := by rw [← hqγ, ← hqγ, hγ12]
    rcases (ucAngleToSphere_eq_iff θ₁ θ₂).mp hq12 with ⟨m, hm⟩
    have hm_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi * (m : ℝ)) = γ θ := fun θ ↦ by
      simpa [hm] using hdeck_shift θ₁ θ₂ hγ12 θ
    have hk_int_pos : (0 : ℤ) < (k : ℤ) := by omega
    let r_int : ℤ := m % (k : ℤ)
    let q_int : ℤ := m / (k : ℤ)
    have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg m hk_int_pos.ne'
    have hr_lt : r_int < (k : ℤ) := Int.emod_lt_of_pos m hk_int_pos
    let r_nat : ℕ := r_int.toNat
    have hr_cast : (r_nat : ℤ) = r_int := Int.toNat_of_nonneg hr_nonneg
    have hr_lt_nat : r_nat < k := by omega
    have hm_div : m = (k : ℤ) * q_int + (r_nat : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv m (k : ℤ)
      dsimp [r_int, q_int] at hr_cast ⊢
      omega
    have hr_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi * (r_nat : ℝ)) = γ θ := fun θ ↦ by
      have h1 := hm_per (θ - 2 * Real.pi * (k : ℝ) * (q_int : ℝ))
      have h2 := hk_per_int (-q_int) θ
      rw [Int.cast_neg, mul_neg, ← sub_eq_add_neg] at h2
      have harg : (θ - 2 * Real.pi * (k : ℝ) * (q_int : ℝ)) + 2 * Real.pi * (m : ℝ) =
          θ + 2 * Real.pi * (r_nat : ℝ) := by
        have hmR : (m : ℝ) = (k : ℝ) * (q_int : ℝ) + (r_nat : ℝ) := by exact_mod_cast hm_div
        rw [hmR]; ring
      rw [harg] at h1
      exact h1.trans h2
    have hr_zero : r_nat = 0 := by
      by_contra hr_ne
      exact Nat.find_min hex_pos hr_lt_nat ⟨Nat.pos_of_ne_zero hr_ne, hr_per⟩
    refine ⟨q_int, ?_⟩
    rw [hm, show (m : ℝ) = (k : ℝ) * (q_int : ℝ) by
      have hmR : (m : ℝ) = (k : ℝ) * (q_int : ℝ) + (r_nat : ℝ) := by exact_mod_cast hm_div
      simp [hmR, hr_zero]]
    ring
  · rw [show θ₁ = θ₂ + 2 * Real.pi * (k : ℝ) * (z : ℝ) by linarith, hk_per_int]

private lemma homeomorph_circle_of_periodic_lift {M : Type*} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M]
    {q : M → sphere (0 : Euc[2]) 1} (hcov : IsCoveringMap q)
    {γ : C(ℝ, M)} {k : ℕ} (hk : 1 ≤ k)
    (hqγ : ∀ θ : ℝ, q (γ θ) = ucAngleToSphere θ)
    (hγ_eq : ∀ θ₁ θ₂ : ℝ, γ θ₁ = γ θ₂ ↔ ∃ z : ℤ, θ₁ - θ₂ = 2 * Real.pi * (k : ℝ) * (z : ℝ)) :
    ∃ Φ : sphere (0 : Euc[2]) 1 ≃ₜ M,
      (∀ α : ℝ, Φ (ucAngleToSphere α) = γ ((k : ℝ) * α)) ∧
      (∀ α : ℝ, q (Φ (ucAngleToSphere α)) = ucAngleToSphere ((k : ℝ) * α)) := by
  let Φ_raw : sphere (0 : Euc[2]) 1 → M :=
    fun p ↦ γ ((k : ℝ) * Complex.arg (ucEuc2ToComplex p.1))
  have hΦ_ang : ∀ α : ℝ, Φ_raw (ucAngleToSphere α) = γ ((k : ℝ) * α) := fun α ↦ by
    dsimp [Φ_raw]
    let β : ℝ := Complex.arg (ucEuc2ToComplex (ucAngleToSphere α).1)
    have hβα : ucAngleToSphere β = ucAngleToSphere α := ucAngleToSphere_arg (ucAngleToSphere α)
    rcases (ucAngleToSphere_eq_iff β α).mp hβα with ⟨z, hz⟩
    exact (hγ_eq ((k : ℝ) * β) ((k : ℝ) * α)).mpr ⟨z, by linear_combination (k : ℝ) * hz⟩
  have hΦ_shift : ∀ p : sphere (0 : Euc[2]) 1,
      Φ_raw p = γ ((k : ℝ) * (Complex.arg (ucEuc2ToComplex (ucNegSphere p).1) + Real.pi)) := by
    intro p
    let β : ℝ := Complex.arg (ucEuc2ToComplex (ucNegSphere p).1)
    have hp_eq : p = ucAngleToSphere (β + Real.pi) := by
      rw [ucAngleToSphere_add_pi, ucAngleToSphere_arg (ucNegSphere p), ucNegSphere_ucNegSphere]
    conv_lhs => rw [hp_eq, hΦ_ang (β + Real.pi)]
  have hΦ_cont : Continuous Φ_raw := by
    have hcont1 : ContinuousOn Φ_raw ({ucSphereWest}ᶜ) :=
      γ.continuous.comp_continuousOn (continuousOn_const.mul continuousOn_arg_compl_ucSphereWest)
    have hcont2 : ContinuousOn Φ_raw ({ucNegSphere ucSphereWest}ᶜ) := by
      have harg_neg : ContinuousOn
          (fun p : sphere (0 : Euc[2]) 1 ↦ Complex.arg (ucEuc2ToComplex (ucNegSphere p).1))
          ({ucNegSphere ucSphereWest}ᶜ) :=
        continuousOn_arg_compl_ucSphereWest.comp continuous_ucNegSphere.continuousOn
          fun p hp heq ↦ hp (by
            rw [mem_singleton_iff] at heq ⊢
            rw [← ucNegSphere_ucNegSphere p, heq])
      exact (γ.continuous.comp_continuousOn
        (continuousOn_const.mul (harg_neg.add continuousOn_const))).congr
          fun p _ ↦ hΦ_shift p
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    by_cases hp : p ∈ ({ucSphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1))
    · exact (hcont1 p hp).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hp)
    · have hp_eq : p = ucSphereWest := by simpa using hp
      have hp2 : p ∈ ({ucNegSphere ucSphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1)) := by
        rw [hp_eq, mem_compl_singleton_iff]; exact ucSphereWest_ne_neg
      exact (hcont2 p hp2).continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hp2)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hΦ_inj : Function.Injective Φ_raw := fun p₁ p₂ heq ↦ by
    let α₁ : ℝ := Complex.arg (ucEuc2ToComplex p₁.1)
    let α₂ : ℝ := Complex.arg (ucEuc2ToComplex p₂.1)
    rcases (hγ_eq ((k : ℝ) * α₁) ((k : ℝ) * α₂)).mp heq with ⟨z, hz⟩
    have hα : α₁ - α₂ = 2 * Real.pi * (z : ℝ) :=
      mul_left_cancel₀ hk_ne (by linear_combination hz)
    rw [← ucAngleToSphere_arg p₁, ← ucAngleToSphere_arg p₂]
    exact (ucAngleToSphere_eq_iff α₁ α₂).mpr ⟨z, hα⟩
  have hrange_open : IsOpen (Set.range Φ_raw) := isOpen_iff_mem_nhds.mpr fun p ⟨p₀, hp₀⟩ ↦ by
    let θ₀ : ℝ := (k : ℝ) * Complex.arg (ucEuc2ToComplex p₀.1)
    have hγθ₀ : γ θ₀ = p := hp₀
    rcases hcov.isLocalHomeomorph p with ⟨eloc, hp_src, heloc_q⟩
    have hpre_open : IsOpen (γ ⁻¹' eloc.source) := eloc.open_source.preimage γ.continuous
    rcases Metric.isOpen_iff.mp hpre_open θ₀ (by simpa [hγθ₀] using hp_src) with ⟨δ, hδ, hball⟩
    rcases exists_open_image_ucAngleToSphere_Ioo θ₀ hδ with ⟨ε, ⟨hε_pos, hε_lt⟩, hW_open⟩
    let W_S : Set (sphere (0 : Euc[2]) 1) := ucAngleToSphere '' Ioo (θ₀ - ε) (θ₀ + ε)
    let O_M : Set M := eloc.source ∩ q ⁻¹' W_S
    have hOM_open : IsOpen O_M := eloc.open_source.inter (hW_open.preimage hcov.continuous)
    have hp_OM : p ∈ O_M := ⟨hp_src, ⟨θ₀, ⟨by linarith, by linarith⟩, by rw [← hqγ, hγθ₀]⟩⟩
    refine Filter.mem_of_superset (hOM_open.mem_nhds hp_OM) fun p' ⟨hp'_src, θ, hθI, hθ_eq⟩ ↦ ?_
    have hθ_ball : θ ∈ Metric.ball θ₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hθI.1], by linarith [hθI.2]⟩
    have hγθ_src : γ θ ∈ eloc.source := hball hθ_ball
    have hp'_eq_γ : p' = γ θ := eloc.injOn hp'_src hγθ_src (by
      rw [← heloc_q, ← hθ_eq, hqγ])
    refine ⟨ucAngleToSphere (θ / (k : ℝ)), ?_⟩
    rw [hΦ_ang, mul_div_cancel₀ _ hk_ne, hp'_eq_γ]
  have _ : CompactSpace (sphere (0 : Euc[2]) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hrange_univ : Set.range Φ_raw = Set.univ :=
    IsClopen.eq_univ ⟨(isCompact_range hΦ_cont).isClosed, hrange_open⟩
      ⟨Φ_raw ucSphereWest, ucSphereWest, rfl⟩
  let Φ_eqv : sphere (0 : Euc[2]) 1 ≃ M :=
    Equiv.ofBijective Φ_raw ⟨hΦ_inj, Set.range_eq_univ.mp hrange_univ⟩
  let Φ : sphere (0 : Euc[2]) 1 ≃ₜ M :=
    Φ_eqv.toHomeomorphOfContinuousClosed hΦ_cont hΦ_cont.isClosedMap
  have hΦ_coe : (Φ : sphere (0 : Euc[2]) 1 → M) = Φ_raw := rfl
  refine ⟨Φ, fun α ↦ by rw [hΦ_coe, hΦ_ang], fun α ↦ by rw [hΦ_coe, hΦ_ang, hqγ]⟩

private lemma isC2ImmersionChart_pulled_circle {M : Type*} [TopologicalSpace M] [T2Space M]
    {ι N : M → Euc[2]} {x₀ : Euc[2]} {r s_c : ℝ} {k : ℕ}
    (hr : 0 < r) (hk : 1 ≤ k) (hsc : s_c = 1 ∨ s_c = -1)
    (Φ : sphere (0 : Euc[2]) 1 ≃ₜ M)
    (hιΦ : ∀ α : ℝ, ι (Φ (ucAngleToSphere α)) = x₀ + r • ucAngleCurve ((k : ℝ) * α))
    (hNΦ : ∀ α : ℝ, N (Φ (ucAngleToSphere α)) = s_c • ucAngleCurve ((k : ℝ) * α)) :
    let φ₁ : Euc[1] → M := Φ ∘ ucAngleChartPhi1
    let ψ₁ : M → Euc[1] := ucAngleChartPsi1 ∘ Φ.symm
    let φ₂ : Euc[1] → M := Φ ∘ ucNegSphere ∘ ucAngleChartPhi1
    let ψ₂ : M → Euc[1] := ucAngleChartPsi1 ∘ ucNegSphere ∘ Φ.symm
    IsC2ImmersionChart 1 ι N ucAngleChartDom ({Φ ucSphereWest}ᶜ) φ₁ ψ₁ ∧
      IsC2ImmersionChart 1 ι N ucAngleChartDom ({Φ (ucNegSphere ucSphereWest)}ᶜ) φ₂ ψ₂ ∧
      (∀ u : Euc[1], chartAreaDensity (ι ∘ φ₁) u = r * (k : ℝ)) ∧
      (∀ u : Euc[1], chartAreaDensity (ι ∘ φ₂) u = r * (k : ℝ)) ∧
      (∀ u : Euc[1], (chartGramMatrix (ι ∘ φ₁) u)⁻¹ 0 0 = ((r * (k : ℝ)) ^ 2)⁻¹) := by
  let _ := hsc
  let π₀ : Euc[1] →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hrk_pos : 0 < r * (k : ℝ) := mul_pos hr (by exact_mod_cast hk)
  have hU_open : IsOpen ucAngleChartDom := isOpen_Ioo.preimage π₀.continuous
  have hcurv_shift : ∀ θ_sh : ℝ,
      let f_sh : Euc[1] → Euc[2] := fun u ↦ x₀ + r • ucAngleCurve ((k : ℝ) * (u 0 + θ_sh))
      let ν_sh : Euc[1] → Euc[2] := fun u ↦ s_c • ucAngleCurve ((k : ℝ) * (u 0 + θ_sh))
      ContDiff ℝ 2 f_sh ∧ ContDiff ℝ 1 ν_sh ∧
        (∀ u : Euc[1], Function.Injective (fderiv ℝ f_sh u)) ∧
        (∀ u v, inner ℝ (ν_sh u) (fderiv ℝ f_sh u v) = 0) ∧
        (∀ u : Euc[1], chartGramMatrix f_sh u 0 0 = (r * (k : ℝ)) ^ 2) ∧
        (∀ u : Euc[1], chartAreaDensity f_sh u = r * (k : ℝ)) := fun θ_sh ↦ by
    let f_sh : Euc[1] → Euc[2] := fun u ↦ x₀ + r • ucAngleCurve ((k : ℝ) * (π₀ u + θ_sh))
    let ν_sh : Euc[1] → Euc[2] := fun u ↦ s_c • ucAngleCurve ((k : ℝ) * (π₀ u + θ_sh))
    have hlin_cd : ContDiff ℝ 2 (fun u : Euc[1] ↦ (k : ℝ) * (π₀ u + θ_sh)) :=
      contDiff_const.mul (π₀.contDiff.add contDiff_const)
    have hang_cd : ContDiff ℝ 2 (fun u : Euc[1] ↦ ucAngleCurve ((k : ℝ) * (π₀ u + θ_sh))) :=
      ((Real.contDiff_cos.comp hlin_cd).smul contDiff_const).add
        ((Real.contDiff_sin.comp hlin_cd).smul contDiff_const)
    have hf_cd : ContDiff ℝ 2 f_sh := contDiff_const.add (hang_cd.const_smul r)
    have hν_cd : ContDiff ℝ 1 ν_sh := (hang_cd.const_smul s_c).of_le one_le_two
    have hfd : ∀ u : Euc[1], HasFDerivAt f_sh
        (π₀.smulRight ((-r * (k : ℝ) * Real.sin ((k : ℝ) * (u 0 + θ_sh))) • e[(0 : Fin 2)] +
          (r * (k : ℝ) * Real.cos ((k : ℝ) * (u 0 + θ_sh))) • e[(1 : Fin 2)])) u := fun u ↦ by
      have hd_in : HasFDerivAt (fun w : Euc[1] ↦ (k : ℝ) * (π₀ w + θ_sh)) ((k : ℝ) • π₀) u :=
        (π₀.hasFDerivAt.add_const θ_sh).const_mul (k : ℝ)
      have hd_cos := ((Real.hasDerivAt_cos ((k : ℝ) * (π₀ u + θ_sh))).comp_hasFDerivAt u
        hd_in).smul_const (e[(0 : Fin 2)])
      have hd_sin := ((Real.hasDerivAt_sin ((k : ℝ) * (π₀ u + θ_sh))).comp_hasFDerivAt u
        hd_in).smul_const (e[(1 : Fin 2)])
      refine (((hd_cos.add hd_sin).const_smul r).const_add x₀).congr_fderiv ?_
      ext v i; fin_cases i <;> (simp [π₀]; ring)
    have hgram00 : ∀ u : Euc[1], chartGramMatrix f_sh u 0 0 = (r * (k : ℝ)) ^ 2 := fun u ↦ by
      rw [chartGramMatrix_apply, (hfd u).fderiv, ucInner_euc2]
      let τ : Euc[2] := (π₀.smulRight
        ((-r * (k : ℝ) * Real.sin ((k : ℝ) * (u 0 + θ_sh))) • e[(0 : Fin 2)] +
          (r * (k : ℝ) * Real.cos ((k : ℝ) * (u 0 + θ_sh))) • e[(1 : Fin 2)])) e[(0 : Fin 1)]
      have hτ0 : τ 0 = -r * (k : ℝ) * Real.sin ((k : ℝ) * (u 0 + θ_sh)) := by simp [τ, π₀]
      have hτ1 : τ 1 = r * (k : ℝ) * Real.cos ((k : ℝ) * (u 0 + θ_sh)) := by simp [τ, π₀]
      change τ 0 * τ 0 + τ 1 * τ 1 = (r * (k : ℝ)) ^ 2
      rw [hτ0, hτ1]
      linear_combination (r * (k : ℝ)) ^ 2 * Real.sin_sq_add_cos_sq ((k : ℝ) * (u 0 + θ_sh))
    have hinj : ∀ u : Euc[1], Function.Injective (fderiv ℝ f_sh u) := fun u v₁ v₂ hv ↦ by
      have hv' : fderiv ℝ f_sh u (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      have heq_v : v₁ - v₂ = ((v₁ - v₂) 0) • e[(0 : Fin 1)] := by ext i; fin_cases i; simp
      rw [heq_v, map_smul] at hv'
      have hsq : ‖fderiv ℝ f_sh u e[(0 : Fin 1)]‖ ^ 2 = (r * (k : ℝ)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← chartGramMatrix_apply, hgram00 u]
      have hne0 : fderiv ℝ f_sh u e[(0 : Fin 1)] ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; nlinarith [hrk_pos]
      rcases smul_eq_zero.mp hv' with hscal | hvec
      · ext i; fin_cases i; exact sub_eq_zero.mp hscal
      · exact False.elim (hne0 hvec)
    have horth : ∀ u v, inner ℝ (ν_sh u) (fderiv ℝ f_sh u v) = 0 := fun u v ↦ by
      rw [(hfd u).fderiv, ucInner_euc2]
      simp [ν_sh, ucAngleCurve, π₀]
      ring
    have hdens : ∀ u : Euc[1], chartAreaDensity f_sh u = r * (k : ℝ) := fun u ↦ by
      rw [chartAreaDensity_def, Matrix.det_fin_one, hgram00 u, Real.sqrt_sq hrk_pos.le]
    exact ⟨hf_cd, hν_cd, hinj, horth, hgram00, hdens⟩
  have h1 := hcurv_shift 0
  have h2 := hcurv_shift Real.pi
  let φ₁ : Euc[1] → M := Φ ∘ ucAngleChartPhi1
  let ψ₁ : M → Euc[1] := ucAngleChartPsi1 ∘ Φ.symm
  let φ₂ : Euc[1] → M := Φ ∘ ucNegSphere ∘ ucAngleChartPhi1
  let ψ₂ : M → Euc[1] := ucAngleChartPsi1 ∘ ucNegSphere ∘ Φ.symm
  have hf1_eq : ι ∘ φ₁ = fun u ↦ x₀ + r • ucAngleCurve ((k : ℝ) * (u 0 + 0)) := by
    ext u i; simp [φ₁, ucAngleChartPhi1, hιΦ]
  have hν1_eq : N ∘ φ₁ = fun u ↦ s_c • ucAngleCurve ((k : ℝ) * (u 0 + 0)) := by
    ext u i; simp [φ₁, ucAngleChartPhi1, hNΦ]
  have hf2_eq : ι ∘ φ₂ = fun u ↦ x₀ + r • ucAngleCurve ((k : ℝ) * (u 0 + Real.pi)) := by
    ext u i
    change ι (Φ (ucNegSphere (ucAngleToSphere (u 0)))) i = _
    rw [← ucAngleToSphere_add_pi, hιΦ]
  have hν2_eq : N ∘ φ₂ = fun u ↦ s_c • ucAngleCurve ((k : ℝ) * (u 0 + Real.pi)) := by
    ext u i
    change N (Φ (ucNegSphere (ucAngleToSphere (u 0)))) i = _
    rw [← ucAngleToSphere_add_pi, hNΦ]
  have hchart1 : IsC2ImmersionChart 1 ι N ucAngleChartDom ({Φ ucSphereWest}ᶜ) φ₁ ψ₁ := by
    rw [isC2ImmersionChart_iff]
    refine ⟨hU_open, isClosed_singleton.isOpen_compl,
      fun u hu heq ↦ ucAngleToSphere_ne_ucSphereWest_of_mem_Ioo hu (Φ.injective heq),
      fun p hp ↦ ?_,
      fun u hu ↦ by
        ext i; fin_cases i
        simp [ψ₁, φ₁, ucAngleChartPsi1_zero, ucAngleChartPhi1, arg_ucAngleToSphere_of_mem_Ioo hu],
      fun p _ ↦ by
        dsimp [φ₁, ψ₁, ucAngleChartPhi1]
        rw [ucAngleChartPsi1_zero, ucAngleToSphere_arg (Φ.symm p), Homeomorph.apply_symm_apply],
      (Φ.continuous.comp (continuous_ucAngleToSphere.comp π₀.continuous)).continuousOn,
      ((continuousOn_arg_compl_ucSphereWest.comp Φ.symm.continuous.continuousOn
        fun p hp ↦ mem_compl_singleton_iff.mpr fun heq ↦
          mem_compl_singleton_iff.mp hp (by rw [← heq, Homeomorph.apply_symm_apply])).smul
        continuousOn_const),
      hf1_eq ▸ h1.1.contDiffOn,
      hν1_eq ▸ h1.2.1.contDiffOn,
      fun u _ ↦ by rw [hf1_eq]; exact h1.2.2.1 u,
      fun u _ v ↦ by
        change inner ℝ ((N ∘ φ₁) u) (fderiv ℝ (ι ∘ φ₁) u v) = 0
        rw [hf1_eq, hν1_eq]; exact h1.2.2.2.1 u v⟩
    change ψ₁ p 0 ∈ Ioo (-Real.pi) Real.pi
    dsimp [ψ₁]
    rw [ucAngleChartPsi1_zero]
    exact arg_mem_Ioo_of_ne_ucSphereWest fun heq ↦
      mem_compl_singleton_iff.mp hp (by rw [← heq, Homeomorph.apply_symm_apply])
  have hchart2 : IsC2ImmersionChart 1 ι N ucAngleChartDom
      ({Φ (ucNegSphere ucSphereWest)}ᶜ) φ₂ ψ₂ := by
    rw [isC2ImmersionChart_iff]
    refine ⟨hU_open, isClosed_singleton.isOpen_compl,
      fun u hu heq ↦ ucAngleToSphere_ne_ucSphereWest_of_mem_Ioo hu (by
        have h' := Φ.injective heq
        have h'' := congrArg ucNegSphere h'
        dsimp [Function.comp_apply, ucAngleChartPhi1] at h''
        rwa [ucNegSphere_ucNegSphere, ucNegSphere_ucNegSphere] at h''),
      fun p hp ↦ ?_,
      fun u hu ↦ by
        ext i; fin_cases i
        simp [ψ₂, φ₂, ucNegSphere_ucNegSphere, ucAngleChartPsi1_zero, ucAngleChartPhi1,
          arg_ucAngleToSphere_of_mem_Ioo hu],
      fun p _ ↦ by
        dsimp [φ₂, ψ₂, ucAngleChartPhi1]
        rw [ucAngleChartPsi1_zero, ucAngleToSphere_arg (ucNegSphere (Φ.symm p)),
          ucNegSphere_ucNegSphere, Homeomorph.apply_symm_apply],
      (Φ.continuous.comp (continuous_ucNegSphere.comp
        (continuous_ucAngleToSphere.comp π₀.continuous))).continuousOn,
      ((continuousOn_arg_compl_ucSphereWest.comp
        (continuous_ucNegSphere.comp Φ.symm.continuous).continuousOn
        fun p hp ↦ mem_compl_singleton_iff.mpr fun heq ↦
          mem_compl_singleton_iff.mp hp (by
            have h'' := congrArg ucNegSphere heq
            dsimp [Function.comp_apply] at h''
            rw [ucNegSphere_ucNegSphere] at h''
            rw [← h'', Homeomorph.apply_symm_apply])).smul continuousOn_const),
      hf2_eq ▸ h2.1.contDiffOn,
      hν2_eq ▸ h2.2.1.contDiffOn,
      fun u _ ↦ by rw [hf2_eq]; exact h2.2.2.1 u,
      fun u _ v ↦ by
        change inner ℝ ((N ∘ φ₂) u) (fderiv ℝ (ι ∘ φ₂) u v) = 0
        rw [hf2_eq, hν2_eq]; exact h2.2.2.2.1 u v⟩
    change ψ₂ p 0 ∈ Ioo (-Real.pi) Real.pi
    dsimp [ψ₂]
    rw [ucAngleChartPsi1_zero]
    exact arg_mem_Ioo_of_ne_ucSphereWest fun heq ↦
      mem_compl_singleton_iff.mp hp (by
        have h'' := congrArg ucNegSphere heq
        rw [ucNegSphere_ucNegSphere] at h''
        rw [← h'', Homeomorph.apply_symm_apply])
  refine ⟨hchart1, hchart2,
    fun u ↦ by rw [hf1_eq]; exact h1.2.2.2.2.2 u,
    fun u ↦ by rw [hf2_eq]; exact h2.2.2.2.2.2 u,
    fun u ↦ ?_⟩
  have hg00 : chartGramMatrix (ι ∘ φ₁) u 0 0 = (r * (k : ℝ)) ^ 2 := by
    rw [hf1_eq]; exact h1.2.2.2.2.1 u
  have hdet_ne : (chartGramMatrix (ι ∘ φ₁) u).det ≠ 0 := by
    rw [Matrix.det_fin_one, hg00]; exact pow_ne_zero 2 hrk_pos.ne'
  have hmul := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0)
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne))
  rw [Matrix.mul_apply, Fin.sum_univ_one, hg00, Matrix.one_apply_eq] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

private lemma ucSetIntegral_angleChartDom_eq_intervalIntegral {G : ℝ → ℝ} :
    ∫ u in ucAngleChartDom, G (u 0) = ∫ θ in (-Real.pi)..Real.pi, G θ := by
  let e1 : Euc[1] ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e1 volume volume :=
    (PiLp.volume_preserving_ofLp (ι := Fin 1)).trans (volume_preserving_funUnique (Fin 1) ℝ)
  have hdom : ucAngleChartDom = e1 ⁻¹' Ioo (-Real.pi) Real.pi := rfl
  rw [hdom, show (fun u : Euc[1] ↦ G (u 0)) = fun u ↦ G (e1 u) from rfl,
    hmp.setIntegral_preimage_emb e1.measurableEmbedding G (Ioo (-Real.pi) Real.pi),
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private noncomputable def ucPartWeight1 (p : sphere (0 : Euc[2]) 1) : ℝ :=
  max 0 (p.1 0 + 1 / 2)

private lemma continuous_ucPartWeight1 : Continuous ucPartWeight1 :=
  continuous_const.max (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).add
    continuous_const)

private lemma ucPartWeight1_sum_pos (p : sphere (0 : Euc[2]) 1) :
    0 < ucPartWeight1 p + ucPartWeight1 (ucNegSphere p) := by
  have h1 : p.1 0 + 1 / 2 ≤ ucPartWeight1 p := le_max_right _ _
  have h2 : -p.1 0 + 1 / 2 ≤ ucPartWeight1 (ucNegSphere p) := le_max_right _ _
  linarith

private noncomputable def ucPartRho1 (p : sphere (0 : Euc[2]) 1) : ℝ :=
  ucPartWeight1 p / (ucPartWeight1 p + ucPartWeight1 (ucNegSphere p))

private lemma continuous_ucPartRho1 : Continuous ucPartRho1 :=
  continuous_ucPartWeight1.div
    (continuous_ucPartWeight1.add (continuous_ucPartWeight1.comp continuous_ucNegSphere))
    fun p ↦ (ucPartWeight1_sum_pos p).ne'

private lemma ucPartRho1_add_neg (p : sphere (0 : Euc[2]) 1) :
    ucPartRho1 p + ucPartRho1 (ucNegSphere p) = 1 := by
  dsimp [ucPartRho1]
  rw [ucNegSphere_ucNegSphere, add_comm (ucPartWeight1 (ucNegSphere p)) (ucPartWeight1 p),
    ← add_div, div_self (ucPartWeight1_sum_pos p).ne']

private lemma ucPartRho1_west : ucPartRho1 ucSphereWest = 0 := by
  have hw0 : ucPartWeight1 ucSphereWest = 0 := max_eq_left (by simp [ucSphereWest]; norm_num)
  simp [ucPartRho1, hw0]

private lemma tsupport_ucPartRho1_subset :
    tsupport ucPartRho1 ⊆ ({ucSphereWest}ᶜ : Set (sphere (0 : Euc[2]) 1)) := by
  let K₁ : Set (sphere (0 : Euc[2]) 1) := {p | -1 / 2 ≤ p.1 0}
  have hK₁ : IsClosed K₁ :=
    isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  refine (closure_minimal (fun p hp ↦ ?_) hK₁).trans fun p hp heq ↦ ?_
  · by_contra hlt
    change ¬ (-1 / 2 ≤ p.1 0) at hlt
    push Not at hlt
    have hw0 : ucPartWeight1 p = 0 := max_eq_left (by linarith)
    exact hp (by simp [ucPartRho1, hw0])
  · rw [mem_singleton_iff] at heq; subst heq
    change (-1 : ℝ) / 2 ≤ ucSphereWest.1 0 at hp
    simp [ucSphereWest] at hp; linarith

private lemma integral_pulled_circle_areaMeasure {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M]
    {ι N : M → Euc[2]} {μ : Measure M}
    (harea : IsImmersionAreaMeasure 1 ι N μ)
    (Φ : sphere (0 : Euc[2]) 1 ≃ₜ M) {d : ℝ}
    (hchart₁ : IsC2ImmersionChart 1 ι N ucAngleChartDom ({Φ ucSphereWest}ᶜ)
      (Φ ∘ ucAngleChartPhi1) (ucAngleChartPsi1 ∘ Φ.symm))
    (hchart₂ : IsC2ImmersionChart 1 ι N ucAngleChartDom ({Φ (ucNegSphere ucSphereWest)}ᶜ)
      (Φ ∘ ucNegSphere ∘ ucAngleChartPhi1) (ucAngleChartPsi1 ∘ ucNegSphere ∘ Φ.symm))
    (hdens₁ : ∀ u, chartAreaDensity (ι ∘ (Φ ∘ ucAngleChartPhi1)) u = d)
    (hdens₂ : ∀ u, chartAreaDensity (ι ∘ (Φ ∘ ucNegSphere ∘ ucAngleChartPhi1)) u = d)
    {h : M → ℝ} (hh : Continuous h) :
    ∫ p, h p ∂μ = ∫ θ in (-Real.pi)..Real.pi, d * h (Φ (ucAngleToSphere θ)) := by
  have _ : BorelSpace M := harea.1
  let ρ₁ : M → ℝ := ucPartRho1 ∘ Φ.symm
  let ρ₂ : M → ℝ := ucPartRho1 ∘ ucNegSphere ∘ Φ.symm
  have hρ₁_cont : Continuous ρ₁ := continuous_ucPartRho1.comp Φ.symm.continuous
  have hρ₂_cont : Continuous ρ₂ :=
    continuous_ucPartRho1.comp (continuous_ucNegSphere.comp Φ.symm.continuous)
  have hts₁ : tsupport ρ₁ ⊆ ({Φ ucSphereWest}ᶜ : Set M) := by
    refine (tsupport_comp_subset_preimage ucPartRho1 Φ.symm.continuous).trans fun p hp heq ↦ ?_
    rw [mem_singleton_iff] at heq
    exact tsupport_ucPartRho1_subset hp (by simp [heq])
  have hts₂ : tsupport ρ₂ ⊆ ({Φ (ucNegSphere ucSphereWest)}ᶜ : Set M) := by
    refine (tsupport_comp_subset_preimage ucPartRho1
      (continuous_ucNegSphere.comp Φ.symm.continuous)).trans fun p hp heq ↦ ?_
    rw [mem_singleton_iff] at heq
    exact tsupport_ucPartRho1_subset hp (by simp [heq, ucNegSphere_ucNegSphere])
  have hw_int : ∀ (p₀ : M) (φ : Euc[1] → M) (ψ : M → Euc[1])
      (hc : IsC2ImmersionChart 1 ι N ucAngleChartDom ({p₀}ᶜ) φ ψ)
      (hd : ∀ u, chartAreaDensity (ι ∘ φ) u = d) (ρ : M → ℝ) (hρc : Continuous ρ)
      (hρ0 : ρ p₀ = 0) (hts : tsupport ρ ⊆ ({p₀}ᶜ : Set M)),
      Integrable (fun p ↦ ρ p * h p) μ ∧
        ∫ p, ρ p * h p ∂μ = ∫ u in ucAngleChartDom, ρ (φ u) * h (φ u) * d := by
    intro p₀ φ ψ hc hd ρ hρc hρ0 hts
    rcases harea.2 _ _ _ _ hc (fun p ↦ ρ p * h p) (hρc.mul hh)
        (HasCompactSupport.of_compactSpace _) (tsupport_mul_subset_left.trans hts) with
      ⟨hint_on, heq⟩
    have hind : ({p₀}ᶜ : Set M).indicator (fun p ↦ ρ p * h p) = fun p ↦ ρ p * h p := by
      ext p; by_cases hp : p ∈ ({p₀}ᶜ : Set M)
      · simp [hp]
      · rw [indicator_of_notMem hp, show p = p₀ by simpa using hp, hρ0, zero_mul]
    have hmeas : MeasurableSet ({p₀}ᶜ : Set M) := isClosed_singleton.isOpen_compl.measurableSet
    refine ⟨by rw [← hind]; exact (integrable_indicator_iff hmeas).mpr hint_on, ?_⟩
    rw [← hind, integral_indicator hmeas, heq]
    simp_rw [hd]
  rcases hw_int (Φ ucSphereWest) _ _ hchart₁ hdens₁ ρ₁ hρ₁_cont
      (by simp [ρ₁, ucPartRho1_west]) hts₁ with ⟨hint₁, heq₁⟩
  rcases hw_int (Φ (ucNegSphere ucSphereWest)) _ _ hchart₂ hdens₂ ρ₂ hρ₂_cont
      (by simp [ρ₂, ucNegSphere_ucNegSphere, ucPartRho1_west]) hts₂ with ⟨hint₂, heq₂⟩
  have hpart : h = fun p ↦ ρ₁ p * h p + ρ₂ p * h p := by
    ext p; dsimp [ρ₁, ρ₂]; rw [← add_mul, ucPartRho1_add_neg (Φ.symm p), one_mul]
  have hint_eq₁ : ∫ p, ρ₁ p * h p ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, ρ₁ (Φ (ucAngleToSphere θ)) * h (Φ (ucAngleToSphere θ)) * d := by
    rw [heq₁]
    exact ucSetIntegral_angleChartDom_eq_intervalIntegral
      (G := fun θ ↦ ρ₁ (Φ (ucAngleToSphere θ)) * h (Φ (ucAngleToSphere θ)) * d)
  have hint_eq₂ : ∫ p, ρ₂ p * h p ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, ρ₂ (Φ (ucAngleToSphere θ)) * h (Φ (ucAngleToSphere θ)) * d := by
    rw [heq₂]
    simp_rw [Function.comp_apply, ucAngleChartPhi1]
    rw [ucSetIntegral_angleChartDom_eq_intervalIntegral (G := fun θ ↦
      ρ₂ (Φ (ucNegSphere (ucAngleToSphere θ))) * h (Φ (ucNegSphere (ucAngleToSphere θ))) * d)]
    let F : ℝ → ℝ := fun θ ↦ ρ₂ (Φ (ucAngleToSphere θ)) * h (Φ (ucAngleToSphere θ)) * d
    have hF_cont : Continuous F :=
      ((hρ₂_cont.comp (Φ.continuous.comp continuous_ucAngleToSphere)).mul
        (hh.comp (Φ.continuous.comp continuous_ucAngleToSphere))).mul continuous_const
    have hF_shift : Continuous (fun θ : ℝ ↦ F (θ + Real.pi)) :=
      hF_cont.comp (continuous_id.add continuous_const)
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hF_shift.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hF_shift.intervalIntegrable (μ := volume) 0 Real.pi)).symm
    have hrew : (fun θ ↦ ρ₂ (Φ (ucNegSphere (ucAngleToSphere θ))) *
        h (Φ (ucNegSphere (ucAngleToSphere θ))) * d) = fun θ ↦ F (θ + Real.pi) := by
      ext θ; simp [F, ucAngleToSphere_add_pi]
    have hper : ∀ θ : ℝ, F (θ + 2 * Real.pi) = F θ := fun θ ↦ by
      have ha : ucAngleToSphere (θ + 2 * Real.pi) = ucAngleToSphere θ := by
        simpa using ucAngleToSphere_add_int_two_pi θ 1
      simp [F, ha]
    rw [hrew, hsplit1, intervalIntegral.integral_comp_add_right F Real.pi,
      show -Real.pi + Real.pi = 0 by ring, zero_add]
    have hshift : ∫ θ in (0 : ℝ)..Real.pi, F (θ + Real.pi) = ∫ θ in (-Real.pi)..0, F θ := by
      rw [intervalIntegral.integral_congr (g := fun θ ↦ F (θ - Real.pi + 2 * Real.pi))
        fun θ _ ↦ by congr 1; ring]
      simp_rw [hper]
      rw [intervalIntegral.integral_comp_sub_right F Real.pi, zero_sub, sub_self]
    rw [hshift, add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hF_cont.intervalIntegrable (μ := volume) 0 Real.pi)]
  have hi₁ : IntervalIntegrable
      (fun θ ↦ ρ₁ (Φ (ucAngleToSphere θ)) * h (Φ (ucAngleToSphere θ)) * d)
      volume (-Real.pi) Real.pi :=
    (((hρ₁_cont.comp (Φ.continuous.comp continuous_ucAngleToSphere)).fun_mul
      (hh.comp (Φ.continuous.comp continuous_ucAngleToSphere))).fun_mul
        continuous_const).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable
      (fun θ ↦ ρ₂ (Φ (ucAngleToSphere θ)) * h (Φ (ucAngleToSphere θ)) * d)
      volume (-Real.pi) Real.pi :=
    (((hρ₂_cont.comp (Φ.continuous.comp continuous_ucAngleToSphere)).fun_mul
      (hh.comp (Φ.continuous.comp continuous_ucAngleToSphere))).fun_mul
        continuous_const).intervalIntegrable _ _
  calc ∫ p, h p ∂μ
      = ∫ p, (ρ₁ p * h p + ρ₂ p * h p) ∂μ := by conv_lhs => rw [hpart]
    _ = (∫ p, ρ₁ p * h p ∂μ) + ∫ p, ρ₂ p * h p ∂μ := integral_add hint₁ hint₂
    _ = ∫ θ in (-Real.pi)..Real.pi,
          (ρ₁ (Φ (ucAngleToSphere θ)) * h (Φ (ucAngleToSphere θ)) * d +
            ρ₂ (Φ (ucAngleToSphere θ)) * h (Φ (ucAngleToSphere θ)) * d) := by
        rw [hint_eq₁, hint_eq₂]
        exact (intervalIntegral.integral_add hi₁ hi₂).symm
    _ = ∫ θ in (-Real.pi)..Real.pi, d * h (Φ (ucAngleToSphere θ)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp [ρ₁, ρ₂]
        linear_combination d * h (Φ (ucAngleToSphere θ)) *
          ucPartRho1_add_neg (Φ.symm (Φ (ucAngleToSphere θ)))

/-- One-dimensional stability injectivity: every compact, connected, Hausdorff volume-preserving
stable `C^2` CMC immersion `(ι, N) : M → ℝ²` is injective. -/
theorem injective_of_isVolumePreservingStableImmersion_dim_one
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] {ι N : M → Euc[2]} {H A2 : M → ℝ} {μ : Measure M} {c : ℝ}
    (hstab : IsVolumePreservingStableImmersion 1 ι N H A2 μ) (hconst : ∀ p : M, H p = c)
    (hc : c ≠ 0) {x₀ : Euc[2]} (hι_eq : ∀ p : M, ι p = x₀ + ((1 : ℝ) / c) • N p) :
    Function.Injective ι := by
  rcases hstab with ⟨hcurv, harea, hjac⟩
  have himm : IsC2OrientedImmersion 1 ι N := hcurv.1
  have _ : BorelSpace M := harea.1
  have hA2_all : ∀ p : M, A2 p = c ^ 2 := fun p ↦ by
    have h0 := (umbilic_of_isVolumePreservingStableImmersion le_rfl ⟨hcurv, harea, hjac⟩ hconst).1 p
    norm_num at h0
    linarith
  let s_c : ℝ := if 0 < c then 1 else -1
  let r : ℝ := |(1 : ℝ) / c|
  have hr_pos : 0 < r := abs_pos.mpr (one_div_ne_zero hc)
  have hsc : s_c = 1 ∨ s_c = -1 := by by_cases h : 0 < c <;> simp [s_c, h]
  have hsc_sq : s_c * s_c = 1 := by rcases hsc with h1 | h1 <;> rw [h1] <;> norm_num
  have hr_sc : r * s_c = (1 : ℝ) / c := by
    by_cases h : 0 < c
    · simp [r, s_c, h, abs_of_pos (one_div_pos.mpr h)]
    · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt h) hc
      have hdiv_neg : (1 : ℝ) / c < 0 := one_div_neg.mpr hneg
      simp [r, s_c, h, abs_of_neg hdiv_neg]
  have hc_sq_inv : c ^ 2 = (r ^ 2)⁻¹ := by
    have hrc : r ^ 2 * c ^ 2 = 1 := by
      dsimp [r]; rw [sq_abs]; field_simp [hc]
    exact eq_inv_of_mul_eq_one_right hrc
  have hι_sphere : ∀ p : M, ι p = x₀ + r • (s_c • N p) := fun p ↦ by
    rw [smul_smul, hr_sc, hι_eq p]
  rcases isCoveringMap_signedGauss_of_sphere_eq le_rfl himm hr_pos hsc hι_sphere with
    ⟨hcov, hrange_q, -, hinj_iff⟩
  let q : M → sphere (0 : Euc[2]) 1 := fun p ↦
    ⟨s_c • N p, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, himm.2.2.1 p, mul_one]
      rcases hsc with h1 | h1 <;> simp [h1]⟩
  rcases exists_periodic_lift_of_circle_covering (q := q) hcov hrange_q with
    ⟨γ, k, hk_pos, hqγ, hγ_eq⟩
  rcases homeomorph_circle_of_periodic_lift (q := q) hcov hk_pos hqγ hγ_eq with
    ⟨Φ, -, hqΦ⟩
  have hιΦ : ∀ α : ℝ, ι (Φ (ucAngleToSphere α)) = x₀ + r • ucAngleCurve ((k : ℝ) * α) := fun α ↦ by
    rw [hι_sphere]
    have hq_val := congrArg Subtype.val (hqΦ α)
    simpa [q, ucAngleToSphere] using congrArg (fun v ↦ x₀ + r • v) hq_val
  have hNΦ : ∀ α : ℝ, N (Φ (ucAngleToSphere α)) = s_c • ucAngleCurve ((k : ℝ) * α) := fun α ↦ by
    have hq_val : s_c • N (Φ (ucAngleToSphere α)) = ucAngleCurve ((k : ℝ) * α) :=
      congrArg Subtype.val (hqΦ α)
    calc N (Φ (ucAngleToSphere α))
        = (s_c * s_c) • N (Φ (ucAngleToSphere α)) := by rw [hsc_sq, one_smul]
      _ = s_c • (s_c • N (Φ (ucAngleToSphere α))) := mul_smul s_c s_c _
      _ = s_c • ucAngleCurve ((k : ℝ) * α) := by rw [hq_val]
  rcases isC2ImmersionChart_pulled_circle hr_pos hk_pos hsc Φ hιΦ hNΦ with
    ⟨hchart₁, hchart₂, hdens₁, hdens₂, hginv₁⟩
  let φ₁ : Euc[1] → M := Φ ∘ ucAngleChartPhi1
  let ψ₁ : M → Euc[1] := ucAngleChartPsi1 ∘ Φ.symm
  let φ₂ : Euc[1] → M := Φ ∘ ucNegSphere ∘ ucAngleChartPhi1
  let ψ₂ : M → Euc[1] := ucAngleChartPsi1 ∘ ucNegSphere ∘ Φ.symm
  let ζ : M → ℝ := fun p ↦ (Φ.symm p).1 0
  have hζ_c1 : IsImmersionC1 1 ι N ζ := by
    rw [isImmersionC1_iff]
    intro U' V' φ' ψ' hchart' u hu
    by_cases hmem1 : φ' u ∈ ({Φ ucSphereWest}ᶜ : Set M)
    · rcases contDiffOn_chart_transition hchart' hchart₁ with ⟨hW_open, htr_cd⟩
      have huW : u ∈ U' ∩ φ' ⁻¹' ({Φ ucSphereWest}ᶜ) := ⟨hu, hmem1⟩
      have hev : (fun w ↦ Real.cos ((ψ₁ (φ' w)) 0)) =ᶠ[𝓝 u] ζ ∘ φ' := by
        filter_upwards [hW_open.mem_nhds huW] with w hw
        have hφ₁_inv : φ₁ (ψ₁ (φ' w)) = φ' w := hchart₁.2.2.2.2.2.1 hw.2
        change Real.cos ((ψ₁ (φ' w)) 0) = (Φ.symm (φ' w)).1 0
        conv_rhs => rw [← hφ₁_inv]
        simp [φ₁, ucAngleChartPhi1, ucAngleToSphere, ucAngleCurve]
      have hcd_at : ContDiffAt ℝ 2 (fun w ↦ Real.cos ((ψ₁ (φ' w)) 0)) u :=
        Real.contDiff_cos.contDiffAt.comp u
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt.comp u
            (htr_cd.contDiffAt (hW_open.mem_nhds huW)))
      exact ((hcd_at.congr_of_eventuallyEq hev.symm).of_le one_le_two).contDiffWithinAt
    · have hmem2 : φ' u ∈ ({Φ (ucNegSphere ucSphereWest)}ᶜ : Set M) := by
        have hp_eq : φ' u = Φ ucSphereWest := by simpa using hmem1
        rw [hp_eq, mem_compl_singleton_iff]
        exact fun heq ↦ ucSphereWest_ne_neg (Φ.injective heq)
      rcases contDiffOn_chart_transition hchart' hchart₂ with ⟨hW_open, htr_cd⟩
      have huW : u ∈ U' ∩ φ' ⁻¹' ({Φ (ucNegSphere ucSphereWest)}ᶜ) := ⟨hu, hmem2⟩
      have hev : (fun w ↦ -Real.cos ((ψ₂ (φ' w)) 0)) =ᶠ[𝓝 u] ζ ∘ φ' := by
        filter_upwards [hW_open.mem_nhds huW] with w hw
        have hφ₂_inv : φ₂ (ψ₂ (φ' w)) = φ' w := hchart₂.2.2.2.2.2.1 hw.2
        change -Real.cos ((ψ₂ (φ' w)) 0) = (Φ.symm (φ' w)).1 0
        conv_rhs => rw [← hφ₂_inv]
        simp [φ₂, ucNegSphere, ucAngleChartPhi1, ucAngleToSphere, ucAngleCurve]
      have hcd_at : ContDiffAt ℝ 2 (fun w ↦ -Real.cos ((ψ₂ (φ' w)) 0)) u :=
        (Real.contDiff_cos.contDiffAt.comp u
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt.comp u
            (htr_cd.contDiffAt (hW_open.mem_nhds huW)))).neg
      exact ((hcd_at.congr_of_eventuallyEq hev.symm).of_le one_le_two).contDiffWithinAt
  have hζ_cont : Continuous ζ := hζ_c1.continuous himm
  let g2 : M → ℝ := fun p ↦ ‖immersionGrad 1 ι N ζ p‖ ^ 2
  rcases continuous_and_hasImmersionGradSq_immersionGrad himm hζ_c1 with ⟨hg_vec_cont, hg2_sq⟩
  have hg2_cont : Continuous g2 := hg_vec_cont.norm.pow 2
  have hg2_val_Ioo : ∀ α ∈ Ioo (-Real.pi) Real.pi,
      g2 (Φ (ucAngleToSphere α)) = Real.sin α ^ 2 / (r * (k : ℝ)) ^ 2 := fun α hα ↦ by
    let u : Euc[1] := α • e[(0 : Fin 1)]
    have hu0 : u 0 = α := by simp [u]
    have hu_dom : u ∈ ucAngleChartDom := by simpa [ucAngleChartDom, hu0] using hα
    have hφ₁u : φ₁ u = Φ (ucAngleToSphere α) := by simp [φ₁, ucAngleChartPhi1, hu0]
    let π₀ : Euc[1] →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hζφ₁ : ζ ∘ φ₁ = fun w : Euc[1] ↦ Real.cos (π₀ w) := by
      ext w; simp [ζ, φ₁, π₀, ucAngleChartPhi1, ucAngleToSphere, ucAngleCurve]
    have hfd_ζ : HasFDerivAt (ζ ∘ φ₁) ((-Real.sin α) • π₀) u := by
      rw [hζφ₁]
      exact ((Real.hasDerivAt_cos (π₀ u)).comp_hasFDerivAt u π₀.hasFDerivAt).congr_fderiv
        (by ext v; simp [π₀, hu0])
    have hinj₁ : Function.Injective (fderiv ℝ (ι ∘ φ₁) u) :=
      hchart₁.2.2.2.2.2.2.2.2.2.2.1 u hu_dom
    have hnorm_df : ‖chartDualFrame (ι ∘ φ₁) u 0‖ ^ 2 = ((r * (k : ℝ)) ^ 2)⁻¹ := by
      rw [← real_inner_self_eq_norm_sq, inner_chartDualFrame_chartDualFrame hinj₁ 0 0, hginv₁ u]
    have hproj1 : ((-Real.sin α) • π₀) e[(0 : Fin 1)] = -Real.sin α := by simp [π₀]
    dsimp [g2]
    rw [← hφ₁u, immersionGrad_eq_on_chart himm hζ_c1 hchart₁ hu_dom, Fin.sum_univ_one,
      hfd_ζ.fderiv, hproj1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, hnorm_df,
      div_eq_mul_inv]
  have hg2_pi : g2 (Φ (ucAngleToSphere Real.pi)) = 0 := by
    let π₀ : Euc[1] →L[ℝ] ℝ := EuclideanSpace.proj 0
    let u : Euc[1] := 0
    have hu_dom : u ∈ ucAngleChartDom := by
      change (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi
      exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
    have hφ₂0 : φ₂ u = Φ (ucAngleToSphere Real.pi) := by
      change Φ (ucNegSphere (ucAngleToSphere (u 0))) = Φ (ucAngleToSphere Real.pi)
      have hu00 : u 0 = 0 := by simp [u]
      rw [hu00, ← zero_add Real.pi, ucAngleToSphere_add_pi]
    have hζφ₂ : ζ ∘ φ₂ = fun w : Euc[1] ↦ -Real.cos (π₀ w) := by
      ext w; simp [ζ, φ₂, π₀, ucNegSphere, ucAngleChartPhi1, ucAngleToSphere, ucAngleCurve]
    have hfd_ζ : HasFDerivAt (ζ ∘ φ₂) (0 : Euc[1] →L[ℝ] ℝ) u := by
      rw [hζφ₂]
      refine (((Real.hasDerivAt_cos (π₀ u)).comp_hasFDerivAt u π₀.hasFDerivAt).neg).congr_fderiv ?_
      ext v; simp [π₀, u]
    dsimp [g2]
    rw [← hφ₂0, immersionGrad_eq_on_chart himm hζ_c1 hchart₂ hu_dom, Fin.sum_univ_one,
      hfd_ζ.fderiv, zero_apply, zero_smul, norm_zero, zero_pow two_ne_zero]
  have hg2_Ioc : ∀ α ∈ Ioc (-Real.pi) Real.pi,
      g2 (Φ (ucAngleToSphere α)) = Real.sin α ^ 2 / (r * (k : ℝ)) ^ 2 := fun α hα ↦ by
    rcases lt_or_eq_of_le hα.2 with hlt | rfl
    · exact hg2_val_Ioo α ⟨hα.1, hlt⟩
    · rw [hg2_pi, Real.sin_pi, zero_pow two_ne_zero, zero_div]
  have hmean_zero : ∫ p, ζ p ∂μ = 0 := by
    rw [integral_pulled_circle_areaMeasure harea Φ hchart₁ hchart₂ hdens₁ hdens₂ hζ_cont]
    have hfn : (fun θ : ℝ ↦ (r * (k : ℝ)) * ζ (Φ (ucAngleToSphere θ))) =
        fun θ ↦ (r * (k : ℝ)) * Real.cos θ := by
      ext θ; simp [ζ, ucAngleToSphere, ucAngleCurve]
    rw [hfn]
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t ↦ (r * (k : ℝ)) * Real.sin t) ((r * (k : ℝ)) * Real.cos θ) θ :=
      fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul (r * (k : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)]
    simp [Real.sin_pi]
  have hA2_cont : Continuous A2 := (continuous_of_hasImmersionCurvature hcurv).2
  have hstab_ineq : 0 ≤ ∫ p, (g2 p - A2 p * (ζ p) ^ 2) ∂μ :=
    hjac ζ g2 hg2_sq
      (integrable_of_isImmersionAreaMeasure himm harea hζ_cont)
      (integrable_of_isImmersionAreaMeasure himm harea hg2_cont)
      (integrable_of_isImmersionAreaMeasure himm harea (hA2_cont.mul (hζ_cont.pow 2)))
      hmean_zero
  have hint_val : ∫ p, (g2 p - A2 p * (ζ p) ^ 2) ∂μ =
      (Real.pi / (r * (k : ℝ))) * (1 - (k : ℝ) ^ 2) := by
    have hdiff_cont : Continuous (fun p ↦ g2 p - A2 p * (ζ p) ^ 2) :=
      hg2_cont.fun_sub (hA2_cont.fun_mul (hζ_cont.pow 2))
    rw [integral_pulled_circle_areaMeasure harea Φ hchart₁ hchart₂ hdens₁ hdens₂ hdiff_cont]
    let a_c : ℝ := (r * (k : ℝ))⁻¹
    let b_c : ℝ := (k : ℝ) / r
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcongr_Ioc : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
        (r * (k : ℝ)) * (g2 (Φ (ucAngleToSphere θ)) -
          A2 (Φ (ucAngleToSphere θ)) * (ζ (Φ (ucAngleToSphere θ))) ^ 2) =
        ((a_c - b_c) / 2) - ((a_c + b_c) / 2) * Real.cos (2 * θ) := by
      intro θ hθ
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      rw [hg2_Ioc θ hθ, hA2_all, hc_sq_inv]
      have hζθ : ζ (Φ (ucAngleToSphere θ)) = Real.cos θ := by
        simp [ζ, ucAngleToSphere, ucAngleCurve]
      rw [hζθ]
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have h2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
      have hsin2 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by linarith
      have hcos2 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by linarith
      rw [hsin2, hcos2]
      dsimp [a_c, b_c]
      field_simp [hr_ne, hk_ne]
      ring
    rw [intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun θ hθ ↦ hcongr_Ioc θ hθ)]
    let F_prim : ℝ → ℝ := fun θ ↦ ((a_c - b_c) / 2) * θ - ((a_c + b_c) / 4) * Real.sin (2 * θ)
    have hd_prim : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F_prim (((a_c - b_c) / 2) - ((a_c + b_c) / 2) * Real.cos (2 * θ)) θ :=
      fun θ _ ↦ by
        have hd1 : HasDerivAt (fun t : ℝ ↦ ((a_c - b_c) / 2) * t) ((a_c - b_c) / 2) θ :=
          ((hasDerivAt_id θ).const_mul _).congr_deriv (mul_one _)
        have hd2 : HasDerivAt (fun t : ℝ ↦ ((a_c + b_c) / 4) * Real.sin (2 * t))
            (((a_c + b_c) / 2) * Real.cos (2 * θ)) θ := by
          have hsin := (Real.hasDerivAt_sin (2 * θ)).comp θ
            (((hasDerivAt_id θ).const_mul 2).congr_deriv (mul_one _))
          exact (hsin.const_mul ((a_c + b_c) / 4)).congr_deriv (by ring)
        exact hd1.sub hd2
    have hint_f : IntervalIntegrable
        (fun θ ↦ ((a_c - b_c) / 2) - ((a_c + b_c) / 2) * Real.cos (2 * θ))
        volume (-Real.pi) Real.pi :=
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prim hint_f]
    have hs2π : Real.sin (2 * Real.pi) = 0 := by simp
    have hs_neg : Real.sin (2 * (-Real.pi)) = 0 := by
      rw [show 2 * (-Real.pi) = -(2 * Real.pi) by ring, Real.sin_neg, hs2π, neg_zero]
    dsimp [F_prim, a_c, b_c]
    rw [hs2π, hs_neg]
    field_simp [hr_ne, hk_ne]
    ring
  rw [hint_val] at hstab_ineq
  have hfac_pos : 0 < Real.pi / (r * (k : ℝ)) :=
    div_pos Real.pi_pos (mul_pos hr_pos (by exact_mod_cast hk_pos))
  have hk_sq_le : (k : ℝ) ^ 2 ≤ 1 := by nlinarith [hstab_ineq, hfac_pos]
  have hk_eq_one : k = 1 := by
    by_contra hne1
    have hk2 : 2 ≤ k := by omega
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith [hk_sq_le, hk2R]
  refine hinj_iff.mpr ?_
  change Function.Injective q
  have hq_eq_symm : q = Φ.symm := by
    ext p i
    let α : ℝ := Complex.arg (ucEuc2ToComplex (Φ.symm p).1)
    have hp_eq : p = Φ (ucAngleToSphere α) := by
      rw [ucAngleToSphere_arg (Φ.symm p), Homeomorph.apply_symm_apply]
    rw [hp_eq, hqΦ α, hk_eq_one, Nat.cast_one, one_mul, Homeomorph.symm_apply_apply]
  rw [hq_eq_symm]
  exact Φ.symm.injective

/-! ### Section 3: Barbosa–do Carmo Sphere Rigidity for All `n ≥ 1` -/

/-- **Barbosa–do Carmo Sphere Rigidity** (`n ≥ 1`): every volume-preserving stable `C^2` oriented
constant-mean-curvature immersion `(ι, N) : M → ℝ^{n+1}` of a compact, connected, Hausdorff space
`M` is an injective embedding onto a round Euclidean sphere. -/
theorem isEmbeddedSphereImage_of_isVolumePreservingStableImmersion {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] {ι N : M → Euc[n + 1]} {H A2 : M → ℝ} {μ : Measure M}
    (hstab : IsVolumePreservingStableImmersion n ι N H A2 μ)
    (hconst : ∃ c : ℝ, ∀ p : M, H p = c) :
    IsEmbeddedSphereImage ι := by
  rcases hconst with ⟨c, hconst_c⟩
  have himm : IsC2OrientedImmersion n ι N := hstab.1.1
  rcases exists_immersionMeanCurvature_ne_zero_of_compact hn ⟨A2, himm, hstab.1.2⟩ with
    ⟨p₀, hp₀_ne⟩
  have hc_ne : c ≠ 0 := by rwa [hconst_c p₀] at hp₀_ne
  rcases umbilic_of_isVolumePreservingStableImmersion hn hstab hconst_c with ⟨-, humb_S⟩
  have humb_fd : ∀ (U : Set Euc[n]) (V : Set M) (φ : Euc[n] → M) (ψ : M → Euc[n]),
      IsC2ImmersionChart n ι N U V φ ψ → ∀ u ∈ U,
        ∀ v : Euc[n], fderiv ℝ (N ∘ φ) u v = (c / (n : ℝ)) • fderiv ℝ (ι ∘ φ) u v := by
    intro U V φ ψ hchart u hu v
    rcases hstab.1.2 U V φ ψ hchart u hu with ⟨S, hS, -, -⟩
    have hS_id := humb_S U V φ ψ hchart u hu S hS
    rw [hS v, hS_id, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rcases exists_sphere_center_of_umbilic_cmc hn himm hc_ne humb_fd with ⟨x₀, hι_eq⟩
  let s_c : ℝ := if 0 < c then 1 else -1
  let r : ℝ := |(n : ℝ) / c|
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos : 0 < r := abs_pos.mpr (div_ne_zero hn_pos.ne' hc_ne)
  have hsc : s_c = 1 ∨ s_c = -1 := by by_cases h : 0 < c <;> simp [s_c, h]
  have hι_sphere : ∀ p : M, ι p = x₀ + r • (s_c • N p) := fun p ↦ by
    rw [smul_smul, hι_eq p]
    congr 2
    by_cases h : 0 < c
    · simp [r, s_c, h, abs_of_pos (div_pos hn_pos h)]
    · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt h) hc_ne
      simp [r, s_c, h, abs_of_neg (div_neg_of_pos_of_neg hn_pos hneg)]
  rcases isCoveringMap_signedGauss_of_sphere_eq hn himm hr_pos hsc hι_sphere with
    ⟨hcov, -, hrange_ι, hinj_iff⟩
  have hisSphere : IsSphere (Set.range ι) := ⟨x₀, r, hr_pos, hrange_ι⟩
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · subst hn1
    have hι_eq1 : ∀ p : M, ι p = x₀ + ((1 : ℝ) / c) • N p := by simpa using hι_eq
    exact ⟨injective_of_isVolumePreservingStableImmersion_dim_one hstab hconst_c hc_ne hι_eq1,
      hisSphere⟩
  · have _ : PathConnectedSpace M := pathConnectedSpace_of_isC2OrientedImmersion himm
    have _ : SimplyConnectedSpace (sphere (0 : Euc[n + 1]) 1) := by
      refine TauCeti.simplyConnectedSpace_sphere ?_ 0 zero_le_one
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 2 < n + 1)
    exact ⟨hinj_iff.mpr hcov.injective, hisSphere⟩

end HypersurfaceRigidity
