module

public import PaperLib.AlgebraicTopology.CharacteristicClass.BundleClasses
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Topology.Grassmannian.Graph
public import TauCeti.Topology.Grassmannian.Infinite

import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Singular.Point

/-!
# Infinite Grassmannian Tautological Bundles and Veronese Classifying Maps

This module develops, under standard Lean axioms (`0` new megatheorems), the universal finite-rank
tautological vector bundle and complexification map on infinite Grassmannians, the multivariate
Veronese classifying map for Euclidean unordered configuration spaces, and the planar Vandermonde
bundle trivialization and single-stage nullhomotopy:

1. **Universal tautological bundle and complexification on $\mathrm{Gr}_r(\mathbb{K}^\infty)$**:
   - `TauCeti.infiniteGrassmannian.tautologicalCore`: constructs $\gamma_r^{\mathbb{K}}$ as an
     object of `TauCeti.FiniteRankBundleCore 𝕜 (infiniteGrassmannian 𝕜 r)` via coordinate-projection
     charts and invertible matrix transitions across all finite stages.
   - `TauCeti.infiniteGrassmannian.complexify`: constructs the continuous extension-of-scalars map
     $c_r \colon \mathrm{Gr}_r(\mathbb{R}^\infty) \to \mathrm{Gr}_r(\mathbb{C}^\infty)$.
2. **Multivariate Veronese classifying map for $\xi_{\mathbb{R}^d, r}$**:
   - `AlgebraicTopology.veroneseMoment`, `AlgebraicTopology.linearIndependent_veroneseMoment`, and
     `AlgebraicTopology.veroneseClassifying`: proves linear independence of multivariate Veronese
     frames via squared-distance Lagrange interpolants and descends frame span to
     $\chi_{d, r} \colon \mathrm{F}(\mathbb{R}^d, r)/\mathfrak{S}_r \to
     \mathrm{Gr}_r(\mathbb{R}^\infty)$.
   - `AlgebraicTopology.veronesePullbackIso`: constructs the canonical real vector-bundle
     isomorphism $\chi_{d, r}^* \gamma_r^{\mathbb{R}} \cong \xi_{\mathbb{R}^d, r}$, together with
     pullback of Stiefel–Whitney and dual Stiefel–Whitney classes.
3. **Planar Vandermonde trivialization and nullhomotopy ($d = 2$)**:
   - `AlgebraicTopology.planarComplexPermTrivialIso`: proves $\xi_{\mathbb{R}^2, r}^{\mathbb{C}}
     \cong \underline{\mathbb{C}}^r$ via invertibility of the planar Vandermonde matrix.
   - `AlgebraicTopology.homotopic_complexify_veroneseClassifying_two` and
     `AlgebraicTopology.singularCohomologyMap_complexify_veroneseClassifying_two_eq_zero`:
     interpolates in $\mathrm{Gr}_r(\mathbb{C}^{N + r})$ between the complexified Veronese frame and
     the planar Vandermonde frame inside $0^N \oplus \mathbb{C}^r$, proving $c_r \circ \chi_{2, r}$
     is homotopic to a constant map and induces $0$ on positive-degree singular cohomology over
     every commutative ring $K$.

## Main declarations

- `TauCeti.infiniteGrassmannian.exists_isChartFor`
- `TauCeti.infiniteGrassmannian.tautologicalCore`
- `TauCeti.infiniteGrassmannian.complexify`
- `Bundle.permRep`
- `AlgebraicTopology.veroneseDim`
- `AlgebraicTopology.veroneseMoment`
- `AlgebraicTopology.linearIndependent_veroneseMoment`
- `AlgebraicTopology.veroneseClassifying`
- `AlgebraicTopology.veronesePullbackIso`
- `AlgebraicTopology.bundleStiefelWhitney_veroneseClassifying`
- `AlgebraicTopology.bundleDualStiefelWhitney_veroneseClassifying`
- `AlgebraicTopology.planarComplexPermTrivialIso`
- `AlgebraicTopology.homotopic_complexify_veroneseClassifying_two`
- `AlgebraicTopology.singularCohomologyMap_complexify_veroneseClassifying_two_eq_zero`
-/

public section

noncomputable section

open CategoryTheory Limits Finsupp Matrix Set Topology TauCeti

/-! ### 1. Universal Tautological Bundles and Complexification -/

namespace TauCeti.infiniteGrassmannian

section TautologicalCore

/-- Linear coordinate projection `(ℕ →₀ 𝕜) →ₗ[𝕜] (Fin r → 𝕜)` along `I : Fin r → ℕ`. -/
def coordProj (𝕜 : Type*) [Semiring 𝕜] {r : ℕ} (I : Fin r → ℕ) :
    (ℕ →₀ 𝕜) →ₗ[𝕜] (Fin r → 𝕜) where
  toFun v j := v (I j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coordProj_apply {𝕜 : Type*} [Semiring 𝕜] {r : ℕ} (I : Fin r → ℕ) (v : ℕ →₀ 𝕜)
    (j : Fin r) :
    coordProj 𝕜 I v j = v (I j) :=
  (rfl)

/-- `I : Fin r → ℕ` is a coordinate chart tuple for `W : infiniteGrassmannian 𝕜 r` if restricting
`coordProj 𝕜 I` to `W.1` is a `𝕜`-linear bijection onto `Fin r → 𝕜`. -/
def IsChartFor {𝕜 : Type*} [Field 𝕜] {r : ℕ} (I : Fin r → ℕ)
    (W : infiniteGrassmannian 𝕜 r) : Prop :=
  Function.Bijective ((coordProj 𝕜 I).comp W.1.subtype)

private lemma exists_comp_proj_bijective {𝕜 : Type*} [Field 𝕜] :
    ∀ {r : ℕ} (T : (Fin r → 𝕜) →ₗ[𝕜] (ℕ → 𝕜)), Function.Injective T →
      ∃ I : Fin r → ℕ, Function.Bijective
        ({ toFun := fun u j ↦ T u (I j)
           map_add' := fun u v ↦ by ext j; simp
           map_smul' := fun c u ↦ by ext j; simp } : (Fin r → 𝕜) →ₗ[𝕜] (Fin r → 𝕜))
  | 0, _, _ =>
    ⟨Fin.elim0,
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
       fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩⟩
  | m + 1, T, hT => by
    classical
    let e₀ : Fin (m + 1) → 𝕜 := Pi.single 0 1
    have he₀_ne : e₀ ≠ 0 := fun h ↦
      (one_ne_zero : (1 : 𝕜) ≠ 0) (by simpa [e₀] using congrFun h 0)
    have hTe₀_ne : T e₀ ≠ 0 := fun h ↦
      he₀_ne (hT (h.trans (map_zero T).symm))
    have hex_n₀ : ∃ n₀ : ℕ, T e₀ n₀ ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_ne_iff] at hall
      exact hTe₀_ne (funext hall)
    obtain ⟨n₀, hc₀⟩ := hex_n₀
    set c₀ : 𝕜 := T e₀ n₀
    let ι₀ : (Fin m → 𝕜) →ₗ[𝕜] (Fin (m + 1) → 𝕜) :=
      { toFun := fun u ↦ Fin.cons 0 u
        map_add' := fun u v ↦ by
          ext k
          exact Fin.cases (by simp) (fun j ↦ by simp) k
        map_smul' := fun c u ↦ by
          ext k
          exact Fin.cases (by simp) (fun j ↦ by simp) k }
    let T' : (Fin m → 𝕜) →ₗ[𝕜] (ℕ → 𝕜) :=
      { toFun := fun u n ↦ T (ι₀ u) n - (c₀⁻¹ * T (ι₀ u) n₀) * T e₀ n
        map_add' := fun u v ↦ by
          ext n
          simp only [map_add, Pi.add_apply]
          ring
        map_smul' := fun c u ↦ by
          ext n
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hT'_inj : Function.Injective T' := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      let a : 𝕜 := c₀⁻¹ * T (ι₀ u) n₀
      have hdiff : T (ι₀ u - a • e₀) = 0 := by
        ext n
        have hn := congrFun hu n
        simpa [T', a, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hn
      have hu_eq : ι₀ u = a • e₀ :=
        sub_eq_zero.mp (hT (hdiff.trans (map_zero T).symm))
      have ha0 : a = 0 := by
        have h0 := congrFun hu_eq 0
        simpa [ι₀, e₀] using h0.symm
      ext j
      have hj := congrFun hu_eq j.succ
      simpa [ι₀, ha0] using hj
    obtain ⟨I₀, hI₀⟩ := exists_comp_proj_bijective T' hT'_inj
    let I : Fin (m + 1) → ℕ := Fin.cons n₀ I₀
    let P : (Fin (m + 1) → 𝕜) →ₗ[𝕜] (Fin (m + 1) → 𝕜) :=
      { toFun := fun w k ↦ T w (I k)
        map_add' := fun u v ↦ by ext k; simp
        map_smul' := fun c u ↦ by ext k; simp }
    refine ⟨I, ?_⟩
    have hinjP : Function.Injective P := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hw_split : w = w 0 • e₀ + ι₀ (Fin.tail w) := by
        ext k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp [e₀, ι₀]
        · simp [e₀, ι₀, Fin.tail]
      have hw0 : T w n₀ = 0 := congrFun hw 0
      have hrel0 : w 0 * c₀ + T (ι₀ (Fin.tail w)) n₀ = 0 := by
        have h1 := congrFun (congrArg T hw_split) n₀
        rw [map_add, map_smul] at h1
        simpa [c₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw0] using h1.symm
      have ha_eq : c₀⁻¹ * T (ι₀ (Fin.tail w)) n₀ = -w 0 := by
        have h2 : T (ι₀ (Fin.tail w)) n₀ = -(w 0 * c₀) := eq_neg_of_add_eq_zero_right hrel0
        rw [h2]
        field_simp [hc₀]
      let P₀ : (Fin m → 𝕜) →ₗ[𝕜] (Fin m → 𝕜) :=
        { toFun := fun u j ↦ T' u (I₀ j)
          map_add' := fun u v ↦ by ext j; simp
          map_smul' := fun c u ↦ by ext j; simp }
      have hP₀_zero : P₀ (Fin.tail w) = 0 := by
        ext j
        have hj : T w (I₀ j) = 0 := congrFun hw j.succ
        change T (ι₀ (Fin.tail w)) (I₀ j) -
          (c₀⁻¹ * T (ι₀ (Fin.tail w)) n₀) * T e₀ (I₀ j) = 0
        rw [ha_eq]
        have h1 := congrFun (congrArg T hw_split) (I₀ j)
        rw [map_add, map_smul] at h1
        have h2 : w 0 * T e₀ (I₀ j) + T (ι₀ (Fin.tail w)) (I₀ j) = 0 := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj] using h1.symm
        calc T (ι₀ (Fin.tail w)) (I₀ j) - (-w 0) * T e₀ (I₀ j)
            = w 0 * T e₀ (I₀ j) + T (ι₀ (Fin.tail w)) (I₀ j) := by ring
          _ = 0 := h2
      have htail0 : Fin.tail w = 0 :=
        hI₀.1 (hP₀_zero.trans (map_zero P₀).symm)
      rw [htail0, map_zero] at hrel0
      have hw0_zero : w 0 = 0 := by
        have hm : w 0 * c₀ = 0 := by simpa using hrel0
        exact (mul_eq_zero.mp hm).resolve_right hc₀
      rw [hw_split, hw0_zero, htail0, zero_smul, map_zero, add_zero]
    exact ⟨hinjP, LinearMap.injective_iff_surjective.mp hinjP⟩

/-- Every `W : infiniteGrassmannian 𝕜 r` admits a coordinate chart tuple `I : Fin r → ℕ`. -/
theorem exists_isChartFor {𝕜 : Type*} [Field 𝕜] {r : ℕ}
    (W : infiniteGrassmannian 𝕜 r) :
    ∃ I : Fin r → ℕ, IsChartFor I W := by
  have : FiniteDimensional 𝕜 W.1 := .of_rank_eq_nat W.2
  have hfin : Module.finrank 𝕜 W.1 = r := Module.finrank_eq_of_rank_eq W.2
  let b : (Fin r → 𝕜) ≃ₗ[𝕜] W.1 := (Module.finBasisOfFinrankEq 𝕜 W.1 hfin).equivFun.symm
  let coeLin : (ℕ →₀ 𝕜) →ₗ[𝕜] (ℕ → 𝕜) :=
    { toFun := fun v n ↦ v n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T : (Fin r → 𝕜) →ₗ[𝕜] (ℕ → 𝕜) := coeLin.comp (W.1.subtype.comp b.toLinearMap)
  have hT_inj : Function.Injective T := fun u v huv ↦
    b.injective (Subtype.ext (DFunLike.ext_iff.mpr (congrFun huv)))
  obtain ⟨I, hI⟩ := exists_comp_proj_bijective T hT_inj
  refine ⟨I, ?_⟩
  have hcomp : ((coordProj 𝕜 I).comp W.1.subtype).comp b.toLinearMap =
      ({ toFun := fun u j ↦ T u (I j)
         map_add' := fun u v ↦ by ext j; simp
         map_smul' := fun c u ↦ by ext j; simp } : (Fin r → 𝕜) →ₗ[𝕜] (Fin r → 𝕜)) := by
    ext u j
    rfl
  have hbij_comp : Function.Bijective
      (((coordProj 𝕜 I).comp W.1.subtype) ∘ b) := by
    change Function.Bijective (((coordProj 𝕜 I).comp W.1.subtype).comp b.toLinearMap)
    rw [hcomp]
    exact hI
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := b.surjective x
    obtain ⟨v, rfl⟩ := b.surjective y
    exact congrArg b (hbij_comp.1 hxy)
  · obtain ⟨u, hu⟩ := hbij_comp.2 z
    exact ⟨b u, hu⟩

/-- Chosen coordinate chart tuple `Fin r → ℕ` at `W₀ : infiniteGrassmannian 𝕜 r`. -/
def chartIndices {𝕜 : Type*} [Field 𝕜] {r : ℕ} (W₀ : infiniteGrassmannian 𝕜 r) :
    Fin r → ℕ :=
  Classical.choose (exists_isChartFor W₀)

theorem isChartFor_chartIndices {𝕜 : Type*} [Field 𝕜] {r : ℕ}
    (W₀ : infiniteGrassmannian 𝕜 r) :
    IsChartFor (chartIndices W₀) W₀ :=
  Classical.choose_spec (exists_isChartFor W₀)

/-- `r × r` coordinate matrix `(coordinateInclusion N (f.1 i) (I j))_{j, i}` of a finite-stage
frame `f : finiteFullRankFrame 𝕜 r N` along `I : Fin r → ℕ`. -/
def frameChartMatrix {𝕜 : Type*} [Field 𝕜] {r N : ℕ} (I : Fin r → ℕ)
    (f : finiteFullRankFrame 𝕜 r N) : Matrix (Fin r) (Fin r) 𝕜 :=
  fun j i ↦ coordinateInclusion N (f.1 i) (I j)

private lemma continuous_frameChartMatrix {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    {r N : ℕ} (I : Fin r → ℕ) :
    Continuous (frameChartMatrix (𝕜 := 𝕜) (N := N) I) := by
  refine continuous_pi fun j ↦ continuous_pi fun i ↦ ?_
  by_cases hj : I j < N
  · have heq : (fun f : finiteFullRankFrame 𝕜 r N ↦ frameChartMatrix I f j i) =
        fun f ↦ f.1 i ⟨I j, hj⟩ := by
      funext f
      exact coordinateInclusion_apply_val (f.1 i) ⟨I j, hj⟩
    rw [heq]
    exact (continuous_apply (⟨I j, hj⟩ : Fin N)).comp
      ((continuous_apply i).comp continuous_subtype_val)
  · have hle : N ≤ I j := Nat.le_of_not_gt hj
    have heq : (fun f : finiteFullRankFrame 𝕜 r N ↦ frameChartMatrix I f j i) = fun _ ↦ 0 := by
      funext f
      exact coordinateInclusion_apply_of_le (f.1 i) hle
    rw [heq]
    exact continuous_const

private def frameBasisToInfinite {𝕜 : Type*} [Field 𝕜] {r N : ℕ}
    (f : finiteFullRankFrame 𝕜 r N) :
    Module.Basis (Fin r) 𝕜 (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)).1 := by
  let W := finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)
  let g : Fin r → ℕ →₀ 𝕜 := fun i ↦ coordinateInclusion N (f.1 i)
  have hg_mem : ∀ i, g i ∈ W.1 := fun i ↦ by
    rw [finiteGrassmannian.coe_toInfinite, finiteGrassmannian.coe_frameSpan]
    exact Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self i))
  let v : Fin r → W.1 := fun i ↦ ⟨g i, hg_mem i⟩
  have hv_li : LinearIndependent 𝕜 v := by
    have hgli : LinearIndependent 𝕜 g :=
      f.2.map' (coordinateInclusion N) (LinearMap.ker_eq_bot.mpr (coordinateInclusion_injective N))
    exact LinearIndependent.of_comp W.1.subtype hgli
  have hv_span : ⊤ ≤ Submodule.span 𝕜 (range v) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.map (coordinateInclusion N) (Submodule.span 𝕜 (range f.1)) := by
      simpa only [W, finiteGrassmannian.coe_toInfinite, finiteGrassmannian.coe_frameSpan] using hx
    rw [Submodule.mem_map] at hx'
    obtain ⟨u, hu, rfl⟩ := hx'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hu
    have hsum : (⟨coordinateInclusion N (∑ i, c i • f.1 i), hx⟩ : W.1) = ∑ i, c i • v i := by
      apply Subtype.ext
      simp [v, g, map_sum, map_smul]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Basis.mk hv_li hv_span

private lemma coordProj_comp_frameBasisToInfinite {𝕜 : Type*} [Field 𝕜] {r N : ℕ}
    (I : Fin r → ℕ) (f : finiteFullRankFrame 𝕜 r N) :
    ((coordProj 𝕜 I).comp
        (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)).1.subtype).comp
      (frameBasisToInfinite f).equivFun.symm.toLinearMap =
      Matrix.toLin' (frameChartMatrix I f) := by
  ext i j
  simp [frameBasisToInfinite, frameChartMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply]

private lemma toLin'_bijective_iff_isUnit {𝕜 : Type*} [Field 𝕜] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) 𝕜) :
    Function.Bijective (Matrix.toLin' M) ↔ IsUnit M := by
  constructor
  · intro hbij
    let e : (Fin r → 𝕜) ≃ₗ[𝕜] (Fin r → 𝕜) := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
    let Nmat : Matrix (Fin r) (Fin r) 𝕜 := LinearMap.toMatrix' e.symm.toLinearMap
    have hMN : M * Nmat = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      change (e.toLinearMap).comp (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)) = _
      rw [Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun v ↦ e.apply_symm_apply v
    have hNM : Nmat * M = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      change (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)).comp e.toLinearMap = _
      rw [Matrix.toLin'_toMatrix']
      exact LinearMap.ext fun v ↦ e.symm_apply_apply v
    exact ⟨⟨M, Nmat, hMN, hNM⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨Matrix.toLin' (↑u⁻¹ : Matrix (Fin r) (Fin r) 𝕜) y, ?_⟩⟩
    · have h := congrArg (Matrix.toLin' (↑u⁻¹ : Matrix (Fin r) (Fin r) 𝕜)) hxy
      have hmul : (↑u⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * u.val = 1 := Units.inv_mul u
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hmul,
        Matrix.toLin'_one] at h
      exact h
    · have hmul : u.val * (↑u⁻¹ : Matrix (Fin r) (Fin r) 𝕜) = 1 := Units.mul_inv u
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hmul, Matrix.toLin'_one,
        LinearMap.id_apply]

private lemma isChartFor_toInfinite_frameSpan_iff {𝕜 : Type*} [Field 𝕜] {r N : ℕ}
    (I : Fin r → ℕ) (f : finiteFullRankFrame 𝕜 r N) :
    IsChartFor I (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)) ↔
      IsUnit (frameChartMatrix I f) := by
  rw [← toLin'_bijective_iff_isUnit, ← coordProj_comp_frameBasisToInfinite I f]
  let eqv := (frameBasisToInfinite f).equivFun.symm.toEquiv
  exact ⟨fun h ↦ h.comp eqv.bijective, fun h ↦ by
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := eqv.surjective x
      obtain ⟨v, rfl⟩ := eqv.surjective y
      exact congrArg eqv (h.1 hxy)
    · obtain ⟨u, hu⟩ := h.2 z
      exact ⟨eqv u, hu⟩⟩

private lemma isOpen_setOf_isChartFor {𝕜 : Type*} [RCLike 𝕜] {r : ℕ} (I : Fin r → ℕ) :
    IsOpen {W : infiniteGrassmannian 𝕜 r | IsChartFor I W} := by
  rw [infiniteGrassmannian.isOpen_iff]
  intro N
  rw [← finiteGrassmannian.isQuotientMap_frameSpan.isOpen_preimage]
  have hset : (finiteGrassmannian.frameSpan ⁻¹'
      ((finiteGrassmannian.toInfinite : finiteGrassmannian 𝕜 r N → _) ⁻¹'
        {W | IsChartFor I W})) =
      {f : finiteFullRankFrame 𝕜 r N | IsUnit (frameChartMatrix I f)} := by
    ext f
    exact isChartFor_toInfinite_frameSpan_iff I f
  rw [hset]
  simp_rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact isOpen_ne.preimage (continuous_frameChartMatrix I).matrix_det

private lemma continuousOn_of_isOpen {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] {r : ℕ}
    {Z : Type*} [TopologicalSpace Z] {U : Set (infiniteGrassmannian 𝕜 r)} (hU : IsOpen U)
    {g : infiniteGrassmannian 𝕜 r → Z}
    (hstage : ∀ N : ℕ,
      ContinuousOn (g ∘ (finiteGrassmannian.toInfinite : finiteGrassmannian 𝕜 r N → _) ∘
          finiteGrassmannian.frameSpan)
        (((finiteGrassmannian.toInfinite : finiteGrassmannian 𝕜 r N → _) ∘
          finiteGrassmannian.frameSpan) ⁻¹' U)) :
    ContinuousOn g U := by
  rw [continuousOn_iff']
  intro V hV
  refine ⟨g ⁻¹' V ∩ U, ?_, by rw [Set.inter_assoc, Set.inter_self]⟩
  rw [infiniteGrassmannian.isOpen_iff]
  intro N
  rw [← finiteGrassmannian.isQuotientMap_frameSpan.isOpen_preimage]
  obtain ⟨W, hW, heq⟩ := continuousOn_iff'.mp (hstage N) V hV
  have hpre : finiteGrassmannian.frameSpan ⁻¹'
      ((finiteGrassmannian.toInfinite : finiteGrassmannian 𝕜 r N → _) ⁻¹' (g ⁻¹' V ∩ U)) =
      W ∩ (((finiteGrassmannian.toInfinite : finiteGrassmannian 𝕜 r N → _) ∘
        finiteGrassmannian.frameSpan) ⁻¹' U) := heq
  rw [hpre]
  exact hW.inter
    (finiteGrassmannian.isQuotientMap_frameSpan.isOpen_preimage.mpr (isOpen_iff.mp hU N))

/-- Continuous linear map constructor from `r × r` matrices over a complete field `𝕜`. -/
def matrixToCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (r : ℕ) :
    Matrix (Fin r) (Fin r) 𝕜 →L[𝕜] ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜)) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)

@[simp]
theorem matrixToCLM_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) 𝕜) (v : Fin r → 𝕜) :
    matrixToCLM 𝕜 r M v = Matrix.toLin' M v :=
  (rfl)

/-- **Universal rank-`r` tautological vector bundle** $\gamma_r^{\mathbb{K}}$ on
`TauCeti.infiniteGrassmannian 𝕜 r` over `[RCLike 𝕜]`. -/
def tautologicalCore (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) :
    TauCeti.FiniteRankBundleCore 𝕜 (infiniteGrassmannian 𝕜 r) where
  rank := r
  core :=
    { baseSet := fun W₀ ↦ {W | IsChartFor (chartIndices W₀) W}
      isOpen_baseSet := fun W₀ ↦ isOpen_setOf_isChartFor (chartIndices W₀)
      indexAt := id
      mem_baseSet_at := fun W₀ ↦ isChartFor_chartIndices W₀
      coordChange := fun W₁ W₂ W ↦
        @dite _ (IsChartFor (chartIndices W₁) W) (Classical.propDecidable _)
          (fun h₁ ↦
            LinearMap.toContinuousLinearMap
              (((coordProj 𝕜 (chartIndices W₂)).comp W.1.subtype).comp
                (LinearEquiv.ofBijective _ h₁).symm.toLinearMap))
          (fun _ ↦ 0)
      coordChange_self := fun W₁ W hW v ↦ by
        have h₁ : IsChartFor (chartIndices W₁) W := hW
        simp only [h₁, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
        exact (LinearEquiv.ofBijective _ h₁).apply_symm_apply v
      continuousOn_coordChange := fun W₁ W₂ ↦ by
        refine continuousOn_of_isOpen
          ((isOpen_setOf_isChartFor (chartIndices W₁)).inter
            (isOpen_setOf_isChartFor (chartIndices W₂)))
          fun N ↦ ?_
        let S : Set (finiteFullRankFrame 𝕜 r N) :=
          {f | IsUnit (frameChartMatrix (chartIndices W₁) f)}
        have hsub : (((finiteGrassmannian.toInfinite : finiteGrassmannian 𝕜 r N → _) ∘
            finiteGrassmannian.frameSpan) ⁻¹'
            ({W | IsChartFor (chartIndices W₁) W} ∩
              {W | IsChartFor (chartIndices W₂) W})) ⊆ S :=
          fun f hf ↦ (isChartFor_toInfinite_frameSpan_iff (chartIndices W₁) f).mp hf.1
        have hcontS : ContinuousOn
            (fun f : finiteFullRankFrame 𝕜 r N ↦
              matrixToCLM 𝕜 r
                (frameChartMatrix (chartIndices W₂) f *
                  (frameChartMatrix (chartIndices W₁) f)⁻¹)) S := by
          have hmul : Continuous fun p : Matrix (Fin r) (Fin r) 𝕜 × Matrix (Fin r) (Fin r) 𝕜 ↦
              p.1 * p.2 := continuous_fst.matrix_mul continuous_snd
          intro f hf
          have hinv : ContinuousAt Inv.inv (frameChartMatrix (chartIndices W₁) f) := by
            apply continuousAt_matrix_inv
            rw [Ring.inverse_eq_inv']
            exact continuousAt_inv₀
              (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hf))
          exact (matrixToCLM 𝕜 r).continuous.continuousAt.comp_continuousWithinAt
            (hmul.continuousAt.comp_continuousWithinAt
              (((continuous_frameChartMatrix (chartIndices W₂)).continuousAt.prodMk
                (hinv.comp (continuous_frameChartMatrix
                  (chartIndices W₁)).continuousAt)).continuousWithinAt))
        refine (hcontS.mono hsub).congr fun f hf ↦ ?_
        have h₁ : IsChartFor (chartIndices W₁)
            (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)) := hf.1
        have hu₁ : IsUnit (frameChartMatrix (chartIndices W₁) f) := hsub hf
        simp only [Function.comp_apply, h₁, ↓reduceDIte]
        ext v : 1
        let M₁ := frameChartMatrix (chartIndices W₁) f
        let M₂ := frameChartMatrix (chartIndices W₂) f
        let B := (frameBasisToInfinite f).equivFun.symm
        have hM₁_eq : ((coordProj 𝕜 (chartIndices W₁)).comp
            (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)).1.subtype).comp
            B.toLinearMap = Matrix.toLin' M₁ :=
          coordProj_comp_frameBasisToInfinite (chartIndices W₁) f
        have hM₂_eq : ((coordProj 𝕜 (chartIndices W₂)).comp
            (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)).1.subtype).comp
            B.toLinearMap = Matrix.toLin' M₂ :=
          coordProj_comp_frameBasisToInfinite (chartIndices W₂) f
        have hdet : IsUnit M₁.det := (Matrix.isUnit_iff_isUnit_det M₁).mp hu₁
        let c : Fin r → 𝕜 := Matrix.toLin' M₁⁻¹ v
        have hBc : ((coordProj 𝕜 (chartIndices W₁)).comp
            (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)).1.subtype) (B c) =
            v := by
          change (((coordProj 𝕜 (chartIndices W₁)).comp _).comp B.toLinearMap) c = v
          rw [hM₁_eq]
          change (Matrix.toLin' M₁) ((Matrix.toLin' M₁⁻¹) v) = v
          rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M₁ hdet,
            Matrix.toLin'_one, LinearMap.id_apply]
        have hsymm : (LinearEquiv.ofBijective _ h₁).symm v = B c := by
          apply (LinearEquiv.ofBijective _ h₁).injective
          rw [LinearEquiv.apply_symm_apply]
          exact hBc.symm
        change (((coordProj 𝕜 (chartIndices W₂)).comp _)
          ((LinearEquiv.ofBijective _ h₁).symm v)) = Matrix.toLin' (M₂ * M₁⁻¹) v
        rw [hsymm]
        change (((coordProj 𝕜 (chartIndices W₂)).comp _).comp B.toLinearMap) c = _
        rw [hM₂_eq, Matrix.toLin'_mul, LinearMap.comp_apply]
      coordChange_comp := fun W₁ W₂ W₃ W hW v ↦ by
        have h₁ : IsChartFor (chartIndices W₁) W := hW.1.1
        have h₂ : IsChartFor (chartIndices W₂) W := hW.1.2
        simp only [h₁, h₂, ↓reduceDIte, LinearMap.coe_toContinuousLinearMap',
          LinearMap.comp_apply]
        congr 2
        exact (LinearEquiv.ofBijective _ h₂).symm_apply_apply _ }
  indexAt_eq := fun _ ↦ rfl

end TautologicalCore

section Complexify

/-- $\mathbb{R}$-linear coordinate inclusion `(ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℂ)` via `Complex.ofReal`. -/
def realToComplexFinsupp : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℂ) where
  toFun := Finsupp.mapRange Complex.ofReal Complex.ofReal_zero
  map_add' x y := by ext n; simp
  map_smul' r x := by ext n; simp [Complex.ofReal_mul]

@[simp]
theorem realToComplexFinsupp_apply (v : ℕ →₀ ℝ) (n : ℕ) :
    realToComplexFinsupp v n = (v n : ℂ) :=
  (rfl)

/-- Extension of a real full-rank frame `f : finiteFullRankFrame ℝ r N` to a complex full-rank
frame `finiteFullRankFrame ℂ r N`. -/
def complexifyFrame {r N : ℕ} (f : finiteFullRankFrame ℝ r N) :
    finiteFullRankFrame ℂ r N :=
  ⟨fun i k ↦ (f.1 i k : ℂ), by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hre : ∑ j : Fin r, (c j).re • f.1 j = 0 := by
      ext k
      have hk := congrArg Complex.re (congrFun hc k)
      simpa [Finset.sum_apply, Complex.add_re, Complex.mul_re] using hk
    have him : ∑ j : Fin r, (c j).im • f.1 j = 0 := by
      ext k
      have hk := congrArg Complex.im (congrFun hc k)
      simpa [Finset.sum_apply, Complex.add_im, Complex.mul_im] using hk
    exact Complex.ext (Fintype.linearIndependent_iff.mp f.2 _ hre i)
      (Fintype.linearIndependent_iff.mp f.2 _ him i)⟩

private lemma continuous_complexifyFrame (r N : ℕ) :
    Continuous (complexifyFrame (r := r) (N := N)) :=
  Continuous.subtype_mk
    (continuous_pi fun i ↦ continuous_pi fun k ↦
      Complex.continuous_ofReal.comp
        ((continuous_apply k).comp ((continuous_apply i).comp continuous_subtype_val))) _

private lemma realToComplexFinsupp_coordinateInclusion {N : ℕ} (u : Fin N → ℝ) :
    realToComplexFinsupp (coordinateInclusion N u) =
      coordinateInclusion N (fun k ↦ (u k : ℂ)) := by
  ext n
  by_cases hn : n < N
  · rw [realToComplexFinsupp_apply, coordinateInclusion_apply_val u ⟨n, hn⟩,
      coordinateInclusion_apply_val (fun k : Fin N ↦ (u k : ℂ)) ⟨n, hn⟩]
  · have hle : N ≤ n := Nat.le_of_not_gt hn
    rw [realToComplexFinsupp_apply, coordinateInclusion_apply_of_le u hle,
      coordinateInclusion_apply_of_le (fun k : Fin N ↦ (u k : ℂ)) hle, Complex.ofReal_zero]

private lemma span_realToComplexFinsupp_toInfinite_frameSpan {r N : ℕ}
    (f : finiteFullRankFrame ℝ r N) :
    Submodule.span ℂ (realToComplexFinsupp ''
        ((finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)).1 : Set (ℕ →₀ ℝ))) =
      (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan (complexifyFrame f))).1 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rw [finiteGrassmannian.coe_toInfinite, finiteGrassmannian.coe_frameSpan,
      SetLike.mem_coe, Submodule.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    rw [map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, map_smul, realToComplexFinsupp_coordinateInclusion]
    have hsmul : (c i • coordinateInclusion N (fun k ↦ (f.1 i k : ℂ))) =
        ((c i : ℂ) • coordinateInclusion N ((complexifyFrame f).1 i)) := by
      ext n
      simp [complexifyFrame, Complex.real_smul]
    rw [hsmul, finiteGrassmannian.coe_toInfinite, finiteGrassmannian.coe_frameSpan]
    exact Submodule.smul_mem _ _
      (Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self i)))
  · rw [finiteGrassmannian.coe_toInfinite, finiteGrassmannian.coe_frameSpan,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨coordinateInclusion N (f.1 i), ?_, ?_⟩
    · rw [finiteGrassmannian.coe_toInfinite, finiteGrassmannian.coe_frameSpan]
      exact Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self i))
    · exact realToComplexFinsupp_coordinateInclusion (f.1 i)

private lemma rank_span_realToComplexFinsupp {r : ℕ} (W : infiniteGrassmannian ℝ r) :
    Module.rank ℂ (Submodule.span ℂ (realToComplexFinsupp '' (W.1 : Set (ℕ →₀ ℝ)))) = r := by
  obtain ⟨N, V, rfl⟩ := infiniteGrassmannian.exists_toInfinite_eq W
  obtain ⟨f, rfl⟩ := finiteGrassmannian.frameSpan_surjective V
  rw [span_realToComplexFinsupp_toInfinite_frameSpan]
  exact (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan (complexifyFrame f))).2

/-- **Continuous complexification map** $c_r \colon \mathrm{Gr}_r(\mathbb{R}^\infty) \to
\mathrm{Gr}_r(\mathbb{C}^\infty)$ sending $W \subset \mathbb{R}^{(\mathbb{N})}$ to
$\mathrm{span}_{\mathbb{C}}(W) \subset \mathbb{C}^{(\mathbb{N})}$. -/
def complexify (r : ℕ) : C(infiniteGrassmannian ℝ r, infiniteGrassmannian ℂ r) where
  toFun W :=
    ⟨Submodule.span ℂ (realToComplexFinsupp '' (W.1 : Set (ℕ →₀ ℝ))),
      rank_span_realToComplexFinsupp W⟩
  continuous_toFun := by
    rw [infiniteGrassmannian.continuous_iff]
    intro N
    rw [finiteGrassmannian.isQuotientMap_frameSpan.continuous_iff]
    have heq : (((fun W : infiniteGrassmannian ℝ r ↦
        (⟨Submodule.span ℂ (realToComplexFinsupp '' (W.1 : Set (ℕ →₀ ℝ))),
          rank_span_realToComplexFinsupp W⟩ : infiniteGrassmannian ℂ r)) ∘
        (finiteGrassmannian.toInfinite : finiteGrassmannian ℝ r N → _)) ∘
        finiteGrassmannian.frameSpan) =
        (finiteGrassmannian.toInfinite : finiteGrassmannian ℂ r N → _) ∘
          finiteGrassmannian.frameSpan ∘ complexifyFrame := by
      funext f
      exact Subtype.ext (span_realToComplexFinsupp_toInfinite_frameSpan f)
    rw [heq]
    exact finiteGrassmannian.continuous_toInfinite.comp
      (finiteGrassmannian.isQuotientMap_frameSpan.continuous.comp
        (continuous_complexifyFrame r N))

@[simp]
theorem complexify_toInfinite_frameSpan {r N : ℕ} (f : finiteFullRankFrame ℝ r N) :
    complexify r (finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan f)) =
      finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan (complexifyFrame f)) :=
  Subtype.ext (span_realToComplexFinsupp_toInfinite_frameSpan f)

end Complexify

end TauCeti.infiniteGrassmannian

/-! ### 2. Permutation Representation and Veronese Configuration Classifying Maps -/

namespace Bundle

/-- Canonical left permutation representation of `Equiv.Perm (Fin r)` on `Fin r → 𝕜` acting via
`σ⁻¹` (`(permRep 𝕜 r σ).val v i = v (σ⁻¹ i)`). -/
def permRep (𝕜 : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (r : ℕ) :
    Equiv.Perm (Fin r) →* ((Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜))ˣ where
  toFun σ :=
    { val := LinearMap.toContinuousLinearMap ⟨⟨fun v i ↦ v (σ⁻¹ i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      inv := LinearMap.toContinuousLinearMap ⟨⟨fun v i ↦ v (σ i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      val_inv := by ext v i; simp
      inv_val := by ext v i; simp }
  map_one' := by apply Units.ext; ext v i; simp
  map_mul' σ τ := by apply Units.ext; ext v i; simp [_root_.mul_inv_rev]

@[simp]
theorem permRep_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (v : Fin r → 𝕜) (i : Fin r) :
    (permRep 𝕜 r σ).val v i = v (σ⁻¹ i) :=
  (rfl)

end Bundle

namespace AlgebraicTopology

open TauCeti.infiniteGrassmannian PaperLib.Topology

/-- Ambient dimension `N = (2r + 1)^d` of the multivariate Veronese space for `r` points in
`ℝ^d`. -/
def veroneseDim (d r : ℕ) : ℕ :=
  Fintype.card (Fin d → Fin (2 * r + 1))

/-- Multivariate Veronese moment map $\mu_{d, r} \colon \mathbb{R}^d \to
\mathbb{R}^{(2r + 1)^d}$ enumerating all monic monomials $x_1^{a_1} \cdots x_d^{a_d}$ with
$0 \le a_s < 2r + 1$. -/
def veroneseMoment (d r : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin (veroneseDim d r) → ℝ :=
  fun m ↦ ∏ s : Fin d, (x s) ^ ((Fintype.equivFin (Fin d → Fin (2 * r + 1))).symm m s : ℕ)

theorem continuous_veroneseMoment (d r : ℕ) :
    Continuous (veroneseMoment d r) :=
  continuous_pi fun _ ↦ continuous_finsetProd _ fun s _ ↦
    ((continuous_apply s).comp (PiLp.continuous_ofLp 2 _)).pow _

private def boundedMonomialSpan (d k : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ
    {g | ∃ a : Fin d → ℕ, (∀ s, a s ≤ k) ∧ g = fun y ↦ ∏ s : Fin d, (y s) ^ (a s)}

private lemma boundedMonomialSpan_mono {d k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    boundedMonomialSpan d k₁ ≤ boundedMonomialSpan d k₂ :=
  Submodule.span_mono fun _ ⟨a, ha, hg⟩ ↦ ⟨a, fun s ↦ (ha s).trans hle, hg⟩

private lemma mul_coord_mem_boundedMonomialSpan {d k : ℕ} (s₀ : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : g ∈ boundedMonomialSpan d k) :
    (fun y ↦ y s₀ * g y) ∈ boundedMonomialSpan d (k + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, ha, rfl⟩
    apply Submodule.subset_span
    classical
    refine ⟨Function.update a s₀ (a s₀ + 1), fun s ↦ ?_, ?_⟩
    · by_cases hs : s = s₀
      · subst hs; simpa using ha s
      · rw [Function.update_of_ne hs]; exact (ha s).trans (Nat.le_succ k)
    · funext y
      dsimp only
      have hupd : (∏ s : Fin d, (y s) ^ (Function.update a s₀ (a s₀ + 1) s)) =
          y s₀ ^ (a s₀ + 1) * ∏ s ∈ Finset.univ.erase s₀, (y s) ^ (a s) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun s hs ↦ ?_
          have hne : s ≠ s₀ := Finset.ne_of_mem_erase hs
          simp [hne]
      have horig : (∏ s : Fin d, (y s) ^ (a s)) =
          y s₀ ^ (a s₀) * ∏ s ∈ Finset.univ.erase s₀, (y s) ^ (a s) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)).symm
      rw [hupd, horig, pow_succ']
      ring
  · have hz : (fun y : EuclideanSpace ℝ (Fin d) ↦
        y s₀ * (0 : EuclideanSpace ℝ (Fin d) → ℝ) y) = 0 := by
      funext y
      simp
    rw [hz]
    exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ ih₁ ih₂
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y s₀ * (f₁ + f₂) y) =
        (fun y ↦ y s₀ * f₁ y) + (fun y ↦ y s₀ * f₂ y) := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact Submodule.add_mem _ ih₁ ih₂
  · intro c f _ ih
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y s₀ * (c • f) y) =
        c • (fun y ↦ y s₀ * f y) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.smul_mem _ c ih

private lemma mul_sq_sub_mem_boundedMonomialSpan {d k : ℕ} (s₀ : Fin d) (b : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : g ∈ boundedMonomialSpan d k) :
    (fun y ↦ (y s₀ - b) ^ 2 * g y) ∈ boundedMonomialSpan d (k + 2) := by
  have hg1 : (fun y ↦ y s₀ * g y) ∈ boundedMonomialSpan d (k + 1) :=
    mul_coord_mem_boundedMonomialSpan s₀ hg
  have hg2 : (fun y ↦ y s₀ * (y s₀ * g y)) ∈ boundedMonomialSpan d (k + 2) :=
    mul_coord_mem_boundedMonomialSpan s₀ hg1
  have hg1' : (fun y ↦ y s₀ * g y) ∈ boundedMonomialSpan d (k + 2) :=
    boundedMonomialSpan_mono (Nat.le_succ (k + 1)) hg1
  have hg0' : g ∈ boundedMonomialSpan d (k + 2) :=
    boundedMonomialSpan_mono (by omega : k ≤ k + 2) hg
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (y s₀ - b) ^ 2 * g y) =
      (fun y ↦ y s₀ * (y s₀ * g y)) + (-2 * b) • (fun y ↦ y s₀ * g y) + (b ^ 2) • g := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.add_mem _ hg2 (Submodule.smul_mem _ _ hg1'))
    (Submodule.smul_mem _ _ hg0')

private lemma prod_distSq_mem_boundedMonomialSpan {d r : ℕ}
    (p : Fin r → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin r)) :
    (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∏ j ∈ S, ∑ s : Fin d, (y s - p j s) ^ 2) ∈ boundedMonomialSpan d (2 * S.card) := by
  classical
  induction S using Finset.induction with
  | empty =>
    apply Submodule.subset_span
    exact ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, by funext y; simp⟩
  | @insert j₀ S hj₀ ih =>
    rw [Finset.card_insert_of_notMem hj₀]
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∏ j ∈ insert j₀ S, ∑ s : Fin d, (y s - p j s) ^ 2) =
        ∑ s : Fin d, fun y ↦ (y s - p j₀ s) ^ 2 *
          ∏ j ∈ S, ∑ s' : Fin d, (y s' - p j s') ^ 2 := by
      funext y
      rw [Finset.prod_insert hj₀, Finset.sum_mul, Finset.sum_apply]
    have hdeg : 2 * (S.card + 1) = 2 * S.card + 2 := by ring
    rw [heq, hdeg]
    exact Submodule.sum_mem _ fun s _ ↦ mul_sq_sub_mem_boundedMonomialSpan s (p j₀ s) ih

/-- **Linear independence of Veronese configuration frames**: for every ordered configuration
`p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin r)`, the `r` vectors
`veroneseMoment d r (p i)` (`i : Fin r`) are linearly independent over `ℝ`. -/
theorem linearIndependent_veroneseMoment (d r : ℕ)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin r)) :
    LinearIndependent ℝ (fun i : Fin r ↦ veroneseMoment d r (p i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  let evalLin : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∑ i : Fin r, c i * g (p i)
      map_add' := fun g₁ g₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a g ↦ by simp [Finset.mul_sum, mul_left_comm] }
  have hle_ker : boundedMonomialSpan d (2 * r) ≤ LinearMap.ker evalLin := by
    rw [boundedMonomialSpan, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    let aFin : Fin d → Fin (2 * r + 1) := fun s ↦ ⟨a s, Nat.lt_succ_of_le (ha s)⟩
    let m : Fin (veroneseDim d r) := Fintype.equivFin (Fin d → Fin (2 * r + 1)) aFin
    have hm_eq : ∀ y : EuclideanSpace ℝ (Fin d),
        (∏ s : Fin d, (y s) ^ (a s)) = veroneseMoment d r y m := by
      intro y
      simp [veroneseMoment, m, aFin]
    change ∑ i : Fin r, c i * (∏ s : Fin d, (p i s) ^ (a s)) = 0
    simp_rw [hm_eq]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc m
  let S : Finset (Fin r) := Finset.univ.erase i₀
  let L : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∏ j ∈ S, ∑ s : Fin d, (y s - p j s) ^ 2
  have hS_le : 2 * S.card ≤ 2 * r := by
    have hcard : S.card ≤ Fintype.card (Fin r) := Finset.card_le_univ S
    rw [Fintype.card_fin] at hcard
    omega
  have hL_mem : L ∈ boundedMonomialSpan d (2 * r) :=
    boundedMonomialSpan_mono hS_le (prod_distSq_mem_boundedMonomialSpan p S)
  have hL_eval : evalLin L = 0 := hle_ker hL_mem
  change ∑ i : Fin r, c i * L (p i) = 0 at hL_eval
  rw [Finset.sum_eq_single i₀] at hL_eval
  · have hpos : 0 < L (p i₀) := by
      refine Finset.prod_pos fun j hj ↦ ?_
      have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      have hp_ne : p i₀ ≠ p j := p.injective.ne hj_ne.symm
      have hex_s : ∃ s : Fin d, p i₀ s ≠ p j s := by
        by_contra hall
        simp only [not_exists, not_ne_iff] at hall
        exact hp_ne (PiLp.ext hall)
      obtain ⟨s₀, hs₀⟩ := hex_s
      have hs₀_pos : 0 < (p i₀ s₀ - p j s₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs₀)
      exact Finset.sum_pos' (fun s _ ↦ sq_nonneg _) ⟨s₀, Finset.mem_univ s₀, hs₀_pos⟩
    exact (mul_eq_zero.mp hL_eval).resolve_right (ne_of_gt hpos)
  · intro i _ hi_ne
    have hi_mem : i ∈ S := Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
    have hLi : L (p i) = 0 :=
      Finset.prod_eq_zero hi_mem (by simp)
    rw [hLi, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ i₀) hnot

/-- Continuous Veronese full-rank frame associated with an ordered configuration
`p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin r)`. -/
def veroneseFrame (d r : ℕ) :
    C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin r),
      finiteFullRankFrame ℝ r (veroneseDim d r)) where
  toFun p := ⟨fun i ↦ veroneseMoment d r (p i), linearIndependent_veroneseMoment d r p⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦ (continuous_veroneseMoment d r).comp
        (OrderedConfigurationSpace.continuous_eval i)) _

private lemma frameSpan_veroneseFrame_smul (d r : ℕ) (σ : Equiv.Perm (Fin r))
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin r)) :
    finiteGrassmannian.frameSpan (veroneseFrame d r (σ • p)) =
      finiteGrassmannian.frameSpan (veroneseFrame d r p) := by
  apply Subtype.ext
  rw [finiteGrassmannian.coe_frameSpan, finiteGrassmannian.coe_frameSpan]
  congr 1
  ext v
  simp only [veroneseFrame, ContinuousMap.coe_mk, mem_range,
    OrderedConfigurationSpace.perm_smul_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ j, by simpa using hj⟩⟩

/-- **Multivariate Veronese classifying map**
$\chi_{d, r} \colon \mathrm{F}(\mathbb{R}^d, r)/\mathfrak{S}_r \to
\mathrm{Gr}_r(\mathbb{R}^\infty)$. -/
def veroneseClassifying (d r : ℕ) :
    C(UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin r),
      infiniteGrassmannian ℝ r) where
  toFun :=
    UnorderedConfigurationSpace.lift
      (fun p ↦ finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan (veroneseFrame d r p)))
      fun σ p ↦ congrArg finiteGrassmannian.toInfinite (frameSpan_veroneseFrame_smul d r σ p)
  continuous_toFun := by
    rw [UnorderedConfigurationSpace.isQuotientMap_mk.continuous_iff]
    exact (finiteGrassmannian.continuous_toInfinite.comp
      (finiteGrassmannian.isQuotientMap_frameSpan.continuous.comp
        (veroneseFrame d r).continuous)).congr fun p ↦
      (UnorderedConfigurationSpace.lift_mk _ _ p).symm

@[simp]
theorem veroneseClassifying_mk (d r : ℕ)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin r)) :
    veroneseClassifying d r (UnorderedConfigurationSpace.mk p) =
      finiteGrassmannian.toInfinite (finiteGrassmannian.frameSpan (veroneseFrame d r p)) :=
  UnorderedConfigurationSpace.lift_mk _ _ p

/-- **Canonical vector-bundle isomorphism $\chi_{d, r}^* \gamma_r^{\mathbb{R}} \cong
\xi_{\mathbb{R}^d, r}$** identifying the pullback of the universal tautological bundle along
`veroneseClassifying d r` with the permutation configuration bundle. -/
def veronesePullbackIso (d r : ℕ) :
    (tautologicalCore ℝ r).pullback (veroneseClassifying d r) ≅
      (UnorderedConfigurationSpace.isQuotientCoveringMap_mk
        (X := EuclideanSpace ℝ (Fin d)) (I := Fin r)).associatedFiniteRankBundle
        (Bundle.permRep ℝ r) := by
  let hq := UnorderedConfigurationSpace.isQuotientCoveringMap_mk
    (X := EuclideanSpace ℝ (Fin d)) (I := Fin r)
  let Eperm := hq.associatedFiniteRankBundle (Bundle.permRep ℝ r)
  let Epull := (tautologicalCore ℝ r).pullback (veroneseClassifying d r)
  let sec (b : UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) (Fin r)) :=
    hq.isLocalHomeomorph.localInverseAt (Function.surjInv hq.surjective b)
  let Φ : Eperm ⟶ Epull :=
    { operator := fun b₁ b₂ ↦
        { toFun := fun x ↦
            matrixToCLM ℝ r
              (frameChartMatrix (chartIndices (veroneseClassifying d r b₂))
                (veroneseFrame d r (sec b₁ x.1)))
          continuous_toFun :=
            (matrixToCLM ℝ r).continuous.comp
              ((continuous_frameChartMatrix
                (chartIndices (veroneseClassifying d r b₂))).comp
                ((veroneseFrame d r).continuous.comp
                  ((sec b₁).continuousOn.comp_continuous continuous_subtype_val
                    fun x ↦ x.2.1))) }
      compatible := fun b₁ b₁' b₂ b₂' x hb₁ hb₁' hb₂ hb₂' v ↦ by
        let p₁ := sec b₁ x
        let p₁' := sec b₁' x
        let g := hq.deckChange (Function.surjInv hq.surjective b₁)
          (Function.surjInv hq.surjective b₁') x
        have hg_smul : g • p₁ = p₁' := hq.deckChange_smul_localInverseAt ⟨hb₁, hb₁'⟩
        have hmk₁ : UnorderedConfigurationSpace.mk p₁ = x :=
          hq.isLocalHomeomorph.apply_localInverseAt_of_mem hb₁
        let w₁ : ℕ →₀ ℝ :=
          ∑ i : Fin r, v i • coordinateInclusion (veroneseDim d r) (veroneseMoment d r (p₁ i))
        have hw₁_mem : w₁ ∈ (veroneseClassifying d r x).1 := by
          rw [← hmk₁, veroneseClassifying_mk, finiteGrassmannian.coe_toInfinite,
            finiteGrassmannian.coe_frameSpan]
          refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
          exact Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self i))
        have hw_eq : (∑ i : Fin r, (Eperm.core.coordChange b₁ b₁' x v i) •
            coordinateInclusion (veroneseDim d r) (veroneseMoment d r (p₁' i))) = w₁ := by
          have hp₁'_eq : ∀ i, p₁' i = p₁ (g⁻¹ i) := fun i ↦ by
            rw [← hg_smul, OrderedConfigurationSpace.perm_smul_apply]
          simp_rw [hp₁'_eq]
          change ∑ i : Fin r, v (g⁻¹ i) •
            coordinateInclusion (veroneseDim d r) (veroneseMoment d r (p₁ (g⁻¹ i))) = _
          exact Equiv.sum_comp g⁻¹
            (fun i ↦ v i • coordinateInclusion (veroneseDim d r) (veroneseMoment d r (p₁ i)))
        have hop_eq : ∀ (I : Fin r → ℕ) (p : OrderedConfigurationSpace _ (Fin r))
            (u : Fin r → ℝ),
            matrixToCLM ℝ r (frameChartMatrix I (veroneseFrame d r p)) u =
              coordProj ℝ I (∑ i : Fin r,
                u i • coordinateInclusion (veroneseDim d r) (veroneseMoment d r (p i))) := by
          intro I p u
          ext j
          simp [matrixToCLM_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            frameChartMatrix, veroneseFrame, mul_comm]
        have hRHS : matrixToCLM ℝ r
            (frameChartMatrix (chartIndices (veroneseClassifying d r b₂'))
              (veroneseFrame d r p₁')) (Eperm.core.coordChange b₁ b₁' x v) =
            coordProj ℝ (chartIndices (veroneseClassifying d r b₂')) w₁ := by
          rw [hop_eq, hw_eq]
        have hLHS_in : matrixToCLM ℝ r
            (frameChartMatrix (chartIndices (veroneseClassifying d r b₂))
              (veroneseFrame d r p₁)) v =
            ((coordProj ℝ (chartIndices (veroneseClassifying d r b₂))).comp
              (veroneseClassifying d r x).1.subtype) ⟨w₁, hw₁_mem⟩ :=
          hop_eq _ p₁ v
        have hb₂_chart : IsChartFor (chartIndices (veroneseClassifying d r b₂))
            (veroneseClassifying d r x) := hb₂
        change (tautologicalCore ℝ r).core.coordChange (veroneseClassifying d r b₂)
            (veroneseClassifying d r b₂') (veroneseClassifying d r x)
            (matrixToCLM ℝ r (frameChartMatrix (chartIndices (veroneseClassifying d r b₂))
              (veroneseFrame d r p₁)) v) =
          matrixToCLM ℝ r (frameChartMatrix (chartIndices (veroneseClassifying d r b₂'))
            (veroneseFrame d r p₁')) (Eperm.core.coordChange b₁ b₁' x v)
        rw [hLHS_in, hRHS]
        dsimp only [tautologicalCore]
        simp only [hb₂_chart, ↓reduceDIte]
        let f₂ := (coordProj ℝ (chartIndices (veroneseClassifying d r b₂))).comp
          (veroneseClassifying d r x).1.subtype
        let e₂ : (veroneseClassifying d r x).1 ≃ₗ[ℝ] (Fin r → ℝ) :=
          LinearEquiv.ofBijective f₂ hb₂_chart
        have hinv : e₂.symm (f₂ ⟨w₁, hw₁_mem⟩) = ⟨w₁, hw₁_mem⟩ :=
          e₂.symm_apply_apply ⟨w₁, hw₁_mem⟩
        exact congrArg
          ((coordProj ℝ (chartIndices (veroneseClassifying d r b₂'))).comp
            (veroneseClassifying d r x).1.subtype) hinv }
  have hΦ_iso : IsIso Φ := by
    rw [TauCeti.FiniteRankBundleCore.isIso_iff_bijective]
    intro x
    rw [← TauCeti.FiniteRankBundleCore.operator_self Φ x]
    change Function.Bijective (Matrix.toLin'
      (frameChartMatrix (chartIndices (veroneseClassifying d r x))
        (veroneseFrame d r (sec x x))))
    rw [toLin'_bijective_iff_isUnit, ← isChartFor_toInfinite_frameSpan_iff]
    have hmk : UnorderedConfigurationSpace.mk (sec x x) = x :=
      hq.isLocalHomeomorph.apply_localInverseAt_of_mem (Eperm.mem_baseSet_self x)
    rw [← veroneseClassifying_mk d r (sec x x), hmk]
    exact isChartFor_chartIndices (veroneseClassifying d r x)
  exact (asIso Φ).symm

/-- Pullback of universal Stiefel–Whitney classes along `veroneseClassifying d r` recovers the
Stiefel–Whitney classes of $\xi_{\mathbb{R}^d, r}$. -/
@[megatheorem_corollary]
theorem bundleStiefelWhitney_veroneseClassifying (d r i : ℕ) :
    PaperLib.TopCat.modTwoCohomologyMap (TopCat.ofHom (veroneseClassifying d r)) i
        (bundleStiefelWhitney (tautologicalCore ℝ r) i) =
      bundleStiefelWhitney
        ((UnorderedConfigurationSpace.isQuotientCoveringMap_mk
          (X := EuclideanSpace ℝ (Fin d)) (I := Fin r)).associatedFiniteRankBundle
          (Bundle.permRep ℝ r)) i := by
  rw [← bundleStiefelWhitney_pullback]
  exact congrFun (bundleStiefelWhitney_eq_of_iso (veronesePullbackIso d r)) i

/-- Pullback of universal dual Stiefel–Whitney classes along `veroneseClassifying d r` recovers
the dual Stiefel–Whitney classes of $\xi_{\mathbb{R}^d, r}$. -/
@[megatheorem_corollary]
theorem bundleDualStiefelWhitney_veroneseClassifying (d r i : ℕ) :
    PaperLib.TopCat.modTwoCohomologyMap (TopCat.ofHom (veroneseClassifying d r)) i
        (bundleDualStiefelWhitney (tautologicalCore ℝ r) i) =
      bundleDualStiefelWhitney
        ((UnorderedConfigurationSpace.isQuotientCoveringMap_mk
          (X := EuclideanSpace ℝ (Fin d)) (I := Fin r)).associatedFiniteRankBundle
          (Bundle.permRep ℝ r)) i := by
  rw [← bundleDualStiefelWhitney_pullback]
  exact congrFun (bundleDualStiefelWhitney_eq_of_iso (veronesePullbackIso d r)) i

/-! ### 3. Planar Vandermonde Trivialization and Nullhomotopy ($d = 2$) -/

/-- Complex-number identification $\mathbb{R}^2 \to \mathbb{C}$,
$(x_0, x_1) \mapsto x_0 + i x_1$. -/
def planarComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨x 0, x 1⟩

theorem continuous_planarComplex : Continuous planarComplex :=
  (Complex.continuous_ofReal.comp ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)) |>.add
    ((Complex.continuous_ofReal.comp
      ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))).mul
      (continuous_const (y := Complex.I)))).congr fun x ↦ by
    apply Complex.ext <;> simp [planarComplex]

theorem planarComplex_injective : Function.Injective planarComplex := fun x y h ↦ by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma isUnit_vandermonde_transpose_planarComplex (r : ℕ)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r)) :
    IsUnit ((Matrix.vandermonde (fun i : Fin r ↦ planarComplex (p i)))ᵀ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero,
    Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : j ≠ i := ne_of_gt (Finset.mem_Ioi.mp hj)
  exact sub_ne_zero.mpr (planarComplex_injective.ne (p.injective.ne hij))

/-- **Planar Vandermonde trivialization** $\xi_{\mathbb{R}^2, r}^{\mathbb{C}} \cong
\underline{\mathbb{C}}^r$ over $\mathrm{F}(\mathbb{R}^2, r)/\mathfrak{S}_r$. -/
def planarComplexPermTrivialIso (r : ℕ) :
    (UnorderedConfigurationSpace.isQuotientCoveringMap_mk
      (X := EuclideanSpace ℝ (Fin 2)) (I := Fin r)).associatedFiniteRankBundle
      (Bundle.permRep ℂ r) ≅
    TauCeti.FiniteRankBundleCore.trivial ℂ
      (UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r)) r := by
  let hq := UnorderedConfigurationSpace.isQuotientCoveringMap_mk
    (X := EuclideanSpace ℝ (Fin 2)) (I := Fin r)
  let Eperm := hq.associatedFiniteRankBundle (Bundle.permRep ℂ r)
  let Etriv := TauCeti.FiniteRankBundleCore.trivial ℂ
    (UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r)) r
  let sec (b : UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r)) :=
    hq.isLocalHomeomorph.localInverseAt (Function.surjInv hq.surjective b)
  let vandMat (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r)) :
      Matrix (Fin r) (Fin r) ℂ :=
    (Matrix.vandermonde (fun i : Fin r ↦ planarComplex (p i)))ᵀ
  have hcont_vand : Continuous vandMat :=
    continuous_pi fun k ↦ continuous_pi fun i ↦
      (continuous_planarComplex.comp
        (OrderedConfigurationSpace.continuous_eval i)).pow (k : ℕ)
  let Ψ : Eperm ⟶ Etriv :=
    { operator := fun b₁ _ ↦
        { toFun := fun x ↦ matrixToCLM ℂ r (vandMat (sec b₁ x.1))
          continuous_toFun :=
            (matrixToCLM ℂ r).continuous.comp
              (hcont_vand.comp
                ((sec b₁).continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2.1)) }
      compatible := fun b₁ b₁' _ _ x hb₁ hb₁' _ _ v ↦ by
        let p₁ := sec b₁ x
        let p₁' := sec b₁' x
        let g := hq.deckChange (Function.surjInv hq.surjective b₁)
          (Function.surjInv hq.surjective b₁') x
        have hg_smul : g • p₁ = p₁' := hq.deckChange_smul_localInverseAt ⟨hb₁, hb₁'⟩
        have hp₁'_eq : ∀ i, p₁' i = p₁ (g⁻¹ i) := fun i ↦ by
          rw [← hg_smul, OrderedConfigurationSpace.perm_smul_apply]
        ext k
        change ∑ i : Fin r, (planarComplex (p₁ i)) ^ (k : ℕ) * v i =
          ∑ i : Fin r, (planarComplex (p₁' i)) ^ (k : ℕ) * v (g⁻¹ i)
        simp_rw [hp₁'_eq]
        exact (Equiv.sum_comp g⁻¹
          (fun i ↦ (planarComplex (p₁ i)) ^ (k : ℕ) * v i)).symm }
  have hΨ_iso : IsIso Ψ := by
    rw [TauCeti.FiniteRankBundleCore.isIso_iff_bijective]
    intro x
    rw [← TauCeti.FiniteRankBundleCore.operator_self Ψ x]
    change Function.Bijective (Matrix.toLin' (vandMat (sec x x)))
    rw [toLin'_bijective_iff_isUnit]
    exact isUnit_vandermonde_transpose_planarComplex r (sec x x)
  exact asIso Ψ

private def vandermondeHomotopyVec (r : ℕ) (t : unitInterval)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r)) (i : Fin r) :
    Fin (veroneseDim 2 r + r) → ℂ :=
  Fin.append
    (((1 - (t : ℝ) : ℝ) : ℂ) • fun m : Fin (veroneseDim 2 r) ↦ (veroneseMoment 2 r (p i) m : ℂ))
    (((t : ℝ) : ℂ) • fun k : Fin r ↦ (planarComplex (p i)) ^ (k : ℕ))

private lemma linearIndependent_vandermondeHomotopyVec (r : ℕ) (t : unitInterval)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r)) :
    LinearIndependent ℂ (vandermondeHomotopyVec r t p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_cases ht0 : (t : ℝ) = 0
  · have hfirst : ∑ j : Fin r, c j • (complexifyFrame (veroneseFrame 2 r p)).1 j = 0 := by
      ext m
      have hm := congrFun hc (Fin.castAdd r m)
      simpa [vandermondeHomotopyVec, Fin.append_left, ht0, Finset.sum_apply,
        complexifyFrame, veroneseFrame] using hm
    exact Fintype.linearIndependent_iff.mp (complexifyFrame (veroneseFrame 2 r p)).2 c hfirst
  · have htC : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    let M := (Matrix.vandermonde (fun j : Fin r ↦ planarComplex (p j)))ᵀ
    have hMc : Matrix.toLin' M c = 0 := by
      ext k
      have hk := congrFun hc (Fin.natAdd (veroneseDim 2 r) k)
      simp only [vandermondeHomotopyVec, Finset.sum_apply, Pi.smul_apply, Fin.append_right,
        smul_eq_mul, Pi.zero_apply] at hk
      have hmul : ((t : ℝ) : ℂ) * (∑ j : Fin r, (planarComplex (p j)) ^ (k : ℕ) * c j) = 0 := by
        calc ((t : ℝ) : ℂ) * (∑ j : Fin r, (planarComplex (p j)) ^ (k : ℕ) * c j)
            = ∑ j : Fin r, c j * (((t : ℝ) : ℂ) * (planarComplex (p j)) ^ (k : ℕ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := hk
      have hsum0 := (mul_eq_zero.mp hmul).resolve_left htC
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.vandermonde] using hsum0
    have hbij : Function.Bijective (Matrix.toLin' M) :=
      (toLin'_bijective_iff_isUnit M).mpr (isUnit_vandermonde_transpose_planarComplex r p)
    have hc_eq : c = 0 := hbij.1 (hMc.trans (map_zero (Matrix.toLin' M)).symm)
    intro i
    exact congrFun hc_eq i

private def vandermondeHomotopyFrame (r : ℕ) :
    C(unitInterval × OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r),
      finiteFullRankFrame ℂ r (veroneseDim 2 r + r)) where
  toFun q := ⟨vandermondeHomotopyVec r q.1 q.2, linearIndependent_vandermondeHomotopyVec r q.1 q.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun idx ↦ ?_) _
    refine Fin.addCases (fun m ↦ ?_) (fun k ↦ ?_) idx
    · exact ((Complex.continuous_ofReal.comp
        ((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp
          ((continuous_apply m).comp ((continuous_veroneseMoment 2 r).comp
            ((OrderedConfigurationSpace.continuous_eval i).comp continuous_snd))))).congr fun a ↦ by
        simp [vandermondeHomotopyVec, Fin.append_left]
    · exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_planarComplex.comp
          ((OrderedConfigurationSpace.continuous_eval i).comp continuous_snd)).pow (k : ℕ))).congr
        fun a ↦ by simp [vandermondeHomotopyVec, Fin.append_right]

private def vandermondeConstPlane (r : ℕ) :
    finiteGrassmannian ℂ r (veroneseDim 2 r + r) :=
  finiteGrassmannian.frameSpan
    ⟨fun k : Fin r ↦ Fin.append (0 : Fin (veroneseDim 2 r) → ℂ) (Pi.single k (1 : ℂ)), by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hk := congrFun hc (Fin.natAdd (veroneseDim 2 r) k)
      simpa [Finset.sum_apply, Fin.append_right, Pi.single_apply] using hk⟩

/-- **Planar Vandermonde nullhomotopy**: on $\mathrm{F}(\mathbb{R}^2, r)/\mathfrak{S}_r$, the
complexified Veronese classifying map `(complexify r).comp (veroneseClassifying 2 r)` is homotopic
to a constant map into $\mathrm{Gr}_r(\mathbb{C}^\infty)$. -/
theorem homotopic_complexify_veroneseClassifying_two (r : ℕ) :
    ∃ W₀ : infiniteGrassmannian ℂ r,
      ContinuousMap.Homotopic
        ((complexify r).comp (veroneseClassifying 2 r))
        (ContinuousMap.const _ W₀) := by
  let N := veroneseDim 2 r
  let W₀ : infiniteGrassmannian ℂ r := finiteGrassmannian.toInfinite (vandermondeConstPlane r)
  refine ⟨W₀, ?_⟩
  let hqProd : IsQuotientMap
      (Prod.map (id : unitInterval → unitInterval)
        (UnorderedConfigurationSpace.mk :
          OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r) → _)) :=
    ((IsOpenQuotientMap.id (X := unitInterval)).prodMap
      UnorderedConfigurationSpace.isOpenQuotientMap_mk).isQuotientMap
  let upMap : C(unitInterval × OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r),
      infiniteGrassmannian ℂ r) :=
    { toFun := fun q ↦
        finiteGrassmannian.toInfinite
          (finiteGrassmannian.frameSpan (vandermondeHomotopyFrame r q))
      continuous_toFun :=
        finiteGrassmannian.continuous_toInfinite.comp
          (finiteGrassmannian.isQuotientMap_frameSpan.continuous.comp
            (vandermondeHomotopyFrame r).continuous) }
  have hsmul_up : ∀ (t : unitInterval) (σ : Equiv.Perm (Fin r))
      (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r)),
      upMap (t, σ • p) = upMap (t, p) := by
    intro t σ p
    refine congrArg finiteGrassmannian.toInfinite (Subtype.ext ?_)
    rw [finiteGrassmannian.coe_frameSpan, finiteGrassmannian.coe_frameSpan]
    congr 1
    ext v
    simp only [vandermondeHomotopyFrame, ContinuousMap.coe_mk, vandermondeHomotopyVec, mem_range,
      OrderedConfigurationSpace.perm_smul_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ j, by simpa using hj⟩⟩
  let Hmap : C(unitInterval ×
      UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r),
      infiniteGrassmannian ℂ r) :=
    { toFun := fun q ↦
        UnorderedConfigurationSpace.lift (fun p ↦ upMap (q.1, p)) (hsmul_up q.1) q.2
      continuous_toFun :=
        hqProd.continuous_iff.mpr
          (upMap.continuous.congr fun ⟨t, p⟩ ↦
            (UnorderedConfigurationSpace.lift_mk (fun p ↦ upMap (t, p))
              (hsmul_up t) p).symm) }
  refine ⟨{ toContinuousMap := Hmap
            map_zero_left := fun b ↦ ?_
            map_one_left := fun b ↦ ?_ }⟩
  · obtain ⟨p, rfl⟩ := UnorderedConfigurationSpace.mk_surjective b
    change Hmap (0, UnorderedConfigurationSpace.mk p) =
      complexify r (veroneseClassifying 2 r _)
    have hH0 : Hmap (0, UnorderedConfigurationSpace.mk p) = upMap (0, p) :=
      UnorderedConfigurationSpace.lift_mk (fun p ↦ upMap (0, p)) (hsmul_up 0) p
    rw [hH0, veroneseClassifying_mk, complexify_toInfinite_frameSpan]
    apply Subtype.ext
    change ((finiteGrassmannian.frameSpan (vandermondeHomotopyFrame r (0, p))).toInfinite).1 = _
    rw [finiteGrassmannian.coe_toInfinite, finiteGrassmannian.coe_toInfinite,
      finiteGrassmannian.coe_frameSpan, finiteGrassmannian.coe_frameSpan,
      Submodule.map_span, Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_image, mem_range, exists_exists_eq_and]
    have hcoord : ∀ i : Fin r,
        coordinateInclusion (N + r) ((vandermondeHomotopyFrame r (0, p)).1 i) =
          coordinateInclusion N ((complexifyFrame (veroneseFrame 2 r p)).1 i) := fun i ↦ by
      ext n
      by_cases hn1 : n < N
      · have hn2 : n < N + r := by omega
        have hidx : (⟨n, hn2⟩ : Fin (N + r)) = Fin.castAdd r ⟨n, hn1⟩ := rfl
        rw [coordinateInclusion_apply_val _ ⟨n, hn2⟩, coordinateInclusion_apply_val _ ⟨n, hn1⟩,
          hidx]
        change vandermondeHomotopyVec r 0 p i (Fin.castAdd r ⟨n, hn1⟩) = _
        unfold vandermondeHomotopyVec
        rw [Fin.append_left]
        simp [complexifyFrame, veroneseFrame]
      · by_cases hn2 : n < N + r
        · have hge : N ≤ n := Nat.le_of_not_gt hn1
          have hidx : (⟨n, hn2⟩ : Fin (N + r)) = Fin.natAdd N ⟨n - N, by omega⟩ :=
            Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
          rw [coordinateInclusion_apply_val _ ⟨n, hn2⟩, coordinateInclusion_apply_of_le _ hge,
            hidx]
          change vandermondeHomotopyVec r 0 p i (Fin.natAdd N ⟨n - N, by omega⟩) = 0
          unfold vandermondeHomotopyVec
          rw [Fin.append_right]
          simp
        · have hge1 : N ≤ n := Nat.le_of_not_gt hn1
          have hge2 : N + r ≤ n := Nat.le_of_not_gt hn2
          rw [coordinateInclusion_apply_of_le _ hge2, coordinateInclusion_apply_of_le _ hge1]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hcoord i).symm.trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hcoord i).trans hi⟩⟩
  · obtain ⟨p, rfl⟩ := UnorderedConfigurationSpace.mk_surjective b
    change Hmap (1, UnorderedConfigurationSpace.mk p) = W₀
    have hH1 : Hmap (1, UnorderedConfigurationSpace.mk p) = upMap (1, p) :=
      UnorderedConfigurationSpace.lift_mk (fun p ↦ upMap (1, p)) (hsmul_up 1) p
    rw [hH1]
    refine congrArg finiteGrassmannian.toInfinite (Subtype.ext ?_)
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [finiteGrassmannian.coe_frameSpan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hvec : (vandermondeHomotopyFrame r (1, p)).1 i =
          ∑ k : Fin r, ((planarComplex (p i)) ^ (k : ℕ)) •
            Fin.append (0 : Fin N → ℂ) (Pi.single k (1 : ℂ)) := by
        ext idx
        refine Fin.addCases (fun m ↦ ?_) (fun k ↦ ?_) idx
        · simp [N, vandermondeHomotopyFrame, vandermondeHomotopyVec, Fin.append_left]
        · simp [N, vandermondeHomotopyFrame, vandermondeHomotopyVec, Fin.append_right,
            Pi.single_apply]
      rw [hvec]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      rw [vandermondeConstPlane, finiteGrassmannian.coe_frameSpan]
      exact Submodule.subset_span ⟨k, rfl⟩
    · exact (finiteGrassmannian.frameSpan (vandermondeHomotopyFrame r (1, p))).2.trans
        (vandermondeConstPlane r).2.symm

/-- **Positive-degree cohomology vanishing of $c_r \circ \chi_{2, r}$**: for every commutative
ring `K` and every positive degree `k ≥ 1`, pullback along `(complexify r).comp
(veroneseClassifying 2 r)` vanishes on singular cohomology with coefficients in `K`. -/
theorem singularCohomologyMap_complexify_veroneseClassifying_two_eq_zero
    (K : Type) [CommRing K] (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    TopCat.singularCohomologyMap
        (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        (TopCat.ofHom ((complexify r).comp (veroneseClassifying 2 r))) k = 0 := by
  obtain ⟨W₀, ⟨H⟩⟩ := homotopic_complexify_veroneseClassifying_two r
  let X := TopCat.of (UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin r))
  let Y := TopCat.of (infiniteGrassmannian ℂ r)
  have hH := TopCat.Homotopy.congr_singularCohomologyMap
    (X := X) (Y := Y)
    (f := TopCat.ofHom ((complexify r).comp (veroneseClassifying 2 r)))
    (g := TopCat.ofHom (ContinuousMap.const _ W₀))
    H (ModuleCat.of K K) K (ModuleCat.of K K) k
  rw [hH]
  let toPt : X ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let fromPt : TopCat.of PUnit.{1} ⟶ Y := TopCat.ofHom (ContinuousMap.const PUnit.{1} W₀)
  have hfac : (TopCat.ofHom (ContinuousMap.const _ W₀) : X ⟶ Y) = toPt ≫ fromPt := rfl
  rw [hfac, TopCat.singularCohomologyMap_comp]
  have hzero : IsZero ((TopCat.of PUnit.{1}).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) k) :=
    TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _ (Nat.ne_of_gt hk)
  have hfrom0 : TopCat.singularCohomologyMap
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) fromPt k = 0 :=
    hzero.eq_of_tgt _ _
  rw [hfrom0, Limits.zero_comp]

end AlgebraicTopology

end
