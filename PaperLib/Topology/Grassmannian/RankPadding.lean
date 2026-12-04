module

public import PaperLib.Topology.Grassmannian.PrincipalOrbit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rank-Padding Embedding on Finite Grassmannians

Over a field `𝕜`, this module defines the **rank-padding embedding**
`Grassmannian.padToRank : TauCeti.finiteGrassmannian 𝕜 k N → TauCeti.finiteGrassmannian 𝕜 r (N + r)`
for `k ≤ r`, which places a `k`-plane `V ⊆ 𝕜^N` in the first `N` coordinates, adjoins `r - k`
free coordinates in `[N, N + (r - k))`, and pads the final `k` coordinates `[N + (r - k), N + r)`
with zeros.

Over `𝕜` satisfying `RCLike 𝕜` (`ℝ` or `ℂ`), we prove the exact principal-cosine and
ascending-principal-angle spectrum of any rank-padded pair `(padToRank hkr V, padToRank hlr W)`:
it consists of `r - max k l` zeros, the `min k l` ascending principal angles of `(V, W)`, and
`|k - l|` copies of `π / 2` (Ye and Lim, 2016). Consequently, summing any function `f : ℝ → ℝ`
with `f 0 = 0` over the `r` ascending principal angles of the padded pair equals the sum over the
`min k l` principal angles of `(V, W)` plus `|k - l| * f (π / 2)`.

## Main declarations

* `Grassmannian.padToRank`, `Grassmannian.mem_padToRank_iff`
* `Grassmannian.principalCosines_padToRank`
* `Grassmannian.ascendingPrincipalAngles_padToRank`
* `Grassmannian.sum_comp_ascendingPrincipalAngles_padToRank`
-/

public section

open Module Set TauCeti TauCeti.finiteGrassmannian
open scoped InnerProductSpace Matrix

namespace Grassmannian

section FieldPad

variable {𝕜 : Type*} [Field 𝕜]

private def padToRankSubmodule {k N r : ℕ} (V : Submodule 𝕜 (Fin N → 𝕜)) :
    Submodule 𝕜 (Fin (N + r) → 𝕜) where
  carrier :=
    {v | (fun i : Fin N ↦ v ⟨i.1, by omega⟩) ∈ V ∧
      ∀ j : Fin r, r - k ≤ j.1 → v ⟨N + j.1, by omega⟩ = 0}
  add_mem' {x y} hx hy := ⟨V.add_mem hx.1 hy.1, fun j hj ↦ by simp [hx.2 j hj, hy.2 j hj]⟩
  zero_mem' := ⟨V.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c {x} hx := ⟨V.smul_mem c hx.1, fun j hj ↦ by simp [hx.2 j hj]⟩

private def padToRankEquiv {k N r : ℕ} (hkr : k ≤ r) (V : Submodule 𝕜 (Fin N → 𝕜)) :
    padToRankSubmodule (k := k) (r := r) V ≃ₗ[𝕜] V × (Fin (r - k) → 𝕜) where
  toFun v :=
    (⟨fun i : Fin N ↦ v.1 ⟨i.1, by omega⟩, v.2.1⟩,
      fun j : Fin (r - k) ↦ v.1 ⟨N + j.1, by omega⟩)
  invFun p :=
    ⟨fun t : Fin (N + r) ↦
      if ht₁ : t.1 < N then p.1.1 ⟨t.1, ht₁⟩
      else if ht₂ : t.1 - N < r - k then p.2 ⟨t.1 - N, ht₂⟩
      else 0,
      ⟨by
        convert p.1.2 using 1
        ext i
        simp [i.2],
       fun j hj ↦ by
        have h1 : ¬(N + j.1 < N) := by omega
        have h2 : ¬(j.1 < r - k) := by omega
        simp [h1, h2]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    refine Subtype.ext ?_
    ext t
    dsimp only
    split_ifs with ht₁ ht₂
    · rfl
    · exact congrArg v.1 (Fin.ext (by dsimp only; omega))
    · have hj : r - k ≤ t.1 - N := by omega
      have h0 := v.2.2 ⟨t.1 - N, by omega⟩ hj
      have heq : (⟨N + (t.1 - N), by omega⟩ : Fin (N + r)) = t :=
        Fin.ext (by dsimp only; omega)
      rw [heq] at h0
      exact h0.symm
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · ext i
      simp [i.2]
    · ext j
      have h1 : ¬(N + j.1 < N) := by omega
      have h2 : N + j.1 - N < r - k := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

/-- Rank-padding embedding `Gr_k(𝕜^N) → Gr_r(𝕜^(N + r))` for `k ≤ r`: places `V` in the first
`N` coordinates, adjoins `r - k` free coordinates in `[N, N + (r - k))`, and pads the remaining
`k` coordinates `[N + (r - k), N + r)` with zeros. -/
def padToRank {k N r : ℕ} (hkr : k ≤ r) (V : finiteGrassmannian 𝕜 k N) :
    finiteGrassmannian 𝕜 r (N + r) :=
  ⟨padToRankSubmodule (k := k) (r := r) V.1, by
    rw [(padToRankEquiv hkr V.1).finrank_eq, Module.finrank_prod, V.2, Module.finrank_fin_fun]
    omega⟩

/-- Membership characterization for `padToRank`. -/
@[simp]
theorem mem_padToRank_iff {k N r : ℕ} (hkr : k ≤ r) (V : finiteGrassmannian 𝕜 k N)
    (v : Fin (N + r) → 𝕜) :
    v ∈ (padToRank hkr V).1 ↔
      (fun i : Fin N ↦ v ⟨i.1, by omega⟩) ∈ V.1 ∧
        ∀ j : Fin r, r - k ≤ j.1 → v ⟨N + j.1, by omega⟩ = 0 := Iff.rfl

end FieldPad

section SpectralPad

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def embedLeft (N r : ℕ) :
    EuclideanSpace 𝕜 (Fin N) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (N + r)) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun t : Fin (N + r) ↦
        if ht : t.1 < N then x ⟨t.1, ht⟩ else 0)
      map_add' := fun x y ↦ by
        ext t; by_cases ht : t.1 < N <;> simp [ht]
      map_smul' := fun c x ↦ by
        ext t; by_cases ht : t.1 < N <;> simp [ht] }
  norm_map' x := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsq : ‖WithLp.toLp 2 (fun t : Fin (N + r) ↦
        if ht : t.1 < N then x ⟨t.1, ht⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      have hL : ∑ i : Fin N, ‖(WithLp.toLp 2 (fun t : Fin (N + r) ↦
          if ht : t.1 < N then x ⟨t.1, ht⟩ else 0)) (Fin.castAdd r i)‖ ^ 2 =
          ∑ i : Fin N, ‖x i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      have hR : ∑ j : Fin r, ‖(WithLp.toLp 2 (fun t : Fin (N + r) ↦
          if ht : t.1 < N then x ⟨t.1, ht⟩ else 0)) (Fin.natAdd N j)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp
      rw [hL, hR, add_zero]
    have h1 : 0 ≤ ‖WithLp.toLp 2 (fun t : Fin (N + r) ↦
        if ht : t.1 < N then x ⟨t.1, ht⟩ else 0)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

private lemma embedLeft_apply {N r : ℕ} (x : EuclideanSpace 𝕜 (Fin N)) (t : Fin (N + r)) :
    embedLeft (𝕜 := 𝕜) N r x t = if ht : t.1 < N then x ⟨t.1, ht⟩ else 0 := rfl

private lemma mem_toEuclidean_padToRank_iff {k N r : ℕ} (hkr : k ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (u : EuclideanSpace 𝕜 (Fin (N + r))) :
    u ∈ (padToRank hkr V).toEuclidean ↔
      WithLp.toLp 2 (fun i : Fin N ↦ u ⟨i.1, by omega⟩) ∈ V.toEuclidean ∧
        ∀ j : Fin r, r - k ≤ j.1 → u ⟨N + j.1, by omega⟩ = 0 := by
  rw [TauCeti.finiteGrassmannian.mem_toEuclidean, TauCeti.finiteGrassmannian.mem_toEuclidean,
    mem_padToRank_iff]

private lemma starProjection_padToRank_apply {k N r : ℕ} (hkr : k ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (u : EuclideanSpace 𝕜 (Fin (N + r))) (t : Fin (N + r)) :
    ((padToRank hkr V).toEuclidean.starProjection u) t =
      if ht : t.1 < N then
        V.toEuclidean.starProjection (WithLp.toLp 2 (fun i : Fin N ↦ u ⟨i.1, by omega⟩)) ⟨t.1, ht⟩
      else if t.1 - N < r - k then u t else 0 := by
  let uL : EuclideanSpace 𝕜 (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ u ⟨i.1, by omega⟩)
  let pL : EuclideanSpace 𝕜 (Fin N) := V.toEuclidean.starProjection uL
  let y : EuclideanSpace 𝕜 (Fin (N + r)) :=
    WithLp.toLp 2 (fun s : Fin (N + r) ↦
      if hs : s.1 < N then pL ⟨s.1, hs⟩
      else if s.1 - N < r - k then u s else 0)
  have hy_mem : y ∈ (padToRank hkr V).toEuclidean := by
    rw [mem_toEuclidean_padToRank_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have heq : WithLp.toLp 2 (fun i : Fin N ↦ y ⟨i.1, by omega⟩) = pL := by
        ext i
        simp [y, i.2]
      rw [heq]
      exact V.toEuclidean.starProjection_apply_mem uL
    · have h1 : ¬(N + j.1 < N) := by omega
      have h2 : ¬(j.1 < r - k) := by omega
      simp [y, h1, h2]
  have hy_orth : u - y ∈ (padToRank hkr V).toEuclideanᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [mem_toEuclidean_padToRank_iff] at hw
    let wL : EuclideanSpace 𝕜 (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ w ⟨i.1, by omega⟩)
    rw [PiLp.inner_apply, Fin.sum_univ_add]
    have hleft : ∑ i : Fin N, inner 𝕜 (w (Fin.castAdd r i)) ((u - y) (Fin.castAdd r i)) = 0 := by
      have h1 : ∑ i : Fin N, inner 𝕜 (w (Fin.castAdd r i)) ((u - y) (Fin.castAdd r i)) =
          ⟪wL, uL - pL⟫_𝕜 := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast : Fin.castAdd r i = (⟨i.1, by omega⟩ : Fin (N + r)) := Fin.ext rfl
        rw [hcast]
        simp [wL, uL, y, i.2]
      rw [h1]
      exact (Submodule.mem_orthogonal _ _).mp
        (Submodule.sub_starProjection_mem_orthogonal uL) wL hw.1
    have hright : ∑ j : Fin r, inner 𝕜 (w (Fin.natAdd N j)) ((u - y) (Fin.natAdd N j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnat : Fin.natAdd N j = (⟨N + j.1, by omega⟩ : Fin (N + r)) := Fin.ext rfl
      by_cases hj : j.1 < r - k
      · have hsub : (u - y) (Fin.natAdd N j) = 0 := by
          have h1 : ¬(N + j.1 < N) := by omega
          rw [hnat]
          simp [y, h1, hj]
        rw [hsub, inner_zero_right]
      · have hw0 : w (Fin.natAdd N j) = 0 := by
          rw [hnat]
          exact hw.2 j (by omega)
        rw [hw0, inner_zero_left]
    rw [hleft, hright, add_zero]
  have hy_eq : (padToRank hkr V).toEuclidean.starProjection u = y := by
    have hproj0 : (padToRank hkr V).toEuclidean.starProjection (u - y) = 0 := by
      apply ext_inner_left 𝕜
      intro z
      rw [inner_zero_right, ← Submodule.inner_starProjection_left_eq_right]
      exact (Submodule.mem_orthogonal _ _).mp hy_orth _
        ((padToRank hkr V).toEuclidean.starProjection_apply_mem z)
    have hsum : u = y + (u - y) := (add_sub_cancel y u).symm
    conv_lhs => rw [hsum]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hy_mem, hproj0, add_zero]
  rw [hy_eq]

private lemma cosThetaMap_padToRank_apply {k l N r : ℕ} (hkr : k ≤ r) (hlr : l ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N)
    (u : EuclideanSpace 𝕜 (Fin (N + r))) (t : Fin (N + r)) :
    ((padToRank hkr V).toEuclidean.cosThetaMap (padToRank hlr W).toEuclidean u) t =
      if ht : t.1 < N then
        (V.toEuclidean.cosThetaMap W.toEuclidean
          (WithLp.toLp 2 (fun i : Fin N ↦ u ⟨i.1, by omega⟩))) ⟨t.1, ht⟩
      else if t.1 - N < r - max k l then u t else 0 := by
  rw [Submodule.cosThetaMap_apply, starProjection_padToRank_apply]
  by_cases ht : t.1 < N
  · simp only [ht, ↓reduceDIte]
    rw [Submodule.cosThetaMap_apply]
    have hvec : WithLp.toLp 2 (fun i : Fin N ↦
        ((padToRank hkr V).toEuclidean.starProjection u) ⟨i.1, by omega⟩) =
        V.toEuclidean.starProjection (WithLp.toLp 2 (fun i : Fin N ↦ u ⟨i.1, by omega⟩)) := by
      ext i
      rw [WithLp.ofLp_toLp, starProjection_padToRank_apply]
      simp [i.2]
    rw [hvec]
  · simp only [ht, ↓reduceDIte]
    rw [starProjection_padToRank_apply]
    simp only [ht, ↓reduceDIte]
    split_ifs <;> first | rfl | omega

private lemma adjoint_cosThetaMap_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (U V : Submodule 𝕜 E) :
    LinearMap.adjoint ((U.cosThetaMap V : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      ((V.cosThetaMap U : E →L[𝕜] E) : E →ₗ[𝕜] E) := by
  apply LinearMap.ext_iff.mpr
  intro x
  apply ext_inner_left 𝕜
  intro y
  rw [LinearMap.adjoint_inner_right]
  change ⟪(U.cosThetaMap V) y, x⟫_𝕜 = ⟪y, (V.cosThetaMap U) x⟫_𝕜
  rw [Submodule.cosThetaMap_apply, Submodule.cosThetaMap_apply,
    Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right]

/-- Exact singular values (principal cosines) of a rank-padded pair `(padToRank hkr V,
padToRank hlr W)`: the first `r - max k l` principal cosines equal `1`, the next `min k l`
match `V.toEuclidean.principalCosines W.toEuclidean`, and all remaining ones vanish. -/
theorem principalCosines_padToRank {k l N r : ℕ} (hkr : k ≤ r) (hlr : l ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) (i : ℕ) :
    (padToRank hkr V).toEuclidean.principalCosines (padToRank hlr W).toEuclidean i =
      if i < r - max k l then 1
      else V.toEuclidean.principalCosines W.toEuclidean (i - (r - max k l)) := by
  by_cases hNr : N + r = 0
  · have hN : N = 0 := by omega
    have hr : r = 0 := by omega
    have hm : r - max k l = 0 := by omega
    simp only [hm, not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hL : (padToRank hkr V).toEuclidean.principalCosines (padToRank hlr W).toEuclidean i = 0 :=
      (padToRank hkr V).toEuclidean.principalCosines_of_finrank_le (padToRank hlr W).toEuclidean
        (by rw [(padToRank hkr V).finrank_toEuclidean, hr]; omega)
    have hR : V.toEuclidean.principalCosines W.toEuclidean i = 0 :=
      V.toEuclidean.principalCosines_of_finrank_le W.toEuclidean
        (by rw [V.finrank_toEuclidean]; omega)
    rw [hL, hR]
  have : Nonempty (Fin (N + r)) := ⟨⟨0, by omega⟩⟩
  let m := r - max k l
  let A : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    (V.toEuclidean.cosThetaMap W.toEuclidean : _ →L[𝕜] _)
  let At : EuclideanSpace 𝕜 (Fin (N + r)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (N + r)) :=
    ((padToRank hkr V).toEuclidean.cosThetaMap (padToRank hlr W).toEuclidean : _ →L[𝕜] _)
  have hAt_apply : ∀ u t,
      (LinearMap.adjoint At ∘ₗ At) u t =
        if ht : t.1 < N then
          (LinearMap.adjoint A ∘ₗ A) (WithLp.toLp 2 (fun j : Fin N ↦ u ⟨j.1, by omega⟩)) ⟨t.1, ht⟩
        else if t.1 - N < m then u t else 0 := by
    intro u t
    change (LinearMap.adjoint At (At u)) t = _
    rw [show LinearMap.adjoint At =
        (((padToRank hlr W).toEuclidean.cosThetaMap (padToRank hkr V).toEuclidean : _ →L[𝕜] _) :
          _ →ₗ[𝕜] _) from adjoint_cosThetaMap_eq _ _,
      show LinearMap.adjoint A =
        ((W.toEuclidean.cosThetaMap V.toEuclidean : _ →L[𝕜] _) : _ →ₗ[𝕜] _) from
        adjoint_cosThetaMap_eq _ _]
    change (((padToRank hlr W).toEuclidean.cosThetaMap (padToRank hkr V).toEuclidean) (At u)) t = _
    rw [cosThetaMap_padToRank_apply, max_comm l k]
    by_cases ht : t.1 < N
    · simp only [ht, ↓reduceDIte]
      have hvec : WithLp.toLp 2 (fun j : Fin N ↦ (At u) ⟨j.1, by omega⟩) =
          V.toEuclidean.cosThetaMap W.toEuclidean
            (WithLp.toLp 2 (fun j : Fin N ↦ u ⟨j.1, by omega⟩)) := by
        ext j
        change ((padToRank hkr V).toEuclidean.cosThetaMap (padToRank hlr W).toEuclidean u)
          ⟨j.1, by omega⟩ = _
        rw [cosThetaMap_padToRank_apply]
        simp [j.2]
      rw [hvec]
      rfl
    · simp only [ht, ↓reduceDIte]
      split_ifs with h1
      · change ((padToRank hkr V).toEuclidean.cosThetaMap (padToRank hlr W).toEuclidean u) t = u t
        rw [cosThetaMap_padToRank_apply]
        simp [ht, h1]
      · rfl
  let b : OrthonormalBasis (Fin N) 𝕜 (EuclideanSpace 𝕜 (Fin N)) :=
    A.rightSingularBasis.reindex (finCongr finrank_euclideanSpace_fin)
  let v : Fin (N + r) → EuclideanSpace 𝕜 (Fin (N + r)) := fun j ↦
    if h1 : j.1 < m then EuclideanSpace.single ⟨N + j.1, by omega⟩ 1
    else if h2 : j.1 < m + N then embedLeft N r (b ⟨j.1 - m, by omega⟩)
    else EuclideanSpace.single j 1
  have hv_ortho : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    dsimp only [v]
    by_cases h11 : j₁.1 < m <;> by_cases h21 : j₂.1 < m
    · simp only [h11, h21, ↓reduceDIte, EuclideanSpace.inner_single_left, PiLp.single_apply,
        map_one, one_mul]
      split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
    · by_cases h22 : j₂.1 < m + N
      · simp only [h11, h21, h22, ↓reduceDIte, EuclideanSpace.inner_single_left, map_one, one_mul,
          embedLeft_apply]
        have hlt : ¬(N + j₁.1 < N) := by omega
        have hne : j₁ ≠ j₂ := fun h ↦ h21 (h ▸ h11)
        simp [hlt, hne]
      · simp only [h11, h21, h22, ↓reduceDIte, EuclideanSpace.inner_single_left, PiLp.single_apply,
          map_one, one_mul]
        have hne1 : (⟨N + j₁.1, by omega⟩ : Fin (N + r)) ≠ j₂ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : j₁ ≠ j₂ := fun h ↦ h21 (h ▸ h11)
        simp [hne1, hne2]
    · by_cases h12 : j₁.1 < m + N
      · simp only [h11, h21, h12, ↓reduceDIte, EuclideanSpace.inner_single_right, one_mul,
          embedLeft_apply]
        have hlt : ¬(N + j₂.1 < N) := by omega
        have hne : j₁ ≠ j₂ := fun h ↦ h11 (h.symm ▸ h21)
        simp [hlt, hne]
      · simp only [h11, h21, h12, ↓reduceDIte, EuclideanSpace.inner_single_right, PiLp.single_apply,
          one_mul]
        have hne1 : (⟨N + j₂.1, by omega⟩ : Fin (N + r)) ≠ j₁ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : j₁ ≠ j₂ := fun h ↦ h11 (h.symm ▸ h21)
        simp [hne1, hne2]
    · by_cases h12 : j₁.1 < m + N <;> by_cases h22 : j₂.1 < m + N
      · simp only [h11, h21, h12, h22, ↓reduceDIte, LinearIsometry.inner_map_map,
          orthonormal_iff_ite.mp b.orthonormal]
        split_ifs <;> simp only [Fin.ext_iff] at * <;> omega
      · simp only [h11, h21, h12, h22, ↓reduceDIte, EuclideanSpace.inner_single_right, one_mul,
          embedLeft_apply]
        have hlt : ¬(j₂.1 < N) := by omega
        have hne : j₁ ≠ j₂ := fun h ↦ h22 (h ▸ h12)
        simp [hlt, hne]
      · simp only [h11, h21, h12, h22, ↓reduceDIte, EuclideanSpace.inner_single_left, map_one,
          one_mul, embedLeft_apply]
        have hlt : ¬(j₁.1 < N) := by omega
        have hne : j₁ ≠ j₂ := fun h ↦ h12 (h.symm ▸ h22)
        simp [hlt, hne]
      · simp only [h11, h21, h12, h22, ↓reduceDIte, EuclideanSpace.inner_single_left,
          PiLp.single_apply, map_one, one_mul]
  let bFull : Module.Basis (Fin (N + r)) 𝕜 (EuclideanSpace 𝕜 (Fin (N + r))) :=
    basisOfOrthonormalOfCardEqFinrank hv_ortho
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hv_span : ⊤ ≤ Submodule.span 𝕜 (Set.range v) := by
    have h := bFull.span_eq
    have hrange : Set.range bFull = Set.range v := by
      ext x
      simp [bFull, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [hrange] at h
    exact h.ge
  let e : OrthonormalBasis (Fin (N + r)) 𝕜 (EuclideanSpace 𝕜 (Fin (N + r))) :=
    OrthonormalBasis.mk hv_ortho hv_span
  have he_apply : ∀ j, e j = v j := fun j ↦ by simp [e]
  let μ : Fin (N + r) → ℝ := fun j ↦
    if j.1 < m then 1
    else if j.1 < m + N then (V.toEuclidean.principalCosines W.toEuclidean (j.1 - m)) ^ 2
    else 0
  have hμ_anti : Antitone μ := by
    intro j₁ j₂ hle
    dsimp only [μ]
    by_cases h11 : j₁.1 < m
    · simp only [h11, ↓reduceIte]
      split_ifs with h21 h22
      · exact le_rfl
      · have hle1 := V.toEuclidean.principalCosines_le_one W.toEuclidean (j₂.1 - m)
        have hnn := V.toEuclidean.principalCosines_nonneg W.toEuclidean (j₂.1 - m)
        nlinarith
      · norm_num
    · have h21 : ¬(j₂.1 < m) := by omega
      simp only [h11, h21, ↓reduceIte]
      by_cases h12 : j₁.1 < m + N
      · simp only [h12, ↓reduceIte]
        split_ifs with h22
        · have hmono : V.toEuclidean.principalCosines W.toEuclidean (j₂.1 - m) ≤
              V.toEuclidean.principalCosines W.toEuclidean (j₁.1 - m) :=
            V.toEuclidean.principalCosines_antitone W.toEuclidean (by omega)
          have hnn := V.toEuclidean.principalCosines_nonneg W.toEuclidean (j₂.1 - m)
          nlinarith
        · exact sq_nonneg _
      · have h22 : ¬(j₂.1 < m + N) := by omega
        simp only [h12, h22, ↓reduceIte, le_rfl]
  have he_eig : ∀ j, (LinearMap.adjoint At ∘ₗ At) (e j) = (μ j : 𝕜) • e j := by
    intro j
    rw [he_apply]
    ext t
    rw [hAt_apply]
    dsimp only [v, μ]
    by_cases h1 : j.1 < m
    · simp only [h1, ↓reduceDIte, ↓reduceIte, RCLike.ofReal_one, one_smul]
      by_cases ht : t.1 < N
      · simp only [ht, ↓reduceDIte]
        have hzero : WithLp.toLp 2 (fun s : Fin N ↦
            (EuclideanSpace.single (𝕜 := 𝕜) (⟨N + j.1, by omega⟩ : Fin (N + r)) 1)
              ⟨s.1, by omega⟩) = 0 := by
          ext s
          simp only [PiLp.single_apply, PiLp.zero_apply]
          have hne : (⟨s.1, by omega⟩ : Fin (N + r)) ≠ ⟨N + j.1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        rw [hzero, map_zero]
        have hne : t ≠ (⟨N + j.1, by omega⟩ : Fin (N + r)) := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
      · simp only [ht, ↓reduceDIte]
        split_ifs with htm
        · rfl
        · have hne : t ≠ (⟨N + j.1, by omega⟩ : Fin (N + r)) := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
    · by_cases h2 : j.1 < m + N
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        have hrest : WithLp.toLp 2 (fun s : Fin N ↦
            embedLeft (𝕜 := 𝕜) N r (b ⟨j.1 - m, by omega⟩) ⟨s.1, by omega⟩) =
            b ⟨j.1 - m, by omega⟩ := by
          ext s
          rw [WithLp.ofLp_toLp, embedLeft_apply]
          simp [s.2]
        have hbeig : (LinearMap.adjoint A ∘ₗ A) (b ⟨j.1 - m, by omega⟩) =
            (((V.toEuclidean.principalCosines W.toEuclidean (j.1 - m)) ^ 2 : ℝ) : 𝕜) •
              b ⟨j.1 - m, by omega⟩ := by
          have hb := A.adjoint_comp_self_rightSingularBasis
            (finCongr finrank_euclideanSpace_fin.symm ⟨j.1 - m, by omega⟩)
          simpa [b, Submodule.principalCosines_def, A] using hb
        by_cases ht : t.1 < N
        · simp only [ht, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
          rw [hrest, hbeig, embedLeft_apply]
          simp only [ht, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]
        · simp only [ht, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, embedLeft_apply, mul_zero]
          split_ifs <;> rfl
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, RCLike.ofReal_zero, zero_smul, PiLp.zero_apply]
        by_cases ht : t.1 < N
        · simp only [ht, ↓reduceDIte]
          have hzero : WithLp.toLp 2 (fun s : Fin N ↦
              (EuclideanSpace.single (𝕜 := 𝕜) j 1) ⟨s.1, by omega⟩) = 0 := by
            ext s
            simp only [PiLp.single_apply, PiLp.zero_apply]
            have hne : (⟨s.1, by omega⟩ : Fin (N + r)) ≠ j := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            simp [hne]
          rw [hzero, map_zero]
          rfl
        · simp only [ht, ↓reduceDIte]
          split_ifs with htm
          · have hne : t ≠ j := fun h ↦ by
              have := congrArg Fin.val h; omega
            simp [hne]
          · rfl
  by_cases hi : i < N + r
  · have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      At e hμ_anti he_eig ⟨i, hi⟩
    have hcos_eq : At.singularValues i =
        (padToRank hkr V).toEuclidean.principalCosines (padToRank hlr W).toEuclidean i := by
      rw [Submodule.principalCosines_def]
    rw [hcos_eq] at hsq
    have hnnL := (padToRank hkr V).toEuclidean.principalCosines_nonneg
      (padToRank hlr W).toEuclidean i
    by_cases h1 : i < r - max k l
    · simp only [h1, ↓reduceIte]
      have hμ1 : μ ⟨i, hi⟩ = 1 := by simp [μ, m, h1]
      rw [hμ1] at hsq
      nlinarith
    · simp only [h1, ↓reduceIte]
      have hnnR := V.toEuclidean.principalCosines_nonneg W.toEuclidean (i - (r - max k l))
      by_cases h2 : i < m + N
      · have hμ2 : μ ⟨i, hi⟩ =
            (V.toEuclidean.principalCosines W.toEuclidean (i - (r - max k l))) ^ 2 := by
          simp [μ, m, h1, h2]
        rw [hμ2] at hsq
        nlinarith
      · have hμ3 : μ ⟨i, hi⟩ = 0 := by simp [μ, m, h1, h2]
        rw [hμ3] at hsq
        have hzeroR : V.toEuclidean.principalCosines W.toEuclidean (i - (r - max k l)) = 0 :=
          V.toEuclidean.principalCosines_of_finrank_le W.toEuclidean (by
            have hkN : Module.finrank 𝕜 V.toEuclidean ≤ N :=
              (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
            omega)
        rw [hzeroR]
        nlinarith
  · have h1 : ¬(i < r - max k l) := by omega
    simp only [h1, ↓reduceIte]
    have hL : (padToRank hkr V).toEuclidean.principalCosines (padToRank hlr W).toEuclidean i = 0 :=
      (padToRank hkr V).toEuclidean.principalCosines_of_finrank_le (padToRank hlr W).toEuclidean
        (by rw [(padToRank hkr V).finrank_toEuclidean]; omega)
    have hR : V.toEuclidean.principalCosines W.toEuclidean (i - (r - max k l)) = 0 :=
      V.toEuclidean.principalCosines_of_finrank_le W.toEuclidean (by
        have hkN : Module.finrank 𝕜 V.toEuclidean ≤ N :=
          (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
        omega)
    rw [hL, hR]

/-- Ascending principal angles of a rank-padded pair `(padToRank hkr V, padToRank hlr W)`:
`0` for `i < r - max k l`, `Real.arccos (V.principalCosines W (i - (r - max k l)))` for
`r - max k l ≤ i < r - max k l + min k l`, and `π / 2` for the final `|k - l|` indices. -/
theorem ascendingPrincipalAngles_padToRank {k l N r : ℕ} (hkr : k ≤ r) (hlr : l ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N) (i : Fin r) :
    ascendingPrincipalAngles (padToRank hkr V) (padToRank hlr W) i =
      if i.1 < r - max k l then 0
      else if i.1 < r - max k l + min k l then
        Real.arccos (V.toEuclidean.principalCosines W.toEuclidean (i.1 - (r - max k l)))
      else Real.pi / 2 := by
  rw [ascendingPrincipalAngles_eq_arccos_principalCosines, principalCosines_padToRank]
  by_cases h1 : i.1 < r - max k l
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i.1 < r - max k l + min k l
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have hzero : V.toEuclidean.principalCosines W.toEuclidean (i.1 - (r - max k l)) = 0 := by
        rcases le_total k l with hkl | hlk
        · refine V.toEuclidean.principalCosines_of_finrank_le W.toEuclidean ?_
          rw [V.finrank_toEuclidean]; omega
        · rw [Submodule.principalCosines_comm]
          refine W.toEuclidean.principalCosines_of_finrank_le V.toEuclidean ?_
          rw [W.finrank_toEuclidean]; omega
      rw [hzero, Real.arccos_zero]

/-- Master summation identity for rank-padded principal angles: for any `f : ℝ → ℝ` with
`f 0 = 0`, summing `f` over the `r` ascending principal angles of `(padToRank hkr V,
padToRank hlr W)` splits into the sum over the `min k l` principal angles of `(V, W)` plus
`|k - l| * f (π / 2)`. -/
theorem sum_comp_ascendingPrincipalAngles_padToRank {k l N r : ℕ} (hkr : k ≤ r) (hlr : l ≤ r)
    (V : finiteGrassmannian 𝕜 k N) (W : finiteGrassmannian 𝕜 l N)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ i : Fin r, f (ascendingPrincipalAngles (padToRank hkr V) (padToRank hlr W) i) =
      (∑ i ∈ Finset.range (min k l),
        f (Real.arccos (V.toEuclidean.principalCosines W.toEuclidean i))) +
        |(k : ℝ) - l| * f (Real.pi / 2) := by
  let m := r - max k l
  let p := min k l
  let s1 : Finset (Fin r) := Finset.univ.filter fun i ↦ i.1 < m
  let s2 : Finset (Fin r) := Finset.univ.filter fun i ↦ m ≤ i.1 ∧ i.1 < m + p
  let s3 : Finset (Fin r) := Finset.univ.filter fun i ↦ m + p ≤ i.1
  have hd12 : Disjoint s1 s2 := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega
  have hd123 : Disjoint (s1 ∪ s2) s3 := Finset.disjoint_left.2 fun i h12 h3 ↦ by
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h3
    omega
  have hun : (s1 ∪ s2) ∪ s3 = Finset.univ := by
    ext i
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← hun, Finset.sum_union hd123, Finset.sum_union hd12]
  have hs1 : ∑ i ∈ s1, f (ascendingPrincipalAngles (padToRank hkr V) (padToRank hlr W) i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hlt : i.1 < r - max k l := (Finset.mem_filter.1 hi).2
    rw [ascendingPrincipalAngles_padToRank]
    simp only [hlt, ↓reduceIte, hf0]
  have hs2 : ∑ i ∈ s2, f (ascendingPrincipalAngles (padToRank hkr V) (padToRank hlr W) i) =
      ∑ i ∈ Finset.range p, f (Real.arccos (V.toEuclidean.principalCosines W.toEuclidean i)) := by
    symm
    refine Finset.sum_bij (fun i hi ↦ (⟨m + i, by
        have := Finset.mem_range.1 hi; omega⟩ : Fin r))
      (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have := Finset.mem_range.1 hi; dsimp; omega⟩)
      (fun i₁ _ i₂ _ h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun j hj ↦ ⟨j.1 - m, Finset.mem_range.2 (by have := (Finset.mem_filter.1 hj).2; omega),
        Fin.ext (by have := (Finset.mem_filter.1 hj).2; dsimp; omega)⟩)
      (fun i hi ↦ by
        have hip : i < min k l := Finset.mem_range.1 hi
        have h1 : ¬(m + i < r - max k l) := by omega
        have h2 : m + i < r - max k l + min k l := by omega
        rw [ascendingPrincipalAngles_padToRank]
        simp only [h1, h2, ↓reduceIte]
        have hsub : m + i - (r - max k l) = i := by omega
        rw [hsub])
  have hs3 : ∑ i ∈ s3, f (ascendingPrincipalAngles (padToRank hkr V) (padToRank hlr W) i) =
      |(k : ℝ) - l| * f (Real.pi / 2) := by
    have hval : ∑ i ∈ s3, f (ascendingPrincipalAngles (padToRank hkr V) (padToRank hlr W) i) =
        ∑ _i ∈ s3, f (Real.pi / 2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hge : m + p ≤ i.1 := (Finset.mem_filter.1 hi).2
      have h1 : ¬(i.1 < r - max k l) := by omega
      have h2 : ¬(i.1 < r - max k l + min k l) := by omega
      rw [ascendingPrincipalAngles_padToRank]
      simp only [h1, h2, ↓reduceIte]
    rw [hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : s3.card = max k l - min k l := by
      have hbij : s3.card = (Finset.univ : Finset (Fin (max k l - min k l))).card := by
        refine Finset.card_bij (fun i hi ↦ ⟨i.1 - (m + p), by
          have := (Finset.mem_filter.1 hi).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.1 hi₁).2
            have h2 := (Finset.mem_filter.1 hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun j _ ↦ ⟨⟨m + p + j.1, by omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
      rw [hbij, Finset.card_fin]
    rw [hcard]
    rcases le_total k l with hkl | hlk
    · rw [max_eq_right hkl, min_eq_left hkl, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hkl)),
        neg_sub, Nat.cast_sub hkl]
    · rw [max_eq_left hlk, min_eq_right hlk, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlk)),
        Nat.cast_sub hlk]
  rw [hs1, zero_add, hs2, hs3]

end SpectralPad

end Grassmannian
