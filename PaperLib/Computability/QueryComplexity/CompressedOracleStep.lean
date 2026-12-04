/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.Quantum.Bipartite
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Single-Coordinate Compressed Oracle Operators and Database Collision Excess

This module constructs Zhandry's local compressed-oracle Householder involution on `ℂ^{Option Y}`,
the single-coordinate compressed group-addition query unitary on `ℂ^{Y × Option Y}`, the pairwise
two-coordinate compression unitary on `ℂ^{Option Y × Option Y}`, and partial-database size and
collision-excess statistics in `namespace PaperLib.Computability.QueryComplexity`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.QueryComplexity.unifSome`,
  `PaperLib.Computability.QueryComplexity.wLocal`: uniform superposition over `some y` in
  `ℂ^{Option Y}` and the self-adjoint Householder reflection swapping `|none⟩` and `|unifSome Y⟩`.
* `PaperLib.Computability.QueryComplexity.localAddIso`,
  `PaperLib.Computability.QueryComplexity.idProdWLocal`,
  `PaperLib.Computability.QueryComplexity.localCompIso`: local group-addition permutation, tensor
  compression `I_Y ⊗ wLocal`, and local compressed query `(I_Y ⊗ wLocal) ∘ A ∘ (I_Y ⊗ wLocal)`.
* `PaperLib.Computability.QueryComplexity.wPair`: two-coordinate compression `wLocal ⊗ wLocal` on
  `ℂ^{Option Y × Option Y}`.
* `PaperLib.Computability.QueryComplexity.dbSize`,
  `PaperLib.Computability.QueryComplexity.dbImage`,
  `PaperLib.Computability.QueryComplexity.collExcess`: active database size, recorded image set,
  and collision excess `|D| - |im(D)|` of a partial database `D : ι → Option Y`.

## Main results

* `PaperLib.Computability.QueryComplexity.norm_localCompIso_projB_le`: single-step compressed-query
  transition into `some b` (`b ∈ B`) has operator norm at most `6 √(|B| / |Y|)` on states supported
  outside `Y × (some '' B)`.
* `PaperLib.Computability.QueryComplexity.norm_wPair_diag_of_noncoll`: two-coordinate uncompressed
  readout onto the colliding diagonal `{(some y, some y)}` has operator norm at most `2 / √|Y|` on
  states vanishing on the diagonal.
* `PaperLib.Computability.QueryComplexity.collExcess_update`,
  `PaperLib.Computability.QueryComplexity.card_colliding_le_collExcess`: exact single-coordinate
  update formula for `collExcess` and lower bound on `collExcess D` from pairwise disjoint colliding
  pairs.

## References

* M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum Indifferentiability*
  (2019), Advances in Cryptology – CRYPTO 2019, Lecture Notes in Computer Science 11693, 239–268,
  doi:10.1007/978-3-030-26951-7_9.
* Y. Hamoudi and F. Magniez, *Quantum Time-Space Tradeoff for Finding Multiple Collisions* (2023),
  ACM Transactions on Computation Theory 15(1–2), Article 4, 1–22, doi:10.1145/3589985.

## Tags

compressed oracle, quantum query complexity, Householder reflection, collision excess
-/

public section

open Finset Cslib.Quantum

namespace PaperLib.Computability.QueryComplexity

/-! ### 1. Local Householder compression unitary on `ℂ^{Option Y}` -/

/-- The uniform superposition `|Y|^{-1/2} ∑_{y : Y} |some y⟩` in `ℂ^{Option Y}`. -/
noncomputable def unifSome (Y : Type*) [Fintype Y] : EuclideanSpace ℂ (Option Y) :=
  WithLp.toLp 2 fun d => match d with
    | none => 0
    | some _ => (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)

/-- `unifSome Y` has zero amplitude on `none`. -/
@[simp]
theorem unifSome_none (Y : Type*) [Fintype Y] : (unifSome Y).ofLp none = 0 := by
  rfl

/-- `unifSome Y` has amplitude `|Y|^{-1/2}` on `some y`. -/
@[simp]
theorem unifSome_some {Y : Type*} [Fintype Y] (y : Y) :
    (unifSome Y).ofLp (some y) = (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) := by
  rfl

private theorem norm_unifSome_sq (Y : Type*) [Fintype Y] [Nonempty Y] :
    ‖unifSome Y‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  simp only [unifSome_none, unifSome_some, norm_zero, sq, mul_zero, zero_add]
  have hpos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (y : Y) :
      ‖(((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)‖ *
        ‖(((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ)‖ = (Fintype.card Y : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ← mul_inv, Real.mul_self_sqrt hpos.le]
  refine (Finset.sum_congr rfl fun y _ => hterm y).trans ?_
  simp

private noncomputable def vRefl (Y : Type*) [Fintype Y] [DecidableEq Y] :
    EuclideanSpace ℂ (Option Y) :=
  ket none - unifSome Y

private theorem inner_vRefl_self (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    inner ℂ (vRefl Y) (vRefl Y) = 2 := by
  have horth : inner ℂ (ket (none : Option Y)) (unifSome Y) = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, unifSome]
  have horth' : inner ℂ (unifSome Y) (ket (none : Option Y)) = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  rw [vRefl, inner_sub_left, inner_sub_right, inner_sub_right, horth, horth',
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_ket]
  have hnorm1 : ‖unifSome Y‖ = 1 :=
    (sq_eq_one_iff.mp (norm_unifSome_sq Y)).resolve_right
      (by linarith [norm_nonneg (unifSome Y)])
  rw [hnorm1]
  norm_num

/-- Local Householder reflection on `ℂ^{Option Y}` swapping `|none⟩` and `|unifSome Y⟩`. -/
noncomputable def wLocal (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    EuclideanSpace ℂ (Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y) where
  toFun φ := φ - inner ℂ (vRefl Y) φ • vRefl Y
  invFun φ := φ - inner ℂ (vRefl Y) φ • vRefl Y
  map_add' φ₁ φ₂ := by rw [inner_add_right, add_smul]; abel
  map_smul' c φ := by rw [inner_smul_right, mul_smul, smul_sub]; rfl
  left_inv φ := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, inner_vRefl_self]
    module
  right_inv φ := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, inner_vRefl_self]
    module
  norm_map' φ := by
    set c := inner ℂ (vRefl Y) φ
    have hsq : ‖φ - c • vRefl Y‖ ^ 2 = ‖φ‖ ^ 2 := by
      have hi : inner ℂ (φ - c • vRefl Y) (φ - c • vRefl Y) = inner ℂ φ φ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_vRefl_self]
        have hconj : inner ℂ φ (vRefl Y) = starRingEnd ℂ c := (inner_conj_symm φ (vRefl Y)).symm
        rw [hconj]
        ring
      have h1 := congrArg RCLike.re hi
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `wLocal Y` maps `|none⟩` to `unifSome Y`. -/
theorem wLocal_ket_none (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    wLocal Y (ket none) = unifSome Y := by
  have hi : inner ℂ (vRefl Y) (ket none) = 1 := by
    rw [vRefl, inner_sub_left, inner_self_eq_norm_sq_to_K, norm_ket]
    have hu : inner ℂ (unifSome Y) (ket (none : Option Y)) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, unifSome]
    rw [hu]
    norm_num
  change ket none - inner ℂ (vRefl Y) (ket none) • vRefl Y = unifSome Y
  rw [hi, one_smul, vRefl, sub_sub_cancel]

private theorem wLocal_ket_some {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] (y : Y) :
    wLocal Y (ket (some y)) =
      ket (some y) + (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) • vRefl Y := by
  have hi : inner ℂ (vRefl Y) (ket (some y)) = -(((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) := by
    rw [vRefl, inner_sub_left]
    have h1 : inner ℂ (ket (none : Option Y)) (ket (some y)) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
    have h2 : inner ℂ (unifSome Y) (ket (some y)) =
        (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply, unifSome]
    rw [h1, h2, zero_sub]
  change ket (some y) - inner ℂ (vRefl Y) (ket (some y)) • vRefl Y = _
  rw [hi, neg_smul, sub_neg_eq_add]

/-- Self-adjoint matrix-element representation of `wLocal Y`. -/
theorem wLocal_apply_eq_inner {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (φ : EuclideanSpace ℂ (Option Y)) (d : Option Y) :
    (wLocal Y φ).ofLp d = inner ℂ (wLocal Y (ket d)) φ := by
  have h1 : (wLocal Y φ).ofLp d = inner ℂ (ket d) (wLocal Y φ) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
  rw [h1]
  change inner ℂ (ket d) (φ - inner ℂ (vRefl Y) φ • vRefl Y) =
    inner ℂ (ket d - inner ℂ (vRefl Y) (ket d) • vRefl Y) φ
  rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
    inner_conj_symm (ket d) (vRefl Y)]
  ring

/-! ### 2. Single-coordinate compressed query transition bound (`≤ 6 √(|B| / |Y|)`) -/

private noncomputable def localAddEquiv (Y : Type*) [AddGroup Y] :
    Equiv.Perm (Y × Option Y) where
  toFun
    | (y, none) => (y, none)
    | (y, some z) => (y + z, some z)
  invFun
    | (y, none) => (y, none)
    | (y, some z) => (y - z, some z)
  left_inv
    | (y, none) => rfl
    | (y, some z) => by simp
  right_inv
    | (y, none) => rfl
    | (y, some z) => by simp

/-- Local group-addition unitary on `ℂ^{Y × Option Y}` fixing `(y, none)` and mapping
`|y, some z⟩ ↦ |y + z, some z⟩`. -/
noncomputable def localAddIso (Y : Type*) [Fintype Y] [AddGroup Y] :
    EuclideanSpace ℂ (Y × Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y × Option Y) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (localAddEquiv Y)

/-- Action of `localAddIso Y` on `(y, none)`. -/
@[simp]
theorem localAddIso_apply_none {Y : Type*} [Fintype Y] [AddGroup Y]
    (φ : EuclideanSpace ℂ (Y × Option Y)) (y : Y) :
    (localAddIso Y φ).ofLp (y, none) = φ.ofLp (y, none) := by
  rfl

/-- Action of `localAddIso Y` on `(y, some z)`. -/
@[simp]
theorem localAddIso_apply_some {Y : Type*} [Fintype Y] [AddGroup Y]
    (φ : EuclideanSpace ℂ (Y × Option Y)) (y z : Y) :
    (localAddIso Y φ).ofLp (y, some z) = φ.ofLp (y - z, some z) := by
  rfl

/-- Tensor product `I_Y ⊗ wLocal Y` on `ℂ^{Y × Option Y}`. -/
noncomputable def idProdWLocal (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    EuclideanSpace ℂ (Y × Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y × Option Y) where
  toFun φ :=
    WithLp.toLp 2 fun ⟨y, d⟩ => (wLocal Y (WithLp.toLp 2 fun d' => φ.ofLp (y, d'))).ofLp d
  invFun φ :=
    WithLp.toLp 2 fun ⟨y, d⟩ => (wLocal Y (WithLp.toLp 2 fun d' => φ.ofLp (y, d'))).ofLp d
  map_add' φ₁ φ₂ := by
    ext ⟨y, d⟩
    have : (WithLp.toLp 2 fun d' => (φ₁ + φ₂).ofLp (y, d')) =
        (WithLp.toLp 2 fun d' => φ₁.ofLp (y, d')) +
          (WithLp.toLp 2 fun d' => φ₂.ofLp (y, d')) := by ext d'; rfl
    dsimp only
    rw [this, map_add]
    rfl
  map_smul' c φ := by
    ext ⟨y, d⟩
    have : (WithLp.toLp 2 fun d' => (c • φ).ofLp (y, d')) =
        c • (WithLp.toLp 2 fun d' => φ.ofLp (y, d')) := by ext d'; rfl
    dsimp only
    rw [this, map_smul]
    rfl
  left_inv φ := by
    ext ⟨y, d⟩
    exact congrArg (fun u => u.ofLp d)
      ((wLocal Y).left_inv (WithLp.toLp 2 fun d' => φ.ofLp (y, d')))
  right_inv φ := by
    ext ⟨y, d⟩
    exact congrArg (fun u => u.ofLp d)
      ((wLocal Y).right_inv (WithLp.toLp 2 fun d' => φ.ofLp (y, d')))
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 fun ⟨y, d⟩ =>
        (wLocal Y (WithLp.toLp 2 fun d' => φ.ofLp (y, d'))).ofLp d :
        EuclideanSpace ℂ (Y × Option Y))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `idProdWLocal Y`. -/
theorem idProdWLocal_apply {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (φ : EuclideanSpace ℂ (Y × Option Y)) (y : Y) (d : Option Y) :
    (idProdWLocal Y φ).ofLp (y, d) =
      (wLocal Y (WithLp.toLp 2 fun d' => φ.ofLp (y, d'))).ofLp d := by
  rfl

/-- Single-coordinate compressed group-addition query unitary
`(I_Y ⊗ wLocal Y) ∘ localAddIso Y ∘ (I_Y ⊗ wLocal Y)` on `ℂ^{Y × Option Y}`. -/
noncomputable def localCompIso (Y : Type*) [Fintype Y] [DecidableEq Y] [AddGroup Y]
    [Nonempty Y] :
    EuclideanSpace ℂ (Y × Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Y × Option Y) :=
  (idProdWLocal Y).trans ((localAddIso Y).trans (idProdWLocal Y))

/-- Applying `idProdWLocal Y` to `localCompIso Y φ` recovers `localAddIso Y (idProdWLocal Y φ)`. -/
@[simp]
theorem idProdWLocal_localCompIso {Y : Type*} [Fintype Y] [DecidableEq Y] [AddGroup Y]
    [Nonempty Y] (φ : EuclideanSpace ℂ (Y × Option Y)) :
    idProdWLocal Y (localCompIso Y φ) = localAddIso Y (idProdWLocal Y φ) := by
  unfold localCompIso
  simp only [LinearIsometryEquiv.trans_apply]
  exact (idProdWLocal Y).left_inv _

private theorem localCompIso_apply_some {Y : Type*} [Fintype Y] [DecidableEq Y] [AddGroup Y]
    [Nonempty Y] (B : Finset Y) (φ : EuclideanSpace ℂ (Y × Option Y))
    (hsupp : ∀ y : Y, ∀ b ∈ B, φ.ofLp (y, some b) = 0) (u : Y) {b : Y} (hb : b ∈ B) :
    (localCompIso Y φ).ofLp (u, some b) =
      (((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) * φ.ofLp (u - b, none) -
      ((((Real.sqrt (Fintype.card Y))⁻¹ : ℝ) : ℂ) ^ 3) * (∑ y : Y, φ.ofLp (y, none)) -
      ((Fintype.card Y : ℂ)⁻¹) * (∑ a ∈ Bᶜ, φ.ofLp (u - a, some a)) +
      ((Fintype.card Y : ℂ)⁻¹) * (∑ a ∈ Bᶜ, φ.ofLp (u, some a)) -
      ((Fintype.card Y : ℂ)⁻¹) * (∑ a ∈ Bᶜ, φ.ofLp (u - b, some a)) +
      (((Fintype.card Y : ℂ)⁻¹) ^ 2) * (∑ y : Y, ∑ a ∈ Bᶜ, φ.ofLp (y, some a)) := by
  let N : ℝ := Fintype.card Y
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set s : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
  have hs2 : s * s = (Fintype.card Y : ℂ)⁻¹ := by
    dsimp only [s, N]
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hNpos.le]
    push_cast
    rfl
  let ψ₁ := idProdWLocal Y φ
  have hψ₁_none (y : Y) : ψ₁.ofLp (y, none) = s * ∑ a ∈ Bᶜ, φ.ofLp (y, some a) := by
    change (wLocal Y (WithLp.toLp 2 fun d => φ.ofLp (y, d))).ofLp none = _
    rw [wLocal_apply_eq_inner, wLocal_ket_none]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
    simp only [unifSome_none, unifSome_some, Pi.star_apply, star_zero, mul_zero, zero_add,
      Complex.star_def, Complex.conj_ofReal]
    change (∑ a : Y, φ.ofLp (y, some a) * s) = s * ∑ a ∈ Bᶜ, φ.ofLp (y, some a)
    rw [← Finset.sum_add_sum_compl B]
    have hB0 : (∑ a ∈ B, φ.ofLp (y, some a) * s) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hsupp y a ha, zero_mul]
    rw [hB0, zero_add, ← Finset.sum_mul, mul_comm]
  have hψ₁_some (y z : Y) : ψ₁.ofLp (y, some z) =
      φ.ofLp (y, some z) + s * φ.ofLp (y, none) - (s * s) * ∑ a ∈ Bᶜ, φ.ofLp (y, some a) := by
    change (wLocal Y (WithLp.toLp 2 fun d => φ.ofLp (y, d))).ofLp (some z) = _
    rw [wLocal_apply_eq_inner, wLocal_ket_some]
    rw [inner_add_left, inner_smul_left]
    have hket : inner ℂ (ket (some z)) (WithLp.toLp 2 fun d => φ.ofLp (y, d)) =
        φ.ofLp (y, some z) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
    have hv : inner ℂ (vRefl Y) (WithLp.toLp 2 fun d => φ.ofLp (y, d)) =
        φ.ofLp (y, none) - s * ∑ a ∈ Bᶜ, φ.ofLp (y, some a) := by
      rw [vRefl, inner_sub_left]
      have hn : inner ℂ (ket (none : Option Y)) (WithLp.toLp 2 fun d => φ.ofLp (y, d)) =
          φ.ofLp (y, none) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
      have hu : inner ℂ (unifSome Y) (WithLp.toLp 2 fun d => φ.ofLp (y, d)) =
          s * ∑ a ∈ Bᶜ, φ.ofLp (y, some a) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
        simp only [unifSome_none, unifSome_some, Pi.star_apply, star_zero, mul_zero, zero_add,
          Complex.star_def, Complex.conj_ofReal]
        change (∑ a : Y, φ.ofLp (y, some a) * s) = s * ∑ a ∈ Bᶜ, φ.ofLp (y, some a)
        rw [← Finset.sum_add_sum_compl B]
        have hB0 : (∑ a ∈ B, φ.ofLp (y, some a) * s) = 0 :=
          Finset.sum_eq_zero fun a ha => by rw [hsupp y a ha, zero_mul]
        rw [hB0, zero_add, ← Finset.sum_mul, mul_comm]
      rw [hn, hu]
    rw [hket, hv, Complex.conj_ofReal]
    ring
  let ψ₂ := localAddIso Y ψ₁
  have hψ₂_none (u' : Y) : ψ₂.ofLp (u', none) = ψ₁.ofLp (u', none) := rfl
  have hψ₂_some (u' z : Y) : ψ₂.ofLp (u', some z) = ψ₁.ofLp (u' - z, some z) := rfl
  change (wLocal Y (WithLp.toLp 2 fun d => ψ₂.ofLp (u, d))).ofLp (some b) = _
  rw [wLocal_apply_eq_inner, wLocal_ket_some, inner_add_left, inner_smul_left]
  have hket₂ : inner ℂ (ket (some b)) (WithLp.toLp 2 fun d => ψ₂.ofLp (u, d)) =
      ψ₂.ofLp (u, some b) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
  have hv₂ : inner ℂ (vRefl Y) (WithLp.toLp 2 fun d => ψ₂.ofLp (u, d)) =
      ψ₂.ofLp (u, none) - s * ∑ z : Y, ψ₂.ofLp (u, some z) := by
    rw [vRefl, inner_sub_left]
    have hn : inner ℂ (ket (none : Option Y)) (WithLp.toLp 2 fun d => ψ₂.ofLp (u, d)) =
        ψ₂.ofLp (u, none) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
    have hu : inner ℂ (unifSome Y) (WithLp.toLp 2 fun d => ψ₂.ofLp (u, d)) =
        s * ∑ z : Y, ψ₂.ofLp (u, some z) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_option]
      simp only [unifSome_none, unifSome_some, Pi.star_apply, star_zero, mul_zero, zero_add,
        Complex.star_def, Complex.conj_ofReal]
      change (∑ z : Y, ψ₂.ofLp (u, some z) * s) = s * ∑ z : Y, ψ₂.ofLp (u, some z)
      rw [← Finset.sum_mul, mul_comm]
    rw [hn, hu]
  rw [hket₂, hv₂, Complex.conj_ofReal, hψ₂_some, hψ₂_none, hψ₁_some, hsupp (u - b) b hb,
    hψ₁_none]
  have hsum_z : (∑ z : Y, ψ₂.ofLp (u, some z)) =
      (∑ a ∈ Bᶜ, φ.ofLp (u - a, some a)) + s * (∑ y : Y, φ.ofLp (y, none)) -
        (s * s) * (∑ y : Y, ∑ a ∈ Bᶜ, φ.ofLp (y, some a)) := by
    simp_rw [hψ₂_some, hψ₁_some, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 : (∑ z : Y, φ.ofLp (u - z, some z)) = ∑ a ∈ Bᶜ, φ.ofLp (u - a, some a) := by
      rw [← Finset.sum_add_sum_compl B]
      have h0 : (∑ a ∈ B, φ.ofLp (u - a, some a)) = 0 :=
        Finset.sum_eq_zero fun a ha => hsupp (u - a) a ha
      rw [h0, zero_add]
    have h2 : (∑ z : Y, φ.ofLp (u - z, none)) = ∑ y : Y, φ.ofLp (y, none) :=
      Equiv.sum_comp (Equiv.subLeft u) fun y => φ.ofLp (y, none)
    have h3 : (∑ z : Y, ∑ a ∈ Bᶜ, φ.ofLp (u - z, some a)) =
        ∑ y : Y, ∑ a ∈ Bᶜ, φ.ofLp (y, some a) :=
      Equiv.sum_comp (Equiv.subLeft u) fun y => ∑ a ∈ Bᶜ, φ.ofLp (y, some a)
    rw [h1, h2, h3]
  rw [hsum_z]
  have hs4 : (s * s) * (s * s) = ((Fintype.card Y : ℂ)⁻¹) ^ 2 := by rw [hs2, sq]
  linear_combination
    (-(∑ a ∈ Bᶜ, φ.ofLp (u - a, some a)) + (∑ a ∈ Bᶜ, φ.ofLp (u, some a)) -
      (∑ a ∈ Bᶜ, φ.ofLp (u - b, some a))) * hs2 +
    (∑ y : Y, ∑ a ∈ Bᶜ, φ.ofLp (y, some a)) * hs4

private theorem norm_sum_complex_sq_le {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖∑ a ∈ s, f a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  calc
    ‖∑ a ∈ s, f a‖ ^ 2 ≤ (∑ a ∈ s, ‖f a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    _ ≤ (∑ _a ∈ s, (1 : ℝ) ^ 2) * ∑ a ∈ s, ‖f a‖ ^ 2 := by
      simpa only [one_mul] using
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun a => ‖f a‖)
    _ = (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 := by simp

private noncomputable def projBVec {Y : Type*} [DecidableEq Y]
    (B : Finset Y) (g : Y → Y → ℂ) : EuclideanSpace ℂ (Y × Option Y) :=
  WithLp.toLp 2 fun ⟨u, d⟩ => match d with
    | none => 0
    | some b => if b ∈ B then g u b else 0

private theorem norm_projBVec_sq {Y : Type*} [Fintype Y] [DecidableEq Y]
    (B : Finset Y) (g : Y → Y → ℂ) :
    ‖projBVec B g‖ ^ 2 = ∑ b ∈ B, ∑ u : Y, ‖g u b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  simp only [projBVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  rw [Finset.sum_comm]
  have hite (b : Y) : (∑ u : Y, ‖if b ∈ B then g u b else 0‖ ^ 2) =
      if b ∈ B then ∑ u : Y, ‖g u b‖ ^ 2 else 0 := by
    by_cases hb : b ∈ B <;> simp [hb]
  simp_rw [hite]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext b; simp) fun _ _ => rfl

/-- **Single-step compressed collision transition bound**: if `φ : EuclideanSpace ℂ (Y × Option Y)`
vanishes on `Y × (some '' B)`, then the projection of `localCompIso Y φ` onto `Y × (some '' B)` has
norm at most `6 √(|B| / |Y|) ‖φ‖`. -/
theorem norm_localCompIso_projB_le {Y : Type*} [Fintype Y] [DecidableEq Y] [AddGroup Y]
    [Nonempty Y] (B : Finset Y) (φ : EuclideanSpace ℂ (Y × Option Y))
    (hsupp : ∀ y : Y, ∀ b ∈ B, φ.ofLp (y, some b) = 0) :
    ‖(WithLp.toLp 2 fun ⟨u, d⟩ =>
        match d with
        | none => 0
        | some b => if b ∈ B then (localCompIso Y φ).ofLp (u, some b) else 0 :
        EuclideanSpace ℂ (Y × Option Y))‖ ≤
      6 * Real.sqrt ((B.card : ℝ) / (Fintype.card Y : ℝ)) * ‖φ‖ := by
  let N : ℝ := Fintype.card Y
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set r := Real.sqrt ((B.card : ℝ) / N)
  have hφ_none : (∑ y : Y, ‖φ.ofLp (y, none)‖ ^ 2) ≤ ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hφ_compl : (∑ y : Y, ∑ a ∈ Bᶜ, ‖φ.ofLp (y, some a)‖ ^ 2) ≤ ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Fintype.sum_option]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcard_compl : ((Bᶜ : Finset Y).card : ℝ) ≤ N := by
    dsimp only [N]; exact_mod_cast Finset.card_le_univ Bᶜ
  set sC : ℂ := (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
  set invNC : ℂ := (Fintype.card Y : ℂ)⁻¹
  let V₁ := projBVec B fun u b => sC * φ.ofLp (u - b, none)
  let V₂ := projBVec B fun _ _ => -(sC ^ 3) * (∑ y : Y, φ.ofLp (y, none))
  let V₃ := projBVec B fun u _ => -invNC * (∑ a ∈ Bᶜ, φ.ofLp (u - a, some a))
  let V₄ := projBVec B fun u _ => invNC * (∑ a ∈ Bᶜ, φ.ofLp (u, some a))
  let V₅ := projBVec B fun u b => -invNC * (∑ a ∈ Bᶜ, φ.ofLp (u - b, some a))
  let V₆ := projBVec B fun _ _ => (invNC ^ 2) * (∑ y : Y, ∑ a ∈ Bᶜ, φ.ofLp (y, some a))
  have hsC_norm : ‖sC‖ ^ 2 = N⁻¹ := by
    dsimp only [sC]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hNpos.le]
  have hinvN_norm : ‖invNC‖ = N⁻¹ := by
    dsimp only [invNC, N]
    rw [norm_inv, Complex.norm_natCast]
  have hbnd_each {V : EuclideanSpace ℂ (Y × Option Y)} (hsq : ‖V‖ ^ 2 ≤ (r * ‖φ‖) ^ 2) :
      ‖V‖ ≤ r * ‖φ‖ :=
    abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) |>.2
  have hr2 : (r * ‖φ‖) ^ 2 = ((B.card : ℝ) / N) * ‖φ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
  have hV₁ : ‖V₁‖ ≤ r * ‖φ‖ := hbnd_each <| by
    dsimp only [V₁]; rw [norm_projBVec_sq, hr2]
    calc
      (∑ b ∈ B, ∑ u : Y, ‖sC * φ.ofLp (u - b, none)‖ ^ 2) =
          ∑ b ∈ B, N⁻¹ * ∑ y : Y, ‖φ.ofLp (y, none)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [norm_mul, mul_pow, hsC_norm, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp (Equiv.subRight b) fun y => ‖φ.ofLp (y, none)‖ ^ 2
      _ ≤ ((B.card : ℝ) / N) * ‖φ‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hφ_none (by positivity)
  have hV₂ : ‖V₂‖ ≤ r * ‖φ‖ := hbnd_each <| by
    dsimp only [V₂]; rw [norm_projBVec_sq, hr2]
    have hcs := norm_sum_complex_sq_le univ (fun y : Y => φ.ofLp (y, none))
    rw [Finset.card_univ] at hcs
    simp_rw [norm_mul, norm_neg, norm_pow, mul_pow, ← pow_mul,
      show ‖sC‖ ^ (3 * 2) = (‖sC‖ ^ 2) ^ 3 by ring, hsC_norm]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    calc
      (B.card : ℝ) * (N * (N⁻¹ ^ 3 * ‖∑ y : Y, φ.ofLp (y, none)‖ ^ 2)) ≤
          (B.card : ℝ) * (N * (N⁻¹ ^ 3 * (N * ‖φ‖ ^ 2))) := by
        gcongr
        exact hcs.trans (mul_le_mul_of_nonneg_left hφ_none hNpos.le)
      _ = ((B.card : ℝ) / N) * ‖φ‖ ^ 2 := by field_simp
  have hV₃ : ‖V₃‖ ≤ r * ‖φ‖ := hbnd_each <| by
    dsimp only [V₃]; rw [norm_projBVec_sq, hr2]
    have hsum_u : (∑ u : Y, ‖-invNC * ∑ a ∈ Bᶜ, φ.ofLp (u - a, some a)‖ ^ 2) ≤
        N⁻¹ * ‖φ‖ ^ 2 := by
      calc
        (∑ u : Y, ‖-invNC * ∑ a ∈ Bᶜ, φ.ofLp (u - a, some a)‖ ^ 2) ≤
            ∑ u : Y, N⁻¹ ^ 2 * (N * ∑ a ∈ Bᶜ, ‖φ.ofLp (u - a, some a)‖ ^ 2) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul, norm_neg, hinvN_norm, mul_pow]
          exact mul_le_mul_of_nonneg_left
            ((norm_sum_complex_sq_le Bᶜ _).trans
              (mul_le_mul_of_nonneg_right hcard_compl (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            (sq_nonneg _)
        _ = N⁻¹ * ∑ a ∈ Bᶜ, ∑ u : Y, ‖φ.ofLp (u - a, some a)‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          field_simp
        _ = N⁻¹ * ∑ y : Y, ∑ a ∈ Bᶜ, ‖φ.ofLp (y, some a)‖ ^ 2 := by
          congr 1
          refine (Finset.sum_congr rfl fun a _ => ?_).trans Finset.sum_comm
          exact Equiv.sum_comp (Equiv.subRight a) fun y => ‖φ.ofLp (y, some a)‖ ^ 2
        _ ≤ N⁻¹ * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hφ_compl (by positivity)
    calc
      (∑ _b ∈ B, ∑ u : Y, ‖-invNC * ∑ a ∈ Bᶜ, φ.ofLp (u - a, some a)‖ ^ 2) ≤
          ∑ _b ∈ B, N⁻¹ * ‖φ‖ ^ 2 := Finset.sum_le_sum fun _ _ => hsum_u
      _ = ((B.card : ℝ) / N) * ‖φ‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_eq_mul_inv]
  have hV₄ : ‖V₄‖ ≤ r * ‖φ‖ := hbnd_each <| by
    dsimp only [V₄]; rw [norm_projBVec_sq, hr2]
    have hsum_u : (∑ u : Y, ‖invNC * ∑ a ∈ Bᶜ, φ.ofLp (u, some a)‖ ^ 2) ≤ N⁻¹ * ‖φ‖ ^ 2 := by
      calc
        (∑ u : Y, ‖invNC * ∑ a ∈ Bᶜ, φ.ofLp (u, some a)‖ ^ 2) ≤
            ∑ u : Y, N⁻¹ ^ 2 * (N * ∑ a ∈ Bᶜ, ‖φ.ofLp (u, some a)‖ ^ 2) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul, hinvN_norm, mul_pow]
          exact mul_le_mul_of_nonneg_left
            ((norm_sum_complex_sq_le Bᶜ _).trans
              (mul_le_mul_of_nonneg_right hcard_compl (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            (sq_nonneg _)
        _ = N⁻¹ * ∑ u : Y, ∑ a ∈ Bᶜ, ‖φ.ofLp (u, some a)‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp
        _ ≤ N⁻¹ * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hφ_compl (by positivity)
    calc
      (∑ _b ∈ B, ∑ u : Y, ‖invNC * ∑ a ∈ Bᶜ, φ.ofLp (u, some a)‖ ^ 2) ≤
          ∑ _b ∈ B, N⁻¹ * ‖φ‖ ^ 2 := Finset.sum_le_sum fun _ _ => hsum_u
      _ = ((B.card : ℝ) / N) * ‖φ‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_eq_mul_inv]
  have hV₅ : ‖V₅‖ ≤ r * ‖φ‖ := hbnd_each <| by
    dsimp only [V₅]; rw [norm_projBVec_sq, hr2]
    have hsum_b (b : Y) : (∑ u : Y, ‖-invNC * ∑ a ∈ Bᶜ, φ.ofLp (u - b, some a)‖ ^ 2) ≤
        N⁻¹ * ‖φ‖ ^ 2 := by
      calc
        (∑ u : Y, ‖-invNC * ∑ a ∈ Bᶜ, φ.ofLp (u - b, some a)‖ ^ 2) =
            ∑ y : Y, ‖-invNC * ∑ a ∈ Bᶜ, φ.ofLp (y, some a)‖ ^ 2 :=
          Equiv.sum_comp (Equiv.subRight b)
            fun y => ‖-invNC * ∑ a ∈ Bᶜ, φ.ofLp (y, some a)‖ ^ 2
        _ ≤ ∑ y : Y, N⁻¹ ^ 2 * (N * ∑ a ∈ Bᶜ, ‖φ.ofLp (y, some a)‖ ^ 2) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_mul, norm_neg, hinvN_norm, mul_pow]
          exact mul_le_mul_of_nonneg_left
            ((norm_sum_complex_sq_le Bᶜ _).trans
              (mul_le_mul_of_nonneg_right hcard_compl (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            (sq_nonneg _)
        _ = N⁻¹ * ∑ y : Y, ∑ a ∈ Bᶜ, ‖φ.ofLp (y, some a)‖ ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; field_simp
        _ ≤ N⁻¹ * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hφ_compl (by positivity)
    calc
      (∑ b ∈ B, ∑ u : Y, ‖-invNC * ∑ a ∈ Bᶜ, φ.ofLp (u - b, some a)‖ ^ 2) ≤
          ∑ _b ∈ B, N⁻¹ * ‖φ‖ ^ 2 := Finset.sum_le_sum fun b _ => hsum_b b
      _ = ((B.card : ℝ) / N) * ‖φ‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, div_eq_mul_inv]
  have hV₆ : ‖V₆‖ ≤ r * ‖φ‖ := hbnd_each <| by
    dsimp only [V₆]; rw [norm_projBVec_sq, hr2]
    have hcs1 := norm_sum_complex_sq_le univ (fun y : Y => ∑ a ∈ Bᶜ, φ.ofLp (y, some a))
    rw [Finset.card_univ] at hcs1
    have hcs2 : (∑ y : Y, ‖∑ a ∈ Bᶜ, φ.ofLp (y, some a)‖ ^ 2) ≤ N * ‖φ‖ ^ 2 := by
      calc
        (∑ y : Y, ‖∑ a ∈ Bᶜ, φ.ofLp (y, some a)‖ ^ 2) ≤
            ∑ y : Y, N * ∑ a ∈ Bᶜ, ‖φ.ofLp (y, some a)‖ ^ 2 :=
          Finset.sum_le_sum fun y _ =>
            (norm_sum_complex_sq_le Bᶜ _).trans
              (mul_le_mul_of_nonneg_right hcard_compl (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ = N * ∑ y : Y, ∑ a ∈ Bᶜ, ‖φ.ofLp (y, some a)‖ ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ N * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hφ_compl hNpos.le
    simp_rw [norm_mul, norm_pow, hinvN_norm, mul_pow, ← pow_mul]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    calc
      (B.card : ℝ) * (N * (N⁻¹ ^ 4 * ‖∑ y : Y, ∑ a ∈ Bᶜ, φ.ofLp (y, some a)‖ ^ 2)) ≤
          (B.card : ℝ) * (N * (N⁻¹ ^ 4 * (N * (N * ‖φ‖ ^ 2)))) := by
        gcongr
        exact hcs1.trans (mul_le_mul_of_nonneg_left hcs2 hNpos.le)
      _ = ((B.card : ℝ) / N) * ‖φ‖ ^ 2 := by field_simp
  refine le_of_eq_of_le (congrArg Norm.norm (a₂ := V₁ + V₂ + V₃ + V₄ + V₅ + V₆) ?_) ?_
  · ext ⟨u, d⟩
    cases d with
    | none => simp [V₁, V₂, V₃, V₄, V₅, V₆, projBVec]
    | some b =>
      by_cases hb : b ∈ B
      · simp only [V₁, V₂, V₃, V₄, V₅, V₆, projBVec, hb, ↓reduceIte, WithLp.ofLp_add,
          Pi.add_apply, localCompIso_apply_some B φ hsupp u hb, sC, invNC, N]
        ring
      · simp [V₁, V₂, V₃, V₄, V₅, V₆, projBVec, hb]
  · have htri : ‖V₁ + V₂ + V₃ + V₄ + V₅ + V₆‖ ≤
        ‖V₁‖ + ‖V₂‖ + ‖V₃‖ + ‖V₄‖ + ‖V₅‖ + ‖V₆‖ := by
      linarith [norm_add_le (V₁ + V₂ + V₃ + V₄ + V₅) V₆,
        norm_add_le (V₁ + V₂ + V₃ + V₄) V₅,
        norm_add_le (V₁ + V₂ + V₃) V₄,
        norm_add_le (V₁ + V₂) V₃,
        norm_add_le V₁ V₂]
    linarith

/-! ### 3. Two-coordinate non-colliding readout bound (`≤ 2 / √|Y|`) via duality -/

/-- Two-coordinate compression unitary `wLocal Y ⊗ wLocal Y` on `ℂ^{Option Y × Option Y}`. -/
noncomputable def wPair (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    EuclideanSpace ℂ (Option Y × Option Y) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Option Y × Option Y) :=
  let step1 : EuclideanSpace ℂ (Option Y × Option Y) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Option Y × Option Y) :=
    { toFun := fun φ => WithLp.toLp 2 fun ⟨d₁, d₂⟩ =>
        (wLocal Y (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁, d₂'))).ofLp d₂
      invFun := fun φ => WithLp.toLp 2 fun ⟨d₁, d₂⟩ =>
        (wLocal Y (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁, d₂'))).ofLp d₂
      map_add' := fun φ₁ φ₂ => by
        ext ⟨d₁, d₂⟩
        have : (WithLp.toLp 2 fun d₂' => (φ₁ + φ₂).ofLp (d₁, d₂')) =
            (WithLp.toLp 2 fun d₂' => φ₁.ofLp (d₁, d₂')) +
              (WithLp.toLp 2 fun d₂' => φ₂.ofLp (d₁, d₂')) := by ext d₂'; rfl
        dsimp only
        rw [this, map_add]
        rfl
      map_smul' := fun c φ => by
        ext ⟨d₁, d₂⟩
        have : (WithLp.toLp 2 fun d₂' => (c • φ).ofLp (d₁, d₂')) =
            c • (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁, d₂')) := by ext d₂'; rfl
        dsimp only
        rw [this, map_smul]
        rfl
      left_inv := fun φ => by
        ext ⟨d₁, d₂⟩
        exact congrArg (fun u => u.ofLp d₂)
          ((wLocal Y).left_inv (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁, d₂')))
      right_inv := fun φ => by
        ext ⟨d₁, d₂⟩
        exact congrArg (fun u => u.ofLp d₂)
          ((wLocal Y).right_inv (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁, d₂')))
      norm_map' := fun φ => by
        have hsq : ‖(WithLp.toLp 2 fun ⟨d₁, d₂⟩ =>
            (wLocal Y (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁, d₂'))).ofLp d₂ :
            EuclideanSpace ℂ (Option Y × Option Y))‖ ^ 2 = ‖φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let swap : EuclideanSpace ℂ (Option Y × Option Y) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Option Y × Option Y) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm (Option Y) (Option Y))
  step1.trans (swap.trans (step1.trans swap))

/-- Coordinate evaluation of `wPair Y` as iterated application of `wLocal Y`. -/
theorem wPair_apply {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (φ : EuclideanSpace ℂ (Option Y × Option Y)) (d₁ d₂ : Option Y) :
    (wPair Y φ).ofLp (d₁, d₂) =
      (wLocal Y (WithLp.toLp 2 fun d₁' =>
        (wLocal Y (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁', d₂'))).ofLp d₂)).ofLp d₁ := by
  rfl

private theorem wPair_ket_some {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] (y₁ y₂ : Y) :
    wPair Y (ket (some y₁, some y₂)) = prodState (wLocal Y (ket (some y₁)))
      (wLocal Y (ket (some y₂))) := by
  ext ⟨d₁, d₂⟩
  rw [wPair_apply, prodState_apply]
  have hinner1 (d₁' : Option Y) :
      (WithLp.toLp 2 fun d₂' =>
        (ket (some y₁, some y₂) : EuclideanSpace ℂ _).ofLp (d₁', d₂')) =
      ((ket (some y₁) : EuclideanSpace ℂ _).ofLp d₁') • ket (some y₂) := by
    ext d₂'
    by_cases h₁ : d₁' = some y₁ <;> by_cases h₂ : d₂' = some y₂ <;> simp [ket_apply, h₁, h₂]
  have hslice : (WithLp.toLp 2 fun d₁' =>
      (wLocal Y (WithLp.toLp 2 fun d₂' =>
        (ket (some y₁, some y₂) : EuclideanSpace ℂ _).ofLp (d₁', d₂'))).ofLp d₂) =
      ((wLocal Y (ket (some y₂))).ofLp d₂) • ket (some y₁) := by
    ext d₁'
    simp only [hinner1, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hslice, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Two-coordinate non-colliding readout bound**: for `|Y| ≥ 2` and any vector
`φ : EuclideanSpace ℂ (Option Y × Option Y)` vanishing on the colliding diagonal `(some y, some y)`,
the diagonal vector `y ↦ (wPair Y φ)(some y, some y)` has norm at most `(2 / √|Y|) ‖φ‖`. -/
theorem norm_wPair_diag_of_noncoll {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (hN2 : 2 ≤ Fintype.card Y) (φ : EuclideanSpace ℂ (Option Y × Option Y))
    (hnon : ∀ y : Y, φ.ofLp (some y, some y) = 0) :
    ‖(WithLp.toLp 2 fun y : Y => (wPair Y φ).ofLp (some y, some y) :
        EuclideanSpace ℂ Y)‖ ≤
      (2 / Real.sqrt (Fintype.card Y)) * ‖φ‖ := by
  let N : ℝ := Fintype.card Y
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN2R : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN2
  set c : EuclideanSpace ℂ Y := WithLp.toLp 2 fun y : Y => (wPair Y φ).ofLp (some y, some y)
  by_cases hc0 : ‖c‖ = 0
  · rw [hc0]
    positivity
  have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
  have hwPair_diag_inner (y : Y) :
      inner ℂ (wPair Y (ket (some y, some y))) φ = c.ofLp y := by
    let u := wLocal Y (ket (some y))
    change inner ℂ (wPair Y (ket (some y, some y))) φ = (wPair Y φ).ofLp (some y, some y)
    rw [wPair_ket_some, wPair_apply, wLocal_apply_eq_inner]
    have hslice_inner (d₁' : Option Y) :
        (wLocal Y (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁', d₂'))).ofLp (some y) =
          inner ℂ u (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁', d₂')) :=
      wLocal_apply_eq_inner _ (some y)
    simp_rw [hslice_inner]
    change inner ℂ (prodState u u) φ =
      inner ℂ u (WithLp.toLp 2 fun d₁' => inner ℂ u (WithLp.toLp 2 fun d₂' => φ.ofLp (d₁', d₂')))
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun d₁' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₂' _ => ?_
    rw [prodState_apply, star_mul]
    ring
  let Ψ : EuclideanSpace ℂ (Option Y × Option Y) :=
    ∑ y : Y, c.ofLp y • wPair Y (ket (some y, some y))
  have hΨ_eq : Ψ = wPair Y (∑ y : Y, c.ofLp y • ket (some y, some y)) := by
    simp only [Ψ, map_sum, map_smul]
  have hΨ_norm : ‖Ψ‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [hΨ_eq, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hket_eval (d₁ d₂ : Option Y) :
        (∑ y : Y, c.ofLp y • (ket (some y, some y) : EuclideanSpace ℂ _)).ofLp (d₁, d₂) =
          match d₁, d₂ with
          | some y₁, some y₂ => if y₁ = y₂ then c.ofLp y₁ else 0
          | _, _ => 0 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      cases d₁ with
      | none => simp [ket_apply]
      | some y₁ =>
        cases d₂ with
        | none => simp [ket_apply]
        | some y₂ =>
          by_cases h : y₁ = y₂
          · subst h
            rw [Finset.sum_eq_single y₁ (fun y _ hy => by simp [ket_apply, hy.symm]) (by simp)]
            simp [ket_apply]
          · simp only [h, ↓reduceIte]
            refine Finset.sum_eq_zero fun y _ => ?_
            by_cases hy : y = y₁
            · subst hy; simp [ket_apply, Ne.symm h]
            · simp [ket_apply, Ne.symm hy]
    simp_rw [hket_eval, Fintype.sum_option]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Finset.sum_const_zero, zero_add]
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_eq_single y₁ (fun y₂ _ hy₂ => by simp [Ne.symm hy₂]) (by simp)]
    simp
  let PnonΨ : EuclideanSpace ℂ (Option Y × Option Y) :=
    WithLp.toLp 2 fun ⟨d₁, d₂⟩ =>
      match d₁, d₂ with
      | some y₁, some y₂ => if y₁ = y₂ then 0 else Ψ.ofLp (some y₁, some y₂)
      | d₁, d₂ => Ψ.ofLp (d₁, d₂)
  have hpair : (‖c‖ ^ 2 : ℝ) = RCLike.re (inner ℂ PnonΨ φ) := by
    have h1 : ((‖c‖ ^ 2 : ℝ) : ℂ) = inner ℂ Ψ φ := by
      simp only [Ψ, sum_inner, inner_smul_left]
      calc
        ((‖c‖ ^ 2 : ℝ) : ℂ) = ∑ y : Y, starRingEnd ℂ (c.ofLp y) * c.ofLp y := by
          rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm]
        _ = ∑ y : Y, starRingEnd ℂ (c.ofLp y) * inner ℂ (wPair Y (ket (some y, some y))) φ := by
          refine Finset.sum_congr rfl fun y _ => congrArg (starRingEnd ℂ (c.ofLp y) * ·) ?_
          exact (hwPair_diag_inner y).symm
    have h2 : inner ℂ PnonΨ φ = inner ℂ Ψ φ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      cases d₁ with
      | none => rfl
      | some y₁ =>
        cases d₂ with
        | none => rfl
        | some y₂ =>
          by_cases h : y₁ = y₂
          · subst h; simp [PnonΨ, hnon y₁]
          · simp [PnonΨ, h]
    rw [h2, ← h1]
    exact (Complex.ofReal_re _).symm
  have hΨ_diag (z : Y) :
      Ψ.ofLp (some z, some z) =
        (((1 - 2 / N : ℝ) : ℂ)) * c.ofLp z + (((1 / N ^ 2 : ℝ) : ℂ)) * ∑ y : Y, c.ofLp y := by
    simp only [Ψ, wPair_ket_some, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, prodState_apply, smul_eq_mul]
    have hw_some (y : Y) : (wLocal Y (ket (some y))).ofLp (some z) =
        (if z = y then (1 : ℂ) else 0) - ((N⁻¹ : ℝ) : ℂ) := by
      rw [wLocal_ket_some]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, vRefl,
        WithLp.ofLp_sub, Pi.sub_apply, ket_apply, unifSome, smul_eq_mul, reduceCtorEq, ↓reduceIte,
        zero_sub, mul_neg]
      have hsqN :
          (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = ((N⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hNpos.le]
      rw [hsqN, ← sub_eq_add_neg]
      by_cases hzy : z = y <;> simp [hzy]
    simp_rw [hw_some]
    have hsplit_y (y : Y) :
        c.ofLp y * (((if z = y then (1 : ℂ) else 0) - ((N⁻¹ : ℝ) : ℂ)) *
          ((if z = y then (1 : ℂ) else 0) - ((N⁻¹ : ℝ) : ℂ))) =
        (if y = z then (((1 - 2 / N : ℝ) : ℂ)) * c.ofLp z else 0) +
          (((1 / N ^ 2 : ℝ) : ℂ)) * c.ofLp y := by
      by_cases hyz : y = z
      · subst hyz
        simp only [↓reduceIte]
        push_cast
        ring
      · have hzy : z ≠ y := Ne.symm hyz
        simp only [hyz, hzy, ↓reduceIte, zero_sub, zero_add]
        push_cast
        ring
    simp_rw [hsplit_y, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ]
    simp
  have hdiag_ge : (1 - 4 / N) * ‖c‖ ^ 2 ≤ ∑ z : Y, ‖Ψ.ofLp (some z, some z)‖ ^ 2 := by
    set S : ℂ := ∑ y : Y, c.ofLp y
    set α : ℝ := 1 - 2 / N
    set β : ℝ := 1 / N ^ 2
    have hα_nn : 0 ≤ α := by dsimp only [α]; rw [sub_nonneg, div_le_one hNpos]; exact hN2R
    have hβ_nn : 0 ≤ β := by positivity
    have hexpand : (∑ z : Y, ‖Ψ.ofLp (some z, some z)‖ ^ 2) =
        α ^ 2 * ‖c‖ ^ 2 + (2 * α * β + N * β ^ 2) * ‖S‖ ^ 2 := by
      have hterm (z : Y) : ‖Ψ.ofLp (some z, some z)‖ ^ 2 =
          α ^ 2 * ‖c.ofLp z‖ ^ 2 + β ^ 2 * ‖S‖ ^ 2 +
            2 * α * β * ((c.ofLp z).re * S.re + (c.ofLp z).im * S.im) := by
        rw [hΨ_diag z]
        change ‖(α : ℂ) * c.ofLp z + (β : ℂ) * S‖ ^ 2 = _
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          add_zero]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hre_sum : (∑ z : Y, ((c.ofLp z).re * S.re + (c.ofLp z).im * S.im)) = ‖S‖ ^ 2 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.re_sum, ← Complex.im_sum]
        change S.re * S.re + S.im * S.im = ‖S‖ ^ 2
        rw [Complex.sq_norm, Complex.normSq_apply]
      rw [hre_sum, ← EuclideanSpace.norm_sq_eq]
      ring
    rw [hexpand]
    have hα2 : 1 - 4 / N ≤ α ^ 2 := by
      dsimp only [α]
      have : (0 : ℝ) ≤ (2 / N) ^ 2 := sq_nonneg _
      linarith [show (1 - 2 / N) ^ 2 = 1 - 4 / N + (2 / N) ^ 2 by ring]
    have hS_nn : 0 ≤ (2 * α * β + N * β ^ 2) * ‖S‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖c‖]
  have hPnon_sq : ‖PnonΨ‖ ^ 2 ≤ (4 / N) * ‖c‖ ^ 2 := by
    have hdiff : ‖Ψ‖ ^ 2 - ‖PnonΨ‖ ^ 2 = ∑ z : Y, ‖Ψ.ofLp (some z, some z)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      simp_rw [Fintype.sum_option]
      simp only [PnonΨ, sub_self, zero_add, add_sub_add_left_eq_sub]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [← Finset.sum_sub_distrib,
        Finset.sum_eq_single y₁ (fun y₂ _ hy₂ => by simp [Ne.symm hy₂]) (by simp)]
      simp
    linarith [hΨ_norm, hdiag_ge]
  have hPnon_norm : ‖PnonΨ‖ ≤ (2 / Real.sqrt N) * ‖c‖ := by
    have hrhs_sq : ((2 / Real.sqrt N) * ‖c‖) ^ 2 = (4 / N) * ‖c‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hNpos.le]
      norm_num
    exact (abs_le_of_sq_le_sq' (hrhs_sq ▸ hPnon_sq) (by positivity)).2
  have hcs : ‖c‖ ^ 2 ≤ ‖PnonΨ‖ * ‖φ‖ := by
    rw [hpair]
    exact (le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm PnonΨ φ))
  have hmul := le_trans hcs (mul_le_mul_of_nonneg_right hPnon_norm (norm_nonneg φ))
  have : ‖c‖ * ‖c‖ ≤ ‖c‖ * ((2 / Real.sqrt N) * ‖φ‖) := by
    calc
      ‖c‖ * ‖c‖ = ‖c‖ ^ 2 := (sq ‖c‖).symm
      _ ≤ (2 / Real.sqrt N) * ‖c‖ * ‖φ‖ := hmul
      _ = ‖c‖ * ((2 / Real.sqrt N) * ‖φ‖) := by ring
  exact le_of_mul_le_mul_left this hc_pos

/-! ### 4. Partial-database size and collision excess -/

/-- Number of defined (`isSome`) entries in a partial database `D : ι → Option Y`. -/
def dbSize {ι Y : Type*} [Fintype ι] (D : ι → Option Y) : ℕ :=
  (univ.filter fun x => (D x).isSome).card

/-- The empty partial database `fun _ => none` has size `0`. -/
@[simp]
theorem dbSize_const_none (ι Y : Type*) [Fintype ι] :
    dbSize (fun _ : ι => (none : Option Y)) = 0 := by
  simp [dbSize]

/-- Set of recorded output values in a partial database `D : ι → Option Y`. -/
def dbImage {ι Y : Type*} [Fintype ι] [DecidableEq Y] (D : ι → Option Y) : Finset Y :=
  univ.biUnion fun x => match D x with | none => ∅ | some y => {y}

/-- Collision excess `dbSize D - (dbImage D).card` of a partial database `D : ι → Option Y`. -/
def collExcess {ι Y : Type*} [Fintype ι] [DecidableEq Y] (D : ι → Option Y) : ℕ :=
  dbSize D - (dbImage D).card

/-- Collision excess never exceeds database size. -/
theorem collExcess_le_dbSize {ι Y : Type*} [Fintype ι] [DecidableEq Y] (D : ι → Option Y) :
    collExcess D ≤ dbSize D := by
  exact Nat.sub_le _ _

/-- The cardinality of `dbImage D` is at most `dbSize D`. -/
theorem card_dbImage_le_dbSize {ι Y : Type*} [Fintype ι] [DecidableEq Y]
    (D : ι → Option Y) : (dbImage D).card ≤ dbSize D := by
  unfold dbImage dbSize
  have hrew : (univ.biUnion fun x => match D x with | none => (∅ : Finset Y) | some y => {y}) =
      (univ.filter fun x => (D x).isSome).biUnion
        fun x => match D x with | none => ∅ | some y => {y} := by
    ext y
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    refine ⟨fun ⟨x, hx⟩ => ⟨x, ?_, hx⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩
    cases hDx : D x <;> simp [hDx] at hx ⊢
  rw [hrew]
  refine (Finset.card_biUnion_le).trans ?_
  calc
    (∑ x ∈ univ.filter fun x => (D x).isSome,
        (match D x with | none => (∅ : Finset Y) | some y => {y}).card) ≤
        ∑ _x ∈ univ.filter fun x => (D x).isSome, 1 := by
      refine Finset.sum_le_sum fun x _ => ?_
      cases D x <;> simp
    _ = (univ.filter fun x => (D x).isSome).card := by simp

/-- Effect of updating a cleared coordinate `x` to `d : Option Y` on `dbSize`. -/
theorem dbSize_update_none {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → Option Y) (x : ι) (d : Option Y) :
    dbSize (Function.update (Function.update D x none) x d) =
      dbSize (Function.update D x none) + if d.isSome then 1 else 0 := by
  rw [Function.update_idem]
  set D₀ := Function.update D x none
  have hD₀x : (D₀ x).isSome = false := by simp [D₀]
  unfold dbSize
  cases d with
  | none =>
    have : Function.update D x none = D₀ := rfl
    simp [this]
  | some y =>
    have hfilt : (univ.filter fun i => (Function.update D x (some y) i).isSome) =
        insert x (univ.filter fun i => (D₀ i).isSome) := by
      ext i
      by_cases hix : i = x
      · subst hix; simp
      · simp [D₀, hix]
    have hnot : x ∉ univ.filter fun i => (D₀ i).isSome := by simp [hD₀x]
    rw [hfilt, Finset.card_insert_of_notMem hnot]
    simp

/-- Exact update law for `collExcess`: setting coordinate `x` (relative to `D₀ = update D x none`)
to `d` increments `collExcess` by `1` if `d = some y` with `y ∈ dbImage D₀`, and by `0`
otherwise. -/
theorem collExcess_update {ι Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Y]
    (D : ι → Option Y) (x : ι) (d : Option Y) :
    let D₀ := Function.update D x none
    collExcess (Function.update D₀ x d) =
      collExcess D₀ +
        match d with
        | none => 0
        | some y => if y ∈ dbImage D₀ then 1 else 0 := by
  intro D₀
  have hle₀ := card_dbImage_le_dbSize D₀
  have hsz : dbSize (Function.update D₀ x d) = dbSize D₀ + if d.isSome then 1 else 0 :=
    dbSize_update_none D x d
  change dbSize (Function.update D₀ x d) - (dbImage (Function.update D₀ x d)).card = _
  rw [hsz]
  cases d with
  | none =>
    have : Function.update D₀ x none = D₀ := by
      ext i; by_cases h : i = x <;> simp [D₀, h]
    simp [this, collExcess]
  | some y =>
    have himg : dbImage (Function.update D₀ x (some y)) = insert y (dbImage D₀) := by
      ext z
      simp only [dbImage, mem_biUnion, mem_univ, true_and, mem_insert]
      refine ⟨fun ⟨i, hi⟩ => ?_, fun hz => ?_⟩
      · by_cases hix : i = x
        · subst hix
          simp only [Function.update_self, mem_singleton] at hi
          exact Or.inl hi
        · simp only [Function.update_of_ne hix] at hi
          exact Or.inr ⟨i, hi⟩
      · rcases hz with rfl | ⟨i, hi⟩
        · exact ⟨x, by simp⟩
        · have hix : i ≠ x := by
            rintro rfl
            simp [D₀] at hi
          exact ⟨i, by simp [hix, hi]⟩
    rw [himg]
    by_cases hy : y ∈ dbImage D₀
    · rw [Finset.insert_eq_of_mem hy]
      simp only [Option.isSome_some, ↓reduceIte, hy, collExcess]
      omega
    · rw [Finset.card_insert_of_notMem hy]
      simp only [Option.isSome_some, ↓reduceIte, hy, collExcess]
      omega

/-- If `S` indexes a subset of `K` pairwise disjoint pairs whose endpoints both evaluate in `D` to
the same `some y`, then `S.card ≤ collExcess D`. -/
theorem card_colliding_le_collExcess {ι Y : Type*} [Fintype ι]
    [DecidableEq Y] {K : ℕ} (D : ι → Option Y) (pairs : Fin K → ι × ι)
    (hinj : Function.Injective (fun jb : Fin K × Bool =>
      if jb.2 then (pairs jb.1).2 else (pairs jb.1).1))
    (S : Finset (Fin K))
    (hS : ∀ j ∈ S, ∃ y : Y, D (pairs j).1 = some y ∧ D (pairs j).2 = some y) :
    S.card ≤ collExcess D := by
  classical
  have hfib_sum : dbSize D = ∑ y ∈ dbImage D, (univ.filter fun x => D x = some y).card := by
    unfold dbSize
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, dbImage]
      cases hDx : D x with
      | none => simp
      | some y =>
        simp only [Option.isSome_some, true_iff]
        exact ⟨y, ⟨x, by simp [hDx]⟩, rfl⟩
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
      exact hne (Option.some.inj (hx₁.symm.trans hx₂))
  have hpos_fib : ∀ y ∈ dbImage D, 1 ≤ (univ.filter fun x => D x = some y).card := by
    intro y hy
    simp only [dbImage, mem_biUnion, mem_univ, true_and] at hy
    obtain ⟨x, hx⟩ := hy
    cases hDx : D x with
    | none => simp [hDx] at hx
    | some z =>
      simp only [hDx, mem_singleton] at hx
      subst hx
      exact Finset.card_pos.mpr ⟨x, by simp [hDx]⟩
  have hexcess :
      collExcess D = ∑ y ∈ dbImage D, ((univ.filter fun x => D x = some y).card - 1) := by
    unfold collExcess
    rw [hfib_sum]
    have hsum1 : (dbImage D).card = ∑ _y ∈ dbImage D, 1 := by simp
    have hadd : (∑ y ∈ dbImage D, ((univ.filter fun x => D x = some y).card - 1)) +
        ∑ _y ∈ dbImage D, 1 = ∑ y ∈ dbImage D, (univ.filter fun x => D x = some y).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy => Nat.sub_add_cancel (hpos_fib y hy)
    omega
  rw [hexcess]
  have hpart : S.card = ∑ y ∈ dbImage D,
      (S.filter fun j => D (pairs j).1 = some y ∧ D (pairs j).2 = some y).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [mem_biUnion, mem_filter]
      refine ⟨fun hj => ?_, fun ⟨_, _, hj, _⟩ => hj⟩
      obtain ⟨y, hy₁, hy₂⟩ := hS j hj
      exact ⟨y, Finset.mem_biUnion.mpr ⟨(pairs j).1, mem_univ _, by simp [hy₁]⟩, hj, hy₁, hy₂⟩
    · intro y₁ _ y₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [mem_filter] at hj₁ hj₂
      exact hne (Option.some.inj (hj₁.2.1.symm.trans hj₂.2.1))
  rw [hpart]
  refine Finset.sum_le_sum fun y _ => ?_
  set Sj := S.filter fun j => D (pairs j).1 = some y ∧ D (pairs j).2 = some y
  by_cases hSj : Sj.card = 0
  · rw [hSj]; exact Nat.zero_le _
  · let emb : (↥Sj × Bool) ↪ ↥(univ.filter fun x => D x = some y) :=
      { toFun := fun ⟨⟨j, hj⟩, b⟩ =>
          ⟨if b then (pairs j).2 else (pairs j).1, by
            have hj' := (Finset.mem_filter.mp hj).2
            cases b <;> simp [hj'.1, hj'.2]⟩
        inj' := fun ⟨⟨j₁, _⟩, b₁⟩ ⟨⟨j₂, _⟩, b₂⟩ h => by
          obtain ⟨rfl, rfl⟩ :=
            Prod.mk.inj (hinj (a₁ := (j₁, b₁)) (a₂ := (j₂, b₂)) (congrArg Subtype.val h))
          rfl }
    have h2 : 2 * Sj.card ≤ (univ.filter fun x => D x = some y).card := by
      have hc := Fintype.card_le_of_embedding emb
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hc
      omega
    omega

-- Non-vacuity check on `Bool → Option Bool`: a two-point collision has excess `1`.
example : collExcess (fun _ : Bool => some true) = 1 := by
  decide

end PaperLib.Computability.QueryComplexity
