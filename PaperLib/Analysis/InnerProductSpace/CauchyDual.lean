module

public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import PaperLib.Analysis.InnerProductSpace.CowenDouglas
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic

import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Hyperrange, Cauchy Dual, and Shimorin Wandering Subspace Theory

Hilbert-space and normed-space operator theory for the hyperrange `⋂ n, ran(T^n)` of
left-invertible bounded linear operators, the Cauchy dual `T' = T ∘L (T† ∘L T)⁻¹`, and Shimorin's
wandering subspace duality relating the iterates of `ker(T†)` under `T'` to the orthogonal
complement of the hyperrange.

## Main declarations

* `ContinuousLinearMap.hyperrange_le_range_pow`, `ContinuousLinearMap.hyperrange_le_range`,
  `ContinuousLinearMap.hyperrange_zero`, `ContinuousLinearMap.hyperrange_one`,
  `ContinuousLinearMap.image_hyperrange_eq_of_isLeftInvertible`,
  `ContinuousLinearMap.map_hyperrange_eq_of_isLeftInvertible`,
  `ContinuousLinearMap.isClosed_hyperrange_of_isLeftInvertible`:
  structural properties of the canonical hyperrange `T.hyperrange`, including surjectivity of
  `T` on `T.hyperrange` and closedness of `T.hyperrange` for left-invertible operators.
* `ContinuousLinearMap.isLeftInvertible_iff_range_adjoint_eq_top`,
  `ContinuousLinearMap.isLeftInvertible_iff_isUnit_adjoint_comp_self`,
  `ContinuousLinearMap.cauchyDual`, `ContinuousLinearMap.cauchyDual_def`,
  `ContinuousLinearMap.cauchyDual_apply`,
  `ContinuousLinearMap.adjoint_cauchyDual_eq_canonicalLeftInverse`,
  `ContinuousLinearMap.adjoint_cauchyDual_comp_self`,
  `ContinuousLinearMap.adjoint_comp_cauchyDual`,
  `ContinuousLinearMap.isLeftInvertible_cauchyDual`,
  `ContinuousLinearMap.cauchyDual_cauchyDual`,
  `ContinuousLinearMap.ker_adjoint_cauchyDual_eq`,
  `ContinuousLinearMap.cauchyDual_eq_self_of_isometry`,
  `ContinuousLinearMap.cauchyDual_smul`:
  Hilbert-space characterizations of left-invertibility and the involution properties of the
  Cauchy dual.
* `ContinuousLinearMap.orthogonal_iSup_map_ker_adjoint_cauchyDual_eq_hyperrange`,
  `ContinuousLinearMap.topologicalClosure_iSup_map_ker_adjoint_cauchyDual_eq_orthogonal`,
  `ContinuousLinearMap.topologicalClosure_iSup_map_ker_adjoint_cauchyDual_eq_top_iff`,
  `ContinuousLinearMap.adjoint_mapsTo_hyperrange_of_isometry`,
  `ContinuousLinearMap.pairwise_isOrtho_map_ker_adjoint_of_isometry`,
  `ContinuousLinearMap.topologicalClosure_iSup_map_ker_adjoint_eq_orthogonal_hyperrange`:
  Shimorin's wandering subspace duality theorem for left-invertible operators and hyperrange
  orthogonality helpers for isometries.
* `ContinuousLinearMap.isLeftInvertible_forwardShift`,
  `ContinuousLinearMap.hyperrange_forwardShift`, `ContinuousLinearMap.cauchyDual_forwardShift`,
  `ContinuousLinearMap.cauchyDual_two_smul_forwardShift`,
  `ContinuousLinearMap.hyperrange_id_complex`:
  concrete non-degenerate witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` and `ℂ` under standard Lean axioms.
-/

public section
noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace Topology

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

/-! ### Section 1: Hyperrange of Left-Invertible Operators -/

section HyperrangeBasic

variable {𝕜 H : Type*} [NormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- `T.hyperrange` is contained in the range of `T ^ n` for every `n : ℕ`. -/
theorem hyperrange_le_range_pow (T : H →L[𝕜] H) (n : ℕ) :
    T.hyperrange ≤ LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H) :=
  fun _ hx ↦ (mem_hyperrange_iff.mp hx) n

/-- `T.hyperrange` is contained in the range of `T`. -/
theorem hyperrange_le_range (T : H →L[𝕜] H) :
    T.hyperrange ≤ LinearMap.range (T : H →ₗ[𝕜] H) := by
  simpa only [pow_one] using T.hyperrange_le_range_pow 1

/-- The hyperrange of the zero operator is `⊥`. -/
@[simp]
theorem hyperrange_zero : (0 : H →L[𝕜] H).hyperrange = ⊥ := by
  refine le_bot_iff.mp ((0 : H →L[𝕜] H).hyperrange_le_range.trans ?_)
  rintro _ ⟨x, rfl⟩
  simp

/-- The hyperrange of the identity operator is `⊤`. -/
@[simp]
theorem hyperrange_one : (1 : H →L[𝕜] H).hyperrange = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_hyperrange_iff.mpr fun n ↦ ⟨x, by simp⟩

end HyperrangeBasic

section HyperrangeLeftInvertible

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

private lemma pow_comp_pow_eq_one_of_comp_eq_one {L T : H →L[𝕜] H} (hLT : L ∘L T = 1) :
    ∀ n : ℕ, (L ^ n) ∘L (T ^ n) = 1
  | 0 => by rw [pow_zero, pow_zero, one_def, id_comp]
  | k + 1 => by
    calc (L ^ (k + 1)) ∘L (T ^ (k + 1))
        = (L ^ k) ∘L (L ∘L T) ∘L (T ^ k) := by
          rw [pow_succ, pow_succ', mul_def, mul_def, comp_assoc, comp_assoc]
      _ = (L ^ k) ∘L (T ^ k) := by rw [hLT, one_def, id_comp]
      _ = 1 := pow_comp_pow_eq_one_of_comp_eq_one hLT k

/-- If `T : H →L[𝕜] H` is left-invertible, then `T` maps `T.hyperrange` onto `T.hyperrange`. -/
theorem image_hyperrange_eq_of_isLeftInvertible {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) :
    T '' (T.hyperrange : Set H) = (T.hyperrange : Set H) := by
  obtain ⟨L, hLT⟩ := (isLeftInvertible_iff T).mp hL
  ext x
  simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨by rintro ⟨y, hy, rfl⟩; exact T.mapsTo_hyperrange hy, fun hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := T.hyperrange_le_range hx
  refine ⟨y, mem_hyperrange_iff.mpr fun n ↦ ?_, rfl⟩
  obtain ⟨z, hz⟩ := (mem_hyperrange_iff.mp hx) (n + 1)
  rw [pow_succ'] at hz
  have h2 := congrArg L hz
  change (L.comp T) ((T ^ n) z) = (L.comp T) y at h2
  rw [hLT, id_apply, id_apply] at h2
  exact ⟨z, h2⟩

/-- Submodule-map formulation of `image_hyperrange_eq_of_isLeftInvertible`. -/
theorem map_hyperrange_eq_of_isLeftInvertible {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) :
    T.hyperrange.map (T : H →ₗ[𝕜] H) = T.hyperrange := by
  ext x
  simp only [Submodule.mem_map, coe_coe]
  exact Set.ext_iff.mp (image_hyperrange_eq_of_isLeftInvertible hL) x

/-- If `T : H →L[𝕜] H` is left-invertible, then `T.hyperrange` is closed. -/
theorem isClosed_hyperrange_of_isLeftInvertible {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) :
    IsClosed (T.hyperrange : Set H) := by
  obtain ⟨L, hLT⟩ := (isLeftInvertible_iff T).mp hL
  have hLT' : L ∘L T = 1 := by simpa [one_def] using hLT
  have hset : (T.hyperrange : Set H) =
      ⋂ n : ℕ, (LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H) : Set H) := by
    ext x
    simp only [SetLike.mem_coe, mem_hyperrange_iff, Set.mem_iInter, LinearMap.mem_range, coe_coe]
  rw [hset]
  refine isClosed_iInter fun n ↦ ?_
  have hpow : (L ^ n) ∘L (T ^ n) = 1 := pow_comp_pow_eq_one_of_comp_eq_one hLT' n
  have hrange : (LinearMap.range ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H) : Set H) =
      (LinearMap.ker ((1 - (T ^ n) ∘L (L ^ n) : H →L[𝕜] H) : H →ₗ[𝕜] H) : Set H) := by
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker, coe_coe, sub_apply,
      one_apply_eq_self, comp_apply, sub_eq_zero]
    refine ⟨?_, fun hy ↦ ⟨(L ^ n) y, hy.symm⟩⟩
    rintro ⟨x, rfl⟩
    have hx : (L ^ n) ((T ^ n) x) = x := by
      simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hpow x
    rw [hx]
  rw [hrange]
  exact (1 - (T ^ n) ∘L (L ^ n)).isClosed_ker

end HyperrangeLeftInvertible

/-! ### Section 2: Left-Invertibility and the Cauchy Dual -/

section CauchyDual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Cauchy dual `T' = T ∘L (T† ∘L T)⁻¹` of a bounded operator `T : H →L[𝕜] H`. -/
def cauchyDual (T : H →L[𝕜] H) : H →L[𝕜] H :=
  T ∘L Ring.inverse (T† ∘L T)

/-- Unfolds `ContinuousLinearMap.cauchyDual`. -/
theorem cauchyDual_def (T : H →L[𝕜] H) :
    T.cauchyDual = T ∘L Ring.inverse (T† ∘L T) := by
  rfl

/-- Pointwise evaluation of `ContinuousLinearMap.cauchyDual`. -/
@[simp, grind =]
theorem cauchyDual_apply (T : H →L[𝕜] H) (x : H) :
    T.cauchyDual x = T (Ring.inverse (T† ∘L T) x) := by
  rfl

/-- A bounded operator `T` on a complete Hilbert space is left-invertible iff `T†` is surjective. -/
theorem isLeftInvertible_iff_range_adjoint_eq_top {T : H →L[𝕜] H} :
    T.IsLeftInvertible ↔ LinearMap.range ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H) = ⊤ := by
  rw [isLeftInvertible_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun hsurj ↦
    ⟨canonicalLeftInverse T, by simpa [one_def] using canonicalLeftInverse_comp_self hsurj⟩⟩
  have hL' : L ∘L T = 1 := by simpa [one_def] using hL
  have hadj : T† ∘L L† = 1 := by
    simpa only [adjoint_comp, adjoint_one] using congrArg ContinuousLinearMap.adjoint hL'
  exact LinearMap.range_eq_top.mpr fun y ↦ ⟨(L†) y, DFunLike.congr_fun hadj y⟩

/-- A bounded operator `T` on a complete Hilbert space is left-invertible iff `T† ∘L T` is a
unit. -/
theorem isLeftInvertible_iff_isUnit_adjoint_comp_self {T : H →L[𝕜] H} :
    T.IsLeftInvertible ↔ IsUnit (T† ∘L T) := by
  refine ⟨fun hL ↦ isUnit_adjoint_comp_self_of_range_adjoint_eq_top
      (isLeftInvertible_iff_range_adjoint_eq_top.mp hL), fun hu ↦ ?_⟩
  rw [isLeftInvertible_iff]
  refine ⟨Ring.inverse (T† ∘L T) ∘L T†, ?_⟩
  have h1 : (Ring.inverse (T† ∘L T) ∘L T†) ∘L T = 1 := by
    rw [comp_assoc]
    exact Ring.inverse_mul_cancel _ hu
  simpa [one_def] using h1

/-- The adjoint of `T.cauchyDual` coincides with `canonicalLeftInverse T`. -/
theorem adjoint_cauchyDual_eq_canonicalLeftInverse (T : H →L[𝕜] H) :
    (T.cauchyDual)† = canonicalLeftInverse T := by
  have hsa : (T† ∘L T)† = T† ∘L T := (isPositive_adjoint_comp_self T).isSelfAdjoint.adjoint_eq
  rw [cauchyDual_def, canonicalLeftInverse_def, adjoint_comp, ← ringInverse_adjoint, hsa]

/-- For left-invertible `T`, `(T.cauchyDual)†` is a left inverse of `T`. -/
theorem adjoint_cauchyDual_comp_self {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) :
    (T.cauchyDual)† ∘L T = 1 := by
  rw [adjoint_cauchyDual_eq_canonicalLeftInverse, canonicalLeftInverse_def, comp_assoc]
  exact Ring.inverse_mul_cancel _ (isLeftInvertible_iff_isUnit_adjoint_comp_self.mp hL)

/-- For left-invertible `T`, `T† ∘L T.cauchyDual = 1`. -/
theorem adjoint_comp_cauchyDual {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) :
    T† ∘L T.cauchyDual = 1 := by
  simpa only [adjoint_comp, adjoint_adjoint, adjoint_one] using
    congrArg ContinuousLinearMap.adjoint (adjoint_cauchyDual_comp_self hL)

/-- If `T` is left-invertible, then `T.cauchyDual` is left-invertible (with left inverse `T†`). -/
theorem isLeftInvertible_cauchyDual {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) :
    T.cauchyDual.IsLeftInvertible :=
  (isLeftInvertible_iff _).mpr ⟨T†, by simpa [one_def] using adjoint_comp_cauchyDual hL⟩

/-- The Cauchy dual is an involution on left-invertible operators: `(T')' = T`. -/
theorem cauchyDual_cauchyDual {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) :
    T.cauchyDual.cauchyDual = T := by
  obtain ⟨u, hu_eq⟩ := isLeftInvertible_iff_isUnit_adjoint_comp_self.mp hL
  have hinv_u : Ring.inverse (T† ∘L T) = (↑u⁻¹ : H →L[𝕜] H) := by rw [← hu_eq, Ring.inverse_unit]
  have hadj_u : ((↑u⁻¹ : H →L[𝕜] H))† = (↑u⁻¹ : H →L[𝕜] H) := by
    have hsa : (T† ∘L T)† = T† ∘L T := (isPositive_adjoint_comp_self T).isSelfAdjoint.adjoint_eq
    rw [← hinv_u, ← ringInverse_adjoint, hsa]
  have hgram : (T.cauchyDual)† ∘L T.cauchyDual = (↑u⁻¹ : H →L[𝕜] H) := by
    rw [cauchyDual_def, adjoint_comp, hinv_u, hadj_u]
    calc ((↑u⁻¹ : H →L[𝕜] H) ∘L T†) ∘L (T ∘L (↑u⁻¹ : H →L[𝕜] H))
        = (↑u⁻¹ : H →L[𝕜] H) ∘L (T† ∘L T) ∘L (↑u⁻¹ : H →L[𝕜] H) := by simp only [comp_assoc]
      _ = ((↑u⁻¹ : H →L[𝕜] H) * (u : H →L[𝕜] H)) * (↑u⁻¹ : H →L[𝕜] H) := by rw [← hu_eq]; rfl
      _ = (↑u⁻¹ : H →L[𝕜] H) := by rw [u.inv_mul, one_mul]
  rw [cauchyDual_def T.cauchyDual, hgram, Ring.inverse_unit, inv_inv, cauchyDual_def T, hinv_u,
    comp_assoc]
  have hinv_mul : (↑u⁻¹ : H →L[𝕜] H) ∘L (u : H →L[𝕜] H) = 1 := u.inv_mul
  rw [hinv_mul, one_def, comp_id]

/-- For left-invertible `T`, `ker ((T.cauchyDual)†) = ker (T†)`. -/
theorem ker_adjoint_cauchyDual_eq {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) :
    LinearMap.ker (((T.cauchyDual)† : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
  obtain ⟨u, hu_eq⟩ := isLeftInvertible_iff_isUnit_adjoint_comp_self.mp hL
  have hinv_u : Ring.inverse (T† ∘L T) = (↑u⁻¹ : H →L[𝕜] H) := by rw [← hu_eq, Ring.inverse_unit]
  ext x
  rw [adjoint_cauchyDual_eq_canonicalLeftInverse, canonicalLeftInverse_def, hinv_u,
    LinearMap.mem_ker, LinearMap.mem_ker, coe_coe, coe_coe, comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have h1 := congrArg (u : H →L[𝕜] H) h
  have hu_mul : (u : H →L[𝕜] H) ((↑u⁻¹ : H →L[𝕜] H) ((T†) x)) = (T†) x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using DFunLike.congr_fun u.mul_inv ((T†) x)
  rwa [hu_mul, map_zero] at h1

/-- For an isometry `T` (`T† ∘L T = 1`), the Cauchy dual of `T` is `T` itself. -/
@[simp]
theorem cauchyDual_eq_self_of_isometry {T : H →L[𝕜] H} (hisom : T† ∘L T = 1) :
    T.cauchyDual = T := by
  rw [cauchyDual_def, hisom, Ring.inverse_one, one_def, comp_id]

/-- The Cauchy dual of the identity operator is the identity operator. -/
@[simp]
theorem cauchyDual_one : (1 : H →L[𝕜] H).cauchyDual = 1 :=
  cauchyDual_eq_self_of_isometry (by rw [adjoint_one, one_def, id_comp])

/-- For any nonzero scalar `c : 𝕜` and left-invertible `T`, the Cauchy dual scales conjugate-
inversely: `(c • T).cauchyDual = (starRingEnd 𝕜 c)⁻¹ • T.cauchyDual`. -/
theorem cauchyDual_smul {T : H →L[𝕜] H} (hL : T.IsLeftInvertible) {c : 𝕜} (hc : c ≠ 0) :
    (c • T).cauchyDual = (starRingEnd 𝕜 c)⁻¹ • T.cauchyDual := by
  obtain ⟨u, hu_eq⟩ := isLeftInvertible_iff_isUnit_adjoint_comp_self.mp hL
  have hstar_ne : starRingEnd 𝕜 c ≠ 0 := (map_ne_zero (starRingEnd 𝕜)).mpr hc
  have hsc_ne : starRingEnd 𝕜 c * c ≠ 0 := mul_ne_zero hstar_ne hc
  let u_sc : (H →L[𝕜] H)ˣ :=
    { val := (starRingEnd 𝕜 c * c) • (u : H →L[𝕜] H)
      inv := (starRingEnd 𝕜 c * c)⁻¹ • (↑u⁻¹ : H →L[𝕜] H)
      val_inv := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hsc_ne, one_smul, u.mul_inv]
      inv_val := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hsc_ne, one_smul, u.inv_mul] }
  have hgram : (c • T)† ∘L (c • T) = (u_sc : H →L[𝕜] H) := by
    rw [map_smulₛₗ, smul_comp, comp_smul, smul_smul, ← hu_eq]
  rw [cauchyDual_def (c • T), hgram, Ring.inverse_unit]
  change (c • T) ∘L ((starRingEnd 𝕜 c * c)⁻¹ • (↑u⁻¹ : H →L[𝕜] H)) =
    (starRingEnd 𝕜 c)⁻¹ • T.cauchyDual
  rw [cauchyDual_def T, ← hu_eq, Ring.inverse_unit, smul_comp, comp_smul, smul_smul]
  congr 1
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

end CauchyDual

/-! ### Section 3: Shimorin's Wandering Subspace Duality and Isometry Helpers -/

section ShimorinAndIsometry

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Shimorin's wandering subspace theorem**: for any left-invertible bounded operator `T` on a
Hilbert space, `(⨆ n : ℕ, (T.cauchyDual ^ n) (ker T†))ᗮ = T.hyperrange`. -/
theorem orthogonal_iSup_map_ker_adjoint_cauchyDual_eq_hyperrange {T : H →L[𝕜] H}
    (hL : T.IsLeftInvertible) :
    (⨆ n : ℕ, (LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)).map
      ((T.cauchyDual ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H))ᗮ = T.hyperrange := by
  set W : Submodule 𝕜 H := LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)
  set T' : H →L[𝕜] H := T.cauchyDual
  set M : Submodule 𝕜 H := ⨆ n : ℕ, W.map ((T' ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)
  have h2 : ∀ n : ℕ, ((T†) ^ n : H →L[𝕜] H) ∘L (T' ^ n) = 1 :=
    pow_comp_pow_eq_one_of_comp_eq_one (adjoint_comp_cauchyDual hL)
  have h3 : ∀ n : ℕ, ((T'†) ^ n : H →L[𝕜] H) ∘L (T ^ n) = 1 :=
    pow_comp_pow_eq_one_of_comp_eq_one (adjoint_cauchyDual_comp_self hL)
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_hyperrange_iff]
    intro n
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      have hy_orth : y ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hy_eq : y = ((T'†) ^ k) x := by
          have hk := DFunLike.congr_fun (h3 k) y
          simp only [comp_apply, one_apply_eq_self] at hk
          rw [hy] at hk
          exact hk.symm
        calc ⟪w, y⟫_𝕜 = ⟪w, ((T'†) ^ k) x⟫_𝕜 := by rw [hy_eq]
          _ = ⟪w, ((T' ^ k)†) x⟫_𝕜 := by rw [← star_eq_adjoint, ← star_pow, star_eq_adjoint]
          _ = ⟪(T' ^ k) w, x⟫_𝕜 := adjoint_inner_right _ _ _
          _ = 0 := (Submodule.mem_orthogonal M x).mp hx ((T' ^ k) w)
              (Submodule.mem_iSup_of_mem k (Submodule.mem_map_of_mem hw))
      rw [← range_eq_orthogonal_ker_adjoint_of_range_adjoint_eq_top
        (isLeftInvertible_iff_range_adjoint_eq_top.mp hL)] at hy_orth
      obtain ⟨z, hz⟩ := hy_orth
      rw [coe_coe] at hz
      exact ⟨z, by rw [pow_succ]; change (T ^ k) (T z) = x; rw [hz, hy]⟩
  · intro x hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hle : M ≤ (𝕜 ∙ x)ᗮ := by
      refine iSup_le fun n ↦ Submodule.map_le_iff_le_comap.mpr fun w hw ↦ ?_
      rw [Submodule.mem_comap, coe_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      obtain ⟨y, hy⟩ := (mem_hyperrange_iff.mp hx) (n + 1)
      rw [pow_succ] at hy
      have hx_eq : x = (T ^ n) (T y) := hy.symm
      have hpow : ((T†) ^ n) ((T' ^ n) w) = w := by
        simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun (h2 n) w
      have hw0 : (T†) w = 0 := LinearMap.mem_ker.mp hw
      calc ⟪(T' ^ n) w, x⟫_𝕜 = ⟪(T' ^ n) w, (T ^ n) (T y)⟫_𝕜 := by rw [hx_eq]
        _ = ⟪((T ^ n)†) ((T' ^ n) w), T y⟫_𝕜 := (adjoint_inner_left _ _ _).symm
        _ = ⟪((T†) ^ n) ((T' ^ n) w), T y⟫_𝕜 := by
            rw [← star_eq_adjoint, star_pow, star_eq_adjoint]
        _ = ⟪w, T y⟫_𝕜 := by rw [hpow]
        _ = ⟪(T†) w, y⟫_𝕜 := (adjoint_inner_left _ _ _).symm
        _ = 0 := by rw [hw0, inner_zero_left]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hu)

/-- For left-invertible `T`, the closed linear span of `⨆ n, (T.cauchyDual ^ n) (ker T†)` equals
`(T.hyperrange)ᗮ`. -/
theorem topologicalClosure_iSup_map_ker_adjoint_cauchyDual_eq_orthogonal {T : H →L[𝕜] H}
    (hL : T.IsLeftInvertible) :
    (⨆ n : ℕ, (LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)).map
      ((T.cauchyDual ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)).topologicalClosure = (T.hyperrange)ᗮ := by
  set M : Submodule 𝕜 H := ⨆ n : ℕ, (LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)).map
    ((T.cauchyDual ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)
  have hcl_orth : M.topologicalClosureᗮ = Mᗮ :=
    le_antisymm (Submodule.orthogonal_le (Submodule.le_topologicalClosure M))
      ((Submodule.le_orthogonal_orthogonal Mᗮ).trans (Submodule.orthogonal_le
        (Submodule.topologicalClosure_minimal (s := M) (t := Mᗮᗮ)
          (Submodule.le_orthogonal_orthogonal M) (Submodule.isClosed_orthogonal Mᗮ))))
  rw [← Submodule.orthogonal_orthogonal M.topologicalClosure, hcl_orth,
    orthogonal_iSup_map_ker_adjoint_cauchyDual_eq_hyperrange hL]

/-- Density criterion for the wandering subspaces of a left-invertible operator:
`⨆ n, (T.cauchyDual ^ n) (ker T†)` is dense in `H` if and only if `T.hyperrange = ⊥`. -/
theorem topologicalClosure_iSup_map_ker_adjoint_cauchyDual_eq_top_iff {T : H →L[𝕜] H}
    (hL : T.IsLeftInvertible) :
    (⨆ n : ℕ, (LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)).map
      ((T.cauchyDual ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)).topologicalClosure = ⊤ ↔
      T.hyperrange = ⊥ := by
  have : CompleteSpace ↥(T.hyperrange) :=
    (isClosed_hyperrange_of_isLeftInvertible hL).completeSpace_coe
  rw [topologicalClosure_iSup_map_ker_adjoint_cauchyDual_eq_orthogonal hL,
    Submodule.orthogonal_eq_top_iff]

/-- For an isometry `T` (`T† ∘L T = 1`), `T.hyperrange` is invariant under `T†`. -/
theorem adjoint_mapsTo_hyperrange_of_isometry {T : H →L[𝕜] H} (hisom : T† ∘L T = 1) :
    ∀ x ∈ T.hyperrange, (T†) x ∈ T.hyperrange := by
  have hL : T.IsLeftInvertible := (isLeftInvertible_iff T).mpr ⟨T†, by simpa [one_def] using hisom⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (image_hyperrange_eq_of_isLeftInvertible hL).symm.subset hx
  have hTy : (T†) (T y) = y := by
    simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hisom y
  rwa [hTy]

private lemma isometry_pow_of_isometry {T : H →L[𝕜] H} (hisom : T† ∘L T = 1) (n : ℕ) :
    ((T ^ n : H →L[𝕜] H)†) ∘L (T ^ n) = 1 := by
  rw [← star_eq_adjoint, star_pow, star_eq_adjoint]
  exact pow_comp_pow_eq_one_of_comp_eq_one hisom n

private lemma inner_pow_apply_eq_zero_of_lt {T : H →L[𝕜] H} (hisom : T† ∘L T = 1)
    {m n : ℕ} (hmn : m < n) {a b : H} (ha : (T†) a = 0) :
    ⟪(T ^ m) a, (T ^ n) b⟫_𝕜 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hpow : (T ^ (m + k + 1)) b = (T ^ m) ((T ^ (k + 1)) b) := by rw [add_assoc, pow_add]; rfl
  rw [hpow, ← adjoint_inner_left]
  have hid : ((T ^ m)†) ((T ^ m) a) = a := by
    simpa only [comp_apply, one_apply_eq_self] using
      DFunLike.congr_fun (isometry_pow_of_isometry hisom m) a
  rw [hid, pow_succ']
  change ⟪a, T ((T ^ k) b)⟫_𝕜 = 0
  rw [← adjoint_inner_left, ha, inner_zero_left]

/-- For an isometry `T` (`T† ∘L T = 1`), the wandering subspaces `(T ^ n) (ker T†)` for `n : ℕ`
are pairwise orthogonal. -/
theorem pairwise_isOrtho_map_ker_adjoint_of_isometry {T : H →L[𝕜] H} (hisom : T† ∘L T = 1) :
    Pairwise fun m n : ℕ ↦
      ((LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)).map
        ((T ^ m : H →L[𝕜] H) : H →ₗ[𝕜] H)).IsOrtho
      ((LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)).map
        ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)) := by
  intro m n hne _ hu _ hv
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  simp only [coe_coe]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [inner_eq_zero_symm]
    exact inner_pow_apply_eq_zero_of_lt hisom hlt (LinearMap.mem_ker.mp ha)
  · exact inner_pow_apply_eq_zero_of_lt hisom hgt (LinearMap.mem_ker.mp hb)

/-- For an isometry `T` (`T† ∘L T = 1`), the closed linear span of the wandering subspaces
`⨆ n : ℕ, (T ^ n) (ker T†)` equals `(T.hyperrange)ᗮ`. -/
theorem topologicalClosure_iSup_map_ker_adjoint_eq_orthogonal_hyperrange {T : H →L[𝕜] H}
    (hisom : T† ∘L T = 1) :
    (⨆ n : ℕ, (LinearMap.ker ((T† : H →L[𝕜] H) : H →ₗ[𝕜] H)).map
      ((T ^ n : H →L[𝕜] H) : H →ₗ[𝕜] H)).topologicalClosure = (T.hyperrange)ᗮ := by
  have hL : T.IsLeftInvertible := (isLeftInvertible_iff T).mpr ⟨T†, by simpa [one_def] using hisom⟩
  have h := topologicalClosure_iSup_map_ker_adjoint_cauchyDual_eq_orthogonal hL
  rwa [cauchyDual_eq_self_of_isometry hisom] at h

end ShimorinAndIsometry

/-! ### Section 4: Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma forwardShift_pow_apply_eq_zero_of_lt :
    ∀ (m : ℕ) (y : lp (fun _ : ℕ ↦ ℂ) 2) {k : ℕ}, k < m → (forwardShift ^ m) y k = 0
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | d + 1, y, 0, _ => by rw [pow_succ']; exact forwardShift_apply_zero _
  | d + 1, y, j + 1, hk => by
    rw [pow_succ']
    change (forwardShift ((forwardShift ^ d) y)) (j + 1) = 0
    rw [forwardShift_apply_succ]
    exact forwardShift_pow_apply_eq_zero_of_lt d y (by omega)

/-- Positive witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the unilateral forward shift is left-invertible
with left inverse `backwardShift`. -/
theorem isLeftInvertible_forwardShift : forwardShift.IsLeftInvertible :=
  (isLeftInvertible_iff forwardShift).mpr
    ⟨backwardShift, by simp [one_def]⟩

/-- Pure-shift extreme on `lp (fun _ : ℕ ↦ ℂ) 2`: the unilateral forward shift has trivial
hyperrange `forwardShift.hyperrange = ⊥`. -/
theorem hyperrange_forwardShift : forwardShift.hyperrange = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  ext n
  obtain ⟨y, hy⟩ := (mem_hyperrange_iff.mp hx) (n + 1)
  have hy' : (forwardShift ^ (n + 1)) y n = x n :=
    congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) hy
  rw [← hy']
  exact forwardShift_pow_apply_eq_zero_of_lt (n + 1) y (Nat.lt_succ_self n)

/-- Isometric Cauchy-dual witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the forward shift equals its own
Cauchy dual. -/
theorem cauchyDual_forwardShift : forwardShift.cauchyDual = forwardShift :=
  cauchyDual_eq_self_of_isometry (by rw [adjoint_forwardShift, backwardShift_comp_forwardShift])

/-- Non-isometric left-invertible Cauchy-dual witness on `lp (fun _ : ℕ ↦ ℂ) 2`: scaling the
forward shift by `2` yields a left-invertible operator whose Cauchy dual is `2⁻¹ • forwardShift`. -/
theorem cauchyDual_two_smul_forwardShift :
    ((2 : ℂ) • forwardShift).cauchyDual = ((2 : ℂ)⁻¹) • forwardShift := by
  rw [cauchyDual_smul isLeftInvertible_forwardShift (by norm_num : (2 : ℂ) ≠ 0),
    cauchyDual_forwardShift, map_ofNat]

/-- Pure-unitary extreme on `ℂ`: `(1 : ℂ →L[ℂ] ℂ).hyperrange = ⊤`. -/
theorem hyperrange_id_complex : (1 : ℂ →L[ℂ] ℂ).hyperrange = ⊤ := hyperrange_one

end Witnesses

end ContinuousLinearMap
