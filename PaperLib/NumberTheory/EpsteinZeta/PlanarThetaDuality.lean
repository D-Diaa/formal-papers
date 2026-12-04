module

public import PaperLib.NumberTheory.EpsteinZeta.Conjectures

import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Planar Theta Self-Duality and Shifted Poisson Summation

This module develops the self-duality and coordinate theta series expansions for unit-covolume
planar Euclidean lattices:

1. **Planar unit-covolume self-duality and theta inversion**: every `planarParamLattice x y`
   (`0 < y`), and hence every unit-covolume lattice `L` in `EuclideanSpace ℝ (Fin 2)`, is
   isometric to its dual `ZLattice.dual L` via a quarter-turn rotation, yielding the self-dual
   functional equation `latticeTheta L t = t⁻¹ * latticeTheta L t⁻¹` for all `0 < t`.
2. **Coordinate series and shifted 1D Poisson summation**: explicit `ℤ × ℤ` Gaussian series for
   `latticeTheta (planarParamLattice x y) t`, row decomposition via `shiftedPlanarTheta`, and the
   one-dimensional Fourier cosine expansion of `shiftedPlanarTheta α u`.

## Main declarations

* `ZLattice.isIsometric_dual_planarParamLattice`: `planarParamLattice x y` is isometric to its dual
  for `0 < y`.
* `ZLattice.isIsometric_dual_of_isUnitCovolume_planar`: every unit-covolume lattice in
  `EuclideanSpace ℝ (Fin 2)` is isometric to its dual.
* `ZLattice.latticeTheta_planar_inv`: self-dual theta functional equation
  `latticeTheta L t = t⁻¹ * latticeTheta L t⁻¹` for unit-covolume planar lattices.
* `ZLattice.latticeTheta_planarParamLattice_eq_tsum`: coordinate `ℤ × ℤ` series formula for
  `latticeTheta (planarParamLattice x y) t`.
* `ZLattice.summable_planarTheta_prod`: unconditional summability of the coordinate `ℤ × ℤ` planar
  Gaussian series for `0 < y` and `0 < t`.
* `ZLattice.shiftedPlanarTheta`: one-dimensional shifted Gaussian theta series
  `∑' m : ℤ, Real.exp (-Real.pi * α * (m + u) ^ 2)`.
* `ZLattice.planarTheta_eq_shiftedPlanarTheta_sum`: row decomposition of
  `latticeTheta (planarParamLattice x y) t` into `shiftedPlanarTheta (t / y)` values.
* `ZLattice.shiftedPlanarTheta_eq_fourier`: one-dimensional Poisson cosine expansion of
  `shiftedPlanarTheta α u` for `0 < α`.
-/

public section

open Filter MeasureTheory Module Submodule Topology
open scoped Pointwise Real RealInnerProductSpace

namespace ZLattice

open PaperLib.ZLattice

/-! ### Planar unit-covolume self-duality and theta inversion -/

section PlanarSelfDuality

private noncomputable def planarRot90Linear :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := !₂[u 1, -u 0]
  map_add' u v := by
    ext i; fin_cases i
    · simp
    · simp; ring
  map_smul' c u := by
    ext i; fin_cases i <;> simp
  invFun w := !₂[-w 1, w 0]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

private noncomputable def planarRot90 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { planarRot90Linear with
    norm_map' := fun u ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [planarRot90Linear]
      ring }

private lemma mem_span_pair_iff_int {E : Type*} [AddCommGroup E] (v₀ v₁ x : E) :
    x ∈ Submodule.span ℤ (Set.range ![v₀, v₁]) ↔ ∃ m n : ℤ, x = m • v₀ + n • v₁ := by
  have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
  rw [hrange, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨m, n, h⟩ ↦ ⟨m, n, h.symm⟩⟩

/-- For `0 < y`, the parameterized planar lattice `planarParamLattice x y` is linearly isometric
to its dual lattice `dual (planarParamLattice x y)` via a quarter-turn rotation. -/
theorem isIsometric_dual_planarParamLattice (x : ℝ) {y : ℝ} (hy : 0 < y) :
    IsIsometric (planarParamLattice x y) (dual (planarParamLattice x y)) := by
  have hsy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsy_ne : Real.sqrt y ≠ 0 := hsy_pos.ne'
  have hsy_inv : (Real.sqrt y)⁻¹ * Real.sqrt y = 1 := inv_mul_cancel₀ hsy_ne
  refine isIsometric_iff_forall_mem.mpr ⟨planarRot90, fun u ↦ ?_⟩
  rw [mem_dual, planarParamLattice_def, mem_span_pair_iff_int]
  constructor
  · intro hdual
    have hv₀ : !₂[(Real.sqrt y)⁻¹, 0] ∈ planarParamLattice x y := by
      rw [planarParamLattice_def]; exact Submodule.subset_span ⟨0, rfl⟩
    have hv₁ : !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y] ∈ planarParamLattice x y := by
      rw [planarParamLattice_def]; exact Submodule.subset_span ⟨1, rfl⟩
    obtain ⟨n, hn⟩ := hdual _ hv₀
    obtain ⟨m, hm⟩ := hdual _ hv₁
    simp only [planarRot90, planarRot90Linear, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, zero_mul, add_zero] at hn hm
    have hu1 : u 1 = (n : ℝ) * Real.sqrt y := by
      calc u 1 = ((Real.sqrt y)⁻¹ * u 1) * Real.sqrt y := by field_simp [hsy_ne]
        _ = (n : ℝ) * Real.sqrt y := by rw [hn]
    have hu0 : u 0 = ((-m : ℤ) : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹) := by
      have hm' : x * (Real.sqrt y)⁻¹ * ((n : ℝ) * Real.sqrt y) + Real.sqrt y * (-u 0) = m := by
        rw [← hu1]; exact hm
      have hx_term : x * (Real.sqrt y)⁻¹ * ((n : ℝ) * Real.sqrt y) = (n : ℝ) * x := by
        calc x * (Real.sqrt y)⁻¹ * ((n : ℝ) * Real.sqrt y)
            = (n : ℝ) * x * ((Real.sqrt y)⁻¹ * Real.sqrt y) := by ring
          _ = (n : ℝ) * x := by rw [hsy_inv, mul_one]
      rw [hx_term] at hm'
      have hu0' : Real.sqrt y * u 0 = -(m : ℝ) + (n : ℝ) * x := by linarith
      calc u 0 = (Real.sqrt y * u 0) * (Real.sqrt y)⁻¹ := by field_simp [hsy_ne]
        _ = (-(m : ℝ) + (n : ℝ) * x) * (Real.sqrt y)⁻¹ := by rw [hu0']
        _ = ((-m : ℤ) : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹) := by
          push_cast; ring
    refine ⟨-m, n, ?_⟩
    ext i; fin_cases i
    · simp [hu0, zsmul_eq_mul]
    · simp [hu1, zsmul_eq_mul]
  · rintro ⟨m, n, rfl⟩ w hw
    have hw' : w ∈ Submodule.span ℤ
        (Set.range ![!₂[(Real.sqrt y)⁻¹, 0], !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]]) := by
      simpa only [planarParamLattice_def] using hw
    obtain ⟨p, q, rfl⟩ := (mem_span_pair_iff_int _ _ _).mp hw'
    refine ⟨p * n - q * m, ?_⟩
    simp only [planarRot90, planarRot90Linear, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply,
      PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
      zsmul_eq_mul, mul_zero, zero_add]
    calc ((p : ℝ) * (Real.sqrt y)⁻¹ + (q : ℝ) * (x * (Real.sqrt y)⁻¹)) * ((n : ℝ) * Real.sqrt y) +
          (q : ℝ) * Real.sqrt y * -((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹))
        = ((p : ℝ) * n - (q : ℝ) * m) * ((Real.sqrt y)⁻¹ * Real.sqrt y) := by ring
      _ = ((p * n - q * m : ℤ) : ℝ) := by rw [hsy_inv, mul_one]; push_cast; ring

private lemma isIsometric_dual_of_isIsometric {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) :
    IsIsometric (dual L) (dual M) := by
  obtain ⟨e, he⟩ := isIsometric_iff_forall_mem.mp h
  refine isIsometric_iff_forall_mem.mpr ⟨e, fun x ↦ ?_⟩
  rw [mem_dual, mem_dual]
  constructor
  · intro hx y hy
    have hey : e y ∈ M := (he y).mpr hy
    simpa [e.inner_map_map] using hx (e y) hey
  · intro hx z hz
    have hez : e.symm z ∈ L := (he (e.symm z)).mp (by simpa using hz)
    obtain ⟨m, hm⟩ := hx (e.symm z) hez
    refine ⟨m, ?_⟩
    have hinner : ⟪e x, z⟫ = ⟪x, e.symm z⟫ := by
      calc ⟪e x, z⟫ = ⟪e x, e (e.symm z)⟫ := by simp
        _ = ⟪x, e.symm z⟫ := e.inner_map_map x (e.symm z)
    rwa [hinner]

/-- Every unit-covolume lattice `L` in `EuclideanSpace ℝ (Fin 2)` is linearly isometric to its
dual lattice `dual L`. -/
theorem isIsometric_dual_of_isUnitCovolume_planar
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) :
    IsIsometric L (dual L) := by
  obtain ⟨x, y, hxy, hiso⟩ := exists_mem_halfFundamentalDomain_isIsometric L hL
  have hy : 0 < y := (mem_halfFundamentalDomain.mp hxy).2.2.1
  exact hiso.trans ((isIsometric_dual_planarParamLattice x hy).trans
    (isIsometric_dual_of_isIsometric hiso).symm)

/-- **Self-dual theta inversion for planar unit-covolume lattices**: for every unit-covolume
lattice `L` in `EuclideanSpace ℝ (Fin 2)` and every `0 < t`,
`latticeTheta L t = t⁻¹ * latticeTheta L t⁻¹`. -/
theorem latticeTheta_planar_inv {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsUnitCovolume L) {t : ℝ} (ht : 0 < t) :
    latticeTheta L t = t⁻¹ * latticeTheta L t⁻¹ := by
  have hd : DiscreteTopology L := hL.discreteTopology
  have hz : IsZLattice ℝ L := hL.isZLattice
  rw [latticeTheta_poisson L ht, hL.covolume_eq_one, inv_one, one_mul,
    finrank_euclideanSpace_fin, Nat.cast_ofNat, show (-(2 : ℝ) / 2) = -1 by norm_num,
    Real.rpow_neg_one,
    ZLattice.IsIsometric.latticeTheta_eq (isIsometric_dual_of_isUnitCovolume_planar hL).symm]

end PlanarSelfDuality

/-! ### Coordinate series and shifted 1D Poisson summation -/

section ShiftedPlanarTheta

private noncomputable abbrev paramVec₀ (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(Real.sqrt y)⁻¹, 0]

private noncomputable abbrev paramVec₁ (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x * (Real.sqrt y)⁻¹, Real.sqrt y]

private noncomputable def paramLatticeEquiv (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ℤ × ℤ ≃ planarParamLattice x y where
  toFun p := ⟨p.1 • paramVec₀ y + p.2 • paramVec₁ x y, by
    rw [planarParamLattice_def]
    exact (mem_span_pair_iff_int _ _ _).mpr ⟨p.1, p.2, rfl⟩⟩
  invFun q :=
    let sy : ℝ := Real.sqrt y
    let n : ℤ := ⌊(q.1 : EuclideanSpace ℝ (Fin 2)) 1 / sy⌋
    (⌊((q.1 : EuclideanSpace ℝ (Fin 2)) 0 - n * (x * sy⁻¹)) * sy⌋, n)
  left_inv := fun ⟨m, n⟩ ↦ by
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have h1 : (m • paramVec₀ y + n • paramVec₁ x y) 1 / Real.sqrt y = (n : ℝ) := by
      simp [paramVec₀, paramVec₁, zsmul_eq_mul, hsy]
    have h0 : ((m • paramVec₀ y + n • paramVec₁ x y) 0 -
        (n : ℝ) * (x * (Real.sqrt y)⁻¹)) * Real.sqrt y = (m : ℝ) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, paramVec₀, paramVec₁, Matrix.cons_val_zero,
        zsmul_eq_mul]
      calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹) -
            (n : ℝ) * (x * (Real.sqrt y)⁻¹)) * Real.sqrt y
          = (m : ℝ) * ((Real.sqrt y)⁻¹ * Real.sqrt y) := by ring
        _ = (m : ℝ) := by rw [inv_mul_cancel₀ hsy, mul_one]
    have hn : ⌊(m • paramVec₀ y + n • paramVec₁ x y) 1 / Real.sqrt y⌋ = n := by
      rw [h1, Int.floor_intCast]
    apply Prod.ext <;> dsimp only
    · rw [hn, h0, Int.floor_intCast]
    · exact hn
  right_inv q := by
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hqmem : (q : EuclideanSpace ℝ (Fin 2)) ∈
        Submodule.span ℤ (Set.range ![paramVec₀ y, paramVec₁ x y]) := by
      simpa only [planarParamLattice_def] using q.2
    obtain ⟨m, n, hq⟩ := (mem_span_pair_iff_int _ _ _).mp hqmem
    have h1 : (m • paramVec₀ y + n • paramVec₁ x y) 1 / Real.sqrt y = (n : ℝ) := by
      simp [paramVec₀, paramVec₁, zsmul_eq_mul, hsy]
    have h0 : ((m • paramVec₀ y + n • paramVec₁ x y) 0 -
        (n : ℝ) * (x * (Real.sqrt y)⁻¹)) * Real.sqrt y = (m : ℝ) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, paramVec₀, paramVec₁, Matrix.cons_val_zero,
        zsmul_eq_mul]
      calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹) -
            (n : ℝ) * (x * (Real.sqrt y)⁻¹)) * Real.sqrt y
          = (m : ℝ) * ((Real.sqrt y)⁻¹ * Real.sqrt y) := by ring
        _ = (m : ℝ) := by rw [inv_mul_cancel₀ hsy, mul_one]
    have hn : ⌊(q : EuclideanSpace ℝ (Fin 2)) 1 / Real.sqrt y⌋ = n := by
      rw [hq, h1, Int.floor_intCast]
    apply Subtype.ext; dsimp only
    rw [hn, hq, h0, Int.floor_intCast]

private lemma paramLatticeEquiv_norm_sq (x : ℝ) {y : ℝ} (hy : 0 < y) (m n : ℤ) :
    ‖((paramLatticeEquiv x hy (m, n) : planarParamLattice x y) :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      ((m : ℝ) + (n : ℝ) * x) ^ 2 / y + (n : ℝ) ^ 2 * y := by
  dsimp [paramLatticeEquiv]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, paramVec₀, paramVec₁, Matrix.cons_val_zero,
    Matrix.cons_val_one, zsmul_eq_mul, mul_zero, zero_add]
  have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * (x * (Real.sqrt y)⁻¹)) ^ 2 +
        ((n : ℝ) * Real.sqrt y) ^ 2
      = ((m : ℝ) + (n : ℝ) * x) ^ 2 * ((Real.sqrt y) ^ 2)⁻¹ +
          (n : ℝ) ^ 2 * (Real.sqrt y) ^ 2 := by ring
    _ = ((m : ℝ) + (n : ℝ) * x) ^ 2 / y + (n : ℝ) ^ 2 * y := by rw [hsy, div_eq_mul_inv]

/-- Coordinate `ℤ × ℤ` Gaussian series representation of `latticeTheta (planarParamLattice x y) t`
for `0 < y`. -/
theorem latticeTheta_planarParamLattice_eq_tsum (x : ℝ) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    latticeTheta (planarParamLattice x y) t =
      ∑' p : ℤ × ℤ, Real.exp (-Real.pi * t * (((p.1 : ℝ) + (p.2 : ℝ) * x) ^ 2 / y +
        (p.2 : ℝ) ^ 2 * y)) := by
  rw [latticeTheta_def, ← (paramLatticeEquiv x hy).tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  rw [paramLatticeEquiv_norm_sq x hy m n]
  congr 1; ring

/-- For `0 < y` and `0 < t`, the coordinate `ℤ × ℤ` Gaussian series for
`planarParamLattice x y` is unconditionally summable. -/
theorem summable_planarTheta_prod (x : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * t * (((p.1 : ℝ) + (p.2 : ℝ) * x) ^ 2 / y + (p.2 : ℝ) ^ 2 * y)) := by
  have : DiscreteTopology (planarParamLattice x y) := discreteTopology_planarParamLattice x hy
  refine ((paramLatticeEquiv x hy).summable_iff.mpr
    (summable_latticeTheta (planarParamLattice x y) ht)).congr fun ⟨m, n⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [paramLatticeEquiv_norm_sq x hy m n]
  congr 1; ring

/-- One-dimensional shifted Gaussian theta series `∑' m : ℤ, exp(-π α (m + u) ^ 2)`. -/
noncomputable def shiftedPlanarTheta (α u : ℝ) : ℝ :=
  ∑' m : ℤ, Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2)

/-- Definitional expansion of `shiftedPlanarTheta`. -/
theorem shiftedPlanarTheta_def (α u : ℝ) :
    shiftedPlanarTheta α u = ∑' m : ℤ, Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2) := by
  rfl

private lemma summable_exp_int_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun m : ℤ ↦ |(m : ℝ)| ^ k * Real.exp (-c * (m : ℝ) ^ 2) := by
  have hc' : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hc' k).congr fun m ↦ ?_
  rw [Int.cast_abs]
  congr 2
  field_simp [Real.pi_ne_zero]
  ring

/-- For `0 < α`, the shifted one-dimensional Gaussian series defining `shiftedPlanarTheta α u`
is summable. -/
theorem summable_shiftedPlanarTheta {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Summable fun m : ℤ ↦ Real.exp (-Real.pi * α * ((m : ℝ) + u) ^ 2) := by
  have hbase := (summable_exp_int_sq (half_pos (mul_pos Real.pi_pos hα)) 0).mul_left
    (Real.exp (Real.pi * α * u ^ 2))
  refine hbase.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun m ↦ ?_
  simp only [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ ((m : ℝ) / 2 + u) ^ 2 + (m : ℝ) ^ 2 / 4 + u ^ 2 := by positivity
  nlinarith [mul_pos Real.pi_pos hα]

/-- Evenness of `shiftedPlanarTheta α` with respect to the shift `u`. -/
theorem shiftedPlanarTheta_even (α u : ℝ) :
    shiftedPlanarTheta α (-u) = shiftedPlanarTheta α u := by
  rw [shiftedPlanarTheta_def, shiftedPlanarTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 1; ring

/-- Row decomposition of `latticeTheta (planarParamLattice x y) t` in terms of
`shiftedPlanarTheta (t / y)` for `0 < y` and `0 < t`. -/
theorem planarTheta_eq_shiftedPlanarTheta_sum (x : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    latticeTheta (planarParamLattice x y) t =
      shiftedPlanarTheta (t / y) 0 +
        2 * ∑' n : ℕ, Real.exp (-Real.pi * t * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
          shiftedPlanarTheta (t / y) (((n + 1 : ℕ) : ℝ) * x) := by
  have hprod := summable_planarTheta_prod x hy ht
  rw [latticeTheta_planarParamLattice_eq_tsum x hy t, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  have hswap : Summable fun p : ℤ × ℤ ↦
      Real.exp (-Real.pi * t * (((p.2 : ℝ) + (p.1 : ℝ) * x) ^ 2 / y + (p.1 : ℝ) ^ 2 * y)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hprod
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [hswap.tsum_prod]
  have hrow (n : ℤ) :
      (∑' m : ℤ, Real.exp (-Real.pi * t * (((m : ℝ) + (n : ℝ) * x) ^ 2 / y + (n : ℝ) ^ 2 * y))) =
        Real.exp (-Real.pi * t * y * (n : ℝ) ^ 2) * shiftedPlanarTheta (t / y) ((n : ℝ) * x) := by
    rw [shiftedPlanarTheta_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← Real.exp_add]
    congr 1; field_simp [hy.ne']; ring
  simp_rw [hrow]
  let rowZ : ℤ → ℝ := fun n ↦
    Real.exp (-Real.pi * t * y * (n : ℝ) ^ 2) * shiftedPlanarTheta (t / y) ((n : ℝ) * x)
  have hsum_n : Summable rowZ := (hswap.prod).congr hrow
  have hhs := hsum_n.hasSum.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hhs
  have hrowZ0 : rowZ 0 = shiftedPlanarTheta (t / y) 0 := by simp [rowZ]
  rw [Finset.sum_range_one, Nat.cast_zero, neg_zero, hrowZ0] at hhs
  have hpair (n : ℕ) :
      rowZ ↑(n + 1) + rowZ (-↑(n + 1)) =
        2 * (Real.exp (-Real.pi * t * y * ((n + 1 : ℕ) : ℝ) ^ 2) *
          shiftedPlanarTheta (t / y) (((n + 1 : ℕ) : ℝ) * x)) := by
    dsimp [rowZ]
    push_cast
    rw [neg_sq, show -((n : ℝ) + 1) * x = -(((n : ℝ) + 1) * x) by ring, shiftedPlanarTheta_even]
    ring
  simp_rw [hpair] at hhs
  have htsum := hhs.tsum_eq
  rw [tsum_mul_left] at htsum
  dsimp [rowZ] at htsum
  linarith

/-- One-dimensional Poisson cosine expansion of `shiftedPlanarTheta α u` for `0 < α`. -/
theorem shiftedPlanarTheta_eq_fourier {α : ℝ} (hα : 0 < α) (u : ℝ) :
    shiftedPlanarTheta α u =
      (Real.sqrt α)⁻¹ * ∑' k : ℤ,
        Real.exp (-Real.pi * (k : ℝ) ^ 2 / α) * Real.cos (2 * Real.pi * (k : ℝ) * u) := by
  have ha_re : 0 < (α : ℂ).re := by simpa using hα
  have hpois := Complex.tsum_exp_neg_quadratic ha_re (-(α * u) : ℝ)
  have hlhs : (Complex.exp ((-Real.pi * α * u ^ 2 : ℝ) : ℂ)) *
      (∑' m : ℤ, Complex.exp (-Real.pi * (α : ℂ) * (m : ℂ) ^ 2 +
        2 * Real.pi * ((-(α * u) : ℝ) : ℂ) * m)) = (shiftedPlanarTheta α u : ℂ) := by
    rw [shiftedPlanarTheta_def, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hpow : (1 : ℂ) / (α : ℂ) ^ (1 / 2 : ℂ) = (((Real.sqrt α)⁻¹ : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hα.le,
      ← Real.sqrt_eq_rpow]
    push_cast; ring
  have hrhs_eq : (Complex.exp ((-Real.pi * α * u ^ 2 : ℝ) : ℂ)) *
      ((1 : ℂ) / (α : ℂ) ^ (1 / 2 : ℂ) *
        ∑' k : ℤ, Complex.exp (-Real.pi / (α : ℂ) * ((k : ℂ) + Complex.I * (-(α * u) : ℝ)) ^ 2)) =
      (((Real.sqrt α)⁻¹ : ℝ) : ℂ) * ∑' k : ℤ,
        Complex.exp (((-Real.pi * (k : ℝ) ^ 2 / α : ℝ) : ℂ) +
          ((2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
    rw [hpow, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, ← tsum_mul_left]
    refine congr_arg _ (tsum_congr fun k ↦ ?_)
    rw [← Complex.exp_add]
    congr 1
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    push_cast
    rw [show ((k : ℂ) + Complex.I * -((α : ℂ) * (u : ℂ))) ^ 2 =
        (k : ℂ) ^ 2 - 2 * (k : ℂ) * (α : ℂ) * (u : ℂ) * Complex.I +
          Complex.I ^ 2 * (α : ℂ) ^ 2 * (u : ℂ) ^ 2 by ring,
      Complex.I_sq]
    field_simp [hαc]
    ring
  have heq_c : (shiftedPlanarTheta α u : ℂ) =
      (((Real.sqrt α)⁻¹ : ℝ) : ℂ) * ∑' k : ℤ,
        Complex.exp (((-Real.pi * (k : ℝ) ^ 2 / α : ℝ) : ℂ) +
          ((2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
    rw [← hlhs, hpois, hrhs_eq]
  have hre := congr_arg Complex.re heq_c
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  rw [hre]
  congr 1
  have hsum_c : Summable fun k : ℤ ↦
      Complex.exp (((-Real.pi * (k : ℝ) ^ 2 / α : ℝ) : ℂ) +
        ((2 * Real.pi * (k : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
    refine Summable.of_norm_bounded (summable_exp_int_sq (div_pos Real.pi_pos hα) 0) fun k ↦ ?_
    rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    simp only [neg_zero, add_zero, pow_zero, one_mul]
    exact le_of_eq (by congr 1; ring)
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_c]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.reCLM_apply, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
    Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_I_re,
    Complex.sin_ofReal_im]
  ring

end ShiftedPlanarTheta

end ZLattice

end
