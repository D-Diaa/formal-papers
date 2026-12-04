module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.DartSurgery
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.LaurentRecursion
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CellGraph.SeriesOps

/-!
# Spectral Series Bridge for Higher-Genus Catalan Enumeration

This module establishes the spectral power-series translation lemmas between the Laurent-polynomial
operators of `LaurentRecursion` (`quadPrefactor`, `diagFirstTwo`, `subsetEmbed`, `mergeLaurentOp`)
and the generating-series operators of `SeriesOps` under `evalLaurentInSeries`, under standard Lean
axioms.

## Main results

* `PaperLib.CellGraph.mul_catalanTUnit`, `PaperLib.CellGraph.mul_catalanTUnit_inv`,
  `PaperLib.CellGraph.two_mul_t_sq_add_one_mul_X`,
  `PaperLib.CellGraph.t_sq_add_one_mul_one_sub_two_X_z`,
  `PaperLib.CellGraph.isUnit_one_sub_two_X_mul_catalanZSeries`: Catalan spectral curve unit
  identities.
* `PaperLib.CellGraph.mul_eulerDerivSeries_evalLaurentInSeries`,
  `PaperLib.CellGraph.mul_eulerDerivSeries_cellGraphGenSeries_zero_two`,
  `PaperLib.CellGraph.evalLaurentInSeries_quadPrefactor_diag`,
  `PaperLib.CellGraph.evalLaurentInSeries_quadPrefactor_subsetEmbed`,
  `PaperLib.CellGraph.evalLaurentInSeries_mergeLaurentOp`: operator translation bridge.
* `PaperLib.CellGraph.mapVarsSeries_cellGraphGenSeries_equiv`,
  `PaperLib.CellGraph.coeff_mergeSeries_genSeries_pos`,
  `PaperLib.CellGraph.coeff_X_sq_diag_genSeries_pos`,
  `PaperLib.CellGraph.coeff_X_sq_subsetEmbed_mul_pos`: equivariance and exact coefficient
  extraction.

## References

* M. Mulase and M. Penkava, *Topological recursion for the Poincaré polynomial of the combinatorial
  moduli space of curves*, Adv. Math. **230** (2012), 1322–1339.
* O. Dumitrescu, M. Mulase, B. Safnuk, and A. Sorkin, *The spectral curve of the Eynard–Orantin
  recursion via the Laplace transform*, Contemp. Math. **593** (2013), 263–315.
-/

public section

open Finset

namespace PaperLib.CellGraph

private lemma constantCoeff_toMvPowerSeries {n : ℕ} (i : Fin n) (p : PowerSeries ℚ) :
    MvPowerSeries.constantCoeff (p.toMvPowerSeries i) = PowerSeries.constantCoeff p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_toMvPowerSeries]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma isUnit_of_constantCoeff_ne_zero {n : ℕ} {f : MvPowerSeries (Fin n) ℚ}
    (h : MvPowerSeries.constantCoeff f ≠ 0) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

private lemma mul_left_cancel_ofNat {n : ℕ} (k : ℕ) (hk : k ≠ 0) {f g : MvPowerSeries (Fin n) ℚ}
    (h : (k : MvPowerSeries (Fin n) ℚ) * f = (k : MvPowerSeries (Fin n) ℚ) * g) : f = g :=
  (isUnit_of_constantCoeff_ne_zero (by simp [hk])).mul_left_cancel h

private lemma natCast_mul_smul_eq {n : ℕ} (k : ℕ) (c : ℚ) (x : MvPowerSeries (Fin n) ℚ) :
    (k : MvPowerSeries (Fin n) ℚ) * (c • x) = ((k : ℚ) * c) • x := by
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ _), ← map_mul]

/-- Cleared-denominator identity `(1 - z_i) * t_i = -(1 + z_i)`. -/
theorem mul_catalanTUnit {n : ℕ} (i : Fin n) :
    (1 - catalanZSeries i) * (catalanTUnit i : MvPowerSeries (Fin n) ℚ) =
      -(1 + catalanZSeries i) := by
  rw [catalanZSeries_eq_toMvPowerSeries, catalanTUnit]
  simpa [map_mul, map_sub, map_add, map_neg, map_one] using
    congrArg (PowerSeries.toMvPowerSeries (R := ℚ) i) mul_catalanTUnitUnivar.1

/-- Cleared-denominator identity `(1 + z_i) * t_i⁻¹ = -(1 - z_i)`. -/
theorem mul_catalanTUnit_inv {n : ℕ} (i : Fin n) :
    (1 + catalanZSeries i) *
      (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) =
      -(1 - catalanZSeries i) := by
  rw [catalanZSeries_eq_toMvPowerSeries, catalanTUnit_eq_map]
  simpa [map_mul, map_sub, map_add, map_neg, map_one] using
    congrArg (PowerSeries.toMvPowerSeries (R := ℚ) i) mul_catalanTUnitUnivar.2

/-- Spectral coordinate relation `2 (t_i^2 + 1) u_i = t_i^2 - 1`. -/
theorem two_mul_t_sq_add_one_mul_X {n : ℕ} (i : Fin n) :
    2 * ((catalanTUnit i : MvPowerSeries (Fin n) ℚ) ^ 2 + 1) * MvPowerSeries.X i =
      (catalanTUnit i : MvPowerSeries (Fin n) ℚ) ^ 2 - 1 := by
  set z : MvPowerSeries (Fin n) ℚ := catalanZSeries i
  set t : MvPowerSeries (Fin n) ℚ := (catalanTUnit i : MvPowerSeries (Fin n) ℚ)
  set u : MvPowerSeries (Fin n) ℚ := MvPowerSeries.X i
  have ht : (1 - z) * t = -(1 + z) := mul_catalanTUnit i
  have ht2 : (1 - z) ^ 2 * t ^ 2 = (1 + z) ^ 2 := by
    calc (1 - z) ^ 2 * t ^ 2 = ((1 - z) * t) ^ 2 := by ring
      _ = (-(1 + z)) ^ 2 := by rw [ht]
      _ = (1 + z) ^ 2 := by ring
  have hmul : ((1 - z) ^ 2 * (1 + z ^ 2)) * (2 * (t ^ 2 + 1) * u) =
      ((1 - z) ^ 2 * (1 + z ^ 2)) * (t ^ 2 - 1) := by
    linear_combination (2 * u - 1) * (1 + z ^ 2) * ht2 - 4 * (1 + z ^ 2) * (catalanZSeries_eq i)
  exact (isUnit_of_constantCoeff_ne_zero (by
    simp [z, catalanZSeries_eq_toMvPowerSeries,
      constantCoeff_toMvPowerSeries])).mul_left_cancel hmul

/-- Spectral Jacobian identity `(t_i^2 + 1)(1 - 2 u_i z_i) = -2 t_i`. -/
theorem t_sq_add_one_mul_one_sub_two_X_z {n : ℕ} (i : Fin n) :
    ((catalanTUnit i : MvPowerSeries (Fin n) ℚ) ^ 2 + 1) *
      (1 - 2 * MvPowerSeries.X i * catalanZSeries i) =
      -2 * (catalanTUnit i : MvPowerSeries (Fin n) ℚ) := by
  set z : MvPowerSeries (Fin n) ℚ := catalanZSeries i
  set t : MvPowerSeries (Fin n) ℚ := (catalanTUnit i : MvPowerSeries (Fin n) ℚ)
  set u : MvPowerSeries (Fin n) ℚ := MvPowerSeries.X i
  have ht : (1 - z) * t = -(1 + z) := mul_catalanTUnit i
  have ht2 : (1 - z) ^ 2 * t ^ 2 = (1 + z) ^ 2 := by
    calc (1 - z) ^ 2 * t ^ 2 = ((1 - z) * t) ^ 2 := by ring
      _ = (-(1 + z)) ^ 2 := by rw [ht]
      _ = (1 + z) ^ 2 := by ring
  have hmul : ((1 - z) ^ 2 * (1 + z ^ 2)) * ((t ^ 2 + 1) * (1 - 2 * u * z)) =
      ((1 - z) ^ 2 * (1 + z ^ 2)) * (-2 * t) := by
    linear_combination (1 + z ^ 2) * (1 - 2 * u * z) * ht2 +
      4 * z * (1 + z ^ 2) * (catalanZSeries_eq i) + 2 * (1 - z) * (1 + z ^ 2) * ht
  exact (isUnit_of_constantCoeff_ne_zero (by
    simp [z, catalanZSeries_eq_toMvPowerSeries,
      constantCoeff_toMvPowerSeries])).mul_left_cancel hmul

/-- `1 - 2 u_i z_i` is a unit in `MvPowerSeries (Fin n) ℚ` (constant term `1`). -/
theorem isUnit_one_sub_two_X_mul_catalanZSeries {n : ℕ} (i : Fin n) :
    IsUnit (1 - 2 * MvPowerSeries.X i * catalanZSeries i) :=
  isUnit_of_constantCoeff_ne_zero (by simp)

private lemma two_X_mul_t_cube_sub_ti {n : ℕ} (i : Fin n) :
    2 * MvPowerSeries.X i *
      ((catalanTUnit i : MvPowerSeries (Fin n) ℚ) ^ 3 -
        (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ)) =
      ((catalanTUnit i : MvPowerSeries (Fin n) ℚ) ^ 2 - 1) ^ 2 *
        (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ) := by
  set t : MvPowerSeries (Fin n) ℚ := (catalanTUnit i : MvPowerSeries (Fin n) ℚ)
  set ti : MvPowerSeries (Fin n) ℚ :=
    (((catalanTUnit i)⁻¹ : (MvPowerSeries (Fin n) ℚ)ˣ) : MvPowerSeries (Fin n) ℚ)
  have hti : t * ti = 1 := (catalanTUnit i).mul_inv
  have hu : 2 * (t ^ 2 + 1) * MvPowerSeries.X i = t ^ 2 - 1 := two_mul_t_sq_add_one_mul_X i
  linear_combination (t ^ 2 - 1) * ti * hu - 2 * MvPowerSeries.X i * t ^ 3 * hti

/-- **Spectral Euler-derivation translation**:
`(1 - 2 u_0 z_0) * (u_0 ∂_{u_0} F(t(u))) = eval ((-1/2) * (t_0^2 - 1) * ∂_{t_0} F)`. -/
theorem mul_eulerDerivSeries_evalLaurentInSeries {m : ℕ} (F : LaurentPoly (m + 1)) :
    (1 - 2 * MvPowerSeries.X 0 * catalanZSeries 0) *
      eulerDerivSeries 0 (evalLaurentInSeries F) =
      evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) * laurentDeriv 0 F)) := by
  refine mul_left_cancel_ofNat 4 (by decide) ?_
  rw [evalLaurentInSeries_laurentEulerDeriv 0 F, laurentEulerDeriv_apply]
  set t : MvPowerSeries (Fin (m + 1)) ℚ :=
    ((catalanTUnit (0 : Fin (m + 1)) : (MvPowerSeries (Fin (m + 1)) ℚ)ˣ) :
      MvPowerSeries (Fin (m + 1)) ℚ)
  set ti : MvPowerSeries (Fin (m + 1)) ℚ :=
    (((catalanTUnit (0 : Fin (m + 1)))⁻¹ : (MvPowerSeries (Fin (m + 1)) ℚ)ˣ) :
      MvPowerSeries (Fin (m + 1)) ℚ)
  set D : MvPowerSeries (Fin (m + 1)) ℚ := evalLaurentInSeries (laurentDeriv 0 F)
  have hti : t * ti = 1 := (catalanTUnit 0).mul_inv
  have hjac : (t ^ 2 + 1) * (1 - 2 * MvPowerSeries.X 0 * catalanZSeries 0) = -2 * t :=
    t_sq_add_one_mul_one_sub_two_X_z 0
  rw [map_smul, map_smul,
    mul_left_comm ((4 : ℕ) : MvPowerSeries (Fin (m + 1)) ℚ)
      (1 - 2 * MvPowerSeries.X 0 * catalanZSeries 0),
    natCast_mul_smul_eq, natCast_mul_smul_eq,
    show ((4 : ℕ) : ℚ) * (1 / 4 : ℚ) = 1 by norm_num,
    show ((4 : ℕ) : ℚ) * (-1 / 2 : ℚ) = -2 by norm_num, one_smul]
  rw [show (-2 : ℚ) • evalLaurentInSeries ((laurentVar 0 ^ 2 - 1) * laurentDeriv 0 F) =
    -2 * evalLaurentInSeries ((laurentVar 0 ^ 2 - 1) * laurentDeriv 0 F) by
      rw [Algebra.smul_def, map_neg, map_ofNat]]
  simp only [map_mul, map_sub, map_pow, map_one, evalLaurentInSeries_laurentVar,
    evalLaurentInSeries_laurentInvVar]
  change (1 - 2 * MvPowerSeries.X 0 * catalanZSeries 0) * ((t ^ 3 - ti) * D) =
    -2 * ((t ^ 2 - 1) * D)
  linear_combination (t ^ 2 - 1) * ti * D * hjac -
    (1 - 2 * MvPowerSeries.X 0 * catalanZSeries 0) * t ^ 3 * D * hti - 2 * (t ^ 2 - 1) * D * hti

private lemma quadPrefactor_eval_eq {m : ℕ} :
    evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar (0 : Fin (m + 1)) ^ 2 - 1) *
      quadPrefactor m)) =
      MvPowerSeries.X 0 ^ 2 *
        ((1 / 4 : ℚ) •
          ((catalanTUnit (0 : Fin (m + 1)) : MvPowerSeries (Fin (m + 1)) ℚ) ^ 3 -
            (((catalanTUnit (0 : Fin (m + 1)))⁻¹ : (MvPowerSeries (Fin (m + 1)) ℚ)ˣ) :
              MvPowerSeries (Fin (m + 1)) ℚ))) ^ 2 := by
  refine mul_left_cancel_ofNat 64 (by decide) ?_
  set t : MvPowerSeries (Fin (m + 1)) ℚ :=
    ((catalanTUnit (0 : Fin (m + 1)) : (MvPowerSeries (Fin (m + 1)) ℚ)ˣ) :
      MvPowerSeries (Fin (m + 1)) ℚ)
  set ti : MvPowerSeries (Fin (m + 1)) ℚ :=
    (((catalanTUnit (0 : Fin (m + 1)))⁻¹ : (MvPowerSeries (Fin (m + 1)) ℚ)ˣ) :
      MvPowerSeries (Fin (m + 1)) ℚ)
  set u : MvPowerSeries (Fin (m + 1)) ℚ := MvPowerSeries.X 0
  have hti : t * ti = 1 := (catalanTUnit 0).mul_inv
  have h2u : 2 * u * (t ^ 3 - ti) = (t ^ 2 - 1) ^ 2 * ti := two_X_mul_t_cube_sub_ti 0
  rw [quadPrefactor_eq, map_smul, map_mul, map_smul,
    mul_smul_comm (-1 / 32 : ℚ) (evalLaurentInSeries (laurentVar 0 ^ 2 - 1)), smul_smul,
    natCast_mul_smul_eq, smul_pow, mul_smul_comm ((1 / 4 : ℚ) ^ 2) (u ^ 2), natCast_mul_smul_eq]
  rw [show ((64 : ℕ) : ℚ) * ((-1 / 2 : ℚ) * (-1 / 32 : ℚ)) = 1 by norm_num,
    show ((64 : ℕ) : ℚ) * ((1 / 4 : ℚ) ^ 2) = 4 by norm_num, one_smul]
  rw [show (4 : ℚ) • (u ^ 2 * (t ^ 3 - ti) ^ 2) = (2 * u * (t ^ 3 - ti)) ^ 2 by
    rw [Algebra.smul_def, map_ofNat]; ring, h2u]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, nsmul_eq_mul,
    Nat.cast_ofNat, evalLaurentInSeries_laurentVar, evalLaurentInSeries_laurentInvVar]
  change (t ^ 2 - 1) * (t ^ 4 - 3 * t ^ 2 + 3 - ti ^ 2) = ((t ^ 2 - 1) ^ 2 * ti) ^ 2
  linear_combination -(t ^ 2 - 1) * (t ^ 4 - 3 * t ^ 2 + 3) * (t * ti + 1) * hti

/-- **Spectral diagonal-handle translation**:
`(-1/2)(t_0^2 - 1) * quadPrefactor * diagFirstTwo(∂_0 ∂_1 F)` evaluates to
`u_0^2 * diag(u_0 ∂_0 u_1 ∂_1 F)`. -/
theorem evalLaurentInSeries_quadPrefactor_diag {m : ℕ} (F : LaurentPoly (m + 2)) :
    evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
      (quadPrefactor m * diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 F))))) =
      MvPowerSeries.X 0 ^ 2 *
        mapVarsSeries diagMap (eulerDerivSeries 0 (eulerDerivSeries 1 (evalLaurentInSeries F)))
          := by
  have hL : evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
        (quadPrefactor m * diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 F))))) =
      evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) * quadPrefactor m)) *
        evalLaurentInSeries (diagFirstTwo (laurentDeriv 0 (laurentDeriv 1 F))) := by
    rw [← mul_assoc, ← smul_mul_assoc, map_mul]
  rw [hL, quadPrefactor_eval_eq, ← mapVarsSeries_evalLaurentInSeries_diagFirstTwo]
  have hE01 : eulerDerivSeries 0 (eulerDerivSeries 1 (evalLaurentInSeries F)) =
      evalLaurentInSeries (laurentEulerDeriv 0 (laurentEulerDeriv 1 F)) := by
    rw [evalLaurentInSeries_laurentEulerDeriv 1 F, evalLaurentInSeries_laurentEulerDeriv]
  rw [hE01]
  have hderiv : laurentDeriv 0 (laurentEulerDeriv 1 F) =
      (1 / 4 : ℚ) • ((laurentVar 1 ^ 3 - laurentInvVar 1) * laurentDeriv 0 (laurentDeriv 1 F)) := by
    rw [laurentEulerDeriv_apply, map_smul, laurentDeriv_mul]
    have h01 : laurentDeriv 0 (laurentVar (1 : Fin (m + 2)) ^ 3 - laurentInvVar 1) = 0 := by
      have hne : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
      rw [map_sub, show laurentVar (1 : Fin (m + 2)) ^ 3 =
        laurentVar 1 * (laurentVar 1 * laurentVar 1) by ring, laurentDeriv_mul, laurentDeriv_mul,
        laurentDeriv_laurentVar, laurentDeriv_laurentInvVar,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp
    rw [h01, zero_mul, zero_add]
  have hd1 : diagMap (1 : Fin (m + 2)) = 0 := diagMap_succ 0
  rw [laurentEulerDeriv_apply, hderiv]
  simp only [map_smul, map_mul, map_sub, map_pow, evalLaurentInSeries_laurentVar,
    evalLaurentInSeries_laurentInvVar, mapVarsSeries_catalanTUnit,
    mapVarsSeries_catalanTUnit_inv, diagMap_zero, hd1, smul_mul_assoc, mul_smul_comm, smul_pow,
    smul_smul]
  norm_num; ring

/-- **Spectral splitting translation**:
`(-1/2)(t_0^2 - 1) * quadPrefactor * subsetEmbed I (∂_0 F₁) * subsetEmbed Iᶜ (∂_0 F₂)`
evaluates to `u_0^2 * subsetEmbed_I(u_0 ∂_0 F₁) * subsetEmbed_{Iᶜ}(u_0 ∂_0 F₂)`. -/
theorem evalLaurentInSeries_quadPrefactor_subsetEmbed {m : ℕ} (I : Finset (Fin m))
    (F₁ : LaurentPoly (I.card + 1)) (F₂ : LaurentPoly (Iᶜ.card + 1)) :
    evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
      (quadPrefactor m *
        (subsetEmbed I (laurentDeriv 0 F₁) * subsetEmbed Iᶜ (laurentDeriv 0 F₂))))) =
      MvPowerSeries.X 0 ^ 2 *
        (mapVarsSeries (subsetEmbedMap I) (eulerDerivSeries 0 (evalLaurentInSeries F₁)) *
          mapVarsSeries (subsetEmbedMap Iᶜ) (eulerDerivSeries 0 (evalLaurentInSeries F₂))) := by
  have hL : evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) *
        (quadPrefactor m *
          (subsetEmbed I (laurentDeriv 0 F₁) * subsetEmbed Iᶜ (laurentDeriv 0 F₂))))) =
      evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) * quadPrefactor m)) *
        (evalLaurentInSeries (subsetEmbed I (laurentDeriv 0 F₁)) *
          evalLaurentInSeries (subsetEmbed Iᶜ (laurentDeriv 0 F₂))) := by
    rw [← mul_assoc, ← smul_mul_assoc, map_mul, map_mul]
  rw [hL, quadPrefactor_eval_eq, ← mapVarsSeries_evalLaurentInSeries_subsetEmbed,
    ← mapVarsSeries_evalLaurentInSeries_subsetEmbed,
    evalLaurentInSeries_laurentEulerDeriv 0 F₁, evalLaurentInSeries_laurentEulerDeriv 0 F₂,
    laurentEulerDeriv_apply, laurentEulerDeriv_apply]
  simp only [map_smul, map_mul, map_sub, map_pow, evalLaurentInSeries_laurentVar,
    evalLaurentInSeries_laurentInvVar, mapVarsSeries_catalanTUnit,
    mapVarsSeries_catalanTUnit_inv, subsetEmbedMap_zero, smul_mul_assoc, mul_smul_comm, smul_pow,
    smul_smul]
  norm_num; ring

/-- Spectral-coordinate identity for the unstable `(0, 2)` generating series:
`4 t_0 (t_0 + t_1) (u_0 ∂_{u_0} F_{0,2}) = (t_0 + 1)(t_0^2 + 1)(t_1 + 1)`. -/
theorem mul_eulerDerivSeries_cellGraphGenSeries_zero_two :
    4 * (catalanTUnit (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) *
      ((catalanTUnit (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) +
        (catalanTUnit (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ)) *
      eulerDerivSeries 0 (cellGraphGenSeries 0 2) =
      ((catalanTUnit (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) + 1) *
        ((catalanTUnit (0 : Fin 2) : MvPowerSeries (Fin 2) ℚ) ^ 2 + 1) *
        ((catalanTUnit (1 : Fin 2) : MvPowerSeries (Fin 2) ℚ) + 1) := by
  set z₀ : MvPowerSeries (Fin 2) ℚ := catalanZSeries 0
  set z₁ : MvPowerSeries (Fin 2) ℚ := catalanZSeries 1
  set t₀ : MvPowerSeries (Fin 2) ℚ :=
    ((catalanTUnit (0 : Fin 2) : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ)
  set t₁ : MvPowerSeries (Fin 2) ℚ :=
    ((catalanTUnit (1 : Fin 2) : (MvPowerSeries (Fin 2) ℚ)ˣ) : MvPowerSeries (Fin 2) ℚ)
  set G : MvPowerSeries (Fin 2) ℚ := eulerDerivSeries 0 (cellGraphGenSeries 0 2)
  have ht0 : (1 - z₀) * t₀ = -(1 + z₀) := mul_catalanTUnit 0
  have ht1 : (1 - z₁) * t₁ = -(1 + z₁) := mul_catalanTUnit 1
  have ht0s : (1 - z₀) ^ 2 * t₀ ^ 2 = (1 + z₀) ^ 2 := by
    calc (1 - z₀) ^ 2 * t₀ ^ 2 = ((1 - z₀) * t₀) ^ 2 := by ring
      _ = (-(1 + z₀)) ^ 2 := by rw [ht0]
      _ = (1 + z₀) ^ 2 := by ring
  have hmul : ((1 - z₀) ^ 3 * (1 - z₁)) * (4 * t₀ * (t₀ + t₁) * G) =
      ((1 - z₀) ^ 3 * (1 - z₁)) * ((t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1)) := by
    have hL : (1 - z₀) ^ 3 * (1 - z₁) * (4 * t₀ * (t₀ + t₁)) =
        8 * (1 - z₀ * z₁) * (1 - z₀ ^ 2) := by
      calc (1 - z₀) ^ 3 * (1 - z₁) * (4 * t₀ * (t₀ + t₁))
          = 4 * (1 - z₀) * (1 - z₁) * ((1 - z₀) ^ 2 * t₀ ^ 2) +
            4 * (1 - z₀) ^ 2 * ((1 - z₀) * t₀) * ((1 - z₁) * t₁) := by ring
        _ = 4 * (1 - z₀) * (1 - z₁) * (1 + z₀) ^ 2 +
            4 * (1 - z₀) ^ 2 * (-(1 + z₀)) * (-(1 + z₁)) := by rw [ht0s, ht0, ht1]
        _ = 8 * (1 - z₀ * z₁) * (1 - z₀ ^ 2) := by ring
    have hR : (1 - z₀) ^ 3 * (1 - z₁) * ((t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1)) =
        8 * (z₀ * (1 + z₀ ^ 2) * z₁) := by
      have ha : (1 - z₀) * (t₀ + 1) = -2 * z₀ := by linear_combination ht0
      have hb : (1 - z₀) ^ 2 * (t₀ ^ 2 + 1) = 2 * (1 + z₀ ^ 2) := by linear_combination ht0s
      have hc : (1 - z₁) * (t₁ + 1) = -2 * z₁ := by linear_combination ht1
      calc (1 - z₀) ^ 3 * (1 - z₁) * ((t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1))
          = ((1 - z₀) * (t₀ + 1)) * ((1 - z₀) ^ 2 * (t₀ ^ 2 + 1)) * ((1 - z₁) * (t₁ + 1)) := by
            ring
        _ = (-2 * z₀) * (2 * (1 + z₀ ^ 2)) * (-2 * z₁) := by rw [ha, hb, hc]
        _ = 8 * (z₀ * (1 + z₀ ^ 2) * z₁) := by ring
    calc ((1 - z₀) ^ 3 * (1 - z₁)) * (4 * t₀ * (t₀ + t₁) * G)
        = ((1 - z₀) ^ 3 * (1 - z₁) * (4 * t₀ * (t₀ + t₁))) * G := by ring
      _ = 8 * ((1 - z₀ * z₁) * (1 - z₀ ^ 2) * G) := by rw [hL]; ring
      _ = 8 * (z₀ * (1 + z₀ ^ 2) * z₁) := by rw [eulerDerivSeries_cellGraphGenSeries_zero_two]
      _ = ((1 - z₀) ^ 3 * (1 - z₁)) * ((t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1)) := hR.symm
  exact (isUnit_of_constantCoeff_ne_zero (by
    simp [z₀, z₁, catalanZSeries_eq_toMvPowerSeries,
      constantCoeff_toMvPowerSeries])).mul_left_cancel hmul

private lemma isEvenInVar_qOp {r : ℕ} {H : LaurentPoly (r + 1)} (hH : IsOddOrConstInVar 0 H) :
    IsEvenInVar 0 (qOp H) := by
  rw [qOp_eq]
  refine isEvenInVar_smul _ (isEvenInVar_mul ?_ (isEvenInVar_laurentDeriv hH))
  refine isEvenInVar_sub (isEvenInVar_add (isEvenInVar_sub ?_ ?_) ?_) ?_
  · rw [laurentVar_pow_four_eq, isEvenInVar_iff]; intro e he
    rcases (by simpa [AddMonoidAlgebra.coeff_single] using he :
      e = Finsupp.single (0 : Fin (r + 1)) (4 : ℤ)) with rfl
    exact ⟨2, by simp⟩
  · refine isEvenInVar_smul _ ?_
    rw [laurentVar_sq_eq, isEvenInVar_iff]; intro e he
    rcases (by simpa [AddMonoidAlgebra.coeff_single] using he :
      e = Finsupp.single (0 : Fin (r + 1)) (2 : ℤ)) with rfl
    exact ⟨1, by simp⟩
  · rw [isEvenInVar_iff]; intro e he
    rw [show (3 : LaurentPoly (r + 1)) = AddMonoidAlgebra.single 0 3 by
      simp [AddMonoidAlgebra.ofNat_def]] at he
    rcases (by simpa [AddMonoidAlgebra.coeff_single] using he :
      e = (0 : Fin (r + 1) →₀ ℤ)) with rfl
    exact ⟨0, by simp⟩
  · rw [laurentInvVar_sq_eq, isEvenInVar_iff]; intro e he
    rcases (by simpa [AddMonoidAlgebra.coeff_single] using he :
      e = -Finsupp.single (0 : Fin (r + 1)) (2 : ℤ)) with rfl
    exact ⟨-1, by simp⟩

/-- **Spectral merge + unstable `(0, 2)` splitting translation**:
`(-1/2)(t_0^2 - 1) * eval(mergeLaurentOp k H)` equals the exact series sum of the
`mergeSeries k` contraction term and the two unstable `(0, 2)` splitting terms. -/
theorem evalLaurentInSeries_mergeLaurentOp {r : ℕ} (k : Fin (r + 1))
    {H : LaurentPoly (r + 1)} (hH : IsOddOrConstInVar 0 H) :
    evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) * mergeLaurentOp k H)) =
      mergeSeries k (eulerDerivSeries 0 (evalLaurentInSeries H)) +
        2 * MvPowerSeries.X 0 ^ 2 *
          mapVarsSeries (pairZeroSuccMap k) (eulerDerivSeries 0 (cellGraphGenSeries 0 2)) *
          mapVarsSeries k.succ.succAbove (eulerDerivSeries 0 (evalLaurentInSeries H)) := by
  set t₀ : MvPowerSeries (Fin (r + 2)) ℚ :=
    ((catalanTUnit (0 : Fin (r + 2)) : (MvPowerSeries (Fin (r + 2)) ℚ)ˣ) :
      MvPowerSeries (Fin (r + 2)) ℚ)
  set ti₀ : MvPowerSeries (Fin (r + 2)) ℚ :=
    (((catalanTUnit (0 : Fin (r + 2)))⁻¹ : (MvPowerSeries (Fin (r + 2)) ℚ)ˣ) :
      MvPowerSeries (Fin (r + 2)) ℚ)
  set t₁ : MvPowerSeries (Fin (r + 2)) ℚ :=
    ((catalanTUnit k.succ : (MvPowerSeries (Fin (r + 2)) ℚ)ˣ) : MvPowerSeries (Fin (r + 2)) ℚ)
  set ti₁ : MvPowerSeries (Fin (r + 2)) ℚ :=
    (((catalanTUnit k.succ)⁻¹ : (MvPowerSeries (Fin (r + 2)) ℚ)ˣ) : MvPowerSeries (Fin (r + 2)) ℚ)
  set u₀ : MvPowerSeries (Fin (r + 2)) ℚ := MvPowerSeries.X 0
  set u₁ : MvPowerSeries (Fin (r + 2)) ℚ := MvPowerSeries.X k.succ
  set D₀ : MvPowerSeries (Fin (r + 2)) ℚ :=
    evalLaurentInSeries (insertZeroVar k.succ (laurentDeriv 0 H))
  set D₁ : MvPowerSeries (Fin (r + 2)) ℚ :=
    evalLaurentInSeries (substZeroTo k.succ (laurentDeriv 0 H))
  set A : MvPowerSeries (Fin (r + 1)) ℚ := eulerDerivSeries 0 (evalLaurentInSeries H)
  set A₀ : MvPowerSeries (Fin (r + 2)) ℚ := mapVarsSeries k.succ.succAbove A
  set A₁ : MvPowerSeries (Fin (r + 2)) ℚ := mapVarsSeries (substZeroMap k.succ) A
  set G : MvPowerSeries (Fin (r + 2)) ℚ :=
    mapVarsSeries (pairZeroSuccMap k) (eulerDerivSeries 0 (cellGraphGenSeries 0 2))
  have hti0 : t₀ * ti₀ = 1 := (catalanTUnit 0).mul_inv
  have hti1 : t₁ * ti₁ = 1 := (catalanTUnit k.succ).mul_inv
  have hu0 : 2 * (t₀ ^ 2 + 1) * u₀ = t₀ ^ 2 - 1 := two_mul_t_sq_add_one_mul_X 0
  have hu1 : 2 * (t₁ ^ 2 + 1) * u₁ = t₁ ^ 2 - 1 := two_mul_t_sq_add_one_mul_X k.succ
  have h2u0 : 2 * u₀ * (t₀ ^ 3 - ti₀) = (t₀ ^ 2 - 1) ^ 2 * ti₀ := two_X_mul_t_cube_sub_ti 0
  have h2u1 : 2 * u₁ * (t₁ ^ 3 - ti₁) = (t₁ ^ 2 - 1) ^ 2 * ti₁ := two_X_mul_t_cube_sub_ti k.succ
  have hudiff : 2 * (t₀ ^ 2 + 1) * (t₁ ^ 2 + 1) * (u₀ - u₁) = 2 * (t₀ ^ 2 - t₁ ^ 2) := by
    linear_combination (t₁ ^ 2 + 1) * hu0 - (t₀ ^ 2 + 1) * hu1
  have hudiff' : (t₀ ^ 2 + 1) * (t₁ ^ 2 + 1) * (u₀ - u₁) = t₀ ^ 2 - t₁ ^ 2 :=
    mul_left_cancel_ofNat 2 (by decide) (by simpa [mul_assoc] using hudiff)
  have hG : 4 * t₀ * (t₀ + t₁) * G = (t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1) := by
    simpa only [map_mul, map_add, map_pow, map_one, map_ofNat, mapVarsSeries_catalanTUnit,
      pairZeroSuccMap_zero, pairZeroSuccMap_one] using
      congrArg (mapVarsSeries (pairZeroSuccMap k)) mul_eulerDerivSeries_cellGraphGenSeries_zero_two
  have hsucc0 : k.succ.succAbove (0 : Fin (r + 1)) = 0 := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]; rfl
  have hA0 : 4 * A₀ = (t₀ ^ 3 - ti₀) * D₀ := by
    have h := congrArg (mapVarsSeries k.succ.succAbove)
      (evalLaurentInSeries_laurentEulerDeriv 0 H)
    rw [laurentEulerDeriv_apply, map_smul, map_smul] at h
    have h4 := congrArg (((4 : ℕ) : MvPowerSeries (Fin (r + 2)) ℚ) * ·) h
    rw [natCast_mul_smul_eq] at h4; norm_num at h4
    simpa only [A₀, A, D₀, ← mapVarsSeries_evalLaurentInSeries_insertZeroVar, map_mul, map_sub,
      map_pow, evalLaurentInSeries_laurentVar, evalLaurentInSeries_laurentInvVar,
      mapVarsSeries_catalanTUnit, mapVarsSeries_catalanTUnit_inv, hsucc0] using h4
  have hA1 : 4 * A₁ = (t₁ ^ 3 - ti₁) * D₁ := by
    have h := congrArg (mapVarsSeries (substZeroMap k.succ))
      (evalLaurentInSeries_laurentEulerDeriv 0 H)
    rw [laurentEulerDeriv_apply, map_smul, map_smul] at h
    have h4 := congrArg (((4 : ℕ) : MvPowerSeries (Fin (r + 2)) ℚ) * ·) h
    rw [natCast_mul_smul_eq] at h4; norm_num at h4
    simpa only [A₁, A, D₁, ← mapVarsSeries_evalLaurentInSeries_substZeroTo, map_mul, map_sub,
      map_pow, evalLaurentInSeries_laurentVar, evalLaurentInSeries_laurentInvVar,
      mapVarsSeries_catalanTUnit, mapVarsSeries_catalanTUnit_inv, substZeroMap_zero] using h4
  have hQ_even : IsEvenInVar 0 (qOp H) := isEvenInVar_qOp hH
  have hQ0 : 16 * evalLaurentInSeries (insertZeroVar k.succ (qOp H)) =
      (t₀ ^ 4 - 3 * t₀ ^ 2 + 3 - ti₀ ^ 2) * D₀ := by
    rw [qOp_eq, map_smul, map_smul, show (16 : MvPowerSeries (Fin (r + 2)) ℚ) = ((16 : ℕ) : _) by
      norm_num, natCast_mul_smul_eq, show ((16 : ℕ) : ℚ) * (1 / 16 : ℚ) = 1 by norm_num, one_smul]
    simp only [map_mul, map_sub, map_add, nsmul_eq_mul, Nat.cast_ofNat, map_pow, map_ofNat,
      insertZeroVar_laurentVar, insertZeroVar_laurentInvVar, hsucc0, evalLaurentInSeries_laurentVar,
        evalLaurentInSeries_laurentInvVar]
    rfl
  have hQ1 : 16 * evalLaurentInSeries (substZeroTo k.succ (qOp H)) =
      (t₁ ^ 4 - 3 * t₁ ^ 2 + 3 - ti₁ ^ 2) * D₁ := by
    rw [qOp_eq, map_smul, map_smul, show (16 : MvPowerSeries (Fin (r + 2)) ℚ) = ((16 : ℕ) : _) by
      norm_num, natCast_mul_smul_eq, show ((16 : ℕ) : ℚ) * (1 / 16 : ℚ) = 1 by norm_num, one_smul]
    simp only [map_mul, map_sub, map_add, nsmul_eq_mul, Nat.cast_ofNat, map_pow, map_ofNat,
      substZeroTo_laurentVar_zero, substZeroTo_laurentInvVar_zero, evalLaurentInSeries_laurentVar,
        evalLaurentInSeries_laurentInvVar]
    rfl
  have hdiv : 16 * ((t₀ ^ 2 - t₁ ^ 2) * evalLaurentInSeries (divDiffTerm k (qOp H))) =
      -t₁ * ((t₀ ^ 4 - 3 * t₀ ^ 2 + 3 - ti₀ ^ 2) * D₀ -
        (t₁ ^ 4 - 3 * t₁ ^ 2 + 3 - ti₁ ^ 2) * D₁) := by
    have h := congrArg (16 * evalLaurentInSeries ·) (mul_divDiffTerm k hQ_even)
    simp only [map_mul, map_sub, map_neg, map_pow, evalLaurentInSeries_laurentVar] at h
    calc 16 * ((t₀ ^ 2 - t₁ ^ 2) * evalLaurentInSeries (divDiffTerm k (qOp H)))
        = 16 * (-t₁ * (evalLaurentInSeries (insertZeroVar k.succ (qOp H)) -
            evalLaurentInSeries (substZeroTo k.succ (qOp H)))) := h
      _ = -t₁ * (16 * evalLaurentInSeries (insertZeroVar k.succ (qOp H)) -
            16 * evalLaurentInSeries (substZeroTo k.succ (qOp H))) := by ring
      _ = _ := by rw [hQ0, hQ1]
  have hM : 32 * ((t₀ ^ 2 - t₁ ^ 2) *
      evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) * mergeLaurentOp k H))) =
      (t₀ ^ 2 - 1) * ((t₀ ^ 2 - t₁ ^ 2) * (t₀ ^ 2 - 2 + ti₀ ^ 2) * D₀ +
        t₁ * ((t₀ ^ 4 - 3 * t₀ ^ 2 + 3 - ti₀ ^ 2) * D₀ -
          (t₁ ^ 4 - 3 * t₁ ^ 2 + 3 - ti₁ ^ 2) * D₁)) := by
    rw [mergeLaurentOp_eq, linPrefactor1_eq, map_smul, mul_smul_comm,
      show (32 : MvPowerSeries (Fin (r + 2)) ℚ) = ((32 : ℕ) : _) by norm_num, natCast_mul_smul_eq,
      show ((32 : ℕ) : ℚ) * (-1 / 2 : ℚ) = -16 by norm_num]
    rw [show (-16 : ℚ) • ((t₀ ^ 2 - t₁ ^ 2) *
      evalLaurentInSeries ((laurentVar 0 ^ 2 - 1) *
        ((-1 / 16 : ℚ) • (laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) *
          insertZeroVar k.succ (laurentDeriv 0 H) + divDiffTerm k (qOp H)))) =
      -16 * ((t₀ ^ 2 - t₁ ^ 2) *
        evalLaurentInSeries ((laurentVar 0 ^ 2 - 1) *
          ((-1 / 16 : ℚ) • (laurentVar 0 ^ 2 - 2 + laurentInvVar 0 ^ 2) *
            insertZeroVar k.succ (laurentDeriv 0 H) + divDiffTerm k (qOp H)))) by
        rw [Algebra.smul_def, map_neg, map_ofNat]]
    have h16l : (-16 : MvPowerSeries (Fin (r + 2)) ℚ) * ((-1 / 16 : ℚ) • (t₀ ^ 2 - 2 + ti₀ ^ 2)) =
        t₀ ^ 2 - 2 + ti₀ ^ 2 := by
      rw [Algebra.smul_def, ← mul_assoc, show (-16 : MvPowerSeries (Fin (r + 2)) ℚ) =
        algebraMap ℚ _ (-16) by rw [map_neg, map_ofNat], ← map_mul]; norm_num
    simp only [map_mul, map_add, map_sub, map_smul, map_pow, map_one, map_ofNat,
      evalLaurentInSeries_laurentVar, evalLaurentInSeries_laurentInvVar]
    change (-16 : MvPowerSeries (Fin (r + 2)) ℚ) * ((t₀ ^ 2 - t₁ ^ 2) * ((t₀ ^ 2 - 1) *
      (((-1 / 16 : ℚ) • (t₀ ^ 2 - 2 + ti₀ ^ 2)) * D₀ +
        evalLaurentInSeries (divDiffTerm k (qOp H))))) = _
    linear_combination (t₀ ^ 2 - 1) * (t₀ ^ 2 - t₁ ^ 2) * D₀ * h16l - (t₀ ^ 2 - 1) * hdiv
  have hmul : (u₀ - u₁) * (32 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1)) *
      evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) * mergeLaurentOp k H)) =
      (u₀ - u₁) * (32 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1)) *
        (mergeSeries k A + 2 * u₀ ^ 2 * G * A₀) := by
    have hL1 : (u₀ - u₁) * (32 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1)) *
        evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) * mergeLaurentOp k H)) =
        t₀ * (t₀ ^ 2 + 1) * (32 * ((t₀ ^ 2 - t₁ ^ 2) *
          evalLaurentInSeries ((-1 / 2 : ℚ) • ((laurentVar 0 ^ 2 - 1) * mergeLaurentOp k H)))) := by
      rw [← hudiff']; ring
    have hR1 : (u₀ - u₁) * (32 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1)) *
        (mergeSeries k A + 2 * u₀ ^ 2 * G * A₀) =
        8 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1) * (u₀ * u₁ * (u₀ * (4 * A₀) - u₁ * (4 * A₁))) +
        4 * u₀ ^ 2 * (t₀ ^ 2 + 1) * (t₀ - t₁) * (4 * t₀ * (t₀ + t₁) * G) * (4 * A₀) := by
      calc (u₀ - u₁) * (32 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1)) *
            (mergeSeries k A + 2 * u₀ ^ 2 * G * A₀)
          = 32 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1) * ((u₀ - u₁) * mergeSeries k A) +
            16 * u₀ ^ 2 * (t₀ ^ 2 + 1) * ((t₀ ^ 2 + 1) * (t₁ ^ 2 + 1) * (u₀ - u₁)) *
              (4 * t₀ * G) * A₀ := by ring
        _ = _ := by rw [mul_sub_X_mergeSeries, hudiff']; ring
    rw [hL1, hM, hR1, hG, hA0, hA1]
    have hf0a : t₀ * (t₀ ^ 2 - 2 + ti₀ ^ 2) = (t₀ ^ 2 - 1) ^ 2 * ti₀ := by
      linear_combination (-(t₀ ^ 3 - 2 * t₀ - ti₀)) * hti0
    have hf0b : t₀ * (t₀ ^ 4 - 3 * t₀ ^ 2 + 3 - ti₀ ^ 2) = (t₀ ^ 2 - 1) ^ 3 * ti₀ := by
      linear_combination (-(t₀ ^ 5 - 3 * t₀ ^ 3 + 3 * t₀ + ti₀)) * hti0
    have hf1 : t₁ * (t₁ ^ 4 - 3 * t₁ ^ 2 + 3 - ti₁ ^ 2) = (t₁ ^ 2 - 1) ^ 3 * ti₁ := by
      linear_combination (-(t₁ ^ 5 - 3 * t₁ ^ 3 + 3 * t₁ + ti₁)) * hti1
    have ht0c : t₀ ^ 3 - ti₀ = (t₀ ^ 2 + 1) * (t₀ ^ 2 - 1) * ti₀ := by
      linear_combination (-t₀ ^ 3) * hti0
    have hD1 : -(t₀ * (t₀ ^ 2 + 1) * ((t₀ ^ 2 - 1) * (t₁ * (t₁ ^ 4 - 3 * t₁ ^ 2 + 3 - ti₁ ^ 2)))) =
        -(8 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1) * (u₀ * u₁ * (u₁ * (t₁ ^ 3 - ti₁)))) := by
      have hR : 8 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1) * (u₀ * u₁ * (u₁ * (t₁ ^ 3 - ti₁))) =
          t₀ * (t₀ ^ 2 + 1) * (t₀ ^ 2 - 1) * (t₁ ^ 2 - 1) ^ 3 * ti₁ := by
        calc _ = t₀ * (t₀ ^ 2 + 1) * (2 * (t₀ ^ 2 + 1) * u₀) * (2 * (t₁ ^ 2 + 1) * u₁) *
              (2 * u₁ * (t₁ ^ 3 - ti₁)) := by ring
          _ = _ := by rw [hu0, hu1, h2u1]; ring
      rw [hR, hf1]; ring
    have hD0 : t₀ * (t₀ ^ 2 + 1) * ((t₀ ^ 2 - 1) * ((t₀ ^ 2 - t₁ ^ 2) * (t₀ ^ 2 - 2 + ti₀ ^ 2) +
          t₁ * (t₀ ^ 4 - 3 * t₀ ^ 2 + 3 - ti₀ ^ 2))) =
        8 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1) * (u₀ * u₁ * (u₀ * (t₀ ^ 3 - ti₀))) +
        4 * u₀ ^ 2 * (t₀ ^ 2 + 1) * (t₀ - t₁) * ((t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1)) *
          (t₀ ^ 3 - ti₀) := by
      have hRa : 8 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1) * (u₀ * u₁ * (u₀ * (t₀ ^ 3 - ti₀))) =
          t₀ * (t₀ ^ 2 + 1) * (t₀ ^ 2 - 1) ^ 3 * (t₁ ^ 2 - 1) * ti₀ := by
        calc _ = t₀ * (t₀ ^ 2 + 1) * (2 * (t₀ ^ 2 + 1) * u₀) * (2 * (t₁ ^ 2 + 1) * u₁) *
              (2 * u₀ * (t₀ ^ 3 - ti₀)) := by ring
          _ = _ := by rw [hu0, hu1, h2u0]; ring
      have hRb : 4 * u₀ ^ 2 * (t₀ ^ 2 + 1) * (t₀ - t₁) *
            ((t₀ + 1) * (t₀ ^ 2 + 1) * (t₁ + 1)) * (t₀ ^ 3 - ti₀) =
          (t₀ ^ 2 + 1) * (t₀ ^ 2 - 1) ^ 3 * (t₀ - t₁) * (t₀ + 1) * (t₁ + 1) * ti₀ := by
        calc _ = (2 * (t₀ ^ 2 + 1) * u₀) ^ 2 * (t₀ - t₁) * (t₀ + 1) * (t₁ + 1) *
              (t₀ ^ 3 - ti₀) := by ring
          _ = _ := by rw [hu0, ht0c]; ring
      rw [hRa, hRb]
      linear_combination (t₀ ^ 2 + 1) * (t₀ ^ 2 - 1) * (t₀ ^ 2 - t₁ ^ 2) * hf0a +
        (t₀ ^ 2 + 1) * (t₀ ^ 2 - 1) * t₁ * hf0b
    linear_combination D₀ * hD0 + D₁ * hD1
  rw [mul_assoc (u₀ - u₁), mul_assoc (u₀ - u₁)] at hmul
  have h2 := mul_X_sub_X_cancel (Fin.succ_ne_zero k).symm hmul
  have hu : IsUnit (32 * t₀ * (t₀ ^ 2 + 1) ^ 2 * (t₁ ^ 2 + 1)) := by
    have ht0c : MvPowerSeries.constantCoeff t₀ = -1 := by
      simp [t₀, catalanTUnit_eq_map, constantCoeff_toMvPowerSeries,
        constantCoeff_catalanTUnitUnivar.1]
    have ht1c : MvPowerSeries.constantCoeff t₁ = -1 := by
      simp [t₁, catalanTUnit_eq_map, constantCoeff_toMvPowerSeries,
        constantCoeff_catalanTUnitUnivar.1]
    exact isUnit_of_constantCoeff_ne_zero (by simp [ht0c, ht1c, map_ofNat])
  exact hu.mul_left_cancel h2

/-! ### 2. Equivariance and Coefficient Extraction for `cellGraphGenSeries` -/

/-- Composition law for coordinate substitution `mapVarsSeries` along injective maps. -/
theorem mapVarsSeries_comp_injective {a b c : ℕ} {ψ : Fin b → Fin c} {φ : Fin a → Fin b}
    (hψ : Function.Injective ψ) (hφ : Function.Injective φ) (f : MvPowerSeries (Fin a) ℚ) :
    mapVarsSeries ψ (mapVarsSeries φ f) = mapVarsSeries (ψ ∘ φ) f := by
  ext e
  rw [coeff_mapVarsSeries_injective hψ, coeff_mapVarsSeries_injective (hψ.comp hφ)]
  split_ifs with h1 h2 h2
  · rw [coeff_mapVarsSeries_injective hφ]
    have h3 : ∀ j, j ∉ Set.range φ → (e.comapDomain ψ hψ.injOn) j = 0 := fun j hj ↦ by
      rw [Finsupp.comapDomain_apply]
      exact h2 (ψ j) fun ⟨i, hi⟩ ↦ hj ⟨i, hψ hi⟩
    split_ifs
    exact congrArg (MvPowerSeries.coeff · f) (Finsupp.ext fun _ ↦ rfl)
  · rw [coeff_mapVarsSeries_injective hφ]
    split_ifs with h3
    · exfalso; apply h2; intro j hj
      by_cases hψj : j ∈ Set.range ψ
      · rcases hψj with ⟨i, rfl⟩
        have hi : i ∉ Set.range φ := fun ⟨a', ha'⟩ ↦ hj ⟨a', by simp [ha']⟩
        simpa [Finsupp.comapDomain_apply] using h3 i hi
      · exact h1 j hψj
    · rfl
  · exfalso; apply h1; intro j hj
    exact h2 j fun ⟨i, hi⟩ ↦ hj ⟨φ i, hi⟩
  · rfl

/-- Invariance of `cellGraphGenSeries g` under reindexing equivalences `Fin a ≃ Fin b`. -/
theorem mapVarsSeries_cellGraphGenSeries_equiv {g a b : ℕ} (σ : Fin a ≃ Fin b) :
    mapVarsSeries σ (cellGraphGenSeries g a) = cellGraphGenSeries g b := by
  ext e
  rw [coeff_mapVarsSeries_injective σ.injective]
  have hr : ∀ j, j ∉ Set.range σ → e j = 0 := fun j hj ↦ absurd ⟨σ.symm j, σ.apply_symm_apply j⟩ hj
  split_ifs
  rw [coeff_cellGraphGenSeries, coeff_cellGraphGenSeries]
  have hpos_iff : (∀ i : Fin a, 0 < (e.comapDomain σ σ.injective.injOn) i) ↔
      ∀ j : Fin b, 0 < e j :=
    ⟨fun h j ↦ by simpa [Finsupp.comapDomain_apply] using h (σ.symm j),
      fun h i ↦ by simpa [Finsupp.comapDomain_apply] using h (σ i)⟩
  by_cases hpos : ∀ j : Fin b, 0 < e j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpos_iff.mpr hpos) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    simp only [Finsupp.comapDomain_apply]
    change (cellGraphCount g ((fun j ↦ e j) ∘ σ) : ℚ) / ∏ i, (e (σ i) : ℚ) = _
    rw [cellGraphCount_comp_equiv g (fun j ↦ e j) σ,
      Fintype.prod_equiv σ (fun i ↦ (e (σ i) : ℚ)) (fun j ↦ (e j : ℚ)) (fun _ ↦ rfl)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hpos_iff.mp h) hpos,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpos]

/-- Reindexing equivalences fixing `0` commute with `eulerDerivSeries 0`. -/
theorem mapVarsSeries_eulerDerivSeries_equiv_zero {a b : ℕ} (σ : Fin (a + 1) ≃ Fin (b + 1))
    (h0 : σ 0 = 0) (f : MvPowerSeries (Fin (a + 1)) ℚ) :
    mapVarsSeries σ (eulerDerivSeries 0 f) = eulerDerivSeries 0 (mapVarsSeries σ f) := by
  ext e
  have hr : ∀ j, j ∉ Set.range σ → e j = 0 := fun j hj ↦ absurd ⟨σ.symm j, σ.apply_symm_apply j⟩ hj
  rw [coeff_mapVarsSeries_injective σ.injective, coeff_eulerDerivSeries, coeff_eulerDerivSeries,
    coeff_mapVarsSeries_injective σ.injective]
  split_ifs
  simp only [Finsupp.comapDomain_apply, h0]

/-- Vanishing of `cellGraphGenSeries g n` at any exponent with a zero coordinate. -/
theorem coeff_cellGraphGenSeries_of_exists_zero {g n : ℕ} {e : Fin n →₀ ℕ}
    (h : ∃ i, e i = 0) : MvPowerSeries.coeff e (cellGraphGenSeries g n) = 0 := by
  rcases h with ⟨i, hi⟩
  rw [coeff_cellGraphGenSeries, ite_eq_right_iff.mpr fun hall ↦ by have := hall i; omega]

/-- Vanishing of `eulerDerivSeries 0 (cellGraphGenSeries g (m + 1))` at any exponent with a zero
coordinate. -/
theorem coeff_eulerDerivSeries_genSeries_of_exists_zero {g m : ℕ} {e : Fin (m + 1) →₀ ℕ}
    (h : ∃ i, e i = 0) :
    MvPowerSeries.coeff e (eulerDerivSeries 0 (cellGraphGenSeries g (m + 1))) = 0 := by
  rw [coeff_eulerDerivSeries, coeff_cellGraphGenSeries_of_exists_zero h, mul_zero]

/-- Positive-exponent coefficient formula for `eulerDerivSeries 0 (cellGraphGenSeries g (m + 1))`.
-/
theorem coeff_eulerDerivSeries_genSeries_pos {g m : ℕ} {e : Fin (m + 1) →₀ ℕ}
    (hpos : ∀ i, 0 < e i) :
    MvPowerSeries.coeff e (eulerDerivSeries 0 (cellGraphGenSeries g (m + 1))) =
      (cellGraphCount g (fun i ↦ e i) : ℚ) / ∏ j : Fin m, (e j.succ : ℚ) := by
  rw [coeff_eulerDerivSeries, coeff_cellGraphGenSeries,
    ite_eq_left_iff.mpr fun h ↦ absurd hpos h, Fin.prod_univ_succ]
  have h0 : (e 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos 0).ne'
  field_simp [h0]

private lemma coeff_X_zero_sq_mul {m : ℕ} (f : MvPowerSeries (Fin (m + 1)) ℚ)
    (e : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X 0 ^ 2 * f) =
      if 2 ≤ e 0 then MvPowerSeries.coeff (e - Finsupp.single 0 2) f else 0 := by
  have hX2 : (MvPowerSeries.X (0 : Fin (m + 1)) : MvPowerSeries (Fin (m + 1)) ℚ) ^ 2 =
      MvPowerSeries.monomial (Finsupp.single 0 2) 1 := by
    rw [sq, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, ← Finsupp.single_add, one_mul]
  rw [hX2, MvPowerSeries.coeff_monomial_mul]
  have hle : Finsupp.single (0 : Fin (m + 1)) (2 : ℕ) ≤ e ↔ 2 ≤ e 0 := by
    refine ⟨fun h ↦ by simpa using h 0, fun h i ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi; simpa using h
    · simp [Finsupp.single_eq_of_ne hi]
  by_cases h2 : 2 ≤ e 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hle.mpr h2) h,
      ite_eq_left_iff.mpr fun h ↦ absurd h2 h, one_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hle.mp h) h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2]

private lemma succ_succAbove_eq {r : ℕ} (k : Fin (r + 1)) (j : Fin r) :
    k.succ.succAbove j.succ = (k.succAbove j).succ := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> simp <;> omega

/-- Vanishing of `mergeSeries k` on `eulerDerivSeries 0 (cellGraphGenSeries g (r + 1))` when any
coordinate of `e` is zero. -/
theorem coeff_mergeSeries_genSeries_of_exists_zero {g r : ℕ} (k : Fin (r + 1))
    {e : Fin (r + 2) →₀ ℕ} (hz : ∃ i, e i = 0) :
    MvPowerSeries.coeff e (mergeSeries k (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1)))) =
      0 := by
  rw [coeff_mergeSeries]
  split_ifs with h0k
  · rcases hz with ⟨i, hi⟩
    have hi0 : i ≠ 0 := fun h ↦ by subst h; omega
    have hik : i ≠ k.succ := fun h ↦ by subst h; omega
    refine coeff_eulerDerivSeries_genSeries_of_exists_zero ?_
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    have hj0 : j ≠ 0 := fun hj ↦ by
      subst hj; exact hi0 (by rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]; rfl)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj0
    refine ⟨j'.succ, ?_⟩
    change e (k.succ.succAbove j'.succ) = 0
    exact hi
  · rfl

/-- Positive-exponent coefficient formula for `mergeSeries k` applied to
`eulerDerivSeries 0 (cellGraphGenSeries g (r + 1))`. -/
theorem coeff_mergeSeries_genSeries_pos {g r : ℕ} (k : Fin (r + 1))
    {e : Fin (r + 2) →₀ ℕ} (hpos : ∀ i, 0 < e i) :
    MvPowerSeries.coeff e (mergeSeries k (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1)))) =
      (e k.succ : ℚ) * (cellGraphCount g (mergeProfile (fun i ↦ e i) k) : ℚ) /
        ∏ j : Fin (r + 1), (e j.succ : ℚ) := by
  rw [coeff_mergeSeries, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos 0, hpos k.succ⟩ h]
  set d : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (Fin.cons (e 0 + e k.succ - 2) (fun j : Fin r ↦ e (k.succ.succAbove j.succ)))
  have hd0 : d 0 = e 0 + e k.succ - 2 := rfl
  have hds : ∀ j : Fin r, d j.succ = e (k.succ.succAbove j.succ) := fun _ ↦ rfl
  by_cases hsum : 0 < e 0 + e k.succ - 2
  · have hdpos : ∀ i : Fin (r + 1), 0 < d i := fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [hd0]; exact hsum
      · rw [hds j]; exact hpos _
    rw [coeff_eulerDerivSeries_genSeries_pos hdpos]
    let σfun : Fin (r + 1) → Fin (r + 1) := Fin.cons k k.succAbove
    have hσinj : Function.Injective σfun := by
      intro a b hab
      refine Fin.cases (fun hab ↦ ?_) (fun a' hab ↦ ?_) a hab <;>
        refine Fin.cases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b hab
      · rfl
      · dsimp only [σfun] at hab; simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact absurd hab.symm (Fin.succAbove_ne k b')
      · dsimp only [σfun] at hab; simp only [Fin.cons_zero, Fin.cons_succ] at hab
        exact absurd hab (Fin.succAbove_ne k a')
      · dsimp only [σfun] at hab; simp only [Fin.cons_succ] at hab
        exact congrArg Fin.succ (k.succAbove_right_injective hab)
    let σ : Fin (r + 1) ≃ Fin (r + 1) :=
      Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσinj)
    have hcomp : mergeProfile (fun i ↦ e i) k ∘ σ = fun i ↦ d i := by
      funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · change mergeProfile (fun i ↦ e i) k k = e 0 + e k.succ - 2
        rw [mergeProfile_self]
      · change mergeProfile (fun i ↦ e i) k (k.succAbove j) = e (k.succ.succAbove j.succ)
        rw [mergeProfile_of_ne _ (Fin.succAbove_ne k j), succ_succAbove_eq]
    rw [← hcomp, cellGraphCount_comp_equiv g _ σ]
    have hprod : ∏ j : Fin (r + 1), (e j.succ : ℚ) =
        (e k.succ : ℚ) * ∏ j : Fin r, (d j.succ : ℚ) := by
      rw [Fin.prod_univ_succAbove (fun j : Fin (r + 1) ↦ (e j.succ : ℚ)) k]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hds j, succ_succAbove_eq]
    rw [hprod]
    have hk_ne : (e k.succ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos k.succ).ne'
    have hp_ne : (∏ j : Fin r, (d j.succ : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (hdpos j.succ).ne'
    field_simp [hk_ne, hp_ne]
  · have hm0 : mergeProfile (fun i ↦ e i) k k = 0 := by rw [mergeProfile_self]; omega
    rw [coeff_eulerDerivSeries_genSeries_of_exists_zero ⟨0, by rw [hd0]; omega⟩,
      cellGraphCount_of_exists_zero g ⟨k, hm0⟩, Nat.cast_zero, mul_zero, zero_div]

/-- Vanishing of the diagonal handle-splitting series when any coordinate of `e` is zero. -/
theorem coeff_X_sq_diag_genSeries_of_exists_zero {g m : ℕ} {e : Fin (m + 1) →₀ ℕ}
    (hz : ∃ i, e i = 0) :
    MvPowerSeries.coeff e (MvPowerSeries.X 0 ^ 2 *
      mapVarsSeries diagMap (eulerDerivSeries 0 (eulerDerivSeries 1
        (cellGraphGenSeries g (m + 2))))) = 0 := by
  rw [coeff_X_zero_sq_mul]
  split_ifs with h2
  · rw [coeff_mapVarsSeries_diagMap]
    refine Finset.sum_eq_zero fun ab _ ↦ ?_
    rcases hz with ⟨i, hi⟩
    have hi0 : i ≠ 0 := fun h ↦ by subst h; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    rw [coeff_eulerDerivSeries, coeff_eulerDerivSeries,
      coeff_cellGraphGenSeries_of_exists_zero ⟨j.succ.succ, ?_⟩, mul_zero, mul_zero]
    change (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) j.succ = 0
    simp [hi]
  · rfl

/-- Positive-exponent coefficient formula for the diagonal handle-splitting series. -/
theorem coeff_X_sq_diag_genSeries_pos {g m : ℕ} {e : Fin (m + 1) →₀ ℕ}
    (hpos : ∀ i, 0 < e i) :
    MvPowerSeries.coeff e (MvPowerSeries.X 0 ^ 2 *
      mapVarsSeries diagMap (eulerDerivSeries 0 (eulerDerivSeries 1
        (cellGraphGenSeries g (m + 2))))) =
      if 2 < e 0 then
        (∑ a ∈ Finset.Ico 1 (e 0 - 2),
          (cellGraphCount g (splitProfile (fun i ↦ e i) a (e 0 - 2 - a)) : ℚ)) /
            ∏ j : Fin m, (e j.succ : ℚ)
      else 0 := by
  rw [coeff_X_zero_sq_mul]
  by_cases h2 : 2 ≤ e 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, coeff_mapVarsSeries_diagMap]
    have hsub0 : (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) 0 = e 0 - 2 := by simp
    have hsubs : ∀ j : Fin m, (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) j.succ = e j.succ :=
      fun j ↦ by simp
    rw [hsub0]
    by_cases hlt : 2 < e 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Finset.sum_div]
      let φ : ℕ → ℕ × ℕ := fun a ↦ (a, e 0 - 2 - a)
      rw [← Finset.sum_subset (s₁ := (Finset.Ico 1 (e 0 - 2)).image φ) (fun ab hab ↦ ?_)
        (fun ab hab hnot ↦ ?_), Finset.sum_image (fun a _ b _ h ↦ congrArg Prod.fst h)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mem_Ico] at ha
        set d : Fin (m + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm
          (Fin.cons a (Fin.cons (e 0 - 2 - a) fun j : Fin m ↦
            (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) j.succ))
        have hd_eq : (fun i : Fin (m + 2) ↦ d i) = splitProfile (fun i ↦ e i) a (e 0 - 2 - a) := by
          funext i
          refine Fin.cases rfl (fun i' ↦ Fin.cases rfl (fun j ↦ ?_) i') i
          change (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) j.succ = e j.succ
          exact hsubs j
        have hdpos : ∀ i : Fin (m + 2), 0 < d i := fun i ↦ by
          rw [congrFun hd_eq i]
          refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ ?_) i') i
          · rw [splitProfile_zero]; omega
          · change 0 < splitProfile (fun i ↦ e i) a (e 0 - 2 - a) 1
            rw [splitProfile_one]; omega
          · rw [splitProfile_succ_succ]; exact hpos j.succ
        rw [coeff_eulerDerivSeries, coeff_eulerDerivSeries, coeff_cellGraphGenSeries,
          ite_eq_left_iff.mpr fun h ↦ absurd hdpos h, hd_eq, Fin.prod_univ_succ, Fin.prod_univ_succ]
        have hd0 : d 0 = a := by rw [congrFun hd_eq 0, splitProfile_zero]
        have hd1 : d 1 = e 0 - 2 - a := by rw [congrFun hd_eq 1, splitProfile_one]
        have hd1' : d (Fin.succ 0) = e 0 - 2 - a := hd1
        have hdp : ∏ i : Fin m, (d i.succ.succ : ℚ) = ∏ j : Fin m, (e j.succ : ℚ) :=
          Finset.prod_congr rfl fun j _ ↦ by rw [congrFun hd_eq j.succ.succ, splitProfile_succ_succ]
        rw [hd0, hd1, hd1', hdp]
        have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hb0 : ((e 0 - 2 - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [ha0, hb0]
      · rcases Finset.mem_image.mp hab with ⟨a, ha, rfl⟩
        rw [Finset.mem_Ico] at ha; rw [Finset.mem_antidiagonal]; change a + (e 0 - 2 - a) = e 0 - 2
        omega
      · rw [Finset.mem_antidiagonal] at hab
        by_cases ha : 0 < ab.1
        · by_cases hb : 0 < ab.2
          · exfalso; apply hnot
            refine Finset.mem_image.mpr ⟨ab.1, Finset.mem_Ico.mpr ⟨ha, by omega⟩, ?_⟩
            exact Prod.ext rfl (by dsimp only [φ]; omega)
          · rw [coeff_eulerDerivSeries, coeff_eulerDerivSeries]
            have h1 : (Finsupp.equivFunOnFinite.symm (Fin.cons ab.1 (Fin.cons ab.2 fun j : Fin m ↦
                (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) j.succ))) (1 : Fin (m + 2)) = 0 := by
              change ab.2 = 0; omega
            rw [h1, Nat.cast_zero, zero_mul, mul_zero]
        · rw [coeff_eulerDerivSeries]
          have h0 : (Finsupp.equivFunOnFinite.symm (Fin.cons ab.1 (Fin.cons ab.2 fun j : Fin m ↦
              (e - Finsupp.single (0 : Fin (m + 1)) (2 : ℕ)) j.succ))) (0 : Fin (m + 2)) = 0 := by
            change ab.1 = 0; omega
          rw [h0, Nat.cast_zero, zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      have he2 : e 0 - 2 = 0 := by omega
      rw [he2, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_eulerDerivSeries]
      change (0 : ℚ) * _ = 0; rw [zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd (by omega) h2]

private lemma mem_range_subsetEmbedMap_succ {m : ℕ} (I : Finset (Fin m)) (j : Fin m) :
    j.succ ∈ Set.range (subsetEmbedMap I) ↔ j ∈ I := by
  constructor
  · rintro ⟨a, ha⟩
    refine Fin.cases (fun h ↦ ?_) (fun a' h ↦ ?_) a ha
    · rw [subsetEmbedMap_zero] at h; exact absurd h (Fin.succ_ne_zero j).symm
    · rw [subsetEmbedMap_succ] at h
      have hj : j = I.orderEmbOfFin rfl a' := (Fin.succ_injective _ h).symm
      rw [hj]; exact Finset.orderEmbOfFin_mem I rfl a'
  · intro hj
    have hmem : j ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hj
    rcases hmem with ⟨a', ha'⟩
    exact ⟨a'.succ, by rw [subsetEmbedMap_succ, ha']⟩

/-- Vanishing of the disconnected-splitting product series when any coordinate of `e` is zero. -/
theorem coeff_X_sq_subsetEmbed_mul_of_exists_zero {g₁ g₂ m : ℕ} (I : Finset (Fin m))
    {e : Fin (m + 1) →₀ ℕ} (hz : ∃ i, e i = 0) :
    MvPowerSeries.coeff e (MvPowerSeries.X 0 ^ 2 *
      (mapVarsSeries (subsetEmbedMap I) (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
       mapVarsSeries (subsetEmbedMap Iᶜ)
         (eulerDerivSeries 0 (cellGraphGenSeries g₂ (Iᶜ.card + 1))))) = 0 := by
  rw [coeff_X_zero_sq_mul]
  split_ifs with h2
  · rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases hz with ⟨i, hi⟩
    have hi0 : i ≠ 0 := fun h ↦ by subst h; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    have hsum : p.1 j.succ + p.2 j.succ = 0 := by
      have h := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f j.succ) hp
      simpa [hi] using h
    have hp1 : p.1 j.succ = 0 := by omega
    have hp2 : p.2 j.succ = 0 := by omega
    by_cases hj : j ∈ I
    · rw [coeff_mapVarsSeries_injective (subsetEmbedMap_injective I)]
      split_ifs
      · have hmem : j ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem with ⟨a', ha'⟩
        rw [coeff_eulerDerivSeries_genSeries_of_exists_zero ⟨a'.succ, by
          simp [Finsupp.comapDomain_apply, subsetEmbedMap_succ, ha', hp1]⟩, zero_mul]
      · rw [zero_mul]
    · have hjc : j ∈ Iᶜ := Finset.mem_compl.mpr hj
      rw [coeff_mapVarsSeries_injective (subsetEmbedMap_injective Iᶜ)]
      split_ifs
      · have hmem : j ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hjc
        rcases hmem with ⟨a', ha'⟩
        rw [coeff_eulerDerivSeries_genSeries_of_exists_zero ⟨a'.succ, by
          simp [Finsupp.comapDomain_apply, subsetEmbedMap_succ, ha', hp2]⟩, mul_zero]
      · rw [mul_zero]
  · rfl

/-- Positive-exponent coefficient formula for the disconnected-splitting product series. -/
theorem coeff_X_sq_subsetEmbed_mul_pos {g₁ g₂ m : ℕ} (I : Finset (Fin m))
    {e : Fin (m + 1) →₀ ℕ} (hpos : ∀ i, 0 < e i) :
    MvPowerSeries.coeff e (MvPowerSeries.X 0 ^ 2 *
      (mapVarsSeries (subsetEmbedMap I) (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) *
       mapVarsSeries (subsetEmbedMap Iᶜ)
         (eulerDerivSeries 0 (cellGraphGenSeries g₂ (Iᶜ.card + 1))))) =
      if 2 < e 0 then
        (∑ a ∈ Finset.Ico 1 (e 0 - 2),
          (cellGraphCount g₁ (subProfile (fun i ↦ e i) a I) : ℚ) *
          (cellGraphCount g₂ (subProfile (fun i ↦ e i) (e 0 - 2 - a) Iᶜ) : ℚ)) /
            ∏ j : Fin m, (e j.succ : ℚ)
      else 0 := by
  rw [coeff_X_zero_sq_mul]
  let mkSub : Finset (Fin m) → ℕ → (Fin (m + 1) →₀ ℕ) := fun S a ↦
    Finsupp.equivFunOnFinite.symm (Fin.cons a fun j : Fin m ↦ if j ∈ S then e j.succ else 0)
  have hmk_zero : ∀ S a, mkSub S a 0 = a := fun _ _ ↦ rfl
  have hmk_succ : ∀ S a j, mkSub S a j.succ = if j ∈ S then e j.succ else 0 := fun _ _ _ ↦ rfl
  have hmk_out : ∀ S a i, i ∉ Set.range (subsetEmbedMap S) → mkSub S a i = 0 := fun S a i hi ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i hi
    · intro h; exact absurd ⟨0, subsetEmbedMap_zero S⟩ h
    · intro h; rw [hmk_succ, ite_eq_right_iff.mpr fun hj ↦
        absurd ((mem_range_subsetEmbedMap_succ S j).mpr hj) h]
  have hmk_val : ∀ (g : ℕ) (S : Finset (Fin m)) (a : ℕ), 0 < a →
      MvPowerSeries.coeff (mkSub S a)
        (mapVarsSeries (subsetEmbedMap S)
          (eulerDerivSeries 0 (cellGraphGenSeries g (S.card + 1)))) =
        (cellGraphCount g (subProfile (fun i ↦ e i) a S) : ℚ) /
          ∏ j ∈ S, (e j.succ : ℚ) := fun g S a ha ↦ by
    rw [coeff_mapVarsSeries_injective (subsetEmbedMap_injective S)]
    split_ifs with h
    · have hfun : (fun i : Fin (S.card + 1) ↦
          ((mkSub S a).comapDomain (subsetEmbedMap S) (subsetEmbedMap_injective S).injOn) i) =
          subProfile (fun i ↦ e i) a S := by
        funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Finsupp.comapDomain_apply, subsetEmbedMap_zero, hmk_zero, subProfile_zero]
        · simp [Finsupp.comapDomain_apply, subsetEmbedMap_succ, hmk_succ, subProfile_succ,
            Finset.orderEmbOfFin_mem S rfl j]
      have hpos' : ∀ i : Fin (S.card + 1), 0 <
          ((mkSub S a).comapDomain (subsetEmbedMap S) (subsetEmbedMap_injective S).injOn) i := by
        intro i; rw [congrFun hfun i]
        refine Fin.cases ha (fun j ↦ ?_) i
        rw [subProfile_succ]; exact hpos _
      rw [coeff_eulerDerivSeries_genSeries_pos hpos', hfun]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ S.orderEmbOfFin rfl j)
        (fun j _ ↦ Finset.orderEmbOfFin_mem S rfl j)
        (fun _ _ _ _ h ↦ (S.orderEmbOfFin rfl).injective h)
        (fun j hj ↦ ?_) (fun j _ ↦ ?_)
      · have hmem : j ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem with ⟨a', ha'⟩; exact ⟨a', Finset.mem_univ a', ha'⟩
      · simp [Finsupp.comapDomain_apply, subsetEmbedMap_succ, hmk_succ,
          Finset.orderEmbOfFin_mem S rfl j]
    · exact absurd (hmk_out S a) h
  by_cases h2 : 2 ≤ e 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, MvPowerSeries.coeff_mul]
    let φ : ℕ → (Fin (m + 1) →₀ ℕ) × (Fin (m + 1) →₀ ℕ) :=
      fun a ↦ (mkSub I a, mkSub Iᶜ (e 0 - 2 - a))
    have hφ_inj : ∀ a ∈ Finset.Ico 1 (e 0 - 2), ∀ b ∈ Finset.Ico 1 (e 0 - 2),
        φ a = φ b → a = b := fun a _ b _ hab ↦ by
      simpa [φ, hmk_zero] using congrArg (fun x ↦ x.1 0) hab
    have hsub : ∑ p ∈ Finset.antidiagonal (e - Finsupp.single 0 2),
        MvPowerSeries.coeff p.1 (mapVarsSeries (subsetEmbedMap I)
          (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1)))) *
        MvPowerSeries.coeff p.2 (mapVarsSeries (subsetEmbedMap Iᶜ)
          (eulerDerivSeries 0 (cellGraphGenSeries g₂ (Iᶜ.card + 1)))) =
        ∑ a ∈ Finset.Ico 1 (e 0 - 2),
          MvPowerSeries.coeff (mkSub I a) (mapVarsSeries (subsetEmbedMap I)
            (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1)))) *
          MvPowerSeries.coeff (mkSub Iᶜ (e 0 - 2 - a)) (mapVarsSeries (subsetEmbedMap Iᶜ)
            (eulerDerivSeries 0 (cellGraphGenSeries g₂ (Iᶜ.card + 1)))) := by
      rw [← Finset.sum_subset (s₁ := (Finset.Ico 1 (e 0 - 2)).image φ) (fun p hp ↦ ?_)
        (fun p hp hnot ↦ ?_), Finset.sum_image hφ_inj]
      · rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        rw [Finset.mem_Ico] at ha; rw [Finset.mem_antidiagonal]
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [φ, hmk_zero]; omega
        · by_cases hj : j ∈ I <;> simp [φ, hmk_succ, hj]
      · rw [Finset.mem_antidiagonal] at hp
        rw [coeff_mapVarsSeries_injective (subsetEmbedMap_injective I),
          coeff_mapVarsSeries_injective (subsetEmbedMap_injective Iᶜ)]
        split_ifs with hI hIc
        · by_cases ha : 0 < p.1 0
          · by_cases hb : 0 < p.2 0
            · exfalso; apply hnot
              have h0sum : p.1 0 + p.2 0 = e 0 - 2 := by
                have h := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f 0) hp; simpa using h
              refine Finset.mem_image.mpr ⟨p.1 0, Finset.mem_Ico.mpr ⟨ha, by omega⟩,
                Prod.ext ?_ ?_⟩
              · ext i; refine Fin.cases (by simp [φ, hmk_zero]) (fun j ↦ ?_) i
                have hjadd := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f j.succ) hp
                simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                  Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), Nat.sub_zero] at hjadd
                by_cases hj : j ∈ I
                · have hp2j : p.2 j.succ = 0 := hIc j.succ
                    (by rw [mem_range_subsetEmbedMap_succ]; simp [hj])
                  simp [φ, hmk_succ, hj]; omega
                · have hp1j : p.1 j.succ = 0 := hI j.succ
                    (by rw [mem_range_subsetEmbedMap_succ]; exact hj)
                  simp [φ, hmk_succ, hj, hp1j]
              · ext i; refine Fin.cases (by simp [φ, hmk_zero]; omega) (fun j ↦ ?_) i
                have hjadd := congrArg (fun f : Fin (m + 1) →₀ ℕ ↦ f j.succ) hp
                simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                  Finsupp.single_eq_of_ne (Fin.succ_ne_zero j), Nat.sub_zero] at hjadd
                by_cases hj : j ∈ I
                · have hp2j : p.2 j.succ = 0 := hIc j.succ
                    (by rw [mem_range_subsetEmbedMap_succ]; simp [hj])
                  simp [φ, hmk_succ, hj, hp2j]
                · have hp1j : p.1 j.succ = 0 := hI j.succ
                    (by rw [mem_range_subsetEmbedMap_succ]; exact hj)
                  simp [φ, hmk_succ, hj]; omega
            · have hp2z : MvPowerSeries.coeff
                  (p.2.comapDomain (subsetEmbedMap Iᶜ) (subsetEmbedMap_injective Iᶜ).injOn)
                  (eulerDerivSeries 0 (cellGraphGenSeries g₂ (Iᶜ.card + 1))) = 0 :=
                coeff_eulerDerivSeries_genSeries_of_exists_zero ⟨0, by
                  simp [Finsupp.comapDomain_apply, subsetEmbedMap_zero]; omega⟩
              rw [hp2z, mul_zero]
          · have hp1z : MvPowerSeries.coeff
                (p.1.comapDomain (subsetEmbedMap I) (subsetEmbedMap_injective I).injOn)
                (eulerDerivSeries 0 (cellGraphGenSeries g₁ (I.card + 1))) = 0 :=
              coeff_eulerDerivSeries_genSeries_of_exists_zero ⟨0, by
                simp [Finsupp.comapDomain_apply, subsetEmbedMap_zero]; omega⟩
            rw [hp1z, zero_mul]
        · rw [mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]
    rw [hsub]
    by_cases hlt : 2 < e 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Ico] at ha
      rw [hmk_val g₁ I a ha.1, hmk_val g₂ Iᶜ (e 0 - 2 - a) (by omega), div_mul_div_comm,
        Finset.prod_mul_prod_compl]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, Finset.Ico_eq_empty (by omega),
        Finset.sum_empty]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd (by omega) h2]

/-- Singleton-subset embedding of `eulerDerivSeries 0 (cellGraphGenSeries 0 2)` agrees with
`pairZeroSuccMap k`. -/
theorem mapVarsSeries_subsetEmbed_singleton {r : ℕ} (k : Fin (r + 1)) :
    mapVarsSeries (subsetEmbedMap ({k} : Finset (Fin (r + 1))))
      (eulerDerivSeries 0 (cellGraphGenSeries 0 (({k} : Finset (Fin (r + 1))).card + 1))) =
      mapVarsSeries (pairZeroSuccMap k) (eulerDerivSeries 0 (cellGraphGenSeries 0 2)) := by
  let e : Fin (({k} : Finset (Fin (r + 1))).card + 1) ≃ Fin 2 := finCongr (by simp)
  have h0 : e 0 = 0 := rfl
  have hcomp : pairZeroSuccMap k ∘ e = subsetEmbedMap ({k} : Finset (Fin (r + 1))) := by
    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [e, pairZeroSuccMap_zero, subsetEmbedMap_zero]
    · have hj0 : j = ⟨0, by simp⟩ := Fin.ext (by have := j.2; simp at this; omega)
      subst hj0
      have hmem := Finset.orderEmbOfFin_mem ({k} : Finset (Fin (r + 1))) rfl ⟨0, by simp⟩
      simp only [Finset.mem_singleton] at hmem
      simp only [Function.comp_apply, subsetEmbedMap_succ, hmem]
      have he1 : e (Fin.succ ⟨0, by simp⟩) = 1 := rfl
      rw [he1, pairZeroSuccMap_one]
  rw [← hcomp, ← mapVarsSeries_comp_injective (pairZeroSuccMap_injective k) e.injective,
    mapVarsSeries_eulerDerivSeries_equiv_zero e h0, mapVarsSeries_cellGraphGenSeries_equiv e]

/-- Complement-singleton-subset embedding of `eulerDerivSeries 0 (cellGraphGenSeries g (r + 1))`
agrees with `k.succ.succAbove`. -/
theorem mapVarsSeries_subsetEmbed_compl_singleton {g r : ℕ} (k : Fin (r + 1)) :
    mapVarsSeries (subsetEmbedMap ({k}ᶜ : Finset (Fin (r + 1))))
      (eulerDerivSeries 0 (cellGraphGenSeries g (({k}ᶜ : Finset (Fin (r + 1))).card + 1))) =
      mapVarsSeries k.succ.succAbove (eulerDerivSeries 0 (cellGraphGenSeries g (r + 1))) := by
  have hcard : ({k}ᶜ : Finset (Fin (r + 1))).card = r := by simp [Finset.card_compl]
  let e : Fin (({k}ᶜ : Finset (Fin (r + 1))).card + 1) ≃ Fin (r + 1) :=
    finCongr (by rw [hcard])
  have h0 : e 0 = 0 := rfl
  have hord : ∀ j : Fin r,
      ({k}ᶜ : Finset (Fin (r + 1))).orderEmbOfFin hcard j = k.succAbove j := by
    have huniq := Finset.orderEmbOfFin_unique (s := ({k}ᶜ : Finset (Fin (r + 1)))) hcard
      (f := k.succAbove) (fun j ↦ by simp [Fin.succAbove_ne]) (Fin.strictMono_succAbove k)
    exact fun j ↦ (congrFun huniq j).symm
  have hcomp : k.succ.succAbove ∘ e = subsetEmbedMap ({k}ᶜ : Finset (Fin (r + 1))) := by
    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Function.comp_apply, h0, subsetEmbedMap_zero]
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)]; rfl
    · simp only [Function.comp_apply, subsetEmbedMap_succ]
      let j' : Fin r := finCongr hcard j
      have hej : e j.succ = j'.succ := rfl
      rw [hej, succ_succAbove_eq]
      congr 1
      have h1 := hord j'
      rw [← h1]
      exact (Finset.orderEmbOfFin_unique (s := ({k}ᶜ : Finset (Fin (r + 1)))) rfl
        (f := fun x ↦ ({k}ᶜ : Finset (Fin (r + 1))).orderEmbOfFin hcard (finCongr hcard x))
        (fun x ↦ Finset.orderEmbOfFin_mem _ hcard _)
        (fun a b hab ↦ (Finset.orderEmbOfFin _ hcard).strictMono hab) |> fun h ↦ congrFun h j)
  rw [← hcomp, ← mapVarsSeries_comp_injective k.succ.succAbove_right_injective e.injective,
    mapVarsSeries_eulerDerivSeries_equiv_zero e h0, mapVarsSeries_cellGraphGenSeries_equiv e]

end PaperLib.CellGraph
