module

public import PaperLib.LinearAlgebra.TensorProduct.RealTensor

import PaperLib.Geometry.Convex.Polar
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Tensor Spectral Norm, Nuclear Norm, Nuclear Rank, and Dual-Norm Duality

Canonical unit rank-one atom set, tensor spectral norm, unit-factor rank-one decompositions,
tensor nuclear norm, Friedland–Lim nuclear decomposition attainment, nuclear rank, and dual-norm
duality on `PaperLib.RealTensor d n := EuclideanSpace ℝ ((j : Fin d) → Fin (n j))` for all tensor
orders `d : ℕ` and mode dimensions `n : Fin d → ℕ`:

- **Unit rank-one atom set (`PaperLib.RealTensor.unitOuterProdSet`)**: compactness, negation
  symmetry for `0 < d`, unit Euclidean norm, nonemptiness iff `∀ j, 0 < n j`, subsingleton
  degeneracy when `∃ j, n j = 0`, and connectedness when `∀ j, 0 < n j` and `2 ≤ ∏ j, n j`
  (`PaperLib.RealTensor.isPreconnected_unitOuterProdSet`,
  `PaperLib.RealTensor.isConnected_unitOuterProdSet`).
- **Tensor spectral norm (`PaperLib.RealTensor.spectralNorm`)**: variational supremum over unit
  rank-one tuples, attainment (`PaperLib.RealTensor.isGreatest_abs_eval_spectralNorm`,
  `PaperLib.RealTensor.isGreatest_eval_spectralNorm`), norm laws for all `(d, n)`, Frobenius
  bounds, continuity, and compact sublevel sets
  (`PaperLib.RealTensor.isCompact_setOf_spectralNorm_le`).
- **Tensor nuclear norm and nuclear rank (`PaperLib.RealTensor.IsUnitRankOneDecomp`,
  `PaperLib.RealTensor.nuclearNorm`, `PaperLib.RealTensor.IsNuclearDecomp`,
  `PaperLib.RealTensor.nuclearRank`)**:
  unit-factor decompositions for all `(d, n)`, norm laws, exact rank-one formula
  `PaperLib.RealTensor.nuclearNorm_outerProd`, continuity, Friedland–Lim convex-hull
  characterization and attainment (`PaperLib.RealTensor.inv_nuclearNorm_smul_mem_convexHull`,
  `PaperLib.RealTensor.exists_isNuclearDecomp`, `PaperLib.RealTensor.isLeast_nuclearNorm`), and
  minimal nuclear rank (`PaperLib.RealTensor.exists_isNuclearDecomp_nuclearRank`,
  `PaperLib.RealTensor.nuclearRank_pos_iff`).
- **Dual-norm duality and concrete witness**: duality bound
  `PaperLib.RealTensor.abs_inner_le_nuclearNorm_mul_spectralNorm`, bidirectional dual attainment
  (`PaperLib.RealTensor.isGreatest_inner_spectralUnitBall_nuclearNorm`,
  `PaperLib.RealTensor.isGreatest_inner_nuclearUnitBall_spectralNorm`), and the `2 × 2 × 2` witness
  `PaperLib.RealTensor.diagOrderThreeWitness` (`e₀ ⊗ e₀ ⊗ e₀ + e₁ ⊗ e₁ ⊗ e₁`) having
  `spectralNorm = 1`, `nuclearNorm = 2`, and `nuclearRank = 2`.

## Main declarations

- `PaperLib.RealTensor.unitOuterProdSet`, `PaperLib.RealTensor.isCompact_unitOuterProdSet`,
  `PaperLib.RealTensor.neg_mem_unitOuterProdSet`,
  `PaperLib.RealTensor.unitOuterProdSet_nonempty_iff`,
  `PaperLib.RealTensor.subsingleton_of_not_forall_pos`,
  `PaperLib.RealTensor.isPreconnected_unitOuterProdSet`,
  `PaperLib.RealTensor.isConnected_unitOuterProdSet`.
- `PaperLib.RealTensor.spectralNorm`, `PaperLib.RealTensor.spectralNorm_eq_sSup_eval`,
  `PaperLib.RealTensor.isGreatest_abs_eval_spectralNorm`,
  `PaperLib.RealTensor.isGreatest_eval_spectralNorm`,
  `PaperLib.RealTensor.spectralNorm_le_norm`,
  `PaperLib.RealTensor.norm_le_sqrt_prod_mul_spectralNorm`,
  `PaperLib.RealTensor.continuous_spectralNorm`,
  `PaperLib.RealTensor.isCompact_setOf_spectralNorm_le`.
- `PaperLib.RealTensor.IsUnitRankOneDecomp`, `PaperLib.RealTensor.nuclearNorm`,
  `PaperLib.RealTensor.IsNuclearDecomp`, `PaperLib.RealTensor.nuclearRank`,
  `PaperLib.RealTensor.exists_isUnitRankOneDecomp`, `PaperLib.RealTensor.norm_le_nuclearNorm`,
  `PaperLib.RealTensor.nuclearNorm_outerProd`, `PaperLib.RealTensor.continuous_nuclearNorm`,
  `PaperLib.RealTensor.inv_nuclearNorm_smul_mem_convexHull`,
  `PaperLib.RealTensor.exists_isNuclearDecomp`, `PaperLib.RealTensor.isLeast_nuclearNorm`,
  `PaperLib.RealTensor.exists_isNuclearDecomp_nuclearRank`.
- `PaperLib.RealTensor.abs_inner_le_nuclearNorm_mul_spectralNorm`,
  `PaperLib.RealTensor.isGreatest_inner_spectralUnitBall_nuclearNorm`,
  `PaperLib.RealTensor.nuclearNorm_eq_sSup_inner_spectralNorm_le_one`,
  `PaperLib.RealTensor.isGreatest_inner_nuclearUnitBall_spectralNorm`,
  `PaperLib.RealTensor.spectralNorm_eq_sSup_inner_nuclearNorm_le_one`,
  `PaperLib.RealTensor.diagOrderThreeWitness`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.RealTensor

section SharedHelpers

private theorem outerProd_eq_zero_of_not_forall_ne_zero {d : ℕ} {n : Fin d → ℕ}
    {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (h : ¬ ∀ j : Fin d, x j ≠ 0) :
    outerProd x = 0 ∧ ∏ j : Fin d, ‖x j‖ = 0 := by
  push Not at h
  rcases h with ⟨j₀, hj₀⟩
  refine ⟨?_, Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])⟩
  ext I
  rw [outerProd_apply, PiLp.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private theorem outerProd_eq_prod_norm_smul {d : ℕ} {n : Fin d → ℕ}
    {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (hx : ∀ j : Fin d, x j ≠ 0) :
    ∃ u : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
      (∀ j, ‖u j‖ = 1) ∧ outerProd x = (∏ j : Fin d, ‖x j‖) • outerProd u := by
  let u : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)) := fun j ↦ ‖x j‖⁻¹ • x j
  refine ⟨u, fun j ↦ ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx j))]
  · ext I
    simp only [outerProd_apply, PiLp.smul_apply, smul_eq_mul, u]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hx j)), one_mul]

private theorem outerProd_single_eq_single {d : ℕ} {n : Fin d → ℕ}
    (I : (j : Fin d) → Fin (n j)) :
    outerProd (fun j ↦ EuclideanSpace.single (I j) (1 : ℝ)) = EuclideanSpace.single I (1 : ℝ) := by
  ext J
  rw [outerProd_apply, PiLp.single_apply]
  by_cases hIJ : I = J
  · subst hIJ; simp
  · rcases Function.ne_iff.mp hIJ with ⟨j, hj⟩
    simp only [Ne.symm hIJ, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj])

private theorem eq_smul_outerProd_orderZero {n : Fin 0 → ℕ} (T : RealTensor 0 n) :
    let u : (j : Fin 0) → EuclideanSpace ℝ (Fin (n j)) := fun j ↦ j.elim0
    T = T (fun j ↦ j.elim0) • outerProd u ∧ (∀ j, ‖u j‖ = 1) := by
  refine ⟨?_, fun j ↦ j.elim0⟩
  ext I
  have hI : I = fun j ↦ j.elim0 := funext fun j ↦ j.elim0
  subst hI
  simp [outerProd_apply]

end SharedHelpers

section UnitAtoms
variable {d : ℕ} {n : Fin d → ℕ}

/-- The set of unit rank-1 outer products `outerProd x` with `∀ j, ‖x j‖ = 1` in
`PaperLib.RealTensor d n`. -/
@[expose] def unitOuterProdSet (d : ℕ) (n : Fin d → ℕ) : Set (RealTensor d n) :=
  {A | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)), (∀ j, ‖x j‖ = 1) ∧ A = outerProd x}

/-- Definitional expansion of `PaperLib.RealTensor.unitOuterProdSet`. -/
theorem unitOuterProdSet_def (d : ℕ) (n : Fin d → ℕ) :
    unitOuterProdSet d n =
      {A | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
        (∀ j, ‖x j‖ = 1) ∧ A = outerProd x} :=
  rfl

/-- Membership criterion for `PaperLib.RealTensor.unitOuterProdSet`. -/
@[grind =]
theorem mem_unitOuterProdSet {A : RealTensor d n} :
    A ∈ unitOuterProdSet d n ↔
      ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)), (∀ j, ‖x j‖ = 1) ∧ A = outerProd x :=
  Iff.rfl

private theorem unitOuterProdSet_eq_image_pi_sphere :
    unitOuterProdSet d n =
      outerProd '' Set.pi Set.univ fun j : Fin d ↦
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n j))) 1 := by
  ext A
  simp only [mem_unitOuterProdSet, Set.mem_image, Set.mem_pi, Set.mem_univ,
    Metric.mem_sphere, dist_zero_right, forall_true_left]
  exact ⟨fun ⟨x, hx, hA⟩ ↦ ⟨x, hx, hA.symm⟩, fun ⟨x, hx, hA⟩ ↦ ⟨x, hx, hA.symm⟩⟩

/-- The unit rank-1 atom set `unitOuterProdSet d n` is compact for every `(d, n)`. -/
theorem isCompact_unitOuterProdSet : IsCompact (unitOuterProdSet d n) := by
  rw [unitOuterProdSet_eq_image_pi_sphere]
  exact (isCompact_univ_pi fun j ↦ isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n j))) 1).image
    continuous_outerProd

/-- For positive tensor order `0 < d`, `unitOuterProdSet d n` is closed under negation. -/
theorem neg_mem_unitOuterProdSet (hd : 0 < d) {A : RealTensor d n}
    (hA : A ∈ unitOuterProdSet d n) : -A ∈ unitOuterProdSet d n := by
  rcases hA with ⟨x, hx, rfl⟩
  let j₀ : Fin d := ⟨0, hd⟩
  refine ⟨Function.update x j₀ (-x j₀), fun j ↦ ?_, ?_⟩
  · by_cases hj : j = j₀
    · subst hj; simp [hx]
    · simp [hj, hx]
  · have hupd := outerProd_update_smul x j₀ (-1 : ℝ) (x j₀)
    simpa [Function.update_eq_self] using hupd.symm

/-- Every element of `unitOuterProdSet d n` has Euclidean norm `1`. -/
theorem norm_eq_one_of_mem_unitOuterProdSet {A : RealTensor d n}
    (hA : A ∈ unitOuterProdSet d n) : ‖A‖ = 1 := by
  rcases hA with ⟨_, hx, rfl⟩
  exact norm_outerProd_eq_one hx

/-- The unit rank-1 atom set `unitOuterProdSet d n` is nonempty if and only if every mode
dimension `n j` is positive. -/
theorem unitOuterProdSet_nonempty_iff :
    (unitOuterProdSet d n).Nonempty ↔ ∀ j : Fin d, 0 < n j := by
  constructor
  · rintro ⟨_, x, hx, rfl⟩ j
    by_contra hj
    have _hj0 : n j = 0 := Nat.eq_zero_of_not_pos hj
    have hzero : x j = 0 := by
      ext i
      exact False.elim (Nat.not_lt_zero i.1 (by omega))
    have h1 := hx j
    rw [hzero, norm_zero] at h1
    norm_num at h1
  · intro hn
    exact ⟨outerProd fun j ↦ EuclideanSpace.single ⟨0, hn j⟩ (1 : ℝ),
      fun j ↦ EuclideanSpace.single ⟨0, hn j⟩ (1 : ℝ), fun j ↦ by simp [PiLp.norm_single], rfl⟩

/-- If some mode dimension `n j` vanishes, then `RealTensor d n` is a subsingleton. -/
theorem subsingleton_of_not_forall_pos (h : ¬ ∀ j : Fin d, 0 < n j) :
    Subsingleton (RealTensor d n) := by
  push Not at h
  rcases h with ⟨j₀, hj₀⟩
  have _hj_zero : n j₀ = 0 := Nat.le_zero.mp hj₀
  refine subsingleton_iff.mpr fun A B ↦ ?_
  ext I
  exact False.elim (Nat.not_lt_zero (I j₀).1 (by have hlt := (I j₀).isLt; omega))

private theorem fin_one_vec_eq_smul {m : ℕ} (hm : m = 1) (v : EuclideanSpace ℝ (Fin m)) :
    v = (v ⟨0, by omega⟩) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  ext i
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hi
  simp

/-- When every mode has positive dimension and total dimension `∏ j, n j ≥ 2`,
`unitOuterProdSet d n` is preconnected. -/
theorem isPreconnected_unitOuterProdSet (hn : ∀ j : Fin d, 0 < n j)
    (hprod : 2 ≤ ∏ j : Fin d, n j) : IsPreconnected (unitOuterProdSet d n) := by
  classical
  have hex : ∃ j₀ : Fin d, 2 ≤ n j₀ := by
    by_contra hle
    push Not at hle
    have hle1 : ∏ j : Fin d, n j ≤ 1 :=
      (Finset.prod_le_prod fun j _ ↦ Nat.lt_succ_iff.mp (hle j)).trans (by simp)
    omega
  rcases hex with ⟨j₀, hj₀⟩
  let S : (j : Fin d) → Set (EuclideanSpace ℝ (Fin (n j))) := fun j ↦
    if n j = 1 then {EuclideanSpace.single ⟨0, hn j⟩ (1 : ℝ)}
    else Metric.sphere (0 : EuclideanSpace ℝ (Fin (n j))) 1
  have himg : unitOuterProdSet d n = outerProd '' Set.pi Set.univ S := by
    ext A
    constructor
    · rintro ⟨x, hx, rfl⟩
      let s : Fin d → ℝ := fun j ↦ if n j = 1 then x j ⟨0, hn j⟩ else 1
      have hs_sq (j : Fin d) : s j ^ 2 = 1 := by
        by_cases hj1 : n j = 1
        · have hnorm := congrArg (fun u : EuclideanSpace ℝ (Fin (n j)) ↦ ‖u‖ ^ 2)
            (fin_one_vec_eq_smul hj1 (x j))
          rw [hx j, one_pow, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one,
            sq_abs] at hnorm
          simpa [s, hj1] using hnorm.symm
        · simp [s, hj1]
      let c : ℝ := ∏ j : Fin d, s j
      have hc_abs : |c| = 1 := by
        have hcsq : c ^ 2 = 1 := by
          dsimp [c]; rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ ↦ hs_sq j
        exact (sq_eq_one_iff.mp hcsq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      let x' : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)) := fun j ↦
        if n j = 1 then EuclideanSpace.single ⟨0, hn j⟩ (1 : ℝ)
        else if hjj : j = j₀ then hjj ▸ (c • x j₀) else x j
      refine ⟨x', fun j _ ↦ ?_, ?_⟩
      · by_cases hj1 : n j = 1
        · simp [S, x', hj1]
        · by_cases hjj₀ : j = j₀
          · subst hjj₀
            have hS : S j = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n j))) 1 := by simp [S, hj1]
            have hx' : x' j = c • x j := by simp [x', hj1]
            rw [hS, hx', Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, hc_abs,
              hx j, one_mul]
          · have hS : S j = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n j))) 1 := by simp [S, hj1]
            have hx' : x' j = x j := by simp [x', hj1, hjj₀]
            rw [hS, hx', Metric.mem_sphere, dist_zero_right, hx j]
      · have hj₀_ne1 : n j₀ ≠ 1 := by omega
        have hc_erase : c = ∏ j ∈ Finset.univ.erase j₀, s j := by
          dsimp [c]
          rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j₀)]
          simp [s, hj₀_ne1]
        have hmul_eq (j : Fin d) (hj : j ≠ j₀) : s j • x' j = x j := by
          by_cases hj1 : n j = 1
          · simpa [s, x', hj1] using (fin_one_vec_eq_smul hj1 (x j)).symm
          · simp [s, x', hj1, hj]
        ext I
        simp only [outerProd_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          show x' j₀ = c • x j₀ by simp [x', hj₀_ne1], PiLp.smul_apply, smul_eq_mul, hc_erase]
        calc (∏ j ∈ Finset.univ.erase j₀, s j) * x j₀ (I j₀) *
                ∏ j ∈ Finset.univ.erase j₀, x' j (I j)
            = x j₀ (I j₀) *
                ((∏ j ∈ Finset.univ.erase j₀, s j) * ∏ j ∈ Finset.univ.erase j₀, x' j (I j)) := by
              ring
          _ = x j₀ (I j₀) * ∏ j ∈ Finset.univ.erase j₀, (s j * x' j (I j)) := by
              rw [← Finset.prod_mul_distrib]
          _ = x j₀ (I j₀) * ∏ j ∈ Finset.univ.erase j₀, x j (I j) := by
              congr 1
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              simpa [PiLp.smul_apply, smul_eq_mul] using
                congrArg (fun u ↦ u (I j)) (hmul_eq j (Finset.ne_of_mem_erase hj))
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, fun j ↦ ?_, rfl⟩
      have hxj := hx j (Set.mem_univ j)
      dsimp only [S] at hxj
      by_cases hj1 : n j = 1
      · simp only [hj1, ↓reduceIte, Set.mem_singleton_iff] at hxj
        rw [hxj]; simp [PiLp.norm_single]
      · simp only [hj1, ↓reduceIte, Metric.mem_sphere, dist_zero_right] at hxj; exact hxj
  rw [himg]
  refine (isPreconnected_univ_pi fun j ↦ ?_).image outerProd continuous_outerProd.continuousOn
  dsimp only [S]
  by_cases hj1 : n j = 1
  · simp only [hj1, ↓reduceIte]; exact isPreconnected_singleton
  · simp only [hj1, ↓reduceIte]
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n j))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      have h2 : 2 ≤ n j := Nat.lt_of_le_of_ne (hn j) (Ne.symm hj1)
      exact_mod_cast (by omega : 1 < n j)
    exact (isConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin (n j))) zero_le_one).isPreconnected

/-- When every mode has positive dimension and total dimension `∏ j, n j ≥ 2`,
`unitOuterProdSet d n` is connected. -/
theorem isConnected_unitOuterProdSet (hn : ∀ j : Fin d, 0 < n j)
    (hprod : 2 ≤ ∏ j : Fin d, n j) : IsConnected (unitOuterProdSet d n) :=
  ⟨unitOuterProdSet_nonempty_iff.mpr hn, isPreconnected_unitOuterProdSet hn hprod⟩

end UnitAtoms

section SpectralNorm
variable {d : ℕ} {n : Fin d → ℕ}

/-- The tensor spectral norm `sup {|eval Z x| | ∀ j, ‖x j‖ = 1}` of `Z : RealTensor d n`. -/
@[expose] noncomputable def spectralNorm (Z : RealTensor d n) : ℝ :=
  sSup {t : ℝ | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
    (∀ j, ‖x j‖ = 1) ∧ t = |eval Z x|}

/-- Definitional expansion of `PaperLib.RealTensor.spectralNorm`. -/
theorem spectralNorm_def (Z : RealTensor d n) :
    spectralNorm Z =
      sSup {t : ℝ | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
        (∀ j, ‖x j‖ = 1) ∧ t = |eval Z x|} :=
  rfl

private theorem abs_eval_image_eq (Z : RealTensor d n) :
    {t : ℝ | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
        (∀ j, ‖x j‖ = 1) ∧ t = |eval Z x|} =
      (fun A : RealTensor d n ↦ |⟪Z, A⟫_ℝ|) '' unitOuterProdSet d n := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_unitOuterProdSet]
  exact ⟨fun ⟨x, hx, ht⟩ ↦ ⟨outerProd x, ⟨x, hx, rfl⟩, by rw [← eval_def, ht]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, ht⟩ ↦ ⟨x, hx, by rw [← ht, eval_def]⟩⟩

private theorem eval_image_eq (Z : RealTensor d n) :
    {t : ℝ | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
        (∀ j, ‖x j‖ = 1) ∧ t = eval Z x} =
      (fun A : RealTensor d n ↦ ⟪Z, A⟫_ℝ) '' unitOuterProdSet d n := by
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_image, mem_unitOuterProdSet]
  exact ⟨fun ⟨x, hx, ht⟩ ↦ ⟨outerProd x, ⟨x, hx, rfl⟩, by rw [← eval_def, ht]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, ht⟩ ↦ ⟨x, hx, by rw [← ht, eval_def]⟩⟩

private theorem bddAbove_abs_eval_image (Z : RealTensor d n) :
    BddAbove
      {t : ℝ | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
        (∀ j, ‖x j‖ = 1) ∧ t = |eval Z x|} := by
  rw [abs_eval_image_eq]
  exact (isCompact_unitOuterProdSet.image (by fun_prop)).bddAbove

/-- When every mode has positive dimension, `spectralNorm Z` is the greatest value of
`|eval Z x|` over unit-norm tuples `x`. -/
theorem isGreatest_abs_eval_spectralNorm (hn : ∀ j : Fin d, 0 < n j) (Z : RealTensor d n) :
    IsGreatest
      {t : ℝ | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
        (∀ j, ‖x j‖ = 1) ∧ t = |eval Z x|}
      (spectralNorm Z) := by
  have hne : (unitOuterProdSet d n).Nonempty := unitOuterProdSet_nonempty_iff.mpr hn
  have hcpt : IsCompact ((fun A : RealTensor d n ↦ |⟪Z, A⟫_ℝ|) '' unitOuterProdSet d n) :=
    isCompact_unitOuterProdSet.image (by fun_prop)
  have hmem := hcpt.sSup_mem (hne.image _)
  rw [← abs_eval_image_eq, ← spectralNorm_def] at hmem
  exact ⟨hmem, fun _ ht ↦ le_csSup (bddAbove_abs_eval_image Z) ht⟩

/-- For positive tensor order `0 < d`, `spectralNorm Z` equals the supremum of signed evaluations
`eval Z x` over unit-norm tuples `x`. -/
theorem spectralNorm_eq_sSup_eval (hd : 0 < d) (Z : RealTensor d n) :
    spectralNorm Z =
      sSup {t : ℝ | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
        (∀ j, ‖x j‖ = 1) ∧ t = eval Z x} := by
  by_cases hn : ∀ j : Fin d, 0 < n j
  · have hsub :
        (fun A : RealTensor d n ↦ |⟪Z, A⟫_ℝ|) '' unitOuterProdSet d n ⊆
          (fun A : RealTensor d n ↦ ⟪Z, A⟫_ℝ) '' unitOuterProdSet d n := by
      rintro _ ⟨A, hA, rfl⟩
      rcases le_or_gt 0 ⟪Z, A⟫_ℝ with h0 | h0
      · exact ⟨A, hA, by dsimp only; rw [abs_of_nonneg h0]⟩
      · exact ⟨-A, neg_mem_unitOuterProdSet hd hA,
          by dsimp only; rw [abs_of_neg h0, inner_neg_right]⟩
    have hbdd : BddAbove ((fun A : RealTensor d n ↦ ⟪Z, A⟫_ℝ) '' unitOuterProdSet d n) :=
      (isCompact_unitOuterProdSet.image (by fun_prop)).bddAbove
    have hne : ((fun A : RealTensor d n ↦ |⟪Z, A⟫_ℝ|) '' unitOuterProdSet d n).Nonempty :=
      (unitOuterProdSet_nonempty_iff.mpr hn).image _
    rw [spectralNorm_def, abs_eval_image_eq, eval_image_eq]
    refine le_antisymm (csSup_le_csSup hbdd hne hsub)
      (csSup_le ((unitOuterProdSet_nonempty_iff.mpr hn).image _) ?_)
    rintro _ ⟨A, hA, rfl⟩
    exact (le_abs_self _).trans
      (le_csSup (isCompact_unitOuterProdSet.image (by fun_prop)).bddAbove ⟨A, hA, rfl⟩)
  · have hemp : unitOuterProdSet d n = ∅ := Set.not_nonempty_iff_eq_empty.mp (by
      rwa [unitOuterProdSet_nonempty_iff])
    rw [spectralNorm_def, abs_eval_image_eq, eval_image_eq, hemp, Set.image_empty, Set.image_empty]

/-- For `0 < d` and positive mode dimensions, `spectralNorm Z` is the greatest value of `eval Z x`
over unit-norm tuples `x`. -/
theorem isGreatest_eval_spectralNorm (hd : 0 < d) (hn : ∀ j : Fin d, 0 < n j)
    (Z : RealTensor d n) :
    IsGreatest
      {t : ℝ | ∃ x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
        (∀ j, ‖x j‖ = 1) ∧ t = eval Z x}
      (spectralNorm Z) := by
  obtain ⟨⟨x, hx, heq⟩, hupp⟩ := isGreatest_abs_eval_spectralNorm hn Z
  have hmem :
      spectralNorm Z ∈
        {t : ℝ | ∃ y : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)),
          (∀ j, ‖y j‖ = 1) ∧ t = eval Z y} := by
    rw [eval_image_eq]
    rcases le_or_gt 0 (eval Z x) with h0 | h0
    · exact ⟨outerProd x, ⟨x, hx, rfl⟩, by dsimp only; rw [← eval_def, heq, abs_of_nonneg h0]⟩
    · refine ⟨-outerProd x, neg_mem_unitOuterProdSet hd ⟨x, hx, rfl⟩, ?_⟩
      dsimp only; rw [inner_neg_right, ← eval_def, heq, abs_of_neg h0]
  exact ⟨hmem, fun _ ⟨y, hy, ht⟩ ↦ ht ▸ (le_abs_self _).trans (hupp ⟨y, hy, rfl⟩)⟩

/-- `PaperLib.RealTensor.spectralNorm` is nonnegative. -/
theorem spectralNorm_nonneg (Z : RealTensor d n) : 0 ≤ spectralNorm Z := by
  by_cases hn : ∀ j : Fin d, 0 < n j
  · obtain ⟨⟨x, _, hmem⟩, _⟩ := isGreatest_abs_eval_spectralNorm hn Z
    rw [hmem]; exact abs_nonneg _
  · have hemp : unitOuterProdSet d n = ∅ := Set.not_nonempty_iff_eq_empty.mp (by
      rwa [unitOuterProdSet_nonempty_iff])
    rw [spectralNorm_def, abs_eval_image_eq, hemp, Set.image_empty, Real.sSup_empty]

/-- The spectral norm of the zero tensor is zero. -/
@[simp]
theorem spectralNorm_zero : spectralNorm (0 : RealTensor d n) = 0 := by
  by_cases hn : ∀ j : Fin d, 0 < n j
  · obtain ⟨⟨x, _, hmem⟩, _⟩ := isGreatest_abs_eval_spectralNorm hn (0 : RealTensor d n)
    simp [hmem]
  · have hemp : unitOuterProdSet d n = ∅ := Set.not_nonempty_iff_eq_empty.mp (by
      rwa [unitOuterProdSet_nonempty_iff])
    rw [spectralNorm_def, abs_eval_image_eq, hemp, Set.image_empty, Real.sSup_empty]

/-- General multilinear evaluation bound `|eval Z x| ≤ spectralNorm Z * ∏ j, ‖x j‖`. -/
theorem abs_eval_le_spectralNorm_mul_prod_norm (Z : RealTensor d n)
    (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    |eval Z x| ≤ spectralNorm Z * ∏ j : Fin d, ‖x j‖ := by
  by_cases hx : ∀ j : Fin d, x j ≠ 0
  · obtain ⟨u, hu, houter⟩ := outerProd_eq_prod_norm_smul hx
    have heval : eval Z x = (∏ j : Fin d, ‖x j‖) * eval Z u := by
      rw [eval_def, houter, inner_smul_right, ← eval_def]
    have hle : |eval Z u| ≤ spectralNorm Z := le_csSup (bddAbove_abs_eval_image Z) ⟨u, hu, rfl⟩
    rw [heval, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  · obtain ⟨hzero, hprod⟩ := outerProd_eq_zero_of_not_forall_ne_zero hx
    rw [eval_def, hzero, inner_zero_right, abs_zero, hprod, mul_zero]

/-- On tuples of unit vectors, `|eval Z x| ≤ spectralNorm Z`. -/
theorem abs_eval_le_spectralNorm (Z : RealTensor d n)
    {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (hx : ∀ j, ‖x j‖ = 1) :
    |eval Z x| ≤ spectralNorm Z := by
  simpa [Finset.prod_eq_one fun j _ ↦ hx j] using abs_eval_le_spectralNorm_mul_prod_norm Z x

/-- The spectral norm never exceeds the Euclidean (Frobenius) norm. -/
theorem spectralNorm_le_norm (Z : RealTensor d n) : spectralNorm Z ≤ ‖Z‖ := by
  by_cases hn : ∀ j : Fin d, 0 < n j
  · obtain ⟨⟨x, hx, hmem⟩, _⟩ := isGreatest_abs_eval_spectralNorm hn Z
    rw [hmem]; exact abs_eval_le_norm Z hx
  · have : Subsingleton (RealTensor d n) := subsingleton_of_not_forall_pos hn
    rw [Subsingleton.elim Z 0, spectralNorm_zero, norm_zero]

/-- Coordinatewise Euclidean–spectral comparison:
`‖Z‖ ≤ √(∏ j, n j) * spectralNorm Z`. -/
theorem norm_le_sqrt_prod_mul_spectralNorm (Z : RealTensor d n) :
    ‖Z‖ ≤ Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) * spectralNorm Z := by
  by_cases hn : ∀ j : Fin d, 0 < n j
  · have hcoord (I : (j : Fin d) → Fin (n j)) : |Z I| ≤ spectralNorm Z := by
      let u : (j : Fin d) → EuclideanSpace ℝ (Fin (n j)) :=
        fun j ↦ EuclideanSpace.single (I j) (1 : ℝ)
      have heval : eval Z u = Z I := by
        rw [eval_def, outerProd_single_eq_single, EuclideanSpace.inner_single_right, conj_trivial,
          one_mul]
      have hle := abs_eval_le_spectralNorm Z (x := u) (fun j ↦ by simp [u, PiLp.norm_single])
      rwa [heval] at hle
    have hsq : ‖Z‖ ^ 2 ≤ ((∏ j : Fin d, n j : ℕ) : ℝ) * spectralNorm Z ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ I : (j : Fin d) → Fin (n j), ‖Z I‖ ^ 2
          ≤ ∑ _I : (j : Fin d) → Fin (n j), spectralNorm Z ^ 2 :=
            Finset.sum_le_sum fun I _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord I) 2
        _ = ((∏ j : Fin d, n j : ℕ) : ℝ) * spectralNorm Z ^ 2 := by
            have hcard : Fintype.card ((j : Fin d) → Fin (n j)) = ∏ j : Fin d, n j := by
              simp [Fintype.card_pi, Fintype.card_fin]
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have hsq' : ‖Z‖ ^ 2 ≤ (Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) * spectralNorm Z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hsq
    exact (sq_le_sq₀ (norm_nonneg Z)
      (mul_nonneg (Real.sqrt_nonneg _) (spectralNorm_nonneg Z))).mp hsq'
  · have : Subsingleton (RealTensor d n) := subsingleton_of_not_forall_pos hn
    rw [Subsingleton.elim Z 0, norm_zero, spectralNorm_zero, mul_zero]

/-- The spectral norm of `Z` vanishes if and only if `Z = 0`. -/
@[simp]
theorem spectralNorm_eq_zero_iff (Z : RealTensor d n) : spectralNorm Z = 0 ↔ Z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ spectralNorm_zero⟩
  have hnorm : ‖Z‖ ≤ 0 := by simpa [h] using norm_le_sqrt_prod_mul_spectralNorm Z
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg Z))

/-- The spectral norm of `Z` is strictly positive if and only if `Z ≠ 0`. -/
theorem spectralNorm_pos_iff (Z : RealTensor d n) : 0 < spectralNorm Z ↔ Z ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (spectralNorm_nonneg Z), ne_comm, not_iff_not,
    spectralNorm_eq_zero_iff]

/-- Negation invariance of `PaperLib.RealTensor.spectralNorm`. -/
@[simp]
theorem spectralNorm_neg (Z : RealTensor d n) : spectralNorm (-Z) = spectralNorm Z := by
  rw [spectralNorm_def, spectralNorm_def]
  congr 1; ext t; simp [eval_def, inner_neg_left, abs_neg]

/-- Positive-absolute homogeneity of `PaperLib.RealTensor.spectralNorm`. -/
@[simp]
theorem spectralNorm_smul (c : ℝ) (Z : RealTensor d n) :
    spectralNorm (c • Z) = |c| * spectralNorm Z := by
  by_cases hn : ∀ j : Fin d, 0 < n j
  · obtain ⟨⟨x, hx, hmem⟩, _⟩ := isGreatest_abs_eval_spectralNorm hn (c • Z)
    obtain ⟨⟨y, hy, hmem'⟩, _⟩ := isGreatest_abs_eval_spectralNorm hn Z
    refine le_antisymm ?_ ?_
    · rw [hmem, eval_smul_left, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_eval_le_spectralNorm Z hx) (abs_nonneg c)
    · have hle := abs_eval_le_spectralNorm (c • Z) hy
      rw [eval_smul_left, abs_mul, ← hmem'] at hle
      exact hle
  · have : Subsingleton (RealTensor d n) := subsingleton_of_not_forall_pos hn
    rw [Subsingleton.elim Z 0, smul_zero, spectralNorm_zero, mul_zero]

/-- Triangle inequality for `PaperLib.RealTensor.spectralNorm`. -/
theorem spectralNorm_add_le (Z₁ Z₂ : RealTensor d n) :
    spectralNorm (Z₁ + Z₂) ≤ spectralNorm Z₁ + spectralNorm Z₂ := by
  by_cases hn : ∀ j : Fin d, 0 < n j
  · obtain ⟨⟨x, hx, hmem⟩, _⟩ := isGreatest_abs_eval_spectralNorm hn (Z₁ + Z₂)
    rw [hmem, eval_add_left]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_eval_le_spectralNorm Z₁ hx) (abs_eval_le_spectralNorm Z₂ hx))
  · have : Subsingleton (RealTensor d n) := subsingleton_of_not_forall_pos hn
    rw [Subsingleton.elim Z₁ 0, Subsingleton.elim Z₂ 0, add_zero, spectralNorm_zero, add_zero]

/-- The spectral norm of a rank-1 outer product `outerProd x` equals `∏ j, ‖x j‖`. -/
theorem spectralNorm_outerProd (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    spectralNorm (outerProd x) = ∏ j : Fin d, ‖x j‖ := by
  by_cases hx : ∀ j : Fin d, x j ≠ 0
  · obtain ⟨u, hu, houter⟩ := outerProd_eq_prod_norm_smul hx
    have hle := abs_eval_le_spectralNorm (outerProd x) hu
    have heval_u : eval (outerProd u) u = 1 := by
      rw [eval_outerProd]
      exact Finset.prod_eq_one fun j _ ↦ by rw [real_inner_self_eq_norm_sq, hu j, one_pow]
    have heval : eval (outerProd x) u = ∏ j : Fin d, ‖x j‖ := by
      rw [houter, eval_smul_left, heval_u, mul_one]
    rw [heval, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)] at hle
    exact le_antisymm ((spectralNorm_le_norm (outerProd x)).trans_eq (norm_outerProd x)) hle
  · obtain ⟨hzero, hprod⟩ := outerProd_eq_zero_of_not_forall_ne_zero hx
    rw [hzero, spectralNorm_zero, hprod]

/-- Reverse triangle inequality for `PaperLib.RealTensor.spectralNorm`. -/
theorem abs_spectralNorm_sub_le (Z₁ Z₂ : RealTensor d n) :
    |spectralNorm Z₁ - spectralNorm Z₂| ≤ ‖Z₁ - Z₂‖ := by
  have h1 : spectralNorm Z₁ - spectralNorm Z₂ ≤ spectralNorm (Z₁ - Z₂) := by
    have := spectralNorm_add_le (Z₁ - Z₂) Z₂; rw [sub_add_cancel] at this; linarith
  have h2 : spectralNorm Z₂ - spectralNorm Z₁ ≤ spectralNorm (Z₁ - Z₂) := by
    have := spectralNorm_add_le (Z₂ - Z₁) Z₁
    rw [sub_add_cancel, ← neg_sub Z₁ Z₂, spectralNorm_neg] at this; linarith
  exact (abs_le.mpr ⟨by linarith, h1⟩).trans (spectralNorm_le_norm (Z₁ - Z₂))

/-- `PaperLib.RealTensor.spectralNorm` is `1`-Lipschitz and hence continuous. -/
@[fun_prop]
theorem continuous_spectralNorm : Continuous (spectralNorm (d := d) (n := n)) := by
  refine continuous_iff_continuousAt.mpr fun Z₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {Z} hZ ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hZ
  exact (abs_spectralNorm_sub_le Z Z₀).trans_lt hZ

/-- Spectral-norm sublevel sets `{Z | spectralNorm Z ≤ R}` are compact for every `R : ℝ`. -/
theorem isCompact_setOf_spectralNorm_le (R : ℝ) :
    IsCompact {Z : RealTensor d n | spectralNorm Z ≤ R} := by
  have hcl : IsClosed {Z : RealTensor d n | spectralNorm Z ≤ R} :=
    isClosed_le continuous_spectralNorm continuous_const
  let B : ℝ := Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) * max R 0
  have hsub :
      {Z : RealTensor d n | spectralNorm Z ≤ R} ⊆ Metric.closedBall (0 : RealTensor d n) B := by
    intro Z hZ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_sqrt_prod_mul_spectralNorm Z).trans
      (mul_le_mul_of_nonneg_left (hZ.trans (le_max_left R 0)) (Real.sqrt_nonneg _))
  exact (isCompact_closedBall (0 : RealTensor d n) B).of_isClosed_subset hcl hsub

end SpectralNorm

section NuclearNorm
variable {d : ℕ} {n : Fin d → ℕ}

/-- Predicate expressing that `(lam, x)` is a unit-factor rank-1 decomposition of `T` of length
`R`: every mode vector `x r j` is unit norm and `T = ∑ r, lam r • outerProd (x r)`. -/
@[expose] def IsUnitRankOneDecomp (T : RealTensor d n) {R : ℕ} (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) : Prop :=
  (∀ r j, ‖x r j‖ = 1) ∧ T = ∑ r : Fin R, lam r • outerProd (x r)

/-- Definitional expansion of `PaperLib.RealTensor.IsUnitRankOneDecomp`. -/
theorem isUnitRankOneDecomp_def (T : RealTensor d n) {R : ℕ} (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    IsUnitRankOneDecomp T lam x ↔
      (∀ r j, ‖x r j‖ = 1) ∧ T = ∑ r : Fin R, lam r • outerProd (x r) :=
  Iff.rfl

/-- Simplification characterization of `PaperLib.RealTensor.IsUnitRankOneDecomp`. -/
@[grind =]
theorem isUnitRankOneDecomp_iff (T : RealTensor d n) {R : ℕ} (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    IsUnitRankOneDecomp T lam x ↔
      (∀ r j, ‖x r j‖ = 1) ∧ T = ∑ r : Fin R, lam r • outerProd (x r) :=
  Iff.rfl

/-- The tensor nuclear norm `inf {∑ r, |lam r| | IsUnitRankOneDecomp T lam x}` of
`T : RealTensor d n`. -/
@[expose] noncomputable def nuclearNorm (T : RealTensor d n) : ℝ :=
  sInf {s : ℝ | ∃ (R : ℕ) (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
    IsUnitRankOneDecomp T lam x ∧ s = ∑ r : Fin R, |lam r|}

/-- Definitional expansion of `PaperLib.RealTensor.nuclearNorm`. -/
theorem nuclearNorm_def (T : RealTensor d n) :
    nuclearNorm T =
      sInf {s : ℝ | ∃ (R : ℕ) (lam : Fin R → ℝ)
        (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
        IsUnitRankOneDecomp T lam x ∧ s = ∑ r : Fin R, |lam r|} :=
  rfl

/-- Predicate expressing that `(lam, x)` is an optimal (nuclear) unit-factor rank-1
decomposition of `T`, attaining `nuclearNorm T = ∑ r, |lam r|`. -/
@[expose] def IsNuclearDecomp (T : RealTensor d n) {R : ℕ} (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) : Prop :=
  IsUnitRankOneDecomp T lam x ∧ nuclearNorm T = ∑ r : Fin R, |lam r|

/-- Definitional expansion of `PaperLib.RealTensor.IsNuclearDecomp`. -/
theorem isNuclearDecomp_def (T : RealTensor d n) {R : ℕ} (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    IsNuclearDecomp T lam x ↔
      IsUnitRankOneDecomp T lam x ∧ nuclearNorm T = ∑ r : Fin R, |lam r| :=
  Iff.rfl

/-- Simplification characterization of `PaperLib.RealTensor.IsNuclearDecomp`. -/
@[grind =]
theorem isNuclearDecomp_iff (T : RealTensor d n) {R : ℕ} (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    IsNuclearDecomp T lam x ↔
      IsUnitRankOneDecomp T lam x ∧ nuclearNorm T = ∑ r : Fin R, |lam r| :=
  Iff.rfl

/-- The tensor nuclear rank of `T`: the minimum number of rank-1 terms in a nuclear
decomposition of `T`. -/
@[expose] noncomputable def nuclearRank (T : RealTensor d n) : ℕ :=
  sInf {R : ℕ | ∃ (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
    IsNuclearDecomp T lam x}

/-- Definitional expansion of `PaperLib.RealTensor.nuclearRank`. -/
theorem nuclearRank_def (T : RealTensor d n) :
    nuclearRank T =
      sInf {R : ℕ | ∃ (lam : Fin R → ℝ)
        (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
        IsNuclearDecomp T lam x} :=
  rfl

private noncomputable def stdBasisEquiv (d : ℕ) (n : Fin d → ℕ) :
    ((j : Fin d) → Fin (n j)) ≃ Fin (∏ j : Fin d, n j) :=
  (Fintype.equivFin ((j : Fin d) → Fin (n j))).trans
    (finCongr (by simp [Fintype.card_pi, Fintype.card_fin]))

private theorem stdBasis_isUnitRankOneDecomp (T : RealTensor d n) :
    IsUnitRankOneDecomp T (fun r ↦ T ((stdBasisEquiv d n).symm r))
      (fun r j ↦ EuclideanSpace.single (((stdBasisEquiv d n).symm r) j) (1 : ℝ)) := by
  classical
  let e := stdBasisEquiv d n
  refine ⟨fun r j ↦ by simp [PiLp.norm_single], ?_⟩
  have hbasis : ∑ I : (j : Fin d) → Fin (n j), T I • EuclideanSpace.single I (1 : ℝ) = T := by
    have hrepr := (EuclideanSpace.basisFun ((j : Fin d) → Fin (n j)) ℝ).sum_repr' T
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hrepr
  symm
  calc ∑ r : Fin (∏ j : Fin d, n j),
          T (e.symm r) • outerProd (fun j ↦ EuclideanSpace.single (e.symm r j) (1 : ℝ))
      = ∑ r : Fin (∏ j : Fin d, n j), T (e.symm r) • EuclideanSpace.single (e.symm r) (1 : ℝ) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [outerProd_single_eq_single]
    _ = ∑ I : (j : Fin d) → Fin (n j), T I • EuclideanSpace.single I (1 : ℝ) :=
          Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    _ = T := hbasis

/-- Every real tensor `T : RealTensor d n` admits a unit-factor rank-1 decomposition. -/
theorem exists_isUnitRankOneDecomp (T : RealTensor d n) :
    ∃ (R : ℕ) (lam : Fin R → ℝ) (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
      IsUnitRankOneDecomp T lam x :=
  ⟨∏ j : Fin d, n j, _, _, stdBasis_isUnitRankOneDecomp T⟩

private theorem norm_le_sum_abs_of_isUnitRankOneDecomp {T : RealTensor d n} {R : ℕ}
    {lam : Fin R → ℝ} {x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))}
    (h : IsUnitRankOneDecomp T lam x) : ‖T‖ ≤ ∑ r : Fin R, |lam r| := by
  rw [h.2]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_outerProd_eq_one (h.1 r), mul_one]

private theorem decompSums_nonempty (T : RealTensor d n) :
    {s : ℝ | ∃ (R : ℕ) (lam : Fin R → ℝ)
      (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
      IsUnitRankOneDecomp T lam x ∧ s = ∑ r : Fin R, |lam r|}.Nonempty := by
  obtain ⟨R, lam, x, h⟩ := exists_isUnitRankOneDecomp T
  exact ⟨∑ r : Fin R, |lam r|, R, lam, x, h, rfl⟩

private theorem decompSums_bddBelow (T : RealTensor d n) :
    BddBelow {s : ℝ | ∃ (R : ℕ) (lam : Fin R → ℝ)
      (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
      IsUnitRankOneDecomp T lam x ∧ s = ∑ r : Fin R, |lam r|} :=
  ⟨‖T‖, fun _ ⟨_, _, _, h, hs⟩ ↦ hs ▸ norm_le_sum_abs_of_isUnitRankOneDecomp h⟩

/-- Any unit-factor rank-1 decomposition of `T` bounds `nuclearNorm T` from above by
`∑ r, |lam r|`. -/
theorem nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp {T : RealTensor d n} {R : ℕ}
    {lam : Fin R → ℝ} {x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))}
    (h : IsUnitRankOneDecomp T lam x) : nuclearNorm T ≤ ∑ r : Fin R, |lam r| := by
  rw [nuclearNorm_def]
  exact csInf_le (decompSums_bddBelow T) ⟨R, lam, x, h, rfl⟩

/-- The Euclidean (Frobenius) norm never exceeds the nuclear norm. -/
theorem norm_le_nuclearNorm (T : RealTensor d n) : ‖T‖ ≤ nuclearNorm T := by
  rw [nuclearNorm_def]
  exact le_csInf (decompSums_nonempty T) fun _ ⟨_, _, _, h, hs⟩ ↦
    hs ▸ norm_le_sum_abs_of_isUnitRankOneDecomp h

/-- `PaperLib.RealTensor.nuclearNorm` is nonnegative. -/
theorem nuclearNorm_nonneg (T : RealTensor d n) : 0 ≤ nuclearNorm T :=
  (norm_nonneg T).trans (norm_le_nuclearNorm T)

/-- The nuclear norm of the zero tensor is zero. -/
@[simp]
theorem nuclearNorm_zero : nuclearNorm (0 : RealTensor d n) = 0 := by
  refine le_antisymm ?_ (nuclearNorm_nonneg 0)
  have h0 : IsUnitRankOneDecomp (0 : RealTensor d n) (R := 0) Fin.elim0 Fin.elim0 :=
    ⟨fun r ↦ r.elim0, by simp⟩
  simpa using nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp h0

/-- The nuclear norm of `T` vanishes if and only if `T = 0`. -/
@[simp]
theorem nuclearNorm_eq_zero_iff (T : RealTensor d n) : nuclearNorm T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ nuclearNorm_zero⟩
  exact norm_eq_zero.mp (le_antisymm (h ▸ norm_le_nuclearNorm T) (norm_nonneg T))

/-- The nuclear norm of `T` is strictly positive if and only if `T ≠ 0`. -/
theorem nuclearNorm_pos_iff (T : RealTensor d n) : 0 < nuclearNorm T ↔ T ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (nuclearNorm_nonneg T), ne_comm, not_iff_not,
    nuclearNorm_eq_zero_iff]

/-- Negation invariance of `PaperLib.RealTensor.nuclearNorm`. -/
@[simp]
theorem nuclearNorm_neg (T : RealTensor d n) : nuclearNorm (-T) = nuclearNorm T := by
  have hle (A : RealTensor d n) : nuclearNorm (-A) ≤ nuclearNorm A := by
    conv_rhs => rw [nuclearNorm_def]
    refine le_csInf (decompSums_nonempty A) ?_
    rintro _ ⟨R, lam, x, h, rfl⟩
    have hneg : IsUnitRankOneDecomp (-A) (fun r ↦ -lam r) x := ⟨h.1, by
      rw [h.2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ (neg_smul (lam r) (outerProd (x r))).symm⟩
    simpa [abs_neg] using nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp hneg
  exact le_antisymm (hle T) (by simpa using hle (-T))

/-- Positive-absolute homogeneity of `PaperLib.RealTensor.nuclearNorm`. -/
@[simp]
theorem nuclearNorm_smul (c : ℝ) (T : RealTensor d n) :
    nuclearNorm (c • T) = |c| * nuclearNorm T := by
  have hle (a : ℝ) (A : RealTensor d n) : nuclearNorm (a • A) ≤ |a| * nuclearNorm A := by
    by_cases ha : a = 0
    · subst ha; simp
    · have hapos : 0 < |a| := abs_pos.mpr ha
      rw [← div_le_iff₀' hapos]
      conv_rhs => rw [nuclearNorm_def]
      refine le_csInf (decompSums_nonempty A) ?_
      rintro _ ⟨R, lam, x, h, rfl⟩
      rw [div_le_iff₀' hapos]
      have hsmul : IsUnitRankOneDecomp (a • A) (fun r ↦ a * lam r) x := ⟨h.1, by
        rw [h.2, Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ smul_smul a (lam r) (outerProd (x r))⟩
      simpa [abs_mul, Finset.mul_sum] using nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp hsmul
  by_cases hc : c = 0
  · subst hc; simp
  · refine le_antisymm (hle c T) ?_
    have hback := hle c⁻¹ (c • T)
    rw [inv_smul_smul₀ hc, abs_inv] at hback
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp hback

/-- Triangle inequality for `PaperLib.RealTensor.nuclearNorm`. -/
theorem nuclearNorm_add_le (T₁ T₂ : RealTensor d n) :
    nuclearNorm (T₁ + T₂) ≤ nuclearNorm T₁ + nuclearNorm T₂ := by
  have h1 : ∀ s₂ ∈ {s : ℝ | ∃ (R : ℕ) (lam : Fin R → ℝ)
      (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
      IsUnitRankOneDecomp T₂ lam x ∧ s = ∑ r : Fin R, |lam r|},
      nuclearNorm (T₁ + T₂) - s₂ ≤ nuclearNorm T₁ := by
    rintro _ ⟨R₂, lam₂, x₂, h₂, rfl⟩
    conv_rhs => rw [nuclearNorm_def]
    refine le_csInf (decompSums_nonempty T₁) ?_
    rintro _ ⟨R₁, lam₁, x₁, h₁, rfl⟩
    rw [sub_le_iff_le_add]
    have hadd : IsUnitRankOneDecomp (T₁ + T₂) (Fin.addCases lam₁ lam₂) (Fin.addCases x₁ x₂) := by
      refine ⟨fun r j ↦ Fin.addCases (fun i ↦ by simpa using h₁.1 i j)
        (fun i ↦ by simpa using h₂.1 i j) r, ?_⟩
      rw [h₁.2, h₂.2, Fin.sum_univ_add]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hsum :
        ∑ r : Fin (R₁ + R₂), |Fin.addCases lam₁ lam₂ r| =
          (∑ r : Fin R₁, |lam₁ r|) + ∑ r : Fin R₂, |lam₂ r| := by
      rw [Fin.sum_univ_add]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp
    simpa [hsum] using nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp hadd
  have h2 : nuclearNorm (T₁ + T₂) - nuclearNorm T₁ ≤ nuclearNorm T₂ := by
    conv_rhs => rw [nuclearNorm_def]
    exact le_csInf (decompSums_nonempty T₂) fun s₂ hs₂ ↦ by linarith [h1 s₂ hs₂]
  linarith

/-- The nuclear norm of a unit-factor rank-1 outer product `outerProd x` equals `1`. -/
theorem nuclearNorm_outerProd_of_norm_eq_one
    {x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (hx : ∀ j, ‖x j‖ = 1) :
    nuclearNorm (outerProd x) = 1 := by
  refine le_antisymm ?_ ?_
  · have hdec : IsUnitRankOneDecomp (outerProd x) (R := 1) (fun _ ↦ (1 : ℝ)) (fun _ ↦ x) :=
      ⟨fun _ ↦ hx, by simp⟩
    simpa using nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp hdec
  · simpa [norm_outerProd_eq_one hx] using norm_le_nuclearNorm (outerProd x)

/-- The nuclear norm of any rank-1 outer product `outerProd x` equals `∏ j, ‖x j‖`. -/
theorem nuclearNorm_outerProd (x : (j : Fin d) → EuclideanSpace ℝ (Fin (n j))) :
    nuclearNorm (outerProd x) = ∏ j : Fin d, ‖x j‖ := by
  by_cases hx : ∀ j : Fin d, x j ≠ 0
  · obtain ⟨u, hu, houter⟩ := outerProd_eq_prod_norm_smul hx
    rw [houter, nuclearNorm_smul, nuclearNorm_outerProd_of_norm_eq_one hu, mul_one,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
  · obtain ⟨hzero, hprod⟩ := outerProd_eq_zero_of_not_forall_ne_zero hx
    rw [hzero, nuclearNorm_zero, hprod]

/-- Coordinatewise nuclear–Euclidean upper bound:
`nuclearNorm T ≤ √(∏ j, n j) * ‖T‖`. -/
theorem nuclearNorm_le_sqrt_prod_mul_norm (T : RealTensor d n) :
    nuclearNorm T ≤ Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) * ‖T‖ := by
  let e := stdBasisEquiv d n
  have h1 : nuclearNorm T ≤ ∑ r : Fin (∏ j : Fin d, n j), |T (e.symm r)| :=
    nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp (stdBasis_isUnitRankOneDecomp T)
  have hsum_eq :
      ∑ r : Fin (∏ j : Fin d, n j), |T (e.symm r)| = ∑ I : (j : Fin d) → Fin (n j), |T I| :=
    Fintype.sum_equiv e.symm (fun r ↦ |T (e.symm r)|) (fun I ↦ |T I|) fun _ ↦ rfl
  let ones : RealTensor d n := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let absT : RealTensor d n := WithLp.toLp 2 (fun I ↦ |T I|)
  have hinner : ⟪ones, absT⟫_ℝ = ∑ I : (j : Fin d) → Fin (n j), |T I| := by
    simp [PiLp.inner_apply, ones, absT]
  have hones : ‖ones‖ = Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg ones), EuclideanSpace.norm_sq_eq]
    simp [ones, Fintype.card_pi, Fintype.card_fin]
  have habsT : ‖absT‖ = ‖T‖ := by
    rw [← Real.sqrt_sq (norm_nonneg absT), ← Real.sqrt_sq (norm_nonneg T),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [absT, Real.norm_eq_abs, sq_abs]
  have h2 : ∑ I : (j : Fin d) → Fin (n j), |T I| ≤
      Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) * ‖T‖ := by
    rw [← hinner, ← hones, ← habsT]
    exact (le_abs_self _).trans (abs_real_inner_le_norm ones absT)
  exact h1.trans (hsum_eq ▸ h2)

/-- Reverse triangle inequality for `PaperLib.RealTensor.nuclearNorm`. -/
theorem abs_nuclearNorm_sub_le (T₁ T₂ : RealTensor d n) :
    |nuclearNorm T₁ - nuclearNorm T₂| ≤ Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) * ‖T₁ - T₂‖ := by
  have h1 : nuclearNorm T₁ - nuclearNorm T₂ ≤ nuclearNorm (T₁ - T₂) := by
    have := nuclearNorm_add_le (T₁ - T₂) T₂; rw [sub_add_cancel] at this; linarith
  have h2 : nuclearNorm T₂ - nuclearNorm T₁ ≤ nuclearNorm (T₁ - T₂) := by
    have := nuclearNorm_add_le (T₂ - T₁) T₁
    rw [sub_add_cancel, ← neg_sub T₁ T₂, nuclearNorm_neg] at this; linarith
  exact (abs_le.mpr ⟨by linarith, h1⟩).trans (nuclearNorm_le_sqrt_prod_mul_norm (T₁ - T₂))

/-- `PaperLib.RealTensor.nuclearNorm` is continuous. -/
@[fun_prop]
theorem continuous_nuclearNorm : Continuous (nuclearNorm (d := d) (n := n)) := by
  refine continuous_iff_continuousAt.mpr fun T₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let C : ℝ := Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) + 1
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun {T} hT ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hT
  have hbound : Real.sqrt ((∏ j : Fin d, n j : ℕ) : ℝ) * ‖T - T₀‖ < C * (ε / C) :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hT hC)
  rw [mul_div_cancel₀ _ hC.ne'] at hbound
  exact (abs_nuclearNorm_sub_le T T₀).trans_lt hbound

private theorem nuclearNorm_le_one_of_mem_convexHull {T : RealTensor d n}
    (hT : T ∈ convexHull ℝ (unitOuterProdSet d n)) : nuclearNorm T ≤ 1 := by
  rw [mem_convexHull_iff_exists_fintype] at hT
  rcases hT with ⟨ι, _, w, A, hw₀, hw₁, hA, rfl⟩
  let e := Fintype.equivFin ι
  choose x hx hAx using fun r : Fin (Fintype.card ι) ↦ hA (e.symm r)
  have hdec : IsUnitRankOneDecomp (∑ i : ι, w i • A i) (fun r ↦ w (e.symm r)) x := by
    refine ⟨hx, ?_⟩
    symm
    calc ∑ r : Fin (Fintype.card ι), w (e.symm r) • outerProd (x r)
        = ∑ r : Fin (Fintype.card ι), w (e.symm r) • A (e.symm r) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [← hAx r]
      _ = ∑ i : ι, w i • A i := Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hsum : ∑ r : Fin (Fintype.card ι), |w (e.symm r)| = 1 := by
    calc ∑ r : Fin (Fintype.card ι), |w (e.symm r)|
        = ∑ r : Fin (Fintype.card ι), w (e.symm r) :=
          Finset.sum_congr rfl fun r _ ↦ abs_of_nonneg (hw₀ (e.symm r))
      _ = ∑ i : ι, w i := Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      _ = 1 := hw₁
  simpa [hsum] using nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp hdec

/-- For positive tensor order `0 < d` and `T ≠ 0`, the normalized tensor `(nuclearNorm T)⁻¹ • T`
belongs to the convex hull of `unitOuterProdSet d n`. -/
theorem inv_nuclearNorm_smul_mem_convexHull (hd : 0 < d) {T : RealTensor d n} (hT : T ≠ 0) :
    (nuclearNorm T)⁻¹ • T ∈ convexHull ℝ (unitOuterProdSet d n) := by
  let K : Set (RealTensor d n) := convexHull ℝ (unitOuterProdSet d n)
  have hK_cl : IsClosed K := isCompact_unitOuterProdSet.convexHull.isClosed
  have hα_pos : 0 < nuclearNorm T := (nuclearNorm_pos_iff T).mpr hT
  have hmem_of_decomp : ∀ s ∈ {s : ℝ | ∃ (R : ℕ) (lam : Fin R → ℝ)
      (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
      IsUnitRankOneDecomp T lam x ∧ s = ∑ r : Fin R, |lam r|}, s⁻¹ • T ∈ K := by
    rintro _ ⟨R, lam, x, hdec, rfl⟩
    have hs_pos : 0 < ∑ r : Fin R, |lam r| :=
      lt_of_lt_of_le hα_pos (nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp hdec)
    let j₀ : Fin d := ⟨0, hd⟩
    let y : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j)) := fun r ↦
      if 0 ≤ lam r then x r else Function.update (x r) j₀ (-x r j₀)
    have hy_unit (r : Fin R) (j : Fin d) : ‖y r j‖ = 1 := by
      by_cases h0 : 0 ≤ lam r
      · simp [y, h0, hdec.1 r j]
      · by_cases hj : j = j₀
        · subst hj; simp [y, h0, hdec.1 r j₀]
        · simp [y, h0, hj, hdec.1 r j]
    have hterm (r : Fin R) : lam r • outerProd (x r) = |lam r| • outerProd (y r) := by
      by_cases h0 : 0 ≤ lam r
      · simp [y, h0, abs_of_nonneg h0]
      · have hneg_outer : outerProd (Function.update (x r) j₀ (-x r j₀)) = -outerProd (x r) := by
          simpa [Function.update_eq_self] using outerProd_update_smul (x r) j₀ (-1 : ℝ) (x r j₀)
        simp [y, h0, hneg_outer, abs_of_neg (lt_of_not_ge h0)]
    have hT_pos : T = ∑ r : Fin R, |lam r| • outerProd (y r) := by
      rw [hdec.2]; exact Finset.sum_congr rfl fun r _ ↦ hterm r
    rw [hT_pos, Finset.smul_sum, show (∑ r : Fin R, (∑ i : Fin R, |lam i|)⁻¹ •
        (|lam r| • outerProd (y r))) =
        ∑ r : Fin R, ((∑ i : Fin R, |lam i|)⁻¹ * |lam r|) • outerProd (y r) from
      Finset.sum_congr rfl fun r _ ↦ smul_smul _ _ _]
    refine mem_convexHull_of_exists_fintype
      (fun r ↦ (∑ i : Fin R, |lam i|)⁻¹ * |lam r|) (fun r ↦ outerProd (y r))
      (fun r ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (abs_nonneg _)) ?_
      (fun r ↦ ⟨y r, hy_unit r, rfl⟩) rfl
    rw [← Finset.mul_sum, inv_mul_cancel₀ hs_pos.ne']
  by_contra hnot
  have hcont : ContinuousAt (fun s : ℝ ↦ s⁻¹ • T) (nuclearNorm T) :=
    (continuousAt_inv₀ hα_pos.ne').smul continuousAt_const
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds (hK_cl.isOpen_compl.mem_nhds hnot))
  obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt (decompSums_nonempty T)
    (lt_add_of_pos_right (nuclearNorm T) hδ)
  have hs_ge : nuclearNorm T ≤ s := by
    rw [nuclearNorm_def]
    exact csInf_le (decompSums_bddBelow T) hs_mem
  have hdist : dist s (nuclearNorm T) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
    linarith
  exact hball hdist (hmem_of_decomp s hs_mem)

/-- **Friedland–Lim nuclear decomposition attainment**: every real tensor `T : RealTensor d n`
admits a unit-factor rank-1 decomposition attaining `nuclearNorm T`. -/
theorem exists_isNuclearDecomp (T : RealTensor d n) :
    ∃ (R : ℕ) (lam : Fin R → ℝ) (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
      IsNuclearDecomp T lam x := by
  by_cases hT0 : T = 0
  · subst hT0; exact ⟨0, Fin.elim0, Fin.elim0, ⟨fun r ↦ r.elim0, by simp⟩, by simp⟩
  · by_cases hd : 0 < d
    · have hmem := inv_nuclearNorm_smul_mem_convexHull hd hT0
      rw [mem_convexHull_iff_exists_fintype] at hmem
      rcases hmem with ⟨ι, _, w, A, hw₀, hw₁, hA, heq⟩
      let e := Fintype.equivFin ι
      choose x hx hAx using fun r : Fin (Fintype.card ι) ↦ hA (e.symm r)
      have hα_pos : 0 < nuclearNorm T := (nuclearNorm_pos_iff T).mpr hT0
      refine ⟨Fintype.card ι, fun r ↦ nuclearNorm T * w (e.symm r), x, ⟨hx, ?_⟩, ?_⟩
      · have hsmul : (nuclearNorm T)⁻¹ • T =
            ∑ r : Fin (Fintype.card ι), w (e.symm r) • outerProd (x r) := by
          rw [← heq]; symm
          calc ∑ r : Fin (Fintype.card ι), w (e.symm r) • outerProd (x r)
              = ∑ r : Fin (Fintype.card ι), w (e.symm r) • A (e.symm r) :=
                Finset.sum_congr rfl fun r _ ↦ by rw [← hAx r]
            _ = ∑ i : ι, w i • A i := Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        have hTeq : T = nuclearNorm T • ((nuclearNorm T)⁻¹ • T) :=
          (smul_inv_smul₀ hα_pos.ne' T).symm
        conv_lhs => rw [hTeq, hsmul]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ smul_smul _ _ _
      · calc nuclearNorm T = nuclearNorm T * ∑ i : ι, w i := by rw [hw₁, mul_one]
          _ = nuclearNorm T * ∑ r : Fin (Fintype.card ι), w (e.symm r) := by
              congr 1; exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
          _ = ∑ r : Fin (Fintype.card ι), |nuclearNorm T * w (e.symm r)| := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ ↦
                (abs_of_nonneg (mul_nonneg hα_pos.le (hw₀ (e.symm r)))).symm
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst hd0
      obtain ⟨hT_eq, hu⟩ := eq_smul_outerProd_orderZero T
      let u : (j : Fin 0) → EuclideanSpace ℝ (Fin (n j)) := fun j ↦ j.elim0
      let c : ℝ := T (fun j ↦ j.elim0)
      have hdec : IsUnitRankOneDecomp T (R := 1) (fun _ ↦ c) (fun _ ↦ u) :=
        ⟨fun _ ↦ hu, by simpa using hT_eq⟩
      have hnucl : nuclearNorm T = |c| := by
        refine le_antisymm (by simpa using nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp hdec) ?_
        have hnorm : ‖T‖ = |c| := by
          rw [hT_eq, norm_smul, norm_outerProd_eq_one hu, mul_one, Real.norm_eq_abs]
        simpa [hnorm] using norm_le_nuclearNorm T
      exact ⟨1, fun _ ↦ c, fun _ ↦ u, hdec, by simpa using hnucl⟩

/-- `nuclearNorm T` is the least absolute-weight sum among all unit-factor rank-1
decompositions of `T`. -/
theorem isLeast_nuclearNorm (T : RealTensor d n) :
    IsLeast
      {s : ℝ | ∃ (R : ℕ) (lam : Fin R → ℝ)
        (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
        IsUnitRankOneDecomp T lam x ∧ s = ∑ r : Fin R, |lam r|}
      (nuclearNorm T) := by
  obtain ⟨R, lam, x, hdec, hsum⟩ := exists_isNuclearDecomp T
  exact ⟨⟨R, lam, x, hdec, hsum⟩, fun _ ⟨_, _, _, h, hs⟩ ↦
    hs ▸ nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp h⟩

/-- Every real tensor `T` admits a nuclear decomposition of length `nuclearRank T`. -/
theorem exists_isNuclearDecomp_nuclearRank (T : RealTensor d n) :
    ∃ (lam : Fin (nuclearRank T) → ℝ)
      (x : Fin (nuclearRank T) → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))),
      IsNuclearDecomp T lam x := by
  obtain ⟨R, lam, x, h⟩ := exists_isNuclearDecomp T
  exact Nat.sInf_mem (⟨R, lam, x, h⟩ : {R : ℕ | ∃ (lam : Fin R → ℝ)
    (x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))), IsNuclearDecomp T lam x}.Nonempty)

/-- Any nuclear decomposition of length `R` bounds `nuclearRank T` above by `R`. -/
theorem nuclearRank_le_of_isNuclearDecomp {T : RealTensor d n} {R : ℕ} {lam : Fin R → ℝ}
    {x : Fin R → (j : Fin d) → EuclideanSpace ℝ (Fin (n j))} (h : IsNuclearDecomp T lam x) :
    nuclearRank T ≤ R :=
  Nat.sInf_le ⟨lam, x, h⟩

/-- The nuclear rank of the zero tensor is `0`. -/
@[simp]
theorem nuclearRank_zero : nuclearRank (0 : RealTensor d n) = 0 := by
  have h0 : IsNuclearDecomp (0 : RealTensor d n) (R := 0) Fin.elim0 Fin.elim0 :=
    ⟨⟨fun r ↦ r.elim0, by simp⟩, by simp⟩
  exact Nat.eq_zero_of_le_zero (nuclearRank_le_of_isNuclearDecomp h0)

/-- The nuclear rank of `T` is positive if and only if `T ≠ 0`. -/
theorem nuclearRank_pos_iff (T : RealTensor d n) : 0 < nuclearRank T ↔ T ≠ 0 := by
  constructor
  · intro hpos hzero; subst hzero; simp at hpos
  · intro hne
    rw [Nat.pos_iff_ne_zero]
    intro hr0
    obtain ⟨_, _, hdec⟩ := exists_isNuclearDecomp_nuclearRank T
    have hsum := hdec.1.2
    have huniv : (Finset.univ : Finset (Fin (nuclearRank T))) = ∅ := by
      ext r; exact False.elim (by have := r.isLt; omega)
    rw [huniv, Finset.sum_empty] at hsum
    exact hne hsum

end NuclearNorm

section DualityAndWitness
variable {d : ℕ} {n : Fin d → ℕ}

/-- Dual-norm Cauchy inequality: `|⟪T, Z⟫_ℝ| ≤ nuclearNorm T * spectralNorm Z`. -/
theorem abs_inner_le_nuclearNorm_mul_spectralNorm (T Z : RealTensor d n) :
    |⟪T, Z⟫_ℝ| ≤ nuclearNorm T * spectralNorm Z := by
  obtain ⟨R, lam, x, hdec, hsum⟩ := exists_isNuclearDecomp T
  have hinner : ⟪T, Z⟫_ℝ = ∑ r : Fin R, lam r * eval Z (x r) := by
    rw [hdec.2, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm, ← eval_def]
  rw [hinner, hsum, Finset.sum_mul]
  calc |∑ r : Fin R, lam r * eval Z (x r)|
      ≤ ∑ r : Fin R, |lam r * eval Z (x r)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin R, |lam r| * |eval Z (x r)| :=
        Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
    _ ≤ ∑ r : Fin R, |lam r| * spectralNorm Z :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (abs_eval_le_spectralNorm Z (hdec.1 r)) (abs_nonneg _)

/-- **Dual characterization of the tensor nuclear norm**: `nuclearNorm T` is the greatest inner
product `⟪T, Z⟫_ℝ` over the spectral unit ball `{Z | spectralNorm Z ≤ 1}`. -/
theorem isGreatest_inner_spectralUnitBall_nuclearNorm (T : RealTensor d n) :
    IsGreatest {t : ℝ | ∃ Z : RealTensor d n, spectralNorm Z ≤ 1 ∧ t = ⟪T, Z⟫_ℝ}
      (nuclearNorm T) := by
  have hupp : ∀ t ∈ {t : ℝ | ∃ Z : RealTensor d n, spectralNorm Z ≤ 1 ∧ t = ⟪T, Z⟫_ℝ},
      t ≤ nuclearNorm T := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact (le_abs_self _).trans ((abs_inner_le_nuclearNorm_mul_spectralNorm T Z).trans
      (by simpa using mul_le_mul_of_nonneg_left hZ (nuclearNorm_nonneg T)))
  by_cases hT0 : T = 0
  · subst hT0; exact ⟨⟨0, by simp, by simp⟩, hupp⟩
  · by_cases hd : 0 < d
    · have hn : ∀ j : Fin d, 0 < n j := by
        by_contra hnot
        have : Subsingleton (RealTensor d n) := subsingleton_of_not_forall_pos hnot
        exact hT0 (Subsingleton.elim T 0)
      let B : Set (RealTensor d n) := {Z : RealTensor d n | spectralNorm Z ≤ 1}
      have hB_cpt : IsCompact B := isCompact_setOf_spectralNorm_le 1
      obtain ⟨Z₀, hZ₀B, hmax⟩ := hB_cpt.exists_isMaxOn ⟨0, by simp [B]⟩
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
      let M : ℝ := ⟪T, Z₀⟫_ℝ
      have hM_le : M ≤ nuclearNorm T := hupp M ⟨Z₀, hZ₀B, rfl⟩
      have hM_pos : 0 < M := by
        have hσ_pos : 0 < spectralNorm T := (spectralNorm_pos_iff T).mpr hT0
        let Z₁ : RealTensor d n := (spectralNorm T)⁻¹ • T
        have hZ₁B : Z₁ ∈ B := by
          simp [B, Z₁, spectralNorm_smul, abs_of_nonneg (inv_nonneg.mpr hσ_pos.le),
            inv_mul_cancel₀ hσ_pos.ne']
        have hZ₁_val : 0 < ⟪T, Z₁⟫_ℝ := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          exact mul_pos (inv_pos.mpr hσ_pos) (sq_pos_of_pos (norm_pos_iff.mpr hT0))
        exact hZ₁_val.trans_le (hmax hZ₁B)
      let U : Set (RealTensor d n) := unitOuterProdSet d n
      let K : Set (RealTensor d n) := convexHull ℝ U
      have hB_eq_polar : B = InnerProductSpace.oneSidedPolar U := by
        ext Z
        rw [InnerProductSpace.mem_oneSidedPolar]
        simp only [B, Set.mem_ofPred_eq]
        constructor
        · rintro hZ _ ⟨x, hx, rfl⟩
          rw [real_inner_comm, ← eval_def]
          exact (le_abs_self _).trans ((abs_eval_le_spectralNorm Z hx).trans hZ)
        · intro hZ
          obtain ⟨⟨x, hx, hspec⟩, _⟩ := isGreatest_abs_eval_spectralNorm hn Z
          rw [hspec]
          have h1 : eval Z x ≤ 1 := by
            rw [eval_def, real_inner_comm]; exact hZ _ ⟨x, hx, rfl⟩
          have h2 : -eval Z x ≤ 1 := by
            rw [eval_def, ← inner_neg_right, real_inner_comm]
            exact hZ _ (neg_mem_unitOuterProdSet hd ⟨x, hx, rfl⟩)
          exact abs_le.mpr ⟨by linarith, h1⟩
      have h0K : (0 : RealTensor d n) ∈ K := by
        obtain ⟨A, hA⟩ := unitOuterProdSet_nonempty_iff.mpr hn
        have hmid : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • (-A) = (0 : RealTensor d n) := by
          rw [smul_neg, add_neg_cancel]
        rw [← hmid]
        exact (convex_convexHull ℝ U) (subset_convexHull ℝ U hA)
          (subset_convexHull ℝ U (neg_mem_unitOuterProdSet hd hA))
          (by norm_num) (by norm_num) (by norm_num)
      have hpolar_B : InnerProductSpace.oneSidedPolar B = K := by
        rw [hB_eq_polar, ← InnerProductSpace.oneSidedPolar_convexHull (S := U)]
        exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
          isCompact_unitOuterProdSet.convexHull.isClosed (convex_convexHull ℝ U) h0K
      have hMT_mem : M⁻¹ • T ∈ K := by
        rw [← hpolar_B, InnerProductSpace.mem_oneSidedPolar]
        intro Z hZB
        rw [real_inner_smul_right, real_inner_comm]
        exact (mul_le_mul_of_nonneg_left (hmax hZB) (inv_nonneg.mpr hM_pos.le)).trans_eq
          (inv_mul_cancel₀ hM_pos.ne')
      have hnucl_le := nuclearNorm_le_one_of_mem_convexHull hMT_mem
      rw [nuclearNorm_smul, abs_of_nonneg (inv_nonneg.mpr hM_pos.le), inv_mul_le_iff₀ hM_pos,
        mul_one] at hnucl_le
      exact ⟨⟨Z₀, hZ₀B, le_antisymm hnucl_le hM_le⟩, hupp⟩
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst hd0
      obtain ⟨hT_eq, hu⟩ := eq_smul_outerProd_orderZero T
      let u : (j : Fin 0) → EuclideanSpace ℝ (Fin (n j)) := fun j ↦ j.elim0
      let c : ℝ := T (fun j ↦ j.elim0)
      let sgn : ℝ := if 0 ≤ c then 1 else -1
      have hsgn_abs : |sgn| = 1 := by by_cases hc : 0 ≤ c <;> simp [sgn, hc]
      let Z₀ : RealTensor 0 n := sgn • outerProd u
      have hZ₀_spec : spectralNorm Z₀ ≤ 1 := by
        dsimp only [Z₀]; rw [spectralNorm_smul, hsgn_abs, one_mul, spectralNorm_outerProd]; simp
      have hnucl : nuclearNorm T = |c| := by
        conv_lhs => rw [hT_eq]
        rw [nuclearNorm_smul, nuclearNorm_outerProd_of_norm_eq_one hu, mul_one]
      have hZ₀_inner : ⟪T, Z₀⟫_ℝ = nuclearNorm T := by
        dsimp only [Z₀]
        conv_lhs => rw [hT_eq]
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_outerProd_eq_one hu, one_pow, mul_one, hnucl]
        dsimp only [c]
        by_cases hc : 0 ≤ T (fun j ↦ j.elim0)
        · simp [sgn, c, hc, abs_of_nonneg hc]
        · simp [sgn, c, hc, abs_of_neg (lt_of_not_ge hc)]
      exact ⟨⟨Z₀, hZ₀_spec, hZ₀_inner.symm⟩, hupp⟩

/-- Variational dual formula for the tensor nuclear norm:
`nuclearNorm T = sSup {⟪T, Z⟫_ℝ | spectralNorm Z ≤ 1}`. -/
theorem nuclearNorm_eq_sSup_inner_spectralNorm_le_one (T : RealTensor d n) :
    nuclearNorm T = sSup {t : ℝ | ∃ Z : RealTensor d n, spectralNorm Z ≤ 1 ∧ t = ⟪T, Z⟫_ℝ} :=
  (isGreatest_inner_spectralUnitBall_nuclearNorm T).csSup_eq.symm

/-- **Dual characterization of the tensor spectral norm**: `spectralNorm Z` is the greatest inner
product `⟪T, Z⟫_ℝ` over the nuclear unit ball `{T | nuclearNorm T ≤ 1}`. -/
theorem isGreatest_inner_nuclearUnitBall_spectralNorm (Z : RealTensor d n) :
    IsGreatest {t : ℝ | ∃ T : RealTensor d n, nuclearNorm T ≤ 1 ∧ t = ⟪T, Z⟫_ℝ}
      (spectralNorm Z) := by
  have hupp : ∀ t ∈ {t : ℝ | ∃ T : RealTensor d n, nuclearNorm T ≤ 1 ∧ t = ⟪T, Z⟫_ℝ},
      t ≤ spectralNorm Z := by
    rintro _ ⟨T, hT, rfl⟩
    exact (le_abs_self _).trans ((abs_inner_le_nuclearNorm_mul_spectralNorm T Z).trans
      (by simpa using mul_le_mul_of_nonneg_right hT (spectralNorm_nonneg Z)))
  by_cases hn : ∀ j : Fin d, 0 < n j
  · by_cases hd : 0 < d
    · obtain ⟨⟨x, hx, hmem⟩, _⟩ := isGreatest_eval_spectralNorm hd hn Z
      exact ⟨⟨outerProd x, by rw [nuclearNorm_outerProd_of_norm_eq_one hx],
        by rw [hmem, eval_def, real_inner_comm]⟩, hupp⟩
    · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      subst hd0
      obtain ⟨hZ_eq, hu⟩ := eq_smul_outerProd_orderZero Z
      let u : (j : Fin 0) → EuclideanSpace ℝ (Fin (n j)) := fun j ↦ j.elim0
      let c : ℝ := Z (fun j ↦ j.elim0)
      let sgn : ℝ := if 0 ≤ c then 1 else -1
      have hsgn_abs : |sgn| = 1 := by by_cases hc : 0 ≤ c <;> simp [sgn, hc]
      let T₀ : RealTensor 0 n := sgn • outerProd u
      have hspec : spectralNorm Z = |c| := by
        conv_lhs => rw [hZ_eq]
        rw [spectralNorm_smul, spectralNorm_outerProd]; simp [c]
      have hT₀_nucl : nuclearNorm T₀ ≤ 1 := by
        dsimp only [T₀]
        rw [nuclearNorm_smul, nuclearNorm_outerProd_of_norm_eq_one hu, hsgn_abs, mul_one]
      refine ⟨⟨T₀, hT₀_nucl, ?_⟩, hupp⟩
      dsimp only [T₀]
      conv_rhs => rw [hZ_eq]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_outerProd_eq_one hu, one_pow, mul_one, hspec]
      dsimp only [c]
      by_cases hc : 0 ≤ Z (fun j ↦ j.elim0)
      · simp [sgn, c, hc, abs_of_nonneg hc]
      · simp [sgn, c, hc, abs_of_neg (lt_of_not_ge hc)]
  · have : Subsingleton (RealTensor d n) := subsingleton_of_not_forall_pos hn
    have hZ0 : Z = 0 := Subsingleton.elim Z 0
    subst hZ0
    exact ⟨⟨0, by simp, by simp⟩, hupp⟩

/-- Variational dual formula for the tensor spectral norm:
`spectralNorm Z = sSup {⟪T, Z⟫_ℝ | nuclearNorm T ≤ 1}`. -/
theorem spectralNorm_eq_sSup_inner_nuclearNorm_le_one (Z : RealTensor d n) :
    spectralNorm Z = sSup {t : ℝ | ∃ T : RealTensor d n, nuclearNorm T ≤ 1 ∧ t = ⟪T, Z⟫_ℝ} :=
  (isGreatest_inner_nuclearUnitBall_spectralNorm Z).csSup_eq.symm

/-- Concrete `2 × 2 × 2` orthogonal rank-2 witness
`e₀ ⊗ e₀ ⊗ e₀ + e₁ ⊗ e₁ ⊗ e₁` in `RealTensor 3 (fun _ ↦ 2)`. -/
@[expose] noncomputable def diagOrderThreeWitness : RealTensor 3 (fun _ : Fin 3 ↦ 2) :=
  outerProd (d := 3) (n := fun _ ↦ 2) (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    outerProd (d := 3) (n := fun _ ↦ 2) (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Definitional expansion of `PaperLib.RealTensor.diagOrderThreeWitness`. -/
theorem diagOrderThreeWitness_def :
    diagOrderThreeWitness =
      outerProd (d := 3) (n := fun _ ↦ 2) (fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        outerProd (d := 3) (n := fun _ ↦ 2) (fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
  rfl

/-- The squared Euclidean norm of `diagOrderThreeWitness` equals `2`. -/
theorem norm_sq_diagOrderThreeWitness : ‖diagOrderThreeWitness‖ ^ 2 = 2 := by
  let e₀ : (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (1 : Fin 2) 1
  have horth : ⟪outerProd e₀, outerProd e₁⟫_ℝ = 0 := by
    rw [inner_outerProd, Fin.prod_univ_three]; simp [e₀, e₁, EuclideanSpace.inner_single_left]
  rw [diagOrderThreeWitness_def, norm_add_sq_real, horth,
    norm_outerProd_eq_one (fun _ ↦ by simp [PiLp.norm_single]),
    norm_outerProd_eq_one (fun _ ↦ by simp [PiLp.norm_single])]
  norm_num

/-- The tensor spectral norm of `diagOrderThreeWitness` equals `1`. -/
theorem spectralNorm_diagOrderThreeWitness : spectralNorm diagOrderThreeWitness = 1 := by
  let e₀ : (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨x, hx, hmem⟩, _⟩ :=
      isGreatest_abs_eval_spectralNorm (fun _ ↦ by omega) diagOrderThreeWitness
    rw [hmem, diagOrderThreeWitness_def, eval_add_left, eval_outerProd, eval_outerProd,
      Fin.prod_univ_three, Fin.prod_univ_three]
    have hxsq (j : Fin 3) : (x j 0) ^ 2 + (x j 1) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (hx j)
      rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hc0 : |x 2 0| ≤ 1 := by nlinarith [sq_nonneg (x 2 1), sq_abs (x 2 0), hxsq 2]
    have hc1 : |x 2 1| ≤ 1 := by nlinarith [sq_nonneg (x 2 0), sq_abs (x 2 1), hxsq 2]
    have hinner (j : Fin 3) (k : Fin 2) :
        ⟪EuclideanSpace.single k (1 : ℝ), x j⟫_ℝ = x j k := by
      simp [EuclideanSpace.inner_single_left]
    simp only [hinner]
    calc |x 0 0 * x 1 0 * x 2 0 + x 0 1 * x 1 1 * x 2 1|
        ≤ |x 0 0| * |x 1 0| * |x 2 0| + |x 0 1| * |x 1 1| * |x 2 1| := by
          simpa [abs_mul] using abs_add_le (x 0 0 * x 1 0 * x 2 0) (x 0 1 * x 1 1 * x 2 1)
      _ ≤ |x 0 0| * |x 1 0| * 1 + |x 0 1| * |x 1 1| * 1 := by gcongr
      _ ≤ 1 := by
          nlinarith [sq_nonneg (|x 0 0| - |x 1 0|), sq_nonneg (|x 0 1| - |x 1 1|),
            sq_abs (x 0 0), sq_abs (x 0 1), sq_abs (x 1 0), sq_abs (x 1 1), hxsq 0, hxsq 1]
  · have heval : eval diagOrderThreeWitness e₀ = 1 := by
      rw [diagOrderThreeWitness_def, eval_add_left, eval_outerProd, eval_outerProd,
        Fin.prod_univ_three, Fin.prod_univ_three]
      simp [e₀, EuclideanSpace.inner_single_left]
    have hle := abs_eval_le_spectralNorm diagOrderThreeWitness (x := e₀)
      (fun _ ↦ by simp [e₀, PiLp.norm_single])
    rwa [heval, abs_one] at hle

/-- The tensor nuclear norm of `diagOrderThreeWitness` equals `2`. -/
theorem nuclearNorm_diagOrderThreeWitness : nuclearNorm diagOrderThreeWitness = 2 := by
  let e₀ : (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (1 : Fin 2) 1
  refine le_antisymm ?_ ?_
  · let x : Fin 2 → (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun r ↦ if r = 0 then e₀ else e₁
    have hdec : IsUnitRankOneDecomp diagOrderThreeWitness (R := 2) (fun _ ↦ (1 : ℝ)) x :=
      ⟨fun r _ ↦ by fin_cases r <;> simp [x, e₀, e₁, PiLp.norm_single],
        by rw [Fin.sum_univ_two]; simp [diagOrderThreeWitness_def, x, e₀, e₁]⟩
    simpa [Fin.sum_univ_two] using nuclearNorm_le_sum_abs_of_isUnitRankOneDecomp hdec
  · have hdual :=
      abs_inner_le_nuclearNorm_mul_spectralNorm diagOrderThreeWitness diagOrderThreeWitness
    rw [real_inner_self_eq_norm_sq, norm_sq_diagOrderThreeWitness,
      spectralNorm_diagOrderThreeWitness, mul_one, abs_of_nonneg (by norm_num)] at hdual
    exact hdual

/-- The tensor nuclear rank of `diagOrderThreeWitness` equals `2`. -/
theorem nuclearRank_diagOrderThreeWitness : nuclearRank diagOrderThreeWitness = 2 := by
  let e₀ : (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single (1 : Fin 2) 1
  let x : Fin 2 → (j : Fin 3) → EuclideanSpace ℝ (Fin 2) := fun r ↦ if r = 0 then e₀ else e₁
  have hdec2 : IsNuclearDecomp diagOrderThreeWitness (R := 2) (fun _ ↦ (1 : ℝ)) x :=
    ⟨⟨fun r _ ↦ by fin_cases r <;> simp [x, e₀, e₁, PiLp.norm_single],
        by rw [Fin.sum_univ_two]; simp [diagOrderThreeWitness_def, x, e₀, e₁]⟩,
      by rw [nuclearNorm_diagOrderThreeWitness, Fin.sum_univ_two]; norm_num⟩
  have hle : nuclearRank diagOrderThreeWitness ≤ 2 := nuclearRank_le_of_isNuclearDecomp hdec2
  have hne0 : nuclearRank diagOrderThreeWitness ≠ 0 := by
    intro h0
    have hpos : 0 < nuclearRank diagOrderThreeWitness := by
      rw [nuclearRank_pos_iff]
      intro hzero
      have hsq := norm_sq_diagOrderThreeWitness
      rw [hzero, norm_zero, zero_pow (by norm_num)] at hsq
      norm_num at hsq
    omega
  have hne1 : nuclearRank diagOrderThreeWitness ≠ 1 := by
    intro h1
    obtain ⟨lam, y, hdec1⟩ := exists_isNuclearDecomp_nuclearRank diagOrderThreeWitness
    let r0 : Fin (nuclearRank diagOrderThreeWitness) := ⟨0, by omega⟩
    have huniv : (Finset.univ : Finset (Fin (nuclearRank diagOrderThreeWitness))) = {r0} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have hr := r.isLt; omega
    have hlam : |lam r0| = 2 := by
      have hsum := hdec1.2
      rw [huniv, Finset.sum_singleton, nuclearNorm_diagOrderThreeWitness] at hsum
      exact hsum.symm
    have hTeq : diagOrderThreeWitness = lam r0 • outerProd (y r0) := by
      have ht := hdec1.1.2
      rwa [huniv, Finset.sum_singleton] at ht
    have hnorm : ‖diagOrderThreeWitness‖ ^ 2 = 4 := by
      rw [hTeq, norm_smul, Real.norm_eq_abs, hlam, norm_outerProd_eq_one (hdec1.1.1 r0)]
      norm_num
    linarith [norm_sq_diagOrderThreeWitness]
  omega

end DualityAndWitness

end PaperLib.RealTensor
