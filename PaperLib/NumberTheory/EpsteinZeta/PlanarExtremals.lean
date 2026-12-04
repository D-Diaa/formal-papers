module

public import PaperLib.NumberTheory.EpsteinZeta.EpsteinZeta

import PaperLib.NumberTheory.EpsteinZeta.BeterminMellin
import PaperLib.NumberTheory.EpsteinZeta.Conjectures
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Planar Extremal Lattices: Montgomery and Bétermin Theorems

This module formalizes Montgomery's minimal theta theorem (1988), Bétermin's planar
Lennard–Jones extremal theorem (2016), their unconditional consequences for the planar Epstein
zeta function and generalized Lennard–Jones potentials, and unconditional base-case separation and
hypothesis-sharpness results under standard Lean axioms:

1. **Base-case separation and sharpness under standard Lean axioms**:
   `latticeTheta unitTriangularLattice 10 < latticeTheta (stdUnitLattice 2) 10`; necessity of
   unit covolume via `2 • unitTriangularLattice` (`covolume = 4`); necessity of `2 < β` via ray
   divergence at `β = 1`, dyadic-block divergence for `β ≤ 2`, and Mellin divergence via
   `latticeTheta_poisson`.
2. **Optimal scaling under standard Lean axioms** (`ZLattice.planarLJOptScale`):
   exact unique minimum of `l ↦ latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L)` at
   `planarLJOptScale a b α β L` with explicit closed-form minimum via weighted AM–GM.
3. **Montgomery's minimal theta theorem and Epstein zeta minimality under standard Lean axioms**:
   `ZLattice.montgomery_minimal_theta`, uniqueness equivalences, general `2`-dimensional transport,
   and minimal `epsteinZeta` (unit-covolume and general `covolume`-normalized).
4. **Bétermin's planar Lennard–Jones extremal theorem and consequences under standard Lean axioms**:
   `ZLattice.betermin_planar_lennardJonesRatio_ge`, full-lattice similarity rigidity for
   `epsteinLJRatio`, global minimality of
   `(planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice`, minimality of
   `planarLJOptScale`, and the six explicit pairs `(4, 3), (5, 3), (6, 3), (5, 4), (6, 4), (7, 3)`.

## Main declarations

* `ZLattice.latticeTheta_smul`,
  `ZLattice.latticeTheta_unitTriangularLattice_ten_lt_stdUnitLattice`
* `ZLattice.covolume_two_smul_unitTriangularLattice`,
  `ZLattice.not_isUnitCovolume_two_smul_unitTriangularLattice`,
  `ZLattice.latticeTheta_two_smul_unitTriangularLattice_lt`,
  `ZLattice.epsteinZeta_two_smul_unitTriangularLattice_lt`,
  `ZLattice.epsteinLJRatio_two_smul_unitTriangularLattice_eq`,
  `ZLattice.not_isIsometric_two_smul_unitTriangularLattice`
* `ZLattice.not_summable_ray_epsteinZeta_one`,
  `ZLattice.not_summable_epsteinZeta_one_of_nontrivial`,
  `ZLattice.not_summable_epsteinZeta_of_le_two`,
  `ZLattice.not_integrableOn_mellin_latticeTheta_of_le_two`
* `ZLattice.planarLJOptScale`, `ZLattice.planarLJOptScale_def`, `ZLattice.planarLJOptScale_pos`,
  `ZLattice.IsIsometric.planarLJOptScale_eq`, `ZLattice.planarLJOptScale_smul`,
  `ZLattice.latticeEnergy_lennardJones_smul_ge`
* `ZLattice.montgomery_minimal_theta`, `ZLattice.betermin_planar_lennardJonesRatio_ge`
* `ZLattice.montgomery_minimal_theta_iff`, `ZLattice.montgomery_minimal_theta_of_finrank_eq_two`,
  `ZLattice.montgomery_epsteinZeta_ge`, `ZLattice.montgomery_epsteinZeta_ge_of_finrank_eq_two`,
  `ZLattice.montgomery_epsteinZeta_covolume_ge`,
  `ZLattice.betermin_planar_lennardJonesRatio_ge_iff`,
  `ZLattice.betermin_planar_lennardJonesRatio_ge_of_finrank_eq_two`,
  `ZLattice.betermin_planar_lennardJonesRatio_ge_full`,
  `ZLattice.betermin_planar_optScale_ge`, `ZLattice.betermin_planar_optScale_ge_of_finrank_eq_two`,
  `ZLattice.betermin_planar_lennardJones_ge`,
  `ZLattice.betermin_planar_lennardJones_ge_of_finrank_eq_two`,
  `ZLattice.betermin_planar_lennardJones_opt_scaling`,
  `ZLattice.betermin_planar_lennardJones_opt_scaling_of_finrank_eq_two`,
  `ZLattice.betermin_planar_explicit_exponents`,
  `ZLattice.betermin_planar_explicit_exponents_of_finrank_eq_two`
-/

@[expose] public section

open Filter MeasureTheory Module Submodule Topology
open scoped Pointwise Real

namespace ZLattice

open PaperLib.ZLattice

/-! ### standard Lean axioms base-case separation, hypothesis sharpness, and optimal scaling -/

section BaseCasesAndSharpness

/-- Scaling a `ℤ`-submodule by `c ≠ 0` rescales the parameter of `latticeTheta` by `c ^ 2`. -/
theorem latticeTheta_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    latticeTheta (c • L) t = latticeTheta L (c ^ 2 * t) := by
  let σ : L ≃ (c • L : Submodule ℤ E) :=
    { toFun := fun q ↦ ⟨c • (q : E), Submodule.smul_mem_pointwise_smul _ _ _ q.2⟩
      invFun := fun p ↦ ⟨c⁻¹ • (p : E), by
        obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp p.2
        simpa [← hyx, inv_smul_smul₀ hc] using hy⟩
      left_inv := fun q ↦ by ext; simp [inv_smul_smul₀ hc]
      right_inv := fun p ↦ by ext; simp [smul_inv_smul₀ hc] }
  rw [latticeTheta_def, latticeTheta_def, ← σ.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  change Real.exp (-Real.pi * ‖c • (q : E)‖ ^ 2 * t) =
    Real.exp (-Real.pi * ‖(q : E)‖ ^ 2 * (c ^ 2 * t))
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; congr 1; ring

private lemma mem_span_pair_iff_ext {E : Type*} [AddCommGroup E] (v₀ v₁ x : E) :
    x ∈ Submodule.span ℤ (Set.range ![v₀, v₁]) ↔ ∃ m n : ℤ, x = m • v₀ + n • v₁ := by
  have hrange : Set.range ![v₀, v₁] = {v₀, v₁} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]
  rw [hrange, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨a, b, h.symm⟩, fun ⟨m, n, h⟩ ↦ ⟨m, n, h.symm⟩⟩

private noncomputable abbrev triVec₀ : EuclideanSpace ℝ (Fin 2) :=
  !₂[(Real.sqrt (Real.sqrt 3 / 2))⁻¹, 0]

private noncomputable abbrev triVec₁ : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 2 : ℝ) * (Real.sqrt (Real.sqrt 3 / 2))⁻¹, Real.sqrt (Real.sqrt 3 / 2)]

private lemma triVec_coords (m n : ℤ) :
    let sy : ℝ := Real.sqrt (Real.sqrt 3 / 2)
    (m • triVec₀ + n • triVec₁) 1 / sy = (n : ℝ) ∧
      ((m • triVec₀ + n • triVec₁) 0 - (n : ℝ) * ((1 / 2 : ℝ) * sy⁻¹)) * sy = (m : ℝ) := by
  intro sy
  have hsy : sy ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨by simp [triVec₀, triVec₁, sy, zsmul_eq_mul], ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, triVec₀, triVec₁, Matrix.cons_val_zero, zsmul_eq_mul]
  change ((m : ℝ) * sy⁻¹ + (n : ℝ) * ((1 / 2 : ℝ) * sy⁻¹) -
    (n : ℝ) * ((1 / 2 : ℝ) * sy⁻¹)) * sy = (m : ℝ)
  rw [add_sub_cancel_right, mul_assoc, inv_mul_cancel₀ hsy, mul_one]

private noncomputable def triEquiv : ℤ × ℤ ≃ unitTriangularLattice :=
  let sy : ℝ := Real.sqrt (Real.sqrt 3 / 2)
  { toFun := fun p ↦ ⟨p.1 • triVec₀ + p.2 • triVec₁, by
      rw [unitTriangularLattice_def, planarParamLattice_def]
      exact (mem_span_pair_iff_ext triVec₀ triVec₁ _).mpr ⟨p.1, p.2, rfl⟩⟩
    invFun := fun q ↦
      let n : ℤ := ⌊(q.1 : EuclideanSpace ℝ (Fin 2)) 1 / sy⌋
      (⌊((q.1 : EuclideanSpace ℝ (Fin 2)) 0 - n * ((1 / 2 : ℝ) * sy⁻¹)) * sy⌋, n)
    left_inv := fun ⟨p₁, p₂⟩ ↦ by
      obtain ⟨h1, h0⟩ := triVec_coords p₁ p₂
      have hn : ⌊(p₁ • triVec₀ + p₂ • triVec₁) 1 / sy⌋ = p₂ := by rw [h1, Int.floor_intCast]
      apply Prod.ext <;> dsimp only
      · rw [hn, h0, Int.floor_intCast]
      · exact hn
    right_inv := fun q ↦ by
      have hqmem : (q : EuclideanSpace ℝ (Fin 2)) ∈
          Submodule.span ℤ (Set.range ![triVec₀, triVec₁]) := by
        simpa only [unitTriangularLattice_def, planarParamLattice_def] using q.2
      obtain ⟨m, n, hq⟩ := (mem_span_pair_iff_ext triVec₀ triVec₁ _).mp hqmem
      obtain ⟨h1, h0⟩ := triVec_coords m n
      have hn : ⌊(q : EuclideanSpace ℝ (Fin 2)) 1 / sy⌋ = n := by rw [hq, h1, Int.floor_intCast]
      apply Subtype.ext; dsimp only; rw [hn, hq, h0, Int.floor_intCast] }

private lemma triEquiv_norm_sq (m n : ℤ) :
    ‖((triEquiv (m, n) : unitTriangularLattice) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (2 / Real.sqrt 3) * ((m : ℝ) ^ 2 + (m : ℝ) * n + (n : ℝ) ^ 2) := by
  set y : ℝ := Real.sqrt 3 / 2
  have hy : 0 < y := by positivity
  have hysq : y ^ 2 = 3 / 4 := by dsimp [y]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hcoe : ((triEquiv (m, n) : unitTriangularLattice) : EuclideanSpace ℝ (Fin 2)) =
      m • triVec₀ + n • triVec₁ := rfl
  rw [hcoe, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, triVec₀, triVec₁, Matrix.cons_val_zero,
    Matrix.cons_val_one, zsmul_eq_mul, mul_zero, zero_add]
  calc ((m : ℝ) * (Real.sqrt y)⁻¹ + (n : ℝ) * ((1 / 2 : ℝ) * (Real.sqrt y)⁻¹)) ^ 2 +
        ((n : ℝ) * Real.sqrt y) ^ 2
      = ((m : ℝ) + (n : ℝ) / 2) ^ 2 * ((Real.sqrt y) ^ 2)⁻¹ +
          (n : ℝ) ^ 2 * (Real.sqrt y) ^ 2 := by ring
    _ = (((m : ℝ) + (n : ℝ) / 2) ^ 2 + (n : ℝ) ^ 2 * y ^ 2) / y := by rw [hsy2]; field_simp
    _ = ((m : ℝ) ^ 2 + (m : ℝ) * n + (n : ℝ) ^ 2) / y := by rw [hysq]; ring
    _ = (2 / Real.sqrt 3) * ((m : ℝ) ^ 2 + (m : ℝ) * n + (n : ℝ) ^ 2) := by
          simp [y, div_eq_mul_inv]; ring

private lemma tsum_int_rpow_natAbs {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℤ ↦ q ^ m.natAbs) ∧
      ∑' m : ℤ, q ^ m.natAbs = (1 + q) / (1 - q) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
      invFun := fun m ↦ if 0 ≤ m then .inl m.toNat else .inr ((-m - 1).toNat)
      left_inv := fun s ↦ by rcases s with n | n <;> simp; omega
      right_inv := fun m ↦ by
        dsimp
        split_ifs with h
        · simp [Int.toNat_of_nonneg h]
        · have h1 : 0 ≤ -m - 1 := by omega
          simp; omega }
  have h1 : HasSum (fun n : ℕ ↦ q ^ (e (.inl n)).natAbs) (1 - q)⁻¹ := by
    simpa [e] using hasSum_geometric_of_lt_one hq0 hq1
  have h2 : HasSum (fun n : ℕ ↦ q ^ (e (.inr n)).natAbs) (q * (1 - q)⁻¹) := by
    have hpow : (fun n : ℕ ↦ q ^ (e (.inr n)).natAbs) = fun n : ℕ ↦ q * q ^ n := by
      ext n
      have hnat : (e (.inr n)).natAbs = n + 1 := by dsimp [e]; omega
      rw [hnat, pow_succ']
    rw [hpow]; exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have hsum_e : HasSum (fun s : ℕ ⊕ ℕ ↦ q ^ (e s).natAbs) ((1 - q)⁻¹ + q * (1 - q)⁻¹) :=
    h1.sum h2
  have hsum_Z : HasSum (fun m : ℤ ↦ q ^ m.natAbs) ((1 - q)⁻¹ + q * (1 - q)⁻¹) :=
    e.hasSum_iff.mp hsum_e
  refine ⟨hsum_Z.summable, hsum_Z.tsum_eq.trans ?_⟩
  rw [div_eq_mul_inv, add_mul, one_mul]

/-- **Base-case separation at `t = 10` (standard Lean axioms)**: the hexagonal lattice
`unitTriangularLattice` has strictly smaller lattice theta value at `t = 10` than `ℤ²`
(`stdUnitLattice 2`). -/
theorem latticeTheta_unitTriangularLattice_ten_lt_stdUnitLattice :
    latticeTheta unitTriangularLattice 10 < latticeTheta (stdUnitLattice 2) 10 := by
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_lt_74 : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let c : ℝ := 20 * Real.pi / Real.sqrt 3
  have hc_gt : 30 < c := by
    have hs3_lt_2 : Real.sqrt 3 < 2 := by linarith
    dsimp [c]; rw [lt_div_iff₀ hs3_pos]; nlinarith [Real.pi_gt_three]
  have hc_pos : 0 < c := by linarith
  have hstd_lb : 1 + 4 * Real.exp (-10 * Real.pi) ≤ latticeTheta (stdUnitLattice 2) 10 := by
    rw [latticeTheta_eq_one_add_latticeEnergy (stdUnitLattice 2) (by norm_num), latticeEnergy_def]
    let b0 : stdUnitLattice 2 :=
      ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0, basisFun_mem_stdUnitLattice 0⟩
    let b1 : stdUnitLattice 2 :=
      ⟨EuclideanSpace.basisFun (Fin 2) ℝ 1, basisFun_mem_stdUnitLattice 1⟩
    have hb0 : b0 ≠ 0 := fun h ↦
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 0 (congr_arg Subtype.val h)
    have hb1 : b1 ≠ 0 := fun h ↦
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.ne_zero 1 (congr_arg Subtype.val h)
    let v : Fin 4 → {q : stdUnitLattice 2 // q ≠ 0} :=
      ![⟨b0, hb0⟩, ⟨-b0, neg_ne_zero.mpr hb0⟩, ⟨b1, hb1⟩, ⟨-b1, neg_ne_zero.mpr hb1⟩]
    have hv_inj : Function.Injective v := by
      intro i j hij
      have h0 := congr_arg
        (fun q : {q : stdUnitLattice 2 // q ≠ 0} ↦ (q.1 : EuclideanSpace ℝ (Fin 2)) 0) hij
      have h1 := congr_arg
        (fun q : {q : stdUnitLattice 2 // q ≠ 0} ↦ (q.1 : EuclideanSpace ℝ (Fin 2)) 1) hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | (exfalso; simp [v, b0, b1] at h0 h1; done) |
          (exfalso; simp [v, b0, b1] at h0 h1; linarith)
    have hnorm_v (i : Fin 4) : ‖((v i).1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      fin_cases i <;> simp [v, b0, b1]
    have hsum_std : Summable fun q : {q : stdUnitLattice 2 // q ≠ 0} ↦
        Real.exp (-Real.pi * ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 * 10) :=
      (summable_latticeTheta (stdUnitLattice 2) (by norm_num)).subtype _
    have hle := hsum_std.sum_le_tsum (Finset.univ.image v) fun _ _ ↦ (Real.exp_pos _).le
    rw [Finset.sum_image fun i _ j _ h ↦ hv_inj h] at hle
    have hS : ∑ i : Fin 4,
        Real.exp (-Real.pi * ‖((v i).1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 * 10) =
        4 * Real.exp (-10 * Real.pi) := by
      simp_rw [hnorm_v, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring_nf
    linarith
  let f : ℤ × ℤ → ℝ := fun p ↦ Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) * p.2 + (p.2 : ℝ) ^ 2))
  have hf_eq (p : ℤ × ℤ) :
      Real.exp (-Real.pi *
        ‖((triEquiv p : unitTriangularLattice) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 * 10) = f p := by
    rcases p with ⟨m, n⟩; rw [triEquiv_norm_sq]; dsimp [f, c]; congr 1; ring
  have htheta_eq : latticeTheta unitTriangularLattice 10 = ∑' p : ℤ × ℤ, f p := by
    rw [latticeTheta_def, ← triEquiv.tsum_eq]; exact tsum_congr hf_eq
  have hf_sum : Summable f :=
    (triEquiv.summable_iff.mpr (summable_latticeTheta unitTriangularLattice (by norm_num))).congr
      hf_eq
  let B₁ : Finset (ℤ × ℤ) := Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1
  have hsplit := hf_sum.sum_add_tsum_subtype_compl B₁
  have hB₁_eq : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hB₁_sum : ∑ p ∈ B₁, f p ≤ 1 + 8 * Real.exp (-c) := by
    dsimp [B₁]; rw [Finset.sum_product, hB₁_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, Int.reduceNeg, Int.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, f]
    have h3c : Real.exp (-(c * 3)) ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
    norm_num; linarith
  let q : ℝ := Real.exp (-c / 4)
  have hq0 : 0 < q := Real.exp_pos _
  have hq13 : q < 1 / 3 := by
    have hexp_ge : (3 : ℝ) < Real.exp (c / 4) := by linarith [Real.add_one_le_exp (c / 4)]
    dsimp [q]
    rw [show -c / 4 = -(c / 4) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hq1 : q < 1 := lt_trans hq13 (by norm_num)
  obtain ⟨hq_sum, hq_tsum⟩ := tsum_int_rpow_natAbs hq0.le hq1
  have hq_tsum_lt : ∑' m : ℤ, q ^ m.natAbs < 2 := by
    rw [hq_tsum, div_lt_iff₀ (sub_pos.mpr hq1)]; linarith
  let g : ℤ × ℤ → ℝ := fun p ↦ Real.exp (-(3 / 2) * c) * (q ^ p.1.natAbs * q ^ p.2.natAbs)
  have hq_norm_sum : Summable fun m : ℤ ↦ ‖q ^ m.natAbs‖ :=
    hq_sum.congr fun m ↦ (Real.norm_of_nonneg (pow_nonneg hq0.le _)).symm
  have hg_sum : Summable g := (summable_mul_of_summable_norm hq_norm_sum hq_norm_sum).mul_left _
  have hg_tsum : ∑' p : ℤ × ℤ, g p =
      Real.exp (-(3 / 2) * c) * (∑' m : ℤ, q ^ m.natAbs) ^ 2 := by
    dsimp [g]; rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hq_norm_sum hq_norm_sum, sq]
  have hfg_le (p : {p : ℤ × ℤ // p ∉ B₁}) : f p.1 ≤ g p.1 := by
    rcases p with ⟨⟨m, n⟩, hmem⟩
    have hmn_ge2 : 2 ≤ m.natAbs ∨ 2 ≤ n.natAbs := by
      simp only [B₁, Finset.mem_product, Finset.mem_Icc, not_and, not_le] at hmem; omega
    have hnat_sq_eq (k : ℤ) : ((k.natAbs : ℝ) ^ 2) = (k : ℝ) ^ 2 := by
      simp
    have hge3 : (3 : ℝ) ≤ (m : ℝ) ^ 2 + m * n + n ^ 2 := by
      have hid1 : (4 : ℝ) * ((m : ℝ) ^ 2 + m * n + n ^ 2) = (2 * m + n) ^ 2 + 3 * n ^ 2 := by
        ring
      have hid2 : (4 : ℝ) * ((m : ℝ) ^ 2 + m * n + n ^ 2) = (2 * n + m) ^ 2 + 3 * m ^ 2 := by
        ring
      rcases hmn_ge2 with hm | hn
      · have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ m.natAbs := by exact_mod_cast hm
          rw [← hnat_sq_eq m]; nlinarith
        nlinarith [sq_nonneg (2 * (n : ℝ) + m)]
      · have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ n.natAbs := by exact_mod_cast hn
          rw [← hnat_sq_eq n]; nlinarith
        nlinarith [sq_nonneg (2 * (m : ℝ) + n)]
    have hnat_le_sq (k : ℤ) : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [← hnat_sq_eq k]; exact_mod_cast Nat.le_self_pow two_ne_zero k.natAbs
    have hge_abs : ((m.natAbs : ℝ) + n.natAbs) / 2 ≤ (m : ℝ) ^ 2 + m * n + n ^ 2 := by
      have hid3 : 2 * ((m : ℝ) ^ 2 + m * n + n ^ 2) = m ^ 2 + n ^ 2 + (m + n) ^ 2 := by ring
      linarith [sq_nonneg ((m : ℝ) + n), hnat_le_sq m, hnat_le_sq n]
    have hg_eq : g (m, n) = Real.exp (-(3 / 2) * c - (c / 4) * (m.natAbs + n.natAbs)) := by
      dsimp [g, q]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hg_eq]; exact Real.exp_le_exp.mpr (by nlinarith)
  have htail_le_g : ∑' p : {p : ℤ × ℤ // p ∉ B₁}, f p.1 ≤ ∑' p : ℤ × ℤ, g p :=
    ((hf_sum.subtype _).tsum_le_tsum hfg_le (hg_sum.subtype _)).trans
      ((hg_sum.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg hq0.le _)))
        (fun _ ↦ le_rfl) hg_sum)
  have htail_lt : ∑' p : {p : ℤ × ℤ // p ∉ B₁}, f p.1 < Real.exp (-c) := by
    have hsq_lt : (∑' m : ℤ, q ^ m.natAbs) ^ 2 < 4 := by
      have hnn : 0 ≤ ∑' m : ℤ, q ^ m.natAbs := tsum_nonneg fun m : ℤ ↦ pow_nonneg hq0.le m.natAbs
      nlinarith
    have hg_lt : ∑' p : ℤ × ℤ, g p < Real.exp (-(3 / 2) * c) * 4 := by
      rw [hg_tsum]; exact mul_lt_mul_of_pos_left hsq_lt (Real.exp_pos _)
    have hexp_lt : Real.exp (-(3 / 2) * c) * 4 < Real.exp (-c) := by
      rw [show -(3 / 2) * c = -c + -(c / 2) by ring, Real.exp_add, mul_assoc]
      nth_rw 2 [Real.exp_neg]
      calc Real.exp (-c) * ((Real.exp (c / 2))⁻¹ * 4)
          < Real.exp (-c) * 1 := by
            refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
            rw [inv_mul_lt_one₀ (Real.exp_pos _)]; linarith [Real.add_one_le_exp (c / 2)]
        _ = Real.exp (-c) := mul_one _
    exact htail_le_g.trans_lt (hg_lt.trans hexp_lt)
  have htri_ub : latticeTheta unitTriangularLattice 10 < 1 + 9 * Real.exp (-c) := by
    rw [htheta_eq, ← hsplit]; linarith
  have hdiff_gt4 : 4 < c - 10 * Real.pi := by
    have h2s3 : (8 : ℝ) / 7 < 2 / Real.sqrt 3 := by
      rw [div_lt_div_iff₀ (by norm_num) hs3_pos]; linarith
    have hc_diff : c - 10 * Real.pi = 10 * Real.pi * (2 / Real.sqrt 3 - 1) := by dsimp [c]; ring
    rw [hc_diff]; nlinarith [Real.pi_gt_three]
  have hexp_diff : 9 / 4 < Real.exp (c - 10 * Real.pi) := by
    linarith [Real.add_one_le_exp (c - 10 * Real.pi)]
  have h9_lt_4 : 9 * Real.exp (-c) < 4 * Real.exp (-10 * Real.pi) := by
    have hmul : 9 / 4 * Real.exp (-c) < Real.exp (c - 10 * Real.pi) * Real.exp (-c) :=
      mul_lt_mul_of_pos_right hexp_diff (Real.exp_pos _)
    rw [← Real.exp_add, show c - 10 * Real.pi + -c = -10 * Real.pi by ring] at hmul; linarith
  linarith

/-- **Unit-covolume sharpness (standard Lean axioms)**: the dilated hexagonal lattice
`2 • unitTriangularLattice` has covolume `4`. -/
theorem covolume_two_smul_unitTriangularLattice :
    covolume ((2 : ℝ) • unitTriangularLattice) = 4 := by
  rw [covolume_smul unitTriangularLattice volume,
    isUnitCovolume_unitTriangularLattice.covolume_eq_one, finrank_euclideanSpace_fin]
  norm_num

/-- **Unit-covolume sharpness (standard Lean axioms)**: `2 • unitTriangularLattice` does not have
  unit
covolume. -/
theorem not_isUnitCovolume_two_smul_unitTriangularLattice :
    ¬ IsUnitCovolume ((2 : ℝ) • unitTriangularLattice) := by
  intro h
  have h1 := h.covolume_eq_one
  rw [covolume_two_smul_unitTriangularLattice] at h1
  norm_num at h1

/-- **Unit-covolume sharpness (standard Lean axioms)**: for every `t > 0`, `2 •
  unitTriangularLattice` has
strictly smaller theta function than `unitTriangularLattice`. -/
theorem latticeTheta_two_smul_unitTriangularLattice_lt {t : ℝ} (ht : 0 < t) :
    latticeTheta ((2 : ℝ) • unitTriangularLattice) t < latticeTheta unitTriangularLattice t := by
  have : NeZero (2 : ℝ) := ⟨two_ne_zero⟩
  have : Nontrivial unitTriangularLattice := Module.nontrivial_of_finrank_pos (by
    rw [ZLattice.rank ℝ unitTriangularLattice, finrank_euclideanSpace_fin]; norm_num)
  have h1 := latticeTheta_eq_one_add_latticeEnergy ((2 : ℝ) • unitTriangularLattice) ht
  have h2 := latticeTheta_eq_one_add_latticeEnergy unitTriangularLattice ht
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hanti : StrictAntiOn (fun r : ℝ ↦ Real.exp (-(Real.pi * t) * r ^ 2)) (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    dsimp only; rw [Real.exp_lt_exp]
    have hrsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.out, hr₂.out]
    nlinarith [hpt]
  have hrank : Module.finrank ℤ unitTriangularLattice ≤ 2 := by
    rw [ZLattice.rank ℝ unitTriangularLattice, finrank_euclideanSpace_fin]
  have hlt := strictAntiOn_latticeEnergy_smul (HasNonnegRadialDecay.exp_neg_mul_sq 2 hpt)
    hanti hrank (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num)
  dsimp only at hlt; rw [one_smul] at hlt
  have hrew : (fun r : ℝ ↦ Real.exp (-Real.pi * r ^ 2 * t)) =
      fun r : ℝ ↦ Real.exp (-(Real.pi * t) * r ^ 2) := by ext r; ring_nf
  rw [hrew] at h1 h2; linarith

/-- **Unit-covolume sharpness (standard Lean axioms)**: for every `s > 2`, `2 •
  unitTriangularLattice` has
strictly smaller Epstein zeta value than `unitTriangularLattice`. -/
theorem epsteinZeta_two_smul_unitTriangularLattice_lt {s : ℝ} (hs : 2 < s) :
    epsteinZeta ((2 : ℝ) • unitTriangularLattice) s < epsteinZeta unitTriangularLattice s := by
  have hpos : 0 < epsteinZeta unitTriangularLattice s :=
    epsteinZeta_pos (by simp) (by simpa using hs)
  have hrpow : (2 : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by linarith))
  rw [epsteinZeta_smul_of_pos unitTriangularLattice (by norm_num) s]; nlinarith

/-- **Scale invariance of `epsteinLJRatio` (standard Lean axioms)**: `2 • unitTriangularLattice` has
  the same
Epstein Lennard–Jones ratio as `unitTriangularLattice`. -/
theorem epsteinLJRatio_two_smul_unitTriangularLattice_eq (α β : ℝ) :
    epsteinLJRatio α β ((2 : ℝ) • unitTriangularLattice) =
      epsteinLJRatio α β unitTriangularLattice :=
  epsteinLJRatio_smul α β unitTriangularLattice two_ne_zero

/-- **Unit-covolume sharpness (standard Lean axioms)**: `2 • unitTriangularLattice` is not isometric
  to
`unitTriangularLattice`. -/
theorem not_isIsometric_two_smul_unitTriangularLattice :
    ¬ IsIsometric ((2 : ℝ) • unitTriangularLattice) unitTriangularLattice := by
  intro h
  have hcov := h.covolume_eq
  rw [covolume_two_smul_unitTriangularLattice,
    isUnitCovolume_unitTriangularLattice.covolume_eq_one] at hcov
  norm_num at hcov

/-- **Ray divergence at `β = 1` (standard Lean axioms)**: along any nonzero lattice vector `q₀ ∈ L`,
  the
positive-ray series `∑ n, ‖(n + 1) q₀‖⁻¹` diverges. -/
theorem not_summable_ray_epsteinZeta_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {q₀ : L} (hq₀ : q₀ ≠ 0) :
    ¬ Summable fun n : ℕ ↦ ‖((((n + 1 : ℕ) : ℤ) • q₀ : L) : E)‖ ^ (-1 : ℝ) := by
  intro hsum
  have hq₀E : (q₀ : E) ≠ 0 := fun h0 ↦ hq₀ (Subtype.ext h0)
  have hnorm_pos : 0 < ‖(q₀ : E)‖ := norm_pos_iff.mpr hq₀E
  have hrew : (fun n : ℕ ↦ ‖((((n + 1 : ℕ) : ℤ) • q₀ : L) : E)‖ ^ (-1 : ℝ)) =
      fun n : ℕ ↦ ‖(q₀ : E)‖⁻¹ * ((n + 1 : ℕ) : ℝ)⁻¹ := by
    ext n
    have hcast : ((((n + 1 : ℕ) : ℤ) • q₀ : L) : E) = ((n + 1 : ℕ) : ℝ) • (q₀ : E) := by
      rw [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
    rw [hcast, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_neg_one,
      mul_inv_rev]
  rw [hrew] at hsum
  have hinv : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ :=
    (hsum.mul_left ‖(q₀ : E)‖).congr fun n ↦ by simp [hnorm_pos.ne']
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hinv)

/-- **Divergence at `β = 1` for nontrivial submodules (standard Lean axioms)**: for any nontrivial
`ℤ`-submodule `L` of a real normed space, the Epstein series at `β = 1` diverges. -/
theorem not_summable_epsteinZeta_one_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : Submodule ℤ E} [Nontrivial L] :
    ¬ Summable fun q : {q : L // q ≠ 0} ↦ ‖(q.1 : E)‖ ^ (-1 : ℝ) := by
  intro hsum
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : L)
  have hq₀E : (q₀ : E) ≠ 0 := fun h0 ↦ hq₀ (Subtype.ext h0)
  let f : ℕ → {q : L // q ≠ 0} := fun n ↦
    ⟨((n + 1 : ℕ) : ℤ) • q₀, fun h0 ↦ by
      have hv : ((n + 1 : ℕ) : ℝ) • (q₀ : E) = 0 := by
        have h1 := congr_arg (fun x : L ↦ (x : E)) h0
        rwa [Submodule.coe_smul, Submodule.coe_zero, ← Int.cast_smul_eq_zsmul ℝ,
          Int.cast_natCast] at h1
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) ((smul_eq_zero.mp hv).resolve_right hq₀E)⟩
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ hn
    have hv : ((n₁ + 1 : ℕ) : ℝ) • (q₀ : E) = ((n₂ + 1 : ℕ) : ℝ) • (q₀ : E) := by
      have h1 := congr_arg (fun x : {q : L // q ≠ 0} ↦ (x.1 : E)) hn
      simpa only [f, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] using h1
    exact Nat.succ.inj (Nat.cast_injective (smul_left_injective ℝ hq₀E hv))
  have hray : Summable fun n : ℕ ↦ ‖((((n + 1 : ℕ) : ℤ) • q₀ : L) : E)‖ ^ (-1 : ℝ) :=
    (hsum.comp_injective hf_inj).congr fun _ ↦ rfl
  exact not_summable_ray_epsteinZeta_one hq₀ hray

/-- **Exponent sharpness for Epstein Dirichlet series (standard Lean axioms)**: for every full
  discrete
planar lattice `L` in a `2`-dimensional real normed space and every `β ≤ 2`, the series
`∑ q ∈ L \ {0}, ‖q‖^(-β)` fails to be summable. -/
theorem not_summable_epsteinZeta_of_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : finrank ℝ E = 2) {β : ℝ} (hβ : β ≤ 2) :
    ¬ Summable fun q : {q : L // q ≠ 0} ↦ ‖(q.1 : E)‖ ^ (-β) := by
  intro hsum_β
  have hfin_ball : {q : L | ‖(q : E)‖ ≤ 1}.Finite := by
    have hfin := Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := (0 : E)) (r := 1))
      L.toAddSubgroup.isClosed_of_discreteTopology
    exact (hfin.preimage Subtype.coe_injective.injOn).subset fun q hq ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hq
  have hsum_2 : Summable fun q : {q : L // q ≠ 0} ↦ ‖(q.1 : E)‖ ^ (-2 : ℝ) := by
    refine Summable.of_norm_bounded_eventually hsum_β ?_
    rw [Filter.eventually_cofinite]
    refine (hfin_ball.preimage Subtype.coe_injective.injOn).subset fun q hq ↦ ?_
    change ‖(q.1 : E)‖ ≤ 1; by_contra! hgt
    have hle : ‖(q.1 : E)‖ ^ (-2 : ℝ) ≤ ‖(q.1 : E)‖ ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
    exact hq (by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ L) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hdim]
  let b : Basis (Fin 2) ℤ L := (Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcard)
  let φ : ℕ × ℕ → {q : L // q ≠ 0} := fun p ↦
    ⟨((p.1 + 1 : ℕ) : ℤ) • b 0 + ((p.2 + 1 : ℕ) : ℤ) • b 1, fun h0 ↦ by
      have hr := congr_arg (fun x : L ↦ b.repr x 0) h0
      simp only [map_add, map_zsmul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Fin.isValue, map_zero,
        Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
        add_zero] at hr
      omega⟩
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ hp
    have h1 := congr_arg (fun x : {q : L // q ≠ 0} ↦ b.repr x.1 0) hp
    have h2 := congr_arg (fun x : {q : L // q ≠ 0} ↦ b.repr x.1 1) hp
    simp only [φ, map_add, map_zsmul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Fin.isValue, Finsupp.single_apply,
      Fin.reduceEq, ↓reduceIte, add_zero, zero_add] at h1 h2
    ext <;> omega
  have hsum_nat : Summable fun p : ℕ × ℕ ↦ ‖((φ p).1 : E)‖ ^ (-2 : ℝ) :=
    hsum_2.comp_injective hφ_inj
  let C : ℝ := ‖((b 0 : L) : E)‖ + ‖((b 1 : L) : E)‖
  have hC_pos : 0 < C := by
    have : 0 < ‖((b 0 : L) : E)‖ := norm_pos_iff.mpr fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
    linarith [norm_nonneg ((b 1 : L) : E)]
  let B : ℕ → Finset (ℕ × ℕ) := fun j ↦
    Finset.Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hB_disj : Set.PairwiseDisjoint (Set.univ : Set ℕ) B := by
    intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp₁ hp₂; simp only [B, Finset.mem_product, Finset.mem_Ico] at hp₁ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hlt; omega
    · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hlt; omega
  have hB_card (j : ℕ) : (B j).card = 2 ^ (2 * j) := by
    dsimp [B]
    rw [Finset.card_product, Nat.card_Ico, pow_succ, show 2 ^ j * 2 - 2 ^ j = 2 ^ j by omega,
      ← pow_add, two_mul]
  have hB_lb (j : ℕ) : (4 * C ^ 2)⁻¹ ≤ ∑ p ∈ B j, ‖((φ p).1 : E)‖ ^ (-2 : ℝ) := by
    have hterm (p : ℕ × ℕ) (hp : p ∈ B j) :
        ((2 ^ (j + 1) : ℝ) * C) ^ (-2 : ℝ) ≤ ‖((φ p).1 : E)‖ ^ (-2 : ℝ) := by
      simp only [B, Finset.mem_product, Finset.mem_Ico] at hp
      have hpos_φ : 0 < ‖((φ p).1 : E)‖ := norm_pos_iff.mpr fun h0 ↦ (φ p).2 (Subtype.ext h0)
      have hcoe : ((φ p).1 : E) =
          ((p.1 + 1 : ℕ) : ℝ) • ((b 0 : L) : E) + ((p.2 + 1 : ℕ) : ℝ) • ((b 1 : L) : E) := by
        change ((((p.1 + 1 : ℕ) : ℤ) • b 0 + ((p.2 + 1 : ℕ) : ℤ) • b 1 : L) : E) = _
        rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
          ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast,
          Int.cast_natCast]
      have hp1 : ((p.1 + 1 : ℕ) : ℝ) ≤ (2 ^ (j + 1) : ℝ) := by exact_mod_cast hp.1.2
      have hp2 : ((p.2 + 1 : ℕ) : ℝ) ≤ (2 ^ (j + 1) : ℝ) := by exact_mod_cast hp.2.2
      have hnorm_le : ‖((φ p).1 : E)‖ ≤ (2 ^ (j + 1) : ℝ) * C := by
        calc ‖((φ p).1 : E)‖
            ≤ ‖((p.1 + 1 : ℕ) : ℝ) • ((b 0 : L) : E)‖ +
                ‖((p.2 + 1 : ℕ) : ℝ) • ((b 1 : L) : E)‖ := by rw [hcoe]; exact norm_add_le _ _
          _ ≤ (2 ^ (j + 1) : ℝ) * ‖((b 0 : L) : E)‖ +
                (2 ^ (j + 1) : ℝ) * ‖((b 1 : L) : E)‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
                  Real.norm_of_nonneg (Nat.cast_nonneg _)]; gcongr
          _ = (2 ^ (j + 1) : ℝ) * C := by dsimp [C]; ring
      exact Real.rpow_le_rpow_of_nonpos hpos_φ hnorm_le (by norm_num)
    have hsum_const : ∑ _p ∈ B j, ((2 ^ (j + 1) : ℝ) * C) ^ (-2 : ℝ) = (4 * C ^ 2)⁻¹ := by
      have hpow_nat : (2 ^ (j + 1)) ^ 2 = 4 * 2 ^ (2 * j) := by ring
      rw [Finset.sum_const, hB_card, nsmul_eq_mul, Real.rpow_neg (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
      norm_cast
      rw [hpow_nat]
      push_cast
      field_simp [hC_pos.ne']
    exact hsum_const ▸ Finset.sum_le_sum hterm
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * C ^ 2) * ∑' p : ℕ × ℕ, ‖((φ p).1 : E)‖ ^ (-2 : ℝ))
  have hN_le : (N : ℝ) * (4 * C ^ 2)⁻¹ ≤ ∑' p : ℕ × ℕ, ‖((φ p).1 : E)‖ ^ (-2 : ℝ) := by
    calc (N : ℝ) * (4 * C ^ 2)⁻¹
        = ∑ _j ∈ Finset.range N, (4 * C ^ 2)⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, ∑ p ∈ B j, ‖((φ p).1 : E)‖ ^ (-2 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hB_lb j
      _ = ∑ p ∈ (Finset.range N).biUnion B, ‖((φ p).1 : E)‖ ^ (-2 : ℝ) :=
          (Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hB_disj trivial trivial hne).symm
      _ ≤ ∑' p : ℕ × ℕ, ‖((φ p).1 : E)‖ ^ (-2 : ℝ) :=
          hsum_nat.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hlt : ∑' p : ℕ × ℕ, ‖((φ p).1 : E)‖ ^ (-2 : ℝ) < (N : ℝ) * (4 * C ^ 2)⁻¹ := by
    rw [lt_mul_inv_iff₀ (by positivity)]; linarith
  linarith

/-- **Theta–Mellin divergence for `β ≤ 2` (standard Lean axioms)**: for every full discrete planar
  lattice
`L` in a `2`-dimensional real inner product space and every `β ≤ 2`, the Mellin integrand
`t ↦ t ^ (β / 2 - 1) * (latticeTheta L t - 1)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_mellin_latticeTheta_of_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]
    [IsZLattice ℝ L] (hdim : finrank ℝ E = 2) {β : ℝ} (hβ : β ≤ 2) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (β / 2 - 1) * (latticeTheta L t - 1)) (Set.Ioi 0) := by
  borelize E
  intro hint
  set c : ℝ := covolume L
  have hc_pos : 0 < c := covolume_pos L volume
  let t₀ : ℝ := min 1 (2 * c)⁻¹
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have hsub : IntegrableOn (fun t : ℝ ↦ t ^ (β / 2 - 1) * (latticeTheta L t - 1))
      (Set.Ioc 0 t₀) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) t₀,
      (2 * c)⁻¹ * t⁻¹ ≤ t ^ (β / 2 - 1) * (latticeTheta L t - 1) := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_le1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
    have ht_lec : t ≤ (2 * c)⁻¹ := ht.2.trans (min_le_right _ _)
    have hpois := latticeTheta_poisson L ht_pos
    rw [hdim, Nat.cast_ofNat, show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hpois
    have hdual_ge : 1 ≤ latticeTheta (dual L) t⁻¹ :=
      one_le_latticeTheta (dual L) (inv_pos.mpr ht_pos)
    have htheta_ge : (c * t)⁻¹ ≤ latticeTheta L t := by
      have h1 : c⁻¹ * t⁻¹ * 1 ≤ c⁻¹ * t⁻¹ * latticeTheta (dual L) t⁻¹ :=
        mul_le_mul_of_nonneg_left hdual_ge (by positivity)
      rw [← hpois, mul_one] at h1
      rwa [mul_inv_rev, mul_comm t⁻¹ c⁻¹]
    have h2ct : 2 * c * t ≤ 1 := by rwa [← le_div_iff₀' (by positivity : 0 < 2 * c), one_div]
    have hsub1 : (2 * c)⁻¹ * t⁻¹ ≤ latticeTheta L t - 1 := by
      have hinv_eq : (c * t)⁻¹ - (2 * c)⁻¹ * t⁻¹ = (2 * c * t)⁻¹ := by
        field_simp [hc_pos.ne', ht_pos.ne']; ring
      have h1_le : 1 ≤ (2 * c * t)⁻¹ := (one_le_inv₀ (by positivity)).mpr h2ct
      linarith
    have hpow_le : t ^ (-1 : ℝ) ≤ t ^ (β / 2 - 2) :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (by linarith)
    calc (2 * c)⁻¹ * t⁻¹
        = (2 * c)⁻¹ * t ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ ≤ (2 * c)⁻¹ * t ^ (β / 2 - 2) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = t ^ (β / 2 - 1) * ((2 * c)⁻¹ * t⁻¹) := by
            rw [← Real.rpow_neg_one t, ← mul_assoc, mul_comm (t ^ (β / 2 - 1)) _,
              mul_assoc, ← Real.rpow_add ht_pos]; congr 2; ring
      _ ≤ t ^ (β / 2 - 1) * (latticeTheta L t - 1) :=
            mul_le_mul_of_nonneg_left hsub1 (Real.rpow_nonneg ht_pos.le _)
  have hint_inv : IntegrableOn (fun t : ℝ ↦ (2 * c)⁻¹ * t⁻¹) (Set.Ioc 0 t₀) := by
    refine hsub.mono' (((continuousOn_const.mul (continuousOn_id.inv₀
      fun (t : ℝ) (ht : t ∈ Set.Ioc 0 t₀) ↦ ht.1.ne')).aestronglyMeasurable) measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr ht.1.le))]
    exact hbound t ht
  have hint_inv' : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 0 t₀) :=
    IntegrableOn.congr_fun (hint_inv.const_mul (2 * c)) (fun t _ ↦ by
      change (2 * c) * ((2 * c)⁻¹ * t⁻¹) = t⁻¹
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * c ≠ 0), one_mul])
      measurableSet_Ioc
  have hI : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 t₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_pos.le).mpr hint_inv'
  rw [intervalIntegrable_inv_iff, Set.mem_uIcc] at hI
  rcases hI with h0 | hmem
  · exact ht₀_pos.ne h0
  · exact hmem (Or.inl ⟨le_rfl, ht₀_pos.le⟩)

/-! ### Optimal scaling parameter and single-lattice Lennard–Jones minimum (standard Lean axioms) -/

/-- The unique minimizing lattice scale
`λ_opt(L) = ((α * a * ζ_L(α)) / (β * b * ζ_L(β))) ^ (1 / (α - β))`
for the generalized Lennard–Jones potential `r ↦ a * r ^ (-α) - b * r ^ (-β)`. -/
noncomputable def planarLJOptScale {E : Type*} [NormedAddCommGroup E] (a b α β : ℝ)
    (L : Submodule ℤ E) : ℝ :=
  ((α * a * epsteinZeta L α) / (β * b * epsteinZeta L β)) ^ (1 / (α - β))

/-- Definitional expansion of `ZLattice.planarLJOptScale`. -/
theorem planarLJOptScale_def {E : Type*} [NormedAddCommGroup E] (a b α β : ℝ)
    (L : Submodule ℤ E) :
    planarLJOptScale a b α β L =
      ((α * a * epsteinZeta L α) / (β * b * epsteinZeta L β)) ^ (1 / (α - β)) :=
  rfl

/-- Strict positivity of `ZLattice.planarLJOptScale` for full lattices in positive dimension. -/
theorem planarLJOptScale_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : 0 < finrank ℝ E) {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : (finrank ℝ E : ℝ) < α) (hβ : (finrank ℝ E : ℝ) < β) :
    0 < planarLJOptScale a b α β L := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Nat.cast_nonneg _) hα
  have hβ_pos : 0 < β := lt_of_le_of_lt (Nat.cast_nonneg _) hβ
  have hZα : 0 < epsteinZeta L α := epsteinZeta_pos hdim hα
  have hZβ : 0 < epsteinZeta L β := epsteinZeta_pos hdim hβ
  rw [planarLJOptScale_def]
  exact Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _

/-- Isometric lattices have identical optimal Lennard–Jones scaling parameters. -/
theorem IsIsometric.planarLJOptScale_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ E} {M : Submodule ℤ F} (h : IsIsometric L M) (a b α β : ℝ) :
    planarLJOptScale a b α β L = planarLJOptScale a b α β M := by
  rw [planarLJOptScale_def, planarLJOptScale_def,
    ZLattice.IsIsometric.epsteinZeta_eq h α, ZLattice.IsIsometric.epsteinZeta_eq h β]

/-- Scaling a lattice by `c ≠ 0` scales `planarLJOptScale` by `|c|⁻¹`. -/
@[simp, grind =]
theorem planarLJOptScale_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α ≠ β)
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    planarLJOptScale a b α β (c • L) = |c|⁻¹ * planarLJOptScale a b α β L := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hbase_nn : 0 ≤ (α * a * epsteinZeta L α) / (β * b * epsteinZeta L β) :=
    div_nonneg (mul_nonneg (mul_nonneg hα ha) (epsteinZeta_nonneg L α))
      (mul_nonneg (mul_nonneg hβ hb) (epsteinZeta_nonneg L β))
  rw [planarLJOptScale_def, planarLJOptScale_def, epsteinZeta_smul L hc α,
    epsteinZeta_smul L hc β]
  have hfrac : (α * a * (|c| ^ (-α) * epsteinZeta L α)) /
        (β * b * (|c| ^ (-β) * epsteinZeta L β)) =
      |c| ^ (-(α - β)) * ((α * a * epsteinZeta L α) / (β * b * epsteinZeta L β)) := by
    have hpow : |c| ^ (-α) / |c| ^ (-β) = |c| ^ (-(α - β)) := by
      rw [← Real.rpow_sub hc_pos]; congr 1; ring
    rw [← hpow]; ring
  rw [hfrac, Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) hbase_nn,
    ← Real.rpow_mul hc_pos.le, neg_mul, mul_one_div_cancel hsub, Real.rpow_neg_one]

private lemma lj_1d_min_eq {A B a b α β : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hβα : β < α) :
    let l₀ : ℝ := ((α * a * A) / (β * b * B)) ^ (1 / (α - β))
    (∀ {l : ℝ}, 0 < l →
      a * l₀ ^ (-α) * A - b * l₀ ^ (-β) * B ≤ a * l ^ (-α) * A - b * l ^ (-β) * B ∧
      (a * l ^ (-α) * A - b * l ^ (-β) * B = a * l₀ ^ (-α) * A - b * l₀ ^ (-β) * B ↔
        l = l₀)) ∧
    a * l₀ ^ (-α) * A - b * l₀ ^ (-β) * B =
      -((α - β) / α) * (β / α) ^ (β / (α - β)) * (b ^ α / a ^ β) ^ (1 / (α - β)) *
        (A ^ β / B ^ α) ^ (-1 / (α - β)) := by
  intro l₀
  have hα : 0 < α := hβ.trans hβα
  have hsub : 0 < α - β := sub_pos.mpr hβα
  have hl₀_pos : 0 < l₀ := Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _
  have hl₀_pow : l₀ ^ (α - β) = (α * a * A) / (β * b * B) := by
    dsimp [l₀]
    rw [← Real.rpow_mul (div_pos (by positivity) (by positivity)).le,
      one_div_mul_cancel hsub.ne', Real.rpow_one]
  have hmatch : a * l₀ ^ (-α) * A = (β / α) * (b * l₀ ^ (-β) * B) := by
    have hpow_div : l₀ ^ (-α) = l₀ ^ (-(α - β)) * l₀ ^ (-β) := by
      rw [← Real.rpow_add hl₀_pos]; congr 1; ring
    have hpow_neg : l₀ ^ (-(α - β)) = (β * b * B) / (α * a * A) := by
      rw [Real.rpow_neg hl₀_pos.le, hl₀_pow, inv_div]
    rw [hpow_div, hpow_neg]; field_simp [hα.ne', ha.ne', hA.ne']
  have hval : a * l₀ ^ (-α) * A - b * l₀ ^ (-β) * B =
      -((α - β) / α) * (β / α) ^ (β / (α - β)) * (b ^ α / a ^ β) ^ (1 / (α - β)) *
        (A ^ β / B ^ α) ^ (-1 / (α - β)) := by
    rw [hmatch]
    have h1 : (β / α) * (b * l₀ ^ (-β) * B) - b * l₀ ^ (-β) * B =
        -((α - β) / α) * b * B * l₀ ^ (-β) := by field_simp [hα.ne']; ring
    have hl₀_negβ : l₀ ^ (-β) =
        (β / α) ^ (β / (α - β)) * (b / a) ^ (β / (α - β)) * (B / A) ^ (β / (α - β)) := by
      dsimp [l₀]
      rw [← Real.rpow_mul (div_pos (by positivity) (by positivity)).le, one_div_mul_eq_div,
        show -β / (α - β) = -(β / (α - β)) by ring,
        Real.rpow_neg (div_pos (by positivity) (by positivity)).le,
        ← Real.inv_rpow (div_pos (by positivity) (by positivity)).le, inv_div]
      have hfrac : (β * b * B) / (α * a * A) = ((β / α) * (b / a)) * (B / A) := by ring
      rw [hfrac, Real.mul_rpow (mul_nonneg (by positivity) (by positivity)) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have hb_eq : b * (b / a) ^ (β / (α - β)) = (b ^ α / a ^ β) ^ (1 / (α - β)) := by
      rw [Real.div_rpow hb.le ha.le,
        Real.div_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ha.le _),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul ha.le,
        show α * (1 / (α - β)) = 1 + β / (α - β) by field_simp [hsub.ne']; ring,
        Real.rpow_add hb, Real.rpow_one, mul_div_assoc']
      congr 2; ring
    have hZ_eq : B * (B / A) ^ (β / (α - β)) = (A ^ β / B ^ α) ^ (-1 / (α - β)) := by
      rw [Real.div_rpow hB.le hA.le,
        Real.div_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _),
        ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le,
        show β * (-1 / (α - β)) = -(β / (α - β)) by ring,
        show α * (-1 / (α - β)) = -(1 + β / (α - β)) by field_simp [hsub.ne']; ring,
        Real.rpow_neg hA.le, Real.rpow_neg hB.le, Real.rpow_add hB, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hB _).ne', (Real.rpow_pos_of_pos hA _).ne']
    rw [h1, hl₀_negβ, ← hb_eq, ← hZ_eq]; ring
  refine ⟨fun {l} hl ↦ ?_, hval⟩
  let K : ℝ := b * l₀ ^ (-β) * B
  have hK : 0 < K := mul_pos (mul_pos hb (Real.rpow_pos_of_pos hl₀_pos _)) hB
  let t : ℝ := l / l₀
  have ht : 0 < t := div_pos hl hl₀_pos
  have hl_eq : l = t * l₀ := (div_mul_cancel₀ l hl₀_pos.ne').symm
  have hdiff : (a * l ^ (-α) * A - b * l ^ (-β) * B) -
        (a * l₀ ^ (-α) * A - b * l₀ ^ (-β) * B) =
      K * ((β / α) * t ^ (-α) + (α - β) / α - t ^ (-β)) := by
    rw [hl_eq, Real.mul_rpow ht.le hl₀_pos.le, Real.mul_rpow ht.le hl₀_pos.le]
    have h1 : a * (t ^ (-α) * l₀ ^ (-α)) * A = t ^ (-α) * (a * l₀ ^ (-α) * A) := by ring
    have h2 : b * (t ^ (-β) * l₀ ^ (-β)) * B = t ^ (-β) * K := by dsimp [K]; ring
    rw [h1, h2, hmatch]
    change t ^ (-α) * ((β / α) * K) - t ^ (-β) * K - ((β / α) * K - K) = _
    field_simp [hα.ne']; ring
  have hw₁ : 0 < β / α := div_pos hβ hα
  have hw₂ : 0 < (α - β) / α := div_pos hsub hα
  have hw : β / α + (α - β) / α = 1 := by field_simp [hα.ne']; ring
  have hp₁ : 0 ≤ t ^ (-α) := Real.rpow_nonneg ht.le _
  have hgm_eq : (t ^ (-α)) ^ (β / α) * (1 : ℝ) ^ ((α - β) / α) = t ^ (-β) := by
    rw [Real.one_rpow, mul_one, ← Real.rpow_mul ht.le]; congr 1; field_simp [hα.ne']
  have hle_am : t ^ (-β) ≤ (β / α) * t ^ (-α) + (α - β) / α := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp₁ zero_le_one hw
    rwa [hgm_eq, mul_one] at hgm
  have hle : a * l₀ ^ (-α) * A - b * l₀ ^ (-β) * B ≤ a * l ^ (-α) * A - b * l ^ (-β) * B := by
    linarith [mul_nonneg hK.le (sub_nonneg.mpr hle_am)]
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hll₀ ↦ by rw [hll₀]⟩⟩
  have hzero : (β / α) * t ^ (-α) + (α - β) / α - t ^ (-β) = 0 := by
    have h0 : K * ((β / α) * t ^ (-α) + (α - β) / α - t ^ (-β)) = 0 := by
      rw [← hdiff, heq, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left hK.ne'
  have hgm_am : (t ^ (-α)) ^ (β / α) * (1 : ℝ) ^ ((α - β) / α) =
      (β / α) * (t ^ (-α)) + ((α - β) / α) * 1 := by rw [hgm_eq, mul_one]; linarith
  have htα : t ^ (-α) = 1 :=
    (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂ hp₁ zero_le_one hw).mp hgm_am
  have ht1 : t = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 1 < t ^ (-α) := by
        rw [Real.rpow_neg ht.le, one_lt_inv₀ (Real.rpow_pos_of_pos ht _)]
        exact Real.rpow_lt_one ht.le hlt hα
      linarith
    · have : t ^ (-α) < 1 := by
        rw [Real.rpow_neg ht.le, inv_lt_one_iff₀]; exact Or.inr (Real.one_lt_rpow hgt hα)
      linarith
  rw [hl_eq, ht1, one_mul]

/-- **standard Lean axioms optimal Lennard–Jones scaling and minimum energy formula**: for any full
  discrete
lattice `L` in a space of dimension `d ≥ 1`, any `d < β < α`, and `a, b > 0`, the dilated
energy `l ↦ latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L)` attains its unique
global minimum on `(0, ∞)` at `l = planarLJOptScale a b α β L`, with the explicit closed form in
terms of `epsteinLJRatio α β L`. -/
theorem latticeEnergy_lennardJones_smul_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
    (hdim : 0 < finrank ℝ E) {a b α β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : (finrank ℝ E : ℝ) < β) (hβα : β < α) :
    (∀ {l : ℝ}, 0 < l →
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
          ((planarLJOptScale a b α β L) • L) ≤
        latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L) ∧
      (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L) =
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
            ((planarLJOptScale a b α β L) • L) ↔
        l = planarLJOptScale a b α β L)) ∧
    latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
        ((planarLJOptScale a b α β L) • L) =
      -((α - β) / α) * (β / α) ^ (β / (α - β)) * (b ^ α / a ^ β) ^ (1 / (α - β)) *
        epsteinLJRatio α β L ^ (-1 / (α - β)) := by
  have hα : (finrank ℝ E : ℝ) < α := hβ.trans hβα
  have hβ_pos : 0 < β := lt_of_le_of_lt (Nat.cast_nonneg _) hβ
  have hl₀_pos : 0 < planarLJOptScale a b α β L := planarLJOptScale_pos hdim ha hb hα hβ
  have heval (l : ℝ) (hl : 0 < l) :
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L) =
        a * l ^ (-α) * epsteinZeta L α - b * l ^ (-β) * epsteinZeta L β := by
    have : NeZero l := ⟨hl.ne'⟩
    rw [latticeEnergy_sub ((summable_epsteinZeta (l • L) hα).mul_left a)
        ((summable_epsteinZeta (l • L) hβ).mul_left b), latticeEnergy_smul, latticeEnergy_smul,
      ← epsteinZeta_def, ← epsteinZeta_def, epsteinZeta_smul_of_pos L hl α,
      epsteinZeta_smul_of_pos L hl β]
    ring
  have h1d := lj_1d_min_eq (epsteinZeta_pos (L := L) hdim hα)
    (epsteinZeta_pos (L := L) hdim hβ) ha hb hβ_pos hβα
  rw [← planarLJOptScale_def, ← epsteinLJRatio_def] at h1d
  refine ⟨fun {l} hl ↦ ?_, ?_⟩
  · rw [heval (planarLJOptScale a b α β L) hl₀_pos, heval l hl]; exact h1d.1 hl
  · rw [heval (planarLJOptScale a b α β L) hl₀_pos]; exact h1d.2

end BaseCasesAndSharpness

/-! ### Montgomery (1988) and Bétermin (2016) Extremal Theorems -/

section PlanarExtremalTheorems

/-- **Montgomery's Minimal Theta Theorem** (Montgomery 1988, *Glasg. Math. J.* 30(1), 75--85):
for every unit-covolume planar lattice `L` in `EuclideanSpace ℝ (Fin 2)` and every `t > 0`,
`latticeTheta unitTriangularLattice t ≤ latticeTheta L t`, with equality only when `L` is
isometric to `unitTriangularLattice`. -/
theorem montgomery_minimal_theta
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) {t : ℝ} (ht : 0 < t) :
    latticeTheta unitTriangularLattice t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta unitTriangularLattice t →
        IsIsometric L unitTriangularLattice) := by
  exact latticeTheta_unitTriangularLattice_le hL ht

/-- **Bétermin's Planar Lennard–Jones Extremal Theorem** (Bétermin 2016, *SIAM J. Math. Anal.*
48(5), 3236--3269): for real exponents `2 < β < α` satisfying `beterminH α < beterminH β` and
every unit-covolume planar lattice `L` in `EuclideanSpace ℝ (Fin 2)`, `unitTriangularLattice`
minimizes the scale-invariant Epstein Lennard–Jones ratio `epsteinLJRatio α β L`, with equality
only when `L` is isometric to `unitTriangularLattice`. -/
theorem betermin_planar_lennardJonesRatio_ge
    {α β : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) :
    epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L ∧
      (epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice →
        IsIsometric L unitTriangularLattice) :=
  epsteinLJRatio_unitTriangularLattice_le hβ hβα hH hL

end PlanarExtremalTheorems

/-! ### Epstein Zeta and Lennard–Jones Consequences -/

section Consequences

private lemma exists_isIsometric_euclideanFinTwo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 2)
    (L : Submodule ℤ E) :
    ∃ L' : Submodule ℤ (EuclideanSpace ℝ (Fin 2)), IsIsometric L L' := by
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := b.repr
  exact ⟨ZLattice.comap ℝ L e.symm.toLinearEquiv.toLinearMap,
    (isIsometric_comap_self L e.symm).symm⟩

/-- Full-equivalence form of Montgomery's minimal theta theorem on `EuclideanSpace ℝ (Fin 2)`. -/
theorem montgomery_minimal_theta_iff
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) {t : ℝ} (ht : 0 < t) :
    latticeTheta unitTriangularLattice t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta unitTriangularLattice t ↔
        IsIsometric L unitTriangularLattice) :=
  let h := montgomery_minimal_theta hL ht
  ⟨h.1, ⟨h.2, fun hiso ↦ ZLattice.IsIsometric.latticeTheta_eq hiso t⟩⟩

/-- Montgomery's minimal theta theorem transported to any `2`-dimensional real inner product
space. -/
theorem montgomery_minimal_theta_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2) {L : Submodule ℤ E} (hL : IsUnitCovolume L)
    {t : ℝ} (ht : 0 < t) :
    latticeTheta unitTriangularLattice t ≤ latticeTheta L t ∧
      (latticeTheta L t = latticeTheta unitTriangularLattice t ↔
        IsIsometric L unitTriangularLattice) := by
  obtain ⟨L', hiso⟩ := exists_isIsometric_euclideanFinTwo hdim L
  have h := montgomery_minimal_theta_iff (ZLattice.IsIsometric.isUnitCovolume hiso hL) ht
  rw [← ZLattice.IsIsometric.latticeTheta_eq hiso t] at h
  exact ⟨h.1, h.2.trans ⟨fun h' ↦ hiso.trans h', fun h' ↦ hiso.symm.trans h'⟩⟩

/-- **Minimal Planar Epstein Zeta Function**: for every unit-covolume lattice `L` in
`EuclideanSpace ℝ (Fin 2)` and every `s > 2`,
`epsteinZeta unitTriangularLattice s ≤ epsteinZeta L s`, with equality if and only if `L` is
isometric to `unitTriangularLattice`. -/
theorem montgomery_epsteinZeta_ge
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L)
    {s : ℝ} (hs : 2 < s) :
    epsteinZeta unitTriangularLattice s ≤ epsteinZeta L s ∧
      (epsteinZeta L s = epsteinZeta unitTriangularLattice s ↔
        IsIsometric L unitTriangularLattice) := by
  have hd : DiscreteTopology L := hL.discreteTopology
  have hs' : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) < s := by simpa using hs
  have hc_pos : 0 < Real.pi ^ (-s / 2) * Real.Gamma (s / 2) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  have hiL := integrableOn_mellin_latticeTheta L hs'
  have hiA := integrableOn_mellin_latticeTheta unitTriangularLattice hs'
  let Δ : ℝ → ℝ :=
    fun t ↦ t ^ (s / 2 - 1) * (latticeTheta L t - latticeTheta unitTriangularLattice t)
  have hint_Δ : IntegrableOn Δ (Set.Ioi 0) := by
    have heq : Δ = fun t ↦ t ^ (s / 2 - 1) * (latticeTheta L t - 1) -
        t ^ (s / 2 - 1) * (latticeTheta unitTriangularLattice t - 1) := by ext t; dsimp [Δ]; ring
    rw [heq]; exact hiL.sub hiA
  have hΔ_int : Real.pi ^ (-s / 2) * Real.Gamma (s / 2) *
      (epsteinZeta L s - epsteinZeta unitTriangularLattice s) = ∫ t in Set.Ioi (0 : ℝ), Δ t := by
    rw [mul_sub, epsteinZeta_eq_mellin_theta (L := L) hs',
      epsteinZeta_eq_mellin_theta (L := unitTriangularLattice) hs', ← integral_sub hiL hiA]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [Δ]; ring
  have hΔ_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Δ t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
      (sub_nonneg.mpr (montgomery_minimal_theta hL ht).1)
  have hge : epsteinZeta unitTriangularLattice s ≤ epsteinZeta L s := by
    have h0 : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), Δ t := setIntegral_nonneg measurableSet_Ioi hΔ_nn
    rw [← hΔ_int] at h0; linarith [nonneg_of_mul_nonneg_right h0 hc_pos]
  refine ⟨hge, ⟨fun heq ↦ ?_, fun hiso ↦ ZLattice.IsIsometric.epsteinZeta_eq hiso s⟩⟩
  have hae_zero : Δ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi hΔ_nn) hint_Δ).mp
      (by rw [← hΔ_int, heq, sub_self, mul_zero])
  have hcont_Δ : ContinuousOn Δ (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      ((continuousOn_latticeTheta L).sub (continuousOn_latticeTheta unitTriangularLattice))
  have hΔ1 : Δ 1 = 0 := by
    by_contra hne
    have hnhds : {t : ℝ | 0 < Δ t} ∈ 𝓝 (1 : ℝ) :=
      (hcont_Δ.continuousAt (isOpen_Ioi.mem_nhds one_pos)).eventually
        (lt_mem_nhds (lt_of_le_of_ne (hΔ_nn 1 one_pos) (Ne.symm hne)))
    have hpos_vol : 0 < volume (Set.Ioi (0 : ℝ) ∩ {t : ℝ | Δ t ≠ 0}) :=
      lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds volume
        (Filter.inter_mem (isOpen_Ioi.mem_nhds one_pos) hnhds))
        (measure_mono fun _ ht ↦ ⟨ht.1, ht.2.ne'⟩)
    exact absurd hae_zero fun h ↦ hpos_vol.ne' (by
      have := ae_iff.mp h
      rw [Measure.restrict_apply' measurableSet_Ioi] at this
      simpa [Set.inter_comm] using this)
  have htheta1 : latticeTheta L 1 = latticeTheta unitTriangularLattice 1 := by
    dsimp [Δ] at hΔ1; rw [Real.one_rpow, one_mul, sub_eq_zero] at hΔ1; exact hΔ1
  exact (montgomery_minimal_theta hL one_pos).2 htheta1

/-- Montgomery's minimal Epstein zeta inequality for unit-covolume lattices in any
`2`-dimensional real inner product space. -/
theorem montgomery_epsteinZeta_ge_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2) {L : Submodule ℤ E} (hL : IsUnitCovolume L) {s : ℝ} (hs : 2 < s) :
    epsteinZeta unitTriangularLattice s ≤ epsteinZeta L s ∧
      (epsteinZeta L s = epsteinZeta unitTriangularLattice s ↔
        IsIsometric L unitTriangularLattice) := by
  obtain ⟨L', hiso⟩ := exists_isIsometric_euclideanFinTwo hdim L
  have h := montgomery_epsteinZeta_ge (ZLattice.IsIsometric.isUnitCovolume hiso hL) hs
  rw [← ZLattice.IsIsometric.epsteinZeta_eq hiso s] at h
  exact ⟨h.1, h.2.trans ⟨fun h' ↦ hiso.trans h', fun h' ↦ hiso.symm.trans h'⟩⟩

/-- **Covolume-normalized minimal Epstein zeta**: for every full discrete lattice `L` in any
`2`-dimensional real inner product space and every `s > 2`,
`epsteinZeta unitTriangularLattice s ≤ covolume L ^ (s / 2) * epsteinZeta L s`, with equality if
and only if `(covolume L ^ (-(2 : ℝ)⁻¹)) • L` is isometric to `unitTriangularLattice`. -/
theorem montgomery_epsteinZeta_covolume_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 2 < s) :
    epsteinZeta unitTriangularLattice s ≤ covolume L ^ (s / 2) * epsteinZeta L s ∧
      (covolume L ^ (s / 2) * epsteinZeta L s = epsteinZeta unitTriangularLattice s ↔
        IsIsometric ((covolume L ^ (-(2 : ℝ)⁻¹)) • L) unitTriangularLattice) := by
  have hcov_pos : 0 < covolume L := covolume_pos L volume
  set c : ℝ := covolume L ^ (-(2 : ℝ)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hcov_pos _
  have hL₁ : IsUnitCovolume (c • L) := by
    have h := isUnitCovolume_covolume_inv_pow_smul L (by omega : 0 < finrank ℝ E)
    simpa [hdim, c] using h
  have hZ : epsteinZeta (c • L) s = covolume L ^ (s / 2) * epsteinZeta L s := by
    rw [epsteinZeta_smul_of_pos L hc_pos s]; congr 1; dsimp [c]
    rw [← Real.rpow_mul hcov_pos.le]; congr 1; ring
  simpa [hZ] using montgomery_epsteinZeta_ge_of_finrank_eq_two hdim hL₁ hs

/-- Full-equivalence form of Bétermin's planar Lennard–Jones extremal theorem on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem betermin_planar_lennardJonesRatio_ge_iff
    {α β : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} (hL : IsUnitCovolume L) :
    epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L ∧
      (epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice ↔
        IsIsometric L unitTriangularLattice) :=
  let h := betermin_planar_lennardJonesRatio_ge hβ hβα hH hL
  ⟨h.1, ⟨h.2, fun hiso ↦ ZLattice.IsIsometric.epsteinLJRatio_eq hiso α β⟩⟩

/-- Bétermin's planar Lennard–Jones extremal theorem for unit-covolume lattices in any
`2`-dimensional real inner product space. -/
theorem betermin_planar_lennardJonesRatio_ge_of_finrank_eq_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : finrank ℝ E = 2)
    {α β : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    {L : Submodule ℤ E} (hL : IsUnitCovolume L) :
    epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L ∧
      (epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice ↔
        IsIsometric L unitTriangularLattice) := by
  obtain ⟨L', hiso⟩ := exists_isIsometric_euclideanFinTwo hdim L
  have h := betermin_planar_lennardJonesRatio_ge_iff hβ hβα hH
    (ZLattice.IsIsometric.isUnitCovolume hiso hL)
  rw [← ZLattice.IsIsometric.epsteinLJRatio_eq hiso α β] at h
  exact ⟨h.1, h.2.trans ⟨fun h' ↦ hiso.trans h', fun h' ↦ hiso.symm.trans h'⟩⟩

/-- **Scale-invariant Bétermin minimality over all full discrete planar lattices**: for every
full discrete lattice `L` in any `2`-dimensional real inner product space,
`epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L`, with equality if and only if
`L` is similar to `unitTriangularLattice` (`∃ c > 0, IsIsometric (c • L) unitTriangularLattice`). -/
theorem betermin_planar_lennardJonesRatio_ge_full {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 2)
    {α β : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L ∧
      (epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice ↔
        ∃ c > (0 : ℝ), IsIsometric (c • L) unitTriangularLattice) := by
  borelize E
  have hcov_pos : 0 < covolume L := covolume_pos L volume
  set c₀ : ℝ := covolume L ^ (-(2 : ℝ)⁻¹)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hcov_pos _
  have hL₁ : IsUnitCovolume (c₀ • L) := by
    have h := isUnitCovolume_covolume_inv_pow_smul L (by omega : 0 < finrank ℝ E)
    simpa [hdim, c₀] using h
  have h := betermin_planar_lennardJonesRatio_ge_of_finrank_eq_two hdim hβ hβα hH hL₁
  rw [epsteinLJRatio_smul α β L hc₀_pos.ne'] at h
  refine ⟨h.1, ⟨fun heq ↦ ⟨c₀, hc₀_pos, h.2.mp heq⟩, ?_⟩⟩
  rintro ⟨c, hc_pos, hiso⟩
  rw [← epsteinLJRatio_smul α β L hc_pos.ne', ZLattice.IsIsometric.epsteinLJRatio_eq hiso α β]

/-- **Minimality of the optimal Lennard–Jones scale on `IsUnitCovolume` lattices**: for
`2 < β < α` with `beterminH α < beterminH β` and `0 < a, 0 < b`, `unitTriangularLattice`
uniquely minimizes `L ↦ planarLJOptScale a b α β L` up to isometry over all unit-covolume
planar lattices in `EuclideanSpace ℝ (Fin 2)`. -/
theorem betermin_planar_optScale_ge
    {α β a b : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    (ha : 0 < a) (hb : 0 < b) {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsUnitCovolume L) :
    planarLJOptScale a b α β unitTriangularLattice ≤ planarLJOptScale a b α β L ∧
      (planarLJOptScale a b α β L = planarLJOptScale a b α β unitTriangularLattice ↔
        IsIsometric L unitTriangularLattice) := by
  have hd : DiscreteTopology L := hL.discreteTopology
  have hz : IsZLattice ℝ L := hL.isZLattice
  have hα : 2 < α := hβ.trans hβα
  have hβ_pos : 0 < β := by linarith
  have hα_pos : 0 < α := by linarith
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hZAβ_pos : 0 < epsteinZeta unitTriangularLattice β :=
    epsteinZeta_pos (by simp) (by simpa using hβ)
  have hZLβ_pos : 0 < epsteinZeta L β := epsteinZeta_pos (by simp) (by simpa using hβ)
  have hZAα_pos : 0 < epsteinZeta unitTriangularLattice α :=
    epsteinZeta_pos (by simp) (by simpa using hα)
  have hZLα_pos : 0 < epsteinZeta L α := epsteinZeta_pos (by simp) (by simpa using hα)
  have hprod_id (M : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
      (hMα : 0 < epsteinZeta M α) (hMβ : 0 < epsteinZeta M β) :
      (epsteinZeta M α / epsteinZeta M β) ^ β =
        epsteinLJRatio α β M * epsteinZeta M β ^ (α - β) := by
    rw [epsteinLJRatio_def, Real.div_rpow hMα.le hMβ.le, Real.rpow_sub hMβ]
    field_simp [(Real.rpow_pos_of_pos hMβ _).ne']
  have he_le := (betermin_planar_lennardJonesRatio_ge_iff hβ hβα hH hL).1
  have hZβ_le := (montgomery_epsteinZeta_ge hL hβ).1
  have hpow_le : epsteinZeta unitTriangularLattice β ^ (α - β) ≤ epsteinZeta L β ^ (α - β) :=
    Real.rpow_le_rpow hZAβ_pos.le hZβ_le hsub_pos.le
  have hmul_le : (epsteinZeta unitTriangularLattice α / epsteinZeta unitTriangularLattice β) ^ β ≤
      (epsteinZeta L α / epsteinZeta L β) ^ β := by
    rw [hprod_id unitTriangularLattice hZAα_pos hZAβ_pos, hprod_id L hZLα_pos hZLβ_pos]
    exact mul_le_mul he_le hpow_le (Real.rpow_nonneg hZAβ_pos.le _) (epsteinLJRatio_nonneg _ _ _)
  have hdiv_le : epsteinZeta unitTriangularLattice α / epsteinZeta unitTriangularLattice β ≤
      epsteinZeta L α / epsteinZeta L β :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) hβ_pos).mp hmul_le
  have hrew (M : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
      α * a * epsteinZeta M α / (β * b * epsteinZeta M β) =
        ((α * a) / (β * b)) * (epsteinZeta M α / epsteinZeta M β) := by ring
  have hopt_le : planarLJOptScale a b α β unitTriangularLattice ≤ planarLJOptScale a b α β L := by
    rw [planarLJOptScale_def, planarLJOptScale_def]
    exact Real.rpow_le_rpow (by positivity) (by
      rw [hrew, hrew]; exact mul_le_mul_of_nonneg_left hdiv_le (by positivity)) (by positivity)
  refine ⟨hopt_le, ⟨fun heq ↦ ?_, fun hiso ↦ ZLattice.IsIsometric.planarLJOptScale_eq hiso a b α β⟩⟩
  have hbase_eq : α * a * epsteinZeta L α / (β * b * epsteinZeta L β) =
      α * a * epsteinZeta unitTriangularLattice α /
        (β * b * epsteinZeta unitTriangularLattice β) := by
    rw [planarLJOptScale_def, planarLJOptScale_def] at heq
    exact (Real.rpow_left_inj (by positivity) (by positivity)
      (one_div_ne_zero hsub_pos.ne')).mp heq
  rw [hrew, hrew] at hbase_eq
  have hdiv_eq : epsteinZeta L α / epsteinZeta L β =
      epsteinZeta unitTriangularLattice α / epsteinZeta unitTriangularLattice β :=
    mul_left_cancel₀ (div_pos (mul_pos hα_pos ha) (mul_pos hβ_pos hb)).ne' hbase_eq
  have hpow_eq : epsteinLJRatio α β L * epsteinZeta L β ^ (α - β) =
      epsteinLJRatio α β unitTriangularLattice * epsteinZeta unitTriangularLattice β ^ (α - β) := by
    rw [← hprod_id L hZLα_pos hZLβ_pos,
      ← hprod_id unitTriangularLattice hZAα_pos hZAβ_pos, hdiv_eq]
  have he_eq : epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice := by
    have hpowA_pos : 0 < epsteinZeta unitTriangularLattice β ^ (α - β) :=
      Real.rpow_pos_of_pos hZAβ_pos _
    by_contra hne
    have hlt : epsteinLJRatio α β unitTriangularLattice < epsteinLJRatio α β L :=
      lt_of_le_of_ne he_le (Ne.symm hne)
    have hstrict := mul_lt_mul hlt hpow_le hpowA_pos (epsteinLJRatio_nonneg _ _ _)
    linarith
  exact (betermin_planar_lennardJonesRatio_ge hβ hβα hH hL).2 he_eq

/-- Minimality of the optimal Lennard–Jones scale `planarLJOptScale` on `IsUnitCovolume`
lattices in any `2`-dimensional real inner product space. -/
theorem betermin_planar_optScale_ge_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2) {α β a b : ℝ} (hβ : 2 < β) (hβα : β < α)
    (hH : beterminH α < beterminH β) (ha : 0 < a) (hb : 0 < b)
    {L : Submodule ℤ E} (hL : IsUnitCovolume L) :
    planarLJOptScale a b α β unitTriangularLattice ≤ planarLJOptScale a b α β L ∧
      (planarLJOptScale a b α β L = planarLJOptScale a b α β unitTriangularLattice ↔
        IsIsometric L unitTriangularLattice) := by
  obtain ⟨L', hiso⟩ := exists_isIsometric_euclideanFinTwo hdim L
  have h := betermin_planar_optScale_ge hβ hβα hH ha hb
    (ZLattice.IsIsometric.isUnitCovolume hiso hL)
  rw [← ZLattice.IsIsometric.planarLJOptScale_eq hiso a b α β] at h
  exact ⟨h.1, h.2.trans ⟨fun h' ↦ hiso.trans h', fun h' ↦ hiso.symm.trans h'⟩⟩

/-- **Global planar Lennard–Jones optimality in arbitrary `2`-dimensional spaces**: for
`2 < β < α` with `beterminH α < beterminH β` and `0 < a, 0 < b`,
`(planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice` uniquely minimizes
`latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M` up to isometry over all full discrete
lattices `M` in any `2`-dimensional real inner product space `E`. -/
theorem betermin_planar_lennardJones_ge_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 2)
    {α β a b : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    (ha : 0 < a) (hb : 0 < b) (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M] :
    latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
        ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ≤
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ∧
      (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M =
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
            ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ↔
        IsIsometric M
          ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice)) := by
  borelize E
  have hα : 2 < α := hβ.trans hβα
  have hβ_pos : 0 < β := by linarith
  have hα_pos : 0 < α := by linarith
  have hsub_pos : 0 < α - β := sub_pos.mpr hβα
  have hcov_pos : 0 < covolume M := covolume_pos M volume
  let μ : ℝ := covolume M ^ ((2 : ℝ)⁻¹)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hcov_pos _
  let L₁ : Submodule ℤ E := μ⁻¹ • M
  have hc_inv : μ⁻¹ = covolume M ^ (-(2 : ℝ)⁻¹) := by dsimp [μ]; rw [← Real.rpow_neg hcov_pos.le]
  have hL₁ : IsUnitCovolume L₁ := by
    have h := isUnitCovolume_covolume_inv_pow_smul M (by omega : 0 < finrank ℝ E)
    simpa [hdim, ← hc_inv] using h
  have hd₁ : DiscreteTopology L₁ := hL₁.discreteTopology
  have hz₁ : IsZLattice ℝ L₁ := hL₁.isZLattice
  have hμ_L₁ : μ • L₁ = M := by
    dsimp [L₁]; rw [smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]
  have hminL₁ := latticeEnergy_lennardJones_smul_ge (L := L₁)
    (by omega : 0 < finrank ℝ E) ha hb (by simpa [hdim] using hβ) hβα
  have hminA := latticeEnergy_lennardJones_smul_ge (L := unitTriangularLattice)
    (by simp : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 2))) ha hb (by simpa using hβ) hβα
  let C : ℝ := ((α - β) / α) * (β / α) ^ (β / (α - β)) * (b ^ α / a ^ β) ^ (1 / (α - β))
  have hC_pos : 0 < C := mul_pos (mul_pos (div_pos hsub_pos hα_pos)
    (Real.rpow_pos_of_pos (div_pos hβ_pos hα_pos) _))
    (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos ha _)) _)
  have he_le_iff := betermin_planar_lennardJonesRatio_ge_of_finrank_eq_two hdim hβ hβα hH hL₁
  have heA_pos : 0 < epsteinLJRatio α β unitTriangularLattice :=
    epsteinLJRatio_pos (by simp) (by simpa using hα) (by simpa using hβ)
  have heL₁_pos : 0 < epsteinLJRatio α β L₁ :=
    epsteinLJRatio_pos (by omega) (by simpa [hdim] using hα) (by simpa [hdim] using hβ)
  have hrpow_le : epsteinLJRatio α β L₁ ^ (-1 / (α - β)) ≤
      epsteinLJRatio α β unitTriangularLattice ^ (-1 / (α - β)) :=
    Real.rpow_le_rpow_of_nonpos heA_pos he_le_iff.1 (by
      rw [neg_div, neg_nonpos]; exact div_nonneg zero_le_one hsub_pos.le)
  have hopt_le : latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
        ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ≤
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
        ((planarLJOptScale a b α β L₁) • L₁) := by
    rw [hminA.2, hminL₁.2]
    simpa [C, neg_mul] using mul_le_mul_of_nonpos_left hrpow_le (neg_nonpos.mpr hC_pos.le)
  have hM_ge : latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
      ((planarLJOptScale a b α β L₁) • L₁) ≤
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M := by
    rw [← hμ_L₁]; exact (hminL₁.1 hμ_pos).1
  refine ⟨hopt_le.trans hM_ge, ⟨fun heq ↦ ?_, fun hiso ↦
    ZLattice.IsIsometric.latticeEnergy_eq hiso (fun r ↦ a * r ^ (-α) - b * r ^ (-β))⟩⟩
  have hopt_eq : latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
        ((planarLJOptScale a b α β L₁) • L₁) =
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
        ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) :=
    le_antisymm (hM_ge.trans heq.le) hopt_le
  have hμ_eq : μ = planarLJOptScale a b α β L₁ :=
    (hminL₁.1 hμ_pos).2.mp (by rw [hμ_L₁, heq, hopt_eq])
  have hrpow_eq : epsteinLJRatio α β L₁ ^ (-1 / (α - β)) =
      epsteinLJRatio α β unitTriangularLattice ^ (-1 / (α - β)) := by
    rw [hminA.2, hminL₁.2] at hopt_eq
    have hC_eq : -C * epsteinLJRatio α β L₁ ^ (-1 / (α - β)) =
        -C * epsteinLJRatio α β unitTriangularLattice ^ (-1 / (α - β)) := by
      simpa [C, neg_mul] using hopt_eq
    exact mul_left_cancel₀ (neg_ne_zero.mpr hC_pos.ne') hC_eq
  have hexp_ne : (-1 : ℝ) / (α - β) ≠ 0 := by
    rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero hsub_pos.ne')
  have hisoL₁ : IsIsometric L₁ unitTriangularLattice :=
    he_le_iff.2.mp ((Real.rpow_left_inj heL₁_pos.le heA_pos.le hexp_ne).mp hrpow_eq)
  rw [← hμ_L₁, hμ_eq, ZLattice.IsIsometric.planarLJOptScale_eq hisoL₁ a b α β]
  exact hisoL₁.smul (planarLJOptScale a b α β unitTriangularLattice)

/-- **Global planar Lennard–Jones optimality on `EuclideanSpace ℝ (Fin 2)`**: for
`2 < β < α` with `beterminH α < beterminH β` and `0 < a, 0 < b`,
`(planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice` uniquely minimizes
`latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M` up to isometry over all full discrete
lattices `M` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem betermin_planar_lennardJones_ge
    {α β a b : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    (ha : 0 < a) (hb : 0 < b) (M : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    [DiscreteTopology M] [IsZLattice ℝ M] :
    latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
        ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ≤
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ∧
      (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M =
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
            ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ↔
        IsIsometric M
          ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice)) :=
  betermin_planar_lennardJones_ge_of_finrank_eq_two finrank_euclideanSpace_fin hβ hβα hH ha hb M

/-- **Optimal scaling, minimum formula, global minimality, and scale rigidity in arbitrary
`2`-dimensional real inner product spaces**: for `2 < β < α`, `beterminH α < beterminH β`, and
`0 < a, 0 < b`:
1. Every full discrete lattice `L` in `E` attains its unique optimal scaling along `l • L` at
   `planarLJOptScale a b α β L` with the explicit closed-form minimum energy;
2. `(planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice` uniquely minimizes
   the Lennard–Jones energy over all full discrete lattices `M` in `E`;
3. `unitTriangularLattice` is the unique minimizer up to isometry of
   `L ↦ planarLJOptScale a b α β L` among all unit-covolume lattices in `E`. -/
theorem betermin_planar_lennardJones_opt_scaling_of_finrank_eq_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : finrank ℝ E = 2)
    {α β a b : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    (ha : 0 < a) (hb : 0 < b) :
    (∀ {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ {l : ℝ}, 0 < l →
        latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
            ((planarLJOptScale a b α β L) • L) ≤
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L) ∧
        (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L) =
            latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
              ((planarLJOptScale a b α β L) • L) ↔
          l = planarLJOptScale a b α β L)) ∧
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
          ((planarLJOptScale a b α β L) • L) =
        -((α - β) / α) * (β / α) ^ (β / (α - β)) * (b ^ α / a ^ β) ^ (1 / (α - β)) *
          epsteinLJRatio α β L ^ (-1 / (α - β))) ∧
    (∀ {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M],
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
          ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ≤
        latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ∧
      (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M =
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
            ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ↔
        IsIsometric M
          ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice))) ∧
    (∀ {L : Submodule ℤ E}, IsUnitCovolume L →
      planarLJOptScale a b α β unitTriangularLattice ≤ planarLJOptScale a b α β L ∧
      (planarLJOptScale a b α β L = planarLJOptScale a b α β unitTriangularLattice ↔
        IsIsometric L unitTriangularLattice)) :=
  ⟨fun {L} _ _ ↦ latticeEnergy_lennardJones_smul_ge (L := L)
      (by omega : 0 < finrank ℝ E) ha hb (by simpa [hdim] using hβ) hβα,
    fun {M} _ _ ↦ betermin_planar_lennardJones_ge_of_finrank_eq_two hdim hβ hβα hH ha hb M,
    fun {L} hL ↦ betermin_planar_optScale_ge_of_finrank_eq_two hdim hβ hβα hH ha hb hL⟩

/-- **Optimal scaling, minimum formula, global minimality, and scale rigidity on
`EuclideanSpace ℝ (Fin 2)`**. -/
theorem betermin_planar_lennardJones_opt_scaling
    {α β a b : ℝ} (hβ : 2 < β) (hβα : β < α) (hH : beterminH α < beterminH β)
    (ha : 0 < a) (hb : 0 < b) :
    (∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ {l : ℝ}, 0 < l →
        latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
            ((planarLJOptScale a b α β L) • L) ≤
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L) ∧
        (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) (l • L) =
            latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
              ((planarLJOptScale a b α β L) • L) ↔
          l = planarLJOptScale a b α β L)) ∧
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
          ((planarLJOptScale a b α β L) • L) =
        -((α - β) / α) * (β / α) ^ (β / (α - β)) * (b ^ α / a ^ β) ^ (1 / (α - β)) *
          epsteinLJRatio α β L ^ (-1 / (α - β))) ∧
    (∀ {M : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology M] [IsZLattice ℝ M],
      latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
          ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ≤
        latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ∧
      (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M =
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
            ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ↔
        IsIsometric M
          ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice))) ∧
    (∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}, IsUnitCovolume L →
      planarLJOptScale a b α β unitTriangularLattice ≤ planarLJOptScale a b α β L ∧
      (planarLJOptScale a b α β L = planarLJOptScale a b α β unitTriangularLattice ↔
        IsIsometric L unitTriangularLattice)) :=
  betermin_planar_lennardJones_opt_scaling_of_finrank_eq_two finrank_euclideanSpace_fin
    hβ hβα hH ha hb

private lemma explicit_exponents_spectral {α β : ℝ}
    (hmem : (α, β) ∈ ([(4, 3), (5, 3), (6, 3), (5, 4), (6, 4), (7, 3)] : List (ℝ × ℝ))) :
    2 < β ∧ β < α ∧ beterminH α < beterminH β := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by norm_num, by norm_num, beterminH_four_lt_three⟩
  · exact ⟨by norm_num, by norm_num, beterminH_five_lt_three⟩
  · exact ⟨by norm_num, by norm_num, beterminH_six_lt_three⟩
  · exact ⟨by norm_num, by norm_num, beterminH_five_lt_four⟩
  · exact ⟨by norm_num, by norm_num, beterminH_six_lt_four⟩
  · exact ⟨by norm_num, by norm_num, beterminH_seven_lt_three⟩

/-- **Explicit low integer exponent pairs in arbitrary `2`-dimensional real inner product
spaces**: for each `(α, β) ∈ [(4, 3), (5, 3), (6, 3), (5, 4), (6, 4), (7, 3)]`,
`unitTriangularLattice` uniquely minimizes `epsteinLJRatio α β` over unit-covolume lattices in
`E`, and `(planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice` uniquely
minimizes `latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))` over all full discrete lattices
in `E`. -/
theorem betermin_planar_explicit_exponents_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : finrank ℝ E = 2) :
    ∀ α β : ℝ,
      (α, β) ∈ ([(4, 3), (5, 3), (6, 3), (5, 4), (6, 4), (7, 3)] : List (ℝ × ℝ)) →
      (∀ {L : Submodule ℤ E}, IsUnitCovolume L →
        epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L ∧
          (epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice ↔
            IsIsometric L unitTriangularLattice)) ∧
      (∀ {a b : ℝ}, 0 < a → 0 < b →
        ∀ {M : Submodule ℤ E} [DiscreteTopology M] [IsZLattice ℝ M],
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
              ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ≤
            latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ∧
          (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M =
              latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
                ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ↔
            IsIsometric M
              ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice))) := by
  intro α β hmem
  obtain ⟨hβ, hβα, hH⟩ := explicit_exponents_spectral hmem
  exact ⟨fun hL ↦ betermin_planar_lennardJonesRatio_ge_of_finrank_eq_two hdim hβ hβα hH hL,
    fun ha hb M _ _ ↦ betermin_planar_lennardJones_ge_of_finrank_eq_two hdim hβ hβα hH ha hb M⟩

/-- **Explicit low integer exponent pairs on `EuclideanSpace ℝ (Fin 2)`**. -/
theorem betermin_planar_explicit_exponents :
    ∀ α β : ℝ,
      (α, β) ∈ ([(4, 3), (5, 3), (6, 3), (5, 4), (6, 4), (7, 3)] : List (ℝ × ℝ)) →
      (∀ {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}, IsUnitCovolume L →
        epsteinLJRatio α β unitTriangularLattice ≤ epsteinLJRatio α β L ∧
          (epsteinLJRatio α β L = epsteinLJRatio α β unitTriangularLattice ↔
            IsIsometric L unitTriangularLattice)) ∧
      (∀ {a b : ℝ}, 0 < a → 0 < b →
        ∀ {M : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology M] [IsZLattice ℝ M],
          latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
              ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ≤
            latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M ∧
          (latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β)) M =
              latticeEnergy (fun r ↦ a * r ^ (-α) - b * r ^ (-β))
                ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice) ↔
            IsIsometric M
              ((planarLJOptScale a b α β unitTriangularLattice) • unitTriangularLattice))) :=
  betermin_planar_explicit_exponents_of_finrank_eq_two finrank_euclideanSpace_fin

end Consequences

end ZLattice

end
