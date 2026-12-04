module

public import PaperLib.Geometry.Packing.DevelopingCirclePacking
public import PaperLib.Geometry.Packing.PerronPackingRadii

import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation

/-!
# Rigidity and Möbius Uniqueness of Oriented Triangulation Disk Packings

This module proves that every oriented triangulation disk packing
`IsOrientedTriangulationDiskPacking M d_out c r` of a finite triangulation with boundary
`(M, d_out)` is a developing circle packing (`IsDevelopingPacking`) whose hyperbolic radii
`s v = diskParam (c v) (r v)` satisfy `vertexAngleSum M s v = 2 * π` at every interior vertex.
Combining this with uniqueness of Perron hyperbolic packing radii (`hyperbolicPackingRadii_unique`)
and Möbius uniqueness of developing packings (`isDevelopingPacking_unique_mobius`) yields the
Möbius uniqueness part of the Koebe–Andreev–Thurston circle packing theorem.

## Main results

* `PaperLib.CirclePacking.ccwAngle_eq_of_exp_eq`: characterizing `ccwAngle` via exponentials.
* `PaperLib.CirclePacking.sum_ccwAngle_cycle_eq_two_pi`: monotonicity and `2π` angle sum for
  strictly cyclic CCW configurations of nonzero vectors.
* `PaperLib.CirclePacking.isOrientedTriangulationDiskPacking_to_isDevelopingPacking`: every
  oriented triangulation disk packing is a developing packing with interior angle sum `2π`.
* `PaperLib.CirclePacking.koebe_andreev_thurston_mobius_unique`: any two oriented triangulation
  disk packings of `(M, d_out)` differ by a disk Möbius automorphism `diskMobius θ w`.
-/

public section

open SimpleGraph Equiv Equiv.Perm PlanarPacking

namespace PaperLib.CirclePacking

section AngleHelpers

/-- If `unitDir z₂ / unitDir z₁ = exp (θ * I)` with `θ ∈ [0, 2π)`, then
`ccwAngle z₁ z₂ = θ`. -/
lemma ccwAngle_eq_of_exp_eq {z₁ z₂ : ℂ} {θ : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (h0 : 0 ≤ θ) (h2pi : θ < 2 * Real.pi)
    (hexp : unitDir z₂ / unitDir z₁ = Complex.exp ((θ : ℂ) * Complex.I)) :
    ccwAngle z₁ z₂ = θ := by
  have h1 := unitDir_div_eq_exp_ccwAngle hz₁ hz₂
  rw [hexp] at h1
  set δ := ccwAngle z₁ z₂ - θ
  have hsub1 : Complex.exp ((δ : ℂ) * Complex.I) = 1 := by
    have heq : ((δ : ℂ) * Complex.I) =
        (ccwAngle z₁ z₂ : ℂ) * Complex.I - (θ : ℂ) * Complex.I := by
      dsimp only [δ]; push_cast; ring
    rw [heq, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
  have hcos : Real.cos δ = 1 := by
    have := congrArg Complex.re hsub1
    rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
  have hsin_sq : Real.sin (δ / 2) ^ 2 = 0 := by
    have h2 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have := Real.cos_two_mul' (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (δ / 2)
      linarith
    linarith
  have hsin0 : Real.sin (δ / 2) = 0 := sq_eq_zero_iff.mp hsin_sq
  have hlo : -Real.pi < δ / 2 := by linarith [ccwAngle_nonneg z₁ z₂]
  have hhi : δ / 2 < Real.pi := by linarith [ccwAngle_lt_two_pi z₁ z₂]
  have hδ0 : δ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < Real.sin (-(δ / 2)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos
      linarith
    · have hpos : 0 < Real.sin (δ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) hhi
      linarith
  linarith

/-- For nonzero complex numbers `z₁, z₂`, `ccwAngle z₁ z₂ = 0` iff
`unitDir z₁ = unitDir z₂`. -/
lemma ccwAngle_eq_zero_iff_unitDir_eq {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    ccwAngle z₁ z₂ = 0 ↔ unitDir z₁ = unitDir z₂ := by
  constructor
  · intro h
    have hdiv := unitDir_div_eq_exp_ccwAngle hz₁ hz₂
    rw [h] at hdiv
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hdiv
    exact ((div_eq_one_iff_eq (unitDir_ne_zero z₁)).mp hdiv).symm
  · intro h
    refine ccwAngle_eq_of_exp_eq hz₁ hz₂ le_rfl (by linarith [Real.pi_pos]) ?_
    rw [h, div_self (unitDir_ne_zero z₂)]
    simp

/-- If `ccwAngle z₀ z₁ < ccwAngle z₀ z₂`, then
`ccwAngle z₁ z₂ = ccwAngle z₀ z₂ - ccwAngle z₀ z₁`. -/
lemma ccwAngle_sub_eq {z₀ z₁ z₂ : ℂ} (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) (hlt : ccwAngle z₀ z₁ < ccwAngle z₀ z₂) :
    ccwAngle z₁ z₂ = ccwAngle z₀ z₂ - ccwAngle z₀ z₁ := by
  have h01 := unitDir_div_eq_exp_ccwAngle hz₀ hz₁
  have h02 := unitDir_div_eq_exp_ccwAngle hz₀ hz₂
  have h12 : unitDir z₂ / unitDir z₁ =
      Complex.exp (((ccwAngle z₀ z₂ - ccwAngle z₀ z₁ : ℝ) : ℂ) * Complex.I) := by
    have hu0 : unitDir z₀ ≠ 0 := unitDir_ne_zero z₀
    have hu1 : unitDir z₁ ≠ 0 := unitDir_ne_zero z₁
    have hdiv : unitDir z₂ / unitDir z₁ =
        (unitDir z₂ / unitDir z₀) / (unitDir z₁ / unitDir z₀) := by
      field_simp
    rw [hdiv, h02, h01, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  refine ccwAngle_eq_of_exp_eq hz₁ hz₂ (by linarith) ?_ h12
  linarith [ccwAngle_nonneg z₀ z₁, ccwAngle_lt_two_pi z₀ z₂]

/-- If `unitDir z₁ ≠ unitDir z₀`, then `ccwAngle z₁ z₀ = 2π - ccwAngle z₀ z₁`. -/
lemma ccwAngle_rev_eq {z₀ z₁ : ℂ} (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hne : unitDir z₀ ≠ unitDir z₁) :
    ccwAngle z₁ z₀ = 2 * Real.pi - ccwAngle z₀ z₁ := by
  have hpos : 0 < ccwAngle z₀ z₁ :=
    lt_of_le_of_ne (ccwAngle_nonneg z₀ z₁)
      (fun h ↦ hne ((ccwAngle_eq_zero_iff_unitDir_eq hz₀ hz₁).mp h.symm))
  have hlt : ccwAngle z₀ z₁ < 2 * Real.pi := ccwAngle_lt_two_pi z₀ z₁
  have h01 := unitDir_div_eq_exp_ccwAngle hz₀ hz₁
  have h10 : unitDir z₀ / unitDir z₁ =
      Complex.exp (((2 * Real.pi - ccwAngle z₀ z₁ : ℝ) : ℂ) * Complex.I) := by
    have hinv : unitDir z₀ / unitDir z₁ = (unitDir z₁ / unitDir z₀)⁻¹ := by
      rw [inv_div]
    rw [hinv, h01, ← Complex.exp_neg]
    have h2pi : Complex.exp ((2 * Real.pi : ℂ) * Complex.I) = 1 :=
      Complex.exp_two_pi_mul_I
    calc Complex.exp (-((ccwAngle z₀ z₁ : ℂ) * Complex.I))
        = Complex.exp ((2 * Real.pi : ℂ) * Complex.I) *
            Complex.exp (-((ccwAngle z₀ z₁ : ℂ) * Complex.I)) := by rw [h2pi, one_mul]
      _ = Complex.exp (((2 * Real.pi - ccwAngle z₀ z₁ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
  exact ccwAngle_eq_of_exp_eq hz₁ hz₀ (by linarith) (by linarith) h10

/-- For nonzero `z₁, z₂ : ℂ`, `0 < (starRingEnd ℂ z₁ * z₂).im` iff
`0 < ccwAngle z₁ z₂ ∧ ccwAngle z₁ z₂ < π`. -/
lemma im_conj_mul_pos_iff_ccwAngle_lt_pi {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ≠ 0) :
    0 < (starRingEnd ℂ z₁ * z₂).im ↔
      0 < ccwAngle z₁ z₂ ∧ ccwAngle z₁ z₂ < Real.pi := by
  have hdiv := unitDir_div_eq_exp_ccwAngle hz₁ hz₂
  have hstar : starRingEnd ℂ z₁ * z₂ =
      ((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ) *
        Complex.exp ((ccwAngle z₁ z₂ : ℂ) * Complex.I) := by
    rw [← hdiv]
    have hu1 : unitDir z₁ = z₁ / (‖z₁‖ : ℂ) := by
      rw [unitDir_def, ite_eq_right (fun h ↦ absurd h hz₁)]
    have hu2 : unitDir z₂ = z₂ / (‖z₂‖ : ℂ) := by
      rw [unitDir_def, ite_eq_right (fun h ↦ absurd h hz₂)]
    have hn1 : (‖z₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz₁
    have hn2 : (‖z₂‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz₂
    have hmul : starRingEnd ℂ z₁ * z₁ = (‖z₁‖ : ℂ) ^ 2 := by
      have h := Complex.mul_conj z₁
      rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at h
      exact h
    rw [hu1, hu2]
    push_cast
    rw [div_div_div_comm]
    field_simp [hn1, hn2, hz₁]
    exact hmul
  have him : (starRingEnd ℂ z₁ * z₂).im =
      ‖z₁‖ * ‖z₂‖ * Real.sin (ccwAngle z₁ z₂) := by
    rw [hstar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  rw [him]
  have hprod : 0 < ‖z₁‖ * ‖z₂‖ :=
    mul_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hz₂)
  rw [mul_pos_iff_of_pos_left hprod]
  have h0 := ccwAngle_nonneg z₁ z₂
  have h2pi := ccwAngle_lt_two_pi z₁ z₂
  constructor
  · intro hsin
    have hpos : 0 < ccwAngle z₁ z₂ := by
      refine lt_of_le_of_ne h0 fun h ↦ ?_
      rw [← h, Real.sin_zero] at hsin
      linarith
    have hlt : ccwAngle z₁ z₂ < Real.pi := by
      by_contra hge
      push Not at hge
      have hneg : Real.sin (ccwAngle z₁ z₂) = -Real.sin (ccwAngle z₁ z₂ - Real.pi) := by
        rw [Real.sin_sub_pi]; ring
      have hnn : 0 ≤ Real.sin (ccwAngle z₁ z₂ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    exact ⟨hpos, hlt⟩
  · rintro ⟨hpos, hlt⟩
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

/-- For a finite cyclic configuration `z : Fin k → ℂ` (`k ≥ 2`) of nonzero vectors with
pairwise distinct directions satisfying strict cyclic CCW ordering, the angles from `z 0`
are strictly increasing on `1, ..., k - 1`, and the consecutive CCW angles sum to `2π`. -/
lemma sum_ccwAngle_cycle_eq_two_pi {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℂ)
    (hne0 : ∀ j : Fin k, z j ≠ 0)
    (hdir : Function.Injective (fun j : Fin k ↦ unitDir (z j)))
    (hccw : ∀ (j j' : Fin k), j' ≠ j → j' ≠ ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ →
      ccwAngle (z j) (z ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) < ccwAngle (z j) (z j')) :
    (∀ (a b : Fin k), 0 < a.1 → a.1 < b.1 →
      ccwAngle (z ⟨0, by omega⟩) (z a) < ccwAngle (z ⟨0, by omega⟩) (z b)) ∧
    ∑ j : Fin k, ccwAngle (z j) (z ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) =
      2 * Real.pi := by
  let z0 : Fin k := ⟨0, by omega⟩
  have hmono : ∀ a : ℕ, ∀ (ha0 : 0 < a) (hak : a < k), ∀ b : Fin k, a < b.1 →
      ccwAngle (z z0) (z ⟨a, hak⟩) < ccwAngle (z z0) (z b) := by
    intro a
    induction a with
    | zero => intro ha0; omega
    | succ m ih =>
      intro _ hmk b hmb
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨1, hmk⟩ := by
          ext; simp [Nat.mod_eq_of_lt hmk]
        have hb0 : b ≠ z0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [z0] at this; omega
        have hb1 : b ≠ ⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun h ↦ by
          rw [h1] at h; have := congrArg Fin.val h; dsimp at this; omega
        have := hccw z0 b hb0 hb1
        rwa [h1] at this
      · have hm_pos : 0 < m := by omega
        have hmk' : m < k := by omega
        have h_m_s : ccwAngle (z z0) (z ⟨m, hmk'⟩) < ccwAngle (z z0) (z ⟨m + 1, hmk⟩) :=
          ih hm_pos hmk' ⟨m + 1, hmk⟩ (by simp)
        have h_m_b : ccwAngle (z z0) (z ⟨m, hmk'⟩) < ccwAngle (z z0) (z b) :=
          ih hm_pos hmk' b (by omega)
        have hnext : (⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨m + 1, hmk⟩ := by
          ext; simp [Nat.mod_eq_of_lt hmk]
        have hb_ne1 : b ≠ ⟨m, hmk'⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hb_ne2 : b ≠ ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun h ↦ by
          rw [hnext] at h; have := congrArg Fin.val h; dsimp at this; omega
        have hstep := hccw ⟨m, hmk'⟩ b hb_ne1 hb_ne2
        rw [hnext] at hstep
        rw [ccwAngle_sub_eq (hne0 z0) (hne0 ⟨m, hmk'⟩) (hne0 ⟨m + 1, hmk⟩) h_m_s,
            ccwAngle_sub_eq (hne0 z0) (hne0 ⟨m, hmk'⟩) (hne0 b) h_m_b] at hstep
        linarith
  refine ⟨fun a b ha hab ↦ hmono a.1 ha a.2 b hab, ?_⟩
  let φ : ℕ → ℝ := fun i ↦
    if h : i < k then ccwAngle (z z0) (z ⟨i, h⟩) else 2 * Real.pi
  have hterm : ∀ j : Fin k,
      ccwAngle (z j) (z ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) =
        φ (j.1 + 1) - φ j.1 := by
    intro j
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = z0 := Fin.ext hj0
      have h1k : 1 < k := by omega
      have hmod : (j.1 + 1) % k = 1 := by rw [hj0]; exact Nat.mod_eq_of_lt h1k
      have hnext : (⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨1, h1k⟩ :=
        Fin.ext hmod
      rw [hnext]
      simp only [φ, hj0, Nat.zero_add, dite_eq_left, show 0 < k by omega, h1k]
      have hzero : ccwAngle (z z0) (z z0) = 0 :=
        (ccwAngle_eq_zero_iff_unitDir_eq (hne0 z0) (hne0 z0)).mpr rfl
      rw [hj_eq, show (⟨0, by omega⟩ : Fin k) = z0 from rfl, hzero, sub_zero]
    · by_cases hjl : j.1 + 1 < k
      · have hmod : (j.1 + 1) % k = j.1 + 1 := Nat.mod_eq_of_lt hjl
        have hnext : (⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.1 + 1, hjl⟩ :=
          Fin.ext hmod
        rw [hnext]
        simp only [φ, dite_eq_left, hjl, j.2]
        have hlt := hmono j.1 (by omega) j.2 ⟨j.1 + 1, hjl⟩ (by simp)
        exact ccwAngle_sub_eq (hne0 z0) (hne0 j) (hne0 ⟨j.1 + 1, hjl⟩) hlt
      · have hj_last : j.1 + 1 = k := by omega
        have hmod : (j.1 + 1) % k = 0 := by rw [hj_last, Nat.mod_self]
        have hnext : (⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = z0 := Fin.ext hmod
        rw [hnext]
        simp only [φ, hjl, dite_eq_left, j.2]
        have hne : unitDir (z z0) ≠ unitDir (z j) := fun heq ↦
          hj0 (congrArg Fin.val (hdir heq)).symm
        exact ccwAngle_rev_eq (hne0 z0) (hne0 j) hne
  have hsum : ∑ j : Fin k, ccwAngle (z j) (z ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) =
      ∑ j ∈ Finset.range k, (φ (j + 1) - φ j) := by
    calc ∑ j : Fin k, ccwAngle (z j) (z ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
        = ∑ j : Fin k, (φ (j.1 + 1) - φ j.1) := Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ∑ j ∈ Finset.range k, (φ (j + 1) - φ j) :=
          Fin.sum_univ_eq_sum_range (fun i ↦ φ (i + 1) - φ i) k
  rw [hsum, Finset.sum_range_sub φ k]
  have hφk : φ k = 2 * Real.pi := by simp [φ]
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [dite_eq_left (by omega)]
    exact (ccwAngle_eq_zero_iff_unitDir_eq (hne0 z0) (hne0 z0)).mpr rfl
  rw [hφk, hφ0, sub_zero]

end AngleHelpers

section InteriorAngleBound

/-- At every interior vertex `v` of an oriented triangulation disk packing, the CCW angle between
consecutive neighbors in `M.rot` is strictly less than `π`. -/
private lemma ccwAngle_lt_pi_of_interior_rot {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {c : V → ℂ} {r : V → ℝ}
    (hT : IsTriangulationWithBoundary M d_out)
    (hp : IsOrientedTriangulationDiskPacking M d_out c r)
    (d : G.Dart) (hv_int : ¬ onOuter M d_out d.fst) :
    ccwAngle (c d.snd - c d.fst) (c (M.rot d).snd - c d.fst) < Real.pi := by
  let _ := Fintype.ofFinite V
  let _ := Classical.decEq V
  set v := d.fst
  have hnot_symm : ¬ M.SameFace d.symm d_out := by
    intro hsf
    have hstep : M.SameFace d.symm (M.facePerm d.symm) := ⟨1, by rw [zpow_one]⟩
    have hsf' : M.SameFace d_out (M.facePerm d.symm) := hsf.symm.trans hstep
    exact hv_int ⟨M.facePerm d.symm, hsf', by rw [M.facePerm_fst]; rfl⟩
  have hadj_rot : G.Adj d.snd (M.rot d).snd := (inner_adj_rot_snd hT hnot_symm).1
  have hadj1 : G.Adj v d.snd := d.adj
  have hadj2 : G.Adj v (M.rot d).snd := by
    have := (M.rot d).adj; rwa [M.rot_fst] at this
  have htan01 : dist (c v) (c d.snd) = r v + r d.snd := hp.dist_eq_add_r_of_adj hadj1
  have htan12 : dist (c d.snd) (c (M.rot d).snd) = r d.snd + r (M.rot d).snd :=
    hp.dist_eq_add_r_of_adj hadj_rot
  have htan20 : dist (c (M.rot d).snd) (c v) = r (M.rot d).snd + r v :=
    hp.dist_eq_add_r_of_adj hadj2.symm
  have him_ne : (starRingEnd ℂ (c d.snd - c v) * (c (M.rot d).snd - c v)).im ≠ 0 :=
    im_mul_conj_ne_zero_of_tangent_triple (hp.r_pos v) (hp.r_pos d.snd) (hp.r_pos (M.rot d).snd)
      htan01 htan12 htan20
  have hne1 : c d.snd - c v ≠ 0 := by
    rw [dist_eq_norm, norm_sub_rev] at htan01
    exact norm_ne_zero_iff.mp (by linarith [hp.r_pos v, hp.r_pos d.snd])
  have hne2 : c (M.rot d).snd - c v ≠ 0 := by
    rw [dist_eq_norm] at htan20
    exact norm_ne_zero_iff.mp (by linarith [hp.r_pos v, hp.r_pos (M.rot d).snd])
  set θ := ccwAngle (c d.snd - c v) (c (M.rot d).snd - c v)
  have hθ_lt : θ < 2 * Real.pi := ccwAngle_lt_two_pi _ _
  have hθ_ne_pi : θ ≠ Real.pi := by
    intro hpi
    have hdiv := unitDir_div_eq_exp_ccwAngle hne1 hne2
    change unitDir (c (M.rot d).snd - c v) / unitDir (c d.snd - c v) =
      Complex.exp ((θ : ℂ) * Complex.I) at hdiv
    rw [hpi, Complex.exp_pi_mul_I] at hdiv
    have hu : unitDir (c (M.rot d).snd - c v) = -unitDir (c d.snd - c v) := by
      have := (div_eq_iff (unitDir_ne_zero _)).mp hdiv
      simpa using this
    have hsub2 : c (M.rot d).snd - c v =
        -((‖c (M.rot d).snd - c v‖ : ℝ) : ℂ) * unitDir (c d.snd - c v) := by
      calc c (M.rot d).snd - c v
          = (‖c (M.rot d).snd - c v‖ : ℂ) * unitDir (c (M.rot d).snd - c v) :=
              (norm_mul_unitDir _).symm
        _ = -((‖c (M.rot d).snd - c v‖ : ℝ) : ℂ) * unitDir (c d.snd - c v) := by
              rw [hu]; ring
    have hsub1 : c d.snd - c v =
        ((‖c d.snd - c v‖ : ℝ) : ℂ) * unitDir (c d.snd - c v) :=
      (norm_mul_unitDir _).symm
    have hreal : starRingEnd ℂ (c d.snd - c v) * (c (M.rot d).snd - c v) =
        ((-(‖c d.snd - c v‖ * ‖c (M.rot d).snd - c v‖) : ℝ) : ℂ) := by
      conv_lhs => rw [hsub1, hsub2]
      have hcu : starRingEnd ℂ (unitDir (c d.snd - c v)) *
          unitDir (c d.snd - c v) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
      simp only [map_mul, Complex.conj_ofReal]
      push_cast
      calc (‖c d.snd - c v‖ : ℂ) * starRingEnd ℂ (unitDir (c d.snd - c v)) *
            (-(‖c (M.rot d).snd - c v‖ : ℂ) * unitDir (c d.snd - c v))
          = -((‖c d.snd - c v‖ : ℂ) * ‖c (M.rot d).snd - c v‖) *
              (starRingEnd ℂ (unitDir (c d.snd - c v)) * unitDir (c d.snd - c v)) := by ring
        _ = -((‖c d.snd - c v‖ : ℂ) * ‖c (M.rot d).snd - c v‖) := by rw [hcu, mul_one]
    rw [hreal, Complex.ofReal_im] at him_ne
    exact him_ne rfl
  by_contra hge
  push Not at hge
  have hθ_gt_pi : Real.pi < θ := lt_of_le_of_ne hge hθ_ne_pi.symm
  -- Bisector ray direction `e_bis`
  set e_bis : ℂ := unitDir (c d.snd - c v) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have he_norm : ‖e_bis‖ = 1 := by
    rw [norm_mul, norm_unitDir, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Every neighbor `w` of `v` has negative inner product with `e_bis`
  have hnbr_neg : ∀ w : V, G.Adj v w → ((c w - c v) * starRingEnd ℂ e_bis).re < 0 := by
    intro w hadjw
    have htan_w : dist (c v) (c w) = r v + r w := hp.dist_eq_add_r_of_adj hadjw
    have hnw_pos : 0 < ‖c w - c v‖ := by
      rw [dist_eq_norm, norm_sub_rev] at htan_w; linarith [hp.r_pos v, hp.r_pos w]
    have hne_w : c w - c v ≠ 0 := norm_ne_zero_iff.mp hnw_pos.ne'
    let d' : G.Dart := ⟨(v, w), hadjw⟩
    have hdiv_w := unitDir_div_eq_exp_ccwAngle hne1 hne_w
    set ψ := ccwAngle (c d.snd - c v) (c w - c v)
    have hprod_eq : (c w - c v) * starRingEnd ℂ e_bis =
        (‖c w - c v‖ : ℂ) * Complex.exp (((ψ - θ / 2 : ℝ) : ℂ) * Complex.I) := by
      have hcw : c w - c v = (‖c w - c v‖ : ℂ) * unitDir (c w - c v) :=
        (norm_mul_unitDir _).symm
      have huw : unitDir (c w - c v) =
          unitDir (c d.snd - c v) * Complex.exp ((ψ : ℂ) * Complex.I) := by
        have hmul := (div_eq_iff (unitDir_ne_zero _)).mp hdiv_w
        rw [mul_comm] at hmul
        exact hmul
      have hconj_e : starRingEnd ℂ e_bis =
          starRingEnd ℂ (unitDir (c d.snd - c v)) *
            Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
        dsimp only [e_bis]
        rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; congr 1; ring
      have hcu : unitDir (c d.snd - c v) * starRingEnd ℂ (unitDir (c d.snd - c v)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
      conv_lhs => rw [hcw, huw, hconj_e]
      calc (‖c w - c v‖ : ℂ) *
            (unitDir (c d.snd - c v) * Complex.exp ((ψ : ℂ) * Complex.I)) *
            (starRingEnd ℂ (unitDir (c d.snd - c v)) *
              Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)))
          = (‖c w - c v‖ : ℂ) *
              (unitDir (c d.snd - c v) * starRingEnd ℂ (unitDir (c d.snd - c v))) *
              (Complex.exp ((ψ : ℂ) * Complex.I) *
                Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) := by ring
        _ = (‖c w - c v‖ : ℂ) * Complex.exp (((ψ - θ / 2 : ℝ) : ℂ) * Complex.I) := by
              rw [hcu, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring_nf
    have hre_eq : ((c w - c v) * starRingEnd ℂ e_bis).re =
        ‖c w - c v‖ * Real.cos (ψ - θ / 2) := by
      rw [hprod_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    rw [hre_eq]
    refine mul_neg_of_pos_of_neg hnw_pos ?_
    by_cases hd1 : d' = d
    · have hw1 : w = d.snd := congrArg (fun x : G.Dart ↦ x.snd) hd1
      have hψ0 : ψ = 0 := by
        subst hw1
        exact (ccwAngle_eq_zero_iff_unitDir_eq hne1 hne1).mpr rfl
      rw [hψ0, zero_sub, Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    · by_cases hd2 : d' = M.rot d
      · have hw2 : w = (M.rot d).snd := congrArg (fun x : G.Dart ↦ x.snd) hd2
        have hψθ : ψ = θ := by subst hw2; rfl
        rw [hψθ, show θ - θ / 2 = θ / 2 by ring]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      · have hlt_ψ : θ < ψ := hp.rot_ccw (d := d) (d' := d') rfl hd1 hd2
        have hψ_lt : ψ < 2 * Real.pi := ccwAngle_lt_two_pi _ _
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  -- The ray `z t = c v + t * e_bis` never enters `closedBall (c w) (r w)` for `t > 0`
  let z : ℝ → ℂ := fun t ↦ c v + (t : ℂ) * e_bis
  have hcont_z : Continuous z :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hray_miss_nbr : ∀ (t : ℝ), 0 < t → ∀ w : V, G.Adj v w →
      z t ∉ Metric.closedBall (c w) (r w) := by
    intro t ht w hadjw hmem
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    have htan_w : ‖c w - c v‖ = r v + r w := by
      have := hp.dist_eq_add_r_of_adj hadjw; rwa [dist_eq_norm, norm_sub_rev] at this
    have hsq : ‖z t - c w‖ ^ 2 =
        t ^ 2 + ‖c w - c v‖ ^ 2 - 2 * t * ((c w - c v) * starRingEnd ℂ e_bis).re := by
      have hsub : z t - c w = (t : ℂ) * e_bis - (c w - c v) := by dsimp [z]; ring
      rw [hsub]
      have h1 : ‖(t : ℂ) * e_bis - (c w - c v)‖ ^ 2 =
          ‖(t : ℂ) * e_bis‖ ^ 2 + ‖c w - c v‖ ^ 2 -
            2 * ((c w - c v) * starRingEnd ℂ ((t : ℂ) * e_bis)).re := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      have h2 : ‖(t : ℂ) * e_bis‖ = |t| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he_norm, mul_one]
      have h3 : ((c w - c v) * starRingEnd ℂ ((t : ℂ) * e_bis)).re =
          t * ((c w - c v) * starRingEnd ℂ e_bis).re := by
        simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
      rw [h1, h2, sq_abs, h3]; ring
    have hneg := hnbr_neg w hadjw
    have hlt_sq : r w ^ 2 < ‖z t - c w‖ ^ 2 := by
      rw [hsq, htan_w]
      nlinarith [hp.r_pos v, hp.r_pos w]
    have hle_sq : ‖z t - c w‖ ^ 2 ≤ r w ^ 2 := by
      nlinarith [norm_nonneg (z t - c w), hp.r_pos w]
    linarith
  -- First hitting time `t*` of `∂𝔻` or another closed disk along the ray `t ≥ r v`
  let S : Set ℝ :=
    {t : ℝ | r v ≤ t ∧
      (1 ≤ ‖z t‖ ∨ ∃ w : V, w ≠ v ∧ z t ∈ Metric.closedBall (c w) (r w))}
  have hS_nonempty : S.Nonempty := by
    refine ⟨2, ?_, Or.inl ?_⟩
    · linarith [hp.r_le_one v]
    · have hnorm_cv : ‖c v‖ < 1 := hp.norm_center_lt_one v
      have htri : ‖(2 : ℂ) * e_bis‖ - ‖c v‖ ≤ ‖z 2‖ := by
        have h := norm_sub_norm_le ((2 : ℂ) * e_bis) (-c v)
        simp only [sub_neg_eq_add, norm_neg, add_comm] at h
        exact h
      have h2e : ‖(2 : ℂ) * e_bis‖ = 2 := by rw [norm_mul, he_norm, mul_one]; norm_num
      linarith
  have hS_bdd : BddBelow S := ⟨r v, fun t ht ↦ ht.1⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {t : ℝ | r v ≤ t} := isClosed_Ici
    have h2 : IsClosed {t : ℝ | 1 ≤ ‖z t‖} :=
      isClosed_le continuous_const hcont_z.norm
    have h3 :
        IsClosed {t : ℝ | ∃ w : V, w ≠ v ∧ z t ∈ Metric.closedBall (c w) (r w)} := by
      have heq : {t : ℝ | ∃ w : V, w ≠ v ∧ z t ∈ Metric.closedBall (c w) (r w)} =
          ⋃ w ∈ (Finset.univ.filter (fun w : V ↦ w ≠ v) : Set V),
            z ⁻¹' Metric.closedBall (c w) (r w) := by
        ext t; simp
      rw [heq]
      exact (Finset.finite_toSet _).isClosed_biUnion fun w _ ↦
        Metric.isClosed_closedBall.preimage hcont_z
    exact h1.inter (h2.union h3)
  set tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have hrv_not_mem : r v ∉ S := by
    rintro ⟨_, h1 | ⟨w, hne, hmem⟩⟩
    · have hlt1 : ‖c v‖ + r v < 1 := hp.interior_in_disk hv_int
      have hnorm_z : ‖z (r v)‖ ≤ ‖c v‖ + r v := by
        calc ‖c v + (r v : ℂ) * e_bis‖
            ≤ ‖c v‖ + ‖(r v : ℂ) * e_bis‖ := norm_add_le _ _
          _ = ‖c v‖ + r v := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp.r_pos v).le, he_norm,
                mul_one]
      linarith
    · by_cases hadjw : G.Adj v w
      · exact hray_miss_nbr (r v) (hp.r_pos v) w hadjw hmem
      · have hgt : r v + r w < dist (c v) (c w) := by
          refine lt_of_le_of_ne (hp.add_r_le_dist hne.symm) fun heq ↦ hadjw ?_
          exact (hp.adj_iff_tangent hne.symm).mpr heq.symm
        have hdz : dist (z (r v)) (c v) = r v := by
          rw [dist_eq_norm]
          simp [z, he_norm, Real.norm_of_nonneg (hp.r_pos v).le]
        have htri := dist_triangle (c v) (z (r v)) (c w)
        rw [_root_.dist_comm (c v) (z (r v)), hdz] at htri
        have hle := Metric.mem_closedBall.mp hmem
        linarith
  have hrv_lt : r v < tstar :=
    lt_of_le_of_ne htstar_mem.1 (fun h ↦ hrv_not_mem (h ▸ htstar_mem))
  -- The open segment `z '' Ioo (r v) tstar` lies in a single interstice component `K`
  have hseg_sub : z '' Set.Ioo (r v) tstar ⊆ packingIntersticeComplement c r := by
    rintro p ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have ht_not : t ∉ S := fun hS ↦ not_le_of_gt ht2 (csInf_le hS_bdd hS)
    have hlt1 : ‖z t‖ < 1 := by
      by_contra hge1; push Not at hge1
      exact ht_not ⟨ht1.le, Or.inl hge1⟩
    rw [mem_packingIntersticeComplement]
    refine ⟨hlt1, fun w ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hmem : z t ∈ Metric.closedBall (c w) (r w) := Metric.mem_closedBall.mpr hle
    by_cases hwv : w = v
    · subst hwv
      rw [dist_eq_norm] at hle
      have hdz : ‖z t - c v‖ = t := by
        simp [z, he_norm, Real.norm_of_nonneg (lt_trans (hp.r_pos v) ht1).le]
      linarith
    · exact ht_not ⟨ht1.le, Or.inr ⟨w, hwv, hmem⟩⟩
  let t0 := (r v + tstar) / 2
  have ht0_mem : t0 ∈ Set.Ioo (r v) tstar :=
    ⟨by dsimp only [t0]; linarith, by dsimp only [t0]; linarith⟩
  let K := connectedComponentIn (packingIntersticeComplement c r) (z t0)
  have hseg_K : z '' Set.Ioo (r v) tstar ⊆ K :=
    (isPreconnected_Ioo.image z hcont_z.continuousOn).subset_connectedComponentIn
      ⟨t0, ht0_mem, rfl⟩ hseg_sub
  have hzt0_mem : z t0 ∈ packingIntersticeComplement c r := hseg_sub ⟨t0, ht0_mem, rfl⟩
  have hz_rv_cl : z (r v) ∈ closure K := by
    have hmem_cl : r v ∈ closure (Set.Ioo (r v) tstar) := by
      rw [closure_Ioo hrv_lt.ne]; exact ⟨le_rfl, hrv_lt.le⟩
    exact closure_mono hseg_K (image_closure_subset_closure_image hcont_z ⟨r v, hmem_cl, rfl⟩)
  have hz_ts_cl : z tstar ∈ closure K := by
    have hmem_cl : tstar ∈ closure (Set.Ioo (r v) tstar) := by
      rw [closure_Ioo hrv_lt.ne]; exact ⟨hrv_lt.le, le_rfl⟩
    exact closure_mono hseg_K (image_closure_subset_closure_image hcont_z ⟨tstar, hmem_cl, rfl⟩)
  have hz_rv_cb : z (r v) ∈ Metric.closedBall (c v) (r v) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [z, he_norm, Real.norm_of_nonneg (hp.r_pos v).le]
  rcases htstar_mem.2 with hnorm_ge | ⟨w, hne, hw_cb⟩
  · have hnorm_le : ‖z tstar‖ ≤ 1 := by
      have hK_le : ∀ p ∈ K, ‖p‖ ≤ 1 := fun p hpK ↦
        (mem_packingIntersticeComplement.mp
          (connectedComponentIn_subset _ _ hpK)).1.le
      have hcl_sub : closure K ⊆ {p : ℂ | ‖p‖ ≤ 1} :=
        closure_minimal hK_le (isClosed_le continuous_norm continuous_const)
      exact hcl_sub hz_ts_cl
    have hts_uc : z tstar ∈ unitCircle := mem_unitCircle.mpr (le_antisymm hnorm_le hnorm_ge)
    exact hv_int (hp.interstice_boundary (z t0) hzt0_mem ⟨z tstar, hz_ts_cl, hts_uc⟩
      ⟨z (r v), hz_rv_cl, hz_rv_cb⟩)
  · have hadjw : G.Adj v w :=
      hp.interstice_adj (z t0) hzt0_mem hne.symm ⟨z (r v), hz_rv_cl, hz_rv_cb⟩
        ⟨z tstar, hz_ts_cl, hw_cb⟩
    exact hray_miss_nbr tstar (lt_trans (hp.r_pos v) hrv_lt) w hadjw hw_cb

end InteriorAngleBound

section HorocycleOrientation

/-- For three pairwise externally tangent horocycles in `𝔻`, positive orientation of their
Euclidean centers coincides with positive orientation of their boundary tangency points
`unitDir cᵢ ∈ ∂𝔻`. -/
lemma horocycle_triple_oriented_iff {c₀ c₁ c₂ : ℂ} {r₀ r₁ r₂ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₀ : ‖c₀‖ + r₀ = 1) (hb₁ : ‖c₁‖ + r₁ = 1) (hb₂ : ‖c₂‖ + r₂ = 1)
    (ht01 : dist c₀ c₁ = r₀ + r₁) (ht12 : dist c₁ c₂ = r₁ + r₂)
    (ht20 : dist c₂ c₀ = r₂ + r₀) :
    IsPosOrientedTriple c₀ c₁ c₂ ↔
      IsPosOrientedTriple (unitDir c₀) (unitDir c₁) (unitDir c₂) := by
  have hr_lt1 : ∀ {a b : ℂ} {ra rb : ℝ}, 0 < ra → 0 < rb → ‖a‖ + ra = 1 →
      ‖b‖ + rb = 1 → dist a b = ra + rb → ra < 1 := by
    intro a b ra rb hra hrb ha hb htab
    by_contra hge; push Not at hge
    have hna : ‖a‖ = 0 := by linarith [norm_nonneg a]
    have ha0 : a = 0 := norm_eq_zero.mp hna
    have hra1 : ra = 1 := by linarith
    rw [ha0, dist_zero_left, hra1] at htab
    linarith
  have ht02 : dist c₀ c₂ = r₀ + r₂ := by rwa [_root_.dist_comm, add_comm] at ht20
  have hr₀1 : r₀ < 1 := hr_lt1 hr₀ hr₁ hb₀ hb₁ ht01
  have hr₁1 : r₁ < 1 := hr_lt1 hr₁ hr₀ hb₁ hb₀ (by rwa [_root_.dist_comm, add_comm])
  have hr₂1 : r₂ < 1 := hr_lt1 hr₂ hr₀ hb₂ hb₀ ht20
  obtain ⟨θ, w, hw, hc0', hr0', hc1', hr1'⟩ :=
    exists_diskMobius_to_canonPair hr₀ hr₁ hb₀.le hb₁.le ht01
  have hs0 : diskParam c₀ r₀ = 0 := (diskParam_eq_zero_iff hr₀ hb₀.le).mpr hb₀
  have hs1 : diskParam c₁ r₁ = 0 := (diskParam_eq_zero_iff hr₁ hb₁.le).mpr hb₁
  have hcr_zero : canonPairRad 0 = 1 / 2 := by
    have hp0 : 0 < canonPairRad 0 := canonPairRad_pos le_rfl zero_lt_one
    have hle0 : canonPairRad 0 ≤ 1 / 2 := canonPairRad_le_half le_rfl
    have hna : ‖((canonPairRad 0 : ℝ) : ℂ)‖ + canonPairRad 0 ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hp0.le]; linarith
    have hdp := diskParam_canonPair_pos le_rfl zero_lt_one
    have heq := (diskParam_eq_zero_iff hp0 hna).mp hdp
    rw [Complex.norm_real, Real.norm_of_nonneg hp0.le] at heq
    linarith
  have hcr0 : canonPairRad (diskParam c₀ r₀) = 1 / 2 := by rw [hs0, hcr_zero]
  have hcr1 : canonPairRad (diskParam c₁ r₁) = 1 / 2 := by rw [hs1, hcr_zero]
  rw [hcr0] at hc0' hr0'
  rw [hcr1] at hc1' hr1'
  set c₂' := diskMobiusCenter θ w c₂ r₂
  set r₂' := diskMobiusRadius w c₂ r₂
  have hr₂'_pos : 0 < r₂' := diskMobiusRadius_pos hw hr₂ hb₂.le
  have hb₂' : ‖c₂'‖ + r₂' = 1 :=
    (diskMobiusCenter_norm_add_radius_eq_one_iff θ hw hr₂.le hb₂.le).mpr hb₂
  have ht02' : dist ((1 / 2 : ℝ) : ℂ) c₂' = 1 / 2 + r₂' := by
    rw [← hc0', ← hr0']
    exact diskMobius_extTangent θ hw hr₀ hr₂ hb₀.le hb₂.le ht02
  have ht12' : dist (-(1 / 2 : ℝ) : ℂ) c₂' = 1 / 2 + r₂' := by
    rw [← hc1', ← hr1']
    exact diskMobius_extTangent θ hw hr₁ hr₂ hb₁.le hb₂.le ht12
  have hb_half : ‖((1 / 2 : ℝ) : ℂ)‖ + (1 / 2 : ℝ) = 1 := by norm_num
  have hr₂'_lt1 : r₂' < 1 :=
    hr_lt1 hr₂'_pos (by norm_num : (0 : ℝ) < 1 / 2) hb₂' hb_half
      (by rw [_root_.dist_comm, add_comm]; exact ht02')
  have hc₂'_norm_pos : 0 < ‖c₂'‖ := by linarith
  have hc₂'_ne : c₂' ≠ 0 := norm_ne_zero_iff.mp hc₂'_norm_pos.ne'
  -- Möbius invariance of center triple orientation
  have hmob_c : IsPosOrientedTriple c₀ c₁ c₂ ↔
      IsPosOrientedTriple ((1 / 2 : ℝ) : ℂ) (-(1 / 2 : ℝ) : ℂ) c₂' := by
    constructor
    · intro h
      have := diskMobius_preserves_isPosOrientedTriple θ hw hr₀ hr₁ hr₂
        hb₀.le hb₁.le hb₂.le ht01 ht12 ht20 h
      rwa [hc0', hc1'] at this
    · intro h
      have hwinv : ‖-rotateComplex θ w‖ < 1 := by rw [norm_neg, norm_rotateComplex]; exact hw
      have h_mob : IsPosOrientedTriple (diskMobiusCenter θ w c₀ r₀)
          (diskMobiusCenter θ w c₁ r₁) c₂' := by rwa [hc0', hc1']
      have h' := diskMobius_preserves_isPosOrientedTriple (-θ) hwinv
        (diskMobiusRadius_pos hw hr₀ hb₀.le) (diskMobiusRadius_pos hw hr₁ hb₁.le) hr₂'_pos
        (diskMobiusCenter_norm_add_radius_le_one θ hw hr₀.le hb₀.le)
        (diskMobiusCenter_norm_add_radius_le_one θ hw hr₁.le hb₁.le) hb₂'.le
        (diskMobius_extTangent θ hw hr₀ hr₁ hb₀.le hb₁.le ht01)
        (diskMobius_extTangent θ hw hr₁ hr₂ hb₁.le hb₂.le ht12)
        (diskMobius_extTangent θ hw hr₂ hr₀ hb₂.le hb₀.le ht20) h_mob
      have h0inv := (diskMobiusCenter_radius_inv_left θ hw hr₀ hb₀.le).1
      have h1inv := (diskMobiusCenter_radius_inv_left θ hw hr₁ hb₁.le).1
      have h2inv := (diskMobiusCenter_radius_inv_left θ hw hr₂ hb₂.le).1
      rwa [h0inv, h1inv, h2inv] at h'
  -- Möbius invariance of unitCircle tangency point orientation
  have hu_ne : ∀ {a b : ℂ} {ra rb : ℝ}, 0 < ra → 0 < rb → ‖a‖ + ra = 1 →
      ‖b‖ + rb = 1 → dist a b = ra + rb → unitDir a ≠ unitDir b := by
    intro a b ra rb hra hrb ha hb htab heq
    have hna : ‖a‖ = 1 - ra := by linarith
    have hnb : ‖b‖ = 1 - rb := by linarith
    have hab : a - b = (((rb - ra : ℝ) : ℂ) * unitDir a) := by
      have ha' : a = ((1 - ra : ℝ) : ℂ) * unitDir a := by
        rw [← hna, norm_mul_unitDir]
      have hb' : b = ((1 - rb : ℝ) : ℂ) * unitDir a := by
        rw [heq, ← hnb, norm_mul_unitDir]
      calc a - b = ((1 - ra : ℝ) : ℂ) * unitDir a - ((1 - rb : ℝ) : ℂ) * unitDir a := by
            rw [← ha', ← hb']
        _ = ((rb - ra : ℝ) : ℂ) * unitDir a := by push_cast; ring
    have hd : dist a b = |rb - ra| := by
      rw [dist_eq_norm, hab, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitDir, mul_one]
    rcases abs_cases (rb - ra) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hmob_u : IsPosOrientedTriple (unitDir c₀) (unitDir c₁) (unitDir c₂) ↔
      IsPosOrientedTriple (1 : ℂ) (-1 : ℂ) (unitDir c₂') := by
    have h := diskMobius_preserves_isPosOrientedTriple_sphere θ hw (a := 0) (r := 1)
      zero_lt_one (by simp)
      (by simp) (by simp) (by simp)
      (hu_ne hr₀ hr₁ hb₀ hb₁ ht01) (hu_ne hr₀ hr₂ hb₀ hb₂ ht02)
      (hu_ne hr₁ hr₂ hb₁ hb₂ ht12)
    rw [diskMobius_unitDir_of_boundary θ hw hr₀ hr₀1 hb₀,
        diskMobius_unitDir_of_boundary θ hw hr₁ hr₁1 hb₁,
        diskMobius_unitDir_of_boundary θ hw hr₂ hr₂1 hb₂,
        hc0', hc1'] at h
    have hu0 : unitDir ((1 / 2 : ℝ) : ℂ) = 1 := by
      rw [unitDir_def, ite_eq_right (fun h' ↦ by norm_num at h')]; norm_num
    have hu1 : unitDir (-(1 / 2 : ℝ) : ℂ) = -1 := by
      rw [unitDir_def, ite_eq_right (fun h' ↦ by norm_num at h')]; norm_num
    rw [hu0, hu1] at h
    exact h.symm
  rw [hmob_c, hmob_u, isPosOrientedTriple_def, isPosOrientedTriple_def]
  have him_c : (starRingEnd ℂ ((-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ)) *
      (c₂' - ((1 / 2 : ℝ) : ℂ))).im = -c₂'.im := by
    have : (-(1 / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = -1 := by norm_num
    rw [this]; simp
  have him_u : (starRingEnd ℂ ((-1 : ℂ) - 1) * (unitDir c₂' - 1)).im =
      -(2 / ‖c₂'‖) * c₂'.im := by
    have hsub : (-1 : ℂ) - 1 = -2 := by norm_num
    have hu2 : (unitDir c₂').im = c₂'.im / ‖c₂'‖ := by
      rw [unitDir_def, ite_eq_right (fun h' ↦ absurd h' hc₂'_ne), Complex.div_ofReal_im]
    rw [hsub]
    simp [hu2]
    ring
  rw [him_c, him_u]
  have hcoef : 0 < 2 / ‖c₂'‖ := div_pos two_pos hc₂'_norm_pos
  constructor <;> intro h <;> nlinarith

/-- If an inner dart `d` (`¬ M.SameFace d.symm d_out`) has all three vertices of its triangle on
the outer face `d_out`, then the oriented triangle `(c d.fst, c d.snd, c (M.rot d).snd)` is
positively oriented. -/
private lemma isPosOrientedTriple_of_all_outer {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {c : V → ℂ} {r : V → ℝ}
    (hT : IsTriangulationWithBoundary M d_out)
    (hp : IsOrientedTriangulationDiskPacking M d_out c r)
    (d : G.Dart) (hinner : ¬ M.SameFace d.symm d_out)
    (h0 : onOuter M d_out d.fst) (h1 : onOuter M d_out d.snd)
    (h2 : onOuter M d_out (M.rot d).snd) :
    IsPosOrientedTriple (c d.fst) (c d.snd) (c (M.rot d).snd) := by
  let _ := Fintype.ofFinite V
  set v₀ := d.fst
  set v₁ := d.snd
  set v₂ := (M.rot d).snd
  have hadj01 : G.Adj v₀ v₁ := d.adj
  have hadj02 : G.Adj v₀ v₂ := by have := (M.rot d).adj; rwa [M.rot_fst] at this
  have hadj12 : G.Adj v₁ v₂ := (inner_adj_rot_snd hT hinner).1
  obtain ⟨b₀, hsf_b0, hb0_fst⟩ := h0
  obtain ⟨m, hm3, hper, hpow_inj, hfst_inj, _, hsame⟩ :=
    M.exists_faceCycle_enum hT.isVertexConnected_two b₀
  let cyc : Fin m → G.Dart := fun i ↦ (M.facePerm ^ i.1) b₀
  have hcyc_sf : ∀ i : Fin m, M.SameFace d_out (cyc i) := fun i ↦
    hsf_b0.trans ((hsame (cyc i)).mpr ⟨i, rfl⟩)
  have hcyc_next : ∀ i : Fin m,
      M.facePerm (cyc i) = cyc ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i
    dsimp only [cyc]
    by_cases hlt : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, pow_succ', Perm.mul_apply]
    · have heq : i.1 + 1 = m := by omega
      have hmod : (i.1 + 1) % m = 0 := by rw [heq, Nat.mod_self]
      rw [hmod, pow_zero, Perm.one_apply]
      calc M.facePerm ((M.facePerm ^ i.1) b₀)
          = (M.facePerm ^ (i.1 + 1)) b₀ := by rw [pow_succ', Perm.mul_apply]
        _ = (M.facePerm ^ m) b₀ := by rw [heq]
        _ = b₀ := hper
  have hcyc_inj : Function.Injective cyc := fun i j hij ↦
    Fin.ext (hpow_inj i.1 j.1 i.2 j.2 hij)
  -- Find indices `i₁, i₂ : Fin m` of `v₁, v₂` on the outer face cycle starting at `b₀`
  obtain ⟨b₁, hsf_b1, hb1_fst⟩ := h1
  obtain ⟨i₁, hi₁⟩ := (hsame b₁).mp (hsf_b0.symm.trans hsf_b1)
  obtain ⟨b₂, hsf_b2, hb2_fst⟩ := h2
  obtain ⟨i₂, hi₂⟩ := (hsame b₂).mp (hsf_b0.symm.trans hsf_b2)
  have hv0_eq : (cyc ⟨0, by omega⟩).fst = v₀ := by simp [cyc, hb0_fst]
  have hv1_eq : (cyc i₁).fst = v₁ := by dsimp only [cyc]; rw [hi₁, hb1_fst]
  have hv2_eq : (cyc i₂).fst = v₂ := by dsimp only [cyc]; rw [hi₂, hb2_fst]
  have hi1_pos : 0 < i₁.1 := by
    by_contra h0'; push Not at h0'
    have heq : i₁ = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    exact hadj01.ne (by rw [← hv0_eq, ← hv1_eq, heq])
  have hi2_pos : 0 < i₂.1 := by
    by_contra h0'; push Not at h0'
    have heq : i₂ = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
    exact hadj02.ne (by rw [← hv0_eq, ← hv2_eq, heq])
  have hi1_ne_i2 : i₁ ≠ i₂ := fun heq ↦
    hadj12.ne (by rw [← hv1_eq, ← hv2_eq, heq])
  -- Prove `i₁.1 < i₂.1` combinatorially via chord splitting
  have hi1_lt_i2 : i₁.1 < i₂.1 := by
    by_cases hsf_d : M.SameFace d_out d
    · have hd_eq_b0 : d = b₀ :=
        M.eq_of_sameFace_of_fst_eq hT.isVertexConnected_two (hsf_d.symm.trans hsf_b0)
          hb0_fst.symm
      have h1_fst : (cyc ⟨1, by omega⟩).fst = v₁ := by
        simp only [cyc, pow_one, M.facePerm_fst, ← hd_eq_b0]; rfl
      have hi1_eq : i₁ = ⟨1, by omega⟩ := hfst_inj (hv1_eq.trans h1_fst.symm)
      have hi1_val : i₁.1 = 1 := congrArg Fin.val hi1_eq
      have hi2_ne1 : i₂.1 ≠ 1 := fun h1' ↦ hi1_ne_i2 (hi1_eq.trans (Fin.ext h1'.symm))
      omega
    · have hnot_d : ¬ M.SameFace b₀ d := fun h ↦ hsf_d (hsf_b0.trans h)
      have hnot_ds : ¬ M.SameFace b₀ d.symm := fun h ↦ hinner ((hsf_b0.trans h).symm)
      obtain ⟨cs⟩ := M.splitAlongChord hT.isVertexConnected_two (hsf_b0.symm.trans hsf_b1)
        hb0_fst hb1_fst hnot_d hnot_ds
      -- Every outer vertex strictly between `0` and `i₁` lies in `cs.V₁ \ cs.V₂`
      have hV1 : ∀ j : ℕ, 1 ≤ j → ∀ hlt : j < i₁.1,
          (cyc ⟨j, lt_trans hlt i₁.2⟩).fst ∈ cs.V₁ ∧
          (cyc ⟨j, lt_trans hlt i₁.2⟩).fst ∉ cs.V₂ := by
        intro j hj1
        induction j with
        | zero => omega
        | succ k ih =>
          intro hlt
          by_cases hk0 : k = 0
          · subst hk0
            have h1_fst : (cyc ⟨1, lt_trans hlt i₁.2⟩).fst = b₀.snd := by
              simp only [cyc, pow_one, M.facePerm_fst]
            rw [h1_fst]
            exact cs.bu_snd_mem
          · have hk_lt : k < i₁.1 := by omega
            obtain ⟨hk1, hk2⟩ := ih (by omega) hk_lt
            have hadj_k : G.Adj (cyc ⟨k, lt_trans hk_lt i₁.2⟩).fst
                (cyc ⟨k + 1, lt_trans hlt i₁.2⟩).fst := by
              have hstep : (cyc ⟨k + 1, lt_trans hlt i₁.2⟩).fst =
                  (cyc ⟨k, lt_trans hk_lt i₁.2⟩).snd := by
                have hfp : M.facePerm (cyc ⟨k, lt_trans hk_lt i₁.2⟩) =
                    cyc ⟨k + 1, lt_trans hlt i₁.2⟩ := by
                  simp only [cyc, pow_succ', Perm.mul_apply]
                rw [← hfp, M.facePerm_fst]
              rw [hstep]; exact (cyc ⟨k, lt_trans hk_lt i₁.2⟩).adj
            have hmem1 : (cyc ⟨k + 1, lt_trans hlt i₁.2⟩).fst ∈ cs.V₁ := by
              rcases cs.adj_subset hadj_k with ⟨_, hmem⟩ | ⟨hmem, _⟩
              · exact hmem
              · exact absurd hmem hk2
            refine ⟨hmem1, fun hmem2 ↦ ?_⟩
            have hinter : (cyc ⟨k + 1, lt_trans hlt i₁.2⟩).fst ∈ cs.V₁ ∩ cs.V₂ :=
              ⟨hmem1, hmem2⟩
            rw [cs.inter_eq] at hinter
            rcases hinter with h0eq | h1eq
            · have : (⟨k + 1, lt_trans hlt i₁.2⟩ : Fin m) = ⟨0, by omega⟩ :=
                hfst_inj (h0eq.trans hv0_eq.symm)
              have := congrArg Fin.val this; dsimp at this; omega
            · have : (⟨k + 1, lt_trans hlt i₁.2⟩ : Fin m) = i₁ :=
                hfst_inj (h1eq.trans hv1_eq.symm)
              have := congrArg Fin.val this; dsimp at this; omega
      -- Meanwhile `v₂ = (M.rot d).snd ∈ cs.V₂` via `cs.inner₂_pow_eq e₂.symm`
      let e₂ : (G.induce cs.V₂).Dart :=
        ⟨(⟨d.fst, cs.e_fst_mem₂⟩, ⟨d.snd, cs.e_snd_mem₂⟩), d.adj⟩
      have hnot_e2 : ¬ cs.M₂.SameFace e₂.symm e₂ := by
        intro hsf
        have hfp : cs.M₂.SameFace (cs.M₂.facePerm e₂) e₂ :=
          cs.M₂.sameFace_symm ⟨1, by rw [zpow_one]⟩
        have hfst : (cs.M₂.facePerm e₂).fst = e₂.symm.fst := by rw [cs.M₂.facePerm_fst]; rfl
        have heq := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ (hfp.trans hsf.symm) hfst
        have hsnd : (cs.M₂.facePerm e₂).snd = e₂.fst := by rw [heq]; rfl
        have hfp2 : cs.M₂.SameFace (cs.M₂.facePerm (cs.M₂.facePerm e₂)) e₂ :=
          cs.M₂.sameFace_symm ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq,
            Perm.mul_apply]⟩
        have hfst2 : (cs.M₂.facePerm (cs.M₂.facePerm e₂)).fst = e₂.fst := by
          rw [cs.M₂.facePerm_fst, hsnd]
        have heq2 := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hfp2 hfst2
        obtain ⟨m₂, hm₂, _, hinj₂, _, _, _⟩ :=
          cs.M₂.exists_faceCycle_enum cs.conn₂ e₂
        have h02 : (2 : ℕ) = 0 := hinj₂ 2 0 (by omega) (by omega)
          (by simpa [sq, Perm.mul_apply] using heq2)
        omega
      have hpow := (cs.inner₂_pow_eq e₂.symm hnot_e2).2 1
      rw [pow_one, pow_one] at hpow
      have hv2_mem2 : v₂ ∈ cs.V₂ := by
        have hsnd_eq : (cs.M₂.facePerm e₂.symm).snd.1 = v₂ := by
          have h1' := congrArg (fun x : G.Dart ↦ x.snd) hpow
          have h2' : dartIncl G cs.V₂ e₂.symm = d.symm := Dart.ext _ _ rfl
          rw [h2'] at h1'
          simpa [PlanarMap.facePerm_def, v₂] using h1'
        rw [← hsnd_eq]
        exact (cs.M₂.facePerm e₂.symm).snd.2
      by_contra hle
      push Not at hle
      have hlt : i₂.1 < i₁.1 := lt_of_le_of_ne hle (fun h ↦ hi1_ne_i2 (Fin.ext h.symm))
      exact (hV1 i₂.1 (by omega) hlt).2 (hv2_eq.symm ▸ hv2_mem2)
  -- Apply `sum_ccwAngle_cycle_eq_two_pi` to `u i = unitDir (c (cyc i).fst)`
  have hb_cyc : ∀ i : Fin m, ‖c (cyc i).fst‖ + r (cyc i).fst = 1 := fun i ↦
    hp.boundary_tangent (v := (cyc i).fst) ⟨cyc i, hcyc_sf i, rfl⟩
  have hu_inj : Function.Injective (fun i : Fin m ↦ unitDir (c (cyc i).fst)) := by
    intro i j heq
    by_contra hne
    have hne_v : (cyc i).fst ≠ (cyc j).fst := fun hv ↦ hne (hfst_inj hv)
    have hni : ‖c (cyc i).fst‖ = 1 - r (cyc i).fst := by linarith [hb_cyc i]
    have hnj : ‖c (cyc j).fst‖ = 1 - r (cyc j).fst := by linarith [hb_cyc j]
    have hsub : c (cyc i).fst - c (cyc j).fst =
        (((r (cyc j).fst - r (cyc i).fst : ℝ) : ℂ) * unitDir (c (cyc i).fst)) := by
      have hi' : c (cyc i).fst = ((1 - r (cyc i).fst : ℝ) : ℂ) * unitDir (c (cyc i).fst) := by
        rw [← hni, norm_mul_unitDir]
      have hj' : c (cyc j).fst = ((1 - r (cyc j).fst : ℝ) : ℂ) * unitDir (c (cyc i).fst) := by
        dsimp only at heq
        rw [heq, ← hnj, norm_mul_unitDir]
      calc c (cyc i).fst - c (cyc j).fst
          = ((1 - r (cyc i).fst : ℝ) : ℂ) * unitDir (c (cyc i).fst) -
              ((1 - r (cyc j).fst : ℝ) : ℂ) * unitDir (c (cyc i).fst) := by
            rw [← hi', ← hj']
        _ = ((r (cyc j).fst - r (cyc i).fst : ℝ) : ℂ) * unitDir (c (cyc i).fst) := by
            push_cast; ring
    have hd : dist (c (cyc i).fst) (c (cyc j).fst) = |r (cyc j).fst - r (cyc i).fst| := by
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitDir, mul_one]
    have hle := hp.add_r_le_dist hne_v
    rw [hd] at hle
    rcases abs_cases (r (cyc j).fst - r (cyc i).fst) with ⟨h', _⟩ | ⟨h', _⟩ <;>
      linarith [hp.r_pos (cyc i).fst, hp.r_pos (cyc j).fst]
  have hu_idem : ∀ z : ℂ, unitDir (unitDir z) = unitDir z := fun z ↦ by
    rw [unitDir_def, ite_eq_right (fun h' ↦ absurd h' (unitDir_ne_zero z)), norm_unitDir]
    simp
  have hmono := (sum_ccwAngle_cycle_eq_two_pi (by omega : 2 ≤ m)
    (fun i : Fin m ↦ unitDir (c (cyc i).fst))
    (fun i ↦ unitDir_ne_zero _)
    (fun i j h ↦ hu_inj (by simpa [hu_idem] using h))
    (fun i i' hne1 hne2 ↦ by
      have h1 : cyc i' ≠ cyc i := fun h ↦ hne1 (hcyc_inj h)
      have h2 : cyc i' ≠ M.facePerm (cyc i) := by
        rw [hcyc_next i]; exact fun h ↦ hne2 (hcyc_inj h)
      simpa [hcyc_next i] using hp.outer_ccw (hcyc_sf i) (hcyc_sf i') h1 h2)).1
  have hlt_ang : ccwAngle (unitDir (c v₀)) (unitDir (c v₁)) <
      ccwAngle (unitDir (c v₀)) (unitDir (c v₂)) := by
    have := hmono i₁ i₂ hi1_pos hi1_lt_i2
    rwa [hv0_eq, hv1_eq, hv2_eq] at this
  have hu_pos : IsPosOrientedTriple (unitDir (c v₀)) (unitDir (c v₁)) (unitDir (c v₂)) := by
    rw [isPosOrientedTriple_iff_ccwAngle_of_sphere (a := 0) (r := 1) zero_lt_one
      (by simp) (by simp) (by simp)
      (fun h ↦ by
        have hEq : (⟨0, by omega⟩ : Fin m) = i₁ := hu_inj (by dsimp; rwa [hv0_eq, hv1_eq])
        have := congrArg Fin.val hEq; dsimp at this; omega)
      (fun h ↦ by
        have hEq : (⟨0, by omega⟩ : Fin m) = i₂ := hu_inj (by dsimp; rwa [hv0_eq, hv2_eq])
        have := congrArg Fin.val hEq; dsimp at this; omega)]
    simpa only [sub_zero] using hlt_ang
  exact (horocycle_triple_oriented_iff (hp.r_pos v₀) (hp.r_pos v₁) (hp.r_pos v₂)
    (by rw [← hv0_eq]; exact hb_cyc ⟨0, by omega⟩)
    (by rw [← hv1_eq]; exact hb_cyc i₁)
    (by rw [← hv2_eq]; exact hb_cyc i₂)
    (hp.dist_eq_add_r_of_adj hadj01)
    (hp.dist_eq_add_r_of_adj hadj12)
    (hp.dist_eq_add_r_of_adj hadj02.symm)).mpr hu_pos

end HorocycleOrientation

section Rigidity

/-- Every oriented triangulation disk packing `(c, r)` of `(M, d_out)` is a developing circle
packing with hyperbolic radii `s v = diskParam (c v) (r v)` satisfying `s v = 0 ↔ onOuter`,
`s v ∈ [0, 1)`, and `vertexAngleSum M s v = 2 * π` at every interior vertex. -/
theorem isOrientedTriangulationDiskPacking_to_isDevelopingPacking
    {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} {c : V → ℂ} {r : V → ℝ}
    (hT : IsTriangulationWithBoundary M d_out)
    (hp : IsOrientedTriangulationDiskPacking M d_out c r) :
    let s : V → ℝ := fun v ↦ diskParam (c v) (r v)
    IsDevelopingPacking M d_out s c r ∧
    (∀ v, 0 ≤ s v) ∧ (∀ v, s v < 1) ∧
    (∀ v, onOuter M d_out v → s v = 0) ∧
    (∀ v, ¬ onOuter M d_out v → 0 < s v) ∧
    (∀ v, ¬ onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi) := by
  let _ := Fintype.ofFinite V
  let _ := Classical.decRel G.Adj
  let _ : Finite G.Dart := M.finite_dart
  intro s
  have hs_nn : ∀ v, 0 ≤ s v := fun v ↦ diskParam_nonneg (hp.r_pos v) (hp.norm_add_r_le_one v)
  have hs_lt1 : ∀ v, s v < 1 := fun v ↦ diskParam_lt_one (hp.r_pos v) (hp.norm_add_r_le_one v)
  have hs_outer : ∀ v, onOuter M d_out v → s v = 0 := fun v hv ↦
    (diskParam_eq_zero_iff (hp.r_pos v) (hp.norm_add_r_le_one v)).mpr (hp.boundary_tangent hv)
  have hs_int : ∀ v, ¬ onOuter M d_out v → 0 < s v := fun v hv ↦
    (diskParam_pos_iff (hp.r_pos v) (hp.norm_add_r_le_one v)).mpr (hp.interior_in_disk hv)
  -- Step 1: every inner triangle `(d.fst, d.snd, (M.rot d).snd)` is positively oriented
  have hpos_inner : ∀ d : G.Dart, ¬ M.SameFace d.symm d_out →
      IsPosOrientedTriple (c d.fst) (c d.snd) (c (M.rot d).snd) := by
    intro d hinner
    have hpos_of_int : ∀ e : G.Dart, ¬ M.SameFace e.symm d_out → ¬ onOuter M d_out e.fst →
        IsPosOrientedTriple (c e.fst) (c e.snd) (c (M.rot e).snd) := by
      intro e he_in he_int
      have hlt_pi := ccwAngle_lt_pi_of_interior_rot hT hp e he_int
      have hadj1 : G.Adj e.fst e.snd := e.adj
      have hadj2 : G.Adj e.fst (M.rot e).snd := by
        have := (M.rot e).adj; rwa [M.rot_fst] at this
      have hadj12 : G.Adj e.snd (M.rot e).snd := (inner_adj_rot_snd hT he_in).1
      have hne1 : c e.snd - c e.fst ≠ 0 := by
        have := hp.dist_eq_add_r_of_adj hadj1; rw [dist_eq_norm, norm_sub_rev] at this
        exact norm_ne_zero_iff.mp (by linarith [hp.r_pos e.fst, hp.r_pos e.snd])
      have hne2 : c (M.rot e).snd - c e.fst ≠ 0 := by
        have := hp.dist_eq_add_r_of_adj hadj2; rw [dist_eq_norm, norm_sub_rev] at this
        exact norm_ne_zero_iff.mp (by linarith [hp.r_pos e.fst, hp.r_pos (M.rot e).snd])
      have him_ne := im_mul_conj_ne_zero_of_tangent_triple (hp.r_pos e.fst) (hp.r_pos e.snd)
        (hp.r_pos (M.rot e).snd) (hp.dist_eq_add_r_of_adj hadj1)
        (hp.dist_eq_add_r_of_adj hadj12) (hp.dist_eq_add_r_of_adj hadj2.symm)
      have hpos_ang : 0 < ccwAngle (c e.snd - c e.fst) (c (M.rot e).snd - c e.fst) := by
        refine lt_of_le_of_ne (ccwAngle_nonneg _ _) fun h0 ↦ him_ne ?_
        have hu := (ccwAngle_eq_zero_iff_unitDir_eq hne1 hne2).mp h0.symm
        have h1 : c e.snd - c e.fst =
            ((‖c e.snd - c e.fst‖ : ℝ) : ℂ) * unitDir (c e.snd - c e.fst) :=
          (norm_mul_unitDir _).symm
        have h2 : c (M.rot e).snd - c e.fst =
            ((‖c (M.rot e).snd - c e.fst‖ : ℝ) : ℂ) * unitDir (c e.snd - c e.fst) := by
          rw [hu]; exact (norm_mul_unitDir _).symm
        have hcu : starRingEnd ℂ (unitDir (c e.snd - c e.fst)) *
            unitDir (c e.snd - c e.fst) = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_unitDir]; norm_num
        have hreal : starRingEnd ℂ (c e.snd - c e.fst) * (c (M.rot e).snd - c e.fst) =
            ((‖c e.snd - c e.fst‖ * ‖c (M.rot e).snd - c e.fst‖ : ℝ) : ℂ) := by
          conv_lhs => rw [h1, h2]
          simp only [map_mul, Complex.conj_ofReal]
          push_cast
          calc (‖c e.snd - c e.fst‖ : ℂ) * starRingEnd ℂ (unitDir (c e.snd - c e.fst)) *
                ((‖c (M.rot e).snd - c e.fst‖ : ℂ) * unitDir (c e.snd - c e.fst))
              = (‖c e.snd - c e.fst‖ : ℂ) * ‖c (M.rot e).snd - c e.fst‖ *
                  (starRingEnd ℂ (unitDir (c e.snd - c e.fst)) *
                    unitDir (c e.snd - c e.fst)) := by ring
            _ = (‖c e.snd - c e.fst‖ : ℂ) * ‖c (M.rot e).snd - c e.fst‖ := by
                rw [hcu, mul_one]
        rw [hreal, Complex.ofReal_im]
      rw [isPosOrientedTriple_def, im_conj_mul_pos_iff_ccwAngle_lt_pi hne1 hne2]
      exact ⟨hpos_ang, hlt_pi⟩
    have hfp1 : M.facePerm d.symm = M.rot d := by simp [PlanarMap.facePerm_def]
    have hfp3 : M.facePerm (M.facePerm (M.rot d)) = d.symm := by
      have htri := hT.inner_face_triangle hinner
      have h3 : (M.facePerm ^ 3) d.symm = M.facePerm (M.facePerm (M.facePerm d.symm)) := by
        rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one,
          Perm.mul_apply, Perm.mul_apply]
      rw [← hfp1, ← h3, htri]
    by_cases h0 : onOuter M d_out d.fst
    · by_cases h1 : onOuter M d_out d.snd
      · by_cases h2 : onOuter M d_out (M.rot d).snd
        · exact isPosOrientedTriple_of_all_outer hT hp d hinner h0 h1 h2
        · -- Rotate to the interior corner `(M.rot d).snd` via `e := (M.rot d).symm`
          let e := (M.rot d).symm
          have he_inner : ¬ M.SameFace e.symm d_out := by
            intro hsf
            have hstep : M.SameFace d.symm e.symm := ⟨1, by rw [zpow_one]; exact hfp1⟩
            exact hinner (hstep.trans hsf)
          have he_fst : e.fst = (M.rot d).snd := rfl
          have he_snd : e.snd = d.fst := M.rot_fst d
          have he_rot_snd : (M.rot e).snd = d.snd := by
            have hrot : M.rot e = M.facePerm (M.rot d) := by simp [PlanarMap.facePerm_def, e]
            rw [hrot]
            have := congrArg (fun x : G.Dart ↦ x.fst) hfp3
            rw [M.facePerm_fst] at this
            exact this
          have hpos_e := hpos_of_int e he_inner (by rwa [he_fst])
          rw [he_fst, he_snd, he_rot_snd] at hpos_e
          exact (isPosOrientedTriple_cyc _ _ _).mp hpos_e
      · -- Rotate to the interior corner `d.snd` via `e := (M.facePerm (M.rot d)).symm`
        let e := (M.facePerm (M.rot d)).symm
        have he_inner : ¬ M.SameFace e.symm d_out := by
          intro hsf
          have hstep : M.SameFace d.symm e.symm := ⟨2, by
            rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, sq, Perm.mul_apply, hfp1]; rfl⟩
          exact hinner (hstep.trans hsf)
        have he_fst : e.fst = d.snd := by
          have := congrArg (fun x : G.Dart ↦ x.fst) hfp3
          rw [M.facePerm_fst] at this; exact this
        have he_snd : e.snd = (M.rot d).snd := by
          change (M.facePerm (M.rot d)).fst = (M.rot d).snd
          exact M.facePerm_fst (M.rot d)
        have he_rot_snd : (M.rot e).snd = d.fst := by
          have hrot : M.rot e = d.symm := by
            have : M.rot e = M.facePerm e.symm := by simp [PlanarMap.facePerm_def]
            rw [this]; exact hfp3
          rw [hrot]; rfl
        have hpos_e := hpos_of_int e he_inner (by rwa [he_fst])
        rw [he_fst, he_snd, he_rot_snd] at hpos_e
        exact (isPosOrientedTriple_cyc _ _ _).mpr hpos_e
    · exact hpos_of_int d hinner h0
  -- Step 2: `vertexAngleSum M s v = 2 * π` for every interior vertex `v`
  have hsum_int : ∀ v : V, ¬ onOuter M d_out v → vertexAngleSum M s v = 2 * Real.pi := by
    intro v hv_int
    have hv_lt1 : ‖c v‖ + r v < 1 := hp.interior_in_disk hv_int
    -- Recenter `v` to `0` via `w := -recenterParam (c v) (r v)`
    set w := -recenterParam (c v) (r v)
    have hw : ‖w‖ < 1 := by rw [norm_neg]; exact norm_recenterParam_lt_one (hp.r_pos v) hv_lt1
    set c' : V → ℂ := fun u ↦ diskMobiusCenter 0 w (c u) (r u)
    set r' : V → ℝ := fun u ↦ diskMobiusRadius w (c u) (r u)
    have hc'v : c' v = 0 := diskMobiusCenter_neg_recenterParam (hp.r_pos v) hv_lt1
    have hp'_disk : DiskCirclePacking G {u | onOuter M d_out u} c' r' :=
      hp.toDiskCirclePacking.diskMobius 0 hw
    have hp'_or : RespectsPlanarMapOrientation M d_out c' :=
      respectsPlanarMapOrientation_diskMobius hp.toDiskCirclePacking
        hp.toRespectsPlanarMapOrientation 0 hw
    have hs'_eq : ∀ u, diskParam (c' u) (r' u) = s u := fun u ↦
      diskParam_diskMobius 0 hw (hp.r_pos u) (hp.norm_add_r_le_one u)
    -- Enumerate the rotation cycle around `v`
    have hdeg2 : 2 ≤ G.degree v := hT.isVertexConnected_two.two_le_degree_of_two v
    have hnbr_ne : (G.neighborFinset v).Nonempty := by
      rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]; omega
    obtain ⟨u₀, hu₀⟩ := hnbr_ne
    let d₀ : G.Dart := ⟨(v, u₀), (G.mem_neighborFinset v u₀).mp hu₀⟩
    have hper : d₀ ∈ Function.periodicPts M.rot := M.rot.injective.mem_periodicPts d₀
    set L := Function.minimalPeriod M.rot d₀
    have hL_pos : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hL_eq : (M.rot ^ L) d₀ = d₀ := by
      rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
    have hfst_i : ∀ i : ℕ, ((M.rot ^ i) d₀).fst = v := fun i ↦ by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
    let ecyc : Fin L → G.Dart := fun i ↦ (M.rot ^ i.1) d₀
    have hecyc_next : ∀ i : Fin L,
        M.rot (ecyc i) = ecyc ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩ := by
      intro i
      dsimp only [ecyc]
      by_cases hlt : i.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt, pow_succ', Perm.mul_apply]
      · have heq : i.1 + 1 = L := by omega
        have hmod : (i.1 + 1) % L = 0 := by rw [heq, Nat.mod_self]
        rw [hmod, pow_zero, Perm.one_apply]
        calc M.rot ((M.rot ^ i.1) d₀)
            = (M.rot ^ (i.1 + 1)) d₀ := by rw [pow_succ', Perm.mul_apply]
          _ = (M.rot ^ L) d₀ := by rw [heq]
          _ = d₀ := hL_eq
    have hecyc_inj : Function.Injective ecyc := fun i j hij ↦ by
      have h1 : M.rot^[i.1] d₀ = M.rot^[j.1] d₀ := by simpa [ecyc, Perm.coe_pow] using hij
      by_contra hne
      have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      have hper_diff :
          ∀ a b : ℕ, a < b → b < L → M.rot^[a] d₀ = M.rot^[b] d₀ → False := by
        intro a b hab hbL heq
        have hfix : M.rot^[b - a] d₀ = d₀ := by
          have hpow : (M.rot ^ a) d₀ = (M.rot ^ b) d₀ := by simpa [Perm.coe_pow] using heq
          have hmul : (M.rot ^ a) ((M.rot ^ (b - a)) d₀) = (M.rot ^ a) d₀ := by
            rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, ← hpow]
          have hres := (M.rot ^ a).injective hmul
          simpa [Perm.coe_pow] using hres
        have hdvd : L ∣ b - a :=
          Function.IsPeriodicPt.minimalPeriod_dvd hfix
        have hle : L ≤ b - a := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hper_diff i.1 j.1 hlt j.2 h1
      · exact hper_diff j.1 i.1 hgt i.2 h1.symm
    have hL_ge2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by omega
      rw [hL1, pow_one] at hL_eq
      have hcard_le : (G.neighborFinset v).card ≤ 1 := by
        refine (Finset.card_le_card (s := G.neighborFinset v) (t := {u₀}) ?_).trans (by simp)
        intro u hu
        simp only [Finset.mem_singleton]
        have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
        obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq d₀ ⟨(v, u), hadj⟩ rfl).exists_nat_pow_eq
        have hfix : ∀ n : ℕ, (M.rot ^ n) d₀ = d₀ := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hL_eq]
        have : d₀ = ⟨(v, u), hadj⟩ := (hfix k).symm.trans hk
        exact (congrArg (fun x : G.Dart ↦ x.snd) this).symm
      rw [G.card_neighborFinset_eq_degree] at hcard_le
      omega
    -- Equivalence `Fin L ≃ {d : G.Dart // d.fst = v}`
    let eqv : Fin L ≃ {d : G.Dart // d.fst = v} :=
      Equiv.ofBijective (fun i ↦ ⟨ecyc i, hfst_i i.1⟩)
        ⟨fun i j h ↦ hecyc_inj (congrArg Subtype.val h), fun ⟨d, hd⟩ ↦ by
          obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq d₀ d hd.symm).exists_nat_pow_eq
          refine ⟨⟨k % L, Nat.mod_lt _ hL_pos⟩, Subtype.ext ?_⟩
          dsimp only [ecyc]
          rw [Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow]
          exact hk⟩
    -- Apply `sum_ccwAngle_cycle_eq_two_pi` to `fun i : Fin L ↦ c' (ecyc i).snd`
    have hne0_c' : ∀ i : Fin L, c' (ecyc i).snd ≠ 0 := fun i ↦ by
      have hadj : G.Adj v (ecyc i).snd := by
        have := (ecyc i).adj; rwa [hfst_i i.1] at this
      have ht := hp'_disk.dist_eq_add_r_of_adj hadj
      rw [hc'v, dist_zero_left] at ht
      exact norm_ne_zero_iff.mp (by linarith [hp'_disk.r_pos v, hp'_disk.r_pos (ecyc i).snd])
    have hu_inj_c' : Function.Injective (fun i : Fin L ↦ unitDir (c' (ecyc i).snd)) := by
      intro i j heq
      dsimp only at heq
      by_contra hne
      have hne_s : (ecyc i).snd ≠ (ecyc j).snd := fun hs ↦ by
        apply hne
        apply hecyc_inj
        exact Dart.ext _ _ (Prod.ext ((hfst_i i.1).trans (hfst_i j.1).symm) hs)
      have hadji : G.Adj v (ecyc i).snd := by have := (ecyc i).adj; rwa [hfst_i i.1] at this
      have hadjj : G.Adj v (ecyc j).snd := by have := (ecyc j).adj; rwa [hfst_i j.1] at this
      have hni : ‖c' (ecyc i).snd‖ = r' v + r' (ecyc i).snd := by
        have := hp'_disk.dist_eq_add_r_of_adj hadji; rwa [hc'v, dist_zero_left] at this
      have hnj : ‖c' (ecyc j).snd‖ = r' v + r' (ecyc j).snd := by
        have := hp'_disk.dist_eq_add_r_of_adj hadjj; rwa [hc'v, dist_zero_left] at this
      have hsub : c' (ecyc i).snd - c' (ecyc j).snd =
          (((r' (ecyc i).snd - r' (ecyc j).snd : ℝ) : ℂ) * unitDir (c' (ecyc i).snd)) := by
        have hi' : c' (ecyc i).snd =
            ((r' v + r' (ecyc i).snd : ℝ) : ℂ) * unitDir (c' (ecyc i).snd) := by
          rw [← hni, norm_mul_unitDir]
        have hj' : c' (ecyc j).snd =
            ((r' v + r' (ecyc j).snd : ℝ) : ℂ) * unitDir (c' (ecyc i).snd) := by
          rw [heq, ← hnj, norm_mul_unitDir]
        calc c' (ecyc i).snd - c' (ecyc j).snd
            = ((r' v + r' (ecyc i).snd : ℝ) : ℂ) * unitDir (c' (ecyc i).snd) -
                ((r' v + r' (ecyc j).snd : ℝ) : ℂ) * unitDir (c' (ecyc i).snd) := by
              rw [← hi', ← hj']
          _ = ((r' (ecyc i).snd - r' (ecyc j).snd : ℝ) : ℂ) * unitDir (c' (ecyc i).snd) := by
              push_cast; ring
      have hd : dist (c' (ecyc i).snd) (c' (ecyc j).snd) =
          |r' (ecyc i).snd - r' (ecyc j).snd| := by
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_unitDir,
          mul_one]
      have hle := hp'_disk.add_r_le_dist hne_s
      rw [hd] at hle
      rcases abs_cases (r' (ecyc i).snd - r' (ecyc j).snd) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        linarith [hp'_disk.r_pos (ecyc i).snd, hp'_disk.r_pos (ecyc j).snd]
    have hsum_ccw := (sum_ccwAngle_cycle_eq_two_pi hL_ge2
      (fun i : Fin L ↦ c' (ecyc i).snd) hne0_c' hu_inj_c'
      (fun i i' hne1 hne2 ↦ by
        have h1 : ecyc i' ≠ ecyc i := fun h ↦ hne1 (hecyc_inj h)
        have h2 : ecyc i' ≠ M.rot (ecyc i) := by
          rw [hecyc_next i]; exact fun h ↦ hne2 (hecyc_inj h)
        have hccw := hp'_or.rot_ccw ((hfst_i i'.1).trans (hfst_i i.1).symm) h1 h2
        rw [hecyc_next i] at hccw
        have hf : (ecyc i).fst = v := hfst_i i.1
        rw [hf, hc'v, sub_zero, sub_zero, sub_zero] at hccw
        exact hccw)).2
    -- Identify each summand with `hypAngle (s v) (s (ecyc i).snd) (s (M.rot (ecyc i)).snd)`
    rw [vertexAngleSum_def, ← Equiv.tsum_eq eqv, tsum_fintype]
    rw [← hsum_ccw]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change hypAngle (s v) (s (ecyc i).snd) (s (M.rot (ecyc i)).snd) = _
    have hnot_sf : ¬ M.SameFace (ecyc i).symm d_out := by
      intro hsf
      have hstep : M.SameFace (ecyc i).symm (M.facePerm (ecyc i).symm) := ⟨1, by rw [zpow_one]⟩
      exact hv_int ⟨M.facePerm (ecyc i).symm, hsf.symm.trans hstep,
        by rw [M.facePerm_fst]; exact hfst_i i.1⟩
    have hadj1 : G.Adj v (ecyc i).snd := by have := (ecyc i).adj; rwa [hfst_i i.1] at this
    have hadj2 : G.Adj v (M.rot (ecyc i)).snd := by
      have := (M.rot (ecyc i)).adj; rw [M.rot_fst, hfst_i i.1] at this; exact this
    have hadj12 : G.Adj (ecyc i).snd (M.rot (ecyc i)).snd := (inner_adj_rot_snd hT hnot_sf).1
    have hpos_i : IsPosOrientedTriple (c v) (c (ecyc i).snd) (c (M.rot (ecyc i)).snd) := by
      have := hpos_inner (ecyc i) hnot_sf; rwa [hfst_i i.1] at this
    have hpos_i' : IsPosOrientedTriple 0 (c' (ecyc i).snd) (c' (M.rot (ecyc i)).snd) := by
      rw [← hc'v]
      exact diskMobius_preserves_isPosOrientedTriple 0 hw (hp.r_pos v)
        (hp.r_pos (ecyc i).snd) (hp.r_pos (M.rot (ecyc i)).snd)
        (hp.norm_add_r_le_one v) (hp.norm_add_r_le_one (ecyc i).snd)
        (hp.norm_add_r_le_one (M.rot (ecyc i)).snd)
        (hp.dist_eq_add_r_of_adj hadj1) (hp.dist_eq_add_r_of_adj hadj12)
        (hp.dist_eq_add_r_of_adj hadj2.symm) hpos_i
    have hr'v_lt1 : r' v < 1 := by
      have := hp'_disk.interior_in_disk hv_int
      rwa [hc'v, norm_zero, zero_add] at this
    have hang := ccwAngle_eq_hypAngle_of_origin (hp'_disk.r_pos v) hr'v_lt1
      (hp'_disk.r_pos (ecyc i).snd) (hp'_disk.r_pos (M.rot (ecyc i)).snd)
      (hp'_disk.norm_add_r_le_one (ecyc i).snd) (hp'_disk.norm_add_r_le_one (M.rot (ecyc i)).snd)
      (by have := hp'_disk.dist_eq_add_r_of_adj hadj1; rwa [hc'v, dist_zero_left] at this)
      (by have := hp'_disk.dist_eq_add_r_of_adj hadj2; rwa [hc'v, dist_zero_left] at this)
      (hp'_disk.dist_eq_add_r_of_adj hadj12) hpos_i'
    rw [← hs'_eq v, ← hs'_eq (ecyc i).snd, ← hs'_eq (M.rot (ecyc i)).snd, hc'v,
        ← hang, hecyc_next i]
  exact ⟨⟨hp.r_pos, hp.norm_add_r_le_one, fun _ ↦ rfl,
    fun _ _ hadj ↦ hp.dist_eq_add_r_of_adj hadj, hpos_inner⟩,
    hs_nn, hs_lt1, hs_outer, hs_int, hsum_int⟩

/-- **Möbius Uniqueness of Oriented Triangulation Disk Packings** (Koebe–Andreev–Thurston):
any two oriented triangulation disk packings `(c₁, r₁)` and `(c₂, r₂)` of `(M, d_out)`
differ by a disk Möbius automorphism `diskMobius θ w` (`‖w‖ < 1`). -/
theorem koebe_andreev_thurston_mobius_unique {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {d_out : G.Dart} (hT : IsTriangulationWithBoundary M d_out)
    {c₁ c₂ : V → ℂ} {r₁ r₂ : V → ℝ}
    (hp₁ : IsOrientedTriangulationDiskPacking M d_out c₁ r₁)
    (hp₂ : IsOrientedTriangulationDiskPacking M d_out c₂ r₂) :
    ∃ (θ : ℝ) (w : ℂ), ‖w‖ < 1 ∧
      (∀ v, c₂ v = diskMobiusCenter θ w (c₁ v) (r₁ v)) ∧
      (∀ v, r₂ v = diskMobiusRadius w (c₁ v) (r₁ v)) := by
  obtain ⟨hdev₁, hs1_nn, hs1_lt1, hs1_out, _, hs1_sum⟩ :=
    isOrientedTriangulationDiskPacking_to_isDevelopingPacking hT hp₁
  obtain ⟨hdev₂, hs2_nn, hs2_lt1, hs2_out, _, hs2_sum⟩ :=
    isOrientedTriangulationDiskPacking_to_isDevelopingPacking hT hp₂
  have hs_eq : (fun v ↦ diskParam (c₁ v) (r₁ v)) = (fun v ↦ diskParam (c₂ v) (r₂ v)) :=
    hyperbolicPackingRadii_unique M d_out hT
      (fun v ↦ ⟨hs1_nn v, hs1_lt1 v⟩) (fun v ↦ ⟨hs2_nn v, hs2_lt1 v⟩)
      (fun v hv ↦ (hs1_out v hv).trans (hs2_out v hv).symm) hs1_sum hs2_sum
  have hdev₂' :
      IsDevelopingPacking M d_out (fun v ↦ diskParam (c₁ v) (r₁ v)) c₂ r₂ := by
    rw [hs_eq]; exact hdev₂
  obtain ⟨θ, w, hw, hcr, _⟩ := isDevelopingPacking_unique_mobius hT hdev₁ hdev₂'
  exact ⟨θ, w, hw, fun v ↦ (hcr v).1, fun v ↦ (hcr v).2⟩

end Rigidity

end PaperLib.CirclePacking
