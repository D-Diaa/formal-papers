module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombChartEquations

/-!
# Veronese Local Chart Equivalences and Standard Regular Sequences

For an invertible matrix `G : Matrix (Fin (r + 1)) (Fin (r + 1)) k` and indices
`row0 col0 : Fin (r + 1)`, this module constructs the local chart isomorphism
`veroneseChartEquiv G hG row0 col0` identifying the principal open `D(linForm G row0 col0)` on
chart `{X_{row0} ≠ 0}` with `D(chartDenom G row0 col0)` in Veronese coordinates, together with the
standard and reversed length-`(r - 1)` Veronese regular sequences `veroneseRegSeq` and
`veroneseRegSeqRev`, their straightening automorphism `veroneseStraighten`, and the kernel theorem
`ker_aeval_veronesePow`.

## Main declarations

* `AlgebraicGeometry.veroneseChartEquiv`, `AlgebraicGeometry.veroneseChartEquiv_symm_X`,
  `AlgebraicGeometry.veroneseChartEquiv_linForm`: explicit `k`-algebra isomorphism between
  `Localization.Away (linForm G row0 col0)` and `Localization.Away (chartDenom G row0 col0)`.
* `AlgebraicGeometry.veroneseRegSeq`, `AlgebraicGeometry.veroneseRegSeq_apply`,
  `AlgebraicGeometry.veroneseStraightenFwd`, `AlgebraicGeometry.veroneseStraightenBwd`,
  `AlgebraicGeometry.veroneseStraighten`, `AlgebraicGeometry.veroneseStraighten_X`,
  `AlgebraicGeometry.veroneseStraighten_symm_X`,
  `AlgebraicGeometry.veroneseStraighten_veroneseRegSeq`: standard Veronese regular sequence
  `X_{j+1} - X₀^{j+2}` and its straightening automorphism.
* `AlgebraicGeometry.isRegSeq_veroneseRegSeq`, `AlgebraicGeometry.ker_aeval_veronesePow`:
  regularity of `veroneseRegSeq` and identification of the kernel of `X_i ↦ t^{i+1}` for any
  transcendental `t`.
* `AlgebraicGeometry.veroneseRegSeqRev`, `AlgebraicGeometry.veroneseRegSeqRev_apply`,
  `AlgebraicGeometry.isRegSeq_veroneseRegSeqRev`: reversed Veronese regular sequence obtained via
  `MvPolynomial.rename Fin.rev`.
* `AlgebraicGeometry.veroneseRegSeq_two_rat_ne_zero`: non-vacuity witness for `veroneseRegSeq`
  at `r = 2` over `ℚ`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section VeroneseChartEquiv

variable {k : Type*} [Field k] {r : ℕ}

/-- Explicit `k`-algebra isomorphism identifying the principal open `D(linForm G row0 col0)`
on chart `{X_{row0} ≠ 0}` with the principal open `D(chartDenom G row0 col0)` in Veronese
coordinates `Z_i = L_{col0.succAbove i} / L_{col0}`. -/
noncomputable def veroneseChartEquiv (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hG : G.det ≠ 0)
    (row0 col0 : Fin (r + 1)) :
    Localization.Away (linForm G row0 col0) ≃ₐ[k]
      Localization.Away (chartDenom G row0 col0) := by
  let L0 : MvPolynomial (Fin r) k := linForm G row0 col0
  let F0 : MvPolynomial (Fin r) k := chartDenom G row0 col0
  let invL0 : Localization.Away L0 := IsLocalization.Away.invSelf L0
  let invF0 : Localization.Away F0 := IsLocalization.Away.invSelf F0
  have hmulL : algebraMap (MvPolynomial (Fin r) k) (Localization.Away L0) L0 * invL0 = 1 :=
    IsLocalization.Away.mul_invSelf L0
  have hmulF : algebraMap (MvPolynomial (Fin r) k) (Localization.Away F0) F0 * invF0 = 1 :=
    IsLocalization.Away.mul_invSelf F0
  let fwdBase : MvPolynomial (Fin r) k →ₐ[k] Localization.Away F0 :=
    MvPolynomial.aeval fun i : Fin r ↦
      algebraMap _ _ (∑ j : Fin (r + 1),
        MvPolynomial.C (G (row0.succAbove i) j) * homCoord r col0 j) * invF0
  have hfwd_hom : ∀ l : Fin (r + 1),
      fwdBase (homCoord r row0 l) =
        algebraMap _ _ (∑ j : Fin (r + 1), MvPolynomial.C (G l j) * homCoord r col0 j) *
          invF0 := by
    intro l
    by_cases hl : l = row0
    · subst hl
      rw [homCoord_self, map_one]
      exact hmulF.symm
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
      rw [homCoord_succAbove]
      simp [fwdBase]
  have hfwd_lin : ∀ m : Fin (r + 1),
      fwdBase (linForm G row0 m) =
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away F0) (homCoord r col0 m) * invF0 := by
    intro m
    have hinvG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG)
    have hpoly : ∑ l : Fin (r + 1), MvPolynomial.C (G⁻¹ m l) *
        ∑ j : Fin (r + 1), MvPolynomial.C (G l j) * homCoord r col0 j = homCoord r col0 m := by
      calc ∑ l : Fin (r + 1), MvPolynomial.C (G⁻¹ m l) *
              ∑ j : Fin (r + 1), MvPolynomial.C (G l j) * homCoord r col0 j
          = ∑ l : Fin (r + 1), ∑ j : Fin (r + 1),
              MvPolynomial.C (G⁻¹ m l * G l j) * homCoord r col0 j := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← map_mul]
        _ = ∑ j : Fin (r + 1), MvPolynomial.C ((G⁻¹ * G) m j) * homCoord r col0 j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        _ = ∑ j : Fin (r + 1), MvPolynomial.C ((1 : Matrix _ _ k) m j) * homCoord r col0 j := by
            rw [hinvG]
        _ = homCoord r col0 m := by
            rw [Finset.sum_eq_single m]
            · simp
            · intro j _ hjm; simp [Matrix.one_apply_ne (Ne.symm hjm)]
            · intro h; exact absurd (Finset.mem_univ m) h
    have hCfwd : ∀ c : k, fwdBase (MvPolynomial.C c) =
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away F0) (MvPolynomial.C c) :=
      fun c ↦ by
        simp [fwdBase,
          IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k) (Localization.Away F0)]
    simp only [linForm_def, map_sum, map_mul, hfwd_hom]
    simp_rw [hCfwd, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [← hpoly, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, map_sum]
    simp_rw [map_mul]
  let bwdBase : MvPolynomial (Fin r) k →ₐ[k] Localization.Away L0 :=
    MvPolynomial.aeval fun i : Fin r ↦
      algebraMap _ _ (linForm G row0 (col0.succAbove i)) * invL0
  have hbwd_hom : ∀ m : Fin (r + 1),
      bwdBase (homCoord r col0 m) = algebraMap _ _ (linForm G row0 m) * invL0 := by
    intro m
    by_cases hm : m = col0
    · subst hm
      rw [homCoord_self, map_one]
      exact hmulL.symm
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hm
      rw [homCoord_succAbove]
      simp [bwdBase]
  have hCbwd : ∀ c : k, bwdBase (MvPolynomial.C c) =
      algebraMap (MvPolynomial (Fin r) k) (Localization.Away L0) (MvPolynomial.C c) := fun c ↦ by
    simp [bwdBase, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k) (Localization.Away L0)]
  have hbwd_denom : bwdBase F0 = invL0 := by
    simp only [F0, chartDenom_def, map_sum, map_mul, hCbwd, hbwd_hom]
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum,
      sum_G_row0_mul_linForm hG row0, map_one, one_mul]
  have hfwd_unit : IsUnit (fwdBase L0) := by
    rw [hfwd_lin col0, homCoord_self, map_one, one_mul]
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap _ _ F0, by rw [mul_comm]; exact hmulF⟩
  have hbwd_unit : IsUnit (bwdBase F0) := by
    rw [hbwd_denom]
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap _ _ L0, by rw [mul_comm]; exact hmulL⟩
  let fwd : Localization.Away L0 →ₐ[k] Localization.Away F0 :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away L0) (f := fwdBase) L0 hfwd_unit
  let bwd : Localization.Away F0 →ₐ[k] Localization.Away L0 :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away F0) (f := bwdBase) F0 hbwd_unit
  have hbwd_invF : bwd invF0 = algebraMap _ _ L0 := by
    have h1 : bwd (algebraMap _ _ F0) * bwd invF0 = 1 := by
      rw [← map_mul, hmulF, map_one]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at h1
    change bwdBase F0 * bwd invF0 = 1 at h1
    rw [hbwd_denom] at h1
    calc bwd invF0 = (algebraMap _ _ L0 * invL0) * bwd invF0 := by rw [hmulL, one_mul]
      _ = algebraMap _ _ L0 * (invL0 * bwd invF0) := by ring
      _ = algebraMap _ _ L0 := by rw [h1, mul_one]
  have hfwd_invL : fwd invL0 = algebraMap _ _ F0 := by
    have h1 : fwd (algebraMap _ _ L0) * fwd invL0 = 1 := by
      rw [← map_mul, hmulL, map_one]
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at h1
    change fwdBase L0 * fwd invL0 = 1 at h1
    rw [hfwd_lin col0, homCoord_self, map_one, one_mul] at h1
    calc fwd invL0 = (algebraMap _ _ F0 * invF0) * fwd invL0 := by rw [hmulF, one_mul]
      _ = algebraMap _ _ F0 * (invF0 * fwd invL0) := by ring
      _ = algebraMap _ _ F0 := by rw [h1, mul_one]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (Submonoid.powers F0)
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change fwd (bwd (algebraMap _ _ (MvPolynomial.X i))) = algebraMap _ _ (MvPolynomial.X i)
    have hbwd_x : bwd (algebraMap _ _ (MvPolynomial.X i)) = bwdBase (MvPolynomial.X i) :=
      IsLocalization.Away.lift_eq F0 hbwd_unit (MvPolynomial.X i)
    rw [hbwd_x]
    simp only [bwdBase, MvPolynomial.aeval_X, map_mul, hfwd_invL]
    have hfwd_x : fwd (algebraMap _ _ (linForm G row0 (col0.succAbove i))) =
        fwdBase (linForm G row0 (col0.succAbove i)) :=
      IsLocalization.Away.lift_eq L0 hfwd_unit _
    rw [hfwd_x, hfwd_lin, homCoord_succAbove, mul_assoc, mul_comm invF0, hmulF, mul_one]
  · apply IsLocalization.algHom_ext (Submonoid.powers L0)
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change bwd (fwd (algebraMap _ _ (MvPolynomial.X i))) = algebraMap _ _ (MvPolynomial.X i)
    have hfwd_x : fwd (algebraMap _ _ (MvPolynomial.X i)) = fwdBase (MvPolynomial.X i) :=
      IsLocalization.Away.lift_eq L0 hfwd_unit (MvPolynomial.X i)
    rw [hfwd_x]
    simp only [fwdBase, MvPolynomial.aeval_X, map_mul, hbwd_invF]
    have hbwd_x : bwd (algebraMap _ _ (∑ j : Fin (r + 1),
        MvPolynomial.C (G (row0.succAbove i) j) * homCoord r col0 j)) =
        bwdBase (∑ j : Fin (r + 1),
          MvPolynomial.C (G (row0.succAbove i) j) * homCoord r col0 j) :=
      IsLocalization.Away.lift_eq F0 hbwd_unit _
    rw [hbwd_x]
    simp only [map_sum, map_mul, hCbwd, hbwd_hom]
    simp_rw [← mul_assoc, ← Finset.sum_mul, mul_assoc, mul_comm invL0, hmulL, mul_one,
      ← map_mul, ← map_sum]
    rw [sum_G_mul_linForm hG row0 (row0.succAbove i), homCoord_succAbove]

/-- Action of `(veroneseChartEquiv G hG row0 col0).symm` on the coordinate variable `X i`. -/
theorem veroneseChartEquiv_symm_X (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hG : G.det ≠ 0)
    (row0 col0 : Fin (r + 1)) (i : Fin r) :
    (veroneseChartEquiv G hG row0 col0).symm
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))
        (MvPolynomial.X i)) =
      algebraMap (MvPolynomial (Fin r) k) (Localization.Away (linForm G row0 col0))
        (linForm G row0 (col0.succAbove i)) *
        IsLocalization.Away.invSelf (linForm G row0 col0) := by
  simp [veroneseChartEquiv, IsLocalization.Away.lift_eq]

/-- Image of `linForm G row0 m` under `veroneseChartEquiv G hG row0 col0`. -/
theorem veroneseChartEquiv_linForm (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hG : G.det ≠ 0)
    (row0 col0 m : Fin (r + 1)) :
    veroneseChartEquiv G hG row0 col0
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (linForm G row0 col0))
        (linForm G row0 m)) =
      algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))
        (homCoord r col0 m) *
        IsLocalization.Away.invSelf (chartDenom G row0 col0) := by
  have hmul : algebraMap (MvPolynomial (Fin r) k) (Localization.Away (linForm G row0 col0))
      (linForm G row0 col0) * IsLocalization.Away.invSelf (linForm G row0 col0) = 1 :=
    IsLocalization.Away.mul_invSelf _
  have hmulF : algebraMap (MvPolynomial (Fin r) k)
      (Localization.Away (chartDenom G row0 col0)) (chartDenom G row0 col0) *
      IsLocalization.Away.invSelf (chartDenom G row0 col0) = 1 :=
    IsLocalization.Away.mul_invSelf _
  apply (veroneseChartEquiv G hG row0 col0).symm.injective
  rw [AlgEquiv.symm_apply_apply, map_mul]
  have hinvF : (veroneseChartEquiv G hG row0 col0).symm
      (IsLocalization.Away.invSelf (chartDenom G row0 col0)) =
      algebraMap _ _ (linForm G row0 col0) := by
    have hdenom : (veroneseChartEquiv G hG row0 col0).symm
        (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))
          (chartDenom G row0 col0)) =
        IsLocalization.Away.invSelf (linForm G row0 col0) := by
      have hF : algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))
            (chartDenom G row0 col0) =
          ∑ j : Fin (r + 1),
            algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))
              (MvPolynomial.C (G row0 j)) *
            algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))
              (homCoord r col0 j) := by
        rw [← Finset.sum_congr rfl fun j _ ↦ map_mul
          (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))) _ _,
          ← map_sum]
        exact congrArg _ (chartDenom_def G row0 col0)
      rw [hF, map_sum]
      have hhom : ∀ j : Fin (r + 1),
          (veroneseChartEquiv G hG row0 col0).symm
            (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))
              (homCoord r col0 j)) =
            algebraMap (MvPolynomial (Fin r) k) (Localization.Away (linForm G row0 col0))
              (linForm G row0 j) *
              IsLocalization.Away.invSelf (linForm G row0 col0) := by
        intro j
        by_cases hj : j = col0
        · subst hj; rw [homCoord_self, map_one, map_one]; exact hmul.symm
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [homCoord_succAbove]; exact veroneseChartEquiv_symm_X G hG row0 col0 i
      have hC : ∀ c : k, (veroneseChartEquiv G hG row0 col0).symm
          (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (chartDenom G row0 col0))
            (MvPolynomial.C c)) =
          algebraMap (MvPolynomial (Fin r) k) (Localization.Away (linForm G row0 col0))
            (MvPolynomial.C c) := fun c ↦ by
        change (veroneseChartEquiv G hG row0 col0).symm (algebraMap k _ c) = algebraMap k _ c
        exact AlgEquiv.commutes _ c
      simp_rw [map_mul, hC, hhom, ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum,
        sum_G_row0_mul_linForm hG row0, map_one, one_mul]
    let y := (veroneseChartEquiv G hG row0 col0).symm
      (IsLocalization.Away.invSelf (chartDenom G row0 col0))
    have h1 : IsLocalization.Away.invSelf (linForm G row0 col0) * y = 1 := by
      rw [← hdenom, ← map_mul, hmulF, map_one]
    calc y = (algebraMap _ _ (linForm G row0 col0) *
            IsLocalization.Away.invSelf (linForm G row0 col0)) * y := by rw [hmul, one_mul]
      _ = algebraMap _ _ (linForm G row0 col0) *
            (IsLocalization.Away.invSelf (linForm G row0 col0) * y) := by ring
      _ = algebraMap _ _ (linForm G row0 col0) := by rw [h1, mul_one]
  rw [hinvF]
  by_cases hm : m = col0
  · subst hm; rw [homCoord_self, map_one, map_one, one_mul]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hm
    rw [homCoord_succAbove, veroneseChartEquiv_symm_X, mul_assoc,
      mul_comm (IsLocalization.Away.invSelf _), hmul, mul_one]

/-- Standard Veronese regular sequence `X_{j+1} - X₀^{j+2}` (`j : Fin (r - 1)`) in
`MvPolynomial (Fin r) k`. -/
noncomputable def veroneseRegSeq (hr : 2 ≤ r) : Fin (r - 1) → MvPolynomial (Fin r) k :=
  fun j ↦
    MvPolynomial.X ⟨j.val + 1, by omega⟩ - MvPolynomial.X ⟨0, by omega⟩ ^ (j.val + 2)

/-- Evaluation formula for the `j`-th entry of `veroneseRegSeq hr`. -/
theorem veroneseRegSeq_apply (hr : 2 ≤ r) (j : Fin (r - 1)) :
    veroneseRegSeq (k := k) hr j =
      MvPolynomial.X ⟨j.val + 1, by omega⟩ - MvPolynomial.X ⟨0, by omega⟩ ^ (j.val + 2) :=
  rfl

/-- Forward algebra homomorphism of the straightening automorphism `veroneseStraighten`. -/
noncomputable def veroneseStraightenFwd (hr : 2 ≤ r) :
    MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r) k :=
  MvPolynomial.aeval fun i : Fin r ↦
    if i.val = 0 then MvPolynomial.X ⟨0, by omega⟩
    else MvPolynomial.X i + MvPolynomial.X ⟨0, by omega⟩ ^ (i.val + 1)

/-- Backward algebra homomorphism of the straightening automorphism `veroneseStraighten`. -/
noncomputable def veroneseStraightenBwd (hr : 2 ≤ r) :
    MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r) k :=
  MvPolynomial.aeval fun i : Fin r ↦
    if i.val = 0 then MvPolynomial.X ⟨0, by omega⟩
    else MvPolynomial.X i - MvPolynomial.X ⟨0, by omega⟩ ^ (i.val + 1)

/-- Straightening automorphism of `MvPolynomial (Fin r) k` sending `X₀ ↦ X₀` and
`X_{j+1} ↦ X_{j+1} + X₀^{j+2}`, carrying `veroneseRegSeq hr` to the coordinate variables
`X₁, …, X_{r-1}`. -/
noncomputable def veroneseStraighten (hr : 2 ≤ r) :
    MvPolynomial (Fin r) k ≃ₐ[k] MvPolynomial (Fin r) k :=
  AlgEquiv.ofAlgHom (veroneseStraightenFwd hr) (veroneseStraightenBwd hr)
    (by
      have hfwd0 : veroneseStraightenFwd (k := k) hr (MvPolynomial.X ⟨0, by omega⟩) =
          MvPolynomial.X ⟨0, by omega⟩ := by
        simp [veroneseStraightenFwd]
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, veroneseStraightenBwd, MvPolynomial.aeval_X]
      split_ifs with hi
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]; exact hfwd0
      · simp only [map_sub, map_pow, veroneseStraightenFwd, MvPolynomial.aeval_X, hi, ↓reduceIte]
        ring)
    (by
      have hbwd0 : veroneseStraightenBwd (k := k) hr (MvPolynomial.X ⟨0, by omega⟩) =
          MvPolynomial.X ⟨0, by omega⟩ := by
        simp [veroneseStraightenBwd]
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, veroneseStraightenFwd, MvPolynomial.aeval_X]
      split_ifs with hi
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]; exact hbwd0
      · simp only [map_add, map_pow, veroneseStraightenBwd, MvPolynomial.aeval_X, hi, ↓reduceIte]
        ring)

/-- Action of `veroneseStraighten hr` on the coordinate variable `X i`. -/
theorem veroneseStraighten_X (hr : 2 ≤ r) (i : Fin r) :
    veroneseStraighten (k := k) hr (MvPolynomial.X i) =
      if i.val = 0 then MvPolynomial.X ⟨0, by omega⟩
      else MvPolynomial.X i + MvPolynomial.X ⟨0, by omega⟩ ^ (i.val + 1) := by
  change veroneseStraightenFwd (k := k) hr (MvPolynomial.X i) = _
  simp only [veroneseStraightenFwd, MvPolynomial.aeval_X]

/-- Action of `(veroneseStraighten hr).symm` on the coordinate variable `X i`. -/
theorem veroneseStraighten_symm_X (hr : 2 ≤ r) (i : Fin r) :
    (veroneseStraighten (k := k) hr).symm (MvPolynomial.X i) =
      if i.val = 0 then MvPolynomial.X ⟨0, by omega⟩
      else MvPolynomial.X i - MvPolynomial.X ⟨0, by omega⟩ ^ (i.val + 1) := by
  change veroneseStraightenBwd (k := k) hr (MvPolynomial.X i) = _
  simp only [veroneseStraightenBwd, MvPolynomial.aeval_X]

/-- `veroneseStraighten hr` maps the `j`-th entry of `veroneseRegSeq hr` to the coordinate
variable `X ⟨j.val + 1, _⟩`. -/
@[simp, grind =]
theorem veroneseStraighten_veroneseRegSeq (hr : 2 ≤ r) (j : Fin (r - 1)) :
    veroneseStraighten (k := k) hr (veroneseRegSeq hr j) =
      MvPolynomial.X ⟨j.val + 1, by omega⟩ := by
  have hne : (⟨j.val + 1, by omega⟩ : Fin r).val ≠ 0 := by simp
  have h0 : veroneseStraighten (k := k) hr (MvPolynomial.X ⟨0, by omega⟩) =
      MvPolynomial.X ⟨0, by omega⟩ := by
    rw [veroneseStraighten_X]; simp
  simp only [veroneseRegSeq, map_sub, map_pow, h0, veroneseStraighten_X, hne, ↓reduceIte]
  ring

/-- The coordinate variables `X₁, …, X_{r-1}` form a regular sequence in
`MvPolynomial (Fin r) k`. -/
private theorem isRegSeq_coordVars (hr : 2 ≤ r) :
    IsRegSeq (fun j : Fin (r - 1) ↦ (MvPolynomial.X ⟨j.val + 1, by omega⟩ :
      MvPolynomial (Fin r) k)) := by
  intro j a ha
  let π : MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r) k :=
    MvPolynomial.aeval fun i : Fin r ↦
      if 0 < i.val ∧ i.val < j.val + 1 then 0 else MvPolynomial.X i
  have hker : ∀ f : MvPolynomial (Fin r) k,
      f - π f ∈ Ideal.span {(MvPolynomial.X ⟨i.val + 1, by omega⟩ : MvPolynomial (Fin r) k) |
        i < j} := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [π]
    | add p q hp hq =>
      rw [map_add, show p + q - (π p + π q) = (p - π p) + (q - π q) by ring]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]
      rw [show p * MvPolynomial.X i - π p * π (MvPolynomial.X i) =
        (p - π p) * MvPolynomial.X i + π p * (MvPolynomial.X i - π (MvPolynomial.X i)) by ring]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
      simp only [π, MvPolynomial.aeval_X]
      split_ifs with hi
      · rw [sub_zero]
        refine Ideal.subset_span ⟨⟨i.val - 1, by omega⟩, ?_, ?_⟩
        · exact Fin.mk_lt_mk.mpr (by omega)
        · exact congrArg MvPolynomial.X (Fin.ext (by dsimp only; omega))
      · rw [sub_self]; exact Ideal.zero_mem _
  have hπ_zero : ∀ f ∈ Ideal.span {(MvPolynomial.X ⟨i.val + 1, by omega⟩ :
      MvPolynomial (Fin r) k) | i < j}, π f = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hf
    rintro _ ⟨i, hij, rfl⟩
    have hij_val : i.val < j.val := hij
    have hlt : 0 < (⟨i.val + 1, by omega⟩ : Fin r).val ∧
        (⟨i.val + 1, by omega⟩ : Fin r).val < j.val + 1 :=
      ⟨by dsimp only; omega, by dsimp only; omega⟩
    simp only [π, MvPolynomial.aeval_X]
    split_ifs with h
    · rfl
    · exact absurd hlt h
  have hπ_mul : π a * MvPolynomial.X ⟨j.val + 1, by omega⟩ = 0 := by
    have h := hπ_zero _ ha
    rw [map_mul] at h
    have hnot : ¬ (0 < (⟨j.val + 1, by omega⟩ : Fin r).val ∧
        (⟨j.val + 1, by omega⟩ : Fin r).val < j.val + 1) := by dsimp only; omega
    simpa only [π, MvPolynomial.aeval_X, hnot, ↓reduceIte] using h
  have hπa : π a = 0 := by
    rcases mul_eq_zero.mp hπ_mul with h0 | hX
    · exact h0
    · exact absurd hX (MvPolynomial.X_ne_zero _)
  have := hker a
  rwa [hπa, sub_zero] at this

/-- `veroneseRegSeq hr` is a regular sequence in `MvPolynomial (Fin r) k`. -/
theorem isRegSeq_veroneseRegSeq (hr : 2 ≤ r) :
    IsRegSeq (veroneseRegSeq (k := k) hr) := by
  have h := (isRegSeq_coordVars (k := k) hr).of_equiv
    (veroneseStraighten (k := k) hr).symm.toRingEquiv
  convert h using 1
  funext j
  change veroneseRegSeq hr j =
    (veroneseStraighten (k := k) hr).symm (MvPolynomial.X ⟨j.val + 1, by omega⟩)
  rw [← veroneseStraighten_veroneseRegSeq hr j, AlgEquiv.symm_apply_apply]

/-- Kernel of the Veronese evaluation `X_i ↦ t^{i+1}` for any transcendental element `t`. -/
theorem ker_aeval_veronesePow (hr : 2 ≤ r) {R : Type*} [CommRing R] [Algebra k R] {t : R}
    (ht : Function.Injective (Polynomial.aeval t : k[X] →ₐ[k] R)) :
    RingHom.ker (MvPolynomial.aeval (fun i : Fin r ↦ t ^ (i.val + 1)) :
      MvPolynomial (Fin r) k →ₐ[k] R).toRingHom =
    Ideal.span (Set.range (veroneseRegSeq hr)) := by
  have h0lt : 0 < r := by omega
  let ev : MvPolynomial (Fin r) k →ₐ[k] R :=
    MvPolynomial.aeval fun i : Fin r ↦ t ^ (i.val + 1)
  let π : MvPolynomial (Fin r) k →ₐ[k] k[X] :=
    MvPolynomial.aeval fun i : Fin r ↦ if i.val = 0 then Polynomial.X else 0
  let ρ : MvPolynomial (Fin r) k →ₐ[k] MvPolynomial (Fin r) k :=
    MvPolynomial.aeval fun i : Fin r ↦ if i.val = 0 then MvPolynomial.X ⟨0, h0lt⟩ else 0
  have hsub_all : ∀ h : MvPolynomial (Fin r) k, h - ρ h ∈
      Ideal.span (Set.range fun j : Fin (r - 1) ↦
        (MvPolynomial.X ⟨j.val + 1, by omega⟩ : MvPolynomial (Fin r) k)) := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C c => simp [ρ]
    | add p q hp hq =>
      rw [map_add, show p + q - (ρ p + ρ q) = (p - ρ p) + (q - ρ q) by ring]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, show p * MvPolynomial.X i - ρ p * ρ (MvPolynomial.X i) =
        (p - ρ p) * MvPolynomial.X i + ρ p * (MvPolynomial.X i - ρ (MvPolynomial.X i)) by ring]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
      simp only [ρ, MvPolynomial.aeval_X]
      split_ifs with hi
      · have hi0 : i = ⟨0, h0lt⟩ := Fin.ext hi
        rw [hi0, sub_self]; exact Ideal.zero_mem _
      · rw [sub_zero]
        refine Ideal.subset_span ⟨⟨i.val - 1, by omega⟩, ?_⟩
        exact congrArg MvPolynomial.X (Fin.ext (by dsimp only; omega))
  apply le_antisymm
  · intro f hf
    have hg_sub := hsub_all (veroneseStraighten (k := k) hr f)
    have hev_eq : Polynomial.aeval t (π (veroneseStraighten (k := k) hr f)) = ev f := by
      have hcomp :
          (Polynomial.aeval t).comp (π.comp (veroneseStraighten (k := k) hr).toAlgHom) = ev := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ev, MvPolynomial.aeval_X]
        rw [veroneseStraighten_X]
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceIte, π, MvPolynomial.aeval_X, Polynomial.aeval_X, zero_add,
            pow_one]
        · simp only [hi, ↓reduceIte, map_add, map_pow, π, MvPolynomial.aeval_X, zero_add,
            Polynomial.aeval_X]
      exact AlgHom.congr_fun hcomp f
    have hπg0 : π (veroneseStraighten (k := k) hr f) = 0 :=
      ht (by rw [hev_eq, map_zero]; exact hf)
    have hρ0 : ρ (veroneseStraighten (k := k) hr f) = 0 := by
      have hcomp :
          (Polynomial.aeval
            (MvPolynomial.X ⟨0, h0lt⟩ : MvPolynomial (Fin r) k)).comp π = ρ := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, π, ρ, MvPolynomial.aeval_X]
        split_ifs <;> simp
      rw [← AlgHom.congr_fun hcomp (veroneseStraighten (k := k) hr f), AlgHom.comp_apply,
        hπg0, map_zero]
    rw [hρ0, sub_zero] at hg_sub
    have hmap := Ideal.mem_map_of_mem (veroneseStraighten (k := k) hr).symm.toRingHom hg_sub
    rw [Ideal.map_span] at hmap
    have hback : (veroneseStraighten (k := k) hr).symm (veroneseStraighten (k := k) hr f) = f :=
      AlgEquiv.symm_apply_apply _ f
    change (veroneseStraighten (k := k) hr).symm (veroneseStraighten (k := k) hr f) ∈ _ at hmap
    rw [hback] at hmap
    convert hmap using 2
    ext z
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨MvPolynomial.X ⟨j.val + 1, by omega⟩, ⟨j, rfl⟩, ?_⟩
      change (veroneseStraighten (k := k) hr).symm (MvPolynomial.X ⟨j.val + 1, by omega⟩) =
        veroneseRegSeq hr j
      rw [← veroneseStraighten_veroneseRegSeq hr j, AlgEquiv.symm_apply_apply]
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨j, ?_⟩
      change veroneseRegSeq hr j =
        (veroneseStraighten (k := k) hr).symm (MvPolynomial.X ⟨j.val + 1, by omega⟩)
      rw [← veroneseStraighten_veroneseRegSeq hr j, AlgEquiv.symm_apply_apply]
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change ev (veroneseRegSeq hr j) = 0
    simp only [ev, veroneseRegSeq, map_sub, map_pow, MvPolynomial.aeval_X]
    rw [← pow_mul, zero_add, one_mul, sub_self]

/-- Reversed Veronese regular sequence `X_{r-2-j} - X_{r-1}^{j+2}` (`j : Fin (r - 1)`), obtained
from `veroneseRegSeq` by `MvPolynomial.rename Fin.rev`. -/
noncomputable def veroneseRegSeqRev (hr : 2 ≤ r) : Fin (r - 1) → MvPolynomial (Fin r) k :=
  fun j ↦ MvPolynomial.rename Fin.rev (veroneseRegSeq hr j)

/-- Evaluation formula for the `j`-th entry of `veroneseRegSeqRev hr`. -/
theorem veroneseRegSeqRev_apply (hr : 2 ≤ r) (j : Fin (r - 1)) :
    veroneseRegSeqRev (k := k) hr j = MvPolynomial.rename Fin.rev (veroneseRegSeq hr j) :=
  rfl

/-- `veroneseRegSeqRev hr` is a regular sequence in `MvPolynomial (Fin r) k`. -/
theorem isRegSeq_veroneseRegSeqRev (hr : 2 ≤ r) :
    IsRegSeq (veroneseRegSeqRev (k := k) hr) :=
  (isRegSeq_veroneseRegSeq (k := k) hr).of_equiv
    (MvPolynomial.renameEquiv k Fin.revPerm).toRingEquiv

end VeroneseChartEquiv

/-- Non-vacuity witness: for `r = 2` over `ℚ`, the initial Veronese regular sequence entry
`veroneseRegSeq (k := ℚ) (r := 2) le_rfl 0 = X₁ - X₀²` is nonzero. -/
theorem veroneseRegSeq_two_rat_ne_zero :
    veroneseRegSeq (k := ℚ) (r := 2) le_rfl 0 ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)) h
  simp [veroneseRegSeq_apply] at h0

end AlgebraicGeometry
