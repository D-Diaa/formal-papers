module

public import PaperLib.LinearAlgebra.Matrix.IwasawaDecomposition
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Group.Matrix

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Sequences

/-!
# Siegel Domains, Mahler Compactness, and Borel–Harish-Chandra Finiteness on `SL(n, ℝ)`

Formalizes Siegel domains `siegelDomain n t u` on `SL(n, ℝ)` via the Iwasawa (`KAN`) decomposition,
the Euclidean lattice systole `latticeSystoleSL`, Borel–Mahler systole comparison bounds,
compactness of systole-truncated Siegel domains, the unconditional Borel–Harish-Chandra finiteness
theorem for `SL(n, ℤ)`-translates of Siegel domains, and cusp sharpness witnesses in `SL(2, ℝ)`.

## Main declarations

* `Algebra.ArithmeticGroups.SiegelFiniteness.IsInSiegelDomain`,
  `Algebra.ArithmeticGroups.SiegelFiniteness.siegelDomain`: Siegel domain predicate and set.
* `Algebra.ArithmeticGroups.SiegelFiniteness.latticeSystoleSL`,
  `Algebra.ArithmeticGroups.SiegelFiniteness.latticeSystoleSL_pos`,
  `Algebra.ArithmeticGroups.SiegelFiniteness.latticeSystoleSL_mul_map_int`: Euclidean lattice
  systole on `SL(n, ℝ)`, strict positivity, and right `SL(n, ℤ)`-invariance.
* `Algebra.ArithmeticGroups.SiegelFiniteness.max_zpow_neg_mul_diag_zero_le_latticeSystoleSL`,
  `Algebra.ArithmeticGroups.SiegelFiniteness.isCompact_siegelDomain_inter_systole_ge`:
  Borel–Mahler systole comparison and compactness of truncated Siegel domains.
* `Algebra.ArithmeticGroups.SiegelFiniteness.orthogonal_apply_eq_zero_of_block_upper`,
  `Algebra.ArithmeticGroups.SiegelFiniteness.finite_siegelDomain_inter_translates`:
  block-diagonality of block upper-triangular orthogonal matrices and Borel–Harish-Chandra Siegel
  finiteness.
* `Algebra.ArithmeticGroups.SiegelFiniteness.modularS_mem_siegelDomain_inter_translates`,
  `Algebra.ArithmeticGroups.SiegelFiniteness.hyperbolicCuspSL2`,
  `Algebra.ArithmeticGroups.SiegelFiniteness.not_isCompact_siegelDomain_two`: `SL(2, ℤ)` witnesses
  and cusp non-compactness.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix MatrixGroups

namespace Algebra.ArithmeticGroups.SiegelFiniteness

/-! ### 1. Siegel domains on `SL(n, ℝ)` -/

section SiegelDomain

/-- An element `g ∈ SL(n, ℝ)` lies in the `(t, u)`-**Siegel domain** if `g.1 = R * diagonal d * Z`
is an Iwasawa decomposition satisfying `d i ≤ t * d (i + 1)` and `|Z i j| ≤ u` (`i < j`). -/
def IsInSiegelDomain {n : ℕ} (t u : ℝ) (g : SL(n, ℝ)) : Prop :=
  ∃ (R : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
    Matrix.IsIwasawaDecomposition g.1 R d Z ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩) ∧
      (∀ i j : Fin n, i < j → |Z i j| ≤ u)

/-- Definitional expansion of `IsInSiegelDomain`. -/
theorem isInSiegelDomain_def {n : ℕ} (t u : ℝ) (g : SL(n, ℝ)) :
    IsInSiegelDomain t u g ↔
      ∃ (R : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
        Matrix.IsIwasawaDecomposition g.1 R d Z ∧
          (∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩) ∧
          (∀ i j : Fin n, i < j → |Z i j| ≤ u) :=
  Iff.rfl

/-- The **Siegel domain** `𝔖_{t, u} ⊆ SL(n, ℝ)` with parameters `t` and `u`. -/
def siegelDomain (n : ℕ) (t u : ℝ) : Set SL(n, ℝ) :=
  {g | IsInSiegelDomain t u g}

@[scoped simp]
theorem mem_siegelDomain_iff {n : ℕ} {t u : ℝ} {g : SL(n, ℝ)} :
    g ∈ siegelDomain n t u ↔ IsInSiegelDomain t u g :=
  Iff.rfl

/-- Enlarging `(t, u)` preserves `IsInSiegelDomain`. -/
theorem IsInSiegelDomain.mono {n : ℕ} {t t' u u' : ℝ} {g : SL(n, ℝ)}
    (ht : t ≤ t') (hu : u ≤ u') (hg : IsInSiegelDomain t u g) :
    IsInSiegelDomain t' u' g := by
  obtain ⟨R, d, Z, hIwa, hd, hZ⟩ := hg
  refine ⟨R, d, Z, hIwa, fun i hi ↦ ?_, fun i j hij ↦ (hZ i j hij).trans hu⟩
  exact (hd i hi).trans (mul_le_mul_of_nonneg_right ht (hIwa.diag_pos ⟨i.val + 1, hi⟩).le)

/-- Monotonicity of `siegelDomain n t u` in `t` and `u`. -/
theorem siegelDomain_mono {n : ℕ} {t t' u u' : ℝ} (ht : t ≤ t') (hu : u ≤ u') :
    siegelDomain n t u ⊆ siegelDomain n t' u' :=
  fun _ hg ↦ hg.mono ht hu

/-- `1 : SL(n, ℝ)` satisfies `IsInSiegelDomain t u` when `1 ≤ t` and `0 ≤ u`. -/
theorem isInSiegelDomain_one (n : ℕ) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    IsInSiegelDomain t u (1 : SL(n, ℝ)) := by
  refine ⟨1, fun _ ↦ 1, 1, Matrix.IsIwasawaDecomposition.one n, fun _ _ ↦ by linarith, ?_⟩
  intro i j hij
  rw [Matrix.one_apply_ne hij.ne, abs_zero]
  exact hu

/-- `1 : SL(n, ℝ) ∈ siegelDomain n t u` when `1 ≤ t` and `0 ≤ u`. -/
theorem one_mem_siegelDomain (n : ℕ) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    (1 : SL(n, ℝ)) ∈ siegelDomain n t u :=
  isInSiegelDomain_one n ht hu

/-- Nonemptiness of `siegelDomain n t u` when `1 ≤ t` and `0 ≤ u`. -/
theorem siegelDomain_nonempty (n : ℕ) {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    (siegelDomain n t u).Nonempty :=
  ⟨1, one_mem_siegelDomain n ht hu⟩

private lemma diag_le_pow_sub_of_step {n : ℕ} {d : Fin n → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hstep : ∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ c * d ⟨i.val + 1, hi⟩) :
    ∀ (k : ℕ) (i j : Fin n), i ≤ j → j.val - i.val = k → d i ≤ c ^ k * d j := by
  intro k
  induction k with
  | zero =>
    intro i j _ _
    obtain rfl : i = j := Fin.ext (by omega)
    simp
  | succ k ih =>
    intro i j _ _
    have hi_lt : i.val + 1 < n := by omega
    have h2 := ih ⟨i.val + 1, hi_lt⟩ j (show i.val + 1 ≤ j.val by omega)
      (show j.val - (i.val + 1) = k by omega)
    calc
      d i ≤ c * d ⟨i.val + 1, hi_lt⟩ := hstep i hi_lt
      _ ≤ c * (c ^ k * d j) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = c ^ (k + 1) * d j := by
        rw [pow_succ']
        ring

/-- For positive `d : Fin n → ℝ` with `d i ≤ t * d (i + 1)`, `i ≤ j` implies
`d i ≤ (max t 1) ^ n * d j`. -/
theorem diag_le_max_pow_mul_of_step {n : ℕ} {d : Fin n → ℝ} {t : ℝ} (hd_pos : ∀ i, 0 < d i)
    (hstep : ∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩)
    {i j : Fin n} (hij : i ≤ j) :
    d i ≤ (max t 1) ^ n * d j := by
  have hc1 : 1 ≤ max t 1 := le_max_right t 1
  have hstep_c : ∀ (r : Fin n) (hr : r.val + 1 < n), d r ≤ max t 1 * d ⟨r.val + 1, hr⟩ :=
    fun r hr ↦ (hstep r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left t 1) (hd_pos ⟨r.val + 1, hr⟩).le)
  exact (diag_le_pow_sub_of_step hc1 hstep_c (j.val - i.val) i j hij rfl).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 (by omega)) (hd_pos j).le)

end SiegelDomain

/-! ### 2. Euclidean lattice systole, Borel–Mahler comparison, and truncated compactness -/

section SystoleAndMahler

private def systoleNormSet {n : ℕ} (g : SL(n, ℝ)) : Set ℝ :=
  {r : ℝ | ∃ v : Fin n → ℤ, v ≠ 0 ∧ r = ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v))‖}

/-- The **Euclidean lattice systole** of `g ∈ SL(n, ℝ)`, defined as the infimum of
`‖g v‖₂` over `v ∈ ℤⁿ \ {0}`. -/
noncomputable def latticeSystoleSL {n : ℕ} (g : SL(n, ℝ)) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin n → ℤ, v ≠ 0 ∧ r = ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v))‖}

/-- Definitional expansion of `latticeSystoleSL`. -/
theorem latticeSystoleSL_def {n : ℕ} (g : SL(n, ℝ)) :
    latticeSystoleSL g =
      sInf {r : ℝ | ∃ v : Fin n → ℤ, v ≠ 0 ∧ r = ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v))‖} :=
  rfl

private lemma systoleNormSet_bddBelow {n : ℕ} (g : SL(n, ℝ)) : BddBelow (systoleNormSet g) :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩

private lemma e0_int_ne_zero (n : ℕ) [NeZero n] : (Pi.single 0 1 : Fin n → ℤ) ≠ 0 :=
  fun h0 ↦ (one_ne_zero (α := ℤ)) (by simpa using congrFun h0 (0 : Fin n))

private lemma systoleNormSet_nonempty {n : ℕ} [NeZero n] (g : SL(n, ℝ)) :
    (systoleNormSet g).Nonempty :=
  ⟨_, Pi.single 0 1, e0_int_ne_zero n, rfl⟩

/-- Every nonzero `v ∈ ℤⁿ \ {0}` satisfies `latticeSystoleSL g ≤ ‖g v‖₂`. -/
theorem latticeSystoleSL_le_norm_mulVec {n : ℕ} (g : SL(n, ℝ))
    {v : Fin n → ℤ} (hv : v ≠ 0) :
    latticeSystoleSL g ≤ ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v))‖ :=
  csInf_le (systoleNormSet_bddBelow g) ⟨v, hv, rfl⟩

private lemma toLp_norm_sq_eq_sum {n : ℕ} (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i : Fin n, u i * u i := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa using sq (u i)

private lemma abs_apply_le_toLp_norm {n : ℕ} (u : Fin n → ℝ) (k : Fin n) :
    |u k| ≤ ‖WithLp.toLp 2 u‖ := by
  have hsq : |u k| ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := by
    rw [sq_abs, toLp_norm_sq_eq_sum]
    simpa [sq] using Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (u i)) (Finset.mem_univ k)
  nlinarith [abs_nonneg (u k), norm_nonneg (WithLp.toLp 2 u)]

private lemma norm_toLp_orthogonal_mulVec {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 (R.mulVec w)‖ = ‖WithLp.toLp 2 w‖ := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR
  have hsq : ‖WithLp.toLp 2 (R.mulVec w)‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [toLp_norm_sq_eq_sum, toLp_norm_sq_eq_sum]
    change (R.mulVec w) ⬝ᵥ (R.mulVec w) = w ⬝ᵥ w
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hRtR, Matrix.vecMul_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 (R.mulVec w)), norm_nonneg (WithLp.toLp 2 w)]

private lemma exists_diag_le_norm_mulVec_of_isIwasawa {n : ℕ} {Q R : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition Q R d Z) {v : Fin n → ℤ} (hv : v ≠ 0) :
    ∃ k : Fin n, d k ≤ ‖WithLp.toLp 2 (Q.mulVec (Int.cast ∘ v))‖ := by
  classical
  let supp : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hsupp_ne : supp.Nonempty :=
    let ⟨i, hi⟩ := Function.ne_iff.mp hv
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin n := supp.max' hsupp_ne
  have hvk_ne : v k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
  have hk_max : ∀ j : Fin n, k < j → v j = 0 := fun j hkj ↦
    by_contra fun hvj ↦
      not_lt_of_ge (Finset.le_max' supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)) hkj
  refine ⟨k, ?_⟩
  let u : Fin n → ℝ := (Matrix.diagonal d * Z).mulVec (Int.cast ∘ v)
  have hQ_norm : ‖WithLp.toLp 2 (Q.mulVec (Int.cast ∘ v))‖ = ‖WithLp.toLp 2 u‖ := by
    rw [hIwa.eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact norm_toLp_orthogonal_mulVec hIwa.orthogonal_mem u
  have huk : u k = d k * (v k : ℝ) := by
    change ((Matrix.diagonal d * Z).mulVec (Int.cast ∘ v)) k = d k * (v k : ℝ)
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    congr 1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · simp [hIwa.unipotent.apply_diag k]
    · intro j _ hjk
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · simp [hIwa.unipotent.apply_of_lt hlt]
      · exact absurd rfl hjk
      · simp [hk_max j hgt]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  have hv_abs : (1 : ℝ) ≤ |(v k : ℝ)| := by exact_mod_cast Int.one_le_abs hvk_ne
  have hdk_le : d k ≤ |u k| := by
    rw [huk, abs_mul, abs_of_pos (hIwa.diag_pos k)]
    nlinarith [hIwa.diag_pos k]
  exact hQ_norm ▸ hdk_le.trans (abs_apply_le_toLp_norm u k)

/-- Strict positivity of `latticeSystoleSL g` for every `g ∈ SL(n, ℝ)` (`n ≥ 1`). -/
theorem latticeSystoleSL_pos {n : ℕ} [NeZero n] (g : SL(n, ℝ)) :
    0 < latticeSystoleSL g := by
  have hIwa := Matrix.isIwasawaDecomposition_of_isUnit_det (g.2.symm ▸ isUnit_one)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (Matrix.iwasawaDiag g.1)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hIwa.diag_pos i
  refine hδ_pos.trans_le (le_csInf (systoleNormSet_nonempty g) ?_)
  rintro r ⟨v, hv, rfl⟩
  obtain ⟨k, hk⟩ := exists_diag_le_norm_mulVec_of_isIwasawa hIwa hv
  exact (Finset.inf'_le (Matrix.iwasawaDiag g.1) (Finset.mem_univ k)).trans hk

/-- **Borel–Mahler Systole Upper Bound**: if `g.1 = R * diagonal d * Z` is an Iwasawa
decomposition of `g ∈ SL(n, ℝ)`, then `latticeSystoleSL g ≤ d 0`. -/
theorem latticeSystoleSL_le_diag_zero_of_isIwasawaDecomposition {n : ℕ} [NeZero n]
    {g : SL(n, ℝ)} {R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hIwa : Matrix.IsIwasawaDecomposition g.1 R d Z) :
    latticeSystoleSL g ≤ d 0 := by
  let v : Fin n → ℤ := Pi.single 0 1
  have hle := latticeSystoleSL_le_norm_mulVec g (e0_int_ne_zero n)
  let u : Fin n → ℝ := (Matrix.diagonal d * Z).mulVec (Int.cast ∘ v)
  have hnorm_eq : ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v))‖ = ‖WithLp.toLp 2 u‖ := by
    rw [hIwa.eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact norm_toLp_orthogonal_mulVec hIwa.orthogonal_mem u
  have hu_apply : ∀ i : Fin n, u i = if i = 0 then d 0 else 0 := fun i ↦ by
    change ((Matrix.diagonal d * Z).mulVec (Int.cast ∘ v)) i = if i = 0 then d 0 else 0
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single 0]
    · by_cases hi0 : i = 0
      · subst hi0
        simp [v, hIwa.unipotent.apply_diag 0]
      · simp [v, hi0, hIwa.unipotent.apply_of_lt (Fin.pos_iff_ne_zero.mpr hi0)]
    · intro j _ hj0
      simp [v, Pi.single_eq_of_ne hj0]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = (d 0) ^ 2 := by
    rw [toLp_norm_sq_eq_sum, Finset.sum_eq_single 0]
    · simp [hu_apply 0, sq]
    · intro i _ hi0
      simp [hu_apply i, hi0]
    · exact fun h0 ↦ absurd (Finset.mem_univ 0) h0
  have hu_norm : ‖WithLp.toLp 2 u‖ = d 0 := by
    nlinarith [hIwa.diag_pos 0, norm_nonneg (WithLp.toLp 2 u)]
  rwa [hnorm_eq, hu_norm] at hle

/-- **Borel–Mahler Systole Lower Bound**: if `g.1 = R * diagonal d * Z` is an Iwasawa
decomposition with `d i ≤ t * d (i + 1)`, then
`(max t 1) ^ (-(n : ℤ)) * d 0 ≤ latticeSystoleSL g`. -/
theorem max_zpow_neg_mul_diag_zero_le_latticeSystoleSL {n : ℕ} [NeZero n]
    {g : SL(n, ℝ)} {R : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    {Z : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition g.1 R d Z)
    (hstep : ∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩) :
    (max t 1) ^ (-(n : ℤ)) * d 0 ≤ latticeSystoleSL g := by
  refine le_csInf (systoleNormSet_nonempty g) ?_
  rintro r ⟨v, hv, rfl⟩
  obtain ⟨k, hk⟩ := exists_diag_le_norm_mulVec_of_isIwasawa hIwa hv
  have hd0_le := diag_le_max_pow_mul_of_step hIwa.diag_pos hstep (Fin.zero_le k)
  have hc_pos : 0 < (max t 1) ^ n := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right t 1)) n
  rw [zpow_neg, zpow_natCast]
  have hmul := mul_le_mul_of_nonneg_left hd0_le (inv_nonneg.mpr hc_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
  exact hmul.trans hk

/-- **Borel–Mahler Systole Comparison on Siegel Domains**: every `g ∈ siegelDomain n t u` (`n ≥ 1`)
admits an Iwasawa decomposition `(R, d, Z)` satisfying `latticeSystoleSL g ≤ d 0` and
`(max t 1) ^ (-(n : ℤ)) * d 0 ≤ latticeSystoleSL g`. -/
theorem exists_iwasawa_systole_bounds_of_mem_siegelDomain {n : ℕ} [NeZero n]
    {t u : ℝ} {g : SL(n, ℝ)} (hg : g ∈ siegelDomain n t u) :
    ∃ (R : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
      Matrix.IsIwasawaDecomposition g.1 R d Z ∧
        latticeSystoleSL g ≤ d 0 ∧ (max t 1) ^ (-(n : ℤ)) * d 0 ≤ latticeSystoleSL g := by
  obtain ⟨R, d, Z, hIwa, hstep, _⟩ := hg
  exact ⟨R, d, Z, hIwa, latticeSystoleSL_le_diag_zero_of_isIwasawaDecomposition hIwa,
    max_zpow_neg_mul_diag_zero_le_latticeSystoleSL hIwa hstep⟩

@[scoped simp]
theorem latticeSystoleSL_one {n : ℕ} [NeZero n] :
    latticeSystoleSL (1 : SL(n, ℝ)) = 1 := by
  have hIwa := Matrix.IsIwasawaDecomposition.one n
  have hle := latticeSystoleSL_le_diag_zero_of_isIwasawaDecomposition (g := 1) hIwa
  have h := max_zpow_neg_mul_diag_zero_le_latticeSystoleSL (g := 1) (t := 1) hIwa
    (fun _ _ ↦ by linarith)
  exact le_antisymm hle (by simpa using h)

private lemma systoleNormSet_mul_map_subset {n : ℕ} (g : SL(n, ℝ)) (γ : SL(n, ℤ)) :
    systoleNormSet (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) ⊆
      systoleNormSet g := by
  rintro r ⟨v, hv, rfl⟩
  let w : Fin n → ℤ := γ.1.mulVec v
  have hw : w ≠ 0 := fun hw0 ↦ hv <| by
    have hinv : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    calc
      v = (1 : Matrix (Fin n) (Fin n) ℤ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((γ⁻¹).1 * γ.1).mulVec v := by rw [hinv]
      _ = (γ⁻¹).1.mulVec w := (Matrix.mulVec_mulVec v (γ⁻¹).1 γ.1).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  refine ⟨w, hw, ?_⟩
  congr 2
  rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  simp [w, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.mulVec, dotProduct]

/-- Right `SL(n, ℤ)`-invariance of `latticeSystoleSL`. -/
@[scoped simp]
theorem latticeSystoleSL_mul_map_int {n : ℕ} (g : SL(n, ℝ)) (γ : SL(n, ℤ)) :
    latticeSystoleSL (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) =
      latticeSystoleSL g := by
  let γR : SL(n, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  have hcancel : (g * γR) * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ = g := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hsub2 : systoleNormSet g ⊆ systoleNormSet (g * γR) := by
    conv_lhs => rw [← hcancel]
    exact systoleNormSet_mul_map_subset (g * γR) γ⁻¹
  change sInf (systoleNormSet (g * γR)) = sInf (systoleNormSet g)
  rw [Set.Subset.antisymm (systoleNormSet_mul_map_subset g γ) hsub2]

private lemma orthogonal_entry_abs_le_one {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i j : Fin n) :
    |R i j| ≤ 1 := by
  have hRtR : (Rᵀ * R) j j = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hRtR
  have hsq : |R i j| ^ 2 ≤ 1 := by
    rw [sq_abs, ← hRtR]
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ Rᵀ j k * R k j := fun k _ ↦ by
      simpa using mul_self_nonneg (R k j)
    simpa [sq] using Finset.single_le_sum hnn (Finset.mem_univ i)
  nlinarith [abs_nonneg (R i j)]

/-- Closedness of `{g : SL(n, ℝ) | ε ≤ latticeSystoleSL g}` in `SL(n, ℝ)`. -/
theorem isClosed_systole_ge {n : ℕ} [NeZero n] (ε : ℝ) :
    IsClosed {g : SL(n, ℝ) | ε ≤ latticeSystoleSL g} := by
  have heq : {g : SL(n, ℝ) | ε ≤ latticeSystoleSL g} =
      ⋂ (v : Fin n → ℤ) (_ : v ≠ 0),
        {g : SL(n, ℝ) | ε ≤ ‖WithLp.toLp 2 (g.1.mulVec (Int.cast ∘ v))‖} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun hε v hv ↦ hε.trans (latticeSystoleSL_le_norm_mulVec g hv), fun hall ↦ ?_⟩
    refine le_csInf (systoleNormSet_nonempty g) ?_
    rintro r ⟨v, hv, rfl⟩
    exact hall v hv
  rw [heq]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
  have hlin : Continuous (fun g : SL(n, ℝ) ↦ g.1.mulVec (Int.cast ∘ v)) :=
    continuous_subtype_val.matrix_mulVec continuous_const
  exact continuous_norm.comp
    ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hlin)

/-- **Compactness of Systole-Truncated Siegel Domains (Mahler's Criterion on Siegel Sets)**:
for `n ≥ 1`, `0 < t`, `0 ≤ u`, and `0 < ε`,
`siegelDomain n t u ∩ {g | ε ≤ latticeSystoleSL g}` is compact in `SL(n, ℝ)`. -/
theorem isCompact_siegelDomain_inter_systole_ge {n : ℕ} [NeZero n] {t u ε : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (hε : 0 < ε) :
    IsCompact (siegelDomain n t u ∩ {g : SL(n, ℝ) | ε ≤ latticeSystoleSL g}) := by
  set c : ℝ := max t 1
  have hc_pos : 0 < c ^ n := pow_pos (ht.trans_le (le_max_left t 1)) n
  set dmin : ℝ := ε / c ^ n
  have hdmin_pos : 0 < dmin := div_pos hε hc_pos
  set dmax : ℝ := (dmin ^ (n - 1))⁻¹
  set umax : ℝ := max u 1
  let K_SO : Set (Matrix (Fin n) (Fin n) ℝ) := {R | R * Rᵀ = 1 ∧ R.det = 1}
  let K_A : Set (Fin n → ℝ) :=
    {d | (∏ i, d i = 1) ∧ (∀ i, dmin ≤ d i ∧ d i ≤ dmax) ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩)}
  let K_U : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {Z | Z.IsUpperTriangular ∧ (∀ i, Z i i = 1) ∧ ∀ i j : Fin n, i < j → |Z i j| ≤ u}
  have hK_SO : IsCompact K_SO :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset
      ((isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
        continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const))
      fun R hR i j ↦ abs_le.mp
        (orthogonal_entry_abs_le_one ((Matrix.mem_orthogonalGroup_iff _ _).mpr hR.1) i j)
  have hK_A : IsCompact K_A := by
    refine (isCompact_univ_pi fun _ : Fin n ↦
      isCompact_Icc (a := dmin) (b := dmax)).of_isClosed_subset ?_ (fun d hd i _ ↦ hd.2.1 i)
    have h1 : IsClosed {d : Fin n → ℝ | ∏ i, d i = 1} := isClosed_eq
      (continuous_finsetProd (Finset.univ : Finset (Fin n)) fun i _ ↦ continuous_apply i)
      continuous_const
    have h2 : IsClosed {d : Fin n → ℝ | ∀ i, dmin ≤ d i ∧ d i ≤ dmax} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
    have h3 : IsClosed
        {d : Fin n → ℝ | ∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦
        isClosed_le (continuous_apply i)
          (continuous_const.mul (continuous_apply (⟨i.val + 1, hi⟩ : Fin n)))
    exact h1.inter (h2.inter h3)
  have hK_U : IsCompact K_U := by
    refine (isCompact_Icc (a := -umax) (b := umax)).matrix.of_isClosed_subset ?_ ?_
    · have hc1 : IsClosed {Z : Matrix (Fin n) (Fin n) ℝ | Z.IsUpperTriangular} := by
        change IsClosed {Z : Matrix (Fin n) (Fin n) ℝ | ∀ i j : Fin n, j < i → Z i j = 0}
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_id.matrix_elem i j) continuous_const
      have hc2 : IsClosed {Z : Matrix (Fin n) (Fin n) ℝ | ∀ i : Fin n, Z i i = 1} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦ isClosed_eq (continuous_id.matrix_elem i i) continuous_const
      have hc3 : IsClosed {Z : Matrix (Fin n) (Fin n) ℝ | ∀ i j : Fin n, i < j → |Z i j| ≤ u} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
          isClosed_le (continuous_abs.comp (continuous_id.matrix_elem i j)) continuous_const
      exact hc1.inter (hc2.inter hc3)
    · intro Z hZ i j
      change Z i j ∈ Set.Icc (-umax) umax
      rw [Set.mem_Icc, ← abs_le]
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact (hZ.2.2 i j hij).trans (le_max_left u 1)
      · rw [hZ.2.1 i, abs_one]
        exact le_max_right u 1
      · rw [hZ.1 hij, abs_zero]
        exact hu.trans (le_max_left u 1)
  let K_prod := K_SO ×ˢ (K_A ×ˢ K_U)
  have hdet_one : ∀ x : K_prod, (x.1.1 * Matrix.diagonal x.1.2.1 * x.1.2.2).det = 1 := fun x ↦ by
    have hZuni := (Matrix.isUnipotentUpperTriangular_def x.1.2.2).mpr ⟨x.2.2.2.1, x.2.2.2.2.1⟩
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, x.2.1.2, x.2.2.1.1, hZuni.det_eq_one]
    ring
  let ψ : K_prod → SL(n, ℝ) := fun x ↦ ⟨x.1.1 * Matrix.diagonal x.1.2.1 * x.1.2.2, hdet_one x⟩
  have hψ_cont : Continuous ψ := by
    let pA : K_prod → Fin n → ℝ := fun x ↦ x.1.2.1
    have hpA : Continuous pA := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
      (((continuous_fst.comp continuous_subtype_val).matrix_mul hpA.matrix_diagonal).matrix_mul
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  have : CompactSpace K_prod := isCompact_iff_compactSpace.mp (hK_SO.prod (hK_A.prod hK_U))
  have hset_eq : siegelDomain n t u ∩ {g : SL(n, ℝ) | ε ≤ latticeSystoleSL g} =
      Set.range ψ ∩ {g : SL(n, ℝ) | ε ≤ latticeSystoleSL g} := by
    ext g
    simp only [Set.mem_inter_iff, mem_siegelDomain_iff, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨⟨R, d, Z, hIwa, hstep, hZbd⟩, hε_le⟩
      refine ⟨?_, hε_le⟩
      have hSO := hIwa.mem_specialOrthogonalGroup_of_det_pos (g.2.symm ▸ zero_lt_one)
      have hd0_ge := hε_le.trans (latticeSystoleSL_le_diag_zero_of_isIwasawaDecomposition hIwa)
      have hdmin_le : ∀ i : Fin n, dmin ≤ d i := fun i ↦
        (div_le_iff₀' hc_pos).mpr
          (hd0_ge.trans (diag_le_max_pow_mul_of_step hIwa.diag_pos hstep (Fin.zero_le i)))
      have hd_box : ∀ i : Fin n, dmin ≤ d i ∧ d i ≤ dmax := fun i ↦ ⟨hdmin_le i, by
        have hcard : (Finset.univ.erase i).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        have hprod_ge : dmin ^ (n - 1) ≤ ∏ j ∈ Finset.univ.erase i, d j := by
          rw [← hcard, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ hdmin_pos.le) (fun j _ ↦ hdmin_le j)
        have hmul_eq := (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).trans
          (hIwa.prod_diag_eq_one_of_det_eq_one g.2)
        have hpow_pos : 0 < dmin ^ (n - 1) := pow_pos hdmin_pos (n - 1)
        have hmul_le := (mul_le_mul_of_nonneg_left hprod_ge (hIwa.diag_pos i).le).trans_eq hmul_eq
        have hdiv := mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr hpow_pos.le)
        rwa [mul_assoc, mul_inv_cancel₀ hpow_pos.ne', mul_one, one_mul] at hdiv⟩
      refine ⟨⟨(R, (d, Z)), ⟨(Matrix.mem_orthogonalGroup_iff _ _).mp hSO.1, hSO.2⟩,
        ⟨hIwa.prod_diag_eq_one_of_det_eq_one g.2, hd_box, hstep⟩,
        ⟨hIwa.unipotent.isUpperTriangular, hIwa.unipotent.apply_diag, hZbd⟩⟩,
        Subtype.ext hIwa.eq_mul.symm⟩
    · rintro ⟨⟨x, rfl⟩, hε_le⟩
      refine ⟨⟨x.1.1, x.1.2.1, x.1.2.2, ?_, x.2.2.1.2.2, x.2.2.2.2.2⟩, hε_le⟩
      rw [Matrix.isIwasawaDecomposition_def]
      exact ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr x.2.1.1,
        fun i ↦ hdmin_pos.trans_le (x.2.2.1.2.1 i).1,
        (Matrix.isUnipotentUpperTriangular_def _).mpr ⟨x.2.2.2.1, x.2.2.2.2.1⟩, rfl⟩
  rw [hset_eq]
  exact (isCompact_range hψ_cont).inter_right (isClosed_systole_ge ε)

end SystoleAndMahler

/-! ### 3. The Borel–Harish-Chandra Siegel finiteness theorem -/

section BorelHarishChandra

private noncomputable def diagInv {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (d i)⁻¹

private lemma diagonal_mul_diagInv {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Matrix.diagonal d * diagInv d = 1 := by
  rw [diagInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact mul_inv_cancel₀ (hd i).ne'

private lemma diagInv_mul_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    diagInv d * Matrix.diagonal d = 1 := by
  rw [diagInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact inv_mul_cancel₀ (hd i).ne'

private lemma mul_entry_abs_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {CA CB : ℝ}
    (hCA : 0 ≤ CA) (hA : ∀ i j, |A i j| ≤ CA) (hB : ∀ i j, |B i j| ≤ CB) (i j : Fin n) :
    |(A * B) i j| ≤ (n : ℝ) * (CA * CB) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ∑ k : Fin n, |A i k * B k j| ≤ ∑ _k : Fin n, CA * CB :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) hCA
  simpa [nsmul_eq_mul] using hsum

private lemma unipotent_inv_entry_abs_le {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hZ : Z.IsUnipotentUpperTriangular) (hu : 0 ≤ u)
    (hZbd : ∀ i j : Fin n, i < j → |Z i j| ≤ u) :
    ∀ i j : Fin n, |Z⁻¹ i j| ≤ (1 + (n : ℝ) * u) ^ n := by
  set b : ℝ := 1 + (n : ℝ) * u with hb_def
  have hb1 : 1 ≤ b := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hu]
  have hrec : ∀ (m : ℕ) (i j : Fin n), j.val - i.val = m → |Z⁻¹ i j| ≤ b ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i j hm
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hm_pos : 1 ≤ m := by omega
        have hmul0 : (Z * Z⁻¹) i j = 0 := by
          rw [Matrix.mul_nonsing_inv Z hZ.isUnit_det, Matrix.one_apply_ne hij.ne]
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          hZ.apply_diag i, one_mul] at hmul0
        have heq_neg : Z⁻¹ i j = - ∑ k ∈ Finset.univ.erase i, Z i k * Z⁻¹ k j := by linarith
        rw [heq_neg, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hnn : 0 ≤ u * b ^ (m - 1) := mul_nonneg hu (pow_nonneg (by linarith) (m - 1))
        have hterm : ∀ k ∈ Finset.univ.erase i, |Z i k * Z⁻¹ k j| ≤ u * b ^ (m - 1) := by
          intro k hk
          rcases lt_trichotomy k i with hlt | rfl | hgt
          · rw [hZ.apply_of_lt hlt, zero_mul, abs_zero]
            exact hnn
          · exact absurd rfl (Finset.mem_erase.mp hk).1
          · by_cases hkj : k ≤ j
            · have hih : |Z⁻¹ k j| ≤ b ^ (m - 1) :=
                (ih (j.val - k.val) (by omega) k j rfl).trans (pow_le_pow_right₀ hb1 (by omega))
              rw [abs_mul]
              exact mul_le_mul (hZbd i k hgt) hih (abs_nonneg _) hu
            · rw [hZ.inv.apply_of_lt (not_le.mp hkj), mul_zero, abs_zero]
              exact hnn
        have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_card (Finset.erase_subset i Finset.univ)).trans_eq
            (Finset.card_fin n)
        have hbm : b * b ^ (m - 1) = b ^ m := by
          conv_rhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
        calc
          ∑ k ∈ Finset.univ.erase i, |Z i k * Z⁻¹ k j| ≤
              ((Finset.univ.erase i).card : ℝ) * (u * b ^ (m - 1)) := by
            simpa [nsmul_eq_mul] using Finset.sum_le_sum hterm
          _ ≤ (n : ℝ) * (u * b ^ (m - 1)) := mul_le_mul_of_nonneg_right hcard hnn
          _ = ((n : ℝ) * u) * b ^ (m - 1) := by ring
          _ ≤ b * b ^ (m - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) (m - 1))
          _ = b ^ m := hbm
      · obtain rfl : m = 0 := by omega
        rw [hZ.inv.apply_diag i, abs_one, pow_zero]
      · rw [hZ.inv.apply_of_lt hij, abs_zero]
        exact pow_nonneg (by linarith) m
  exact fun i j ↦ (hrec (j.val - i.val) i j rfl).trans (pow_le_pow_right₀ hb1 (by omega))

private noncomputable def unipEntryBound (n : ℕ) (u : ℝ) : ℝ :=
  (1 + u) + (1 + (n : ℝ) * u) ^ n

private lemma unipEntryBound_ge_one (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ unipEntryBound n u := by
  have hpow : 0 ≤ (1 + (n : ℝ) * u) ^ n :=
    pow_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hu]) n
  dsimp [unipEntryBound]
  linarith

private lemma unipotent_both_entry_abs_le {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hZ : Z.IsUnipotentUpperTriangular) (hu : 0 ≤ u)
    (hZbd : ∀ i j : Fin n, i < j → |Z i j| ≤ u) :
    (∀ i j : Fin n, |Z i j| ≤ unipEntryBound n u) ∧
      (∀ i j : Fin n, |Z⁻¹ i j| ≤ unipEntryBound n u) := by
  have h1 : 1 ≤ unipEntryBound n u := unipEntryBound_ge_one n hu
  have hpow : 0 ≤ (1 + (n : ℝ) * u) ^ n :=
    pow_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hu]) n
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hij
    · have h := hZbd i j hij
      dsimp [unipEntryBound]
      linarith
    · rwa [hZ.apply_diag i, abs_one]
    · rw [hZ.apply_of_lt hij, abs_zero]
      linarith
  · have h := unipotent_inv_entry_abs_le hZ hu hZbd i j
    dsimp [unipEntryBound]
    linarith

private lemma conj_unipotent_entry_abs_le {n : ℕ} {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {t B : ℝ} (hd : ∀ i, 0 < d i)
    (hstep : ∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩)
    (hM : M.IsUnipotentUpperTriangular) (hB1 : 1 ≤ B) (hMbd : ∀ a b, |M a b| ≤ B)
    (a b : Fin n) :
    |(Matrix.diagonal d * M * diagInv d) a b| ≤ (max t 1) ^ n * B := by
  have hentry : (Matrix.diagonal d * M * diagInv d) a b = d a * M a b * (d b)⁻¹ := by
    simp [diagInv]
  rw [hentry]
  have hpow1 : 1 ≤ (max t 1) ^ n := one_le_pow₀ (le_max_right t 1)
  rcases lt_trichotomy a b with hab | rfl | hab
  · have hle := diag_le_max_pow_mul_of_step hd hstep hab.le
    have hratio : d a * (d b)⁻¹ ≤ (max t 1) ^ n := by
      have hmul := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (hd b).le)
      rwa [mul_assoc, mul_inv_cancel₀ (hd b).ne', mul_one] at hmul
    rw [mul_right_comm, abs_mul, abs_of_pos (mul_pos (hd a) (inv_pos.mpr (hd b)))]
    exact mul_le_mul hratio (hMbd a b) (abs_nonneg _) (by linarith)
  · rw [hM.apply_diag a, mul_one, mul_inv_cancel₀ (hd a).ne', abs_one]
    nlinarith
  · rw [hM.apply_of_lt hab, mul_zero, zero_mul, abs_zero]
    nlinarith

private noncomputable def siegelCrossBound (n : ℕ) (t u t' u' : ℝ) : ℝ :=
  (n : ℝ) * (((n : ℝ) * ((max t 1) ^ n * unipEntryBound n u)) *
    ((n : ℝ) * ((max t' 1) ^ n * unipEntryBound n u')))

private lemma step1_cross_ratio_entry_le {n : ℕ} {t u t' u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u')
    {R R' Z Z' Γ : Matrix (Fin n) (Fin n) ℝ} {d d' : Fin n → ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition (R * Matrix.diagonal d * Z) R d Z)
    (hstep : ∀ (i : Fin n) (hi : i.val + 1 < n), d i ≤ t * d ⟨i.val + 1, hi⟩)
    (hZbd : ∀ i j : Fin n, i < j → |Z i j| ≤ u)
    (hIwa' : Matrix.IsIwasawaDecomposition (R' * Matrix.diagonal d' * Z') R' d' Z')
    (hstep' : ∀ (i : Fin n) (hi : i.val + 1 < n), d' i ≤ t' * d' ⟨i.val + 1, hi⟩)
    (hZ'bd : ∀ i j : Fin n, i < j → |Z' i j| ≤ u')
    (hrel : (R * Matrix.diagonal d * Z) * Γ = R' * Matrix.diagonal d' * Z') (i j : Fin n) :
    |(d i / d' j) * Γ i j| ≤ siegelCrossBound n t u t' u' := by
  let Ninv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d * Z⁻¹ * diagInv d
  let N' : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d' * Z' * diagInv d'
  let Hinv : Matrix (Fin n) (Fin n) ℝ := Ninv * Rᵀ
  let H' : Matrix (Fin n) (Fin n) ℝ := R' * N'
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hIwa.orthogonal_mem
  have hZinvZ : Z⁻¹ * Z = 1 := Matrix.nonsing_inv_mul Z hIwa.unipotent.isUnit_det
  have hDinvD : diagInv d * Matrix.diagonal d = 1 := diagInv_mul_diagonal hIwa.diag_pos
  have hH'_eq : H' = R * Matrix.diagonal d * Z * Γ * diagInv d' := by
    dsimp only [H', N']
    rw [← Matrix.mul_assoc R', ← Matrix.mul_assoc R', ← hrel]
  have hconj_eq : Hinv * H' = Matrix.diagonal d * Γ * diagInv d' := calc
    Hinv * H' = Matrix.diagonal d * Z⁻¹ * diagInv d * (Rᵀ * R) *
        Matrix.diagonal d * Z * Γ * diagInv d' := by
      rw [hH'_eq]
      simp only [Hinv, Ninv, Matrix.mul_assoc]
    _ = Matrix.diagonal d * Z⁻¹ * (diagInv d * Matrix.diagonal d) * Z * Γ * diagInv d' := by
      rw [hRtR, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d * (Z⁻¹ * Z) * Γ * diagInv d' := by
      rw [hDinvD, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d * Γ * diagInv d' := by rw [hZinvZ, Matrix.mul_one]
  have hNinv_bd := conj_unipotent_entry_abs_le hIwa.diag_pos hstep hIwa.unipotent.inv
    (unipEntryBound_ge_one n hu) (unipotent_both_entry_abs_le hIwa.unipotent hu hZbd).2
  have hN'_bd := conj_unipotent_entry_abs_le hIwa'.diag_pos hstep' hIwa'.unipotent
    (unipEntryBound_ge_one n hu') (unipotent_both_entry_abs_le hIwa'.unipotent hu' hZ'bd).1
  have hc_nn : 0 ≤ (max t 1) ^ n * unipEntryBound n u :=
    mul_nonneg (pow_nonneg (by linarith [le_max_right t 1]) n)
      (by linarith [unipEntryBound_ge_one n hu])
  have hHinv_bd : ∀ a b, |Hinv a b| ≤ (n : ℝ) * ((max t 1) ^ n * unipEntryBound n u) :=
    fun a b ↦ (mul_entry_abs_le hc_nn hNinv_bd
      (fun r c ↦ orthogonal_entry_abs_le_one hIwa.orthogonal_mem c r) a b).trans_eq (by ring)
  have hH'_bd : ∀ a b, |H' a b| ≤ (n : ℝ) * ((max t' 1) ^ n * unipEntryBound n u') :=
    fun a b ↦ (mul_entry_abs_le zero_le_one
      (fun r c ↦ orthogonal_entry_abs_le_one hIwa'.orthogonal_mem r c) hN'_bd a b).trans_eq
      (by ring)
  have hprod_bd := mul_entry_abs_le (mul_nonneg (Nat.cast_nonneg n) hc_nn) hHinv_bd hH'_bd i j
  have hlhs : (Matrix.diagonal d * Γ * diagInv d') i j = (d i / d' j) * Γ i j := by
    simp [diagInv, div_eq_mul_inv, mul_right_comm]
  rwa [hconj_eq, hlhs] at hprod_bd

private noncomputable def squashRatio (r : ℝ) : ℝ := r / (1 + r)

private lemma squashRatio_mem_Icc {r : ℝ} (hr : 0 < r) : squashRatio r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hr.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma squashRatio_inv {r : ℝ} (hr : 0 < r) : squashRatio r⁻¹ = 1 - squashRatio r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have h1r : 1 + r ≠ 0 := by linarith
  have h1rinv : 1 + r⁻¹ ≠ 0 := by positivity
  unfold squashRatio
  field_simp
  ring

private lemma eventually_gt_of_tendsto_squashRatio_one {r : ℕ → ℝ} (hr : ∀ m, 0 < r m)
    (hlim : Filter.Tendsto (fun m ↦ squashRatio (r m)) Filter.atTop (nhds 1)) (C : ℝ) :
    ∀ᶠ m in Filter.atTop, C < r m := by
  set K : ℝ := 1 + max C 0 with hK_def
  have hK : 0 < 1 + K := by linarith [le_max_right C 0]
  refine ((tendsto_order.mp hlim).1 (K / (1 + K)) ((div_lt_one hK).mpr (by linarith))).mono
    fun m hm ↦ ?_
  rw [squashRatio, lt_div_iff₀ (by linarith [hr m])] at hm
  have hmul := mul_lt_mul_of_pos_left hm hK
  rw [← mul_assoc, mul_div_cancel₀ K hK.ne'] at hmul
  linarith [le_max_left C 0]

private lemma exists_eventually_le_of_tendsto_squashRatio_lt_one {r : ℕ → ℝ}
    (hr : ∀ m, 0 < r m) {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlim : Filter.Tendsto (fun m ↦ squashRatio (r m)) Filter.atTop (nhds α)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ m in Filter.atTop, r m ≤ B := by
  set δ : ℝ := (1 - α) / 2 with hδ_def
  have hδ_pos : 0 < δ := by linarith
  refine ⟨max (1 / δ) 1, le_max_right _ _,
    ((tendsto_order.mp hlim).2 (1 - δ) (by linarith)).mono fun m hm ↦ ?_⟩
  rw [squashRatio, div_lt_iff₀ (by linarith [hr m])] at hm
  exact ((lt_div_iff₀' hδ_pos).mpr (by linarith)).le.trans (le_max_left _ _)

private lemma exists_eventually_ge_of_tendsto_squashRatio_pos {r : ℕ → ℝ}
    (hr : ∀ m, 0 < r m) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlim : Filter.Tendsto (fun m ↦ squashRatio (r m)) Filter.atTop (nhds α)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in Filter.atTop, δ ≤ r m := by
  have hinv_pos : ∀ m, 0 < (r m)⁻¹ := fun m ↦ inv_pos.mpr (hr m)
  have heq : (fun m ↦ squashRatio (r m)⁻¹) = fun m ↦ 1 - squashRatio (r m) :=
    funext fun m ↦ squashRatio_inv (hr m)
  obtain ⟨B, hB1, hev⟩ := exists_eventually_le_of_tendsto_squashRatio_lt_one hinv_pos
    (by linarith) (by linarith) (heq ▸ tendsto_const_nhds.sub hlim)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  exact ⟨B⁻¹, inv_pos.mpr hB_pos, hev.mono fun m hm ↦ (inv_le_comm₀ hB_pos (hr m)).mpr hm⟩

private lemma eventually_int_eq_zero_of_eventually_gt {r : ℕ → ℝ} {z : ℕ → ℤ} {M₀ : ℝ}
    (hr : ∀ m, 0 < r m) (hbd : ∀ m, |r m * (z m : ℝ)| ≤ M₀)
    (hgt : ∀ᶠ m in Filter.atTop, M₀ < r m) :
    ∀ᶠ m in Filter.atTop, z m = 0 := by
  refine hgt.mono fun m hm ↦ by_contra fun hne ↦ ?_
  have h1 : (1 : ℝ) ≤ |(z m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hle : r m ≤ |r m * (z m : ℝ)| := by
    rw [abs_mul, abs_of_pos (hr m)]
    nlinarith [hr m]
  linarith [hbd m]

private lemma not_isUnit_det_of_cols_le_zero_rows_ge {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (k : Fin n)
    (hzero : ∀ i j : Fin n, i ≤ k → k ≤ j → A j i = 0) :
    ¬ IsUnit A.det := by
  intro hunit
  let v : {i : Fin n // i ≤ k} → (Fin n → ℝ) := fun i ↦ A.col i.1
  have hv : LinearIndependent ℝ v :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hunit.ne_zero).comp
      Subtype.val Subtype.val_injective
  let π : (Fin n → ℝ) →ₗ[ℝ] ({j : Fin n // j < k} → ℝ) :=
    { toFun := fun f j ↦ f j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπv : LinearIndependent ℝ (π ∘ v) := by
    rw [linearIndependent_iff'] at hv ⊢
    intro s c hsum
    apply hv s c
    ext j
    by_cases hjk : j < k
    · simpa [π, Finset.sum_apply] using congrFun hsum ⟨j, hjk⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change c i * A j i.1 = 0
      rw [hzero i.1 j i.2 (not_lt.mp hjk), mul_zero]
  have hcard_le : Fintype.card {i : Fin n // i ≤ k} ≤ Fintype.card {j : Fin n // j < k} := by
    simpa using hπv.fintype_card_le_finrank
  let emb : {j : Fin n // j < k} → {i : Fin n // i ≤ k} := fun j ↦ ⟨j.1, j.2.le⟩
  have hemb_inj : Function.Injective emb :=
    fun _ _ hab ↦ Subtype.ext (congrArg (fun x : {i : Fin n // i ≤ k} ↦ x.1) hab)
  have hssub : Finset.univ.image emb ⊂ (Finset.univ : Finset {i : Fin n // i ≤ k}) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun hall ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (hall.symm ▸ Finset.mem_univ (⟨k, le_rfl⟩ : {i : Fin n // i ≤ k}))
    exact j.2.ne (congrArg Subtype.val hj)
  have himg := (Finset.card_image_of_injective Finset.univ hemb_inj).trans Finset.card_univ
  have hlt : Fintype.card {j : Fin n // j < k} < Fintype.card {i : Fin n // i ≤ k} := by
    rw [← himg, ← Finset.card_univ]
    exact Finset.card_lt_card hssub
  omega

/-- **Block-Diagonality of Block Upper-Triangular Orthogonal Matrices**: if `U ∈ O(n)` vanishes on
`{(i, j) | j ≤ r < i}`, then it also vanishes on `{(i, j) | i ≤ r < j}`. -/
theorem orthogonal_apply_eq_zero_of_block_upper {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (r : Fin n)
    (hlower : ∀ i j : Fin n, j ≤ r → r < i → U i j = 0) :
    ∀ i j : Fin n, i ≤ r → r < j → U i j = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ k ≤ r
  let T : Finset (Fin n) := Finset.univ.filter fun k ↦ ¬ k ≤ r
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU
  have hcol_sum : ∑ j ∈ S, ∑ i ∈ S, U i j * U i j = (S.card : ℝ) := by
    have h1 : ∀ j ∈ S, ∑ i ∈ S, U i j * U i j = 1 := fun j hj ↦ by
      have hdiag : (Uᵀ * U) j j = 1 := by rw [hUtU, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at hdiag
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ≤ r)
        (fun i ↦ U i j * U i j)
      have hT0 : ∑ i ∈ T, U i j * U i j = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [hlower i j (Finset.mem_filter.mp hj).2 (not_le.mp (Finset.mem_filter.mp hi).2),
          mul_zero]
      have huniv : ∑ i : Fin n, U i j * U i j = 1 := by simpa using hdiag
      linarith
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
  have hrow_sum : (∑ i ∈ S, ∑ j ∈ S, U i j * U i j) +
      (∑ i ∈ S, ∑ j ∈ T, U i j * U i j) = (S.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i ∈ S, (∑ j ∈ S, U i j * U i j) + (∑ j ∈ T, U i j * U i j) = 1 := fun i _ ↦ by
      have hdiag : (U * Uᵀ) i i = 1 := by rw [hUUt, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at hdiag
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ≤ r)
        (fun j ↦ U i j * U i j)
      have huniv : ∑ j : Fin n, U i j * U i j = 1 := by simpa using hdiag
      linarith
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
  have hcomm : ∑ i ∈ S, ∑ j ∈ S, U i j * U i j = ∑ j ∈ S, ∑ i ∈ S, U i j * U i j :=
    Finset.sum_comm
  have hall_i := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (U i j))).mp (by linarith :
      ∑ i ∈ S, ∑ j ∈ T, U i j * U i j = 0)
  intro i j hir hrj
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
    mul_self_nonneg (U i k))).mp (hall_i i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir⟩))
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mpr hrj⟩))

private def IsBlockUpperAt {n : ℕ} (r : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, j ≤ r → r < i → M i j = 0

private lemma isBlockUpperAt_of_isUpperTriangular {n : ℕ} (r : Fin n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsUpperTriangular) : IsBlockUpperAt r M :=
  fun _ _ hj hi ↦ hM (lt_of_le_of_lt hj hi)

private lemma IsBlockUpperAt.mul {n : ℕ} {r : Fin n} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsBlockUpperAt r A) (hB : IsBlockUpperAt r B) : IsBlockUpperAt r (A * B) := by
  intro i j hj hi
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkr : k ≤ r
  · rw [hA i k hkr hi, zero_mul]
  · rw [hB k j hj (not_le.mp hkr), mul_zero]

private lemma not_tendsto_squashRatio_one_diag {n : ℕ} {t t' M₀ : ℝ}
    {d d' : ℕ → Fin n → ℝ} {Γ : ℕ → SL(n, ℤ)} (hM₀ : 0 < M₀)
    (hd_pos : ∀ m i, 0 < d m i) (hd'_pos : ∀ m i, 0 < d' m i)
    (hstep : ∀ (m : ℕ) (i : Fin n) (hi : i.val + 1 < n), d m i ≤ t * d m ⟨i.val + 1, hi⟩)
    (hstep' : ∀ (m : ℕ) (i : Fin n) (hi : i.val + 1 < n), d' m i ≤ t' * d' m ⟨i.val + 1, hi⟩)
    (hbd : ∀ m i j, |(d m j / d' m i) * ((Γ m).1 j i : ℝ)| ≤ M₀) (k : Fin n) :
    ¬ Filter.Tendsto (fun m ↦ squashRatio (d m k / d' m k)) Filter.atTop (nhds 1) := by
  intro hlim
  set c₁ : ℝ := (max t 1) ^ n
  set c₂ : ℝ := (max t' 1) ^ n
  have hc₁_pos : 0 < c₁ := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right t 1)) n
  set C : ℝ := (M₀ + 1) * c₁ * c₂
  have hev_k := eventually_gt_of_tendsto_squashRatio_one
    (fun m ↦ div_pos (hd_pos m k) (hd'_pos m k)) hlim C
  have hev_zero : ∀ i j : Fin n, ∀ᶠ m in Filter.atTop, i ≤ k → k ≤ j → (Γ m).1 j i = 0 := by
    intro i j
    by_cases hij : i ≤ k ∧ k ≤ j
    · have hgt : ∀ᶠ m in Filter.atTop, M₀ < d m j / d' m i := hev_k.mono fun m hm ↦ by
        have hdk := diag_le_max_pow_mul_of_step (hd_pos m) (hstep m) hij.2
        have hd'i := diag_le_max_pow_mul_of_step (hd'_pos m) (hstep' m) hij.1
        rw [lt_div_iff₀ (hd'_pos m k)] at hm
        have hprod : c₁ * (M₀ * d' m i) < c₁ * d m j := calc
          c₁ * (M₀ * d' m i) < c₁ * ((M₀ + 1) * d' m i) := by nlinarith [hd'_pos m i, hc₁_pos]
          _ ≤ c₁ * ((M₀ + 1) * (c₂ * d' m k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd'i (by linarith)) hc₁_pos.le
          _ = C * d' m k := by
            dsimp [C]
            ring
          _ < d m k := hm
          _ ≤ c₁ * d m j := hdk
        exact (lt_div_iff₀ (hd'_pos m i)).mpr (lt_of_mul_lt_mul_left hprod hc₁_pos.le)
      exact (eventually_int_eq_zero_of_eventually_gt
        (fun m ↦ div_pos (hd_pos m j) (hd'_pos m i)) (fun m ↦ hbd m i j) hgt).mono
        fun _ hm _ _ ↦ hm
    · exact Filter.Eventually.of_forall fun _ hi hj ↦ absurd ⟨hi, hj⟩ hij
  obtain ⟨m, hm⟩ := (Filter.eventually_all.mpr fun i ↦
    Filter.eventually_all.mpr fun j ↦ hev_zero i j).exists
  let A : Matrix (Fin n) (Fin n) ℝ := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (Γ m)).1
  have hA_unit : IsUnit A.det :=
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (Γ m)).2.symm ▸ isUnit_one
  refine not_isUnit_det_of_cols_le_zero_rows_ge k (fun i j hi hj ↦ ?_) hA_unit
  simp only [A, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Int.coe_castRingHom,
    hm i j hi hj, Int.cast_zero]

private lemma step4_eventually_blockUpper {n : ℕ} {t t' M₀ : ℝ}
    {d d' : ℕ → Fin n → ℝ} {γ : ℕ → SL(n, ℤ)} (hM₀ : 0 < M₀)
    (hd_pos : ∀ m i, 0 < d m i) (hd'_pos : ∀ m i, 0 < d' m i)
    (hstep : ∀ (m : ℕ) (i : Fin n) (hi : i.val + 1 < n), d m i ≤ t * d m ⟨i.val + 1, hi⟩)
    (hstep' : ∀ (m : ℕ) (i : Fin n) (hi : i.val + 1 < n), d' m i ≤ t' * d' m ⟨i.val + 1, hi⟩)
    (hbd_fwd : ∀ m i j, |(d m i / d' m j) * ((γ m).1 i j : ℝ)| ≤ M₀)
    (r : Fin n) (hr : r.val + 1 < n) {δ_r : ℝ} (hδ_pos : 0 < δ_r)
    (hδ_ev : ∀ᶠ m in Filter.atTop, δ_r ≤ d m r / d' m r)
    (hgap_lim : Filter.Tendsto (fun m ↦ squashRatio (d m ⟨r.val + 1, hr⟩ / d m r))
      Filter.atTop (nhds 1)) :
    ∀ᶠ m in Filter.atTop,
      IsBlockUpperAt r (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ m)).1 := by
  set c₁ : ℝ := (max t 1) ^ n
  set c₂ : ℝ := (max t' 1) ^ n
  have hc₁_pos : 0 < c₁ := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right t 1)) n
  have hc₂_pos : 0 < c₂ := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right t' 1)) n
  set C : ℝ := (M₀ + 1) * c₁ * c₂ / δ_r
  have hC_pos : 0 < C := by positivity
  have hev_gap := eventually_gt_of_tendsto_squashRatio_one
    (fun m ↦ div_pos (hd_pos m ⟨r.val + 1, hr⟩) (hd_pos m r)) hgap_lim C
  have hev_ij : ∀ i j : Fin n, ∀ᶠ m in Filter.atTop, j ≤ r → r < i →
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ m)).1 i j = 0 := by
    intro i j
    by_cases hij : j ≤ r ∧ r < i
    · have hgt : ∀ᶠ m in Filter.atTop, M₀ < d m i / d' m j :=
        (hev_gap.and hδ_ev).mono fun m ⟨hgap, hδr⟩ ↦ by
          have hdi := diag_le_max_pow_mul_of_step (hd_pos m) (hstep m)
            (show (⟨r.val + 1, hr⟩ : Fin n) ≤ i from hij.2)
          have hd'j := diag_le_max_pow_mul_of_step (hd'_pos m) (hstep' m) hij.1
          rw [lt_div_iff₀ (hd_pos m r)] at hgap
          rw [le_div_iff₀ (hd'_pos m r)] at hδr
          have hprod : c₁ * (M₀ * d' m j) < c₁ * d m i := calc
            c₁ * (M₀ * d' m j) < c₁ * ((M₀ + 1) * d' m j) := by nlinarith [hd'_pos m j, hc₁_pos]
            _ ≤ c₁ * ((M₀ + 1) * (c₂ * d' m r)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd'j (by linarith)) hc₁_pos.le
            _ = C * (δ_r * d' m r) := by
              rw [show C = (M₀ + 1) * c₁ * c₂ / δ_r from rfl]
              field_simp [hδ_pos.ne']
            _ ≤ C * d m r := mul_le_mul_of_nonneg_left hδr hC_pos.le
            _ < d m ⟨r.val + 1, hr⟩ := hgap
            _ ≤ c₁ * d m i := hdi
          exact (lt_div_iff₀ (hd'_pos m j)).mpr (lt_of_mul_lt_mul_left hprod hc₁_pos.le)
      exact (eventually_int_eq_zero_of_eventually_gt
        (fun m ↦ div_pos (hd_pos m i) (hd'_pos m j)) (fun m ↦ hbd_fwd m i j) hgt).mono
        fun m hm _ _ ↦ by simp [Matrix.SpecialLinearGroup.map_apply_coe, hm]
    · exact Filter.Eventually.of_forall fun _ hj hi ↦ absurd ⟨hj, hi⟩ hij
  exact Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hev_ij i j

private lemma step5_conj_mem_orthogonal {n : ℕ} {R R' Z Z' Γ : Matrix (Fin n) (Fin n) ℝ}
    {d d' : Fin n → ℝ}
    (hIwa : Matrix.IsIwasawaDecomposition (R * Matrix.diagonal d * Z) R d Z)
    (hIwa' : Matrix.IsIwasawaDecomposition (R' * Matrix.diagonal d' * Z') R' d' Z')
    (hrel : (R * Matrix.diagonal d * Z) * Γ = R' * Matrix.diagonal d' * Z') :
    Matrix.diagonal d * (Z * Γ * Z'⁻¹) * diagInv d' ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hRtR := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hIwa.orthogonal_mem
  have hR'R't := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hIwa'.orthogonal_mem
  have hZ'inv := Matrix.mul_nonsing_inv Z' hIwa'.unipotent.isUnit_det
  have hD'inv := diagonal_mul_diagInv hIwa'.diag_pos
  have h1 := congrArg (fun M ↦ Rᵀ * M * Z'⁻¹ * diagInv d') hrel
  have hlhs : Rᵀ * (R * Matrix.diagonal d * Z * Γ) * Z'⁻¹ * diagInv d' =
      Matrix.diagonal d * (Z * Γ * Z'⁻¹) * diagInv d' := calc
    Rᵀ * (R * Matrix.diagonal d * Z * Γ) * Z'⁻¹ * diagInv d' =
        (Rᵀ * R) * Matrix.diagonal d * (Z * Γ * Z'⁻¹) * diagInv d' := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal d * (Z * Γ * Z'⁻¹) * diagInv d' := by rw [hRtR, Matrix.one_mul]
  have hrhs : Rᵀ * (R' * Matrix.diagonal d' * Z') * Z'⁻¹ * diagInv d' = Rᵀ * R' := calc
    Rᵀ * (R' * Matrix.diagonal d' * Z') * Z'⁻¹ * diagInv d' =
        Rᵀ * R' * Matrix.diagonal d' * (Z' * Z'⁻¹) * diagInv d' := by
      simp only [Matrix.mul_assoc]
    _ = Rᵀ * R' * (Matrix.diagonal d' * diagInv d') := by
      rw [hZ'inv, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = Rᵀ * R' := by rw [hD'inv, Matrix.mul_one]
  rw [hlhs.symm.trans (h1.trans hrhs), Matrix.mem_orthogonalGroup_iff]
  calc
    (Rᵀ * R') * (Rᵀ * R')ᵀ = Rᵀ * (R' * R'ᵀ) * R := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hR'R't, Matrix.mul_one, hRtR]

private lemma diag_upper_of_bounded_upsteps {n : ℕ} {d : Fin n → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (i : Fin n) :
    ∀ (k : ℕ) (j : Fin n), i ≤ j → j.val - i.val = k →
      (∀ (r : Fin n) (hr : r.val + 1 < n), i ≤ r → r < j → d ⟨r.val + 1, hr⟩ ≤ C * d r) →
      d j ≤ C ^ k * d i := by
  intro k
  induction k with
  | zero =>
    intro j _ _ _
    obtain rfl : i = j := Fin.ext (by omega)
    simp
  | succ k ih =>
    intro j _ _ hup
    let r : Fin n := ⟨j.val - 1, by omega⟩
    have hr_succ : r.val + 1 < n := by
      change (j.val - 1) + 1 < n
      omega
    have hr_eq_j : (⟨r.val + 1, hr_succ⟩ : Fin n) = j :=
      Fin.ext (show (j.val - 1) + 1 = j.val by omega)
    have hir : i ≤ r := show i.val ≤ j.val - 1 by omega
    have hrj : r < j := show j.val - 1 < j.val by omega
    have hih := ih r hir (show (j.val - 1) - i.val = k by omega)
      fun s hs his hsr ↦ hup s hs his (hsr.trans hrj)
    calc
      d j ≤ C * d r := hr_eq_j ▸ hup r hr_succ hir hrj
      _ ≤ C * (C ^ k * d i) := mul_le_mul_of_nonneg_left hih (by linarith)
      _ = C ^ (k + 1) * d i := by
        rw [pow_succ']
        ring

private lemma abs_P_le_of_diag_upper {n : ℕ} {d d' : Fin n → ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {K δ : ℝ} (hd : ∀ a, 0 < d a) (hd' : ∀ a, 0 < d' a)
    (hU : Matrix.diagonal d * P * diagInv d' ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {i j : Fin n} (hK : 0 < K) (hδ : 0 < δ) (hdji : d j ≤ K * d i) (hδj : δ ≤ d j / d' j) :
    |P i j| ≤ (K⁻¹ * δ)⁻¹ := by
  have hU_le : |(Matrix.diagonal d * P * diagInv d') i j| ≤ 1 :=
    orthogonal_entry_abs_le_one hU i j
  have hU_entry : (Matrix.diagonal d * P * diagInv d') i j = (d i / d' j) * P i j := by
    simp [diagInv, div_eq_mul_inv, mul_right_comm]
  rw [hU_entry, abs_mul, abs_of_pos (div_pos (hd i) (hd' j))] at hU_le
  have hlb : K⁻¹ * δ ≤ d i / d' j := by
    rw [le_div_iff₀ (hd' j)] at hδj ⊢
    have h0 : K⁻¹ * δ * d' j ≤ K⁻¹ * d j := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hδj (inv_nonneg.mpr hK.le)
    have h1 : K⁻¹ * d j ≤ d i := by
      have hmul := mul_le_mul_of_nonneg_left hdji (inv_nonneg.mpr hK.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul] at hmul
    exact h0.trans h1
  have hprod_pos : 0 < K⁻¹ * δ := mul_pos (inv_pos.mpr hK) hδ
  have hmul := (mul_le_mul_of_nonneg_right hlb (abs_nonneg _)).trans hU_le
  have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hprod_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hprod_pos.ne', one_mul, mul_one] at hdiv

/-- **Borel–Harish-Chandra Siegel Finiteness Theorem (`Borel 1969, Thm. 1.6`)**:
for every `n : ℕ` and `0 < t`, `0 ≤ u`, `0 < t'`, `0 ≤ u'`, only finitely many `γ ∈ SL(n, ℤ)`
satisfy `(siegelDomain n t u * γ) ∩ siegelDomain n t' u' ≠ ∅`. -/
theorem finite_siegelDomain_inter_translates (n : ℕ) {t u t' u' : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (ht' : 0 < t') (hu' : 0 ≤ u') :
    {γ : SL(n, ℤ) | ∃ g ∈ siegelDomain n t u,
      g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ∈ siegelDomain n t' u'}.Finite := by
  classical
  let S : Set SL(n, ℤ) := {γ : SL(n, ℤ) | ∃ g ∈ siegelDomain n t u,
    g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ∈ siegelDomain n t' u'}
  by_contra hinf
  have hS_inf : S.Infinite := hinf
  let γS : ℕ ↪ ↑S := hS_inf.natEmbedding
  let γseq : ℕ → SL(n, ℤ) := fun m ↦ (γS m).1
  have hγseq_inj : Function.Injective γseq := Subtype.val_injective.comp γS.injective
  choose g hg_mem hg'_mem using fun m : ℕ ↦ (γS m).2
  choose R d Z hIwa hstep hZbd using fun m ↦ hg_mem m
  choose R' d' Z' hIwa' hstep' hZ'bd using fun m ↦ hg'_mem m
  set M₀ : ℝ := 1 + max (siegelCrossBound n t u t' u') (siegelCrossBound n t' u' t u) with hM₀_def
  have hM₀_pos : 0 < M₀ := by
    have ht1 : 0 < max t 1 := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    have ht'1 : 0 < max t' 1 := lt_of_lt_of_le zero_lt_one (le_max_right t' 1)
    have hnn : 0 ≤ siegelCrossBound n t u t' u' := by
      unfold siegelCrossBound unipEntryBound
      positivity
    linarith [hnn.trans (le_max_left _ (siegelCrossBound n t' u' t u))]
  have hbd_fwd : ∀ m i j, |(d m i / d' m j) * ((γseq m).1 i j : ℝ)| ≤ M₀ := fun m i j ↦ by
    let Γ := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γseq m)).1
    have hrel : (R m * Matrix.diagonal (d m) * Z m) * Γ =
        R' m * Matrix.diagonal (d' m) * Z' m := by
      rw [← (hIwa m).eq_mul, ← (hIwa' m).eq_mul]
      rfl
    have hle := step1_cross_ratio_entry_le hu hu' ((hIwa m).eq_mul ▸ hIwa m) (hstep m) (hZbd m)
      ((hIwa' m).eq_mul ▸ hIwa' m) (hstep' m) (hZ'bd m) hrel i j
    have hΓ : Γ i j = ((γseq m).1 i j : ℝ) := by simp [Γ, Matrix.SpecialLinearGroup.map_apply_coe]
    rw [hΓ] at hle
    linarith [le_max_left (siegelCrossBound n t u t' u') (siegelCrossBound n t' u' t u)]
  have hbd_inv : ∀ m i j, |(d' m j / d m i) * (((γseq m)⁻¹ : SL(n, ℤ)).1 j i : ℝ)| ≤ M₀ :=
    fun m i j ↦ by
      let Γinv := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γseq m)⁻¹).1
      have hrel : (R' m * Matrix.diagonal (d' m) * Z' m) * Γinv =
          R m * Matrix.diagonal (d m) * Z m := by
        rw [← (hIwa' m).eq_mul, ← (hIwa m).eq_mul]
        change ((g m * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γseq m)) *
          Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γseq m)⁻¹).1 = (g m).1
        rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      have hle := step1_cross_ratio_entry_le hu' hu ((hIwa' m).eq_mul ▸ hIwa' m) (hstep' m)
        (hZ'bd m) ((hIwa m).eq_mul ▸ hIwa m) (hstep m) (hZbd m) hrel j i
      have hΓ : Γinv j i = (((γseq m)⁻¹ : SL(n, ℤ)).1 j i : ℝ) :=
        by
        simp only [Γinv, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
          Int.coe_castRingHom]
      rw [hΓ] at hle
      linarith [le_max_right (siegelCrossBound n t u t' u') (siegelCrossBound n t' u' t u)]
  let seqF : ℕ → (Fin n × Fin n → ℝ) × (Fin n → ℝ) := fun m ↦
    (fun p ↦ squashRatio (d m p.1 / d' m p.2),
      fun r ↦ if hr : r.val + 1 < n then squashRatio (d m ⟨r.val + 1, hr⟩ / d m r) else 0)
  let Kseq : Set ((Fin n × Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hKseq_comp : IsCompact Kseq :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hseq_mem : ∀ m, seqF m ∈ Kseq := fun m ↦ by
    refine ⟨fun p _ ↦ squashRatio_mem_Icc
      (div_pos ((hIwa m).diag_pos p.1) ((hIwa' m).diag_pos p.2)), fun r _ ↦ ?_⟩
    dsimp only [seqF]
    split_ifs with hr
    · exact squashRatio_mem_Icc (div_pos ((hIwa m).diag_pos ⟨r.val + 1, hr⟩) ((hIwa m).diag_pos r))
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨αp, β⟩, hlim_mem, φ, hφ_mono, hφ_lim⟩ := hKseq_comp.tendsto_subseq hseq_mem
  let α : Fin n → Fin n → ℝ := fun i j ↦ αp (i, j)
  have hα_mem : ∀ i j, α i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ hlim_mem.1 (i, j) (Set.mem_univ _)
  have hβ_mem : ∀ r, β r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ hlim_mem.2 r (Set.mem_univ _)
  have hα_lim : ∀ i j,
      Filter.Tendsto (fun m ↦ squashRatio (d (φ m) i / d' (φ m) j)) Filter.atTop (nhds (α i j)) :=
    fun i j ↦ ((continuous_apply (i, j)).comp continuous_fst).tendsto (αp, β) |>.comp hφ_lim
  have hβ_lim : ∀ (r : Fin n) (hr : r.val + 1 < n),
      Filter.Tendsto (fun m ↦ squashRatio (d (φ m) ⟨r.val + 1, hr⟩ / d (φ m) r))
        Filter.atTop (nhds (β r)) := fun r hr ↦ by
    simpa [seqF, Function.comp_def, hr] using
      (((continuous_apply r).comp continuous_snd).tendsto (αp, β) |>.comp hφ_lim)
  have hα_pos : ∀ k : Fin n, 0 < α k k := fun k ↦
    lt_of_le_of_ne (hα_mem k k).1 (Ne.symm fun h0 ↦ by
      have heq : (fun m ↦ squashRatio (d' (φ m) k / d (φ m) k)) =
          fun m ↦ 1 - squashRatio (d (φ m) k / d' (φ m) k) := funext fun m ↦ by
        rw [← inv_div (d (φ m) k) (d' (φ m) k)]
        exact squashRatio_inv (div_pos ((hIwa (φ m)).diag_pos k) ((hIwa' (φ m)).diag_pos k))
      have hk0 := h0 ▸ hα_lim k k
      have hinv_lim : Filter.Tendsto (fun m ↦ squashRatio (d' (φ m) k / d (φ m) k))
          Filter.atTop (nhds 1) := heq ▸ by simpa using tendsto_const_nhds.sub hk0
      exact not_tendsto_squashRatio_one_diag hM₀_pos (fun m i ↦ (hIwa' (φ m)).diag_pos i)
        (fun m i ↦ (hIwa (φ m)).diag_pos i) (fun m ↦ hstep' (φ m)) (fun m ↦ hstep (φ m))
        (fun m i j ↦ hbd_inv (φ m) i j) k hinv_lim)
  choose δ_diag hδ_diag_pos hδ_diag_ev using fun k ↦
    exists_eventually_ge_of_tendsto_squashRatio_pos
      (fun m ↦ div_pos ((hIwa (φ m)).diag_pos k) ((hIwa' (φ m)).diag_pos k))
      (hα_pos k) (hα_mem k k).2 (hα_lim k k)
  let Γsub : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun m ↦ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γseq (φ m))).1
  let P : ℕ → Matrix (Fin n) (Fin n) ℝ := fun m ↦ Z (φ m) * Γsub m * (Z' (φ m))⁻¹
  let U : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun m ↦ Matrix.diagonal (d (φ m)) * P m * diagInv (d' (φ m))
  have hU_orth : ∀ m, U m ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun m ↦ by
    have hrel : (R (φ m) * Matrix.diagonal (d (φ m)) * Z (φ m)) * Γsub m =
        R' (φ m) * Matrix.diagonal (d' (φ m)) * Z' (φ m) := by
      rw [← (hIwa (φ m)).eq_mul, ← (hIwa' (φ m)).eq_mul]
      rfl
    exact step5_conj_mem_orthogonal ((hIwa (φ m)).eq_mul ▸ hIwa (φ m))
      ((hIwa' (φ m)).eq_mul ▸ hIwa' (φ m)) hrel
  have hP_entry_bd : ∀ i j : Fin n, ∃ B_ij > 0, ∀ᶠ m in Filter.atTop, |P m i j| ≤ B_ij := by
    intro i j
    by_cases hsep : ∃ (r : Fin n) (hr : r.val + 1 < n), min i j ≤ r ∧ r < max i j ∧ β r = 1
    · obtain ⟨r, hr, hmin_r, hr_max, hβ1⟩ := hsep
      have hstep4 := step4_eventually_blockUpper hM₀_pos (fun m a ↦ (hIwa (φ m)).diag_pos a)
        (fun m a ↦ (hIwa' (φ m)).diag_pos a) (fun m ↦ hstep (φ m)) (fun m ↦ hstep' (φ m))
        (fun m ↦ hbd_fwd (φ m)) r hr (hδ_diag_pos r) (hδ_diag_ev r) (hβ1 ▸ hβ_lim r hr)
      refine ⟨1, zero_lt_one, hstep4.mono fun m hΓ_blk ↦ ?_⟩
      have hP_blk : IsBlockUpperAt r (P m) :=
        ((isBlockUpperAt_of_isUpperTriangular r (hIwa (φ m)).unipotent.isUpperTriangular).mul
          hΓ_blk).mul
          (isBlockUpperAt_of_isUpperTriangular r (hIwa' (φ m)).unipotent.inv.isUpperTriangular)
      have hU_blk : IsBlockUpperAt r (U m) :=
        ((isBlockUpperAt_of_isUpperTriangular r (Matrix.blockTriangular_diagonal _)).mul
          hP_blk).mul (isBlockUpperAt_of_isUpperTriangular r (Matrix.blockTriangular_diagonal _))
      have hU_upper := orthogonal_apply_eq_zero_of_block_upper (hU_orth m) r hU_blk
      have hU0 : U m i j = 0 := by
        rcases le_or_gt i j with hij | hij
        · rw [min_eq_left hij] at hmin_r
          rw [max_eq_right hij] at hr_max
          exact hU_upper i j hmin_r hr_max
        · rw [min_eq_right hij.le] at hmin_r
          rw [max_eq_left hij.le] at hr_max
          exact hU_blk i j hmin_r hr_max
      have hU_entry : U m i j = d (φ m) i * P m i j * (d' (φ m) j)⁻¹ := by simp [U, diagInv]
      rw [hU_entry] at hU0
      rcases mul_eq_zero.mp hU0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with hdi | hP0
        · exact absurd hdi ((hIwa (φ m)).diag_pos i).ne'
        · rw [hP0, abs_zero]
          exact zero_le_one
      · exact absurd h2 (inv_ne_zero ((hIwa' (φ m)).diag_pos j).ne')
    · rcases le_or_gt j i with hji | hij
      · have hct_pos : 0 < (max t 1) ^ n :=
          pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right t 1)) n
        refine ⟨(((max t 1) ^ n)⁻¹ * δ_diag j)⁻¹,
          inv_pos.mpr (mul_pos (inv_pos.mpr hct_pos) (hδ_diag_pos j)),
          (hδ_diag_ev j).mono fun m hδj ↦ abs_P_le_of_diag_upper (hIwa (φ m)).diag_pos
            (hIwa' (φ m)).diag_pos (hU_orth m) hct_pos (hδ_diag_pos j)
            (diag_le_max_pow_mul_of_step (hIwa (φ m)).diag_pos (hstep (φ m)) hji) hδj⟩
      · have hup_ev : ∀ r : Fin n, ∃ B_r : ℝ, 1 ≤ B_r ∧ ∀ᶠ m in Filter.atTop,
            ∀ hr : r.val + 1 < n, i ≤ r → r < j → d (φ m) ⟨r.val + 1, hr⟩ ≤ B_r * d (φ m) r :=
          fun r ↦ by
            by_cases hcond : ∃ hr : r.val + 1 < n, i ≤ r ∧ r < j
            · obtain ⟨hr, hir, hrj⟩ := hcond
              have hβ_lt1 : β r < 1 := lt_of_le_of_ne (hβ_mem r).2 fun hβ1 ↦
                hsep ⟨r, hr, (min_eq_left hij.le).symm ▸ hir, (max_eq_right hij.le).symm ▸ hrj,
                  hβ1⟩
              obtain ⟨B_r, hBr1, hev_r⟩ := exists_eventually_le_of_tendsto_squashRatio_lt_one
                (fun m ↦ div_pos ((hIwa (φ m)).diag_pos ⟨r.val + 1, hr⟩) ((hIwa (φ m)).diag_pos r))
                (hβ_mem r).1 hβ_lt1 (hβ_lim r hr)
              exact ⟨B_r, hBr1, hev_r.mono fun m hm _ _ _ ↦
                (div_le_iff₀ ((hIwa (φ m)).diag_pos r)).mp hm⟩
            · exact ⟨1, le_rfl, Filter.Eventually.of_forall fun _ hr hir hrj ↦
                absurd ⟨hr, hir, hrj⟩ hcond⟩
        choose B_step hB_step1 hB_step_ev using hup_ev
        set Cmax : ℝ := 1 + ∑ r : Fin n, B_step r with hCmax_def
        have hB_nn : ∀ s ∈ (Finset.univ : Finset (Fin n)), 0 ≤ B_step s :=
          fun s _ ↦ zero_le_one.trans (hB_step1 s)
        have hCmax1 : 1 ≤ Cmax := by linarith [Finset.sum_nonneg hB_nn]
        have hCmax_pos : 0 < Cmax ^ n := pow_pos (lt_of_lt_of_le zero_lt_one hCmax1) n
        have hle_Cmax : ∀ r : Fin n, B_step r ≤ Cmax := fun r ↦ by
          linarith [Finset.single_le_sum hB_nn (Finset.mem_univ r)]
        have hall_steps : ∀ᶠ m in Filter.atTop, ∀ (r : Fin n) (hr : r.val + 1 < n),
            i ≤ r → r < j → d (φ m) ⟨r.val + 1, hr⟩ ≤ Cmax * d (φ m) r :=
          (Filter.eventually_all.mpr hB_step_ev).mono fun m hm r hr hir hrj ↦
            (hm r hr hir hrj).trans
              (mul_le_mul_of_nonneg_right (hle_Cmax r) ((hIwa (φ m)).diag_pos r).le)
        refine ⟨((Cmax ^ n)⁻¹ * δ_diag j)⁻¹,
          inv_pos.mpr (mul_pos (inv_pos.mpr hCmax_pos) (hδ_diag_pos j)),
          (hall_steps.and (hδ_diag_ev j)).mono fun m ⟨hm_steps, hδj⟩ ↦
            abs_P_le_of_diag_upper (hIwa (φ m)).diag_pos (hIwa' (φ m)).diag_pos (hU_orth m)
              hCmax_pos (hδ_diag_pos j)
              ((diag_upper_of_bounded_upsteps hCmax1 i (j.val - i.val) j hij.le rfl hm_steps).trans
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCmax1 (by omega))
                  ((hIwa (φ m)).diag_pos i).le)) hδj⟩
  choose BP hBP_pos hBP_ev using hP_entry_bd
  set MP : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, BP i j with hMP_def
  have hMP_pos : 0 < MP := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (hBP_pos i j).le]
  have hev_P_all : ∀ᶠ m in Filter.atTop, ∀ i j : Fin n, |P m i j| ≤ MP :=
    (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hBP_ev i j).mono
      fun m hm i j ↦ (hm i j).trans (by
        have hj_le : BP i j ≤ ∑ b : Fin n, BP i b :=
          Finset.single_le_sum (fun b _ ↦ (hBP_pos i b).le) (Finset.mem_univ j)
        have hi_le : (∑ b : Fin n, BP i b) ≤ ∑ a : Fin n, ∑ b : Fin n, BP a b :=
          Finset.single_le_sum
            (fun a _ ↦ Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) ↦ (hBP_pos a b).le)
            (Finset.mem_univ i)
        linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_P_all
  let MΓ : ℝ := (n : ℝ) * (((n : ℝ) * (unipEntryBound n u * MP)) * unipEntryBound n u')
  let Bnat : ℕ := Nat.ceil MΓ
  have hΓ_in_box : ∀ m ≥ N₀, ∀ i j : Fin n,
      (γseq (φ m)).1 i j ∈ Set.Icc (-(Bnat : ℤ)) (Bnat : ℤ) := fun m hm i j ↦ by
    have hZinvZ := Matrix.nonsing_inv_mul (Z (φ m)) (hIwa (φ m)).unipotent.isUnit_det
    have hZ'invZ' := Matrix.nonsing_inv_mul (Z' (φ m)) (hIwa' (φ m)).unipotent.isUnit_det
    have hΓ_eq : Γsub m = (Z (φ m))⁻¹ * P m * Z' (φ m) := calc
      Γsub m = ((Z (φ m))⁻¹ * Z (φ m)) * Γsub m * ((Z' (φ m))⁻¹ * Z' (φ m)) := by
        rw [hZinvZ, hZ'invZ', Matrix.one_mul, Matrix.mul_one]
      _ = (Z (φ m))⁻¹ * P m * Z' (φ m) := by simp only [P, Matrix.mul_assoc]
    have hbu_nn : 0 ≤ unipEntryBound n u := by linarith [unipEntryBound_ge_one n hu]
    have hZP_bd := mul_entry_abs_le hbu_nn
      (unipotent_both_entry_abs_le (hIwa (φ m)).unipotent hu (hZbd (φ m))).2 (hN₀ m hm)
    have hfull_bd : |Γsub m i j| ≤ MΓ := hΓ_eq ▸ mul_entry_abs_le
      (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hbu_nn hMP_pos.le)) hZP_bd
      (unipotent_both_entry_abs_le (hIwa' (φ m)).unipotent hu' (hZ'bd (φ m))).1 i j
    have hΓ_entry : Γsub m i j = ((γseq (φ m)).1 i j : ℝ) := by
      simp [Γsub, Matrix.SpecialLinearGroup.map_apply_coe]
    have hcast_bd : |((γseq (φ m)).1 i j : ℝ)| ≤ (Bnat : ℝ) :=
      (hΓ_entry ▸ hfull_bd).trans (Nat.le_ceil MΓ)
    exact abs_le.mp (by exact_mod_cast hcast_bd)
  let tailMap : ℕ → Matrix (Fin n) (Fin n) ℤ := fun m ↦ (γseq (φ (m + N₀))).1
  have htail_inj : Function.Injective tailMap := fun m₁ m₂ heq ↦
    Nat.add_right_cancel (hφ_mono.injective (hγseq_inj (Subtype.ext heq)))
  have hbox_fin : (Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦
      Set.Icc (-(Bnat : ℤ)) (Bnat : ℤ)).Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  have hrange_fin : (Set.range tailMap).Finite := by
    refine hbox_fin.subset ?_
    rintro _ ⟨m, rfl⟩ i _ j _
    exact hΓ_in_box (m + N₀) (Nat.le_add_left N₀ m) i j
  exact hrange_fin.not_infinite (Set.infinite_range_of_injective htail_inj)

/-- Self-translate specialization `(t', u') = (t, u)` of `finite_siegelDomain_inter_translates`. -/
theorem finite_siegelDomain_self_translates (n : ℕ) {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    {γ : SL(n, ℤ) | ∃ g ∈ siegelDomain n t u,
      g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ∈ siegelDomain n t u}.Finite :=
  finite_siegelDomain_inter_translates n ht hu ht hu

end BorelHarishChandra

/-! ### 4. Intersection witnesses and sharpness of systole truncation -/

section SharpnessAndWitnesses

/-- `1 : SL(n, ℤ)` lies in the Siegel translate intersection when `1 ≤ t, t'` and `0 ≤ u, u'`. -/
theorem one_mem_siegelDomain_inter_translates (n : ℕ) {t u t' u' : ℝ}
    (ht : 1 ≤ t) (hu : 0 ≤ u) (ht' : 1 ≤ t') (hu' : 0 ≤ u') :
    (1 : SL(n, ℤ)) ∈ {γ : SL(n, ℤ) | ∃ g ∈ siegelDomain n t u,
      g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ∈ siegelDomain n t' u'} :=
  ⟨1, one_mem_siegelDomain n ht hu, by simpa using one_mem_siegelDomain n ht' hu'⟩

/-- The elliptic inversion `ModularGroup.S = ![![0, -1], ![1, 0]] ∈ SL(2, ℤ)` belongs to the
Siegel translate intersection when `1 ≤ t, t'` and `0 ≤ u, u'`. -/
theorem modularS_mem_siegelDomain_inter_translates {t u t' u' : ℝ}
    (ht : 1 ≤ t) (hu : 0 ≤ u) (ht' : 1 ≤ t') (hu' : 0 ≤ u') :
    ModularGroup.S ∈ {γ : SL(2, ℤ) | ∃ g ∈ siegelDomain 2 t u,
      g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ ∈ siegelDomain 2 t' u'} := by
  refine ⟨1, one_mem_siegelDomain 2 ht hu, ?_⟩
  rw [one_mul, mem_siegelDomain_iff]
  let SR := (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S).1
  refine ⟨SR, fun _ ↦ 1, 1, ?_, fun _ _ ↦ by linarith, fun i j hij ↦ ?_⟩
  · rw [Matrix.isIwasawaDecomposition_def]
    refine ⟨?_, fun _ ↦ zero_lt_one, Matrix.isUnipotentUpperTriangular_one, by simp [SR]⟩
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [SR, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [SR, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [SR, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [SR, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.one_apply_ne hij.ne, abs_zero]
    exact hu'

/-- The hyperbolic diagonal cusp element `diag(x⁻¹, x) ∈ SL(2, ℝ)` for `x ≠ 0`. -/
noncomputable def hyperbolicCuspSL2 (x : ℝ) (hx : x ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.diagonal ![x⁻¹, x], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact inv_mul_cancel₀ hx⟩

@[scoped simp]
theorem hyperbolicCuspSL2_coe (x : ℝ) (hx : x ≠ 0) :
    (hyperbolicCuspSL2 x hx).1 = Matrix.diagonal ![x⁻¹, x] :=
  rfl

@[scoped simp]
theorem hyperbolicCuspSL2_one : hyperbolicCuspSL2 1 one_ne_zero = 1 := by
  refine Subtype.ext ?_
  rw [hyperbolicCuspSL2_coe, inv_one]
  convert Matrix.diagonal_one with i
  fin_cases i
  · rfl
  · rfl

private lemma isIwasawaDecomposition_hyperbolicCuspSL2 {x : ℝ} (hx : 0 < x) :
    Matrix.IsIwasawaDecomposition (hyperbolicCuspSL2 x hx.ne').1 1 ![x⁻¹, x] 1 := by
  rw [Matrix.isIwasawaDecomposition_def]
  refine ⟨one_mem _, fun i ↦ ?_, Matrix.isUnipotentUpperTriangular_one, by simp⟩
  fin_cases i
  · exact inv_pos.mpr hx
  · exact hx

/-- For `1 ≤ t`, `0 ≤ u`, and `1 ≤ x`, `diag(x⁻¹, x) ∈ siegelDomain 2 t u`. -/
theorem hyperbolicCuspSL2_mem_siegelDomain {t u x : ℝ}
    (ht : 1 ≤ t) (hu : 0 ≤ u) (hx : 1 ≤ x) :
    hyperbolicCuspSL2 x (by linarith) ∈ siegelDomain 2 t u := by
  have hx_pos : 0 < x := by linarith
  refine ⟨1, ![x⁻¹, x], 1, isIwasawaDecomposition_hyperbolicCuspSL2 hx_pos, ?_, ?_⟩
  · intro i _
    obtain rfl : i = 0 := by omega
    have hinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have htx : x ≤ t * x := le_mul_of_one_le_left hx_pos.le ht
    change x⁻¹ ≤ t * x
    linarith
  · intro i j hij
    rw [Matrix.one_apply_ne hij.ne, abs_zero]
    exact hu

/-- Concrete non-identity ground witness `diag(2⁻¹, 2) ∈ SL(2, ℝ)` for `IsInSiegelDomain`. -/
theorem isInSiegelDomain_hyperbolicCuspSL2_two :
    IsInSiegelDomain 1 0 (hyperbolicCuspSL2 2 two_ne_zero) :=
  hyperbolicCuspSL2_mem_siegelDomain le_rfl le_rfl (by norm_num)

/-- For `1 ≤ x`, `latticeSystoleSL (diag(x⁻¹, x)) = x⁻¹`. -/
theorem latticeSystoleSL_hyperbolicCuspSL2 {x : ℝ} (hx : 1 ≤ x) :
    latticeSystoleSL (hyperbolicCuspSL2 x (by linarith)) = x⁻¹ := by
  have hIwa := isIwasawaDecomposition_hyperbolicCuspSL2 (show 0 < x by linarith)
  refine le_antisymm (latticeSystoleSL_le_diag_zero_of_isIwasawaDecomposition hIwa) ?_
  refine le_csInf (systoleNormSet_nonempty _) ?_
  rintro r ⟨v, hv, rfl⟩
  obtain ⟨k, hk⟩ := exists_diag_le_norm_mulVec_of_isIwasawa hIwa hv
  fin_cases k
  · exact hk
  · exact ((inv_le_one_of_one_le₀ hx).trans hx).trans hk

/-- Along `diag((k + 1)⁻¹, k + 1) ∈ siegelDomain 2 t u`, `latticeSystoleSL → 0` as `k → ∞`. -/
theorem tendsto_latticeSystoleSL_hyperbolicCuspSL2_nat :
    Filter.Tendsto
      (fun k : ℕ ↦
        latticeSystoleSL (hyperbolicCuspSL2 ((k : ℝ) + 1) (Nat.cast_add_one_ne_zero k)))
      Filter.atTop (nhds 0) := by
  have heq : (fun k : ℕ ↦
      latticeSystoleSL (hyperbolicCuspSL2 ((k : ℝ) + 1) (Nat.cast_add_one_ne_zero k))) =
      fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := funext fun k ↦ by
    rw [latticeSystoleSL_hyperbolicCuspSL2 (by linarith [Nat.cast_nonneg (α := ℝ) k]), one_div]
  exact heq ▸ tendsto_one_div_add_atTop_nhds_zero_nat

section NormBound

open scoped Matrix.Norms.Elementwise

/-- Under the elementwise matrix norm, `‖diag((k + 1)⁻¹, k + 1)‖ ≥ k + 1`. -/
theorem le_norm_hyperbolicCuspSL2_nat (k : ℕ) :
    (k : ℝ) + 1 ≤ ‖(hyperbolicCuspSL2 ((k : ℝ) + 1) (Nat.cast_add_one_ne_zero k)).1‖ := by
  have hle := Matrix.norm_apply_le_norm
    (hyperbolicCuspSL2 ((k : ℝ) + 1) (Nat.cast_add_one_ne_zero k)).1 (i := 1) (j := 1)
  have hentry :
      (hyperbolicCuspSL2 ((k : ℝ) + 1) (Nat.cast_add_one_ne_zero k)).1 1 1 = (k : ℝ) + 1 := by
    simp [hyperbolicCuspSL2]
  rwa [hentry, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle

end NormBound

/-- **Non-Compactness of Un-truncated Siegel Domains**: for `1 ≤ t` and `0 ≤ u`,
`siegelDomain 2 t u ⊆ SL(2, ℝ)` is not compact. -/
theorem not_isCompact_siegelDomain_two {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    ¬ IsCompact (siegelDomain 2 t u) := by
  intro hcomp
  let f : SL(2, ℝ) → ℝ := fun g ↦ g.1 1 1
  have hf_cont : Continuous f :=
    (continuous_id.matrix_elem 1 1).comp Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  obtain ⟨B, hB⟩ := (hcomp.image hf_cont).bddAbove
  let x : ℝ := max B 1 + 1
  have hx1 : 1 ≤ x := by linarith [le_max_right B 1]
  have hg_mem := hyperbolicCuspSL2_mem_siegelDomain ht hu hx1
  have hfx_le : f (hyperbolicCuspSL2 x (by linarith)) ≤ B := hB ⟨_, hg_mem, rfl⟩
  have hfx_eq : f (hyperbolicCuspSL2 x (by linarith)) = x := by simp [f, hyperbolicCuspSL2]
  linarith [le_max_left B 1]

end SharpnessAndWitnesses

end Algebra.ArithmeticGroups.SiegelFiniteness
