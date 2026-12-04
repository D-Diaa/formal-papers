module

public import PaperLib.AlgebraicGeometry.Enumerative.QuantumCohomology
public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.KontsevichRecursion

/-!
# Kontsevich's Rational Plane Curve Recursion and WDVV Theorem for `ℙ²`

This module establishes Kontsevich's theorem equating Witten–Dijkgraaf–Verlinde–Verlinde (WDVV)
associativity of the formal genus-zero Gromov–Witten potential of $\mathbb{P}^2$ with the quadratic
recursion for the number $N_d$ of degree-$d$ rational plane curves through $3d - 1$ general points,
together with symmetrized positivity:

* **Symmetrized Kontsevich kernel and recursion**:
  `AlgebraicGeometry.kontsevichCurveCount_of_two_le`, `AlgebraicGeometry.kontsevichCurveCount_def`,
  `AlgebraicGeometry.kontsevichSymmKernel`, `AlgebraicGeometry.mul_kontsevichSymmKernel`,
  `AlgebraicGeometry.kontsevichSymmKernel_pos`, and
  `AlgebraicGeometry.two_mul_kontsevichCurveCount` (over
  `PaperLib.AlgebraicGeometry.kontsevichCurveCount` and its low-degree evaluations from
  `PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.KontsevichRecursion`).
* **Formal Gromov–Witten potential of `ℙ²` and Kontsevich's WDVV equivalence**:
  `AlgebraicGeometry.planePoincareMetric`, `AlgebraicGeometry.planeGWPotential`,
  `AlgebraicGeometry.planeGWThirdDeriv`, `AlgebraicGeometry.satisfiesWDVV_planeGWThirdDeriv_iff`,
  and `AlgebraicGeometry.satisfiesWDVV_planeGWThirdDeriv_iff_eq_kontsevichCurveCount`.

## Main declarations

* `AlgebraicGeometry.kontsevichCurveCount_of_two_le`, `AlgebraicGeometry.kontsevichCurveCount_def`,
  `AlgebraicGeometry.kontsevichSymmKernel`, `AlgebraicGeometry.mul_kontsevichSymmKernel`,
  `AlgebraicGeometry.kontsevichSymmKernel_pos`, `AlgebraicGeometry.two_mul_kontsevichCurveCount`.
* `AlgebraicGeometry.planePoincareMetric`, `AlgebraicGeometry.planeGWPotential`,
  `AlgebraicGeometry.planeGWThirdDeriv`, `AlgebraicGeometry.satisfiesWDVV_planeGWThirdDeriv_iff`,
  `AlgebraicGeometry.satisfiesWDVV_planeGWThirdDeriv_iff_eq_kontsevichCurveCount`,
  `AlgebraicGeometry.satisfiesTensorWDVV_planeGWThirdDeriv_kontsevich`,
  `AlgebraicGeometry.not_satisfiesTensorWDVV_planeGWThirdDeriv_truncOne`.
-/

@[expose] public section

open MvPowerSeries Finsupp

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry

/-! ### Kontsevich's rational plane curve sequence and symmetrized kernel -/

/-- Recursive equation for `kontsevichCurveCount d` for every `2 ≤ d`. -/
theorem kontsevichCurveCount_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    kontsevichCurveCount d =
      ∑ d1 ∈ Finset.Ico 1 d,
        kontsevichCurveCount d1 * kontsevichCurveCount (d - d1) *
          ((d1 : ℤ) ^ 2 * ((d - d1 : ℕ) : ℤ) ^ 2 *
              (((3 * d - 4).choose (3 * d1 - 2) : ℕ) : ℤ) -
            (d1 : ℤ) ^ 3 * ((d - d1 : ℕ) : ℤ) *
              (((3 * d - 4).choose (3 * d1 - 1) : ℕ) : ℤ)) := by
  rw [kontsevichCurveCount_eq_sum hd]
  refine Finset.sum_congr rfl fun d1 hd1 ↦ ?_
  rw [Finset.mem_Ico] at hd1
  rw [kontsevichWeight_def, show d1 + (d - d1) = d by omega]

/-- Unfolding equation for `kontsevichCurveCount` across all `d : ℕ`. -/
theorem kontsevichCurveCount_def (d : ℕ) :
    kontsevichCurveCount d =
      if d = 0 then 0
      else if d = 1 then 1
      else ∑ d1 ∈ Finset.Ico 1 d,
        kontsevichCurveCount d1 * kontsevichCurveCount (d - d1) *
          ((d1 : ℤ) ^ 2 * ((d - d1 : ℕ) : ℤ) ^ 2 *
              (((3 * d - 4).choose (3 * d1 - 2) : ℕ) : ℤ) -
            (d1 : ℤ) ^ 3 * ((d - d1 : ℕ) : ℤ) *
              (((3 * d - 4).choose (3 * d1 - 1) : ℕ) : ℤ)) := by
  rcases d with _ | _ | m
  · simp
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), kontsevichCurveCount_of_two_le (by omega)]

/-- Symmetrized Kontsevich kernel `S(d₁, d₂)` governing positivity of `N_d`. -/
def kontsevichSymmKernel (d1 d2 : ℕ) : ℤ :=
  2 * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2 * (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ) -
    (d1 : ℤ) ^ 3 * (d2 : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 1) : ℕ) : ℤ) -
    (d1 : ℤ) * (d2 : ℤ) ^ 3 * (((3 * (d1 + d2) - 4).choose (3 * d2 - 1) : ℕ) : ℤ)

/-- Unfolding equation for `kontsevichSymmKernel`. -/
theorem kontsevichSymmKernel_def (d1 d2 : ℕ) :
    kontsevichSymmKernel d1 d2 =
      2 * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2 * (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ) -
        (d1 : ℤ) ^ 3 * (d2 : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 1) : ℕ) : ℤ) -
        (d1 : ℤ) * (d2 : ℤ) ^ 3 * (((3 * (d1 + d2) - 4).choose (3 * d2 - 1) : ℕ) : ℤ) :=
  rfl

/-- Exact positive polynomial factorization of `(3 d₁ - 1)(3 d₂ - 1) S(d₁, d₂)` for `1 ≤ d₁` and
`1 ≤ d₂`. -/
theorem mul_kontsevichSymmKernel {d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) :
    ((3 * d1 - 1 : ℕ) : ℤ) * ((3 * d2 - 1 : ℕ) : ℤ) * kontsevichSymmKernel d1 d2 =
      (d1 : ℤ) * (d2 : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ) *
        ((d1 : ℤ) ^ 2 * ((3 * d2 - 2 : ℕ) : ℤ) +
          (d2 : ℤ) ^ 2 * ((3 * d1 - 2 : ℕ) : ℤ) +
          2 * (d1 : ℤ) * (d2 : ℤ)) := by
  have habs1 :
      (3 * d1 - 1) * (3 * (d1 + d2) - 4).choose (3 * d1 - 1) =
        (3 * d2 - 2) * (3 * (d1 + d2) - 4).choose (3 * d1 - 2) := by
    have h1 := Nat.choose_succ_right_eq (3 * (d1 + d2) - 4) (3 * d1 - 2)
    rw [show 3 * d1 - 2 + 1 = 3 * d1 - 1 by omega,
      show 3 * (d1 + d2) - 4 - (3 * d1 - 2) = 3 * d2 - 2 by omega] at h1
    rw [mul_comm, h1, mul_comm]
  have habs2 :
      (3 * d2 - 1) * (3 * (d1 + d2) - 4).choose (3 * d2 - 1) =
        (3 * d1 - 2) * (3 * (d1 + d2) - 4).choose (3 * d1 - 2) := by
    have h2 := Nat.choose_succ_right_eq (3 * (d1 + d2) - 4) (3 * d2 - 2)
    have hsymm : (3 * (d1 + d2) - 4).choose (3 * d2 - 2) =
        (3 * (d1 + d2) - 4).choose (3 * d1 - 2) := by
      rw [← Nat.choose_symm (by omega : 3 * d1 - 2 ≤ 3 * (d1 + d2) - 4)]; congr 1; omega
    rw [show 3 * d2 - 2 + 1 = 3 * d2 - 1 by omega,
      show 3 * (d1 + d2) - 4 - (3 * d2 - 2) = 3 * d1 - 2 by omega, hsymm] at h2
    rw [mul_comm, h2, mul_comm]
  have habs1Z :
      ((3 * d1 - 1 : ℕ) : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 1) : ℕ) : ℤ) =
        ((3 * d2 - 2 : ℕ) : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ) := by
    exact_mod_cast habs1
  have habs2Z :
      ((3 * d2 - 1 : ℕ) : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d2 - 1) : ℕ) : ℤ) =
        ((3 * d1 - 2 : ℕ) : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ) := by
    exact_mod_cast habs2
  have hc11 : ((3 * d1 - 1 : ℕ) : ℤ) = 3 * (d1 : ℤ) - 1 := by omega
  have hc21 : ((3 * d2 - 1 : ℕ) : ℤ) = 3 * (d2 : ℤ) - 1 := by omega
  have hc12 : ((3 * d1 - 2 : ℕ) : ℤ) = 3 * (d1 : ℤ) - 2 := by omega
  have hc22 : ((3 * d2 - 2 : ℕ) : ℤ) = 3 * (d2 : ℤ) - 2 := by omega
  rw [kontsevichSymmKernel_def]
  have hstep :
      ((3 * d1 - 1 : ℕ) : ℤ) * ((3 * d2 - 1 : ℕ) : ℤ) *
          (2 * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2 * (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ) -
            (d1 : ℤ) ^ 3 * (d2 : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 1) : ℕ) : ℤ) -
            (d1 : ℤ) * (d2 : ℤ) ^ 3 * (((3 * (d1 + d2) - 4).choose (3 * d2 - 1) : ℕ) : ℤ)) =
        2 * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2 * ((3 * d1 - 1 : ℕ) : ℤ) * ((3 * d2 - 1 : ℕ) : ℤ) *
            (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ) -
          (d1 : ℤ) ^ 3 * (d2 : ℤ) * ((3 * d2 - 1 : ℕ) : ℤ) *
            (((3 * d2 - 2 : ℕ) : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ)) -
          (d1 : ℤ) * (d2 : ℤ) ^ 3 * ((3 * d1 - 1 : ℕ) : ℤ) *
            (((3 * d1 - 2 : ℕ) : ℤ) * (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ)) := by
    linear_combination
      -(d1 : ℤ) ^ 3 * (d2 : ℤ) * ((3 * d2 - 1 : ℕ) : ℤ) * habs1Z -
        (d1 : ℤ) * (d2 : ℤ) ^ 3 * ((3 * d1 - 1 : ℕ) : ℤ) * habs2Z
  rw [hstep, hc11, hc21, hc12, hc22]
  ring

/-- Strict positivity `0 < S(d₁, d₂)` of the symmetrized Kontsevich kernel for `1 ≤ d₁` and
`1 ≤ d₂`. -/
theorem kontsevichSymmKernel_pos {d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) :
    0 < kontsevichSymmKernel d1 d2 := by
  have hfac : 0 < ((3 * d1 - 1 : ℕ) : ℤ) * ((3 * d2 - 1 : ℕ) : ℤ) :=
    mul_pos (by omega) (by omega)
  have hchoose : 0 < (((3 * (d1 + d2) - 4).choose (3 * d1 - 2) : ℕ) : ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 * d1 - 2 ≤ 3 * (d1 + d2) - 4)
  have hd1z : 0 < (d1 : ℤ) := by omega
  have hd2z : 0 < (d2 : ℤ) := by omega
  have hpoly : 0 < (d1 : ℤ) ^ 2 * ((3 * d2 - 2 : ℕ) : ℤ) +
      (d2 : ℤ) ^ 2 * ((3 * d1 - 2 : ℕ) : ℤ) + 2 * (d1 : ℤ) * (d2 : ℤ) := by
    have hc1 : 0 < ((3 * d1 - 2 : ℕ) : ℤ) := by omega
    have hc2 : 0 < ((3 * d2 - 2 : ℕ) : ℤ) := by omega
    positivity
  have hprod : 0 < ((3 * d1 - 1 : ℕ) : ℤ) * ((3 * d2 - 1 : ℕ) : ℤ) *
      kontsevichSymmKernel d1 d2 := by
    rw [mul_kontsevichSymmKernel hd1 hd2]; positivity
  exact pos_of_mul_pos_right hprod hfac.le

/-- Symmetrized Kontsevich recursion `2 N_d = ∑_{d₁ = 1}^{d - 1} N_{d₁} N_{d - d₁} S(d₁, d - d₁)`
for `2 ≤ d`. -/
theorem two_mul_kontsevichCurveCount {d : ℕ} (hd : 2 ≤ d) :
    2 * kontsevichCurveCount d =
      ∑ d1 ∈ Finset.Ico 1 d,
        kontsevichCurveCount d1 * kontsevichCurveCount (d - d1) *
           kontsevichSymmKernel d1 (d - d1) := by
  rw [kontsevichCurveCount_of_two_le hd]
  set f : ℕ → ℤ := fun d1 ↦
    kontsevichCurveCount d1 * kontsevichCurveCount (d - d1) *
      ((d1 : ℤ) ^ 2 * ((d - d1 : ℕ) : ℤ) ^ 2 *
          (((3 * d - 4).choose (3 * d1 - 2) : ℕ) : ℤ) -
        (d1 : ℤ) ^ 3 * ((d - d1 : ℕ) : ℤ) *
          (((3 * d - 4).choose (3 * d1 - 1) : ℕ) : ℤ))
  have hrev : ∑ d1 ∈ Finset.Ico 1 d, f d1 = ∑ d1 ∈ Finset.Ico 1 d, f (d - d1) := by
    refine Finset.sum_nbij (fun d1 ↦ d - d1) ?_ ?_ ?_ ?_
    · intro d1 hd1; rw [Finset.mem_Ico] at hd1 ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at hab; omega
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_Ico] at hb
      exact ⟨d - b, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
    · intro d1 hd1; rw [Finset.mem_Ico] at hd1
      simp only [f, show d - (d - d1) = d1 by omega]
  rw [show 2 * ∑ d1 ∈ Finset.Ico 1 d, f d1 =
      (∑ d1 ∈ Finset.Ico 1 d, f d1) + ∑ d1 ∈ Finset.Ico 1 d, f (d - d1) by rw [← hrev, two_mul],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d1 hd1 ↦ ?_
  rw [Finset.mem_Ico] at hd1
  have hsymm : (3 * d - 4).choose (3 * (d - d1) - 2) = (3 * d - 4).choose (3 * d1 - 2) := by
    rw [← Nat.choose_symm (by omega : 3 * d1 - 2 ≤ 3 * d - 4)]; congr 1; omega
  simp only [f, kontsevichSymmKernel_def, show d - (d - d1) = d1 by omega,
    show d1 + (d - d1) = d by omega, hsymm]
  ring

/-! ### Formal Gromov–Witten potential of `ℙ²` and Kontsevich's WDVV theorem -/

/-- Anti-diagonal Poincaré inverse metric matrix `η_{u, v} = δ_{u + v, 2}` on `H*(ℙ²)` over the
formal power-series ring `ℚ⟦x₀, x₁, x₂⟧`. -/
noncomputable def planePoincareMetric : Matrix (Fin 3) (Fin 3) (MvPowerSeries (Fin 3) ℚ) :=
  Matrix.of fun u v ↦ if u.val + v.val = 2 then 1 else 0

/-- Unfolding equation for `planePoincareMetric`. -/
theorem planePoincareMetric_def :
    planePoincareMetric = Matrix.of fun u v : Fin 3 ↦
      if u.val + v.val = 2 then (1 : MvPowerSeries (Fin 3) ℚ) else 0 :=
  rfl

/-- Entry formula for the anti-diagonal Poincaré inverse metric `planePoincareMetric`. -/
@[simp, grind =]
theorem planePoincareMetric_apply (u v : Fin 3) :
    planePoincareMetric u v = if u.val + v.val = 2 then 1 else 0 :=
  rfl

/-- Symmetry of the Poincaré inverse metric `planePoincareMetric`. -/
theorem isSymm_planePoincareMetric : planePoincareMetric.IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, planePoincareMetric_apply]
  rw [add_comm]

/-- Involution property `η * η = 1` of the anti-diagonal Poincaré inverse metric. -/
@[simp, grind =]
theorem planePoincareMetric_mul_self :
    planePoincareMetric * planePoincareMetric = 1 := by
  ext u v
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases u <;> fin_cases v <;> simp [planePoincareMetric_apply]

/-- The determinant of `planePoincareMetric` is a unit (`det η = -1`). -/
theorem isUnit_det_planePoincareMetric : IsUnit planePoincareMetric.det := by
  let u : (Matrix (Fin 3) (Fin 3) (MvPowerSeries (Fin 3) ℚ))ˣ :=
    ⟨planePoincareMetric, planePoincareMetric, planePoincareMetric_mul_self,
      planePoincareMetric_mul_self⟩
  exact planePoincareMetric.isUnit_iff_isUnit_det.mp u.isUnit

/-- Formal genus-zero Gromov–Witten potential `Φ_c(x₀, x₁, x₂) ∈ ℚ⟦x₀, x₁, x₂⟧` of `ℙ²`
associated to a rational curve-count sequence `c : ℕ → ℚ`, combining the classical cubic
intersection potential `(1/2)(x₀² x₂ + x₀ x₁²)` with the quantum series in `x₁^k x₂^{3d - 1}`. -/
noncomputable def planeGWPotential (c : ℕ → ℚ) : MvPowerSeries (Fin 3) ℚ :=
  fun n ↦
    if n = single 0 2 + single 2 1 then (1 / 2 : ℚ)
    else if n = single 0 1 + single 1 2 then (1 / 2 : ℚ)
    else if n 0 = 0 ∧ 2 ≤ n 2 ∧ (n 2 + 1) % 3 = 0 then
      c ((n 2 + 1) / 3) * (((n 2 + 1) / 3 : ℕ) : ℚ) ^ n 1 /
        (((n 1).factorial : ℚ) * ((n 2).factorial : ℚ))
    else 0

/-- Unfolding equation for `planeGWPotential`. -/
theorem planeGWPotential_def (c : ℕ → ℚ) :
    planeGWPotential c = fun n ↦
      if n = single 0 2 + single 2 1 then (1 / 2 : ℚ)
      else if n = single 0 1 + single 1 2 then (1 / 2 : ℚ)
      else if n 0 = 0 ∧ 2 ≤ n 2 ∧ (n 2 + 1) % 3 = 0 then
        c ((n 2 + 1) / 3) * (((n 2 + 1) / 3 : ℕ) : ℚ) ^ n 1 /
          (((n 1).factorial : ℚ) * ((n 2).factorial : ℚ))
      else 0 :=
  rfl

/-- Coefficient formula for the formal genus-zero Gromov–Witten potential `planeGWPotential c`. -/
@[grind =]
theorem coeff_planeGWPotential (c : ℕ → ℚ) (n : Fin 3 →₀ ℕ) :
    coeff n (planeGWPotential c) =
      if n = single 0 2 + single 2 1 then (1 / 2 : ℚ)
      else if n = single 0 1 + single 1 2 then (1 / 2 : ℚ)
      else if n 0 = 0 ∧ 2 ≤ n 2 ∧ (n 2 + 1) % 3 = 0 then
        c ((n 2 + 1) / 3) * (((n 2 + 1) / 3 : ℕ) : ℚ) ^ n 1 /
          (((n 1).factorial : ℚ) * ((n 2).factorial : ℚ))
      else 0 :=
  rfl

/-- Classical cubic specialization: when `c = 0`, `Φ₀ = (1/2)(x₀² x₂ + x₀ x₁²)`. -/
theorem planeGWPotential_zero :
    planeGWPotential 0 =
      (1 / 2 : ℚ) • ((X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2 * X 2 + X 0 * X 1 ^ 2) := by
  ext n
  have h1 : (X 0 : MvPowerSeries (Fin 3) ℚ) ^ 2 * X 2 = monomial (single 0 2 + single 2 1) 1 := by
    rw [X_pow_eq, X_def, monomial_mul_monomial, one_mul]
  have h2 : (X 0 : MvPowerSeries (Fin 3) ℚ) * X 1 ^ 2 = monomial (single 0 1 + single 1 2) 1 := by
    rw [X_pow_eq, X_def, monomial_mul_monomial, one_mul]
  rw [h1, h2, map_smul, map_add, coeff_monomial, coeff_monomial, coeff_planeGWPotential]
  simp only [Pi.zero_apply, zero_mul, zero_div, ite_self, smul_eq_mul]
  by_cases hn1 : n = single 0 2 + single 2 1
  · subst hn1
    have hne : single (0 : Fin 3) 2 + single 2 1 ≠ single 0 1 + single 1 2 := by
      intro h; have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at h0
    simp [hne]
  · by_cases hn2 : n = single 0 1 + single 1 2
    · subst hn2; simp [hn1]
    · simp [hn1, hn2]

/-- Quantum coefficient extraction: for every `1 ≤ d` and `k : ℕ`, the `(0, k, 3d - 1)`-monomial
coefficient of `Φ_c` equals `c_d * d^k / (k! * (3d - 1)!)`. -/
theorem coeff_planeGWPotential_quantum (c : ℕ → ℚ) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    coeff (single 1 k + single 2 (3 * d - 1)) (planeGWPotential c) =
      c d * (d : ℚ) ^ k / ((k.factorial : ℚ) * ((3 * d - 1).factorial : ℚ)) := by
  set n : Fin 3 →₀ ℕ := single 1 k + single 2 (3 * d - 1)
  have hn0 : n 0 = 0 := by simp [n]
  have hn1 : n 1 = k := by simp [n]
  have hn2 : n 2 = 3 * d - 1 := by simp [n]
  have hne1 : n ≠ single 0 2 + single 2 1 := fun h ↦ by
    simpa [hn0] using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
  have hne2 : n ≠ single 0 1 + single 1 2 := fun h ↦ by
    simpa [hn0] using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
  change coeff n (planeGWPotential c) = _
  rw [coeff_planeGWPotential, ite_eq_right hne1, ite_eq_right hne2,
    ite_eq_left ⟨hn0, by omega, by omega⟩, show (n 2 + 1) / 3 = d by omega, hn1, hn2]

/-- Third formal partial derivative tensor `Φ₃(i, j, k) = ∂ᵢ ∂ⱼ ∂ₖ Φ_c` of the Gromov–Witten
potential of `ℙ²`. -/
noncomputable def planeGWThirdDeriv (c : ℕ → ℚ) (i j k : Fin 3) : MvPowerSeries (Fin 3) ℚ :=
  pderiv i (pderiv j (pderiv k (planeGWPotential c)))

/-- Unfolding equation for `planeGWThirdDeriv`. -/
theorem planeGWThirdDeriv_def (c : ℕ → ℚ) (i j k : Fin 3) :
    planeGWThirdDeriv c i j k = pderiv i (pderiv j (pderiv k (planeGWPotential c))) :=
  rfl

private lemma pderiv_comm_fin_three (i j : Fin 3) (f : MvPowerSeries (Fin 3) ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  ext n
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv,
    show n + single i 1 + single j 1 = n + single j 1 + single i 1 by abel]
  by_cases hij : i = j
  · subst hij; ring
  · have h1 : ((n + single i 1 : Fin 3 →₀ ℕ) j) = n j := by
      rw [Finsupp.add_apply, single_eq_of_ne (Ne.symm hij), add_zero]
    have h2 : ((n + single j 1 : Fin 3 →₀ ℕ) i) = n i := by
      rw [Finsupp.add_apply, single_eq_of_ne hij, add_zero]
    rw [h1, h2]; ring

/-- Symmetry of `planeGWThirdDeriv` in its first two indices. -/
theorem planeGWThirdDeriv_symm_12 (c : ℕ → ℚ) (i j k : Fin 3) :
    planeGWThirdDeriv c i j k = planeGWThirdDeriv c j i k :=
  pderiv_comm_fin_three i j _

/-- Symmetry of `planeGWThirdDeriv` in its last two indices. -/
theorem planeGWThirdDeriv_symm_23 (c : ℕ → ℚ) (i j k : Fin 3) :
    planeGWThirdDeriv c i j k = planeGWThirdDeriv c i k j := by
  rw [planeGWThirdDeriv_def, planeGWThirdDeriv_def, pderiv_comm_fin_three j k]

private lemma coeff_planeGWThirdDeriv (c : ℕ → ℚ) (i j k : Fin 3) (n : Fin 3 →₀ ℕ) :
    coeff n (planeGWThirdDeriv c i j k) =
      coeff (n + single i 1 + single j 1 + single k 1) (planeGWPotential c) *
        ((((n + single i 1 + single j 1 : Fin 3 →₀ ℕ) k) : ℚ) + 1) *
        ((((n + single i 1 : Fin 3 →₀ ℕ) j) : ℚ) + 1) *
        ((n i : ℚ) + 1) := by
  rw [planeGWThirdDeriv_def, coeff_pderiv, coeff_pderiv, coeff_pderiv]

/-- Every third partial derivative of `Φ_c` involving index `0` equals the constant Poincaré
pairing `δ_{j + k, 2}`. -/
@[simp, grind =]
theorem planeGWThirdDeriv_zero (c : ℕ → ℚ) (j k : Fin 3) :
    planeGWThirdDeriv c 0 j k = if j.val + k.val = 2 then 1 else 0 := by
  ext n
  rw [coeff_planeGWThirdDeriv, coeff_planeGWPotential]
  set m : Fin 3 →₀ ℕ := n + single 0 1 + single j 1 + single k 1
  have hm0 : m 0 ≠ 0 := by
    have h1 : (single (0 : Fin 3) 1) 0 = 1 := by simp
    simp only [m, Finsupp.add_apply, h1]; omega
  rw [ite_eq_right (fun h : m 0 = 0 ∧ 2 ≤ m 2 ∧ (m 2 + 1) % 3 = 0 ↦ hm0 h.1)]
  by_cases h1 : m = single 0 2 + single 2 1
  · have hc0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h1
    have hc1 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) h1
    have hc2 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) h1
    simp only [m, Fin.isValue, Finsupp.add_apply, single_apply, Fin.reduceEq,
      ite_true, ite_false] at hc0 hc1 hc2
    have hjk : j.val + k.val = 2 ∧ n = 0 :=
      ⟨by fin_cases j <;> fin_cases k <;>
            simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ite_true,
              ite_false] at hc0 hc1 hc2 ⊢ <;> omega,
       by ext u; fin_cases j <;> fin_cases k <;> fin_cases u <;>
            simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false,
              Finsupp.zero_apply] at hc0 hc1 hc2 ⊢ <;> omega⟩
    rcases hjk with ⟨hjk2, rfl⟩
    rw [ite_eq_left h1, ite_eq_left hjk2]
    fin_cases j <;> fin_cases k <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Nat.reduceAdd, Nat.reduceEqDiff] at hjk2 ⊢ <;>
      simp [Finsupp.add_apply] <;> norm_num
  · by_cases h2 : m = single 0 1 + single 1 2
    · have hc0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h2
      have hc1 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) h2
      have hc2 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) h2
      simp only [m, Fin.isValue, Finsupp.add_apply, single_apply, Fin.reduceEq,
        ite_true, ite_false] at hc0 hc1 hc2
      have hjk : j = 1 ∧ k = 1 ∧ n = 0 :=
        ⟨by fin_cases j <;> fin_cases k <;>
              simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ite_true,
                ite_false] at hc0 hc1 hc2 ⊢ <;> omega,
         by fin_cases j <;> fin_cases k <;>
              simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ite_true,
                ite_false] at hc0 hc1 hc2 ⊢ <;> omega,
         by ext u; fin_cases j <;> fin_cases k <;> fin_cases u <;>
              simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false,
                Finsupp.zero_apply] at hc0 hc1 hc2 ⊢ <;> omega⟩
      rcases hjk with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_right h1, ite_eq_left h2]
      simp [Finsupp.add_apply]; norm_num
    · rw [ite_eq_right h1, ite_eq_right h2]
      simp only [zero_mul]
      by_cases hjk2 : j.val + k.val = 2
      · rw [ite_eq_left hjk2, coeff_one]
        have hn0 : n ≠ 0 := by
          rintro rfl
          fin_cases j <;> fin_cases k
          all_goals simp only [Nat.reduceAdd, Nat.reduceEqDiff] at hjk2
          · apply h1; ext u; fin_cases u <;> simp [m]
          · apply h2; ext u; fin_cases u <;> simp [m]
          · apply h1; ext u; fin_cases u <;> simp [m]
        rw [ite_eq_right hn0]
      · rw [ite_eq_right hjk2, coeff_zero]

private noncomputable def planeGWSeriesTerm (c : ℕ → ℚ) (a1 a2 : ℕ) : MvPowerSeries (Fin 3) ℚ :=
  fun n ↦
    if n 0 = 0 ∧ 2 ≤ n 2 + a2 ∧ (n 2 + a2 + 1) % 3 = 0 then
      c ((n 2 + a2 + 1) / 3) * (((n 2 + a2 + 1) / 3 : ℕ) : ℚ) ^ (n 1 + a1) /
        (((n 1).factorial : ℚ) * ((n 2).factorial : ℚ))
    else 0

private lemma planeGWThirdDeriv_pure_helper (c : ℕ → ℚ) {a1 a2 : ℕ} (ha : a1 + a2 = 3)
    (i j k : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (ha1 : (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0) + (if k = 1 then 1 else 0) = a1)
    (ha2 : (if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) + (if k = 2 then 1 else 0) = a2)
    (hfac : ∀ n : Fin 3 →₀ ℕ,
      (((n 1 + a1).factorial : ℚ) * ((n 2 + a2).factorial : ℚ)) =
        ((n 1).factorial : ℚ) * ((n 2).factorial : ℚ) *
          (((((n + single i 1 + single j 1 : Fin 3 →₀ ℕ) k) : ℚ) + 1) *
            ((((n + single i 1 : Fin 3 →₀ ℕ) j) : ℚ) + 1) *
            ((n i : ℚ) + 1))) :
    planeGWThirdDeriv c i j k = planeGWSeriesTerm c a1 a2 := by
  ext n
  rw [coeff_planeGWThirdDeriv, coeff_planeGWPotential]
  set m : Fin 3 →₀ ℕ := n + single i 1 + single j 1 + single k 1
  have hm0 : m 0 = n 0 := by
    simp only [m, Finsupp.add_apply]
    rw [single_eq_of_ne (Ne.symm hi), single_eq_of_ne (Ne.symm hj), single_eq_of_ne (Ne.symm hk)]
    omega
  have hm1 : m 1 = n 1 + a1 := by simp [m, ← ha1, Finsupp.add_apply, single_apply]; omega
  have hm2 : m 2 = n 2 + a2 := by simp [m, ← ha2, Finsupp.add_apply, single_apply]; omega
  have hne1 : m ≠ single 0 2 + single 2 1 := fun h ↦ by
    have hc1 : m 1 = 0 := by simpa using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    have hc2 : m 2 = 1 := by simpa using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
    omega
  have hne2 : m ≠ single 0 1 + single 1 2 := fun h ↦ by
    have hc1 : m 1 = 2 := by simpa using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    have hc2 : m 2 = 0 := by simpa using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
    omega
  rw [ite_eq_right hne1, ite_eq_right hne2]
  change (if m 0 = 0 ∧ 2 ≤ m 2 ∧ (m 2 + 1) % 3 = 0 then _ else 0) * _ * _ * _ =
    if n 0 = 0 ∧ 2 ≤ n 2 + a2 ∧ (n 2 + a2 + 1) % 3 = 0 then _ else 0
  simp only [hm0, hm1, hm2]
  split_ifs with hcond
  · set d := (n 2 + a2 + 1) / 3
    set F : ℚ :=
      ((((n + single i 1 + single j 1 : Fin 3 →₀ ℕ) k) : ℚ) + 1) *
        ((((n + single i 1 : Fin 3 →₀ ℕ) j) : ℚ) + 1) *
        ((n i : ℚ) + 1)
    have hfac_n : (((n 1 + a1).factorial : ℚ) * ((n 2 + a2).factorial : ℚ)) =
        ((n 1).factorial : ℚ) * ((n 2).factorial : ℚ) * F := hfac n
    have hnz1 : ((n 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnz2 : ((n 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnz1a : ((n 1 + a1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnz2a : ((n 2 + a2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hF_ne : F ≠ 0 := fun hF0 ↦ by
      rw [hF0, mul_zero] at hfac_n; exact mul_ne_zero hnz1a hnz2a hfac_n
    change c d * (d : ℚ) ^ (n 1 + a1) /
        (((n 1 + a1).factorial : ℚ) * ((n 2 + a2).factorial : ℚ)) *
        ((((n + single i 1 + single j 1 : Fin 3 →₀ ℕ) k) : ℚ) + 1) *
        ((((n + single i 1 : Fin 3 →₀ ℕ) j) : ℚ) + 1) *
        ((n i : ℚ) + 1) =
      c d * (d : ℚ) ^ (n 1 + a1) / (((n 1).factorial : ℚ) * ((n 2).factorial : ℚ))
    have hmul :
        c d * (d : ℚ) ^ (n 1 + a1) /
            (((n 1 + a1).factorial : ℚ) * ((n 2 + a2).factorial : ℚ)) *
            ((((n + single i 1 + single j 1 : Fin 3 →₀ ℕ) k) : ℚ) + 1) *
            ((((n + single i 1 : Fin 3 →₀ ℕ) j) : ℚ) + 1) * ((n i : ℚ) + 1) =
          c d * (d : ℚ) ^ (n 1 + a1) /
            (((n 1 + a1).factorial : ℚ) * ((n 2 + a2).factorial : ℚ)) * F := by
      dsimp only [F]; ring
    rw [hmul, hfac_n]
    field_simp [hF_ne]
  · ring

private lemma planeGWThirdDeriv_111 (c : ℕ → ℚ) :
    planeGWThirdDeriv c 1 1 1 = planeGWSeriesTerm c 3 0 := by
  refine planeGWThirdDeriv_pure_helper c rfl 1 1 1 (by decide) (by decide) (by decide) rfl rfl
    fun n ↦ ?_
  have h : (n 1 + 3).factorial = (n 1 + 3) * ((n 1 + 2) * ((n 1 + 1) * (n 1).factorial)) := by
    rw [show n 1 + 3 = (n 1 + 2) + 1 by omega, Nat.factorial_succ,
      show n 1 + 2 = (n 1 + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  simp only [add_zero, Finsupp.add_apply, single_eq_same, h, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma planeGWThirdDeriv_112 (c : ℕ → ℚ) :
    planeGWThirdDeriv c 1 1 2 = planeGWSeriesTerm c 2 1 := by
  refine planeGWThirdDeriv_pure_helper c rfl 1 1 2 (by decide) (by decide) (by decide) rfl rfl
    fun n ↦ ?_
  have h1 : (n 1 + 2).factorial = (n 1 + 2) * ((n 1 + 1) * (n 1).factorial) := by
    rw [show n 1 + 2 = (n 1 + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have hs12 : ((single 1 1 : Fin 3 →₀ ℕ) 2) = 0 := by simp
  simp only [Finsupp.add_apply, single_eq_same, hs12, add_zero, h1,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma planeGWThirdDeriv_122 (c : ℕ → ℚ) :
    planeGWThirdDeriv c 1 2 2 = planeGWSeriesTerm c 1 2 := by
  refine planeGWThirdDeriv_pure_helper c rfl 1 2 2 (by decide) (by decide) (by decide) rfl rfl
    fun n ↦ ?_
  have h2 : (n 2 + 2).factorial = (n 2 + 2) * ((n 2 + 1) * (n 2).factorial) := by
    rw [show n 2 + 2 = (n 2 + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have hs12 : ((single 1 1 : Fin 3 →₀ ℕ) 2) = 0 := by simp
  simp only [Finsupp.add_apply, single_eq_same, hs12, add_zero, h2,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma planeGWThirdDeriv_222 (c : ℕ → ℚ) :
    planeGWThirdDeriv c 2 2 2 = planeGWSeriesTerm c 0 3 := by
  refine planeGWThirdDeriv_pure_helper c rfl 2 2 2 (by decide) (by decide) (by decide) rfl rfl
    fun n ↦ ?_
  have h : (n 2 + 3).factorial = (n 2 + 3) * ((n 2 + 2) * ((n 2 + 1) * (n 2).factorial)) := by
    rw [show n 2 + 3 = (n 2 + 2) + 1 by omega, Nat.factorial_succ,
      show n 2 + 2 = (n 2 + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  simp only [add_zero, Finsupp.add_apply, single_eq_same, h, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  ring

private lemma coeff_planeGWSeriesTerm_mul (c : ℕ → ℚ) {a1 a2 b1 b2 : ℕ}
    (ha2 : a2 ≤ 2) (hab2 : a2 + b2 = 2) (n : Fin 3 →₀ ℕ) :
    coeff n (planeGWSeriesTerm c a1 a2 * planeGWSeriesTerm c b1 b2) =
      if n 0 = 0 ∧ (n 2 + 4) % 3 = 0 then
        (((n 2 + 4) / 3 : ℕ) : ℚ) ^ n 1 / (((n 1).factorial : ℚ) * ((n 2).factorial : ℚ)) *
          ∑ d1 ∈ Finset.Ico 1 ((n 2 + 4) / 3),
            c d1 * c ((n 2 + 4) / 3 - d1) * (d1 : ℚ) ^ a1 * (((n 2 + 4) / 3 - d1 : ℕ) : ℚ) ^ b1 *
              ((n 2).choose (3 * d1 - 1 - a2) : ℚ)
      else 0 := by
  classical
  rw [coeff_mul]
  by_cases hcond : n 0 = 0 ∧ (n 2 + 4) % 3 = 0
  · rw [ite_eq_left hcond]
    rcases hcond with ⟨hn0, hn2_mod⟩
    set d := (n 2 + 4) / 3
    have hd_ge : 2 ≤ d := by omega
    have hn2_eq : n 2 = 3 * d - 4 := by omega
    set S := (Finset.antidiagonal n).filter (fun pq : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) ↦
      (2 ≤ pq.1 2 + a2 ∧ (pq.1 2 + a2 + 1) % 3 = 0) ∧
      (2 ≤ pq.2 2 + b2 ∧ (pq.2 2 + b2 + 1) % 3 = 0))
    have hsum_filter :
        ∑ pq ∈ Finset.antidiagonal n,
            coeff pq.1 (planeGWSeriesTerm c a1 a2) * coeff pq.2 (planeGWSeriesTerm c b1 b2) =
          ∑ pq ∈ S,
            coeff pq.1 (planeGWSeriesTerm c a1 a2) * coeff pq.2 (planeGWSeriesTerm c b1 b2) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro pq hpq hnot
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      change (if pq.1 0 = 0 ∧ 2 ≤ pq.1 2 + a2 ∧ (pq.1 2 + a2 + 1) % 3 = 0 then _ else 0) *
        (if pq.2 0 = 0 ∧ 2 ≤ pq.2 2 + b2 ∧ (pq.2 2 + b2 + 1) % 3 = 0 then _ else 0) = 0
      by_cases hA : 2 ≤ pq.1 2 + a2 ∧ (pq.1 2 + a2 + 1) % 3 = 0
      · have hB : ¬(2 ≤ pq.2 2 + b2 ∧ (pq.2 2 + b2 + 1) % 3 = 0) := by
          have := hnot hpq hA; omega
        rw [ite_eq_right (c := pq.2 0 = 0 ∧ _) (fun h ↦ hB h.2), mul_zero]
      · rw [ite_eq_right (c := pq.1 0 = 0 ∧ _) (fun h ↦ hA h.2), zero_mul]
    rw [hsum_filter]
    let mkPQ : ℕ × ℕ → (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) := fun dk ↦
      (single 1 dk.2 + single 2 (3 * dk.1 - 1 - a2),
       single 1 (n 1 - dk.2) + single 2 (3 * (d - dk.1) - 1 - b2))
    have hbij :
        ∑ pq ∈ S,
            coeff pq.1 (planeGWSeriesTerm c a1 a2) * coeff pq.2 (planeGWSeriesTerm c b1 b2) =
          ∑ dk ∈ Finset.Ico 1 d ×ˢ Finset.range (n 1 + 1),
            coeff (mkPQ dk).1 (planeGWSeriesTerm c a1 a2) *
              coeff (mkPQ dk).2 (planeGWSeriesTerm c b1 b2) := by
      symm
      refine Finset.sum_nbij mkPQ ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨d1, k1⟩ hdk
        rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hdk
        rcases hdk with ⟨⟨hd1_lo, hd1_hi⟩, hk1⟩
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        refine ⟨?_, ?_, ?_⟩
        · ext u
          fin_cases u <;>
            simp only [mkPQ, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, Finsupp.add_apply,
              single_apply, ite_true, ite_false] <;> omega
        · simp only [mkPQ, Fin.isValue, Fin.reduceEq, Finsupp.add_apply, single_apply,
            ite_true, ite_false]; omega
        · simp only [mkPQ, Fin.isValue, Fin.reduceEq, Finsupp.add_apply, single_apply,
            ite_true, ite_false]; omega
      · rintro ⟨d1, k1⟩ hdk ⟨d1', k1'⟩ hdk' heq
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hdk hdk'
        have h1 := congr_arg (fun pq : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) ↦ pq.1 1) heq
        have h2 := congr_arg (fun pq : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ) ↦ pq.1 2) heq
        simp only [mkPQ, Fin.isValue, Fin.reduceEq, Finsupp.add_apply, single_apply,
          ite_true, ite_false] at h1 h2
        ext <;> omega
      · intro pq hpq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hpq
        rcases hpq with ⟨hpq_sum, ⟨hp2_ge, hp2_mod⟩, ⟨hq2_ge, hq2_mod⟩⟩
        have hpq0 : pq.1 0 + pq.2 0 = n 0 := by
          simpa only [Finsupp.add_apply] using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) hpq_sum
        have hpq1 : pq.1 1 + pq.2 1 = n 1 := by
          simpa only [Finsupp.add_apply] using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) hpq_sum
        have hpq2 : pq.1 2 + pq.2 2 = n 2 := by
          simpa only [Finsupp.add_apply] using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) hpq_sum
        let d1 := (pq.1 2 + a2 + 1) / 3
        let k1 := pq.1 1
        refine ⟨(d1, k1), Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr (by omega)⟩), ?_⟩
        ext u <;> fin_cases u <;>
          simp only [mkPQ, d1, k1, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
            Finsupp.add_apply, single_apply, ite_true, ite_false] <;> omega
    rw [hbij, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d1 hd1 ↦ ?_
    rw [Finset.mem_Ico] at hd1
    rcases hd1 with ⟨hd1_lo, hd1_hi⟩
    have hinner :
        ∀ k1 ∈ Finset.range (n 1 + 1),
          coeff (mkPQ (d1, k1)).1 (planeGWSeriesTerm c a1 a2) *
              coeff (mkPQ (d1, k1)).2 (planeGWSeriesTerm c b1 b2) =
            (c d1 * c (d - d1) * (d1 : ℚ) ^ a1 * ((d - d1 : ℕ) : ℚ) ^ b1 *
              ((n 2).choose (3 * d1 - 1 - a2) : ℚ) /
              (((n 1).factorial : ℚ) * ((n 2).factorial : ℚ))) *
              ((d1 : ℚ) ^ k1 * ((d - d1 : ℕ) : ℚ) ^ (n 1 - k1) * ((n 1).choose k1 : ℚ)) := by
      intro k1 hk1
      rw [Finset.mem_range] at hk1
      set p2 := 3 * d1 - 1 - a2
      set q2 := 3 * (d - d1) - 1 - b2
      have hp2_add : p2 + q2 = n 2 := by omega
      have hcond1 : (mkPQ (d1, k1)).1 0 = 0 ∧ 2 ≤ (mkPQ (d1, k1)).1 2 + a2 ∧
          ((mkPQ (d1, k1)).1 2 + a2 + 1) % 3 = 0 := by
        simp only [mkPQ, Fin.isValue, Fin.reduceEq, Finsupp.add_apply, single_apply,
          ite_true, ite_false]; omega
      have hcond2 : (mkPQ (d1, k1)).2 0 = 0 ∧ 2 ≤ (mkPQ (d1, k1)).2 2 + b2 ∧
          ((mkPQ (d1, k1)).2 2 + b2 + 1) % 3 = 0 := by
        simp only [mkPQ, Fin.isValue, Fin.reduceEq, Finsupp.add_apply, single_apply,
          ite_true, ite_false]; omega
      change (if (mkPQ (d1, k1)).1 0 = 0 ∧ _ then _ else 0) *
        (if (mkPQ (d1, k1)).2 0 = 0 ∧ _ then _ else 0) = _
      rw [ite_eq_left hcond1, ite_eq_left hcond2]
      have hm11 : (mkPQ (d1, k1)).1 1 = k1 := by simp [mkPQ]
      have hm12 : (mkPQ (d1, k1)).1 2 = p2 := by simp [mkPQ, p2]
      have hm21 : (mkPQ (d1, k1)).2 1 = n 1 - k1 := by simp [mkPQ]
      have hm22 : (mkPQ (d1, k1)).2 2 = q2 := by simp [mkPQ, q2]
      rw [hm11, hm12, hm21, hm22, show (p2 + a2 + 1) / 3 = d1 by omega,
        show (q2 + b2 + 1) / 3 = d - d1 by omega]
      have hch1 : ((n 1).choose k1 : ℚ) * (k1.factorial : ℚ) * ((n 1 - k1).factorial : ℚ) =
          ((n 1).factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k1 ≤ n 1)
      have hch2 : ((n 2).choose p2 : ℚ) * (p2.factorial : ℚ) * (q2.factorial : ℚ) =
          ((n 2).factorial : ℚ) := by
        rw [show q2 = n 2 - p2 by omega]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : p2 ≤ n 2)
      have hnz_k1 : (k1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnz_nk1 : ((n 1 - k1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnz_p2 : (p2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnz_q2 : (q2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnz_ch1 : ((n 1).choose k1 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k1 ≤ n 1)).ne'
      have hnz_ch2 : ((n 2).choose p2 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : p2 ≤ n 2)).ne'
      rw [pow_add (d1 : ℚ) k1 a1, pow_add ((d - d1 : ℕ) : ℚ) (n 1 - k1) b1, ← hch1, ← hch2]
      field_simp [hnz_k1, hnz_nk1, hnz_p2, hnz_q2, hnz_ch1, hnz_ch2]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hbinom :
        ∑ k1 ∈ Finset.range (n 1 + 1),
            (d1 : ℚ) ^ k1 * ((d - d1 : ℕ) : ℚ) ^ (n 1 - k1) * ((n 1).choose k1 : ℚ) =
          (d : ℚ) ^ n 1 := by
      have hd_cast : (d1 : ℚ) + ((d - d1 : ℕ) : ℚ) = (d : ℚ) := by
        exact_mod_cast (by omega : d1 + (d - d1) = d)
      rw [← hd_cast, add_pow]
    rw [hbinom]
    ring
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    change (if pq.1 0 = 0 ∧ 2 ≤ pq.1 2 + a2 ∧ (pq.1 2 + a2 + 1) % 3 = 0 then _ else 0) *
      (if pq.2 0 = 0 ∧ 2 ≤ pq.2 2 + b2 ∧ (pq.2 2 + b2 + 1) % 3 = 0 then _ else 0) = 0
    by_cases hA : pq.1 0 = 0 ∧ 2 ≤ pq.1 2 + a2 ∧ (pq.1 2 + a2 + 1) % 3 = 0
    · by_cases hB : pq.2 0 = 0 ∧ 2 ≤ pq.2 2 + b2 ∧ (pq.2 2 + b2 + 1) % 3 = 0
      · exfalso
        apply hcond
        have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) (Finset.mem_antidiagonal.mp hpq)
        have h2 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) (Finset.mem_antidiagonal.mp hpq)
        simp only [Finsupp.add_apply] at h0 h2
        omega
      · rw [ite_eq_right hB, mul_zero]
    · rw [ite_eq_right hA, zero_mul]

/-- Reduction of the WDVV system for `(planePoincareMetric, planeGWThirdDeriv c)` to Kontsevich's
partial differential equation `∂₂³ Φ_c = (∂₁² ∂₂ Φ_c)² - (∂₁³ Φ_c)(∂₁ ∂₂² Φ_c)`. -/
theorem satisfiesWDVV_planeGWThirdDeriv_iff_pde (c : ℕ → ℚ) :
    SatisfiesTensorWDVV planePoincareMetric (planeGWThirdDeriv c) ↔
      planeGWThirdDeriv c 2 2 2 =
        planeGWThirdDeriv c 1 1 2 * planeGWThirdDeriv c 1 1 2 -
          planeGWThirdDeriv c 1 1 1 * planeGWThirdDeriv c 1 2 2 := by
  have hs12 := planeGWThirdDeriv_symm_12 c
  have hs23 := planeGWThirdDeriv_symm_23 c
  have hs13 (i j k : Fin 3) : planeGWThirdDeriv c i j k = planeGWThirdDeriv c k j i := by
    rw [hs12 i j k, hs23 j i k, hs12 j k i]
  have h110 : planeGWThirdDeriv c 1 1 0 = 1 := by simp [hs13 1 1 0]
  have h120 : planeGWThirdDeriv c 1 2 0 = 0 := by simp [hs13 1 2 0]
  have h012 : planeGWThirdDeriv c 0 1 2 = 0 := by simp
  have h022 : planeGWThirdDeriv c 0 2 2 = 0 := by simp
  have hcontract (x y u v : Fin 3) :
      ∑ k : Fin 3, ∑ l : Fin 3,
          planeGWThirdDeriv c x y k * planePoincareMetric k l * planeGWThirdDeriv c l u v =
        planeGWThirdDeriv c x y 0 * planeGWThirdDeriv c 2 u v +
          planeGWThirdDeriv c x y 1 * planeGWThirdDeriv c 1 u v +
          planeGWThirdDeriv c x y 2 * planeGWThirdDeriv c 0 u v := by
    simp only [Fin.sum_univ_three, planePoincareMetric_apply, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero,
      zero_mul, add_zero, zero_add]
  constructor
  · intro h
    have h1122 := (satisfiesTensorWDVV_iff _ _).mp h 1 1 2 2
    rw [hcontract 1 1 2 2, hcontract 1 2 1 2, h110, one_mul, h022, mul_zero, add_zero,
      h120, zero_mul, zero_add, hs23 1 2 1, h012, mul_zero, add_zero] at h1122
    linear_combination h1122
  · intro hpde
    rw [satisfiesTensorWDVV_iff]
    intro i j a b
    rw [hcontract i j a b, hcontract j a i b]
    let g111 := planeGWThirdDeriv c 1 1 1
    let g112 := planeGWThirdDeriv c 1 1 2
    let g122 := planeGWThirdDeriv c 1 2 2
    let g222 := planeGWThirdDeriv c 2 2 2
    have hpde' : g222 = g112 * g112 - g111 * g122 := hpde
    have hnorm (u v w : Fin 3) :
        planeGWThirdDeriv c u v w =
          if u = 0 ∨ v = 0 ∨ w = 0 then
            if u.val + v.val + w.val = 2 then 1 else 0
          else if u.val + v.val + w.val = 3 then g111
          else if u.val + v.val + w.val = 4 then g112
          else if u.val + v.val + w.val = 5 then g122
          else g222 := by
      fin_cases u <;> simp only [Fin.reduceFinMk]
      · rw [planeGWThirdDeriv_zero]; fin_cases v <;> fin_cases w <;> simp
      · fin_cases v <;> simp only [Fin.reduceFinMk]
        · rw [hs12 1 0, planeGWThirdDeriv_zero]; fin_cases w <;> simp
        · fin_cases w
          · exact h110
          · rfl
          · rfl
        · fin_cases w
          · exact h120
          · simpa using hs23 1 2 1
          · rfl
      · fin_cases v <;> simp only [Fin.reduceFinMk]
        · rw [hs12 2 0, planeGWThirdDeriv_zero]; fin_cases w <;> simp
        · fin_cases w
          · simpa [h012] using hs13 2 1 0
          · simpa using (hs12 2 1 1).trans (hs23 1 2 1)
          · simpa using hs12 2 1 2
        · fin_cases w
          · simpa [h022] using hs13 2 2 0
          · simpa using hs13 2 2 1
          · rfl
    rw [hnorm i j 0, hnorm 2 a b, hnorm i j 1, hnorm 1 a b, hnorm i j 2, hnorm 0 a b,
      hnorm j a 0, hnorm 2 i b, hnorm j a 1, hnorm 1 i b, hnorm j a 2, hnorm 0 i b]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, Fin.val_zero, Fin.val_one,
        Fin.val_two, or_true, true_or, or_self, ↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff,
        hpde'] <;>
      ring

/-- **Kontsevich's Theorem for `ℙ²`**: the formal Gromov–Witten potential `planeGWPotential c`
satisfies the WDVV equations in `ℚ⟦x₀, x₁, x₂⟧` with respect to `planePoincareMetric` if and only
if the rational curve coefficients `c` satisfy Kontsevich's recursion for every `d ≥ 2`. -/
theorem satisfiesWDVV_planeGWThirdDeriv_iff (c : ℕ → ℚ) :
    SatisfiesTensorWDVV planePoincareMetric (planeGWThirdDeriv c) ↔
      ∀ d : ℕ, 2 ≤ d →
        c d = ∑ d1 ∈ Finset.Ico 1 d,
          c d1 * c (d - d1) *
            ((d1 : ℚ) ^ 2 * ((d - d1 : ℕ) : ℚ) ^ 2 *
                (((3 * d - 4).choose (3 * d1 - 2) : ℕ) : ℚ) -
              (d1 : ℚ) ^ 3 * ((d - d1 : ℕ) : ℚ) *
                (((3 * d - 4).choose (3 * d1 - 1) : ℕ) : ℚ)) := by
  rw [satisfiesWDVV_planeGWThirdDeriv_iff_pde, planeGWThirdDeriv_222, planeGWThirdDeriv_112,
    planeGWThirdDeriv_111, planeGWThirdDeriv_122]
  constructor
  · intro hpde d hd
    let n : Fin 3 →₀ ℕ := single 2 (3 * d - 4)
    have hn := congr_arg (coeff n) hpde
    rw [map_sub, coeff_planeGWSeriesTerm_mul c (by decide) rfl n,
      coeff_planeGWSeriesTerm_mul c (by decide) rfl n] at hn
    have hn0 : n 0 = 0 := by simp [n]
    have hn1 : n 1 = 0 := by simp [n]
    have hn2 : n 2 = 3 * d - 4 := by simp [n]
    have hmod : (n 2 + 4) % 3 = 0 := by omega
    have hdiv : (n 2 + 4) / 3 = d := by omega
    have hcond_lhs : n 0 = 0 ∧ 2 ≤ n 2 + 3 ∧ (n 2 + 3 + 1) % 3 = 0 := ⟨hn0, by omega, by omega⟩
    have hlhs : coeff n (planeGWSeriesTerm c 0 3) =
        c d / (((3 * d - 4).factorial : ℚ)) := by
      change (if n 0 = 0 ∧ 2 ≤ n 2 + 3 ∧ (n 2 + 3 + 1) % 3 = 0 then _ else 0) = _
      rw [ite_eq_left hcond_lhs, show (n 2 + 3 + 1) / 3 = d by omega, hn1, hn2]
      simp
    rw [hlhs, ite_eq_left ⟨hn0, hmod⟩, ite_eq_left ⟨hn0, hmod⟩, hdiv, hn1, hn2] at hn
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, tsub_zero] at hn
    have hnz : (((3 * d - 4).factorial : ℚ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul := congrArg (fun x : ℚ ↦ x * ((3 * d - 4).factorial : ℚ)) hn
    change c d / ((3 * d - 4).factorial : ℚ) * ((3 * d - 4).factorial : ℚ) = _ at hmul
    rw [div_mul_cancel₀ _ hnz, sub_mul, mul_right_comm (1 / _), div_mul_cancel₀ _ hnz,
      one_mul, mul_right_comm (1 / _), div_mul_cancel₀ _ hnz, one_mul,
      ← Finset.sum_sub_distrib] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun d1 hd1 ↦ ?_
    rw [Finset.mem_Ico] at hd1
    rw [show 3 * d1 - 1 - 1 = 3 * d1 - 2 by omega]
    ring
  · intro hrec
    ext n
    rw [map_sub, coeff_planeGWSeriesTerm_mul c (by decide) rfl n,
      coeff_planeGWSeriesTerm_mul c (by decide) rfl n]
    change (if n 0 = 0 ∧ 2 ≤ n 2 + 3 ∧ (n 2 + 3 + 1) % 3 = 0 then _ else 0) = _
    have hcond_eq : (n 0 = 0 ∧ 2 ≤ n 2 + 3 ∧ (n 2 + 3 + 1) % 3 = 0) ↔
        (n 0 = 0 ∧ (n 2 + 4) % 3 = 0) := by omega
    by_cases hcond : n 0 = 0 ∧ (n 2 + 4) % 3 = 0
    · rw [ite_eq_left (hcond_eq.mpr hcond), ite_eq_left hcond, ite_eq_left hcond]
      set d := (n 2 + 4) / 3
      have hd_ge : 2 ≤ d := by omega
      have hn2_eq : n 2 = 3 * d - 4 := by omega
      change c d * (d : ℚ) ^ (n 1 + 0) / (((n 1).factorial : ℚ) * ((n 2).factorial : ℚ)) = _
      rw [add_zero, hrec d hd_ge, ← mul_sub, ← Finset.sum_sub_distrib]
      have hsum_eq :
          (∑ d1 ∈ Finset.Ico 1 d,
            (c d1 * c (d - d1) * (d1 : ℚ) ^ 2 * ((d - d1 : ℕ) : ℚ) ^ 2 *
                ((n 2).choose (3 * d1 - 1 - 1) : ℚ) -
              c d1 * c (d - d1) * (d1 : ℚ) ^ 3 * ((d - d1 : ℕ) : ℚ) ^ 1 *
                ((n 2).choose (3 * d1 - 1 - 0) : ℚ))) =
          ∑ d1 ∈ Finset.Ico 1 d,
            c d1 * c (d - d1) *
              ((d1 : ℚ) ^ 2 * ((d - d1 : ℕ) : ℚ) ^ 2 *
                  (((3 * d - 4).choose (3 * d1 - 2) : ℕ) : ℚ) -
                (d1 : ℚ) ^ 3 * ((d - d1 : ℕ) : ℚ) *
                  (((3 * d - 4).choose (3 * d1 - 1) : ℕ) : ℚ)) := by
        refine Finset.sum_congr rfl fun d1 hd1 ↦ ?_
        rw [Finset.mem_Ico] at hd1
        rw [hn2_eq, show 3 * d1 - 1 - 1 = 3 * d1 - 2 by omega, tsub_zero]
        ring
      rw [hsum_eq]
      ring
    · rw [ite_eq_right (fun h ↦ hcond (hcond_eq.mp h)), ite_eq_right hcond, ite_eq_right hcond,
        sub_zero]

/-- Normalized uniqueness corollary of Kontsevich's theorem: for any sequence `c : ℕ → ℚ` with
`c 0 = 0` and `c 1 = 1`, `(planePoincareMetric, planeGWThirdDeriv c)` satisfies WDVV if and only if
`c d = (kontsevichCurveCount d : ℚ)` for every `d : ℕ`. -/
theorem satisfiesWDVV_planeGWThirdDeriv_iff_eq_kontsevichCurveCount {c : ℕ → ℚ}
    (hc0 : c 0 = 0) (hc1 : c 1 = 1) :
    SatisfiesTensorWDVV planePoincareMetric (planeGWThirdDeriv c) ↔
      ∀ d : ℕ, c d = (kontsevichCurveCount d : ℚ) := by
  rw [satisfiesWDVV_planeGWThirdDeriv_iff]
  constructor
  · intro hrec d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | m
      · simp [hc0]
      · simp [hc1]
      · rw [hrec (m + 2) (by omega), kontsevichCurveCount_of_two_le (by omega), Int.cast_sum]
        refine Finset.sum_congr rfl fun d1 hd1 ↦ ?_
        rw [Finset.mem_Ico] at hd1
        rw [ih d1 hd1.2, ih (m + 2 - d1) (by omega)]; push_cast; ring
  · intro heq d hd
    rw [heq d, kontsevichCurveCount_of_two_le hd, Int.cast_sum]
    refine Finset.sum_congr rfl fun d1 _ ↦ ?_
    rw [heq d1, heq (d - d1)]; push_cast; ring


/-- Positive WDVV witness on `planeGWThirdDeriv`: the normalized Kontsevich curve-count sequence
`d ↦ (kontsevichCurveCount d : ℚ)` satisfies the WDVV equations for `planePoincareMetric`. -/
theorem satisfiesTensorWDVV_planeGWThirdDeriv_kontsevich :
    SatisfiesTensorWDVV planePoincareMetric
      (planeGWThirdDeriv fun d ↦ (kontsevichCurveCount d : ℚ)) :=
  (satisfiesWDVV_planeGWThirdDeriv_iff_eq_kontsevichCurveCount
    (c := fun d ↦ (kontsevichCurveCount d : ℚ)) (by simp) (by simp)).mpr fun _ ↦ rfl

/-- Negative WDVV witness on `planeGWThirdDeriv`: truncating the normalized sequence to `c 1 = 1`
and `c d = 0` for `d ≠ 1` violates the WDVV equations (since `N₂ = 1 ≠ 0`). -/
theorem not_satisfiesTensorWDVV_planeGWThirdDeriv_truncOne :
    ¬ SatisfiesTensorWDVV planePoincareMetric
      (planeGWThirdDeriv fun d ↦ if d = 1 then (1 : ℚ) else 0) := by
  intro h
  have h2 := (satisfiesWDVV_planeGWThirdDeriv_iff_eq_kontsevichCurveCount
    (c := fun d ↦ if d = 1 then (1 : ℚ) else 0) (by simp) (by simp)).mp h 2
  norm_num [kontsevichCurveCount_two] at h2

end AlgebraicGeometry
