module

public import PaperLib.NumberTheory.GeometryOfNumbers.SellingSuperbase

/-!
# Barnes–Sloane Selling Polynomials and Sharp Algebraic Optimality of BCC

Algebraic theory of the Barnes–Sloane normalized second-moment functional in Selling parameters
$\rho = (\rho_{01}, \rho_{02}, \rho_{03}, \rho_{12}, \rho_{13}, \rho_{23}) \in [0, \infty)^6$,
built on `ZLattice.sellingDet` from `SellingSuperbase`: the linear sum $s_1(\rho)$, the degree-$4$
$K_4$-subgraph polynomial $S_4(\rho)$, the scale-invariant rational energy functional
$(s_1(\rho) D(\rho) + S_4(\rho)) / (12 D(\rho)^{4/3})$, exact evaluations at the body-centered
cubic (`BCC` / $D_3^*$) and simple cubic parameter vectors, and the sharp global lower bound
$19 / (64 \cdot 2^{1/3})$ with uniqueness of the constant-parameter (`BCC`) minimizers.

## Main declarations

- **Barnes–Sloane Selling polynomials and energy**: `ZLattice.barnesSloaneSum1`,
  `ZLattice.barnesSloaneSum1_def`, `ZLattice.barnesSloaneSum1_apply`,
  `ZLattice.barnesSloaneS4`, `ZLattice.barnesSloaneS4_def`,
  `ZLattice.barnesSloaneEnergy`, `ZLattice.barnesSloaneEnergy_def`,
  `ZLattice.barnesSloaneEnergy_smul`, `ZLattice.barnesSloaneEnergy_const`,
  `ZLattice.barnesSloaneEnergy_cubic`.
- **Sharp Barnes–Sloane algebraic optimality and uniqueness**:
  `ZLattice.le_barnesSloaneEnergy`, `ZLattice.barnesSloaneEnergy_eq_iff`.
-/

public section

namespace ZLattice

section Polynomials

/-- Linear sum $s_1(\rho) = \sum_{k=0}^5 \rho_k$ of six Selling parameters
$\rho = (\rho_{01}, \rho_{02}, \rho_{03}, \rho_{12}, \rho_{13}, \rho_{23})$. -/
def barnesSloaneSum1 (ρ : Fin 6 → ℝ) : ℝ :=
  ∑ k : Fin 6, ρ k

/-- Definitional unfolding of `ZLattice.barnesSloaneSum1`. -/
theorem barnesSloaneSum1_def (ρ : Fin 6 → ℝ) :
    barnesSloaneSum1 ρ = ∑ k : Fin 6, ρ k := (rfl)

/-- Explicit 6-term expansion of `ZLattice.barnesSloaneSum1`. -/
@[simp, grind =]
theorem barnesSloaneSum1_apply (ρ : Fin 6 → ℝ) :
    barnesSloaneSum1 ρ = ρ 0 + ρ 1 + ρ 2 + ρ 3 + ρ 4 + ρ 5 := by
  rw [barnesSloaneSum1_def, Fin.sum_univ_six]

/-- Degree-$4$ Barnes–Sloane polynomial $S_4(\rho)$, equal to the sum of all $15$ degree-$4$
monomials in $\rho$ plus the three $4$-cycle products
$\rho_0 \rho_5 (\rho_1 \rho_4 + \rho_2 \rho_3) + \rho_1 \rho_4 \rho_2 \rho_3$ (counting the $12$
triangle-plus-pendant $4$-edge subgraphs of $K_4$ with weight $1$ and the $3$ four-cycles of $K_4$
with weight $2$). -/
def barnesSloaneS4 (ρ : Fin 6 → ℝ) : ℝ :=
  (ρ 0 * ρ 1 * ρ 2 * ρ 3 + ρ 0 * ρ 1 * ρ 2 * ρ 4 + ρ 0 * ρ 1 * ρ 2 * ρ 5 +
   ρ 0 * ρ 1 * ρ 3 * ρ 4 + ρ 0 * ρ 1 * ρ 3 * ρ 5 + ρ 0 * ρ 1 * ρ 4 * ρ 5 +
   ρ 0 * ρ 2 * ρ 3 * ρ 4 + ρ 0 * ρ 2 * ρ 3 * ρ 5 + ρ 0 * ρ 2 * ρ 4 * ρ 5 +
   ρ 0 * ρ 3 * ρ 4 * ρ 5 + ρ 1 * ρ 2 * ρ 3 * ρ 4 + ρ 1 * ρ 2 * ρ 3 * ρ 5 +
   ρ 1 * ρ 2 * ρ 4 * ρ 5 + ρ 1 * ρ 3 * ρ 4 * ρ 5 + ρ 2 * ρ 3 * ρ 4 * ρ 5) +
  (ρ 0 * ρ 5 * (ρ 1 * ρ 4 + ρ 2 * ρ 3) + ρ 1 * ρ 4 * ρ 2 * ρ 3)

/-- Definitional unfolding of `ZLattice.barnesSloaneS4`. -/
theorem barnesSloaneS4_def (ρ : Fin 6 → ℝ) :
    barnesSloaneS4 ρ =
      (ρ 0 * ρ 1 * ρ 2 * ρ 3 + ρ 0 * ρ 1 * ρ 2 * ρ 4 + ρ 0 * ρ 1 * ρ 2 * ρ 5 +
       ρ 0 * ρ 1 * ρ 3 * ρ 4 + ρ 0 * ρ 1 * ρ 3 * ρ 5 + ρ 0 * ρ 1 * ρ 4 * ρ 5 +
       ρ 0 * ρ 2 * ρ 3 * ρ 4 + ρ 0 * ρ 2 * ρ 3 * ρ 5 + ρ 0 * ρ 2 * ρ 4 * ρ 5 +
       ρ 0 * ρ 3 * ρ 4 * ρ 5 + ρ 1 * ρ 2 * ρ 3 * ρ 4 + ρ 1 * ρ 2 * ρ 3 * ρ 5 +
       ρ 1 * ρ 2 * ρ 4 * ρ 5 + ρ 1 * ρ 3 * ρ 4 * ρ 5 + ρ 2 * ρ 3 * ρ 4 * ρ 5) +
      (ρ 0 * ρ 5 * (ρ 1 * ρ 4 + ρ 2 * ρ 3) + ρ 1 * ρ 4 * ρ 2 * ρ 3) := (rfl)

/-- Scale-invariant Barnes–Sloane normalized second-moment functional
$(s_1(\rho) D(\rho) + S_4(\rho)) / (12 D(\rho)^{4/3})$, where $D(\rho) = \mathrm{sellingDet}\,\rho$.
-/
noncomputable def barnesSloaneEnergy (ρ : Fin 6 → ℝ) : ℝ :=
  (barnesSloaneSum1 ρ * sellingDet ρ + barnesSloaneS4 ρ) /
    (12 * sellingDet ρ ^ (4 / 3 : ℝ))

/-- Definitional unfolding of `ZLattice.barnesSloaneEnergy`. -/
theorem barnesSloaneEnergy_def (ρ : Fin 6 → ℝ) :
    barnesSloaneEnergy ρ =
      (barnesSloaneSum1 ρ * sellingDet ρ + barnesSloaneS4 ρ) /
        (12 * sellingDet ρ ^ (4 / 3 : ℝ)) := (rfl)

/-- Scale invariance (degree-$0$ homogeneity) of `ZLattice.barnesSloaneEnergy` for `0 < c` and
`0 ≤ sellingDet ρ`. -/
theorem barnesSloaneEnergy_smul {c : ℝ} (hc : 0 < c) {ρ : Fin 6 → ℝ}
    (hD : 0 ≤ sellingDet ρ) :
    barnesSloaneEnergy (fun k ↦ c * ρ k) = barnesSloaneEnergy ρ := by
  have hs1 : barnesSloaneSum1 (fun k ↦ c * ρ k) = c * barnesSloaneSum1 ρ := by
    simp only [barnesSloaneSum1_apply]; ring
  have hdet : sellingDet (fun k ↦ c * ρ k) = c ^ 3 * sellingDet ρ := by
    simp only [sellingDet_eq_sum_trees]; ring
  have hs4 : barnesSloaneS4 (fun k ↦ c * ρ k) = c ^ 4 * barnesSloaneS4 ρ := by
    simp only [barnesSloaneS4_def]; ring
  have hc3 : (c ^ 3) ^ (4 / 3 : ℝ) = c ^ 4 := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le,
      show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [barnesSloaneEnergy_def, barnesSloaneEnergy_def, hs1, hdet, hs4,
    Real.mul_rpow (by positivity) hD, hc3]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc.ne'
  rw [show c * barnesSloaneSum1 ρ * (c ^ 3 * sellingDet ρ) + c ^ 4 * barnesSloaneS4 ρ =
      c ^ 4 * (barnesSloaneSum1 ρ * sellingDet ρ + barnesSloaneS4 ρ) by ring,
    show 12 * (c ^ 4 * sellingDet ρ ^ (4 / 3 : ℝ)) =
      c ^ 4 * (12 * sellingDet ρ ^ (4 / 3 : ℝ)) by ring,
    mul_div_mul_left _ _ hc4]

/-- Exact Barnes–Sloane energy of the body-centered cubic (`BCC` / $D_3^*$) Selling parameter
vector `fun _ ↦ c` (`0 < c`): `19 / (64 * 2 ^ (1 / 3))`. -/
theorem barnesSloaneEnergy_const {c : ℝ} (hc : 0 < c) :
    barnesSloaneEnergy (fun _ ↦ c) = 19 / (64 * (2 : ℝ) ^ (1 / 3 : ℝ)) := by
  have h1 : (fun _ : Fin 6 ↦ c) = fun k ↦ c * (fun _ : Fin 6 ↦ (1 : ℝ)) k := by
    ext k; simp
  have hD1 : sellingDet (fun _ ↦ (1 : ℝ)) = 16 := by
    rw [sellingDet_eq_sum_trees]; norm_num
  rw [h1, barnesSloaneEnergy_smul hc (by linarith), barnesSloaneEnergy_def, hD1]
  have hs1 : barnesSloaneSum1 (fun _ ↦ (1 : ℝ)) = 6 := by
    rw [barnesSloaneSum1_apply]; norm_num
  have hs4 : barnesSloaneS4 (fun _ ↦ (1 : ℝ)) = 18 := by
    rw [barnesSloaneS4_def]; norm_num
  have h16 : (16 : ℝ) ^ (4 / 3 : ℝ) = 32 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    have h2 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h2, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul zero_le_two,
      show ((4 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((5 : ℕ) : ℝ) + (1 / 3 : ℝ) by norm_num,
      Real.rpow_add zero_lt_two, Real.rpow_natCast]
    norm_num
  rw [hs1, hs4, h16]
  ring

/-- Exact Barnes–Sloane energy of the simple cubic Selling parameter vector `![c, c, c, 0, 0, 0]`
(`0 < c`): `1 / 4`. -/
theorem barnesSloaneEnergy_cubic {c : ℝ} (hc : 0 < c) :
    barnesSloaneEnergy ![c, c, c, 0, 0, 0] = 1 / 4 := by
  have hvec : (![c, c, c, 0, 0, 0] : Fin 6 → ℝ) =
      fun k ↦ c * (![1, 1, 1, 0, 0, 0] : Fin 6 → ℝ) k := by
    ext k; fin_cases k <;> simp
  have hD1 : sellingDet ![1, 1, 1, 0, 0, 0] = 1 := by
    rw [sellingDet_eq_sum_trees]; norm_num
  rw [hvec, barnesSloaneEnergy_smul hc (by linarith), barnesSloaneEnergy_def, hD1]
  have hs1 : barnesSloaneSum1 ![1, 1, 1, 0, 0, 0] = 3 := by
    rw [barnesSloaneSum1_apply]; norm_num
  have hs4 : barnesSloaneS4 ![1, 1, 1, 0, 0, 0] = 0 := by
    rw [barnesSloaneS4_def]; norm_num
  rw [hs1, hs4, Real.one_rpow]
  norm_num

end Polynomials

section AlgebraicOptimality

private noncomputable def bsDtilde (x y z r₁ r₂ r₃ : ℝ) : ℝ :=
  (3 - x) * (3 - y) * (3 - z) - (r₁ * (3 - x) + r₂ * (3 - y) + r₃ * (3 - z)) +
    (r₁ + r₂ + r₃ + r₁ * r₂ + r₂ * r₃ + r₃ * r₁) / 3

private def bsS (x y z r₁ r₂ r₃ : ℝ) : ℝ :=
  (x * y + y * z + z * x) ^ 2 -
    (r₁ * (3 - x) ^ 2 + r₂ * (3 - y) ^ 2 + r₃ * (3 - z) ^ 2 -
      (r₁ * r₂ + r₂ * r₃ + r₃ * r₁))

private noncomputable def bsP1 (x y z r₁ r₂ r₃ : ℝ) : ℝ :=
  4 * bsS x y z r₁ r₂ r₃ + 2 * bsDtilde x y z r₁ r₂ r₃ + 12 - (bsDtilde x y z r₁ r₂ r₃) ^ 2

private lemma bsP1_perm12 (x y z r₁ r₂ r₃ : ℝ) :
    bsP1 y x z r₂ r₁ r₃ = bsP1 x y z r₁ r₂ r₃ := by simp only [bsP1, bsS, bsDtilde]; ring

private lemma bsP1_perm23 (x y z r₁ r₂ r₃ : ℝ) :
    bsP1 x z y r₁ r₃ r₂ = bsP1 x y z r₁ r₂ r₃ := by simp only [bsP1, bsS, bsDtilde]; ring

private lemma bsP1_perm13 (x y z r₁ r₂ r₃ : ℝ) :
    bsP1 z y x r₃ r₂ r₁ = bsP1 x y z r₁ r₂ r₃ := by
  rw [← bsP1_perm12, ← bsP1_perm23, ← bsP1_perm12]

private lemma concave_quad_ge_convex_comb {a b c r M : ℝ} (hc : 0 ≤ c) (hr₀ : 0 ≤ r)
    (hrM : r ≤ M) :
    let lam := if M = 0 then 0 else r / M
    0 ≤ lam ∧ lam ≤ 1 ∧
      (1 - lam) * a + lam * (a + b * M - c * M ^ 2) ≤ a + b * r - c * r ^ 2 := by
  dsimp only; split_ifs with hM
  · subst hM
    have hr : r = 0 := le_antisymm hrM hr₀
    subst hr
    simp
  · have hM_pos : 0 < M := lt_of_le_of_ne (hr₀.trans hrM) (Ne.symm hM)
    refine ⟨div_nonneg hr₀ hM_pos.le, (div_le_one hM_pos).mpr hrM, ?_⟩
    have hid : a + b * r - c * r ^ 2 - ((1 - r / M) * a + (r / M) * (a + b * M - c * M ^ 2)) =
        c * r * (M - r) := by field_simp [hM]; ring
    linarith [mul_nonneg (mul_nonneg hc hr₀) (sub_nonneg.mpr hrM)]

private lemma bsP1_concave_r1 {x y z r₁ r₂ r₃ : ℝ} (hr₀ : 0 ≤ r₁) (hrx : r₁ ≤ x ^ 2) :
    let lam := if x ^ 2 = 0 then 0 else r₁ / x ^ 2
    0 ≤ lam ∧ lam ≤ 1 ∧
      (1 - lam) * bsP1 x y z 0 r₂ r₃ + lam * bsP1 x y z (x ^ 2) r₂ r₃ ≤ bsP1 x y z r₁ r₂ r₃ := by
  let dt₀ := (3 - x) * (3 - y) * (3 - z) - (r₂ * (3 - y) + r₃ * (3 - z)) +
    (r₂ + r₃ + r₂ * r₃) / 3
  let a₀ := 4 * ((x * y + y * z + z * x) ^ 2 - (r₂ * (3 - y) ^ 2 + r₃ * (3 - z) ^ 2 - r₂ * r₃)) +
    2 * dt₀ + 12 - dt₀ ^ 2
  let d₁ := (1 + r₂ + r₃) / 3 - (3 - x)
  let b₀ := 4 * (r₂ + r₃ - (3 - x) ^ 2) + 2 * d₁ - 2 * dt₀ * d₁
  have hpoly (t : ℝ) : bsP1 x y z t r₂ r₃ = a₀ + b₀ * t - d₁ ^ 2 * t ^ 2 := by
    simp only [bsP1, bsS, bsDtilde, a₀, b₀, d₁, dt₀]; ring
  rw [hpoly 0, hpoly (x ^ 2), hpoly r₁]
  simpa using concave_quad_ge_convex_comb (sq_nonneg d₁) hr₀ hrx

private lemma bs_poly_c0_ge {x : ℝ} (hx₀ : 0 ≤ x) (hx₃ : x ≤ 3) :
    3 / 16 ≤ 12 + 18 * x - 277 / 3 * x ^ 2 + 104 * x ^ 3 -
      451 / 9 * x ^ 4 + 34 / 3 * x ^ 5 - x ^ 6 := by
  rcases le_or_gt x 1 with hx₁ | hx₁
  · let u := 1 - x; have hu : 0 ≤ u := sub_nonneg.mpr hx₁
    have hnn : 0 ≤ 12 + 18 * x - 277 / 3 * x ^ 2 + 104 * x ^ 3 - 451 / 9 * x ^ 4 +
        34 / 3 * x ^ 5 - x ^ 6 - 3 / 16 := by
      rw [show 12 + 18 * x - 277 / 3 * x ^ 2 + 104 * x ^ 3 - 451 / 9 * x ^ 4 + 34 / 3 * x ^ 5 -
          x ^ 6 - 3 / 16 = 189 / 16 * u ^ 6 + 711 / 8 * x * u ^ 5 + 8393 / 48 * x ^ 2 * u ^ 4 +
          1811 / 12 * x ^ 3 * u ^ 3 + 9371 / 144 * x ^ 4 * u ^ 2 + 1055 / 72 * x ^ 5 * u +
          245 / 144 * x ^ 6 by simp only [u]; ring]
      positivity
    linarith
  · let s := x - 1; let u := 3 - x
    have hs : 0 ≤ s := sub_nonneg.mpr hx₁.le; have hu : 0 ≤ u := sub_nonneg.mpr hx₃
    have hnn : 0 ≤ 64 * (12 + 18 * x - 277 / 3 * x ^ 2 + 104 * x ^ 3 - 451 / 9 * x ^ 4 +
        34 / 3 * x ^ 5 - x ^ 6 - 3 / 16) := by
      rw [show 64 * (12 + 18 * x - 277 / 3 * x ^ 2 + 104 * x ^ 3 - 451 / 9 * x ^ 4 +
          34 / 3 * x ^ 5 - x ^ 6 - 3 / 16) = 245 / 144 * u ^ 6 + 95 / 72 * s * u ^ 5 +
          7259 / 144 * s ^ 2 * u ^ 4 + 2371 / 12 * s ^ 3 * u ^ 3 + 6857 / 48 * s ^ 4 * u ^ 2 +
          551 / 8 * s ^ 5 * u + 141 / 16 * s ^ 6 by simp only [s, u]; ring]
      positivity
    linarith

private lemma bsP1_corner_000_ordered {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hsum : x + y + z = 3) :
    0 ≤ bsP1 x y z 0 0 0 ∧ (bsP1 x y z 0 0 0 = 0 → x = 1 ∧ y = 1 ∧ z = 1) := by
  have hx₁ : x ≤ 1 := by linarith
  let p := y * z; have hp₀ : 0 ≤ p := mul_nonneg (hx.trans hxy) (hx.trans (hxy.trans hyz))
  have hp_max : p ≤ (3 - x) ^ 2 / 4 := by
    have : (3 - x) ^ 2 - 4 * p = (y - z) ^ 2 := by
      have : y + z = 3 - x := by linarith
      rw [← this]; simp only [p]; ring
    linarith [sq_nonneg (y - z)]
  let c₀ := 12 + 18 * x - 51 * x ^ 2 + 30 * x ^ 3 - 5 * x ^ 4
  let c₁ := 6 - 32 * x + 28 * x ^ 2 - 6 * x ^ 3
  let c₂ := 5 - 6 * x + x ^ 2; let M := (3 - x) ^ 2 / 4
  have hc : 0 ≤ c₂ := by
    rw [show c₂ = (1 - x) * (5 - x) by simp only [c₂]; ring]
    exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨hlam₀, hlam₁, hconc⟩ :=
    concave_quad_ge_convex_comb (a := c₀) (b := c₁) (c := c₂) (r := p) (M := M) hc hp₀ hp_max
  have hM_ne : M ≠ 0 := by
    have hM_pos : 0 < M := by
      have : 0 < 3 - x := by linarith
      simp only [M]; positivity
    exact hM_pos.ne'
  simp only [hM_ne, ↓reduceIte] at hlam₀ hlam₁ hconc
  rw [show c₀ + c₁ * p - c₂ * p ^ 2 = bsP1 x y z 0 0 0 by
    have hz : z = 3 - x - y := by linarith
    simp only [bsP1, bsS, bsDtilde, c₀, c₁, c₂, p, hz]; ring] at hconc
  let u := 1 - x; have hu : 0 ≤ u := sub_nonneg.mpr hx₁
  have hf₀ : 4 ≤ c₀ := by
    have hnn : 0 ≤ c₀ - 4 := by
      rw [show c₀ - 4 = 8 * u ^ 4 + 50 * x * u ^ 3 + 51 * x ^ 2 * u ^ 2 + 14 * x ^ 3 * u by
        simp only [c₀, u]; ring]
      positivity
    linarith
  let f_mid := c₀ + c₁ * M - c₂ * M ^ 2
  let q := 48 * x ^ 4 + 136 * x ^ 3 * u + 120 * x ^ 2 * u ^ 2 + 36 * x * u ^ 3 + 3 * u ^ 4
  have hf_mid_eq : 16 * f_mid = u ^ 2 * q := by simp only [f_mid, c₀, c₁, c₂, M, u, q]; ring
  have hq_pos : 0 < q := by
    rcases hx.eq_or_lt with rfl | hx_pos <;> [simp only [q, u, sub_zero]; simp only [q]] <;>
      positivity
  have hf_mid_nn : 0 ≤ f_mid := by
    linarith [show 0 ≤ 16 * f_mid from hf_mid_eq ▸ mul_nonneg (sq_nonneg u) hq_pos.le]
  let lam := p / M
  have h1 : (1 - lam) * 4 ≤ (1 - lam) * c₀ := mul_le_mul_of_nonneg_left hf₀ (by linarith)
  have h2 : 0 ≤ lam * f_mid := mul_nonneg hlam₀ hf_mid_nn
  refine ⟨by linarith, fun hzero ↦ ?_⟩
  have hlam_eq_1 : lam = 1 := by linarith
  have hf_mid_zero : f_mid = 0 := by
    have : (1 - lam) * c₀ + lam * f_mid ≤ 0 := by linarith
    rw [hlam_eq_1] at this; linarith
  have hx_eq_1 : x = 1 := by
    have hu0 : u = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (show u ^ 2 * q = 0 by linarith)).resolve_right hq_pos.ne')
    simp only [u] at hu0; linarith
  have hp_eq_1 : p = 1 := by
    have := (div_eq_one_iff_eq hM_ne).mp hlam_eq_1
    simp only [M, hx_eq_1] at this; norm_num at this; exact this
  have hy_eq_z : y = z := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [show (y - z) ^ 2 = (y + z) ^ 2 - 4 * p by simp only [p]; ring,
      show y + z = 2 by linarith, hp_eq_1]; norm_num))
  exact ⟨hx_eq_1, by linarith, by linarith⟩

private lemma bsP1_corner_000 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 3) :
    0 ≤ bsP1 x y z 0 0 0 ∧ (bsP1 x y z 0 0 0 = 0 → x = 1 ∧ y = 1 ∧ z = 1) := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact bsP1_corner_000_ordered hx hxy hyz hsum
    · rcases le_total x z with hxz | hzx
      · obtain ⟨hnn, heq⟩ := bsP1_corner_000_ordered hx hxz hzy (by linarith)
        rw [bsP1_perm23] at hnn heq
        exact ⟨hnn, fun h0 ↦ ⟨(heq h0).1, (heq h0).2.2, (heq h0).2.1⟩⟩
      · obtain ⟨hnn, heq⟩ := bsP1_corner_000_ordered hz hzx hxy (by linarith)
        rw [show bsP1 z x y 0 0 0 = bsP1 x y z 0 0 0 by rw [bsP1_perm12, bsP1_perm23]] at hnn heq
        exact ⟨hnn, fun h0 ↦ ⟨(heq h0).2.1, (heq h0).2.2, (heq h0).1⟩⟩
  · rcases le_total x z with hxz | hzx
    · obtain ⟨hnn, heq⟩ := bsP1_corner_000_ordered hy hyx hxz (by linarith)
      rw [bsP1_perm12] at hnn heq
      exact ⟨hnn, fun h0 ↦ ⟨(heq h0).2.1, (heq h0).1, (heq h0).2.2⟩⟩
    · rcases le_total y z with hyz | hzy
      · obtain ⟨hnn, heq⟩ := bsP1_corner_000_ordered hy hyz hzx (by linarith)
        rw [show bsP1 y z x 0 0 0 = bsP1 x y z 0 0 0 by rw [bsP1_perm23, bsP1_perm12]] at hnn heq
        exact ⟨hnn, fun h0 ↦ ⟨(heq h0).2.2, (heq h0).1, (heq h0).2.1⟩⟩
      · obtain ⟨hnn, heq⟩ := bsP1_corner_000_ordered hz hzy hyx (by linarith)
        rw [bsP1_perm13] at hnn heq
        exact ⟨hnn, fun h0 ↦ ⟨(heq h0).2.2, (heq h0).2.1, (heq h0).1⟩⟩

private lemma bsP1_corner_100 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 3) : 3 / 16 ≤ bsP1 x y z (x ^ 2) 0 0 := by
  have hx₃ : x ≤ 3 := by linarith
  let p := y * z; have hp₀ : 0 ≤ p := mul_nonneg hy hz
  have hp_max : p ≤ (3 - x) ^ 2 / 4 := by
    have : (3 - x) ^ 2 - 4 * p = (y - z) ^ 2 := by
      have : y + z = 3 - x := by linarith
      rw [← this]; simp only [p]; ring
    linarith [sq_nonneg (y - z)]
  let c₀ := 12 + 18 * x - 277 / 3 * x ^ 2 + 104 * x ^ 3 -
    451 / 9 * x ^ 4 + 34 / 3 * x ^ 5 - x ^ 6
  let c₁ := 6 - 32 * x + 44 * x ^ 2 - 52 / 3 * x ^ 3 + 2 * x ^ 4
  let c₂ := 5 - 6 * x + x ^ 2
  rw [show bsP1 x y z (x ^ 2) 0 0 = c₀ + c₁ * p - c₂ * p ^ 2 by
    have hzeq : z = 3 - x - y := by linarith
    simp only [bsP1, bsS, bsDtilde, c₀, c₁, c₂, p, hzeq]; ring]
  have hc₀_ge : 3 / 16 ≤ c₀ := bs_poly_c0_ge hx hx₃
  rcases le_or_gt x 1 with hx₁ | hx₁
  · have hc₂_nn : 0 ≤ c₂ := by
      rw [show c₂ = (1 - x) * (5 - x) by simp only [c₂]; ring]
      exact mul_nonneg (by linarith) (by linarith)
    let M := (3 - x) ^ 2 / 4
    obtain ⟨hlam₀, hlam₁, hconc⟩ :=
      concave_quad_ge_convex_comb (a := c₀) (b := c₁) (c := c₂) (r := p) (M := M) hc₂_nn hp₀ hp_max
    have h_if : M ≠ 0 := by
      have hM_pos : 0 < M := by
        have : 0 < 3 - x := by linarith
        simp only [M]; positivity
      exact hM_pos.ne'
    simp only [h_if, ↓reduceIte] at hlam₀ hlam₁ hconc
    let u := 1 - x; have hu : 0 ≤ u := sub_nonneg.mpr hx₁
    have hf_mid_ge : 3 / 16 ≤ c₀ + c₁ * M - c₂ * M ^ 2 := by
      have hnn : 0 ≤ c₀ + c₁ * M - c₂ * M ^ 2 - 3 / 16 := by
        rw [show c₀ + c₁ * M - c₂ * M ^ 2 - 3 / 16 =
            9 / 8 * x * u ^ 6 + 23 / 48 * x ^ 2 * u ^ 5 +
            349 / 48 * x ^ 3 * u ^ 4 + 4319 / 144 * x ^ 4 * u ^ 3 +
            1891 / 48 * x ^ 5 * u ^ 2 + 347 / 16 * x ^ 6 * u + 629 / 144 * x ^ 7 by
          simp only [c₀, c₁, c₂, M, u]; ring]
        positivity
      linarith
    linarith [mul_le_mul_of_nonneg_left hc₀_ge (by linarith : 0 ≤ 1 - p / M),
      mul_le_mul_of_nonneg_left hf_mid_ge hlam₀]
  · have hc₁_nn : 0 ≤ c₁ := by
      let s := x - 1; let u := 3 - x
      have hs : 0 ≤ s := sub_nonneg.mpr hx₁.le; have hu : 0 ≤ u := sub_nonneg.mpr hx₃
      have hnn : 0 ≤ 16 * c₁ := by
        rw [show 16 * c₁ = 8 / 3 * u ^ 4 + 104 / 3 * s * u ^ 3 + 104 * s ^ 2 * u ^ 2 +
            40 * s ^ 3 * u by simp only [c₁, s, u]; ring]
        positivity
      linarith
    have hneg_c₂ : 0 ≤ -c₂ := by
      rw [show -c₂ = (x - 1) * (5 - x) by simp only [c₂]; ring]
      exact mul_nonneg (by linarith) (by linarith)
    linarith [mul_nonneg hc₁_nn hp₀, mul_nonneg hneg_c₂ (sq_nonneg p)]

private lemma bsP1_corner_011 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 3) : 3 / 16 ≤ bsP1 x y z 0 (y ^ 2) (z ^ 2) := by
  let a := y + z; let p := y * z
  have ha₀ : 0 ≤ a := add_nonneg hy hz; have ha₃ : a ≤ 3 := by simp only [a]; linarith
  have hp₀ : 0 ≤ p := mul_nonneg hy hz
  have hp_max : p ≤ a ^ 2 / 4 := by
    have : a ^ 2 - 4 * p = (y - z) ^ 2 := by simp only [a, p]; ring
    linarith [sq_nonneg (y - z)]
  let dt₀ := (3 * a ^ 3 - 17 * a ^ 2 + 27 * a) / 3
  let dt := bsDtilde x y z 0 (y ^ 2) (z ^ 2)
  have hxeq : x = 3 - (y + z) := by linarith
  have hs_eq : bsS x y z 0 (y ^ 2) (z ^ 2) = 2 * (3 - a) ^ 2 * p := by
    simp only [bsS, a, p, hxeq]; ring
  have hdt_eq : dt = dt₀ + (16 - 6 * a + p) / 3 * p := by
    simp only [dt, bsDtilde, dt₀, a, p, hxeq]; ring
  have hs_nn : 0 ≤ bsS x y z 0 (y ^ 2) (z ^ 2) := by rw [hs_eq]; positivity
  have hP1_def : bsP1 x y z 0 (y ^ 2) (z ^ 2) =
      4 * bsS x y z 0 (y ^ 2) (z ^ 2) + 2 * dt + 12 - dt ^ 2 := rfl
  rcases lt_or_ge a (1 / 2) with ha_half | ha_half
  · have hp_small : p ≤ 1 / 16 := by
      linarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 - a) (by linarith : 0 ≤ 1 / 2 + a),
        show 1 / 4 - a ^ 2 = (1 / 2 - a) * (1 / 2 + a) by ring]
    have hdt_nn : 0 ≤ dt := by
      rw [hdt_eq]
      have hdt₀_nn : 0 ≤ dt₀ := by
        rw [show dt₀ = a * (3 * (a - 17 / 6) ^ 2 + 35 / 12) / 3 by simp only [dt₀]; ring]
        positivity
      exact add_nonneg hdt₀_nn (mul_nonneg (by linarith) hp₀)
    have hdt_ub : dt ≤ 4 := by
      let u := 1 / 2 - a; have hu : 0 ≤ u := by simp only [u]; linarith
      have hnn : 0 ≤ 21 / 2 - (3 * a ^ 3 - 17 * a ^ 2 + 27 * a) := by
        rw [show 21 / 2 - (3 * a ^ 3 - 17 * a ^ 2 + 27 * a) =
            7 / 8 + 49 / 4 * u + 25 / 2 * u ^ 2 + 3 * u ^ 3 by simp only [u]; ring]
        positivity
      have hwp : (16 - 6 * a + p) / 3 * p ≤ 1 / 2 := by
        linarith [mul_le_mul_of_nonneg_right (show (16 - 6 * a + p) / 3 ≤ 6 by linarith) hp₀]
      rw [hdt_eq]; simp only [dt₀]; linarith
    rw [hP1_def]; linarith [mul_nonneg (by linarith : 0 ≤ 4 - dt) (by linarith : 0 ≤ dt + 2),
      show 2 * dt + 12 - dt ^ 2 - 4 = (4 - dt) * (dt + 2) by ring]
  · rcases le_or_gt a (5 / 2) with ha25 | ha25
    · let w_max := (16 - 6 * a + a ^ 2 / 4) / 3
      have hdt₀_ge2 : 2 ≤ dt₀ := by
        let s := a - 1 / 2; let u := 5 / 2 - a
        have hs : 0 ≤ s := sub_nonneg.mpr ha_half; have hu : 0 ≤ u := sub_nonneg.mpr ha25
        have hnn : 0 ≤ 8 * (3 * dt₀ - 6) := by
          rw [show 8 * (3 * dt₀ - 6) = 29 / 8 * u ^ 3 + 283 / 8 * s * u ^ 2 +
              79 / 8 * s ^ 2 * u + 17 / 8 * s ^ 3 by simp only [dt₀, s, u]; ring]
          positivity
        linarith
      let dt_lin := dt₀ + w_max * p
      have hdt_ge2 : 2 ≤ dt := by
        rw [hdt_eq]
        linarith [mul_nonneg (by linarith : 0 ≤ (16 - 6 * a + p) / 3) hp₀]
      have hdt_le_lin : dt ≤ dt_lin := by
        rw [hdt_eq]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (by simp only [w_max]; linarith) hp₀) dt₀
      let A₀ := 2 * dt₀ + 12 - dt₀ ^ 2
      let B₀ := 8 * (3 - a) ^ 2 + 2 * w_max - 2 * dt₀ * w_max; let M := a ^ 2 / 4
      have hP1_ge_lin : A₀ + B₀ * p - w_max ^ 2 * p ^ 2 ≤ bsP1 x y z 0 (y ^ 2) (z ^ 2) := by
        rw [show A₀ + B₀ * p - w_max ^ 2 * p ^ 2 =
            8 * (3 - a) ^ 2 * p + 2 * dt_lin + 12 - dt_lin ^ 2 by
          simp only [A₀, B₀, dt_lin]; ring, hP1_def, hs_eq]
        linarith [mul_nonneg (sub_nonneg.mpr hdt_le_lin) (by linarith : 0 ≤ dt + dt_lin - 2),
          show (2 * dt + 12 - dt ^ 2) - (2 * dt_lin + 12 - dt_lin ^ 2) =
            (dt_lin - dt) * (dt + dt_lin - 2) by ring]
      obtain ⟨hlam₀, hlam₁, hconc⟩ :=
        concave_quad_ge_convex_comb (a := A₀) (b := B₀) (c := w_max ^ 2) (r := p) (M := M)
          (sq_nonneg w_max) hp₀ hp_max
      have h_if : M ≠ 0 := by
        have hM_pos : 0 < M := by
          have : 0 < a := by linarith
          simp only [M]; positivity
        exact hM_pos.ne'
      simp only [h_if, ↓reduceIte] at hlam₀ hlam₁ hconc
      have hf₀ : 3 / 16 ≤ A₀ := by
        rw [show A₀ = 12 + 18 * a - 277 / 3 * a ^ 2 + 104 * a ^ 3 - 451 / 9 * a ^ 4 +
          34 / 3 * a ^ 5 - a ^ 6 by simp only [A₀, dt₀]; ring]
        exact bs_poly_c0_ge ha₀ ha₃
      let f_mid := A₀ + B₀ * M - w_max ^ 2 * M ^ 2
      have hf_mid_ge : 3 / 16 ≤ f_mid := by
        have hpoly : f_mid - 3 / 16 = 12 + 18 * a - 215 / 3 * a ^ 2 + 67 * a ^ 3 -
            1853 / 72 * a ^ 4 + 95 / 24 * a ^ 5 - 5 / 72 * a ^ 6 - 1 / 48 * a ^ 7 -
            1 / 2304 * a ^ 8 - 3 / 16 := by simp only [f_mid, A₀, B₀, M, dt₀, w_max]; ring
        have hnn : 0 ≤ f_mid - 3 / 16 := by
          rw [hpoly]; rcases le_or_gt a (3 / 2) with ha15 | ha15
          · let s := a - 1 / 2; let u := 3 / 2 - a
            have hs : 0 ≤ s := sub_nonneg.mpr ha_half; have hu : 0 ≤ u := sub_nonneg.mpr ha15
            rw [show 12 + 18 * a - 215 / 3 * a ^ 2 + 67 * a ^ 3 - 1853 / 72 * a ^ 4 +
                95 / 24 * a ^ 5 - 5 / 72 * a ^ 6 - 1 / 48 * a ^ 7 - 1 / 2304 * a ^ 8 - 3 / 16 =
                641255 / 65536 * u ^ 8 + 1553575 / 24576 * s * u ^ 7 +
                24128273 / 147456 * s ^ 2 * u ^ 6 + 16766875 / 73728 * s ^ 3 * u ^ 5 +
                57219757 / 294912 * s ^ 4 * u ^ 4 + 2791873 / 24576 * s ^ 5 * u ^ 3 +
                2445931 / 49152 * s ^ 6 * u ^ 2 + 125077 / 8192 * s ^ 7 * u +
                150663 / 65536 * s ^ 8 by simp only [s, u]; ring]
            positivity
          · let s := a - 3 / 2; let u := 5 / 2 - a
            have hs : 0 ≤ s := sub_nonneg.mpr ha15.le; have hu : 0 ≤ u := sub_nonneg.mpr ha25
            rw [show 12 + 18 * a - 215 / 3 * a ^ 2 + 67 * a ^ 3 - 1853 / 72 * a ^ 4 +
                95 / 24 * a ^ 5 - 5 / 72 * a ^ 6 - 1 / 48 * a ^ 7 - 1 / 2304 * a ^ 8 - 3 / 16 =
                150663 / 65536 * u ^ 8 + 176249 / 8192 * s * u ^ 7 +
                4595155 / 49152 * s ^ 2 * u ^ 6 + 5675693 / 24576 * s ^ 3 * u ^ 5 +
                101295517 / 294912 * s ^ 4 * u ^ 4 + 23019847 / 73728 * s ^ 5 * u ^ 3 +
                25075961 / 147456 * s ^ 6 * u ^ 2 + 1261099 / 24576 * s ^ 7 * u +
                437639 / 65536 * s ^ 8 by simp only [s, u]; ring]
            positivity
        linarith
      linarith [mul_le_mul_of_nonneg_left hf₀ (by linarith : 0 ≤ 1 - p / M),
        mul_le_mul_of_nonneg_left hf_mid_ge hlam₀]
    · have hdt_nn : 0 ≤ dt := by
        have h1 : -2 * p ≤ (16 - 6 * a) * p := mul_le_mul_of_nonneg_right (by linarith) hp₀
        have h2 : 0 ≤ 3 * a ^ 3 - 17 * a ^ 2 + 27 * a - 2 * (a ^ 2 / 4) := by
          rw [show 3 * a ^ 3 - 17 * a ^ 2 + 27 * a - 2 * (a ^ 2 / 4) =
              a * (3 * (a - 35 / 12) ^ 2 + 71 / 48) by ring]
          positivity
        have h3dt : 3 * dt = 3 * a ^ 3 - 17 * a ^ 2 + 27 * a + (16 - 6 * a) * p + p ^ 2 := by
          rw [hdt_eq]; simp only [dt₀]; ring
        linarith [sq_nonneg p]
      have hdt_ub : dt ≤ 17 / 4 := by
        let s := a - 5 / 2; let u := 3 - a
        have hs : 0 ≤ s := sub_nonneg.mpr ha25.le; have hu : 0 ≤ u := sub_nonneg.mpr ha₃
        have hconv : (16 - 6 * a + p) * p ≤ max 0 ((16 - 6 * a + a ^ 2 / 4) * (a ^ 2 / 4)) := by
          rcases le_or_gt (16 - 6 * a + a ^ 2 / 4) 0 with hneg | hpos
          · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp₀)
          · rcases le_or_gt (16 - 6 * a + p) 0 with hw_le0 | hw_gt0
            · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg hw_le0 hp₀)
            · exact le_max_of_le_right (mul_le_mul (by linarith) hp_max hp₀ hpos.le)
        have h3dt : 3 * dt = 3 * dt₀ + (16 - 6 * a + p) * p := by rw [hdt_eq]; ring
        rcases le_max_iff.mp hconv with hle0 | hlep
        · have hnn : 0 ≤ (1 / 8) * (51 / 4 - 3 * dt₀) := by
            rw [show (1 / 8) * (51 / 4 - 3 * dt₀) = 37 / 8 * u ^ 3 + 59 / 4 * s * u ^ 2 +
                57 / 4 * s ^ 2 * u + 15 / 4 * s ^ 3 by simp only [dt₀, s, u]; ring]
            positivity
          linarith
        · have hnn : 0 ≤ (1 / 16) * (51 / 4 -
              (3 * dt₀ + (16 - 6 * a + a ^ 2 / 4) * (a ^ 2 / 4))) := by
            rw [show (1 / 16) * (51 / 4 - (3 * dt₀ + (16 - 6 * a + a ^ 2 / 4) * (a ^ 2 / 4))) =
                159 / 256 * u ^ 4 + 175 / 32 * s * u ^ 3 + 401 / 32 * s ^ 2 * u ^ 2 +
                87 / 8 * s ^ 3 * u + 51 / 16 * s ^ 4 by simp only [dt₀, s, u]; ring]
            positivity
          linarith
      rw [hP1_def]
      linarith [mul_nonneg (by linarith : 0 ≤ 17 / 4 - dt) (by linarith : 0 ≤ dt + 9 / 4),
        show 2 * dt + 12 - dt ^ 2 - 39 / 16 = (17 / 4 - dt) * (dt + 9 / 4) by ring]

private lemma bsP1_corner_111 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 3) : 3 / 16 ≤ bsP1 x y z (x ^ 2) (y ^ 2) (z ^ 2) := by
  have hzeq : z = 3 - x - y := by linarith
  have hs_zero : bsS x y z (x ^ 2) (y ^ 2) (z ^ 2) = 0 := by simp only [bsS, hzeq]; ring
  let q := x * y + y * z + z * x
  have hq₀ : 0 ≤ q := by simp only [q]; positivity
  have hq₃ : q ≤ 3 := by
    have : 2 * ((x + y + z) ^ 2 - 3 * q) = (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by
      simp only [q]; ring
    rw [hsum] at this; linarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  let dt := bsDtilde x y z (x ^ 2) (y ^ 2) (z ^ 2)
  have hdt_eq : dt = 3 - 2 / 3 * q + 1 / 3 * q ^ 2 := by simp only [dt, bsDtilde, q, hzeq]; ring
  have hdt_ge : 8 / 3 ≤ dt := by
    rw [hdt_eq]; linarith [sq_nonneg (q - 1),
      show 3 - 2 / 3 * q + 1 / 3 * q ^ 2 - 8 / 3 = (q - 1) ^ 2 / 3 by ring]
  have hdt_le : dt ≤ 4 := by
    rw [hdt_eq]; linarith [mul_nonneg (sub_nonneg.mpr hq₃) (by linarith : 0 ≤ q + 1),
      show 4 - (3 - 2 / 3 * q + 1 / 3 * q ^ 2) = (3 - q) * (q + 1) / 3 by ring]
  change 3 / 16 ≤ 4 * bsS x y z (x ^ 2) (y ^ 2) (z ^ 2) + 2 * dt + 12 - dt ^ 2
  rw [hs_zero]; linarith [mul_nonneg (by linarith : 0 ≤ 4 - dt) (by linarith : 0 ≤ dt + 2),
    show 2 * dt + 12 - dt ^ 2 - 4 = (4 - dt) * (dt + 2) by ring]

private lemma bsP1_box_nonneg {x y z r₁ r₂ r₃ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsum : x + y + z = 3) (hr₁₀ : 0 ≤ r₁) (hr₁x : r₁ ≤ x ^ 2)
    (hr₂₀ : 0 ≤ r₂) (hr₂y : r₂ ≤ y ^ 2) (hr₃₀ : 0 ≤ r₃) (hr₃z : r₃ ≤ z ^ 2) :
    0 ≤ bsP1 x y z r₁ r₂ r₃ ∧
      (bsP1 x y z r₁ r₂ r₃ = 0 →
        x = 1 ∧ y = 1 ∧ z = 1 ∧ r₁ = 0 ∧ r₂ = 0 ∧ r₃ = 0) := by
  obtain ⟨hc000_nn, hc000_eq⟩ := bsP1_corner_000 hx hy hz hsum
  have hc100 : 3 / 16 ≤ bsP1 x y z (x ^ 2) 0 0 := bsP1_corner_100 hx hy hz hsum
  have hc010 : 3 / 16 ≤ bsP1 x y z 0 (y ^ 2) 0 := by
    rw [← bsP1_perm12]; exact bsP1_corner_100 hy hx hz (by linarith)
  have hc001 : 3 / 16 ≤ bsP1 x y z 0 0 (z ^ 2) := by
    rw [← bsP1_perm13]; exact bsP1_corner_100 hz hy hx (by linarith)
  have hc011 : 3 / 16 ≤ bsP1 x y z 0 (y ^ 2) (z ^ 2) := bsP1_corner_011 hx hy hz hsum
  have hc101 : 3 / 16 ≤ bsP1 x y z (x ^ 2) 0 (z ^ 2) := by
    rw [← bsP1_perm12]; exact bsP1_corner_011 hy hx hz (by linarith)
  have hc110 : 3 / 16 ≤ bsP1 x y z (x ^ 2) (y ^ 2) 0 := by
    rw [← bsP1_perm13]; exact bsP1_corner_011 hz hy hx (by linarith)
  have hc111 : 3 / 16 ≤ bsP1 x y z (x ^ 2) (y ^ 2) (z ^ 2) := bsP1_corner_111 hx hy hz hsum
  let l₁ := if x ^ 2 = 0 then 0 else r₁ / x ^ 2
  let l₂ := if y ^ 2 = 0 then 0 else r₂ / y ^ 2
  let l₃ := if z ^ 2 = 0 then 0 else r₃ / z ^ 2
  have h3 (a b : ℝ) : (1 - l₃) * bsP1 x y z a b 0 + l₃ * bsP1 x y z a b (z ^ 2) ≤
      bsP1 x y z a b r₃ := by
    obtain ⟨-, -, h⟩ := bsP1_concave_r1 (x := z) (y := y) (z := x) (r₁ := r₃)
      (r₂ := b) (r₃ := a) hr₃₀ hr₃z
    rwa [bsP1_perm13 x y z a b 0, bsP1_perm13 x y z a b (z ^ 2), bsP1_perm13 x y z a b r₃] at h
  have h2 (a : ℝ) : (1 - l₂) * bsP1 x y z a 0 r₃ + l₂ * bsP1 x y z a (y ^ 2) r₃ ≤
      bsP1 x y z a r₂ r₃ := by
    obtain ⟨-, -, h⟩ := bsP1_concave_r1 (x := y) (y := x) (z := z) (r₁ := r₂)
      (r₂ := a) (r₃ := r₃) hr₂₀ hr₂y
    rwa [bsP1_perm12 x y z a 0 r₃, bsP1_perm12 x y z a (y ^ 2) r₃, bsP1_perm12 x y z a r₂ r₃] at h
  obtain ⟨l₁₀, l₁₁, h1⟩ := bsP1_concave_r1 (x := x) (y := y) (z := z) (r₁ := r₁)
    (r₂ := r₂) (r₃ := r₃) hr₁₀ hr₁x
  obtain ⟨l₂₀, l₂₁, -⟩ := bsP1_concave_r1 (x := y) (y := x) (z := z) (r₁ := r₂)
    (r₂ := 0) (r₃ := 0) hr₂₀ hr₂y
  obtain ⟨l₃₀, l₃₁, -⟩ := bsP1_concave_r1 (x := z) (y := y) (z := x) (r₁ := r₃)
    (r₂ := 0) (r₃ := 0) hr₃₀ hr₃z
  change 0 ≤ l₁ at l₁₀; change l₁ ≤ 1 at l₁₁
  change 0 ≤ l₂ at l₂₀; change l₂ ≤ 1 at l₂₁
  change 0 ≤ l₃ at l₃₀; change l₃ ≤ 1 at l₃₁
  have hb_10 : 3 / 16 ≤ bsP1 x y z (x ^ 2) 0 r₃ := by
    linarith [h3 (x ^ 2) 0, mul_le_mul_of_nonneg_left hc100 (sub_nonneg.mpr l₃₁),
      mul_le_mul_of_nonneg_left hc101 l₃₀]
  have hb_01 : 3 / 16 ≤ bsP1 x y z 0 (y ^ 2) r₃ := by
    linarith [h3 0 (y ^ 2), mul_le_mul_of_nonneg_left hc010 (sub_nonneg.mpr l₃₁),
      mul_le_mul_of_nonneg_left hc011 l₃₀]
  have hb_11 : 3 / 16 ≤ bsP1 x y z (x ^ 2) (y ^ 2) r₃ := by
    linarith [h3 (x ^ 2) (y ^ 2), mul_le_mul_of_nonneg_left hc110 (sub_nonneg.mpr l₃₁),
      mul_le_mul_of_nonneg_left hc111 l₃₀]
  have hb_00 : (1 - l₃) * bsP1 x y z 0 0 0 + l₃ * (3 / 16) ≤ bsP1 x y z 0 0 r₃ := by
    linarith [h3 0 0, mul_le_mul_of_nonneg_left hc001 l₃₀]
  have ha_1 : 3 / 16 ≤ bsP1 x y z (x ^ 2) r₂ r₃ := by
    linarith [h2 (x ^ 2), mul_le_mul_of_nonneg_left hb_10 (sub_nonneg.mpr l₂₁),
      mul_le_mul_of_nonneg_left hb_11 l₂₀]
  have ha_0 : (1 - l₂) * ((1 - l₃) * bsP1 x y z 0 0 0 + l₃ * (3 / 16)) + l₂ * (3 / 16) ≤
      bsP1 x y z 0 r₂ r₃ := by
    linarith [h2 0, mul_le_mul_of_nonneg_left hb_00 (sub_nonneg.mpr l₂₁),
      mul_le_mul_of_nonneg_left hb_01 l₂₀]
  let w₀ := (1 - l₁) * (1 - l₂) * (1 - l₃)
  have hw₀_nn : 0 ≤ w₀ := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h23_nn : 0 ≤ (1 - l₂) * (1 - l₃) := mul_nonneg (by linarith) (by linarith)
  have h23_le1 : (1 - l₂) * (1 - l₃) ≤ 1 := by
    linarith [mul_nonneg l₂₀ (sub_nonneg.mpr l₃₁),
      show 1 - (1 - l₂) * (1 - l₃) = l₂ * (1 - l₃) + l₃ by ring]
  have hw₀_le1 : w₀ ≤ 1 := by
    linarith [mul_nonneg l₁₀ h23_nn,
      show 1 - w₀ = l₁ * ((1 - l₂) * (1 - l₃)) + (1 - (1 - l₂) * (1 - l₃)) by
        simp only [w₀]; ring]
  have hmain : w₀ * bsP1 x y z 0 0 0 + (1 - w₀) * (3 / 16) ≤ bsP1 x y z r₁ r₂ r₃ := by
    have : (1 - l₁) * ((1 - l₂) * ((1 - l₃) * bsP1 x y z 0 0 0 + l₃ * (3 / 16)) +
        l₂ * (3 / 16)) + l₁ * (3 / 16) =
        w₀ * bsP1 x y z 0 0 0 + (1 - w₀) * (3 / 16) := by simp only [w₀]; ring
    linarith [mul_le_mul_of_nonneg_left ha_0 (sub_nonneg.mpr l₁₁),
      mul_le_mul_of_nonneg_left ha_1 l₁₀]
  refine ⟨by linarith [mul_nonneg hw₀_nn hc000_nn], fun hzero ↦ ?_⟩
  have hw₀_eq_1 : w₀ = 1 := by linarith [mul_nonneg hw₀_nn hc000_nn]
  obtain ⟨hx1, hy1, hz1⟩ := hc000_eq (by rw [hw₀_eq_1] at hmain; linarith)
  have h23_eq1 : (1 - l₂) * (1 - l₃) = 1 := by
    have : l₁ * ((1 - l₂) * (1 - l₃)) + (1 - (1 - l₂) * (1 - l₃)) = 0 := by
      simp only [w₀] at hw₀_eq_1; linarith
    linarith [mul_nonneg l₁₀ h23_nn]
  have hl₁0 : l₁ = 0 := by
    simp only [w₀, mul_assoc, h23_eq1, mul_one] at hw₀_eq_1
    linarith
  have hl₃0 : l₃ = 0 := by
    have : l₂ * (1 - l₃) + l₃ = 0 := by linarith
    linarith [mul_nonneg l₂₀ (sub_nonneg.mpr l₃₁)]
  have hl₂0 : l₂ = 0 := by rw [hl₃0] at h23_eq1; linarith
  exact ⟨hx1, hy1, hz1,
    by simp only [l₁, hx1, one_pow, one_ne_zero, ↓reduceIte, div_one] at hl₁0; exact hl₁0,
    by simp only [l₂, hy1, one_pow, one_ne_zero, ↓reduceIte, div_one] at hl₂0; exact hl₂0,
    by simp only [l₃, hz1, one_pow, one_ne_zero, ↓reduceIte, div_one] at hl₃0; exact hl₃0⟩

private lemma two_mul_prod_le_third_r_sum {t₁ t₂ t₃ : ℝ} :
    2 * t₁ * t₂ * t₃ ≤
      (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₁ ^ 2 * t₂ ^ 2 + t₂ ^ 2 * t₃ ^ 2 + t₃ ^ 2 * t₁ ^ 2) / 3 := by
  let r₁ := t₁ ^ 2; let r₂ := t₂ ^ 2; let r₃ := t₃ ^ 2
  let R₁ := r₁ + r₂ + r₃; let Q₂ := r₁ * r₂ + r₂ * r₃ + r₃ * r₁
  have hr₁ : 0 ≤ r₁ := sq_nonneg t₁; have hr₂ : 0 ≤ r₂ := sq_nonneg t₂
  have hr₃ : 0 ≤ r₃ := sq_nonneg t₃
  have hschur : 9 * (r₁ * r₂ * r₃) ≤ R₁ * Q₂ := by
    have hnn : 0 ≤ R₁ * Q₂ - 9 * (r₁ * r₂ * r₃) := by
      rw [show R₁ * Q₂ - 9 * (r₁ * r₂ * r₃) =
          r₁ * (r₂ - r₃) ^ 2 + r₂ * (r₃ - r₁) ^ 2 + r₃ * (r₁ - r₂) ^ 2 by
        simp only [R₁, Q₂]; ring]
      positivity
    linarith
  have hsq : (6 * t₁ * t₂ * t₃) ^ 2 ≤ (R₁ + Q₂) ^ 2 := by
    have h1 : (6 * t₁ * t₂ * t₃) ^ 2 = 36 * (r₁ * r₂ * r₃) := by simp only [r₁, r₂, r₃]; ring
    linarith [sq_nonneg (R₁ - Q₂), show (R₁ + Q₂) ^ 2 - 4 * (R₁ * Q₂) = (R₁ - Q₂) ^ 2 by ring]
  have hR₁Q₂_nn : 0 ≤ R₁ + Q₂ := by simp only [R₁, Q₂]; positivity
  have habs : 6 * t₁ * t₂ * t₃ ≤ R₁ + Q₂ := by
    by_contra! hgt
    linarith [mul_neg_of_neg_of_pos (by linarith : R₁ + Q₂ - 6 * t₁ * t₂ * t₃ < 0)
      (by linarith : 0 < R₁ + Q₂ + 6 * t₁ * t₂ * t₃),
      show (R₁ + Q₂) ^ 2 - (6 * t₁ * t₂ * t₃) ^ 2 =
        (R₁ + Q₂ - 6 * t₁ * t₂ * t₃) * (R₁ + Q₂ + 6 * t₁ * t₂ * t₃) by ring]
  dsimp only [R₁, Q₂, r₁, r₂, r₃] at habs; linarith

private lemma normalized_coords {ρ : Fin 6 → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (hsum : barnesSloaneSum1 ρ = 6) :
    let x := (ρ 0 + ρ 5) / 2; let y := (ρ 1 + ρ 4) / 2; let z := (ρ 2 + ρ 3) / 2
    let t₁ := (ρ 0 - ρ 5) / 2; let t₂ := (ρ 1 - ρ 4) / 2; let t₃ := (ρ 2 - ρ 3) / 2
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 3 ∧
      t₁ ^ 2 ≤ x ^ 2 ∧ t₂ ^ 2 ≤ y ^ 2 ∧ t₃ ^ 2 ≤ z ^ 2 ∧
      sellingDet ρ = 2 * ((3 - x) * (3 - y) * (3 - z) -
        (t₁ ^ 2 * (3 - x) + t₂ ^ 2 * (3 - y) + t₃ ^ 2 * (3 - z) - 2 * t₁ * t₂ * t₃)) ∧
      barnesSloaneS4 ρ = 2 * bsS x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) := by
  have h0 := hρ 0; have h1 := hρ 1; have h2 := hρ 2
  have h3 := hρ 3; have h4 := hρ 4; have h5 := hρ 5
  have hs1 : ρ 0 + ρ 1 + ρ 2 + ρ 3 + ρ 4 + ρ 5 = 6 := by rwa [barnesSloaneSum1_apply] at hsum
  dsimp only
  let x := (ρ 0 + ρ 5) / 2; let y := (ρ 1 + ρ 4) / 2; let z := (ρ 2 + ρ 3) / 2
  let t₁ := (ρ 0 - ρ 5) / 2; let t₂ := (ρ 1 - ρ 4) / 2; let t₃ := (ρ 2 - ρ 3) / 2
  have hz_eq : z = 3 - x - y := by simp only [x, y, z]; linarith
  have hr0 : ρ 0 = x + t₁ := by simp only [x, t₁]; ring
  have hr5 : ρ 5 = x - t₁ := by simp only [x, t₁]; ring
  have hr1 : ρ 1 = y + t₂ := by simp only [y, t₂]; ring
  have hr4 : ρ 4 = y - t₂ := by simp only [y, t₂]; ring
  have hr2 : ρ 2 = z + t₃ := by simp only [z, t₃]; ring
  have hr3 : ρ 3 = z - t₃ := by simp only [z, t₃]; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith [mul_nonneg h0 h5, show x ^ 2 - t₁ ^ 2 = ρ 0 * ρ 5 by simp only [x, t₁]; ring],
    by linarith [mul_nonneg h1 h4, show y ^ 2 - t₂ ^ 2 = ρ 1 * ρ 4 by simp only [y, t₂]; ring],
    by linarith [mul_nonneg h2 h3, show z ^ 2 - t₃ ^ 2 = ρ 2 * ρ 3 by simp only [z, t₃]; ring],
    ?_, ?_⟩
  · rw [sellingDet_eq_sum_trees, hr0, hr5, hr1, hr4, hr2, hr3]; simp only [hz_eq]; ring
  · rw [barnesSloaneS4_def, hr0, hr5, hr1, hr4, hr2, hr3]; simp only [bsS, hz_eq]; ring

private lemma det_le_nine_half_of_s4_eq_zero {ρ : Fin 6 → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (hsum : barnesSloaneSum1 ρ = 6) (hs4 : barnesSloaneS4 ρ = 0) :
    sellingDet ρ ≤ 19 / 2 := by
  obtain ⟨hx, hy, hz, hxyz, hr₁x, hr₂y, hr₃z, hdet_eq, hs4_eq⟩ := normalized_coords hρ hsum
  let x := (ρ 0 + ρ 5) / 2; let y := (ρ 1 + ρ 4) / 2; let z := (ρ 2 + ρ 3) / 2
  let t₁ := (ρ 0 - ρ 5) / 2; let t₂ := (ρ 1 - ρ 4) / 2; let t₃ := (ρ 2 - ρ 3) / 2
  have hs_zero : bsS x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) = 0 := by
    change barnesSloaneS4 ρ = 2 * bsS x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) at hs4_eq; linarith
  let dt := bsDtilde x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2)
  have hd_le : sellingDet ρ ≤ 2 * dt := by
    change sellingDet ρ = 2 * ((3 - x) * (3 - y) * (3 - z) -
      (t₁ ^ 2 * (3 - x) + t₂ ^ 2 * (3 - y) + t₃ ^ 2 * (3 - z) - 2 * t₁ * t₂ * t₃)) at hdet_eq
    rw [hdet_eq]; simp only [dt, bsDtilde]; linarith [@two_mul_prod_le_third_r_sum t₁ t₂ t₃]
  have hP1 := (bsP1_box_nonneg hx hy hz hxyz (sq_nonneg t₁) hr₁x (sq_nonneg t₂) hr₂y
    (sq_nonneg t₃) hr₃z).1
  change 0 ≤ 4 * bsS x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) + 2 * dt + 12 - dt ^ 2 at hP1
  rw [hs_zero] at hP1
  have hdt_le : dt ≤ 19 / 4 := by
    by_contra! hgt
    linarith [mul_neg_of_neg_of_pos (by linarith : 19 / 4 - dt < 0)
      (by linarith : 0 < dt + 11 / 4),
      show (19 / 4 - dt) * (dt + 11 / 4) = 209 / 16 + 2 * dt - dt ^ 2 by ring]
  linarith

private lemma normalized_barnesSloane_core {ρ : Fin 6 → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (hD : 0 < sellingDet ρ) (hsum : barnesSloaneSum1 ρ = 6) :
    19 / (64 * (2 : ℝ) ^ (1 / 3 : ℝ)) ≤ barnesSloaneEnergy ρ ∧
      (barnesSloaneEnergy ρ = 19 / (64 * (2 : ℝ) ^ (1 / 3 : ℝ)) → ∀ k, ρ k = 1) := by
  let d := sellingDet ρ / 2; let s := barnesSloaneS4 ρ / 2
  have hd_pos : 0 < d := half_pos hD
  have hD_eq : sellingDet ρ = 2 * d := by simp only [d]; ring
  have hS4_eq : barnesSloaneS4 ρ = 2 * s := by simp only [s]; ring
  have hs_nn : 0 ≤ s := by
    have h0 := hρ 0; have h1 := hρ 1; have h2 := hρ 2
    have h3 := hρ 3; have h4 := hρ 4; have h5 := hρ 5
    have : 0 ≤ barnesSloaneS4 ρ := by rw [barnesSloaneS4_def]; positivity
    simp only [s]; linarith
  have h2_43 : (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = (1 : ℝ) + (1 / 3 : ℝ) by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_one]
  have henergy_eq : barnesSloaneEnergy ρ =
      ((6 * d + s) / d ^ (4 / 3 : ℝ)) / (12 * (2 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [barnesSloaneEnergy_def, hsum, hD_eq, hS4_eq, Real.mul_rpow zero_le_two hd_pos.le, h2_43]
    field_simp [(Real.rpow_pos_of_pos zero_lt_two (1 / 3 : ℝ)).ne',
      (Real.rpow_pos_of_pos hd_pos (4 / 3 : ℝ)).ne']
  have htarget_eq : (19 : ℝ) / (64 * (2 : ℝ) ^ (1 / 3 : ℝ)) =
      (57 / 16 : ℝ) / (12 * (2 : ℝ) ^ (1 / 3 : ℝ)) := by
    field_simp [(Real.rpow_pos_of_pos zero_lt_two (1 / 3 : ℝ)).ne']; ring
  have hdenom_pos : 0 < 12 * (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hd43_pos : 0 < d ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  suffices hmain : 57 / 16 * d ^ (4 / 3 : ℝ) ≤ 6 * d + s ∧
      (57 / 16 * d ^ (4 / 3 : ℝ) = 6 * d + s → ∀ k, ρ k = 1) by
    rw [henergy_eq, htarget_eq]
    refine ⟨div_le_div_of_nonneg_right ((le_div_iff₀ hd43_pos).mpr hmain.1) hdenom_pos.le,
      fun heq ↦ hmain.2 ?_⟩
    linarith [(div_eq_iff hd43_pos.ne').mp ((div_left_inj₀ hdenom_pos.ne').mp heq)]
  rcases le_or_gt d (8 * (16 / 19 : ℝ) ^ 3) with hd_small | hd_large
  · have hd43_split : d ^ (4 / 3 : ℝ) = d * d ^ (1 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 + (1 / 3 : ℝ) by norm_num, Real.rpow_add hd_pos, Real.rpow_one]
    have hd13_le : d ^ (1 / 3 : ℝ) ≤ 32 / 19 := by
      have h2 := Real.rpow_le_rpow hd_pos.le (show d ≤ (32 / 19 : ℝ) ^ (3 : ℕ) by linarith)
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast (32 / 19 : ℝ) 3, ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hstrict : 57 / 16 * d ^ (4 / 3 : ℝ) < 6 * d + s := by
      rw [hd43_split]
      rcases hs_nn.eq_or_lt with hs0 | hs_pos
      · have hD_ub : sellingDet ρ ≤ 19 / 2 :=
          det_le_nine_half_of_s4_eq_zero hρ hsum (by linarith)
        have hd13_lt : d ^ (1 / 3 : ℝ) < 32 / 19 := by
          have h2 := Real.rpow_lt_rpow hd_pos.le (show d < (32 / 19 : ℝ) ^ (3 : ℕ) by linarith)
            (by norm_num : (0 : ℝ) < 1 / 3)
          rwa [← Real.rpow_natCast (32 / 19 : ℝ) 3, ← Real.rpow_mul (by norm_num),
            show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
        linarith [mul_lt_mul_of_pos_left (show 57 / 16 * d ^ (1 / 3 : ℝ) < 6 by linarith) hd_pos]
      · linarith [mul_le_mul_of_nonneg_left (show 57 / 16 * d ^ (1 / 3 : ℝ) ≤ 6 by linarith)
          hd_pos.le]
    exact ⟨hstrict.le, fun heq ↦ absurd heq hstrict.ne⟩
  · obtain ⟨hx, hy, hz, hxyz, hr₁x, hr₂y, hr₃z, hdet_eq, hs4_eq⟩ := normalized_coords hρ hsum
    let x := (ρ 0 + ρ 5) / 2; let y := (ρ 1 + ρ 4) / 2; let z := (ρ 2 + ρ 3) / 2
    let t₁ := (ρ 0 - ρ 5) / 2; let t₂ := (ρ 1 - ρ 4) / 2; let t₃ := (ρ 2 - ρ 3) / 2
    have hd_expand : d = (3 - x) * (3 - y) * (3 - z) -
        (t₁ ^ 2 * (3 - x) + t₂ ^ 2 * (3 - y) + t₃ ^ 2 * (3 - z) - 2 * t₁ * t₂ * t₃) := by
      change sellingDet ρ = 2 * ((3 - x) * (3 - y) * (3 - z) -
        (t₁ ^ 2 * (3 - x) + t₂ ^ 2 * (3 - y) + t₃ ^ 2 * (3 - z) - 2 * t₁ * t₂ * t₃)) at hdet_eq
      linarith
    have hs_expand : s = bsS x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) := by
      change barnesSloaneS4 ρ = 2 * bsS x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) at hs4_eq
      linarith
    let dt := bsDtilde x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2)
    have hd_le_dtilde : d ≤ dt := by
      rw [hd_expand]; simp only [dt, bsDtilde]; linarith [@two_mul_prod_le_third_r_sum t₁ t₂ t₃]
    have hpoly_ge_P1 : bsP1 x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) ≤ 4 * s + 2 * d + 12 - d ^ 2 := by
      change 4 * bsS x y z (t₁ ^ 2) (t₂ ^ 2) (t₃ ^ 2) + 2 * dt + 12 - dt ^ 2 ≤ _
      rw [← hs_expand]
      linarith [mul_nonneg (sub_nonneg.mpr hd_le_dtilde) (by linarith : 0 ≤ d + dt - 2),
        show (2 * d + 12 - d ^ 2) - (2 * dt + 12 - dt ^ 2) = (dt - d) * (d + dt - 2) by ring]
    obtain ⟨hP1_nn, hP1_eq⟩ := bsP1_box_nonneg hx hy hz hxyz
      (sq_nonneg t₁) hr₁x (sq_nonneg t₂) hr₂y (sq_nonneg t₃) hr₃z
    let u := (d / 8) ^ (1 / 3 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
    have hd_eq_u : d = 8 * u ^ 3 := by
      have : u ^ 3 = d / 8 := by
        rw [← Real.rpow_natCast u 3, ← Real.rpow_mul (by positivity : 0 ≤ d / 8),
          show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      linarith
    have hd43_eq_u : d ^ (4 / 3 : ℝ) = 16 * u ^ 4 := by
      have h8 : (8 : ℝ) ^ (4 / 3 : ℝ) = 16 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
          ← Real.rpow_mul zero_le_two,
          show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have hu3 : (u ^ 3) ^ (4 / 3 : ℝ) = u ^ 4 := by
        rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu_pos.le,
          show ((3 : ℕ) : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hd_eq_u, Real.mul_rpow (by norm_num) (pow_nonneg hu_pos.le 3), h8, hu3]
    have hu_gt_45 : 4 / 5 < u := by
      have hr := Real.rpow_lt_rpow (by positivity) (show (4 / 5 : ℝ) ^ (3 : ℕ) < d / 8 by linarith)
        (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [← Real.rpow_natCast (4 / 5 : ℝ) 3, ← Real.rpow_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    have hu_quartic_pos : 0 < 16 * u ^ 4 + 32 * u ^ 3 - 9 * u ^ 2 - 6 * u - 3 := by
      let v := u - 4 / 5; have hv : 0 < v := sub_pos.mpr hu_gt_45
      rw [show 16 * u ^ 4 + 32 * u ^ 3 - 9 * u ^ 2 - 6 * u - 3 = 16 * v ^ 4 + 416 / 5 * v ^ 3 +
        3231 / 25 * v ^ 2 + 9226 / 125 * v + 5861 / 625 by simp only [v]; ring]
      positivity
    have hkey_id : 16 * (6 * d + s) - 16 * (57 / 16 * d ^ (4 / 3 : ℝ)) =
        16 * (u - 1) ^ 2 * (16 * u ^ 4 + 32 * u ^ 3 - 9 * u ^ 2 - 6 * u - 3) +
          4 * (4 * s + 2 * d + 12 - d ^ 2) := by rw [hd43_eq_u, hd_eq_u]; ring
    have hterm1_nn : 0 ≤ 16 * (u - 1) ^ 2 *
        (16 * u ^ 4 + 32 * u ^ 3 - 9 * u ^ 2 - 6 * u - 3) := by positivity
    refine ⟨by linarith, fun heq ↦ ?_⟩
    obtain ⟨hx1, hy1, hz1, hr1_0, hr2_0, hr3_0⟩ := hP1_eq (by linarith)
    have ht1_0 : (ρ 0 - ρ 5) / 2 = 0 := sq_eq_zero_iff.mp hr1_0
    have ht2_0 : (ρ 1 - ρ 4) / 2 = 0 := sq_eq_zero_iff.mp hr2_0
    have ht3_0 : (ρ 2 - ρ 3) / 2 = 0 := sq_eq_zero_iff.mp hr3_0
    intro k
    fin_cases k <;> dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith

private lemma sum1_pos_of_sellingDet_pos {ρ : Fin 6 → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (hD : 0 < sellingDet ρ) : 0 < barnesSloaneSum1 ρ := by
  by_contra! hs1_le
  have hsum0 : ρ 0 + ρ 1 + ρ 2 + ρ 3 + ρ 4 + ρ 5 ≤ 0 := by rwa [barnesSloaneSum1_apply] at hs1_le
  have h0 := hρ 0; have h1 := hρ 1; have h2 := hρ 2
  have h3 := hρ 3; have h4 := hρ 4; have h5 := hρ 5
  have z0 : ρ 0 = 0 := by linarith
  have z1 : ρ 1 = 0 := by linarith
  have z2 : ρ 2 = 0 := by linarith
  have z3 : ρ 3 = 0 := by linarith
  have z4 : ρ 4 = 0 := by linarith
  have z5 : ρ 5 = 0 := by linarith
  rw [sellingDet_eq_sum_trees, z0, z1, z2, z3, z4, z5] at hD; norm_num at hD

/-- **Barnes–Sloane sharp algebraic inequality**: for every nonnegative Selling parameter vector
`ρ : Fin 6 → ℝ` with `0 < sellingDet ρ`,
`19 / (64 * 2 ^ (1 / 3)) ≤ barnesSloaneEnergy ρ`. -/
theorem le_barnesSloaneEnergy {ρ : Fin 6 → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (hD : 0 < sellingDet ρ) :
    19 / (64 * (2 : ℝ) ^ (1 / 3 : ℝ)) ≤ barnesSloaneEnergy ρ := by
  have hs1_pos : 0 < barnesSloaneSum1 ρ := sum1_pos_of_sellingDet_pos hρ hD
  let c := 6 / barnesSloaneSum1 ρ; have hc_pos : 0 < c := div_pos (by norm_num) hs1_pos
  have hD' : 0 < sellingDet (fun k ↦ c * ρ k) := by
    rw [show sellingDet (fun k ↦ c * ρ k) = c ^ 3 * sellingDet ρ by
      simp only [sellingDet_eq_sum_trees]; ring]; positivity
  have hsum' : barnesSloaneSum1 (fun k ↦ c * ρ k) = 6 := by
    rw [show barnesSloaneSum1 (fun k ↦ c * ρ k) = c * barnesSloaneSum1 ρ by
      simp only [barnesSloaneSum1_apply]; ring]
    exact div_mul_cancel₀ 6 hs1_pos.ne'
  rw [← barnesSloaneEnergy_smul hc_pos hD.le]
  exact (normalized_barnesSloane_core (fun k ↦ mul_nonneg hc_pos.le (hρ k)) hD' hsum').1

/-- **Barnes–Sloane algebraic uniqueness**: for `ρ : Fin 6 → ℝ` with `∀ k, 0 ≤ ρ k` and
`0 < sellingDet ρ`, `barnesSloaneEnergy ρ = 19 / (64 * 2 ^ (1 / 3))` if and only if all six
parameters `ρ k` are equal to a common positive constant `c > 0`. -/
theorem barnesSloaneEnergy_eq_iff {ρ : Fin 6 → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (hD : 0 < sellingDet ρ) :
    barnesSloaneEnergy ρ = 19 / (64 * (2 : ℝ) ^ (1 / 3 : ℝ)) ↔
      ∃ c > 0, ∀ k, ρ k = c := by
  constructor
  · intro heq
    have hs1_pos : 0 < barnesSloaneSum1 ρ := sum1_pos_of_sellingDet_pos hρ hD
    let s := 6 / barnesSloaneSum1 ρ; have hs_pos : 0 < s := div_pos (by norm_num) hs1_pos
    have hD' : 0 < sellingDet (fun k ↦ s * ρ k) := by
      rw [show sellingDet (fun k ↦ s * ρ k) = s ^ 3 * sellingDet ρ by
        simp only [sellingDet_eq_sum_trees]; ring]; positivity
    have hsum' : barnesSloaneSum1 (fun k ↦ s * ρ k) = 6 := by
      rw [show barnesSloaneSum1 (fun k ↦ s * ρ k) = s * barnesSloaneSum1 ρ by
        simp only [barnesSloaneSum1_apply]; ring]
      exact div_mul_cancel₀ 6 hs1_pos.ne'
    have hall1 := (normalized_barnesSloane_core (fun k ↦ mul_nonneg hs_pos.le (hρ k)) hD' hsum').2
      (by rw [barnesSloaneEnergy_smul hs_pos hD.le, heq])
    refine ⟨s⁻¹, inv_pos.mpr hs_pos, fun k ↦ ?_⟩
    calc ρ k = s⁻¹ * (s * ρ k) := by rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      _ = s⁻¹ := by rw [hall1 k, mul_one]
  · rintro ⟨c, hc, hc_eq⟩; rw [funext hc_eq, barnesSloaneEnergy_const hc]

end AlgebraicOptimality

end ZLattice
