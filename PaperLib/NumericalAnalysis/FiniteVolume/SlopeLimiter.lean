module

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# Minmod Slope Limiters, Vertical Layer Partitions, and Galerkin Projections

Reusable finite-volume infrastructure directly on `ℝ` and `Fin N → ℝ` (zero proxy structs):

1. **Minmod slope limiter and 1D MUSCL reconstruction** (`\label{def:minmod-muscl}`,
   `\label{thm:muscl-monotone-affine}`): `minmod`, `minmodSlope`, `musclLeftPlus`,
   `musclRightMinus`, exactness on constant/affine states, extremum clipping, positive homogeneity,
   midpoint bounds, monotone range preservation, and nonnegativity preservation.
2. **Positive simplex vertical layer partitions** (`\label{def:layer-partition}`): telescoping sums
   (`sum_Iio_fin_succ_sub_castSucc`, `sum_fin_succ_sub_castSucc`), `IsLayerWeights` directly on
   `l : Fin N → ℝ` (uniform positive and zero negative witnesses), `cumLayerWeight`,
   `layerInterface`, `layerThickness`, `layerInterval`, pairwise disjointness, monotonicity, and
   moving-interface derivatives.
3. **Piecewise-constant vertical Galerkin projection** (`\label{thm:galerkin-projection-integral}`):
   `galerkinProjection`, interior evaluation, linearity, interval integrability, and exact layer,
   partial-layer, lower-column, full-column, and upper-column integrals.
4. **Moving-boundary Leibniz and vertical IBP wrappers** (`\label{thm:vertical-ibp-and-leibniz}`):
   parameter-first Leibniz rules built on `intervalIntegral.hasDerivAt_integral_of_continuousOn`
   (`PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`), vertical integration by parts
   (`intervalIntegral_mul_deriv_eq`), first-moment integration by parts
   (`intervalIntegral_id_mul_deriv_eq`), and `intervalIntegral_id_layer`.

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `minmod`, `minmod_def`, `minmod_comm`, `minmod_self`,
  `minmod_zero_left`, `minmod_zero_right`, `minmod_neg`, `minmod_mul_of_nonneg`,
  `minmod_div_of_pos`, `minmod_eq_zero_of_mul_nonpos`, `abs_minmod_le_min`, `abs_minmod_le_left`,
  `abs_minmod_le_right`, `minmod_nonneg_of_nonneg`, `minmod_nonpos_of_nonpos`,
  `minmod_le_left_of_nonneg`, `minmod_ge_left_of_nonpos`, `minmodSlope`, `musclLeftPlus`,
  `musclRightMinus`, `musclLeftPlus_const`, `musclRightMinus_const`, `musclLeftPlus_affine`,
  `musclRightMinus_affine`, `musclLeftPlus_eq_of_extremum`, `musclRightMinus_eq_of_extremum`,
  `musclLeftPlus_mem_uIcc_midpoint`, `musclRightMinus_mem_uIcc_midpoint`,
  `musclLeftPlus_mem_range`, `musclRightMinus_mem_range`, `sum_Iio_fin_succ_sub_castSucc`,
  `sum_fin_succ_sub_castSucc`, `IsLayerWeights`, `isLayerWeights_uniform`,
  `not_isLayerWeights_zero`, `cumLayerWeight`, `layerInterface`, `layerThickness`, `layerInterval`,
  `pairwise_disjoint_layerInterval`, `hasDerivAt_layerInterface`, `galerkinProjection`,
  `galerkinProjection_of_mem`, `intervalIntegrable_galerkinProjection`,
  `intervalIntegral_galerkinProjection_layer`, `intervalIntegral_galerkinProjection_to_upper`,
  `intervalIntegral_galerkinProjection_lower`, `intervalIntegral_galerkinProjection_full`,
  `intervalIntegral_galerkinProjection_upper`, `intervalIntegral_galerkinProjection_const`,
  `hasDerivAt_verticalIntegral`, `hasDerivAt_verticalIntegral_of_continuous`,
  `hasDerivAt_layerIntegral`, `integral_deriv_eq_deriv_sub_boundary`,
  `intervalIntegral_mul_deriv_eq`, `intervalIntegral_id_mul_deriv_eq`, `intervalIntegral_id_layer`.
-/

@[expose] public section

namespace NumericalAnalysis.FiniteVolume

section MinmodAndMuscl

/-- Two-argument `minmod` slope limiter: returns the argument of smaller magnitude when $a$ and $b$
share strict sign, and $0$ otherwise. -/
noncomputable def minmod (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then min a b else if a < 0 ∧ b < 0 then max a b else 0

theorem minmod_def (a b : ℝ) :
    minmod a b = if 0 < a ∧ 0 < b then min a b else if a < 0 ∧ b < 0 then max a b else 0 := rfl

/-- Symmetry of `minmod`. -/
theorem minmod_comm (a b : ℝ) : minmod a b = minmod b a := by
  unfold minmod; split_ifs <;> first | exact min_comm a b | exact max_comm a b | rfl | tauto

@[simp, grind =] theorem minmod_self (a : ℝ) : minmod a a = a := by
  unfold minmod; rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ha, not_lt.mpr ha.le]
  · simp
  · simp [ha]

@[simp, grind =] theorem minmod_zero_left (b : ℝ) : minmod 0 b = 0 := by simp [minmod]

@[simp, grind =] theorem minmod_zero_right (a : ℝ) : minmod a 0 = 0 := by simp [minmod]

/-- Oddness: $\mathrm{minmod}(-a, -b) = -\mathrm{minmod}(a, b)$. -/
theorem minmod_neg (a b : ℝ) : minmod (-a) (-b) = -minmod a b := by
  unfold minmod; split_ifs <;> first
    | exact min_neg_neg (a := a) (b := b) | exact max_neg_neg (a := a) (b := b)
    | exact neg_zero.symm | (exfalso; grind)

/-- Positive homogeneity: $\mathrm{minmod}(c a, c b) = c\,\mathrm{minmod}(a, b)$ for $c \ge 0$. -/
theorem minmod_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    minmod (c * a) (c * b) = c * minmod a b := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · unfold minmod
    by_cases hp : 0 < a ∧ 0 < b
    · simp [hp, mul_pos hc' hp.1, mul_pos hc' hp.2, mul_min_of_nonneg _ _ hc]
    · have hp' : ¬ (0 < c * a ∧ 0 < c * b) := fun h ↦
        hp ⟨pos_of_mul_pos_right h.1 hc, pos_of_mul_pos_right h.2 hc⟩
      by_cases hn : a < 0 ∧ b < 0
      · simp [hp, hp', hn, mul_neg_of_pos_of_neg hc' hn.1, mul_neg_of_pos_of_neg hc' hn.2,
          mul_max_of_nonneg _ _ hc]
      · have hn' : ¬ (c * a < 0 ∧ c * b < 0) := fun h ↦
          hn ⟨neg_of_mul_neg_right h.1 hc, neg_of_mul_neg_right h.2 hc⟩
        simp [hp, hp', hn, hn']

/-- Positive scaling under division: $\mathrm{minmod}(a/c, b/c) = \mathrm{minmod}(a, b)/c$. -/
theorem minmod_div_of_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    minmod (a / c) (b / c) = minmod a b / c := by
  simpa [div_eq_inv_mul] using minmod_mul_of_nonneg (inv_nonneg.mpr hc.le) a b

/-- Vanishing on opposite-sign or zero arguments: $a b \le 0 \implies \mathrm{minmod}(a, b) = 0$. -/
theorem minmod_eq_zero_of_mul_nonpos {a b : ℝ} (h : a * b ≤ 0) : minmod a b = 0 := by
  unfold minmod; split_ifs with hp hn
  · linarith [mul_pos hp.1 hp.2]
  · linarith [mul_pos_of_neg_of_neg hn.1 hn.2]
  · rfl

/-- Contraction bounds: $|\mathrm{minmod}(a, b)| \le \min(|a|, |b|)$. -/
theorem abs_minmod_le_min (a b : ℝ) : |minmod a b| ≤ min |a| |b| := by
  unfold minmod; split_ifs with hp hn
  · rw [abs_of_pos (lt_min hp.1 hp.2), abs_of_pos hp.1, abs_of_pos hp.2]
  · rw [abs_of_neg (max_lt hn.1 hn.2), abs_of_neg hn.1, abs_of_neg hn.2]
    rcases le_total a b with h | h <;> simp [h]
  · rw [abs_zero]; exact le_min (abs_nonneg a) (abs_nonneg b)

theorem abs_minmod_le_left (a b : ℝ) : |minmod a b| ≤ |a| :=
  (abs_minmod_le_min a b).trans (min_le_left _ _)

theorem abs_minmod_le_right (a b : ℝ) : |minmod a b| ≤ |b| :=
  (abs_minmod_le_min a b).trans (min_le_right _ _)

/-- Sign preservation and one-sided bounds for `minmod`. -/
theorem minmod_nonneg_of_nonneg {a b : ℝ} (ha : 0 ≤ a) : 0 ≤ minmod a b := by
  unfold minmod; split_ifs with hp hn <;>
    first | exact (lt_min hp.1 hp.2).le | exact le_rfl | linarith

theorem minmod_nonpos_of_nonpos {a b : ℝ} (ha : a ≤ 0) : minmod a b ≤ 0 := by
  unfold minmod; split_ifs with hp hn <;>
    first | exact (max_lt hn.1 hn.2).le | exact le_rfl | linarith

theorem minmod_le_left_of_nonneg {a b : ℝ} (ha : 0 ≤ a) : minmod a b ≤ a := by
  unfold minmod; split_ifs with hp hn <;> first | exact min_le_left a b | exact ha | linarith

theorem minmod_ge_left_of_nonpos {a b : ℝ} (ha : a ≤ 0) : a ≤ minmod a b := by
  unfold minmod; split_ifs with hp hn <;> first | exact le_max_left a b | exact ha | linarith

/-- Minmod-limited cell-centered slope on uniform grid spacing `dx`. -/
noncomputable def minmodSlope (dx uL uC uR : ℝ) : ℝ :=
  minmod ((uC - uL) / dx) ((uR - uC) / dx)

theorem minmodSlope_def (dx uL uC uR : ℝ) :
    minmodSlope dx uL uC uR = minmod ((uC - uL) / dx) ((uR - uC) / dx) := rfl

/-- Scaling `minmodSlope` by $\Delta x > 0$ recovers $\mathrm{minmod}(u_C - u_L, u_R - u_C)$. -/
theorem dx_mul_minmodSlope {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ) :
    dx * minmodSlope dx uL uC uR = minmod (uC - uL) (uR - uC) := by
  rw [minmodSlope_def, minmod_div_of_pos hdx, mul_div_cancel₀ _ hdx.ne']

@[simp, grind =] theorem minmodSlope_const (dx u : ℝ) : minmodSlope dx u u u = 0 := by
  simp [minmodSlope]

/-- Exactness of `minmodSlope` on affine states for $\Delta x > 0$. -/
theorem minmodSlope_affine {dx : ℝ} (hdx : 0 < dx) (a s : ℝ) :
    minmodSlope dx (a - s * dx) a (a + s * dx) = s := by
  rw [minmodSlope_def, show (a - (a - s * dx)) / dx = s by field_simp [hdx.ne']; ring,
    show (a + s * dx - a) / dx = s by field_simp [hdx.ne']; ring, minmod_self]

/-- Extremum clipping: `minmodSlope` vanishes whenever $(u_C - u_L)(u_R - u_C) \le 0$. -/
theorem minmodSlope_eq_zero_of_extremum (dx : ℝ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) : minmodSlope dx uL uC uR = 0 := by
  apply minmod_eq_zero_of_mul_nonpos; rw [div_mul_div_comm, ← sq]
  exact div_nonpos_of_nonpos_of_nonneg hext (sq_nonneg dx)

/-- 1D MUSCL reconstruction at the left cell edge ($i - 1/2^+$). -/
noncomputable def musclLeftPlus (uL uC uR : ℝ) : ℝ :=
  uC - (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC)

/-- 1D MUSCL reconstruction at the right cell edge ($i + 1/2^-$). -/
noncomputable def musclRightMinus (uL uC uR : ℝ) : ℝ :=
  uC + (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC)

theorem musclLeftPlus_def (uL uC uR : ℝ) :
    musclLeftPlus uL uC uR = uC - (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC) := rfl

theorem musclRightMinus_def (uL uC uR : ℝ) :
    musclRightMinus uL uC uR = uC + (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC) := rfl

/-- Equivalence of `musclLeftPlus` and `musclRightMinus` with the $\Delta x$-scaled slope formula
for $\Delta x > 0$. -/
theorem musclLeftPlus_eq_of_minmodSlope {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ) :
    musclLeftPlus uL uC uR = uC - (dx / 2) * minmodSlope dx uL uC uR := by
  rw [musclLeftPlus_def, ← dx_mul_minmodSlope hdx]; ring

theorem musclRightMinus_eq_of_minmodSlope {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ) :
    musclRightMinus uL uC uR = uC + (dx / 2) * minmodSlope dx uL uC uR := by
  rw [musclRightMinus_def, ← dx_mul_minmodSlope hdx]; ring

/-- Cell-average conservation: the midpoint of `musclLeftPlus` and `musclRightMinus` is $u_C$. -/
theorem musclLeftPlus_add_musclRightMinus_div_two (uL uC uR : ℝ) :
    (musclLeftPlus uL uC uR + musclRightMinus uL uC uR) / 2 = uC := by
  rw [musclLeftPlus_def, musclRightMinus_def]; ring

@[simp, grind =] theorem musclLeftPlus_const (u : ℝ) : musclLeftPlus u u u = u := by
  simp [musclLeftPlus]

@[simp, grind =] theorem musclRightMinus_const (u : ℝ) : musclRightMinus u u u = u := by
  simp [musclRightMinus]

/-- Exactness of `musclLeftPlus` and `musclRightMinus` on affine states $(a - s, a, a + s)$. -/
theorem musclLeftPlus_affine (a s : ℝ) :
    musclLeftPlus (a - s) a (a + s) = a - (1 / 2 : ℝ) * s := by rw [musclLeftPlus_def]; simp

theorem musclRightMinus_affine (a s : ℝ) :
    musclRightMinus (a - s) a (a + s) = a + (1 / 2 : ℝ) * s := by rw [musclRightMinus_def]; simp

/-- Positive-scaling homogeneity of `musclLeftPlus` and `musclRightMinus`. -/
theorem musclLeftPlus_const_mul {c : ℝ} (hc : 0 ≤ c) (uL uC uR : ℝ) :
    musclLeftPlus (c * uL) (c * uC) (c * uR) = c * musclLeftPlus uL uC uR := by
  rw [musclLeftPlus_def, musclLeftPlus_def, ← mul_sub, ← mul_sub, minmod_mul_of_nonneg hc]; ring

theorem musclRightMinus_const_mul {c : ℝ} (hc : 0 ≤ c) (uL uC uR : ℝ) :
    musclRightMinus (c * uL) (c * uC) (c * uR) = c * musclRightMinus uL uC uR := by
  rw [musclRightMinus_def, musclRightMinus_def, ← mul_sub, ← mul_sub, minmod_mul_of_nonneg hc]
  ring

/-- Extremum clipping: at any local extremum $(u_C - u_L)(u_R - u_C) \le 0$, both MUSCL edge
reconstructions reduce to first-order $u_C$. -/
theorem musclLeftPlus_eq_of_extremum {uL uC uR : ℝ} (hext : (uC - uL) * (uR - uC) ≤ 0) :
    musclLeftPlus uL uC uR = uC := by
  rw [musclLeftPlus_def, minmod_eq_zero_of_mul_nonpos hext, mul_zero, sub_zero]

theorem musclRightMinus_eq_of_extremum {uL uC uR : ℝ} (hext : (uC - uL) * (uR - uC) ≤ 0) :
    musclRightMinus uL uC uR = uC := by
  rw [musclRightMinus_def, minmod_eq_zero_of_mul_nonpos hext, mul_zero, add_zero]

/-- Tight midpoint bound: `musclLeftPlus` lies between $u_C$ and $(u_L + u_C)/2$. -/
theorem musclLeftPlus_mem_uIcc_midpoint (uL uC uR : ℝ) :
    min uC ((uL + uC) / 2) ≤ musclLeftPlus uL uC uR ∧
      musclLeftPlus uL uC uR ≤ max uC ((uL + uC) / 2) := by
  rw [musclLeftPlus_def]; rcases le_total uL uC with hle | hle
  · have hd : 0 ≤ uC - uL := sub_nonneg.mpr hle
    exact ⟨le_trans (min_le_right _ _) (by linarith [minmod_le_left_of_nonneg (b := uR - uC) hd]),
      le_trans (by linarith [minmod_nonneg_of_nonneg (b := uR - uC) hd]) (le_max_left _ _)⟩
  · have hd : uC - uL ≤ 0 := sub_nonpos.mpr hle
    exact ⟨le_trans (min_le_left _ _) (by linarith [minmod_nonpos_of_nonpos (b := uR - uC) hd]),
      le_trans (by linarith [minmod_ge_left_of_nonpos (b := uR - uC) hd]) (le_max_right _ _)⟩

/-- Tight midpoint bound: `musclRightMinus` lies between $u_C$ and $(u_C + u_R)/2$. -/
theorem musclRightMinus_mem_uIcc_midpoint (uL uC uR : ℝ) :
    min uC ((uC + uR) / 2) ≤ musclRightMinus uL uC uR ∧
      musclRightMinus uL uC uR ≤ max uC ((uC + uR) / 2) := by
  rw [musclRightMinus_def, minmod_comm]; rcases le_total uC uR with hle | hle
  · have hd : 0 ≤ uR - uC := sub_nonneg.mpr hle
    exact ⟨le_trans (min_le_left _ _) (by linarith [minmod_nonneg_of_nonneg (b := uC - uL) hd]),
      le_trans (by linarith [minmod_le_left_of_nonneg (b := uC - uL) hd]) (le_max_right _ _)⟩
  · have hd : uR - uC ≤ 0 := sub_nonpos.mpr hle
    exact ⟨le_trans (min_le_right _ _) (by linarith [minmod_ge_left_of_nonpos (b := uC - uL) hd]),
      le_trans (by linarith [minmod_nonpos_of_nonpos (b := uC - uL) hd]) (le_max_left _ _)⟩

/-- Monotone range preservation for `musclLeftPlus` and `musclRightMinus`. -/
theorem musclLeftPlus_mem_range (uL uC uR : ℝ) :
    min uL (min uC uR) ≤ musclLeftPlus uL uC uR ∧
      musclLeftPlus uL uC uR ≤ max uL (max uC uR) := by
  obtain ⟨hlo, hhi⟩ := musclLeftPlus_mem_uIcc_midpoint uL uC uR
  refine ⟨le_trans (le_min ((min_le_right _ _).trans (min_le_left _ _)) ?_) hlo,
    le_trans hhi (max_le ((le_max_left _ _).trans (le_max_right _ _)) ?_)⟩
  · linarith [min_le_left uL (min uC uR), (min_le_right uL (min uC uR)).trans (min_le_left uC uR)]
  · linarith [le_max_left uL (max uC uR), (le_max_left uC uR).trans (le_max_right uL (max uC uR))]

theorem musclRightMinus_mem_range (uL uC uR : ℝ) :
    min uL (min uC uR) ≤ musclRightMinus uL uC uR ∧
      musclRightMinus uL uC uR ≤ max uL (max uC uR) := by
  obtain ⟨hlo, hhi⟩ := musclRightMinus_mem_uIcc_midpoint uL uC uR
  refine ⟨le_trans (le_min ((min_le_right _ _).trans (min_le_left _ _)) ?_) hlo,
    le_trans hhi (max_le ((le_max_left _ _).trans (le_max_right _ _)) ?_)⟩
  · linarith [(min_le_right uL (min uC uR)).trans (min_le_left uC uR),
      (min_le_right uL (min uC uR)).trans (min_le_right uC uR)]
  · linarith [(le_max_left uC uR).trans (le_max_right uL (max uC uR)),
      (le_max_right uC uR).trans (le_max_right uL (max uC uR))]

/-- Nonnegativity preservation for `musclLeftPlus` and `musclRightMinus`. -/
theorem musclLeftPlus_nonneg {uL uC : ℝ} (huL : 0 ≤ uL) (huC : 0 ≤ uC) (uR : ℝ) :
    0 ≤ musclLeftPlus uL uC uR :=
  le_trans (le_min huC (by linarith)) (musclLeftPlus_mem_uIcc_midpoint uL uC uR).1

theorem musclRightMinus_nonneg (uL : ℝ) {uC uR : ℝ} (huC : 0 ≤ uC) (huR : 0 ≤ uR) :
    0 ≤ musclRightMinus uL uC uR :=
  le_trans (le_min huC (by linarith)) (musclRightMinus_mem_uIcc_midpoint uL uC uR).1

end MinmodAndMuscl

section VerticalLayerPartitions

variable {N : ℕ}

/-- Partial telescoping identity on `Fin (N + 1)`: summing consecutive differences
$f(\alpha + 1) - f(\alpha)$ over $\alpha < k$ yields $f(k) - f(0)$. -/
theorem sum_Iio_fin_succ_sub_castSucc {M : Type*} [AddCommGroup M]
    (f : Fin (N + 1) → M) (k : Fin (N + 1)) :
    (∑ α : Fin N with α.val < k.val, (f α.succ - f α.castSucc)) = f k - f 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hfilt : Finset.univ.filter (fun α : Fin N ↦ α.val < j.succ.val) =
        insert j (Finset.univ.filter (fun α : Fin N ↦ α.val < j.castSucc.val)) := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
    have hnot : j ∉ Finset.univ.filter (fun α : Fin N ↦ α.val < j.castSucc.val) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih]; abel

/-- Full telescoping identity on `Fin (N + 1)`:
$\sum_{\alpha=0}^{N-1} (f(\alpha + 1) - f(\alpha)) = f(N) - f(0)$. -/
theorem sum_fin_succ_sub_castSucc {M : Type*} [AddCommGroup M] (f : Fin (N + 1) → M) :
    (∑ α : Fin N, (f α.succ - f α.castSucc)) = f (Fin.last N) - f 0 := by
  have h := sum_Iio_fin_succ_sub_castSucc f (Fin.last N)
  rwa [show Finset.univ.filter (fun α : Fin N ↦ α.val < (Fin.last N).val) = Finset.univ by
    ext α; simp] at h

/-- Positive simplex predicate for vertical layer weights $l : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def IsLayerWeights (l : Fin N → ℝ) : Prop := (∀ α, 0 < l α) ∧ ∑ α, l α = 1

theorem isLayerWeights_def (l : Fin N → ℝ) :
    IsLayerWeights l ↔ (∀ α, 0 < l α) ∧ ∑ α, l α = 1 := Iff.rfl

@[simp, grind =] theorem isLayerWeights_iff (l : Fin N → ℝ) :
    IsLayerWeights l ↔ (∀ α, 0 < l α) ∧ ∑ α, l α = 1 := Iff.rfl

theorem IsLayerWeights.pos {l : Fin N → ℝ} (hl : IsLayerWeights l) (α : Fin N) :
    0 < l α := hl.1 α

theorem IsLayerWeights.nonneg {l : Fin N → ℝ} (hl : IsLayerWeights l) (α : Fin N) :
    0 ≤ l α := (hl.1 α).le

theorem IsLayerWeights.sum_eq_one {l : Fin N → ℝ} (hl : IsLayerWeights l) :
    ∑ α, l α = 1 := hl.2

/-- Positive simplex weights require at least one layer ($N > 0$). -/
theorem IsLayerWeights.pos_card {l : Fin N → ℝ} (hl : IsLayerWeights l) : 0 < N := by
  by_contra h
  have hN : N = 0 := by omega
  subst hN; exact absurd hl.2 (by simp)

/-- Positive witness: uniform weights $l_\alpha = 1 / N$ satisfy `IsLayerWeights` for $N > 0$. -/
theorem isLayerWeights_uniform (hN : 0 < N) : IsLayerWeights (fun _ : Fin N ↦ (1 : ℝ) / N) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨fun _ ↦ div_pos one_pos hNr, by simp [hNr.ne']⟩

/-- Negative witness: the identically zero weight tuple never satisfies `IsLayerWeights`. -/
theorem not_isLayerWeights_zero (n : ℕ) : ¬ IsLayerWeights (0 : Fin n → ℝ) := fun hl ↦
  absurd hl.2 (by simp)

/-- Non-vacuity and non-tautology witnesses on the nontrivial carrier `Fin 2 → ℝ`. -/
theorem exists_isLayerWeights_two : ∃ l : Fin 2 → ℝ, IsLayerWeights l :=
  ⟨fun _ ↦ (1 : ℝ) / 2, isLayerWeights_uniform (by norm_num : 0 < 2)⟩

theorem exists_not_isLayerWeights_two : ∃ l : Fin 2 → ℝ, ¬ IsLayerWeights l :=
  ⟨0, not_isLayerWeights_zero 2⟩

/-- Cumulative vertical layer weight $L_k = \sum_{\alpha < k} l_\alpha$ for
$k \in \mathrm{Fin}\,(N + 1)$. -/
def cumLayerWeight (l : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  ∑ α : Fin N, if (α : ℕ) < (k : ℕ) then l α else 0

theorem cumLayerWeight_def (l : Fin N → ℝ) (k : Fin (N + 1)) :
    cumLayerWeight l k = ∑ α : Fin N, if (α : ℕ) < (k : ℕ) then l α else 0 := rfl

@[simp, grind =] theorem cumLayerWeight_zero (l : Fin N → ℝ) : cumLayerWeight l 0 = 0 := by
  simp [cumLayerWeight]

theorem cumLayerWeight_last (l : Fin N → ℝ) : cumLayerWeight l (Fin.last N) = ∑ α : Fin N, l α :=
  Finset.sum_congr rfl fun α _ ↦ by simp [α.isLt]

theorem cumLayerWeight_last_of_isLayerWeights {l : Fin N → ℝ} (hl : IsLayerWeights l) :
    cumLayerWeight l (Fin.last N) = 1 := by rw [cumLayerWeight_last, hl.2]

/-- Step recurrence for `cumLayerWeight`. -/
theorem cumLayerWeight_succ (l : Fin N → ℝ) (α : Fin N) :
    cumLayerWeight l α.succ = cumLayerWeight l α.castSucc + l α := by
  suffices cumLayerWeight l α.succ - cumLayerWeight l α.castSucc = l α by linarith
  rw [cumLayerWeight_def, cumLayerWeight_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single α]
  · simp
  · intro β _ hβα; rcases lt_or_gt_of_ne hβα with hlt | hgt
    · simp [Fin.lt_def.mp hlt, Fin.le_def.mp hlt.le]
    · simp [not_lt.mpr hgt.le, not_le.mpr hgt]
  · exact fun h ↦ absurd (Finset.mem_univ α) h

@[simp, grind =] theorem cumLayerWeight_succ_sub_castSucc (l : Fin N → ℝ) (α : Fin N) :
    cumLayerWeight l α.succ - cumLayerWeight l α.castSucc = l α := by
  rw [cumLayerWeight_succ, add_sub_cancel_left]

/-- Nonnegative weights yield monotone cumulative weights; positive weights yield strict
monotonicity. -/
theorem cumLayerWeight_mono {l : Fin N → ℝ} (hl : ∀ α, 0 ≤ l α) :
    Monotone (cumLayerWeight l) := fun _ _ hij ↦ Finset.sum_le_sum fun α _ ↦ by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hij) h2
  · exact hl α
  · exact le_rfl

theorem cumLayerWeight_strictMono {l : Fin N → ℝ} (hl : ∀ α, 0 < l α) :
    StrictMono (cumLayerWeight l) := fun i j hij ↦ by
  let α : Fin N := ⟨i, lt_of_lt_of_le hij (Nat.lt_succ_iff.mp j.isLt)⟩
  have h : cumLayerWeight l α.castSucc < cumLayerWeight l α.succ := by
    rw [cumLayerWeight_succ]; linarith [hl α]
  exact h.trans_le (cumLayerWeight_mono (fun β ↦ (hl β).le) hij)

theorem cumLayerWeight_nonneg {l : Fin N → ℝ} (hl : ∀ α, 0 ≤ l α) (k : Fin (N + 1)) :
    0 ≤ cumLayerWeight l k := by simpa using cumLayerWeight_mono hl (Fin.zero_le k)

theorem cumLayerWeight_le_one {l : Fin N → ℝ} (hl : IsLayerWeights l) (k : Fin (N + 1)) :
    cumLayerWeight l k ≤ 1 := by
  simpa [cumLayerWeight_last_of_isLayerWeights hl] using
    cumLayerWeight_mono hl.nonneg (Fin.le_last k)

/-- Vertical interface elevation $z_{k+1/2} = z_b + L_k H$ for $k \in \mathrm{Fin}\,(N + 1)$. -/
def layerInterface (zb H : ℝ) (l : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  zb + cumLayerWeight l k * H

theorem layerInterface_def (zb H : ℝ) (l : Fin N → ℝ) (k : Fin (N + 1)) :
    layerInterface zb H l k = zb + cumLayerWeight l k * H := rfl

@[simp, grind =] theorem layerInterface_zero (zb H : ℝ) (l : Fin N → ℝ) :
    layerInterface zb H l 0 = zb := by simp [layerInterface]

theorem layerInterface_last (zb H : ℝ) {l : Fin N → ℝ} (hl : IsLayerWeights l) :
    layerInterface zb H l (Fin.last N) = zb + H := by
  rw [layerInterface_def, cumLayerWeight_last_of_isLayerWeights hl, one_mul]

theorem layerInterface_succ (zb H : ℝ) (l : Fin N → ℝ) (α : Fin N) :
    layerInterface zb H l α.succ = layerInterface zb H l α.castSucc + l α * H := by
  rw [layerInterface_def, layerInterface_def, cumLayerWeight_succ]; ring

@[simp, grind =] theorem layerInterface_succ_sub_castSucc (zb H : ℝ) (l : Fin N → ℝ) (α : Fin N) :
    layerInterface zb H l α.succ - layerInterface zb H l α.castSucc = l α * H := by
  rw [layerInterface_succ, add_sub_cancel_left]

/-- Monotonicity and bounds of vertical layer interfaces for $H \ge 0$ (strict for $H > 0$). -/
theorem layerInterface_mono (zb : ℝ) {H : ℝ} {l : Fin N → ℝ} (hl : ∀ α, 0 ≤ l α)
    (hH : 0 ≤ H) : Monotone (layerInterface zb H l) := fun _ _ hij ↦ by
  dsimp only [layerInterface]; linarith [mul_le_mul_of_nonneg_right (cumLayerWeight_mono hl hij) hH]

theorem layerInterface_strictMono (zb : ℝ) {H : ℝ} {l : Fin N → ℝ} (hl : ∀ α, 0 < l α)
    (hH : 0 < H) : StrictMono (layerInterface zb H l) := fun _ _ hij ↦ by
  dsimp only [layerInterface]
  linarith [mul_lt_mul_of_pos_right (cumLayerWeight_strictMono hl hij) hH]

theorem layerInterface_castSucc_le_succ (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : ∀ α, 0 ≤ l α) (hH : 0 ≤ H) (α : Fin N) :
    layerInterface zb H l α.castSucc ≤ layerInterface zb H l α.succ :=
  layerInterface_mono zb hl hH (Fin.castSucc_le_succ α)

theorem layerInterface_mem_Icc (zb : ℝ) {H : ℝ} {l : Fin N → ℝ} (hl : IsLayerWeights l)
    (hH : 0 ≤ H) (k : Fin (N + 1)) : layerInterface zb H l k ∈ Set.Icc zb (zb + H) := by
  refine ⟨by simpa using layerInterface_mono zb hl.nonneg hH (Fin.zero_le k), ?_⟩
  simpa [layerInterface_last zb H hl] using layerInterface_mono zb hl.nonneg hH (Fin.le_last k)

/-- Derivative of a moving vertical interface $t \mapsto z_{k+1/2}(t) = z_b(t) + L_k H(t)$. -/
theorem hasDerivAt_layerInterface {zb H : ℝ → ℝ} {t zb' H' : ℝ} (l : Fin N → ℝ)
    (k : Fin (N + 1)) (hzb : HasDerivAt zb zb' t) (hH : HasDerivAt H H' t) :
    HasDerivAt (fun τ ↦ layerInterface (zb τ) (H τ) l k) (zb' + cumLayerWeight l k * H') t :=
  hzb.fun_add (hH.const_mul (cumLayerWeight l k))

/-- Thickness of vertical layer $\alpha$: $h_\alpha = l_\alpha H$. -/
def layerThickness (H : ℝ) (l : Fin N → ℝ) (α : Fin N) : ℝ := l α * H

theorem layerThickness_def (H : ℝ) (l : Fin N → ℝ) (α : Fin N) :
    layerThickness H l α = l α * H := rfl

theorem sum_layerThickness (H : ℝ) {l : Fin N → ℝ} (hl : IsLayerWeights l) :
    ∑ α : Fin N, layerThickness H l α = H := by
  simp only [layerThickness_def]; rw [← Finset.sum_mul, hl.2, one_mul]

theorem layerThickness_nonneg {H : ℝ} {l : Fin N → ℝ} {α : Fin N}
    (hl : 0 ≤ l α) (hH : 0 ≤ H) : 0 ≤ layerThickness H l α := mul_nonneg hl hH

theorem layerThickness_pos {H : ℝ} {l : Fin N → ℝ} {α : Fin N}
    (hl : 0 < l α) (hH : 0 < H) : 0 < layerThickness H l α := mul_pos hl hH

theorem hasDerivAt_layerThickness {H : ℝ → ℝ} {t H' : ℝ} (l : Fin N → ℝ) (α : Fin N)
    (hH : HasDerivAt H H' t) : HasDerivAt (fun τ ↦ layerThickness (H τ) l α) (l α * H') t :=
  hH.const_mul (l α)

/-- Open vertical interval $(z_{\alpha-1/2}, z_{\alpha+1/2})$ corresponding to layer $\alpha$. -/
def layerInterval (zb H : ℝ) (l : Fin N → ℝ) (α : Fin N) : Set ℝ :=
  Set.Ioo (layerInterface zb H l α.castSucc) (layerInterface zb H l α.succ)

theorem layerInterval_def (zb H : ℝ) (l : Fin N → ℝ) (α : Fin N) :
    layerInterval zb H l α =
      Set.Ioo (layerInterface zb H l α.castSucc) (layerInterface zb H l α.succ) := rfl

@[simp, grind =] theorem mem_layerInterval_iff (zb H : ℝ) (l : Fin N → ℝ) (α : Fin N) (z : ℝ) :
    z ∈ layerInterval zb H l α ↔
      layerInterface zb H l α.castSucc < z ∧ z < layerInterface zb H l α.succ := Iff.rfl

theorem measurableSet_layerInterval (zb H : ℝ) (l : Fin N → ℝ) (α : Fin N) :
    MeasurableSet (layerInterval zb H l α) := measurableSet_Ioo

/-- Distinct open vertical layer intervals are disjoint when $l_\alpha \ge 0$ and $H \ge 0$. -/
theorem disjoint_layerInterval (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : ∀ α, 0 ≤ l α) (hH : 0 ≤ H) {α β : Fin N} (hne : α ≠ β) :
    Disjoint (layerInterval zb H l α) (layerInterval zb H l β) := by
  rw [Set.disjoint_left]; intro z hα hβ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hα.2, hβ.1, layerInterface_mono zb hl hH (Fin.succ_le_castSucc_iff.mpr hlt)]
  · linarith [hβ.2, hα.1, layerInterface_mono zb hl hH (Fin.succ_le_castSucc_iff.mpr hgt)]

/-- Pairwise disjointness of open vertical layer intervals when $l_\alpha \ge 0$ and $H \ge 0$. -/
theorem pairwise_disjoint_layerInterval (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : ∀ α, 0 ≤ l α) (hH : 0 ≤ H) :
    Pairwise (fun α β ↦ Disjoint (layerInterval zb H l α) (layerInterval zb H l β)) :=
  fun _ _ hne ↦ disjoint_layerInterval zb hl hH hne

end VerticalLayerPartitions

section GalerkinProjection

open MeasureTheory Set

variable {N : ℕ}

/-- Piecewise-constant vertical Galerkin projection onto the open layers `layerInterval`:
$X^N(z) = \sum_{\alpha=0}^{N-1} \mathbf{1}_{(z_{\alpha-1/2}, z_{\alpha+1/2})}(z)\,X_\alpha$. -/
noncomputable def galerkinProjection (zb H : ℝ) (l : Fin N → ℝ)
    (vals : Fin N → ℝ) (z : ℝ) : ℝ :=
  ∑ α : Fin N, Set.indicator (layerInterval zb H l α) (fun _ ↦ vals α) z

theorem galerkinProjection_def (zb H : ℝ) (l : Fin N → ℝ) (vals : Fin N → ℝ) (z : ℝ) :
    galerkinProjection zb H l vals z =
      ∑ α : Fin N, Set.indicator (layerInterval zb H l α) (fun _ ↦ vals α) z := rfl

@[simp, grind =] theorem galerkinProjection_zero (zb H : ℝ) (l : Fin N → ℝ) (z : ℝ) :
    galerkinProjection zb H l 0 z = 0 := by simp [galerkinProjection]

/-- Additivity and scalar homogeneity of `galerkinProjection` in the layer values. -/
theorem galerkinProjection_add (zb H : ℝ) (l : Fin N → ℝ) (u v : Fin N → ℝ) (z : ℝ) :
    galerkinProjection zb H l (u + v) z =
      galerkinProjection zb H l u z + galerkinProjection zb H l v z := by
  simp only [galerkinProjection_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by by_cases hz : z ∈ layerInterval zb H l α <;> simp [hz]

theorem galerkinProjection_smul (zb H c : ℝ) (l : Fin N → ℝ) (vals : Fin N → ℝ) (z : ℝ) :
    galerkinProjection zb H l (fun α ↦ c * vals α) z = c * galerkinProjection zb H l vals z := by
  simp only [galerkinProjection_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by by_cases hz : z ∈ layerInterval zb H l α <;> simp [hz]

/-- Interior evaluation: on $(z_{\alpha-1/2}, z_{\alpha+1/2})$, `galerkinProjection` equals
`vals α`. -/
theorem galerkinProjection_of_mem (zb : ℝ) {H : ℝ} {l : Fin N → ℝ} (hl : ∀ α, 0 ≤ l α)
    (hH : 0 ≤ H) (vals : Fin N → ℝ) {α : Fin N} {z : ℝ} (hz : z ∈ layerInterval zb H l α) :
    galerkinProjection zb H l vals z = vals α := by
  rw [galerkinProjection_def, Finset.sum_eq_single α]
  · exact Set.indicator_of_mem hz _
  · exact fun β _ hβα ↦ Set.indicator_of_notMem
      (Set.disjoint_right.mp (disjoint_layerInterval zb hl hH hβα) hz) _
  · exact fun h ↦ absurd (Finset.mem_univ α) h

/-- Every piecewise-constant Galerkin projection is interval-integrable on every $[a, b]$. -/
theorem intervalIntegrable_galerkinProjection (zb H : ℝ) (l : Fin N → ℝ) (vals : Fin N → ℝ)
    (a b : ℝ) : IntervalIntegrable (galerkinProjection zb H l vals) volume a b := by
  rw [show galerkinProjection zb H l vals =
      ∑ α : Fin N, Set.indicator (layerInterval zb H l α) (fun _ ↦ vals α) by
    funext z; simp [galerkinProjection_def]]
  exact IntervalIntegrable.sum Finset.univ fun α _ ↦ intervalIntegrable_iff.mpr <|
    (intervalIntegrable_iff.mp intervalIntegrable_const).indicator
      (measurableSet_layerInterval zb H l α)

/-- Partial-layer integral from $z \in [z_{\alpha-1/2}, z_{\alpha+1/2}]$ to $z_{\alpha+1/2}$. -/
theorem intervalIntegral_galerkinProjection_to_upper (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : ∀ α, 0 ≤ l α) (hH : 0 ≤ H) (vals : Fin N → ℝ) (α : Fin N) {z : ℝ}
    (hz : z ∈ Set.Icc (layerInterface zb H l α.castSucc) (layerInterface zb H l α.succ)) :
    (∫ z' in z..layerInterface zb H l α.succ, galerkinProjection zb H l vals z') =
      (layerInterface zb H l α.succ - z) * vals α := by
  have hae : ∀ᵐ z' ∂volume, z' ∈ Set.uIoc z (layerInterface zb H l α.succ) →
      galerkinProjection zb H l vals z' = vals α := by
    filter_upwards [show ∀ᵐ z' ∂volume, z' ≠ layerInterface zb H l α.succ by rw [ae_iff]; simp]
      with z' hz'_ne hz'_mem
    rw [Set.uIoc_of_le hz.2] at hz'_mem
    exact galerkinProjection_of_mem zb hl hH vals
      ⟨lt_of_le_of_lt hz.1 hz'_mem.1, lt_of_le_of_ne hz'_mem.2 hz'_ne⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]

/-- Exact single-layer integral:
$\int_{z_{\alpha-1/2}}^{z_{\alpha+1/2}} X^N(z)\,\mathrm{d}z = l_\alpha H X_\alpha$. -/
theorem intervalIntegral_galerkinProjection_layer (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : ∀ α, 0 ≤ l α) (hH : 0 ≤ H) (vals : Fin N → ℝ) (α : Fin N) :
    (∫ z in layerInterface zb H l α.castSucc..layerInterface zb H l α.succ,
        galerkinProjection zb H l vals z) = l α * H * vals α := by
  rw [intervalIntegral_galerkinProjection_to_upper zb hl hH vals α
      ⟨le_rfl, layerInterface_castSucc_le_succ zb hl hH α⟩, layerInterface_succ_sub_castSucc]

/-- Lower partial column integral from $z_b$ to $z_{k+1/2}$. -/
theorem intervalIntegral_galerkinProjection_lower (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : ∀ α, 0 ≤ l α) (hH : 0 ≤ H) (vals : Fin N → ℝ) (k : Fin (N + 1)) :
    (∫ z in zb..layerInterface zb H l k, galerkinProjection zb H l vals z) =
      ∑ α : Fin N with α.val < k.val, l α * H * vals α := by
  let G : Fin (N + 1) → ℝ := fun j ↦
    ∫ z in zb..layerInterface zb H l j, galerkinProjection zb H l vals z
  have hstep : ∀ α : Fin N, G α.succ - G α.castSucc = l α * H * vals α := fun α ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_galerkinProjection zb H l vals zb (layerInterface zb H l α.castSucc))
      (intervalIntegrable_galerkinProjection zb H l vals
        (layerInterface zb H l α.castSucc) (layerInterface zb H l α.succ))
    have hlay := intervalIntegral_galerkinProjection_layer zb hl hH vals α
    dsimp only [G]; linarith
  calc (∫ z in zb..layerInterface zb H l k, galerkinProjection zb H l vals z) = G k - G 0 := by
        simp [G]
    _ = ∑ α : Fin N with α.val < k.val, (G α.succ - G α.castSucc) :=
        (sum_Iio_fin_succ_sub_castSucc G k).symm
    _ = ∑ α : Fin N with α.val < k.val, l α * H * vals α := Finset.sum_congr rfl fun α _ ↦ hstep α

/-- Full column integral over $[z_b, z_b + H]$ under `IsLayerWeights l` and $H \ge 0$. -/
theorem intervalIntegral_galerkinProjection_full (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : IsLayerWeights l) (hH : 0 ≤ H) (vals : Fin N → ℝ) :
    (∫ z in zb..(zb + H), galerkinProjection zb H l vals z) = ∑ α : Fin N, l α * H * vals α := by
  have h := intervalIntegral_galerkinProjection_lower zb hl.nonneg hH vals (Fin.last N)
  rw [layerInterface_last zb H hl] at h
  rwa [show Finset.univ.filter (fun α : Fin N ↦ α.val < (Fin.last N).val) = Finset.univ by
    ext α; simp] at h

/-- Upper partial column integral from $z_{k+1/2}$ to $z_b + H$. -/
theorem intervalIntegral_galerkinProjection_upper (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : IsLayerWeights l) (hH : 0 ≤ H) (vals : Fin N → ℝ) (k : Fin (N + 1)) :
    (∫ z in layerInterface zb H l k..(zb + H), galerkinProjection zb H l vals z) =
      ∑ α : Fin N with k.val ≤ α.val, l α * H * vals α := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_galerkinProjection zb H l vals zb (layerInterface zb H l k))
    (intervalIntegrable_galerkinProjection zb H l vals (layerInterface zb H l k) (zb + H))
  have hlow := intervalIntegral_galerkinProjection_lower zb hl.nonneg hH vals k
  have hfull := intervalIntegral_galerkinProjection_full zb hl hH vals
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun α : Fin N ↦ α.val < k.val) (fun α ↦ l α * H * vals α)
  rw [show Finset.univ.filter (fun α : Fin N ↦ ¬ α.val < k.val) =
      Finset.univ.filter (fun α : Fin N ↦ k.val ≤ α.val) by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]] at hpart
  linarith

/-- Full column integral of a constant Galerkin profile $X_\alpha \equiv c$ equals $H c$. -/
theorem intervalIntegral_galerkinProjection_const (zb : ℝ) {H : ℝ} {l : Fin N → ℝ}
    (hl : IsLayerWeights l) (hH : 0 ≤ H) (c : ℝ) :
    (∫ z in zb..(zb + H), galerkinProjection zb H l (fun _ ↦ c) z) = H * c := by
  rw [intervalIntegral_galerkinProjection_full zb hl hH]
  simp_rw [mul_assoc]; rw [← Finset.sum_mul, hl.2, one_mul]

end GalerkinProjection

section LeibnizAndVerticalIBP

open MeasureTheory Set Filter Topology

section MovingBoundary

variable {F Ft : ℝ → ℝ → ℝ} {A B δ t₀ : ℝ}
variable (hδ : 0 < δ)
  (hF : ContinuousOn (Function.uncurry F) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
  (hFt : ContinuousOn (Function.uncurry Ft) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc A B))
  (hderiv : ∀ z ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (fun τ ↦ F τ z) (Ft t z) t)
include hδ hF hFt hderiv

/-- Two-sided moving-boundary Leibniz rule in parameter-first `(t, z)` form, delegating directly to
`intervalIntegral.hasDerivAt_integral_of_continuousOn` in
`PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`. -/
theorem hasDerivAt_verticalIntegral {r s : ℝ → ℝ} {r' s' : ℝ}
    (hr_mem : ∀ᶠ t in 𝓝 t₀, r t ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B)
    (hr : HasDerivAt r r' t₀) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ z in (r t)..(s t), F t z)
      (F t₀ (s t₀) * s' - F t₀ (r t₀) * r' + ∫ z in (r t₀)..(s t₀), Ft t₀ z) t₀ :=
  intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := fun z t ↦ F t z) (Ft := fun z t ↦ Ft t z) hδ
    (hF.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩)
    (hFt.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩)
    hderiv hr_mem hs_mem hr hs

/-- Moving-boundary Leibniz rule specialized to a vertical layer
$[z_{\alpha-1/2}(t), z_{\alpha+1/2}(t)]$. -/
theorem hasDerivAt_layerIntegral {N : ℕ} {zb H : ℝ → ℝ} {zb' H' : ℝ} (l : Fin N → ℝ) (α : Fin N)
    (hr_mem : ∀ᶠ t in 𝓝 t₀, layerInterface (zb t) (H t) l α.castSucc ∈ Icc A B)
    (hs_mem : ∀ᶠ t in 𝓝 t₀, layerInterface (zb t) (H t) l α.succ ∈ Icc A B)
    (hzb : HasDerivAt zb zb' t₀) (hH : HasDerivAt H H' t₀) :
    HasDerivAt
      (fun t ↦ ∫ z in layerInterface (zb t) (H t) l α.castSucc..
        layerInterface (zb t) (H t) l α.succ, F t z)
      (F t₀ (layerInterface (zb t₀) (H t₀) l α.succ) * (zb' + cumLayerWeight l α.succ * H') -
        F t₀ (layerInterface (zb t₀) (H t₀) l α.castSucc) *
          (zb' + cumLayerWeight l α.castSucc * H') +
        ∫ z in layerInterface (zb t₀) (H t₀) l α.castSucc..
          layerInterface (zb t₀) (H t₀) l α.succ, Ft t₀ z) t₀ :=
  hasDerivAt_verticalIntegral hδ hF hFt hderiv hr_mem hs_mem
    (hasDerivAt_layerInterface l α.castSucc hzb hH) (hasDerivAt_layerInterface l α.succ hzb hH)

/-- Rearranged Leibniz rule expressing $\int_{r(t_0)}^{s(t_0)} F_t(t_0, z)\,\mathrm{d}z$ via the
total derivative minus boundary-flux terms. -/
theorem integral_deriv_eq_deriv_sub_boundary {r s : ℝ → ℝ} {r' s' : ℝ}
    (hr_mem : ∀ᶠ t in 𝓝 t₀, r t ∈ Icc A B) (hs_mem : ∀ᶠ t in 𝓝 t₀, s t ∈ Icc A B)
    (hr : HasDerivAt r r' t₀) (hs : HasDerivAt s s' t₀) :
    (∫ z in (r t₀)..(s t₀), Ft t₀ z) =
      deriv (fun t ↦ ∫ z in (r t)..(s t), F t z) t₀ - (F t₀ (s t₀) * s' - F t₀ (r t₀) * r') := by
  linarith [(hasDerivAt_verticalIntegral hδ hF hFt hderiv hr_mem hs_mem hr hs).deriv]

end MovingBoundary

/-- Global-continuity specialization of `hasDerivAt_verticalIntegral` with automatic rectangle. -/
theorem hasDerivAt_verticalIntegral_of_continuous {F Ft : ℝ → ℝ → ℝ} {r s : ℝ → ℝ} {t₀ r' s' : ℝ}
    (hF : Continuous (Function.uncurry F)) (hFt : Continuous (Function.uncurry Ft))
    (hderiv : ∀ z t : ℝ, HasDerivAt (fun τ ↦ F τ z) (Ft t z) t)
    (hr : HasDerivAt r r' t₀) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t ↦ ∫ z in (r t)..(s t), F t z)
      (F t₀ (s t₀) * s' - F t₀ (r t₀) * r' + ∫ z in (r t₀)..(s t₀), Ft t₀ z) t₀ := by
  refine hasDerivAt_verticalIntegral (A := min (r t₀) (s t₀) - 1) (B := max (r t₀) (s t₀) + 1)
    (δ := 1) one_pos hF.continuousOn hFt.continuousOn (fun z _ t _ ↦ hderiv z t) ?_ ?_ hr hs
  · exact hr.continuousAt.eventually (Icc_mem_nhds
      (by linarith [min_le_left (r t₀) (s t₀)]) (by linarith [le_max_left (r t₀) (s t₀)]))
  · exact hs.continuousAt.eventually (Icc_mem_nhds
      (by linarith [min_le_right (r t₀) (s t₀)]) (by linarith [le_max_right (r t₀) (s t₀)]))

/-- Standard vertical integration by parts on $[a, b]$ via Mathlib's
`intervalIntegral.integral_mul_deriv_eq_deriv_mul`. -/
theorem intervalIntegral_mul_deriv_eq {f f' g g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ z ∈ uIcc a b, HasDerivAt f (f' z) z) (hg : ∀ z ∈ uIcc a b, HasDerivAt g (g' z) z)
    (hf' : IntervalIntegrable f' volume a b) (hg' : IntervalIntegrable g' volume a b) :
    (∫ z in a..b, f z * g' z) = f b * g b - f a * g a - ∫ z in a..b, f' z * g z :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg hf' hg'

/-- First-moment vertical integration by parts on $[a, b]$:
$\int_a^b z\,g'(z)\,\mathrm{d}z = b\,g(b) - a\,g(a) - \int_a^b g(z)\,\mathrm{d}z$. -/
theorem intervalIntegral_id_mul_deriv_eq {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ z ∈ uIcc a b, HasDerivAt g (g' z) z) (hg' : IntervalIntegrable g' volume a b) :
    (∫ z in a..b, z * g' z) = b * g b - a * g a - ∫ z in a..b, g z := by
  simpa only [one_mul] using intervalIntegral_mul_deriv_eq (f := fun z ↦ z) (f' := fun _ ↦ 1)
    (fun z _ ↦ hasDerivAt_id z) hg intervalIntegrable_const hg'

/-- Exact first vertical moment of a layer $[z_{\alpha-1/2}, z_{\alpha+1/2}]$. -/
theorem intervalIntegral_id_layer {N : ℕ} (zb H : ℝ) (l : Fin N → ℝ) (α : Fin N) :
    (∫ z in layerInterface zb H l α.castSucc..layerInterface zb H l α.succ, z) =
      layerThickness H l α *
        ((layerInterface zb H l α.castSucc + layerInterface zb H l α.succ) / 2) := by
  have hd : ∀ z ∈ uIcc (layerInterface zb H l α.castSucc) (layerInterface zb H l α.succ),
      HasDerivAt (fun x : ℝ ↦ x * x / 2) z z := fun z _ ↦
    (((hasDerivAt_id z).mul (hasDerivAt_id z)).div_const 2).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _),
    layerThickness_def, ← layerInterface_succ_sub_castSucc zb H l α]
  ring

end LeibnizAndVerticalIBP

end NumericalAnalysis.FiniteVolume
