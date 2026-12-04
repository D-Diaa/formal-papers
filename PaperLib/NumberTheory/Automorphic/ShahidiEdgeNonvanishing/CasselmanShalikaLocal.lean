module

public import PaperLib.NumberTheory.Automorphic.ShahidiEdgeNonvanishing.UnramifiedAddChar
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.RootSystem.Defs

/-!
# The Casselman–Shalika Unramified Whittaker Integral and Shahidi's Local Functional Equation

Under standard Lean axioms, building on `UnramifiedAddChar`, this module formalizes the
Casselman–Shalika unramified Whittaker integral formula and Shahidi's local Whittaker functional
equation directly on genuine nonarchimedean local fields `[IsNonarchimedeanLocalField K]`:
big-cell spherical vectors on `SL(2, K)` (`sl2SphericalVector`, `sphericalWhittakerKernel`), the
Jacquet–Casselman–Shalika Euler factor formula, shifted torus dominant-cone vanishing (`m < 0`) and
the geometric Schur sum (`m ≥ 0`), multi-root parabolic level gradings (`sl2RootPairing`,
`b2RootPairing`), Shahidi's unramified local Whittaker functional equation, and ramified-conductor
vanishing sharpness.

## References

* H. Jacquet, *Fonctions de Whittaker associées aux groupes de Chevalley*, Bull. Soc. Math. France
  **95** (1967), 243–309.
* S. G. Gindikin and F. I. Karpelevich, *Plancherel measure for symmetric Riemannian spaces of
  non-positive curvature*, Dokl. Akad. Nauk SSSR **145** (1962), 252–255.
* W. Casselman, *The unramified principal series of $\mathfrak{p}$-adic groups. I*, Compos. Math.
  **40** (1980), 387–406.
* W. Casselman and J. Shalika, *The unramified principal series of $\mathfrak{p}$-adic groups. II*,
  Compos. Math. **41** (1980), 207–231.
* F. Shahidi, *On certain $L$-functions*, Amer. J. Math. **103** (1981), 297–355, §3.
* R. P. Langlands, *Euler Products*, Yale Univ. Press, 1971.

## Main declarations

* `sl2SphericalVector`, `sphericalWhittakerKernel`, `integral_sphericalWhittakerKernel_mul_star`,
  `integral_sphericalWhittakerKernel_shift_nat_eq`, `integral_sl2SphericalVector_torus_nat_eq`
* `IsParabolicLevelGrading`, `unramifiedAdjointLFactor`, `casselmanShalikaDenom`,
  `gindikinKarpelevichScalar`, `shahidi_unramified_whittaker_functional_equation`
* `integral_sphericalWhittakerKernel_eq_zero_of_isConductorOneAddChar`,
  `not_forall_conductorOne_whittaker_eq_eulerDenom`, `exists_casselmanShalika_local_witness`
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal LaurentSeries NNRat NNReal Pointwise WithZero

namespace AutomorphicForm.LanglandsShahidi.CasselmanShalika

/-! ### Big-Cell Spherical Vector on `SL(2, K)` and Exact Jacquet–Whittaker Integral -/

section SL2Whittaker

/-- Long Weyl group element $w_0 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in
\mathrm{SL}_2(K)$. -/
def sl2WeylLong (K : Type*) [CommRing K] : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩

/-- Upper unipotent matrix $n(x) = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(K)$. -/
def sl2Unipotent (K : Type*) [CommRing K] (x : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨Matrix.of ![![1, x], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- Diagonal torus element $a(y) = \begin{pmatrix} y & 0 \\ 0 & y^{-1} \end{pmatrix} \in
\mathrm{SL}_2(K)$. -/
def sl2Torus (K : Type*) [CommRing K] (y : Kˣ) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨Matrix.of ![![(y : K), 0], ![0, ((y⁻¹ : Kˣ) : K)]], by simp [Matrix.det_fin_two]⟩

/-- Upper Borel element $b(y, z) = \begin{pmatrix} y & z \\ 0 & y^{-1} \end{pmatrix} \in
\mathrm{SL}_2(K)$. -/
def sl2UpperBorel (K : Type*) [CommRing K] (y : Kˣ) (z : K) :
    Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨Matrix.of ![![(y : K), z], ![0, ((y⁻¹ : Kˣ) : K)]], by simp [Matrix.det_fin_two]⟩

/-- Iwasawa logarithmic bottom-row height $e_K(g) \in \mathbb{Z}$ on $\mathrm{SL}_2(K)$ satisfying
$\max(|g_{10}|_K, |g_{11}|_K) = q_K^{e_K(g)}$. -/
noncomputable def sl2IwasawaExp (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (g : Matrix.SpecialLinearGroup (Fin 2) K) : ℤ :=
  WithZero.log (max (TauCeti.normalizedValuationWithZero K (g.1 1 0))⁻¹
    (TauCeti.normalizedValuationWithZero K (g.1 1 1))⁻¹)

/-- Normalized spherical principal-series vector $f_{s, \alpha}^\circ(g)$ on $\mathrm{SL}_2(K)$. -/
noncomputable def sl2SphericalVector (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (α s : ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) K) : ℂ :=
  (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ sl2IwasawaExp K g

/-- Big-cell spherical Whittaker kernel $\mathcal{K}_{K, \alpha, s}(x)$ on $K$. -/
noncomputable def sphericalWhittakerKernel (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (α s : ℂ) (x : K) : ℂ :=
  (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^
    (min 0 (WithZero.log (TauCeti.normalizedValuationWithZero K x))).natAbs

private lemma bottom_row_not_both_zero {K : Type*} [Field K]
    (g : Matrix.SpecialLinearGroup (Fin 2) K) (hc : g.1 1 0 = 0) (hd : g.1 1 1 = 0) : False := by
  have hdet := g.2
  rw [Matrix.det_fin_two, hc, hd, mul_zero, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

private lemma sl2_weylLong_unipotent_torus_eq {K : Type*} [Field K] (x : K) (ϖ : Kˣ) (m : ℤ) :
    sl2WeylLong K * sl2Unipotent K x * sl2Torus K (ϖ ^ m) =
      sl2UpperBorel K (ϖ ^ (-m)) 0 *
        (sl2WeylLong K * sl2Unipotent K (((ϖ ^ (-(2 * m)) : Kˣ) : K) * x)) := by
  ext i j
  change ((sl2WeylLong K).1 * (sl2Unipotent K x).1 * (sl2Torus K (ϖ ^ m)).1) i j =
    ((sl2UpperBorel K (ϖ ^ (-m)) 0).1 *
      ((sl2WeylLong K).1 * (sl2Unipotent K (((ϖ ^ (-(2 * m)) : Kˣ) : K) * x)).1)) i j
  have hmul_pow : (ϖ : K) ^ m * (((ϖ : K) ^ (2 * m))⁻¹ * x) = x * (ϖ : K) ^ (-m) := by
    have h := congrArg (Units.val : Kˣ → K)
      (by rw [← zpow_add, show m + -(2 * m) = -m by omega] : ϖ ^ m * ϖ ^ (-(2 * m)) = ϖ ^ (-m))
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, zpow_neg] at h
    rw [← mul_assoc, h, ← zpow_neg, mul_comm]
  fin_cases i
  · fin_cases j
    · simp [sl2WeylLong, sl2Unipotent, sl2Torus, sl2UpperBorel, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [sl2WeylLong, sl2Unipotent, sl2Torus, sl2UpperBorel, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases j
    · simp [sl2WeylLong, sl2Unipotent, sl2Torus, sl2UpperBorel, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [sl2WeylLong, sl2Unipotent, sl2Torus, sl2UpperBorel, Matrix.mul_apply, Fin.sum_univ_two,
        hmul_pow]

private def whittakerShell (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ℕ → Set K
  | 0 => TauCeti.valuationBall K 0
  | k + 1 => TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))

section EquivarianceAndBigCell

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Normalization $f_{s, \alpha}^\circ(1) = 1$ at the identity of $\mathrm{SL}_2(K)$. -/
@[simp]
theorem sl2SphericalVector_one (α s : ℂ) : sl2SphericalVector K α s 1 = 1 := by
  have h10 : ((1 : Matrix.SpecialLinearGroup (Fin 2) K).1 1 0 : K) = 0 := rfl
  have h11 : ((1 : Matrix.SpecialLinearGroup (Fin 2) K).1 1 1 : K) = 1 := rfl
  have hexp : sl2IwasawaExp K 1 = 0 := by
    rw [sl2IwasawaExp, h10, h11, map_zero, inv_zero, map_one, inv_one, max_eq_right zero_le_one,
      WithZero.log_one]
  rw [sl2SphericalVector, hexp, zpow_zero]

/-- Normalization $\mathcal{K}_{K, \alpha, s}(0) = 1$. -/
@[simp]
theorem sphericalWhittakerKernel_zero (α s : ℂ) : sphericalWhittakerKernel K α s 0 = 1 := by
  simp [sphericalWhittakerKernel]

private lemma inv_nvwz_eq_exp_of_ne_zero {x : K} (hx : x ≠ 0) :
    (TauCeti.normalizedValuationWithZero K x)⁻¹ =
      WithZero.exp (-(TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd) := by
  have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
  rw [Units.val_mk0] at hc
  rw [hc, WithZero.exp_neg, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]

private lemma max_bottom_norm_eq_zpow_sl2IwasawaExp (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    max (TauCeti.normalizedAbsoluteValue K (g.1 1 0))
      (TauCeti.normalizedAbsoluteValue K (g.1 1 1)) =
        (Nat.card 𝓀[K] : ℚ≥0) ^ sl2IwasawaExp K g := by
  have hq1 : (1 : ℚ≥0) ≤ Nat.card 𝓀[K] :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).le
  rw [sl2IwasawaExp]
  by_cases hc : g.1 1 0 = 0
  · by_cases hd : g.1 1 1 = 0
    · exact (bottom_row_not_both_zero g hc hd).elim
    · rw [hc, map_zero, map_zero, inv_zero, max_eq_right zero_le, max_eq_right zero_le,
        inv_nvwz_eq_exp_of_ne_zero hd, WithZero.log_exp,
        TauCeti.normalizedAbsoluteValue_apply_ne_zero _ hd]
  · by_cases hd : g.1 1 1 = 0
    · rw [hd, map_zero, map_zero, inv_zero, max_eq_left zero_le, max_eq_left zero_le,
        inv_nvwz_eq_exp_of_ne_zero hc, WithZero.log_exp,
        TauCeti.normalizedAbsoluteValue_apply_ne_zero _ hc]
    · rw [inv_nvwz_eq_exp_of_ne_zero hc, inv_nvwz_eq_exp_of_ne_zero hd,
        TauCeti.normalizedAbsoluteValue_apply_ne_zero _ hc,
        TauCeti.normalizedAbsoluteValue_apply_ne_zero _ hd]
      rcases le_total
        (-(TauCeti.normalizedValuation K (Units.mk0 (g.1 1 0) hc)).toAdd)
        (-(TauCeti.normalizedValuation K (Units.mk0 (g.1 1 1) hd)).toAdd) with hle | hle
      · rw [max_eq_right (WithZero.exp_le_exp.mpr hle), WithZero.log_exp,
          max_eq_right (zpow_le_zpow_right₀ hq1 hle)]
      · rw [max_eq_left (WithZero.exp_le_exp.mpr hle), WithZero.log_exp,
          max_eq_left (zpow_le_zpow_right₀ hq1 hle)]

private lemma max_bottom_norm_mul_le_of_integral (g κ : Matrix.SpecialLinearGroup (Fin 2) K)
    (hκ : ∀ i j : Fin 2, κ.1 i j ∈ 𝒪[K]) :
    max (TauCeti.normalizedAbsoluteValue K ((g * κ).1 1 0))
      (TauCeti.normalizedAbsoluteValue K ((g * κ).1 1 1)) ≤
        max (TauCeti.normalizedAbsoluteValue K (g.1 1 0))
          (TauCeti.normalizedAbsoluteValue K (g.1 1 1)) := by
  have hcol (j : Fin 2) : TauCeti.normalizedAbsoluteValue K ((g * κ).1 1 j) ≤
      max (TauCeti.normalizedAbsoluteValue K (g.1 1 0))
        (TauCeti.normalizedAbsoluteValue K (g.1 1 1)) := by
    have hent : (g * κ).1 1 j = g.1 1 0 * κ.1 0 j + g.1 1 1 * κ.1 1 j := by
      change (g.1 * κ.1) 1 j = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h0j := (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (hκ 0 j)
    have h1j := (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (hκ 1 j)
    rw [hent]
    refine (TauCeti.isNonarchimedean_normalizedAbsoluteValue _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (by positivity) h0j).trans (le_max_left _ _)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (by positivity) h1j).trans (le_max_right _ _)
  exact max_le (hcol 0) (hcol 1)

/-- Right $\mathrm{SL}_2(\mathcal{O}_K)$-invariance of `sl2SphericalVector`. -/
theorem sl2SphericalVector_mul_integral (α s : ℂ) (g κ : Matrix.SpecialLinearGroup (Fin 2) K)
    (hκ : ∀ i j : Fin 2, κ.1 i j ∈ 𝒪[K]) :
    sl2SphericalVector K α s (g * κ) = sl2SphericalVector K α s g := by
  have hκ_inv : ∀ i j : Fin 2, (κ⁻¹).1 i j ∈ 𝒪[K] := by
    have hinv_mat : (κ⁻¹).1 = Matrix.of ![![κ.1 1 1, -κ.1 0 1], ![-κ.1 1 0, κ.1 0 0]] := by
      change κ.1.adjugate = _
      rw [Matrix.adjugate_fin_two]
    intro i j
    rw [hinv_mat]
    fin_cases i
    · fin_cases j
      · exact hκ 1 1
      · exact neg_mem (hκ 0 1)
    · fin_cases j
      · exact neg_mem (hκ 1 0)
      · exact hκ 0 0
  have hle1 := max_bottom_norm_mul_le_of_integral g κ hκ
  have hle2 := max_bottom_norm_mul_le_of_integral (g * κ) κ⁻¹ hκ_inv
  rw [mul_inv_cancel_right] at hle2
  have heq_norm := le_antisymm hle1 hle2
  rw [max_bottom_norm_eq_zpow_sl2IwasawaExp, max_bottom_norm_eq_zpow_sl2IwasawaExp] at heq_norm
  have hq0 : (0 : ℚ≥0) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hq1 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 1 :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).ne'
  rw [sl2SphericalVector, sl2SphericalVector, (zpow_right_inj₀ hq0 hq1).mp heq_norm]

/-- Left upper-Borel equivariance of `sl2SphericalVector` on $\mathrm{SL}_2(K)$. -/
theorem sl2SphericalVector_upperBorel_mul {α : ℂ} (hα : α ≠ 0) (s : ℂ) (y : Kˣ) (z : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    sl2SphericalVector K α s (sl2UpperBorel K y z * g) =
      (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ (TauCeti.normalizedValuation K y).toAdd *
        sl2SphericalVector K α s g := by
  have hb0 : (sl2UpperBorel K y z * g).1 1 0 = ((y⁻¹ : Kˣ) : K) * g.1 1 0 := by
    change ((sl2UpperBorel K y z).1 * g.1) 1 0 = _
    simp [sl2UpperBorel, Matrix.mul_apply, Fin.sum_univ_two]
  have hb1 : (sl2UpperBorel K y z * g).1 1 1 = ((y⁻¹ : Kˣ) : K) * g.1 1 1 := by
    change ((sl2UpperBorel K y z).1 * g.1) 1 1 = _
    simp [sl2UpperBorel, Matrix.mul_apply, Fin.sum_univ_two]
  have hy_abs : TauCeti.normalizedAbsoluteValue K ((y⁻¹ : Kˣ) : K) =
      (Nat.card 𝓀[K] : ℚ≥0) ^ (TauCeti.normalizedValuation K y).toAdd := by
    rw [TauCeti.normalizedAbsoluteValue_coe, map_inv, toAdd_inv, neg_neg]
  have hmax := max_bottom_norm_eq_zpow_sl2IwasawaExp (sl2UpperBorel K y z * g)
  rw [hb0, hb1, map_mul, map_mul, ← mul_max_of_nonneg _ _ (by positivity), hy_abs,
    max_bottom_norm_eq_zpow_sl2IwasawaExp g,
    ← zpow_add₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hmax
  have hq0 : (0 : ℚ≥0) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hq1 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 1 :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K]).ne'
  have hexp := (zpow_right_inj₀ hq0 hq1).mp hmax.symm
  have hbase_ne : α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1)) ≠ 0 :=
    mul_ne_zero hα (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))
  rw [sl2SphericalVector, sl2SphericalVector, hexp, zpow_add₀ hbase_ne]

/-- On $B_K(0) = \mathcal{O}_K$, `sphericalWhittakerKernel` evaluates to $1$. -/
theorem sphericalWhittakerKernel_of_mem_valuationBall_zero (α s : ℂ) {x : K}
    (hx : x ∈ TauCeti.valuationBall K 0) :
    sphericalWhittakerKernel K α s x = 1 := by
  rcases TauCeti.mem_valuationBall_iff.mp hx with rfl | hle
  · exact sphericalWhittakerKernel_zero α s
  · have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hle
      exact WithZero.exp_ne_zero (le_antisymm hle zero_le)
    have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx0)
    rw [Units.val_mk0] at hc
    rw [hc, WithZero.exp_eq_coe_ofAdd, ← ofAdd_toAdd (TauCeti.normalizedValuation K _),
      WithZero.coe_le_coe, Multiplicative.ofAdd_le] at hle
    have hlog : WithZero.log (TauCeti.normalizedValuationWithZero K x) =
        (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd := by
      rw [hc, ← ofAdd_toAdd (TauCeti.normalizedValuation K (Units.mk0 x hx0)),
        ← WithZero.exp_eq_coe_ofAdd, WithZero.log_exp, toAdd_ofAdd]
    rw [sphericalWhittakerKernel, hlog, min_eq_left hle, Int.natAbs_zero, pow_zero]

/-- On $S_K(-k)$ ($k \ge 1$), `sphericalWhittakerKernel` evaluates to $(\alpha q_K^{-(s+1)})^k$. -/
theorem sphericalWhittakerKernel_of_mem_valuationSphere_neg (α s : ℂ) {k : ℕ} (hk : 1 ≤ k)
    {x : K} (hx : x ∈ TauCeti.valuationSphere K (-(k : ℤ))) :
    sphericalWhittakerKernel K α s x =
      (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ k := by
  rw [TauCeti.mem_valuationSphere_iff] at hx
  rw [sphericalWhittakerKernel, hx, WithZero.log_exp,
    min_eq_right (by omega : -(k : ℤ) ≤ 0), Int.natAbs_neg, Int.natAbs_natCast]

/-- Exact big-cell agreement $f_{s, \alpha}^\circ(w_0\,n(x)) = \mathcal{K}_{K, \alpha, s}(x)$ on
$\mathrm{SL}_2(K)$ for all $\alpha, s \in \mathbb{C}$ and $x \in K$. -/
theorem sl2SphericalVector_weylLong_mul_unipotent (α s : ℂ) (x : K) :
    sl2SphericalVector K α s (sl2WeylLong K * sl2Unipotent K x) =
      sphericalWhittakerKernel K α s x := by
  have hc : (sl2WeylLong K * sl2Unipotent K x).1 1 0 = 1 := by
    change ((sl2WeylLong K).1 * (sl2Unipotent K x).1) 1 0 = 1
    simp [sl2WeylLong, sl2Unipotent, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : (sl2WeylLong K * sl2Unipotent K x).1 1 1 = x := by
    change ((sl2WeylLong K).1 * (sl2Unipotent K x).1) 1 1 = x
    simp [sl2WeylLong, sl2Unipotent, Matrix.mul_apply, Fin.sum_univ_two]
  rw [sl2SphericalVector, sl2IwasawaExp, hc, hd, map_one, inv_one]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [sphericalWhittakerKernel]
  · have hxn := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx0)
    rw [Units.val_mk0] at hxn
    set v := (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd
    have hexp_x : TauCeti.normalizedValuationWithZero K x = WithZero.exp v := by
      rw [hxn, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    rw [sphericalWhittakerKernel, hexp_x, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.log_exp]
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left (WithZero.exp_le_exp.mpr (neg_nonpos.mpr hv)), WithZero.log_exp,
        zpow_zero, min_eq_left hv, Int.natAbs_zero, pow_zero]
    · rw [max_eq_right (WithZero.exp_le_exp.mpr (neg_nonneg.mpr hv)), WithZero.log_exp,
        min_eq_right hv, show -v = (v.natAbs : ℤ) by omega, zpow_natCast]

private lemma iUnion_whittakerShell : (⋃ n : ℕ, whittakerShell K n) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  classical
  by_cases hx : x ∈ TauCeti.valuationBall K 0
  · exact ⟨0, hx⟩
  · have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ TauCeti.zero_mem_valuationBall 0)
    set v := (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd
    have hv_neg : v < 0 := by
      by_contra! hv0
      apply hx
      rw [TauCeti.valuationBall_zero, SetLike.mem_coe]
      have hmem := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx0)).mpr
        hv0
      rwa [Units.val_mk0] at hmem
    obtain ⟨k, hk⟩ : ∃ k : ℕ, v.natAbs = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    refine ⟨k + 1, ?_⟩
    change x ∈ TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))
    rw [TauCeti.mem_valuationSphere_iff]
    have hc := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx0)
    rw [Units.val_mk0] at hc
    rw [hc, WithZero.exp_eq_coe_ofAdd, show -((k + 1 : ℕ) : ℤ) = v by omega, ofAdd_toAdd]

private lemma pairwiseDisjoint_whittakerShell :
    Pairwise (Function.onFun Disjoint (whittakerShell K)) := by
  have hnot_ball {k : ℕ} {x : K} (hx : x ∈ TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))) :
      x ∉ TauCeti.valuationBall K 0 := by
    intro hb
    rw [TauCeti.mem_valuationSphere_iff] at hx
    rcases TauCeti.mem_valuationBall_iff.mp hb with rfl | hle
    · rw [map_zero] at hx
      exact WithZero.exp_ne_zero hx.symm
    · rw [hx, WithZero.exp_le_exp] at hle
      omega
  intro m n hmn
  cases m with
  | zero =>
    cases n with
    | zero => exact (hmn rfl).elim
    | succ k => exact disjoint_left.mpr fun _ h0 hk ↦ hnot_ball hk h0
  | succ j =>
    cases n with
    | zero => exact disjoint_left.mpr fun _ hj h0 ↦ hnot_ball hj h0
    | succ k =>
      refine disjoint_left.mpr fun x hj hk ↦ hmn ?_
      change x ∈ TauCeti.valuationSphere K _ at hj hk
      rw [TauCeti.mem_valuationSphere_iff] at hj hk
      have heq := WithZero.exp_injective (hj.symm.trans hk)
      omega

private lemma continuous_sphericalWhittakerKernel (α s : ℂ) :
    Continuous (sphericalWhittakerKernel K α s) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x ∈ whittakerShell K n := by
    have hmem : x ∈ ⋃ m : ℕ, whittakerShell K m := by
      rw [iUnion_whittakerShell]
      exact mem_univ x
    exact mem_iUnion.mp hmem
  cases n with
  | zero =>
    refine (continuousAt_const : ContinuousAt (fun _ : K ↦ sphericalWhittakerKernel K α s x)
      x).congr ?_
    filter_upwards [(isOpen_valuationBall 0).mem_nhds hn] with y hy
    rw [sphericalWhittakerKernel_of_mem_valuationBall_zero α s hy,
      sphericalWhittakerKernel_of_mem_valuationBall_zero α s hn]
  | succ k =>
    have hopen : IsOpen (TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))) := by
      rw [TauCeti.valuationSphere_eq_sdiff]
      exact (isOpen_valuationBall _).sdiff (isCompact_valuationBall _).isClosed
    refine (continuousAt_const : ContinuousAt (fun _ : K ↦ sphericalWhittakerKernel K α s x)
      x).congr ?_
    filter_upwards [hopen.mem_nhds hn] with y hy
    rw [sphericalWhittakerKernel_of_mem_valuationSphere_neg α s (Nat.succ_pos k) hy,
      sphericalWhittakerKernel_of_mem_valuationSphere_neg α s (Nat.succ_pos k) hn]

end EquivarianceAndBigCell

section WhittakerIntegralEvaluation

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma measurableSet_whittakerShell (n : ℕ) : MeasurableSet (whittakerShell K n) := by
  cases n with
  | zero => exact measurableSet_valuationBall 0
  | succ k => exact measurableSet_valuationSphere (-((k + 1 : ℕ) : ℤ))

private lemma hasSum_whittakerShell {F : K → ℂ} (hF : Integrable F (TauCeti.localAddHaar K)) :
    HasSum (fun n : ℕ ↦ ∫ x in whittakerShell K n, F x ∂(TauCeti.localAddHaar K))
      (∫ x : K, F x ∂(TauCeti.localAddHaar K)) := by
  have hint : IntegrableOn F (⋃ n : ℕ, whittakerShell K n) (TauCeti.localAddHaar K) := by
    rw [iUnion_whittakerShell]
    exact hF.integrableOn
  simpa [iUnion_whittakerShell, setIntegral_univ] using
    MeasureTheory.hasSum_integral_iUnion measurableSet_whittakerShell
      pairwiseDisjoint_whittakerShell hint

private lemma localAddHaar_real_valuationSphere_neg (k : ℕ) :
    (TauCeti.localAddHaar K).real (TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))) =
      (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * ((Nat.card 𝓀[K] : ℝ) ^ (k + 1)) := by
  have hinv_le : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos)
  rw [Measure.real, TauCeti.localAddHaar_valuationSphere, neg_neg, zpow_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

private lemma integrable_sphericalWhittakerKernel_mul_unitary {φ : K → ℂ} (hφ_cont : Continuous φ)
    (hφ_norm : ∀ x : K, ‖φ x‖ = 1) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    Integrable (fun x : K ↦ sphericalWhittakerKernel K α s x * φ x) (TauCeti.localAddHaar K) := by
  rw [← integrableOn_univ, ← iUnion_whittakerShell]
  have hcont : Continuous (fun x : K ↦ sphericalWhittakerKernel K α s x * φ x) :=
    (continuous_sphericalWhittakerKernel α s).mul hφ_cont
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hnorm_shell (k : ℕ) {x : K}
      (hx : x ∈ TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))) :
      ‖sphericalWhittakerKernel K α s x * φ x‖ =
        (‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-(s.re + 1))) ^ (k + 1) := by
    rw [norm_mul, hφ_norm x, mul_one,
      sphericalWhittakerKernel_of_mem_valuationSphere_neg α s (Nat.succ_pos k) hx, norm_pow,
      norm_mul, Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re, Complex.add_re,
      Complex.one_re]
  refine integrableOn_iUnion_of_summable_integral_norm (fun n ↦ ?_) ?_
  · cases n with
    | zero => exact integrableOn_valuationBall_of_continuous hcont 0
    | succ k => exact integrableOn_valuationSphere_of_continuous hcont (-((k + 1 : ℕ) : ℤ))
  · have hterm (k : ℕ) :
        ∫ x in whittakerShell K (k + 1),
          ‖sphericalWhittakerKernel K α s x * φ x‖ ∂(TauCeti.localAddHaar K) =
          (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
            ((‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ (k + 1)) := by
      change ∫ x in TauCeti.valuationSphere K _, _ ∂_ = _
      rw [setIntegral_congr_fun (measurableSet_valuationSphere _) (fun x hx ↦ hnorm_shell k hx),
        setIntegral_const, localAddHaar_real_valuationSphere_neg k, smul_eq_mul, mul_assoc]
      congr 1
      rw [← mul_pow]
      congr 1
      rw [show -(s.re + 1) = -s.re + (-1 : ℝ) by ring, Real.rpow_add hq_pos, Real.rpow_neg_one]
      field_simp [hq_pos.ne']
    rw [← summable_nat_add_iff 1]
    simp_rw [hterm, pow_succ]
    have hgeom : Summable (fun k : ℕ ↦ (‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hconv
    exact (hgeom.mul_right (‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re))).mul_left _

private lemma integral_sphericalWhittakerKernel_mul_eq_zero_of_nontrivial_on_ball_zero
    {φ : K → ℂ} (hφ_cont : Continuous φ) (hφ_norm : ∀ x : K, ‖φ x‖ = 1)
    (hφ_add : ∀ x y : K, φ (x + y) = φ x * φ y)
    {y₀ : K} (hy₀_ball0 : y₀ ∈ TauCeti.valuationBall K 0) (hy₀_ne : φ y₀ ≠ 1) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    ∫ x : K, sphericalWhittakerKernel K α s x * φ x ∂(TauCeti.localAddHaar K) = 0 := by
  have hint := integrable_sphericalWhittakerKernel_mul_unitary hφ_cont hφ_norm hconv
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hzero (n : ℕ) (_ : n ∉ (∅ : Finset ℕ)) :
      ∫ x in whittakerShell K n,
        sphericalWhittakerKernel K α s x * φ x ∂(TauCeti.localAddHaar K) = 0 := by
    cases n with
    | zero =>
      change ∫ x in TauCeti.valuationBall K 0, _ ∂_ = 0
      have hcongr : EqOn (fun x : K ↦ sphericalWhittakerKernel K α s x * φ x) φ
          (TauCeti.valuationBall K 0) := fun x hx ↦ by
        dsimp only
        rw [sphericalWhittakerKernel_of_mem_valuationBall_zero α s hx, one_mul]
      rw [setIntegral_congr_fun (measurableSet_valuationBall 0) hcongr]
      refine setIntegral_eq_zero_of_shift_invariant (measurableSet_valuationBall 0)
        (integrableOn_valuationBall_of_continuous hφ_cont 0)
        hφ_add (fun x ↦ ⟨fun h ↦ ?_, fun h ↦ add_mem_valuationBall hy₀_ball0 h⟩) hy₀_ne
      rw [show x = -y₀ + (y₀ + x) by ring]
      exact add_mem_valuationBall (neg_mem_valuationBall hy₀_ball0) h
    | succ k =>
      change ∫ x in TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ)), _ ∂_ = 0
      have hcongr : EqOn (fun x : K ↦ sphericalWhittakerKernel K α s x * φ x)
          (fun x : K ↦ (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ (k + 1) * φ x)
          (TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))) := fun x hx ↦ by
        dsimp only
        rw [sphericalWhittakerKernel_of_mem_valuationSphere_neg α s (Nat.succ_pos k) hx]
      rw [setIntegral_congr_fun (measurableSet_valuationSphere _) hcongr, integral_const_mul]
      have hy₀_lt : TauCeti.normalizedAbsoluteValue K y₀ <
          (Nat.card 𝓀[K] : ℚ≥0) ^ (-(-((k + 1 : ℕ) : ℤ))) := by
        have hle1 : TauCeti.normalizedAbsoluteValue K y₀ ≤ 1 := by
          simpa using (TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hy₀_ball0)
        rw [neg_neg]
        exact hle1.trans_lt (one_lt_zpow₀ hq1 (by omega))
      rw [setIntegral_eq_zero_of_shift_invariant (measurableSet_valuationSphere _)
        (integrableOn_valuationSphere_of_continuous hφ_cont _)
        hφ_add (fun x ↦ shift_mem_valuationSphere_of_lt hy₀_lt) hy₀_ne, mul_zero]
  simpa using (hasSum_whittakerShell hint).unique (hasSum_sum_of_ne_finset_zero hzero)

/-- **Integrability of the Jacquet–Whittaker integrand** whenever
$\|\alpha\|\,q_K^{-\mathrm{Re}(s)} < 1$. -/
theorem integrable_sphericalWhittakerKernel_mul_star {ψ : K → ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    Integrable (fun x : K ↦ sphericalWhittakerKernel K α s x * star (ψ x))
      (TauCeti.localAddHaar K) :=
  integrable_sphericalWhittakerKernel_mul_unitary hψ.star.2.2.1 hψ.star.norm_apply hconv

/-- **Exact nonarchimedean Jacquet–Casselman–Shalika evaluation:** for a conductor-zero character
$\psi$ and $\|\alpha\|\,q_K^{-\mathrm{Re}(s)} < 1$,
$$\int_K \mathcal{K}_{K, \alpha, s}(x)\,\overline{\psi(x)}\,d\mu_K(x) = 1 - \alpha\,q_K^{-(s+1)}.$$
-/
theorem integral_sphericalWhittakerKernel_mul_star {ψ : K → ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    ∫ x : K, sphericalWhittakerKernel K α s x * star (ψ x) ∂(TauCeti.localAddHaar K) =
      1 - α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1)) := by
  have hint := integrable_sphericalWhittakerKernel_mul_star hψ hconv
  have hψ_bar : IsConductorZeroAddChar K (fun x ↦ star (ψ x)) := hψ.star
  have h0 : ∫ x in whittakerShell K 0,
      sphericalWhittakerKernel K α s x * star (ψ x) ∂(TauCeti.localAddHaar K) = 1 := by
    change ∫ x in TauCeti.valuationBall K 0, _ ∂_ = 1
    rw [setIntegral_congr_fun (measurableSet_valuationBall 0) (fun x hx ↦ by
      rw [sphericalWhittakerKernel_of_mem_valuationBall_zero α s hx, one_mul])]
    exact setIntegral_conductorZero_ball_zero hψ_bar
  have h1 : ∫ x in whittakerShell K 1,
      sphericalWhittakerKernel K α s x * star (ψ x) ∂(TauCeti.localAddHaar K) =
      -(α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) := by
    change ∫ x in TauCeti.valuationSphere K (-1), _ ∂_ = _
    have hcongr : EqOn (fun x : K ↦ sphericalWhittakerKernel K α s x * star (ψ x))
        (fun x : K ↦ (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) * star (ψ x))
        (TauCeti.valuationSphere K (-1)) := fun x hx ↦ by
      have hx' : x ∈ TauCeti.valuationSphere K (-((1 : ℕ) : ℤ)) := hx
      dsimp only
      rw [sphericalWhittakerKernel_of_mem_valuationSphere_neg α s le_rfl hx', pow_one]
    rw [setIntegral_congr_fun (measurableSet_valuationSphere (-1)) hcongr,
      integral_const_mul, setIntegral_conductorZero_sphere_neg_one hψ_bar, mul_neg_one]
  have hge2 (n : ℕ) (hn : n ∉ Finset.range 2) :
      ∫ x in whittakerShell K n,
        sphericalWhittakerKernel K α s x * star (ψ x) ∂(TauCeti.localAddHaar K) = 0 := by
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    change ∫ x in TauCeti.valuationSphere K (-((k + 2 : ℕ) : ℤ)), _ ∂_ = 0
    have hcongr : EqOn (fun x : K ↦ sphericalWhittakerKernel K α s x * star (ψ x))
        (fun x : K ↦ (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ (k + 2) * star (ψ x))
        (TauCeti.valuationSphere K (-((k + 2 : ℕ) : ℤ))) := fun x hx ↦ by
      dsimp only
      rw [sphericalWhittakerKernel_of_mem_valuationSphere_neg α s (by omega) hx]
    rw [setIntegral_congr_fun (measurableSet_valuationSphere _) hcongr, integral_const_mul,
      setIntegral_conductorZero_sphere_neg_ge_two hψ_bar (by omega), mul_zero]
  rw [(hasSum_whittakerShell hint).unique (hasSum_sum_of_ne_finset_zero hge2),
    Finset.sum_range_succ, Finset.sum_range_one, h0, h1, sub_eq_add_neg]

/-- **Jacquet–Whittaker integral of the $\mathrm{SL}_2(K)$ spherical vector:**
$\int_K f_{s, \alpha}^\circ(w_0\,n(x))\,\overline{\psi(x)}\,d\mu_K(x) = 1 - \alpha\,q_K^{-(s+1)}$.
-/
theorem integral_sl2SphericalVector_weylLong_unipotent {ψ : K → ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    ∫ x : K, sl2SphericalVector K α s (sl2WeylLong K * sl2Unipotent K x) * star (ψ x)
      ∂(TauCeti.localAddHaar K) = 1 - α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1)) := by
  simp_rw [sl2SphericalVector_weylLong_mul_unipotent]
  exact integral_sphericalWhittakerKernel_mul_star hψ hconv

/-- At $\alpha = 1$ for $\mathrm{Re}(s) > 0$, the Jacquet–Whittaker integral equals
$\zeta_K(s + 1)^{-1}$. -/
theorem integral_sphericalWhittakerKernel_one_eq_inv_localEulerFactor {ψ : K → ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {s : ℂ} (hs : 0 < s.re) :
    ∫ x : K, sphericalWhittakerKernel K 1 s x * star (ψ x) ∂(TauCeti.localAddHaar K) =
      (TauCeti.localEulerFactor K (s + 1))⁻¹ := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hconv : ‖(1 : ℂ)‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1 := by
    rw [norm_one, one_mul]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hs)
  rw [integral_sphericalWhittakerKernel_mul_star hψ hconv, one_mul, TauCeti.localEulerFactor_def,
    inv_inv]

/-! ### Shifted Torus Whittaker Integral: Dominant-Cone Vanishing and Geometric Schur Sum -/

/-- **Dominant-cone support ($m < 0$ vanishing):** for any uniformizer $\varpi \in K^\times$ and
negative integer $m < 0$, $\int_K \mathcal{K}_{K, \alpha, s}(x)\,\overline{\psi(\varpi^m x)}\,
d\mu_K(x) = 0$. -/
theorem integral_sphericalWhittakerKernel_shift_neg_eq_zero {ψ : K → ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) {m : ℤ} (hm : m < 0) :
    ∫ x : K, sphericalWhittakerKernel K α s x * star (ψ (((ϖ ^ m : Kˣ) : K) * x))
      ∂(TauCeti.localAddHaar K) = 0 := by
  let φ : K → ℂ := fun x ↦ star (ψ (((ϖ ^ m : Kˣ) : K) * x))
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hψ.star.2.2.2.2
  let y₀ : K := ((ϖ ^ (-m) : Kˣ) : K) * x₀
  have hy₀_ne : φ y₀ ≠ 1 := by
    have hy₀_val : φ y₀ = star (ψ x₀) := by
      dsimp only [φ, y₀]
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_mul]
    exact hy₀_val ▸ hx₀_ne
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq1 : (1 : ℚ≥0) < Nat.card 𝓀[K] :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hy₀_ball0 : y₀ ∈ TauCeti.valuationBall K 0 := by
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, zpow_one] at hx₀_mem
    have hϖ_abs : TauCeti.normalizedAbsoluteValue K ((ϖ ^ (-m) : Kˣ) : K) =
        (Nat.card 𝓀[K] : ℚ≥0) ^ m := by
      rw [TauCeti.normalizedAbsoluteValue_coe,
        TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd, neg_neg]
    rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero]
    dsimp only [y₀]
    rw [map_mul, hϖ_abs]
    have hprod : (Nat.card 𝓀[K] : ℚ≥0) ^ m * TauCeti.normalizedAbsoluteValue K x₀ ≤
        (Nat.card 𝓀[K] : ℚ≥0) ^ (m + 1) := by
      rw [zpow_add₀ hq0, zpow_one]
      exact mul_le_mul_of_nonneg_left hx₀_mem (by positivity)
    exact hprod.trans (zpow_le_one_of_nonpos₀ hq1.le (by omega))
  refine integral_sphericalWhittakerKernel_mul_eq_zero_of_nontrivial_on_ball_zero (φ := φ)
    (hψ.star.2.2.1.comp (continuous_const.mul continuous_id)) (fun _ ↦ hψ.star.norm_apply _)
    (fun x y ↦ ?_) hy₀_ball0 hy₀_ne hconv
  dsimp only [φ]
  rw [mul_add, hψ.2.1, star_mul']

/-- **Casselman–Shalika geometric/Schur evaluation ($m \ge 0$):** for any uniformizer $\varpi \in
K^\times$ and $m \in \mathbb{N}$,
$$\int_K \mathcal{K}_{K, \alpha, s}(x)\,\overline{\psi(\varpi^m x)}\,d\mu_K(x)
  = \big(1 - \alpha\,q_K^{-(s+1)}\big) \sum_{k=0}^m (\alpha\,q_K^{-s})^k.$$ -/
theorem integral_sphericalWhittakerKernel_shift_nat_eq {ψ : K → ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) (m : ℕ) :
    ∫ x : K, sphericalWhittakerKernel K α s x * star (ψ (((ϖ ^ m : Kˣ) : K) * x))
      ∂(TauCeti.localAddHaar K) =
      (1 - α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) *
        ∑ k ∈ Finset.range (m + 1), (α * (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
  let φ : K → ℂ := fun x ↦ star (ψ (((ϖ ^ m : Kˣ) : K) * x))
  have hψ_bar : IsConductorZeroAddChar K (fun x ↦ star (ψ x)) := hψ.star
  have hφ_cont : Continuous φ := hψ_bar.2.2.1.comp (continuous_const.mul continuous_id)
  have hφ_norm (x : K) : ‖φ x‖ = 1 := hψ_bar.norm_apply _
  have hφ_add (x y : K) : φ (x + y) = φ x * φ y := by
    dsimp only [φ]
    rw [mul_add, hψ.2.1, star_mul']
  have hint := integrable_sphericalWhittakerKernel_mul_unitary hφ_cont hφ_norm hconv
  have hq_c : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq0_q : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq1_q : (1 : ℚ≥0) < Nat.card 𝓀[K] :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hϖm_abs : TauCeti.normalizedAbsoluteValue K ((ϖ ^ m : Kˣ) : K) =
      ((Nat.card 𝓀[K] : ℚ≥0) ^ (m : ℤ))⁻¹ := by
    rw [← zpow_natCast, TauCeti.normalizedAbsoluteValue_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd, zpow_neg]
  set γ : ℂ := α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))
  set β : ℂ := α * (Nat.card 𝓀[K] : ℂ) ^ (-s)
  have hqγ : (Nat.card 𝓀[K] : ℂ) * γ = β := by
    dsimp only [γ, β]
    rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hq_c, Complex.cpow_neg_one]
    field_simp [hq_c]
  have hshell0 : ∫ x in whittakerShell K 0,
      sphericalWhittakerKernel K α s x * φ x ∂(TauCeti.localAddHaar K) = 1 := by
    change ∫ x in TauCeti.valuationBall K 0, _ ∂_ = 1
    have hcongr : EqOn (fun x : K ↦ sphericalWhittakerKernel K α s x * φ x) (fun _ : K ↦ (1 : ℂ))
        (TauCeti.valuationBall K 0) := fun x hx ↦ by
      have hmx : ((ϖ ^ m : Kˣ) : K) * x ∈ TauCeti.valuationBall K 0 := by
        rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero] at hx ⊢
        have hle1 : ((Nat.card 𝓀[K] : ℚ≥0) ^ (m : ℤ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_zpow₀ hq1_q.le (Int.natCast_nonneg m))
        rw [map_mul, hϖm_abs]
        exact (mul_le_of_le_one_left (by positivity) hle1).trans hx
      dsimp only
      rw [sphericalWhittakerKernel_of_mem_valuationBall_zero α s hx, one_mul]
      exact hψ_bar.2.2.2.1 _ hmx
    rw [setIntegral_congr_fun (measurableSet_valuationBall 0) hcongr, setIntegral_const,
      Measure.real, TauCeti.valuationBall_zero, TauCeti.localAddHaar_integer, ENNReal.toReal_one,
      one_smul]
  have hshell_le (k : ℕ) (hk : k + 1 ≤ m) :
      ∫ x in whittakerShell K (k + 1),
        sphericalWhittakerKernel K α s x * φ x ∂(TauCeti.localAddHaar K) =
        (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * β ^ (k + 1) := by
    change ∫ x in TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ)), _ ∂_ = _
    have hcongr : EqOn (fun x : K ↦ sphericalWhittakerKernel K α s x * φ x)
        (fun _ : K ↦ γ ^ (k + 1)) (TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))) :=
      fun x hx ↦ by
        have hmx : ((ϖ ^ m : Kˣ) : K) * x ∈ TauCeti.valuationBall K 0 := by
          rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, neg_neg] at hx
          rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero,
            map_mul, hϖm_abs, hx, ← zpow_neg, ← zpow_add₀ hq0_q]
          exact zpow_le_one_of_nonpos₀ hq1_q.le (by omega)
        dsimp only [γ]
        rw [sphericalWhittakerKernel_of_mem_valuationSphere_neg α s (Nat.succ_pos k) hx]
        have hφ1 : φ x = 1 := hψ_bar.2.2.2.1 _ hmx
        rw [hφ1, mul_one]
    rw [setIntegral_congr_fun (measurableSet_valuationSphere _) hcongr, setIntegral_const,
      localAddHaar_real_valuationSphere_neg k, ← Complex.coe_smul]
    push_cast
    rw [smul_eq_mul, mul_assoc]
    congr 1
    rw [← mul_pow, hqγ]
  have hshell_crit :
      ∫ x in whittakerShell K (m + 1),
        sphericalWhittakerKernel K α s x * φ x ∂(TauCeti.localAddHaar K) =
        -(Nat.card 𝓀[K] : ℂ)⁻¹ * β ^ (m + 1) := by
    change ∫ x in TauCeti.valuationSphere K (-((m + 1 : ℕ) : ℤ)), _ ∂_ = _
    have hcongr : EqOn (fun x : K ↦ sphericalWhittakerKernel K α s x * φ x)
        (fun x : K ↦ γ ^ (m + 1) * φ x) (TauCeti.valuationSphere K (-((m + 1 : ℕ) : ℤ))) :=
      fun x hx ↦ by
        dsimp only [γ]
        rw [sphericalWhittakerKernel_of_mem_valuationSphere_neg α s (Nat.succ_pos m) hx]
    rw [setIntegral_congr_fun (measurableSet_valuationSphere _) hcongr, integral_const_mul,
      setIntegral_conductorZero_sphere_pow_mul hψ_bar hϖ m]
    have hβ_pow : β ^ (m + 1) = (Nat.card 𝓀[K] : ℂ) ^ (m + 1) * γ ^ (m + 1) := by
      rw [← hqγ, mul_pow]
    rw [hβ_pow, pow_succ (Nat.card 𝓀[K] : ℂ) m]
    field_simp [hq_c]
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hψ_bar.2.2.2.2
  let y₀ : K := ((ϖ ^ (-(m : ℤ)) : Kˣ) : K) * x₀
  have hy₀_ne : φ y₀ ≠ 1 := by
    have hy₀_val : φ y₀ = star (ψ x₀) := by
      dsimp only [φ, y₀]
      rw [← zpow_natCast, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_mul]
    exact hy₀_val ▸ hx₀_ne
  have hshell_gt (n : ℕ) (hn : n ∉ Finset.range (m + 2)) :
      ∫ x in whittakerShell K n,
        sphericalWhittakerKernel K α s x * φ x ∂(TauCeti.localAddHaar K) = 0 := by
    rw [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
    change ∫ x in TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ)), _ ∂_ = 0
    have hcongr : EqOn (fun x : K ↦ sphericalWhittakerKernel K α s x * φ x)
        (fun x : K ↦ γ ^ (k + 1) * φ x) (TauCeti.valuationSphere K (-((k + 1 : ℕ) : ℤ))) :=
      fun x hx ↦ by
        dsimp only [γ]
        rw [sphericalWhittakerKernel_of_mem_valuationSphere_neg α s (Nat.succ_pos k) hx]
    rw [setIntegral_congr_fun (measurableSet_valuationSphere _) hcongr, integral_const_mul]
    have hy₀_lt : TauCeti.normalizedAbsoluteValue K y₀ <
        (Nat.card 𝓀[K] : ℚ≥0) ^ (-(-((k + 1 : ℕ) : ℤ))) := by
      rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg, zpow_one] at hx₀_mem
      have hϖ_abs : TauCeti.normalizedAbsoluteValue K ((ϖ ^ (-(m : ℤ)) : Kˣ) : K) =
          (Nat.card 𝓀[K] : ℚ≥0) ^ (m : ℤ) := by
        rw [TauCeti.normalizedAbsoluteValue_coe,
          TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd, neg_neg]
      have hy₀_le : TauCeti.normalizedAbsoluteValue K y₀ ≤
          (Nat.card 𝓀[K] : ℚ≥0) ^ ((m + 1 : ℕ) : ℤ) := by
        dsimp only [y₀]
        rw [map_mul, hϖ_abs, Nat.cast_add, Nat.cast_one, zpow_add₀ hq0_q, zpow_one]
        exact mul_le_mul_of_nonneg_left hx₀_mem (by positivity)
      rw [neg_neg]
      exact hy₀_le.trans_lt (zpow_lt_zpow_right₀ hq1_q (by omega))
    rw [setIntegral_eq_zero_of_shift_invariant (measurableSet_valuationSphere _)
      (integrableOn_valuationSphere_of_continuous hφ_cont _)
      hφ_add (fun x ↦ shift_mem_valuationSphere_of_lt hy₀_lt) hy₀_ne, mul_zero]
  rw [(hasSum_whittakerShell hint).unique (hasSum_sum_of_ne_finset_zero hshell_gt),
    show m + 2 = (m + 1) + 1 from rfl, Finset.sum_range_succ, hshell_crit,
    Finset.sum_range_succ', hshell0]
  have hmid : (∑ k ∈ Finset.range m, ∫ x in whittakerShell K (k + 1),
      sphericalWhittakerKernel K α s x * φ x ∂(TauCeti.localAddHaar K)) =
      ∑ k ∈ Finset.range m, (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * β ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ hshell_le k ?_
    rw [Finset.mem_range] at hk
    omega
  rw [hmid]
  have hγ_inv : γ = (Nat.card 𝓀[K] : ℂ)⁻¹ * β := by
    rw [← hqγ, inv_mul_cancel_left₀ hq_c]
  change (∑ k ∈ Finset.range m, (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * β ^ (k + 1) + 1) +
      -(Nat.card 𝓀[K] : ℂ)⁻¹ * β ^ (m + 1) =
    (1 - γ) * ∑ k ∈ Finset.range (m + 1), β ^ k
  rw [hγ_inv]
  have htel (r : ℕ) :
      (∑ k ∈ Finset.range r, (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * β ^ (k + 1) + 1) +
        -(Nat.card 𝓀[K] : ℂ)⁻¹ * β ^ (r + 1) =
      (1 - (Nat.card 𝓀[K] : ℂ)⁻¹ * β) * ∑ k ∈ Finset.range (r + 1), β ^ k := by
    induction r with
    | zero =>
      simp
      ring
    | succ r ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (r + 1)]
      linear_combination ih
  exact htel m

private lemma integral_sl2SphericalVector_torus_eq_shift {ψ : K → ℂ}
    {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {α : ℂ} (hα : α ≠ 0) (s : ℂ)
    (m : ℤ) :
    ∫ x : K,
      sl2SphericalVector K α s (sl2WeylLong K * sl2Unipotent K x * sl2Torus K (ϖ ^ m)) *
        star (ψ x) ∂(TauCeti.localAddHaar K) =
      ((α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ (-m) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-(2 * m : ℤ)))) *
        ∫ u : K, sphericalWhittakerKernel K α s u *
          star (ψ (((ϖ ^ (2 * m) : Kˣ) : K) * u)) ∂(TauCeti.localAddHaar K) := by
  have hpt (x : K) :
      sl2SphericalVector K α s (sl2WeylLong K * sl2Unipotent K x * sl2Torus K (ϖ ^ m)) =
        (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ (-m) *
          sphericalWhittakerKernel K α s (((ϖ ^ (-(2 * m)) : Kˣ) : K) * x) := by
    rw [sl2_weylLong_unipotent_torus_eq, sl2SphericalVector_upperBorel_mul hα,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd,
      sl2SphericalVector_weylLong_mul_unipotent]
  simp_rw [hpt, mul_assoc]
  rw [integral_const_mul]
  congr 1
  let v : Kˣ := ϖ ^ (-(2 * m))
  let e : K ≃ₜ K := Homeomorph.smulOfNeZero (v : K) v.ne_zero
  have hfun (x : K) : sphericalWhittakerKernel K α s (((ϖ ^ (-(2 * m)) : Kˣ) : K) * x) *
      star (ψ x) =
      sphericalWhittakerKernel K α s (e x) *
        star (ψ (((ϖ ^ (2 * m) : Kˣ) : K) * e x)) := by
    change _ = sphericalWhittakerKernel K α s ((v : K) * x) *
      star (ψ (((ϖ ^ (2 * m) : Kˣ) : K) * ((v : K) * x)))
    dsimp only [v]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_mul]
  simp_rw [hfun]
  rw [← e.measurableEmbedding.integral_map
      (fun u ↦ sphericalWhittakerKernel K α s u * star (ψ (((ϖ ^ (2 * m) : Kˣ) : K) * u))),
    map_smul_localAddHaar_eq v, integral_smul_measure, ← Complex.coe_smul, smul_eq_mul]
  congr 1
  have hv_abs : TauCeti.normalizedAbsoluteValue K ((v⁻¹ : Kˣ) : K) =
      (Nat.card 𝓀[K] : ℚ≥0) ^ (-(2 * m)) := by
    dsimp only [v]
    rw [← zpow_neg, neg_neg, TauCeti.normalizedAbsoluteValue_coe,
      TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
  change (((((TauCeti.normalizedAbsoluteValue K ((v⁻¹ : Kˣ) : K) : ℚ≥0) : ℝ≥0) : ℝ≥0∞).toReal :
    ℝ) : ℂ) = _
  rw [ENNReal.coe_toReal, hv_abs, NNRat.cast_zpow, NNRat.cast_natCast]
  cases -(2 * m) with
  | ofNat k =>
    simp [zpow_natCast]
  | negSucc k =>
    simp [zpow_negSucc]

/-- **Right torus translate vanishing on $\mathrm{SL}_2(K)$ for $m < 0$.** -/
theorem integral_sl2SphericalVector_torus_neg_eq_zero {ψ : K → ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {α : ℂ} (hα : α ≠ 0) {s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) {m : ℤ} (hm : m < 0) :
    ∫ x : K,
      sl2SphericalVector K α s (sl2WeylLong K * sl2Unipotent K x * sl2Torus K (ϖ ^ m)) *
        star (ψ x) ∂(TauCeti.localAddHaar K) = 0 := by
  rw [integral_sl2SphericalVector_torus_eq_shift hϖ hα s m,
    integral_sphericalWhittakerKernel_shift_neg_eq_zero hψ hϖ hconv (by omega : 2 * m < 0),
    mul_zero]

/-- **Right torus translate Casselman–Shalika formula on $\mathrm{SL}_2(K)$ for $m \ge 0$.** -/
theorem integral_sl2SphericalVector_torus_nat_eq {ψ : K → ℂ}
    (hψ : IsConductorZeroAddChar K ψ) {ϖ : Kˣ}
    (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1) {α : ℂ} (hα : α ≠ 0) {s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) (m : ℕ) :
    ∫ x : K,
      sl2SphericalVector K α s (sl2WeylLong K * sl2Unipotent K x * sl2Torus K (ϖ ^ (m : ℤ))) *
        star (ψ x) ∂(TauCeti.localAddHaar K) =
      (α⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ (s - 1)) ^ m *
        (1 - α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) *
        ∑ k ∈ Finset.range (2 * m + 1), (α * (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
  have hq_c : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcast_2m : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by omega
  rw [integral_sl2SphericalVector_torus_eq_shift hϖ hα s (m : ℤ), hcast_2m, zpow_natCast,
    integral_sphericalWhittakerKernel_shift_nat_eq hψ hϖ hconv (2 * m), ← mul_assoc]
  congr 2
  have hq2 : (Nat.card 𝓀[K] : ℂ) ^ (-(((2 * m : ℕ) : ℤ))) =
      ((Nat.card 𝓀[K] : ℂ) ^ (-2 : ℤ)) ^ m := by
    rw [show (-(((2 * m : ℕ) : ℤ))) = (-2 : ℤ) * (m : ℤ) by omega, zpow_mul, zpow_natCast]
  rw [zpow_neg, zpow_natCast, ← inv_pow, hq2, ← mul_pow]
  refine congrArg (· ^ m) ?_
  have hinv_cpow : ((Nat.card 𝓀[K] : ℂ) ^ (-(s + 1)))⁻¹ = (Nat.card 𝓀[K] : ℂ) ^ (s + 1) := by
    rw [← Complex.cpow_neg, neg_neg]
  have hneg2 : (Nat.card 𝓀[K] : ℂ) ^ (-2 : ℤ) = (Nat.card 𝓀[K] : ℂ) ^ (-(2 : ℂ)) := by
    rw [← Complex.cpow_intCast]
    push_cast
    rfl
  rw [mul_inv_rev, mul_comm _ α⁻¹, mul_assoc, hinv_cpow, hneg2, ← Complex.cpow_add _ _ hq_c]
  refine congrArg (α⁻¹ * (Nat.card 𝓀[K] : ℂ) ^ ·) ?_
  ring

end WhittakerIntegralEvaluation

end SL2Whittaker

/-! ### Higher-Rank Casselman–Shalika Denominator & Shahidi's Local Functional Equation -/

section MultiRootShahidi

/-- The $j$-th level root fiber $\Sigma_j = \{\beta \in \Phi^+ \setminus \Phi_M^+ \mid
\langle \tilde{\alpha}, \beta^\vee \rangle = j\}$. -/
def parabolicLevelFiber {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (Φpos ΦMpos : Finset ι) (αtilde : M) (j : ℕ) : Finset ι :=
  (Φpos \ ΦMpos).filter fun β ↦ P.toLinearMap αtilde (P.coroot β) = (j : ℤ)

/-- Parabolic level-grading condition $1 \le \langle \tilde{\alpha}, \beta^\vee \rangle \le m$ on
all unipotent-radical positive roots $\beta \in \Phi^+ \setminus \Phi_M^+$. -/
def IsParabolicLevelGrading {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (Φpos ΦMpos : Finset ι) (αtilde : M) (m : ℕ) : Prop :=
  ∀ β ∈ Φpos \ ΦMpos,
    1 ≤ P.toLinearMap αtilde (P.coroot β) ∧ P.toLinearMap αtilde (P.coroot β) ≤ (m : ℤ)

/-- Definitional formula for `IsParabolicLevelGrading`. -/
theorem isParabolicLevelGrading_def {ι M N : Type*} [DecidableEq ι] [AddCommGroup M]
    [AddCommGroup N] (P : RootPairing ι ℤ M N) (Φpos ΦMpos : Finset ι) (αtilde : M) (m : ℕ) :
    IsParabolicLevelGrading P Φpos ΦMpos αtilde m =
      (∀ β ∈ Φpos \ ΦMpos,
        1 ≤ P.toLinearMap αtilde (P.coroot β) ∧
          P.toLinearMap αtilde (P.coroot β) ≤ (m : ℤ)) := rfl

/-- Characterization of `IsParabolicLevelGrading`. -/
@[simp]
theorem isParabolicLevelGrading_iff {ι M N : Type*} [DecidableEq ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} {Φpos ΦMpos : Finset ι} {αtilde : M} {m : ℕ} :
    IsParabolicLevelGrading P Φpos ΦMpos αtilde m ↔
      ∀ β ∈ Φpos \ ΦMpos,
        1 ≤ P.toLinearMap αtilde (P.coroot β) ∧
          P.toLinearMap αtilde (P.coroot β) ≤ (m : ℤ) := Iff.rfl

/-- Unramified Langlands–Shahidi local $L$-factor $L_K(z, \chi, r_j)$ for the $j$-th level. -/
noncomputable def unramifiedAdjointLFactor (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι M N : Type*} [DecidableEq ι]
    [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (Φpos ΦMpos : Finset ι)
    (αtilde : M) (χ : ι → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  ∏ β ∈ parabolicLevelFiber P Φpos ΦMpos αtilde j,
    (1 - χ β * (Nat.card 𝓀[K] : ℂ) ^ (-z))⁻¹

/-- Multi-root Casselman–Shalika unramified Whittaker denominator at $g = 1$. -/
noncomputable def casselmanShalikaDenom (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι M N : Type*} [DecidableEq ι]
    [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (Φpos ΦMpos : Finset ι)
    (αtilde : M) (χ : ι → ℂ) (s : ℂ) : ℂ :=
  ∏ β ∈ Φpos \ ΦMpos,
    (1 - χ β * (Nat.card 𝓀[K] : ℂ) ^ (-(1 + s * (P.toLinearMap αtilde (P.coroot β) : ℂ))))

/-- Multi-root unramified Gindikin–Karpelevich intertwining scalar. -/
noncomputable def gindikinKarpelevichScalar (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι M N : Type*} [DecidableEq ι]
    [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) (Φpos ΦMpos : Finset ι)
    (αtilde : M) (χ : ι → ℂ) (s : ℂ) : ℂ :=
  ∏ β ∈ Φpos \ ΦMpos,
    (1 - χ β * (Nat.card 𝓀[K] : ℂ) ^ (-(1 + s * (P.toLinearMap αtilde (P.coroot β) : ℂ)))) /
      (1 - χ β * (Nat.card 𝓀[K] : ℂ) ^ (-(s * (P.toLinearMap αtilde (P.coroot β) : ℂ))))

section ConcreteRootPairings

/-- Canonical $\mathbb{Z}$-bilinear dot product pairing on $\mathbb{Z}^d$. -/
def stdDotLinear (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) →ₗ[ℤ] ℤ where
  toFun v :=
    { toFun := fun w ↦ ∑ i : Fin d, v i * w i
      map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [mul_left_comm, Finset.mul_sum] }
  map_add' v₁ v₂ := by
    ext w
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext w
    simp [mul_assoc, Finset.mul_sum]

/-- `stdDotLinear d` is a unimodular perfect pairing over $\mathbb{Z}$. -/
lemma isPerfPair_stdDotLinear (d : ℕ) : (stdDotLinear d).IsPerfPair := by
  have hbij : Function.Bijective (stdDotLinear d) := by
    refine ⟨fun v₁ v₂ h ↦ ?_, fun φ ↦ ?_⟩
    · ext i
      have hi := LinearMap.congr_fun h (Pi.single i 1)
      simpa [stdDotLinear, Pi.single_apply] using hi
    · refine ⟨fun i ↦ φ (Pi.single i 1), ?_⟩
      ext i
      simp [stdDotLinear, Pi.single_apply]
  have hflip : (stdDotLinear d).flip = stdDotLinear d := by
    ext i j
    simp [stdDotLinear, mul_comm]
  exact ⟨hbij, hflip ▸ hbij⟩

/-- Concrete rank-$1$ integral root pairing of $\mathrm{SL}_2$ on $\mathbb{Z}^1$. -/
def sl2RootPairing : RootPairing Bool ℤ (Fin 1 → ℤ) (Fin 1 → ℤ) where
  toLinearMap := stdDotLinear 1
  isPerfPair_toLinearMap := isPerfPair_stdDotLinear 1
  root :=
    { toFun := fun b ↦ if b then ![2] else ![-2]
      inj' := fun a b h ↦ by
        have h0 := congrFun h 0
        revert a b h0
        decide }
  coroot :=
    { toFun := fun b ↦ if b then ![1] else ![-1]
      inj' := fun a b h ↦ by
        have h0 := congrFun h 0
        revert a b h0
        decide }
  root_coroot_two b := by
    revert b
    decide
  reflectionPerm _ :=
    { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  reflectionPerm_root a b := by
    ext i
    fin_cases i
    revert a b
    decide
  reflectionPerm_coroot a b := by
    ext i
    fin_cases i
    revert a b
    decide

/-- Index type of the $8$ roots of $B_2$ in $\mathbb{Z}^2$ of squared norm $1$ or $2$. -/
abbrev B2Root : Type :=
  {v : Fin 2 → ℤ // v 0 ^ 2 + v 1 ^ 2 = 1 ∨ v 0 ^ 2 + v 1 ^ 2 = 2}

/-- Coroot vector $(3 - \|u\|^2) u$ ($2 u$ for short roots, $u$ for long roots) on `B2Root`. -/
def b2CorootVec (u : B2Root) : Fin 2 → ℤ :=
  (3 - (u.1 0 ^ 2 + u.1 1 ^ 2)) • u.1

/-- Every $B_2$ root pairs with its coroot to $2$. -/
lemma b2_dot_coroot_self (u : B2Root) :
    stdDotLinear 2 u.1 (b2CorootVec u) = 2 := by
  dsimp only [b2CorootVec, stdDotLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_two]
  simp only [Pi.smul_apply, smul_eq_mul]
  have h0 : (u.1 0 ^ 2 + u.1 1 ^ 2 - 1) * (u.1 0 ^ 2 + u.1 1 ^ 2 - 2) = 0 := by
    rcases u.2 with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  linear_combination -h0

/-- Reflections in $B_2$ preserve Euclidean squared norm. -/
lemma b2_reflect_mem (u v : B2Root) :
    (v.1 - stdDotLinear 2 v.1 (b2CorootVec u) • u.1) 0 ^ 2 +
      (v.1 - stdDotLinear 2 v.1 (b2CorootVec u) • u.1) 1 ^ 2 =
      v.1 0 ^ 2 + v.1 1 ^ 2 := by
  dsimp only [b2CorootVec, stdDotLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_two]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : (u.1 0 ^ 2 + u.1 1 ^ 2 - 1) * (u.1 0 ^ 2 + u.1 1 ^ 2 - 2) = 0 := by
    rcases u.2 with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  linear_combination -(3 - (u.1 0 ^ 2 + u.1 1 ^ 2)) * (v.1 0 * u.1 0 + v.1 1 * u.1 1) ^ 2 * h0

/-- Weyl reflection map on `B2Root`. -/
def b2Reflect (u v : B2Root) : B2Root :=
  ⟨v.1 - stdDotLinear 2 v.1 (b2CorootVec u) • u.1, by
    rw [b2_reflect_mem u v]
    exact v.2⟩

/-- Every Weyl reflection on `B2Root` is involutive. -/
lemma b2Reflect_involutive (u : B2Root) : Function.Involutive (b2Reflect u) := by
  intro v
  apply Subtype.ext
  change (v.1 - stdDotLinear 2 v.1 (b2CorootVec u) • u.1) -
    stdDotLinear 2 (v.1 - stdDotLinear 2 v.1 (b2CorootVec u) • u.1) (b2CorootVec u) • u.1 = v.1
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, b2_dot_coroot_self u,
    smul_eq_mul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Concrete rank-$2$ integral root pairing of type $B_2$ ($\mathrm{SO}_5 / \mathrm{Sp}_4$) on
$\mathbb{Z}^2$. -/
def b2RootPairing : RootPairing B2Root ℤ (Fin 2 → ℤ) (Fin 2 → ℤ) where
  toLinearMap := stdDotLinear 2
  isPerfPair_toLinearMap := isPerfPair_stdDotLinear 2
  root := ⟨Subtype.val, Subtype.val_injective⟩
  coroot :=
    { toFun := b2CorootVec
      inj' := fun u v huv ↦ by
        apply Subtype.ext
        have hsq : (b2CorootVec u) 0 ^ 2 + (b2CorootVec u) 1 ^ 2 =
            (b2CorootVec v) 0 ^ 2 + (b2CorootVec v) 1 ^ 2 := by rw [huv]
        dsimp only [b2CorootVec] at huv hsq
        simp only [Pi.smul_apply, smul_eq_mul] at hsq
        have hcalc (x : Fin 2 → ℤ) :
            ((3 - (x 0 ^ 2 + x 1 ^ 2)) * x 0) ^ 2 + ((3 - (x 0 ^ 2 + x 1 ^ 2)) * x 1) ^ 2 =
              (3 - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        rw [hcalc u.1, hcalc v.1] at hsq
        have hnorm : u.1 0 ^ 2 + u.1 1 ^ 2 = v.1 0 ^ 2 + v.1 1 ^ 2 := by
          rcases u.2 with hu | hu
          · rcases v.2 with hv | hv
            · exact hu.trans hv.symm
            · rw [hu, hv] at hsq
              norm_num at hsq
          · rcases v.2 with hv | hv
            · rw [hu, hv] at hsq
              norm_num at hsq
            · exact hu.trans hv.symm
        have hne : (3 : ℤ) - (u.1 0 ^ 2 + u.1 1 ^ 2) ≠ 0 := by
          rcases u.2 with hu | hu
          · omega
          · omega
        ext i
        have hi := congrFun huv i
        simp only [Pi.smul_apply, smul_eq_mul, ← hnorm] at hi
        exact mul_left_cancel₀ hne hi }
  root_coroot_two := b2_dot_coroot_self
  reflectionPerm u := (b2Reflect_involutive u).toPerm
  reflectionPerm_root _ _ := rfl
  reflectionPerm_coroot u v := by
    change b2CorootVec v - stdDotLinear 2 u.1 (b2CorootVec v) • b2CorootVec u =
      (3 - ((v.1 - stdDotLinear 2 v.1 (b2CorootVec u) • u.1) 0 ^ 2 +
        (v.1 - stdDotLinear 2 v.1 (b2CorootVec u) • u.1) 1 ^ 2)) •
        (v.1 - stdDotLinear 2 v.1 (b2CorootVec u) • u.1)
    rw [b2_reflect_mem u v]
    dsimp only [b2CorootVec, stdDotLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Long simple root $\alpha_1 = (1, -1)$ of $B_2$. -/
def b2RootAlpha1 : B2Root := ⟨![1, -1], Or.inr (by decide)⟩

/-- Short simple root $\alpha_2 = (0, 1)$ of $B_2$ spanning $\Phi_M^+$. -/
def b2RootAlpha2 : B2Root := ⟨![0, 1], Or.inl (by decide)⟩

/-- Short positive root $\alpha_1 + \alpha_2 = (1, 0)$ of $B_2$ (level $j = 2$). -/
def b2RootSum : B2Root := ⟨![1, 0], Or.inl (by decide)⟩

/-- Long positive root $\alpha_1 + 2\alpha_2 = (1, 1)$ of $B_2$ (level $j = 1$). -/
def b2RootLong : B2Root := ⟨![1, 1], Or.inr (by decide)⟩

/-- Positive root set $\Phi^+ = \{\alpha_1, \alpha_2, \alpha_1 + \alpha_2, \alpha_1 + 2\alpha_2\}$
of $B_2$. -/
def b2PosRoots : Finset B2Root := {b2RootAlpha1, b2RootAlpha2, b2RootSum, b2RootLong}

/-- Positive Levi root set $\Phi_M^+ = \{\alpha_2\}$ of the maximal parabolic $P_{\alpha_1}$ of
$B_2$. -/
def b2LeviPosRoots : Finset B2Root := {b2RootAlpha2}

/-- Concrete `0`-hypothesis producer #1: the $\mathrm{SL}_2$ Borel pairing has class $m = 1$. -/
theorem isParabolicLevelGrading_sl2 :
    IsParabolicLevelGrading sl2RootPairing ({true} : Finset Bool) ∅ ![1] 1 := by
  intro β hβ
  rw [Finset.sdiff_empty, Finset.mem_singleton] at hβ
  subst hβ
  decide

/-- Concrete `0`-hypothesis producer #2: the $B_2$ parabolic $P_{\alpha_1}$ has class $m = 2$. -/
theorem isParabolicLevelGrading_b2 :
    IsParabolicLevelGrading b2RootPairing b2PosRoots b2LeviPosRoots ![1, 0] 2 := by
  intro β hβ
  simp only [b2PosRoots, b2LeviPosRoots, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton] at hβ
  rcases hβ with ⟨rfl | rfl | rfl | rfl, hnot⟩
  · decide
  · exact (hnot rfl).elim
  · decide
  · decide

end ConcreteRootPairings

section MultiRootTheorems

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma prod_parabolicLevelFiber_eq {ι M N : Type*} [DecidableEq ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} {Φpos ΦMpos : Finset ι} {αtilde : M} {m : ℕ}
    (hgrad : IsParabolicLevelGrading P Φpos ΦMpos αtilde m) (f : ι → ℂ) :
    ∏ β ∈ Φpos \ ΦMpos, f β =
      ∏ j ∈ Finset.Icc 1 m, ∏ β ∈ parabolicLevelFiber P Φpos ΦMpos αtilde j, f β := by
  have hmaps : ∀ β ∈ Φpos \ ΦMpos,
      (P.toLinearMap αtilde (P.coroot β)).natAbs ∈ Finset.Icc 1 m := fun β hβ ↦ by
    obtain ⟨h1, hm⟩ := hgrad β hβ
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext β
  simp only [Finset.mem_filter, parabolicLevelFiber]
  refine ⟨fun ⟨hβ, hlj⟩ ↦ ⟨hβ, ?_⟩, fun ⟨hβ, hlj⟩ ↦ ⟨hβ, by rw [hlj, Int.natAbs_natCast]⟩⟩
  obtain ⟨h1, _⟩ := hgrad β hβ
  omega

/-- **Multi-root unramified Casselman–Shalika denominator identity:**
$$\mathcal{D}_K(s, \chi) = \left(\prod_{j = 1}^m L_K(1 + j s, \chi, r_j)\right)^{-1}.$$ -/
theorem casselmanShalikaDenom_eq_inv_prod_unramifiedAdjointLFactor
    {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {Φpos ΦMpos : Finset ι} {αtilde : M} {m : ℕ}
    (hgrad : IsParabolicLevelGrading P Φpos ΦMpos αtilde m) (χ : ι → ℂ) (s : ℂ) :
    casselmanShalikaDenom K P Φpos ΦMpos αtilde χ s =
      (∏ j ∈ Finset.Icc 1 m,
        unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ j (1 + (j : ℂ) * s))⁻¹ := by
  rw [casselmanShalikaDenom, prod_parabolicLevelFiber_eq hgrad, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [unramifiedAdjointLFactor, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun β hβ ↦ ?_
  rw [inv_inv, (Finset.mem_filter.mp hβ).2, Int.cast_natCast, mul_comm s (j : ℂ)]

private lemma euler_denom_ne_zero_of_norm_le_one {z w : ℂ} (hw : ‖w‖ ≤ 1) (hz : 0 < z.re) :
    1 - w * (Nat.card 𝓀[K] : ℂ) ^ (-z) ≠ 0 := by
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] :=
    by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hlt1 : ‖w * (Nat.card 𝓀[K] : ℂ) ^ (-z)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re]
    exact (mul_le_of_le_one_left (by positivity) hw).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hz))
  intro h0
  rw [← sub_eq_zero.mp h0, norm_one] at hlt1
  exact lt_irrefl 1 hlt1

/-- **Gindikin–Karpelevich scalar as a nonvanishing product of Langlands–Shahidi $L$-quotients.** -/
theorem gindikinKarpelevichScalar_eq_prod_div_unramifiedAdjointLFactor
    {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {Φpos ΦMpos : Finset ι} {αtilde : M} {m : ℕ}
    (hgrad : IsParabolicLevelGrading P Φpos ΦMpos αtilde m) {χ : ι → ℂ}
    (hχ : ∀ β ∈ Φpos \ ΦMpos, ‖χ β‖ ≤ 1) {s : ℂ} (hs : 0 ≤ s.re) :
    (∀ j ∈ Finset.Icc 1 m,
        unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ j (1 + (j : ℂ) * s) ≠ 0) ∧
      gindikinKarpelevichScalar K P Φpos ΦMpos αtilde χ s =
        ∏ j ∈ Finset.Icc 1 m,
          unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ j ((j : ℂ) * s) /
            unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ j (1 + (j : ℂ) * s) := by
  refine ⟨fun j _ ↦ ?_, ?_⟩
  · rw [unramifiedAdjointLFactor]
    refine Finset.prod_ne_zero_iff.mpr fun β hβ ↦ inv_ne_zero ?_
    have hj_nonneg : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hre_pos : 0 < (1 + (j : ℂ) * s).re := by
      have hre : (1 + (j : ℂ) * s).re = 1 + (j : ℝ) * s.re := by simp
      nlinarith
    exact euler_denom_ne_zero_of_norm_le_one K (hχ β (Finset.mem_filter.mp hβ).1) hre_pos
  · rw [gindikinKarpelevichScalar, prod_parabolicLevelFiber_eq hgrad]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [unramifiedAdjointLFactor, unramifiedAdjointLFactor, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun β hβ ↦ ?_
    rw [(Finset.mem_filter.mp hβ).2, Int.cast_natCast, mul_comm s (j : ℂ), inv_div_inv]

private lemma prod_unramifiedAdjointLFactor_neg_ne_zero
    {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {Φpos ΦMpos : Finset ι} {αtilde : M} {m : ℕ} {χ' : ι → ℂ} {s : ℂ}
    (hχ' : ∀ β ∈ Φpos \ ΦMpos,
      1 - χ' β * (Nat.card 𝓀[K] : ℂ) ^
        (-(1 - s * (P.toLinearMap αtilde (P.coroot β) : ℂ))) ≠ 0) :
    (∏ j ∈ Finset.Icc 1 m,
      unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ' j (1 - (j : ℂ) * s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rw [unramifiedAdjointLFactor]
  refine Finset.prod_ne_zero_iff.mpr fun β hβ ↦ inv_ne_zero ?_
  have hβ_mem : β ∈ Φpos \ ΦMpos := (Finset.mem_filter.mp hβ).1
  have hβ_eq : P.toLinearMap αtilde (P.coroot β) = (j : ℤ) := (Finset.mem_filter.mp hβ).2
  simpa [hβ_eq, mul_comm s (j : ℂ)] using hχ' β hβ_mem

/-- **Shahidi's unramified local Whittaker functional equation (cleared $L$-factor form).** -/
theorem shahidi_unramified_whittaker_functional_equation_cleared
    {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {Φpos ΦMpos : Finset ι} {αtilde : M} {m : ℕ}
    (hgrad : IsParabolicLevelGrading P Φpos ΦMpos αtilde m) {χ χ' : ι → ℂ}
    (hχ : ∀ β ∈ Φpos \ ΦMpos, ‖χ β‖ ≤ 1) {s : ℂ} (hs : 0 < s.re)
    (hχ' : ∀ β ∈ Φpos \ ΦMpos,
      1 - χ' β * (Nat.card 𝓀[K] : ℂ) ^
        (-(1 - s * (P.toLinearMap αtilde (P.coroot β) : ℂ))) ≠ 0) :
    (∏ j ∈ Finset.Icc 1 m,
        unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ' j (1 - (j : ℂ) * s)) *
      gindikinKarpelevichScalar K P Φpos ΦMpos αtilde χ s *
      casselmanShalikaDenom K P Φpos ΦMpos αtilde χ' (-s) =
      (∏ j ∈ Finset.Icc 1 m,
        unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ j ((j : ℂ) * s)) *
      casselmanShalikaDenom K P Φpos ΦMpos αtilde χ s := by
  have hD_neg : casselmanShalikaDenom K P Φpos ΦMpos αtilde χ' (-s) =
      (∏ j ∈ Finset.Icc 1 m,
        unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ' j (1 - (j : ℂ) * s))⁻¹ := by
    rw [casselmanShalikaDenom_eq_inv_prod_unramifiedAdjointLFactor K hgrad χ' (-s)]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_neg, sub_eq_add_neg]
  have hL_neg_ne := prod_unramifiedAdjointLFactor_neg_ne_zero K (m := m) hχ'
  have hD_pos := casselmanShalikaDenom_eq_inv_prod_unramifiedAdjointLFactor K hgrad χ s
  have hcK : gindikinKarpelevichScalar K P Φpos ΦMpos αtilde χ s =
      (∏ j ∈ Finset.Icc 1 m,
        unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ j ((j : ℂ) * s)) /
      (∏ j ∈ Finset.Icc 1 m,
        unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ j (1 + (j : ℂ) * s)) := by
    rw [(gindikinKarpelevichScalar_eq_prod_div_unramifiedAdjointLFactor K hgrad hχ hs.le).2,
      Finset.prod_div_distrib]
  rw [hD_neg, mul_right_comm, mul_inv_cancel₀ hL_neg_ne, one_mul, hcK, hD_pos, div_eq_mul_inv]

/-- **Shahidi's unramified local Whittaker functional equation (quotient form, Shahidi 1981 §3).**
-/
theorem shahidi_unramified_whittaker_functional_equation
    {ι M N : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {Φpos ΦMpos : Finset ι} {αtilde : M} {m : ℕ}
    (hgrad : IsParabolicLevelGrading P Φpos ΦMpos αtilde m) {χ χ' : ι → ℂ}
    (hχ : ∀ β ∈ Φpos \ ΦMpos, ‖χ β‖ ≤ 1) {s : ℂ} (hs : 0 < s.re)
    (hχ' : ∀ β ∈ Φpos \ ΦMpos,
      1 - χ' β * (Nat.card 𝓀[K] : ℂ) ^
        (-(1 - s * (P.toLinearMap αtilde (P.coroot β) : ℂ))) ≠ 0) :
    gindikinKarpelevichScalar K P Φpos ΦMpos αtilde χ s *
      casselmanShalikaDenom K P Φpos ΦMpos αtilde χ' (-s) =
      (∏ j ∈ Finset.Icc 1 m,
        unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ j ((j : ℂ) * s) /
          unramifiedAdjointLFactor K P Φpos ΦMpos αtilde χ' j (1 - (j : ℂ) * s)) *
      casselmanShalikaDenom K P Φpos ΦMpos αtilde χ s := by
  have hcleared := shahidi_unramified_whittaker_functional_equation_cleared K hgrad hχ hs hχ'
  have hL_neg_ne := prod_unramifiedAdjointLFactor_neg_ne_zero K (m := m) hχ'
  rw [Finset.prod_div_distrib]
  apply mul_left_cancel₀ hL_neg_ne
  rw [← mul_assoc, hcleared, ← mul_assoc, mul_div_cancel₀ _ hL_neg_ne]

/-- Specialization of `casselmanShalikaDenom` to `sl2RootPairing` recovers the exact Bochner
Whittaker integral on $\mathrm{SL}_2(K)$. -/
theorem casselmanShalikaDenom_sl2_eq_whittaker_integral [MeasurableSpace K] [BorelSpace K]
    {ψ : K → ℂ} (hψ : IsConductorZeroAddChar K ψ) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    ∫ x : K, sl2SphericalVector K α s (sl2WeylLong K * sl2Unipotent K x) * star (ψ x)
      ∂(TauCeti.localAddHaar K) =
      casselmanShalikaDenom K sl2RootPairing ({true} : Finset Bool) ∅ ![1] (fun _ ↦ α) s := by
  rw [integral_sl2SphericalVector_weylLong_unipotent hψ hconv, casselmanShalikaDenom,
    Finset.sdiff_empty, Finset.prod_singleton]
  have hpair : sl2RootPairing.toLinearMap ![1] (sl2RootPairing.coroot true) = 1 := rfl
  rw [hpair, Int.cast_one, mul_one, add_comm 1 s]

end MultiRootTheorems

end MultiRootShahidi

/-! ### Ramified-Conductor Vanishing Sharpness and Concrete Local-Field Witnesses -/

section SharpnessAndWitnesses

/-- **Integrability of the ramified Jacquet–Whittaker integrand** whenever
$\|\alpha\|\,q_K^{-\mathrm{Re}(s)} < 1$. -/
theorem integrable_sphericalWhittakerKernel_of_isConductorOneAddChar
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {ψ : K → ℂ} (hψ : IsConductorOneAddChar K ψ) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    Integrable (fun x : K ↦ sphericalWhittakerKernel K α s x * star (ψ x))
      (TauCeti.localAddHaar K) :=
  integrable_sphericalWhittakerKernel_mul_unitary (φ := fun x ↦ star (ψ x))
    (continuous_star.comp hψ.2.2.1) (fun x ↦ by rw [norm_star, hψ.norm_apply x]) hconv

/-- **Ramified-conductor vanishing sharpness:** if $\psi$ is ramified of depth one, then the
spherical Whittaker integral vanishes identically across its convergence half-plane. -/
theorem integral_sphericalWhittakerKernel_eq_zero_of_isConductorOneAddChar
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    {ψ : K → ℂ} (hψ : IsConductorOneAddChar K ψ) {α s : ℂ}
    (hconv : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    ∫ x : K, sphericalWhittakerKernel K α s x * star (ψ x) ∂(TauCeti.localAddHaar K) = 0 := by
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hψ.2.2.2.2
  refine integral_sphericalWhittakerKernel_mul_eq_zero_of_nontrivial_on_ball_zero
    (φ := fun x ↦ star (ψ x)) (continuous_star.comp hψ.2.2.1)
    (fun x ↦ by rw [norm_star, hψ.norm_apply x])
    (fun x y ↦ by rw [hψ.2.1 x y, star_mul']) hx₀_mem ?_ hconv
  intro h1
  exact hx₀_ne (by simpa using congrArg Star.star h1)

/-- **Compiled hypothesis-sharpness counterexample:** weakening `IsConductorZeroAddChar` to
`IsConductorOneAddChar` on `(ZMod 2)⸨X⸩` at $(\alpha, s) = (1, 1)$ falsifies $1 - 2^{-2} = 3/4$. -/
theorem not_forall_conductorOne_whittaker_eq_eulerDenom :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ((ZMod 2)⸨X⸩) := borel ((ZMod 2)⸨X⸩)
    have _ : BorelSpace ((ZMod 2)⸨X⸩) := ⟨rfl⟩
    ¬ (∀ ψ : (ZMod 2)⸨X⸩ → ℂ, IsConductorOneAddChar ((ZMod 2)⸨X⸩) ψ →
        ∫ x : (ZMod 2)⸨X⸩,
          sphericalWhittakerKernel ((ZMod 2)⸨X⸩) 1 1 x * star (ψ x)
            ∂(TauCeti.localAddHaar ((ZMod 2)⸨X⸩)) =
          1 - (2 : ℂ) ^ (-(2 : ℂ))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ((ZMod 2)⸨X⸩) := borel ((ZMod 2)⸨X⸩)
  have _ : BorelSpace ((ZMod 2)⸨X⸩) := ⟨rfl⟩
  dsimp only
  intro hfalse
  have hram := isConductorOneAddChar_dyadicRamifiedAddChar
  have hconv : ‖(1 : ℂ)‖ * (Nat.card 𝓀[(ZMod 2)⸨X⸩] : ℝ) ^ (-(1 : ℂ).re) < 1 := by
    rw [TauCeti.LaurentSeries.natCard_residueField, Nat.card_zmod]
    norm_num
  have h0 := integral_sphericalWhittakerKernel_eq_zero_of_isConductorOneAddChar hram hconv
  have heq := (hfalse dyadicRamifiedAddChar hram).symm.trans h0
  have hval : (1 : ℂ) - (2 : ℂ) ^ (-(2 : ℂ)) = 3 / 4 := by
    rw [show (-(2 : ℂ)) = (-2 : ℤ) by norm_num, Complex.cpow_intCast]
    norm_num
  rw [hval] at heq
  norm_num at heq

/-- **Unconditional joint non-vacuity witness** on `(ZMod 2)⸨X⸩`, `(ZMod 3)⸨X⸩`, $\mathbb{Q}_2$, and
the genus-$2$ root pairing $B_2$ ($m = 2$). -/
theorem exists_casselmanShalika_local_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ((ZMod 2)⸨X⸩) := borel ((ZMod 2)⸨X⸩)
    have _ : BorelSpace ((ZMod 2)⸨X⸩) := ⟨rfl⟩
    let _ : MeasurableSpace ((ZMod 3)⸨X⸩) := borel ((ZMod 3)⸨X⸩)
    have _ : BorelSpace ((ZMod 3)⸨X⸩) := ⟨rfl⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    (∫ x : (ZMod 2)⸨X⸩,
        sphericalWhittakerKernel ((ZMod 2)⸨X⸩) 1 1 x * star (dyadicLaurentAddChar x)
          ∂(TauCeti.localAddHaar ((ZMod 2)⸨X⸩)) = 3 / 4) ∧
      (∫ x : (ZMod 3)⸨X⸩,
        sphericalWhittakerKernel ((ZMod 3)⸨X⸩) 1 1 x * star (ternaryLaurentAddChar x)
          ∂(TauCeti.localAddHaar ((ZMod 3)⸨X⸩)) = 8 / 9) ∧
      (∫ x : ℚ_[2],
        sphericalWhittakerKernel ℚ_[2] 1 1 x * star (dyadicPadicAddChar x)
          ∂(TauCeti.localAddHaar ℚ_[2]) = 3 / 4) ∧
      (∫ x : (ZMod 2)⸨X⸩,
        sphericalWhittakerKernel ((ZMod 2)⸨X⸩) 1 1 x * star (dyadicRamifiedAddChar x)
          ∂(TauCeti.localAddHaar ((ZMod 2)⸨X⸩)) = 0) ∧
      casselmanShalikaDenom ((ZMod 2)⸨X⸩) b2RootPairing b2PosRoots b2LeviPosRoots ![1, 0]
          (fun _ ↦ 1) 1 ≠ 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ((ZMod 2)⸨X⸩) := borel ((ZMod 2)⸨X⸩)
  have _ : BorelSpace ((ZMod 2)⸨X⸩) := ⟨rfl⟩
  let _ : MeasurableSpace ((ZMod 3)⸨X⸩) := borel ((ZMod 3)⸨X⸩)
  have _ : BorelSpace ((ZMod 3)⸨X⸩) := ⟨rfl⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  have hc_l2 : ‖(1 : ℂ)‖ * (Nat.card 𝓀[(ZMod 2)⸨X⸩] : ℝ) ^ (-(1 : ℂ).re) < 1 := by
    rw [TauCeti.LaurentSeries.natCard_residueField, Nat.card_zmod]
    norm_num
  have hs1 : (0 : ℝ) < (1 : ℂ).re := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_sphericalWhittakerKernel_one_eq_inv_localEulerFactor
      isConductorZeroAddChar_dyadicLaurentAddChar hs1, TauCeti.localEulerFactor_def, inv_inv,
      TauCeti.LaurentSeries.natCard_residueField, Nat.card_zmod,
      show (-((1 : ℂ) + 1)) = (-2 : ℤ) by norm_num, Complex.cpow_intCast]
    norm_num
  · rw [integral_sphericalWhittakerKernel_one_eq_inv_localEulerFactor
      isConductorZeroAddChar_ternaryLaurentAddChar hs1, TauCeti.localEulerFactor_def, inv_inv,
      TauCeti.LaurentSeries.natCard_residueField, Nat.card_zmod,
      show (-((1 : ℂ) + 1)) = (-2 : ℤ) by norm_num, Complex.cpow_intCast]
    norm_num
  · rw [integral_sphericalWhittakerKernel_one_eq_inv_localEulerFactor
      isConductorZeroAddChar_dyadicPadicAddChar hs1, TauCeti.localEulerFactor_def, inv_inv,
      Padic.natCard_residueField, show (-((1 : ℂ) + 1)) = (-2 : ℤ) by norm_num,
      Complex.cpow_intCast]
    norm_num
  · exact integral_sphericalWhittakerKernel_eq_zero_of_isConductorOneAddChar
      isConductorOneAddChar_dyadicRamifiedAddChar hc_l2
  · rw [casselmanShalikaDenom]
    refine Finset.prod_ne_zero_iff.mpr fun β hβ ↦ ?_
    obtain ⟨h1, _⟩ := isParabolicLevelGrading_b2 β hβ
    have hre : 0 < (1 + (1 : ℂ) * (b2RootPairing.toLinearMap ![1, 0]
        (b2RootPairing.coroot β) : ℂ)).re := by
      simp only [Complex.add_re, Complex.one_re, one_mul, Complex.intCast_re]
      linarith [show (1 : ℝ) ≤ (b2RootPairing.toLinearMap ![1, 0] (b2RootPairing.coroot β) : ℝ)
        by exact_mod_cast h1]
    exact euler_denom_ne_zero_of_norm_le_one ((ZMod 2)⸨X⸩) (by simp) hre

end SharpnessAndWitnesses

end AutomorphicForm.LanglandsShahidi.CasselmanShalika

end
