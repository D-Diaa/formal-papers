module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Scaling

/-!
# Euclidean Arakelov Degree, Slope, Rescaling, Sublattices, and Diagonal Lattices

Following Gillet and Soulé (1991) and Bost (1996), a Hermitian vector bundle over
$\overline{\mathrm{Spec}(\mathbb{Z})}$ is concretely represented by a full discrete
$\mathbb{Z}$-lattice $L$ in a finite-dimensional real Euclidean space
$(E, \langle \cdot, \cdot \rangle)$. This module develops the foundational invariants of Euclidean
Arakelov lattices inside `namespace ZLattice`:

1. **Degree, exponential norm, slope, Gram formula, and duality**:
   $\widehat{\deg}_{\mathrm{Euc}}(L) = -\log \mathrm{covol}(L)$,
   $\mathcal{N}_{\mathrm{Euc}}(L) = \exp(\widehat{\deg}_{\mathrm{Euc}}(L)) =
   \mathrm{covol}(L)^{-1}$, and
   $\widehat{\mu}_{\mathrm{Euc}}(L) = \widehat{\deg}_{\mathrm{Euc}}(L) / \dim_{\mathbb{R}} E$,
   with Gram formula
   $\widehat{\deg}_{\mathrm{Euc}}(L) = -\frac{1}{2}\log\det(\langle b_i, b_j \rangle)$
   and duality $\widehat{\deg}_{\mathrm{Euc}}(L^\vee) = -\widehat{\deg}_{\mathrm{Euc}}(L)$.
2. **Homothety rescaling and linear-isometry invariance**:
   $\widehat{\deg}_{\mathrm{Euc}}(c \cdot L) = \widehat{\deg}_{\mathrm{Euc}}(L) -
   (\dim_{\mathbb{R}} E)\log c$ and $\widehat{\mu}_{\mathrm{Euc}}(c \cdot L) =
   \widehat{\mu}_{\mathrm{Euc}}(L) - \log c$ ($c > 0$), plus linear-isometry invariance.
3. **Finite-index sublattice degree drop and strict monotonicity**:
   $\widehat{\deg}_{\mathrm{Euc}}(L') = \widehat{\deg}_{\mathrm{Euc}}(L) - \log [L : L']$,
   monotonicity for $L' \le L$, and strict inequality ($[L : L'] > 1$) when $L' < L$.
4. **Concrete diagonal Euclidean lattices** (`ZLattice.eucArakelovDiagLattice α hα`):
   `DiscreteTopology`, `IsZLattice ℝ`, dual $\Lambda(\alpha^{-1})$, covolume $\prod_i \alpha_i$,
   degree $-\sum_i \log \alpha_i$, and slope $-\frac{1}{n}\sum_i \log \alpha_i$.
5. **Unimodular $\mathbb{Z}^n$, $2\mathbb{Z}^n$ sublattice, and dilation counterexample**:
   $\widehat{\deg}_{\mathrm{Euc}}(\mathbb{Z}^n) = 0$,
   $\widehat{\deg}_{\mathrm{Euc}}(2\mathbb{Z}^n) = -n\log 2 < 0$ ($n \ge 1$), and
   $\widehat{\deg}_{\mathrm{Euc}}(c \cdot \mathbb{Z}^n) = -n\log c > 0$ ($0 < c < 1$, $n \ge 1$).

## Main declarations

- `ZLattice.eucArakelovDegree`, `ZLattice.eucArakelovNorm`, `ZLattice.eucArakelovSlope`,
  `ZLattice.eucArakelovNorm_eq_inv_covolume`,
  `ZLattice.eucArakelovDegree_eq_neg_half_log_det_gram`,
  `ZLattice.eucArakelovDegree_dual`, `ZLattice.eucArakelovSlope_dual`.
- `ZLattice.eucArakelovDegree_smul_of_pos`, `ZLattice.eucArakelovSlope_smul_of_pos`,
  `ZLattice.eucArakelovDegree_comap_linearIsometryEquiv`,
  `ZLattice.eucArakelovDegree_map_linearIsometryEquiv`.
- `ZLattice.eucArakelovDegree_eq_sub_log_relIndex`, `ZLattice.eucArakelovDegree_le_of_le`,
  `ZLattice.eucArakelovOne_lt_relIndex_of_lt`, `ZLattice.eucArakelovDegree_lt_of_lt`,
  `ZLattice.eucArakelovSlope_lt_of_lt`.
- `ZLattice.eucArakelovDiagBasis`, `ZLattice.eucArakelovDiagLattice`,
  `ZLattice.eucArakelovDiagLattice_discreteTopology`, `ZLattice.eucArakelovDiagLattice_isZLattice`,
  `ZLattice.eucArakelovCovolume_diagLattice`, `ZLattice.eucArakelovDegree_diagLattice`,
  `ZLattice.eucArakelovSlope_diagLattice`, `ZLattice.eucArakelovDual_diagLattice`.
- `ZLattice.eucArakelovStdLattice`, `ZLattice.eucArakelovTwoStdLattice`,
  `ZLattice.eucArakelovDegree_stdLattice`, `ZLattice.eucArakelovDegree_twoStdLattice`,
  `ZLattice.eucArakelovDegree_smul_stdLattice_pos`,
  `ZLattice.eucArakelovDilation_sharpness_counterexample`.
-/

@[expose] public section

open MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace

namespace ZLattice

/-! ### 1. Euclidean Arakelov Degree, Exponential Volume Norm, Slope, and Duality -/

section BasicAndDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The *Euclidean Arakelov degree* $\widehat{\deg}_{\mathrm{Euc}}(L) := -\log \mathrm{covol}(L)$
of a $\mathbb{Z}$-submodule $L \subseteq E$ in a finite-dimensional real inner product space $E$. -/
noncomputable def eucArakelovDegree (L : Submodule ℤ E) : ℝ :=
  -Real.log (ZLattice.covolume L volume)

/-- Definitional unfolding of `ZLattice.eucArakelovDegree`. -/
theorem eucArakelovDegree_def (L : Submodule ℤ E) :
    eucArakelovDegree L = -Real.log (ZLattice.covolume L volume) := rfl

/-- The *exponential volume norm* $\mathcal{N}_{\mathrm{Euc}}(L) :=
\exp(\widehat{\deg}_{\mathrm{Euc}}(L))$ of $L \subseteq E$. -/
noncomputable def eucArakelovNorm (L : Submodule ℤ E) : ℝ :=
  Real.exp (eucArakelovDegree L)

/-- Definitional unfolding of `ZLattice.eucArakelovNorm`. -/
theorem eucArakelovNorm_def (L : Submodule ℤ E) :
    eucArakelovNorm L = Real.exp (eucArakelovDegree L) := rfl

/-- The *Euclidean Arakelov slope* $\widehat{\mu}_{\mathrm{Euc}}(L) :=
\widehat{\deg}_{\mathrm{Euc}}(L) / \dim_{\mathbb{R}} E$ of $L \subseteq E$. -/
noncomputable def eucArakelovSlope (L : Submodule ℤ E) : ℝ :=
  eucArakelovDegree L / (Module.finrank ℝ E : ℝ)

/-- Definitional unfolding of `ZLattice.eucArakelovSlope`. -/
theorem eucArakelovSlope_def (L : Submodule ℤ E) :
    eucArakelovSlope L = eucArakelovDegree L / (Module.finrank ℝ E : ℝ) := rfl

/-- The exponential volume norm `eucArakelovNorm L` is strictly positive. -/
@[simp]
theorem eucArakelovNorm_pos (L : Submodule ℤ E) : 0 < eucArakelovNorm L :=
  Real.exp_pos (eucArakelovDegree L)

/-- The exponential volume norm `eucArakelovNorm L` is nonzero. -/
theorem eucArakelovNorm_ne_zero (L : Submodule ℤ E) : eucArakelovNorm L ≠ 0 :=
  (eucArakelovNorm_pos L).ne'

/-- Taking the logarithm of `eucArakelovNorm L` recovers `eucArakelovDegree L`. -/
@[simp]
theorem eucArakelovLog_norm (L : Submodule ℤ E) :
    Real.log (eucArakelovNorm L) = eucArakelovDegree L :=
  Real.log_exp (eucArakelovDegree L)

/-- When $\dim_{\mathbb{R}} E = 0$, the Euclidean Arakelov slope vanishes. -/
theorem eucArakelovSlope_of_finrank_eq_zero (L : Submodule ℤ E)
    (h0 : Module.finrank ℝ E = 0) : eucArakelovSlope L = 0 := by
  rw [eucArakelovSlope_def, h0, Nat.cast_zero, div_zero]

/-- When $\dim_{\mathbb{R}} E \neq 0$, $\widehat{\deg}_{\mathrm{Euc}}(L) =
(\dim_{\mathbb{R}} E) \cdot \widehat{\mu}_{\mathrm{Euc}}(L)$. -/
theorem eucArakelovDegree_eq_finrank_mul_slope (L : Submodule ℤ E)
    (hn : Module.finrank ℝ E ≠ 0) :
    eucArakelovDegree L = (Module.finrank ℝ E : ℝ) * eucArakelovSlope L := by
  have hnR : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [eucArakelovSlope_def, mul_div_cancel₀ _ hnR]

/-- For a full discrete lattice $L \subseteq E$, the exponential volume norm equals the inverse
covolume $(\mathrm{covol}(L))^{-1}$. -/
@[simp]
theorem eucArakelovNorm_eq_inv_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : eucArakelovNorm L = (ZLattice.covolume L volume)⁻¹ := by
  rw [eucArakelovNorm_def, eucArakelovDegree_def, Real.exp_neg]
  rw [Real.exp_log (ZLattice.covolume_pos L volume)]

/-- For a full discrete lattice $L \subseteq E$, `eucArakelovNorm L * covolume L volume = 1`. -/
theorem eucArakelovNorm_mul_covolume (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    eucArakelovNorm L * ZLattice.covolume L volume = 1 := by
  rw [eucArakelovNorm_eq_inv_covolume L]
  exact inv_mul_cancel₀ (ZLattice.covolume_ne_zero L volume)

/-- For a full discrete lattice $L \subseteq E$, $\mathrm{covol}(L) =
\exp(-\widehat{\deg}_{\mathrm{Euc}}(L))$. -/
theorem eucArakelovCovolume_eq_exp_neg_degree (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : ZLattice.covolume L volume = Real.exp (-eucArakelovDegree L) := by
  rw [eucArakelovDegree_def, neg_neg, Real.exp_log (ZLattice.covolume_pos L volume)]

/-- A full discrete lattice has Euclidean Arakelov degree $0$ iff its covolume is $1$. -/
theorem eucArakelovDegree_eq_zero_iff (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : eucArakelovDegree L = 0 ↔ ZLattice.covolume L volume = 1 := by
  have hpos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  rw [eucArakelovDegree_def, neg_eq_zero, Real.log_eq_zero]
  constructor
  · rintro (h0 | h1 | hneg)
    · exact absurd h0 hpos.ne'
    · exact h1
    · linarith
  · exact fun h1 ↦ Or.inr (Or.inl h1)

/-- A full discrete lattice has nonnegative Euclidean Arakelov degree iff
$\mathrm{covol}(L) \le 1$. -/
theorem eucArakelovDegree_nonneg_iff (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : 0 ≤ eucArakelovDegree L ↔ ZLattice.covolume L volume ≤ 1 := by
  have hpos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  rw [eucArakelovDegree_def, Left.nonneg_neg_iff]
  exact Real.log_nonpos_iff hpos.le

/-- A full discrete lattice has strictly positive Euclidean Arakelov degree iff
$\mathrm{covol}(L) < 1$. -/
theorem eucArakelovDegree_pos_iff (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : 0 < eucArakelovDegree L ↔ ZLattice.covolume L volume < 1 := by
  have hpos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  rw [eucArakelovDegree_def, Left.neg_pos_iff]
  exact Real.log_neg_iff hpos

/-- **Determinant formula**: $\widehat{\deg}_{\mathrm{Euc}}(L) = -\frac{1}{2}\log\det(L)$. -/
theorem eucArakelovDegree_eq_neg_half_log_det (L : Submodule ℤ E) :
    eucArakelovDegree L = -(1 / 2 : ℝ) * Real.log (ZLattice.det L) := by
  rw [ZLattice.det_def, Real.log_pow, Nat.cast_ofNat, eucArakelovDegree_def]
  ring

/-- **Bost–Gillet–Soulé Gram determinant formula**: for any $\mathbb{Z}$-basis $b$ of $L$,
$\widehat{\deg}_{\mathrm{Euc}}(L) = -\frac{1}{2}\log\det(\langle b_i, b_j \rangle)$. -/
theorem eucArakelovDegree_eq_neg_half_log_det_gram (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    eucArakelovDegree L = -(1 / 2 : ℝ) * Real.log (Matrix.gram ℝ fun i ↦ (b i : E)).det := by
  rw [← ZLattice.covolume_sq_eq_det_gram L b, ← ZLattice.det_def]
  exact eucArakelovDegree_eq_neg_half_log_det L

/-- **Euclidean duality for Arakelov degree**: the dual lattice $L^\vee$ of a full discrete
lattice $L \subseteq E$ satisfies
$\widehat{\deg}_{\mathrm{Euc}}(L^\vee) = -\widehat{\deg}_{\mathrm{Euc}}(L)$. -/
@[simp]
theorem eucArakelovDegree_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    eucArakelovDegree (ZLattice.dual L) = -eucArakelovDegree L := by
  rw [eucArakelovDegree_def, ZLattice.covolume_dual L, Real.log_inv, eucArakelovDegree_def]

/-- **Euclidean duality for exponential volume norm**:
$\mathcal{N}_{\mathrm{Euc}}(L^\vee) = (\mathcal{N}_{\mathrm{Euc}}(L))^{-1}$. -/
theorem eucArakelovNorm_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    eucArakelovNorm (ZLattice.dual L) = (eucArakelovNorm L)⁻¹ := by
  rw [eucArakelovNorm_def, eucArakelovDegree_dual L, Real.exp_neg, ← eucArakelovNorm_def]

/-- **Euclidean duality for Arakelov slope**:
$\widehat{\mu}_{\mathrm{Euc}}(L^\vee) = -\widehat{\mu}_{\mathrm{Euc}}(L)$. -/
@[simp]
theorem eucArakelovSlope_dual (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    eucArakelovSlope (ZLattice.dual L) = -eucArakelovSlope L := by
  rw [eucArakelovSlope_def, eucArakelovDegree_dual L, neg_div, ← eucArakelovSlope_def]

/-- Every full integral lattice ($L \le L^\vee$) has nonpositive Euclidean Arakelov degree. -/
theorem eucArakelovDegree_nonpos_of_isIntegral (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : ZLattice.IsIntegral L) : eucArakelovDegree L ≤ 0 := by
  have hlog : 0 ≤ Real.log (ZLattice.det L) := Real.log_nonneg hL.one_le_det
  rw [eucArakelovDegree_eq_neg_half_log_det L]
  linarith

/-- Every full integral lattice ($L \le L^\vee$) has nonpositive Euclidean Arakelov slope. -/
theorem eucArakelovSlope_nonpos_of_isIntegral (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hL : ZLattice.IsIntegral L) : eucArakelovSlope L ≤ 0 := by
  rw [eucArakelovSlope_def]
  exact div_nonpos_of_nonpos_of_nonneg (eucArakelovDegree_nonpos_of_isIntegral L hL)
    (Nat.cast_nonneg _)

/-- Every unimodular lattice ($L = L^\vee$) has Euclidean Arakelov degree $0$. -/
theorem eucArakelovDegree_of_isUnimodular {L : Submodule ℤ E} (hL : ZLattice.IsUnimodular L) :
    eucArakelovDegree L = 0 := by
  rw [eucArakelovDegree_def, hL.covolume_eq_one, Real.log_one, neg_zero]

/-- Every unimodular lattice ($L = L^\vee$) has exponential volume norm $1$. -/
theorem eucArakelovNorm_of_isUnimodular {L : Submodule ℤ E} (hL : ZLattice.IsUnimodular L) :
    eucArakelovNorm L = 1 := by
  rw [eucArakelovNorm_def, eucArakelovDegree_of_isUnimodular hL, Real.exp_zero]

/-- Every unimodular lattice ($L = L^\vee$) has Euclidean Arakelov slope $0$. -/
theorem eucArakelovSlope_of_isUnimodular {L : Submodule ℤ E} (hL : ZLattice.IsUnimodular L) :
    eucArakelovSlope L = 0 := by
  rw [eucArakelovSlope_def, eucArakelovDegree_of_isUnimodular hL, zero_div]

end BasicAndDuality

/-! ### 2. Homothety / Metric Rescaling Laws and Linear-Isometry Invariance -/

section RescalingAndIsometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Rescaling a full discrete lattice $L \subseteq E$ by $c > 0$ multiplies its covolume by
$c^{\dim_{\mathbb{R}} E}$. -/
theorem eucArakelovCovolume_smul_of_pos (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {c : ℝ} (hc : 0 < c) :
    ZLattice.covolume (c • L) volume = c ^ Module.finrank ℝ E * ZLattice.covolume L volume := by
  rw [ZLattice.covolume_smul L volume, abs_of_pos hc]

/-- **Homothety transformation of Euclidean Arakelov degree** ($c \neq 0$):
$\widehat{\deg}_{\mathrm{Euc}}(c \cdot L) = \widehat{\deg}_{\mathrm{Euc}}(L) -
(\dim_{\mathbb{R}} E)\log\lvert c\rvert$. -/
theorem eucArakelovDegree_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : c ≠ 0) :
    eucArakelovDegree (c • L) =
      eucArakelovDegree L - (Module.finrank ℝ E : ℝ) * Real.log |c| := by
  have hpow : |c| ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hc)
  have hcov : ZLattice.covolume L volume ≠ 0 := ZLattice.covolume_ne_zero L volume
  rw [eucArakelovDegree_def, ZLattice.covolume_smul L volume]
  rw [Real.log_mul hpow hcov, Real.log_pow, eucArakelovDegree_def]
  ring

/-- **Metric rescaling law for Euclidean Arakelov degree** ($c > 0$):
$\widehat{\deg}_{\mathrm{Euc}}(c \cdot L) = \widehat{\deg}_{\mathrm{Euc}}(L) -
(\dim_{\mathbb{R}} E)\log c$. -/
theorem eucArakelovDegree_smul_of_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : 0 < c) :
    eucArakelovDegree (c • L) =
      eucArakelovDegree L - (Module.finrank ℝ E : ℝ) * Real.log c := by
  rw [eucArakelovDegree_smul L hc.ne', abs_of_pos hc]

/-- Rescaling law for the exponential volume norm under any nonzero scalar $c \neq 0$. -/
theorem eucArakelovNorm_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : c ≠ 0) :
    eucArakelovNorm (c • L) = (|c| ^ Module.finrank ℝ E)⁻¹ * eucArakelovNorm L := by
  have : NeZero c := ⟨hc⟩
  rw [eucArakelovNorm_eq_inv_covolume (c • L), eucArakelovNorm_eq_inv_covolume L]
  rw [ZLattice.covolume_smul L volume, mul_inv]

/-- Rescaling law for the exponential volume norm under $c > 0$:
$\mathcal{N}_{\mathrm{Euc}}(c \cdot L) = c^{-\dim_{\mathbb{R}} E} \mathcal{N}_{\mathrm{Euc}}(L)$. -/
theorem eucArakelovNorm_smul_of_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : 0 < c) :
    eucArakelovNorm (c • L) = (c ^ Module.finrank ℝ E)⁻¹ * eucArakelovNorm L := by
  rw [eucArakelovNorm_smul L hc.ne', abs_of_pos hc]

/-- **Slope shift under nonzero homothety** ($c \neq 0$, $\dim_{\mathbb{R}} E \neq 0$):
$\widehat{\mu}_{\mathrm{Euc}}(c \cdot L) = \widehat{\mu}_{\mathrm{Euc}}(L) - \log\lvert c\rvert$. -/
theorem eucArakelovSlope_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : Module.finrank ℝ E ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    eucArakelovSlope (c • L) = eucArakelovSlope L - Real.log |c| := by
  have hnR : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [eucArakelovSlope_def, eucArakelovDegree_smul L hc, sub_div]
  rw [mul_div_cancel_left₀ _ hnR, ← eucArakelovSlope_def]

/-- **Slope shift under positive metric rescaling** ($c > 0$, $\dim_{\mathbb{R}} E \neq 0$):
$\widehat{\mu}_{\mathrm{Euc}}(c \cdot L) = \widehat{\mu}_{\mathrm{Euc}}(L) - \log c$. -/
theorem eucArakelovSlope_smul_of_pos (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : Module.finrank ℝ E ≠ 0) {c : ℝ} (hc : 0 < c) :
    eucArakelovSlope (c • L) = eucArakelovSlope L - Real.log c := by
  rw [eucArakelovSlope_smul L hn hc.ne', abs_of_pos hc]

/-- Sign-reversal symmetry of scalar dilations: $(-c) \cdot L$ and $c \cdot L$ have equal
Euclidean Arakelov degree for every $c \neq 0$. -/
theorem eucArakelovDegree_neg_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : c ≠ 0) :
    eucArakelovDegree ((-c) • L) = eucArakelovDegree (c • L) := by
  rw [eucArakelovDegree_smul L (neg_ne_zero.mpr hc), eucArakelovDegree_smul L hc, abs_neg]

/-- Pulling a full discrete lattice back along a linear isometry equivalence preserves its
covolume. -/
theorem eucArakelovCovolume_comap_linearIsometryEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (e : F ≃ₗᵢ[ℝ] E) :
    ZLattice.covolume (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) volume =
      ZLattice.covolume L volume :=
  ZLattice.covolume_comap L volume volume (e := e.toContinuousLinearEquiv) e.measurePreserving

/-- **Linear-isometry invariance of Euclidean Arakelov degree** (pullback form). -/
@[simp]
theorem eucArakelovDegree_comap_linearIsometryEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (e : F ≃ₗᵢ[ℝ] E) :
    eucArakelovDegree (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) =
      eucArakelovDegree L := by
  rw [eucArakelovDegree_def, eucArakelovCovolume_comap_linearIsometryEquiv L e]
  rfl

/-- **Linear-isometry invariance of exponential volume norm** (pullback form). -/
theorem eucArakelovNorm_comap_linearIsometryEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (e : F ≃ₗᵢ[ℝ] E) :
    eucArakelovNorm (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) = eucArakelovNorm L := by
  rw [eucArakelovNorm_def, eucArakelovDegree_comap_linearIsometryEquiv L e]
  rfl

/-- **Linear-isometry invariance of Euclidean Arakelov slope** (pullback form). -/
@[simp]
theorem eucArakelovSlope_comap_linearIsometryEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (e : F ≃ₗᵢ[ℝ] E) :
    eucArakelovSlope (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) = eucArakelovSlope L := by
  rw [eucArakelovSlope_def, eucArakelovDegree_comap_linearIsometryEquiv L e]
  rw [e.toLinearEquiv.finrank_eq, ← eucArakelovSlope_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] in
/-- Pushing $L \subseteq E$ forward along $e : E \simeq_{\ell i} F$ coincides with pulling $L$ back
along $e^{-1}$. -/
theorem eucArakelovMapLinearIsometryEquiv_eq_comap_symm (L : Submodule ℤ E) (e : E ≃ₗᵢ[ℝ] F) :
    L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) =
      ZLattice.comap ℝ L e.symm.toLinearEquiv.toLinearMap := by
  ext y
  simp only [Submodule.mem_map, ZLattice.mem_comap, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, LinearIsometryEquiv.coe_toLinearEquiv]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- **Linear-isometry invariance of Euclidean Arakelov degree** (pushforward form). -/
theorem eucArakelovDegree_map_linearIsometryEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (e : E ≃ₗᵢ[ℝ] F) :
    eucArakelovDegree (L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)) =
      eucArakelovDegree L := by
  rw [eucArakelovMapLinearIsometryEquiv_eq_comap_symm L e]
  exact eucArakelovDegree_comap_linearIsometryEquiv L e.symm

/-- **Linear-isometry invariance of Euclidean Arakelov slope** (pushforward form). -/
theorem eucArakelovSlope_map_linearIsometryEquiv (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (e : E ≃ₗᵢ[ℝ] F) :
    eucArakelovSlope (L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)) =
      eucArakelovSlope L := by
  rw [eucArakelovMapLinearIsometryEquiv_eq_comap_symm L e]
  exact eucArakelovSlope_comap_linearIsometryEquiv L e.symm

end RescalingAndIsometry

/-! ### 3. Finite-Index Sublattice Degree Drop and Strict Monotonicity -/

section SublatticeIndex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For nested full discrete lattices $L' \le L$ in $E$,
$\mathrm{covol}(L') = \mathrm{covol}(L) \cdot [L : L']$. -/
theorem eucArakelovCovolume_eq_mul_relIndex {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L) :
    ZLattice.covolume L' volume =
      ZLattice.covolume L volume * (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) := by
  have : IsZLattice ℝ L := IsZLattice.of_le h
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' L' L h
  have hne : ZLattice.covolume L volume ≠ 0 := ZLattice.covolume_ne_zero L volume
  rw [div_eq_iff hne] at hdiv
  rw [hdiv, mul_comm]

/-- A full discrete sublattice $L' \le L$ of a discrete lattice $L$ satisfies $0 < [L : L']$. -/
theorem eucArakelovRelIndex_pos {L' L : Submodule ℤ E} [DiscreteTopology L'] [IsZLattice ℝ L']
    [DiscreteTopology L] (h : L' ≤ L) :
    0 < L'.toAddSubgroup.relIndex L.toAddSubgroup := by
  have : IsZLattice ℝ L := IsZLattice.of_le h
  have hquot : 0 < ZLattice.covolume L' volume / ZLattice.covolume L volume :=
    div_pos (ZLattice.covolume_pos L' volume) (ZLattice.covolume_pos L volume)
  rw [ZLattice.covolume_div_covolume_eq_relIndex' L' L h] at hquot
  exact Nat.cast_pos.mp hquot

/-- A full discrete sublattice $L' \le L$ of a discrete lattice $L$ satisfies $1 \le [L : L']$. -/
theorem eucArakelovOne_le_relIndex {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L) :
    1 ≤ L'.toAddSubgroup.relIndex L.toAddSubgroup :=
  Nat.succ_le_of_lt (eucArakelovRelIndex_pos h)

/-- For nested full discrete lattices $L' \le L$, the exponential volume norm divides by
$[L : L']$. -/
theorem eucArakelovNorm_eq_div_relIndex {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L) :
    eucArakelovNorm L' =
      eucArakelovNorm L / (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) := by
  have : IsZLattice ℝ L := IsZLattice.of_le h
  rw [eucArakelovNorm_eq_inv_covolume L', eucArakelovNorm_eq_inv_covolume L]
  rw [eucArakelovCovolume_eq_mul_relIndex h, mul_inv, div_eq_mul_inv]

/-- **Finite-index sublattice degree drop**: for full discrete lattices $L' \le L$ in $E$,
$\widehat{\deg}_{\mathrm{Euc}}(L') = \widehat{\deg}_{\mathrm{Euc}}(L) - \log [L : L']$. -/
theorem eucArakelovDegree_eq_sub_log_relIndex {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L) :
    eucArakelovDegree L' =
      eucArakelovDegree L - Real.log (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) := by
  have : IsZLattice ℝ L := IsZLattice.of_le h
  have hcov : ZLattice.covolume L volume ≠ 0 := ZLattice.covolume_ne_zero L volume
  have hrel : (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (eucArakelovRelIndex_pos h).ne'
  rw [eucArakelovDegree_def, eucArakelovCovolume_eq_mul_relIndex h]
  rw [Real.log_mul hcov hrel, eucArakelovDegree_def]
  ring

/-- **Finite-index sublattice slope drop**: for full discrete lattices $L' \le L$ in $E$,
$\widehat{\mu}_{\mathrm{Euc}}(L') = \widehat{\mu}_{\mathrm{Euc}}(L) -
\log [L : L'] / \dim_{\mathbb{R}} E$. -/
theorem eucArakelovSlope_eq_sub_log_relIndex_div {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L) :
    eucArakelovSlope L' =
      eucArakelovSlope L -
        Real.log (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) / (Module.finrank ℝ E : ℝ) := by
  rw [eucArakelovSlope_def, eucArakelovDegree_eq_sub_log_relIndex h, sub_div]
  rw [← eucArakelovSlope_def]

/-- **Monotonicity of Euclidean Arakelov degree**: if $L' \le L$ with $L'$ full and discrete and
$L$ discrete, then $\widehat{\deg}_{\mathrm{Euc}}(L') \le \widehat{\deg}_{\mathrm{Euc}}(L)$. -/
theorem eucArakelovDegree_le_of_le {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L) :
    eucArakelovDegree L' ≤ eucArakelovDegree L := by
  have h1 : (1 : ℝ) ≤ (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) := by
    exact_mod_cast eucArakelovOne_le_relIndex h
  have hlog : 0 ≤ Real.log (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) := Real.log_nonneg h1
  rw [eucArakelovDegree_eq_sub_log_relIndex h]
  linarith

/-- **Monotonicity of Euclidean Arakelov slope**: if $L' \le L$ with $L'$ full and discrete and
$L$ discrete, then $\widehat{\mu}_{\mathrm{Euc}}(L') \le \widehat{\mu}_{\mathrm{Euc}}(L)$. -/
theorem eucArakelovSlope_le_of_le {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L) :
    eucArakelovSlope L' ≤ eucArakelovSlope L := by
  rw [eucArakelovSlope_def, eucArakelovSlope_def]
  exact div_le_div_of_nonneg_right (eucArakelovDegree_le_of_le h) (Nat.cast_nonneg _)

/-- When $L' < L$ for full discrete lattices, the relative index satisfies $1 < [L : L']$. -/
theorem eucArakelovOne_lt_relIndex_of_lt {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' < L) :
    1 < L'.toAddSubgroup.relIndex L.toAddSubgroup := by
  refine lt_of_le_of_ne (eucArakelovOne_le_relIndex h.le) fun heq ↦ ?_
  have hsub : L.toAddSubgroup ≤ L'.toAddSubgroup := AddSubgroup.relIndex_eq_one.mp heq.symm
  exact h.not_ge fun x hx ↦ hsub hx

/-- Strict Euclidean Arakelov degree drop whenever $L' \le L$ and $1 < [L : L']$. -/
theorem eucArakelovDegree_lt_of_one_lt_relIndex {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L)
    (hrel : 1 < L'.toAddSubgroup.relIndex L.toAddSubgroup) :
    eucArakelovDegree L' < eucArakelovDegree L := by
  have h1 : (1 : ℝ) < (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) := by
    exact_mod_cast hrel
  have hlog : 0 < Real.log (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) := Real.log_pos h1
  rw [eucArakelovDegree_eq_sub_log_relIndex h]
  linarith

/-- **Strict monotonicity of Euclidean Arakelov degree**: if $L' < L$ with $L'$ full and discrete
and $L$ discrete, then $\widehat{\deg}_{\mathrm{Euc}}(L') < \widehat{\deg}_{\mathrm{Euc}}(L)$. -/
theorem eucArakelovDegree_lt_of_lt {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' < L) :
    eucArakelovDegree L' < eucArakelovDegree L :=
  eucArakelovDegree_lt_of_one_lt_relIndex h.le (eucArakelovOne_lt_relIndex_of_lt h)

/-- For $L' \le L$, equality $\widehat{\deg}_{\mathrm{Euc}}(L') = \widehat{\deg}_{\mathrm{Euc}}(L)$
holds iff $L' = L$. -/
theorem eucArakelovDegree_eq_iff_eq_of_le {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' ≤ L) :
    eucArakelovDegree L' = eucArakelovDegree L ↔ L' = L := by
  constructor
  · intro heq
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact absurd heq (eucArakelovDegree_lt_of_lt hlt).ne
    · rfl
  · rintro rfl
    rfl

/-- **Strict monotonicity of Euclidean Arakelov slope**: if $L' < L$ with $L'$ full and discrete
and $L$ discrete, then $\widehat{\mu}_{\mathrm{Euc}}(L') < \widehat{\mu}_{\mathrm{Euc}}(L)$. -/
theorem eucArakelovSlope_lt_of_lt {L' L : Submodule ℤ E} [DiscreteTopology L']
    [IsZLattice ℝ L'] [DiscreteTopology L] (h : L' < L) :
    eucArakelovSlope L' < eucArakelovSlope L := by
  obtain ⟨x, _, hxL'⟩ := IsConcreteLE.exists_of_lt h
  have hx0 : x ≠ 0 := fun h0 ↦ hxL' (h0 ▸ L'.zero_mem)
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  have hfin : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [eucArakelovSlope_def, eucArakelovSlope_def]
  exact div_lt_div_of_pos_right (eucArakelovDegree_lt_of_lt h) hfin

end SublatticeIndex

/-! ### 4. Concrete Diagonal Euclidean Lattices in `EuclideanSpace ℝ (Fin n)` -/

section DiagonalLattice

/-- The scaled standard real basis $(\alpha_i e_i)_{i \in \mathrm{Fin}\,n}$ of
`EuclideanSpace ℝ (Fin n)` associated to positive diagonal weights $\alpha_i > 0$. -/
noncomputable def eucArakelovDiagBasis {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.unitsSMul (fun i ↦ Units.mk0 (α i) (hα i).ne')

/-- The $i$-th vector of `eucArakelovDiagBasis α hα` is $\alpha_i \cdot e_i$. -/
@[simp]
theorem eucArakelovDiagBasis_apply {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) (i : Fin n) :
    eucArakelovDiagBasis α hα i = α i • EuclideanSpace.single i (1 : ℝ) := by
  rw [eucArakelovDiagBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- The $i$-th coordinate of $x \in \mathbb{R}^n$ in `eucArakelovDiagBasis α hα` is
$(\alpha_i)^{-1} x_i$. -/
@[simp]
theorem eucArakelovDiagBasis_repr_apply {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (eucArakelovDiagBasis α hα).repr x i = (α i)⁻¹ * x i := by
  rw [eucArakelovDiagBasis, Basis.repr_unitsSMul, Units.smul_def, Units.val_inv_eq_inv_val]
  rw [Units.val_mk0, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [smul_eq_mul]

/-- The *diagonal Euclidean lattice* $\Lambda(\alpha) = \bigoplus_{i=1}^n \mathbb{Z}(\alpha_i e_i)$
in `EuclideanSpace ℝ (Fin n)` generated by `α i • EuclideanSpace.single i 1` ($\alpha_i > 0$). -/
noncomputable def eucArakelovDiagLattice {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (eucArakelovDiagBasis α hα))

/-- Definitional unfolding of `ZLattice.eucArakelovDiagLattice`. -/
theorem eucArakelovDiagLattice_def {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    eucArakelovDiagLattice α hα = Submodule.span ℤ (Set.range (eucArakelovDiagBasis α hα)) := rfl

/-- `eucArakelovDiagLattice α hα` equals the $\mathbb{Z}$-span of
`fun i ↦ α i • EuclideanSpace.single i 1`. -/
theorem eucArakelovDiagLattice_eq_span_single {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    eucArakelovDiagLattice α hα =
      Submodule.span ℤ (Set.range fun i : Fin n ↦ α i • EuclideanSpace.single i (1 : ℝ)) := by
  rw [eucArakelovDiagLattice_def]
  congr 1
  ext x
  simp only [Set.mem_range, eucArakelovDiagBasis_apply]

/-- Coordinatewise characterization of membership in `eucArakelovDiagLattice α hα`:
$x \in \Lambda(\alpha)$ iff each coordinate $x_i$ is an integer multiple of $\alpha_i$. -/
@[simp]
theorem eucArakelovMem_diagLattice_iff {n : ℕ} {α : Fin n → ℝ} {hα : ∀ i, 0 < α i}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ eucArakelovDiagLattice α hα ↔ ∀ i : Fin n, ∃ z : ℤ, x i = (z : ℝ) * α i := by
  rw [eucArakelovDiagLattice_def, (eucArakelovDiagBasis α hα).mem_span_iff_repr_mem ℤ]
  refine forall_congr' fun i ↦ ?_
  rw [eucArakelovDiagBasis_repr_apply]
  constructor
  · rintro ⟨z, hz⟩
    have hne : α i ≠ 0 := (hα i).ne'
    simp only [eq_intCast] at hz
    refine ⟨z, ?_⟩
    calc x i = α i * ((α i)⁻¹ * x i) := (mul_inv_cancel_left₀ hne (x i)).symm
      _ = α i * (z : ℝ) := by rw [← hz]
      _ = (z : ℝ) * α i := mul_comm _ _
  · rintro ⟨z, hz⟩
    have hne : α i ≠ 0 := (hα i).ne'
    refine ⟨z, ?_⟩
    rw [hz, mul_comm (z : ℝ) (α i), inv_mul_cancel_left₀ hne]
    simp

/-- Each generator $\alpha_i e_i$ belongs to `eucArakelovDiagLattice α hα`. -/
theorem eucArakelovSingle_mem_diagLattice {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (i : Fin n) : α i • EuclideanSpace.single i (1 : ℝ) ∈ eucArakelovDiagLattice α hα := by
  rw [← eucArakelovDiagBasis_apply α hα i, eucArakelovDiagLattice_def]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- `eucArakelovDiagLattice α hα` carries the discrete subspace topology. -/
theorem eucArakelovDiagLattice_discreteTopology {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    DiscreteTopology (eucArakelovDiagLattice α hα) := by
  rw [eucArakelovDiagLattice_def]
  infer_instance

/-- `eucArakelovDiagLattice α hα` is a full $\mathbb{Z}$-lattice in `EuclideanSpace ℝ (Fin n)`. -/
theorem eucArakelovDiagLattice_isZLattice {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    [DiscreteTopology (eucArakelovDiagLattice α hα)] :
    IsZLattice ℝ (eucArakelovDiagLattice α hα) := by
  refine ⟨?_⟩
  rw [eucArakelovDiagLattice_def]
  exact ZSpan.span_top (eucArakelovDiagBasis α hα)

/-- The Gram matrix of `eucArakelovDiagBasis α hα` is
$\mathrm{diag}(\alpha_1^2, \dots, \alpha_n^2)$. -/
theorem eucArakelovGram_diagBasis {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    Matrix.gram ℝ (eucArakelovDiagBasis α hα) = Matrix.diagonal (fun i : Fin n ↦ α i ^ 2) := by
  ext i j
  rw [Matrix.gram_apply, eucArakelovDiagBasis_apply, eucArakelovDiagBasis_apply]
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
  simp only [conj_trivial, one_mul, PiLp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [sq]
  · simp [hij]

/-- **Exact covolume of a diagonal Euclidean lattice**:
$\mathrm{covol}(\Lambda(\alpha)) = \prod_{i=1}^n \alpha_i$. -/
@[simp]
theorem eucArakelovCovolume_diagLattice {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    ZLattice.covolume (eucArakelovDiagLattice α hα) volume = ∏ i : Fin n, α i := by
  have : DiscreteTopology (eucArakelovDiagLattice α hα) :=
    eucArakelovDiagLattice_discreteTopology α hα
  have : IsZLattice ℝ (eucArakelovDiagLattice α hα) := eucArakelovDiagLattice_isZLattice α hα
  have hprod_pos : 0 < ∏ i : Fin n, α i := Finset.prod_pos fun i _ ↦ hα i
  have hcov_pos : 0 < ZLattice.covolume (eucArakelovDiagLattice α hα) volume :=
    ZLattice.covolume_pos (eucArakelovDiagLattice α hα) volume
  have hsq : ZLattice.covolume (eucArakelovDiagLattice α hα) volume ^ 2 =
      (∏ i : Fin n, α i) ^ 2 := by
    rw [eucArakelovDiagLattice_def, ZLattice.covolume_span_sq_eq_det_gram]
    rw [eucArakelovGram_diagBasis α hα, Matrix.det_diagonal, Finset.prod_pow]
  exact (pow_left_inj₀ hcov_pos.le hprod_pos.le two_ne_zero).mp hsq

/-- **Exact exponential volume norm of a diagonal Euclidean lattice**:
$\mathcal{N}_{\mathrm{Euc}}(\Lambda(\alpha)) = \prod_{i=1}^n \alpha_i^{-1}$. -/
@[simp]
theorem eucArakelovNorm_diagLattice {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    eucArakelovNorm (eucArakelovDiagLattice α hα) = ∏ i : Fin n, (α i)⁻¹ := by
  have : DiscreteTopology (eucArakelovDiagLattice α hα) :=
    eucArakelovDiagLattice_discreteTopology α hα
  have : IsZLattice ℝ (eucArakelovDiagLattice α hα) := eucArakelovDiagLattice_isZLattice α hα
  rw [eucArakelovNorm_eq_inv_covolume, eucArakelovCovolume_diagLattice α hα]
  rw [Finset.prod_inv_distrib]

/-- **Exact Euclidean Arakelov degree of a diagonal lattice**:
$\widehat{\deg}_{\mathrm{Euc}}(\Lambda(\alpha)) = -\sum_{i=1}^n \log \alpha_i$. -/
@[simp]
theorem eucArakelovDegree_diagLattice {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    eucArakelovDegree (eucArakelovDiagLattice α hα) = -∑ i : Fin n, Real.log (α i) := by
  rw [eucArakelovDegree_def, eucArakelovCovolume_diagLattice α hα]
  rw [Real.log_prod fun i _ ↦ (hα i).ne']

/-- **Exact Euclidean Arakelov slope of a diagonal lattice**:
$\widehat{\mu}_{\mathrm{Euc}}(\Lambda(\alpha)) = -(\sum_{i=1}^n \log \alpha_i) / n$. -/
@[simp]
theorem eucArakelovSlope_diagLattice {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    eucArakelovSlope (eucArakelovDiagLattice α hα) = -(∑ i : Fin n, Real.log (α i)) / (n : ℝ) := by
  rw [eucArakelovSlope_def, eucArakelovDegree_diagLattice α hα, finrank_euclideanSpace_fin]

/-- The Euclidean dual of $\Lambda(\alpha)$ is $\Lambda(\alpha^{-1})$. -/
theorem eucArakelovDual_diagLattice {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    ZLattice.dual (eucArakelovDiagLattice α hα) =
      eucArakelovDiagLattice (fun i ↦ (α i)⁻¹) (fun i ↦ inv_pos.mpr (hα i)) := by
  ext y
  rw [ZLattice.mem_dual, eucArakelovMem_diagLattice_iff]
  constructor
  · intro hy i
    obtain ⟨m, hm⟩ := hy (α i • EuclideanSpace.single i (1 : ℝ))
      (eucArakelovSingle_mem_diagLattice α hα i)
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right] at hm
    simp only [conj_trivial, one_mul] at hm
    have hne : α i ≠ 0 := (hα i).ne'
    refine ⟨m, ?_⟩
    calc y i = (α i * y i) * (α i)⁻¹ := by
          rw [mul_comm (α i) (y i), mul_inv_cancel_right₀ hne]
      _ = (m : ℝ) * (α i)⁻¹ := by rw [hm]
  · intro hy x hx
    rw [eucArakelovMem_diagLattice_iff] at hx
    choose a ha using hy
    choose b hb using hx
    refine ⟨∑ i : Fin n, a i * b i, ?_⟩
    have hsum : ⟪y, x⟫ = ∑ i : Fin n, x i * y i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
    rw [hsum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : α i ≠ 0 := (hα i).ne'
    rw [hb i, ha i, Int.cast_mul]
    calc (b i : ℝ) * α i * ((a i : ℝ) * (α i)⁻¹)
        = (a i : ℝ) * (b i : ℝ) * (α i * (α i)⁻¹) := by ring
      _ = (a i : ℝ) * (b i : ℝ) := by rw [mul_inv_cancel₀ hne, mul_one]

end DiagonalLattice

/-! ### 5. Unimodular $\mathbb{Z}^n$ Witness, $2\mathbb{Z}^n$, and Sharpness Counterexample -/

section WitnessesAndCounterexample

/-- The standard unimodular Euclidean lattice $\mathbb{Z}^n := \Lambda(1, \dots, 1)$. -/
noncomputable def eucArakelovStdLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  eucArakelovDiagLattice (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ one_pos)

/-- Definitional unfolding of `ZLattice.eucArakelovStdLattice`. -/
theorem eucArakelovStdLattice_def (n : ℕ) :
    eucArakelovStdLattice n =
      eucArakelovDiagLattice (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ one_pos) := rfl

/-- Membership in `eucArakelovStdLattice n` holds iff every coordinate is an integer. -/
@[simp]
theorem eucArakelovMem_stdLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ eucArakelovStdLattice n ↔ ∀ i : Fin n, ∃ z : ℤ, x i = z := by
  rw [eucArakelovStdLattice_def, eucArakelovMem_diagLattice_iff]
  simp only [mul_one]

/-- `eucArakelovStdLattice n` equals the $\mathbb{Z}$-span of
`EuclideanSpace.basisFun (Fin n) ℝ`. -/
theorem eucArakelovStdLattice_eq_span_basisFun (n : ℕ) :
    eucArakelovStdLattice n =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := by
  rw [eucArakelovStdLattice_def, eucArakelovDiagLattice_eq_span_single]
  congr 1
  ext x
  simp only [Set.mem_range, one_smul, EuclideanSpace.basisFun_apply]

/-- `eucArakelovStdLattice n` carries the discrete subspace topology. -/
theorem eucArakelovStdLattice_discreteTopology (n : ℕ) :
    DiscreteTopology (eucArakelovStdLattice n) :=
  eucArakelovDiagLattice_discreteTopology _ _

/-- `eucArakelovStdLattice n` is a full $\mathbb{Z}$-lattice in `EuclideanSpace ℝ (Fin n)`. -/
theorem eucArakelovStdLattice_isZLattice (n : ℕ)
    [DiscreteTopology (eucArakelovStdLattice n)] :
    IsZLattice ℝ (eucArakelovStdLattice n) := by
  refine ⟨?_⟩
  rw [eucArakelovStdLattice_def, eucArakelovDiagLattice_def]
  exact ZSpan.span_top _

/-- The standard Euclidean lattice $\mathbb{Z}^n \subseteq \mathbb{R}^n$ is unimodular. -/
theorem eucArakelovStdLattice_isUnimodular (n : ℕ) :
    ZLattice.IsUnimodular (eucArakelovStdLattice n) := by
  rw [eucArakelovStdLattice_eq_span_basisFun]
  exact ZLattice.isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- The standard Euclidean lattice $\mathbb{Z}^n$ has covolume $1$. -/
@[simp]
theorem eucArakelovCovolume_stdLattice (n : ℕ) :
    ZLattice.covolume (eucArakelovStdLattice n) volume = 1 := by
  rw [eucArakelovStdLattice_def, eucArakelovCovolume_diagLattice, Finset.prod_const_one]

/-- The standard Euclidean lattice $\mathbb{Z}^n$ has exponential volume norm $1$. -/
@[simp]
theorem eucArakelovNorm_stdLattice (n : ℕ) :
    eucArakelovNorm (eucArakelovStdLattice n) = 1 := by
  rw [eucArakelovStdLattice_def, eucArakelovNorm_diagLattice]
  simp

/-- The standard Euclidean lattice $\mathbb{Z}^n$ has Euclidean Arakelov degree $0$. -/
@[simp]
theorem eucArakelovDegree_stdLattice (n : ℕ) :
    eucArakelovDegree (eucArakelovStdLattice n) = 0 := by
  rw [eucArakelovStdLattice_def, eucArakelovDegree_diagLattice]
  simp

/-- The standard Euclidean lattice $\mathbb{Z}^n$ has Euclidean Arakelov slope $0$. -/
@[simp]
theorem eucArakelovSlope_stdLattice (n : ℕ) :
    eucArakelovSlope (eucArakelovStdLattice n) = 0 := by
  rw [eucArakelovSlope_def, eucArakelovDegree_stdLattice, zero_div]

/-- The even index-$2^n$ sublattice $2\mathbb{Z}^n := \Lambda(2, \dots, 2)$ in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eucArakelovTwoStdLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  eucArakelovDiagLattice (fun _ : Fin n ↦ (2 : ℝ)) (fun _ ↦ two_pos)

/-- Definitional unfolding of `ZLattice.eucArakelovTwoStdLattice`. -/
theorem eucArakelovTwoStdLattice_def (n : ℕ) :
    eucArakelovTwoStdLattice n =
      eucArakelovDiagLattice (fun _ : Fin n ↦ (2 : ℝ)) (fun _ ↦ two_pos) := rfl

/-- Membership in `eucArakelovTwoStdLattice n` holds iff every coordinate is an even integer. -/
@[simp]
theorem eucArakelovMem_twoStdLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ eucArakelovTwoStdLattice n ↔ ∀ i : Fin n, ∃ z : ℤ, x i = (z : ℝ) * 2 := by
  rw [eucArakelovTwoStdLattice_def, eucArakelovMem_diagLattice_iff]

/-- `eucArakelovTwoStdLattice n` carries the discrete subspace topology. -/
theorem eucArakelovTwoStdLattice_discreteTopology (n : ℕ) :
    DiscreteTopology (eucArakelovTwoStdLattice n) :=
  eucArakelovDiagLattice_discreteTopology _ _

/-- `eucArakelovTwoStdLattice n` is a full $\mathbb{Z}$-lattice in `EuclideanSpace ℝ (Fin n)`. -/
theorem eucArakelovTwoStdLattice_isZLattice (n : ℕ)
    [DiscreteTopology (eucArakelovTwoStdLattice n)] :
    IsZLattice ℝ (eucArakelovTwoStdLattice n) := by
  refine ⟨?_⟩
  rw [eucArakelovTwoStdLattice_def, eucArakelovDiagLattice_def]
  exact ZSpan.span_top _

/-- For $c > 0$, $c \cdot \mathbb{Z}^n$ coincides with the constant-weight diagonal lattice
$\Lambda(c, \dots, c)$. -/
theorem eucArakelovSmul_stdLattice_eq_diagLattice {n : ℕ} {c : ℝ} (hc0 : 0 < c) :
    c • eucArakelovStdLattice n = eucArakelovDiagLattice (fun _ : Fin n ↦ c) (fun _ ↦ hc0) := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists, eucArakelovMem_diagLattice_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [eucArakelovMem_stdLattice_iff] at hy
    obtain ⟨z, hz⟩ := hy i
    refine ⟨z, ?_⟩
    change c * y i = (z : ℝ) * c
    rw [hz, mul_comm]
  · intro hx
    choose z hz using hx
    refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ (z i : ℝ)), ?_, ?_⟩
    · rw [eucArakelovMem_stdLattice_iff]
      exact fun i ↦ ⟨z i, rfl⟩
    · ext i
      change c * (z i : ℝ) = x i
      rw [hz i, mul_comm]

/-- `eucArakelovTwoStdLattice n` coincides with $(2 : \mathbb{R}) \cdot \mathbb{Z}^n$. -/
theorem eucArakelovTwoStdLattice_eq_two_smul (n : ℕ) :
    eucArakelovTwoStdLattice n = (2 : ℝ) • eucArakelovStdLattice n :=
  (eucArakelovSmul_stdLattice_eq_diagLattice two_pos).symm

/-- Inclusion $2\mathbb{Z}^n \le \mathbb{Z}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
theorem eucArakelovTwoStdLattice_le_stdLattice (n : ℕ) :
    eucArakelovTwoStdLattice n ≤ eucArakelovStdLattice n := by
  intro x hx
  rw [eucArakelovMem_twoStdLattice_iff] at hx
  rw [eucArakelovMem_stdLattice_iff]
  intro i
  obtain ⟨z, hz⟩ := hx i
  exact ⟨2 * z, by rw [hz, Int.cast_mul, Int.cast_ofNat, mul_comm]⟩

/-- Strict sublattice containment $2\mathbb{Z}^n < \mathbb{Z}^n$ whenever $n \ge 1$. -/
theorem eucArakelovTwoStdLattice_lt_stdLattice {n : ℕ} (hn : 1 ≤ n) :
    eucArakelovTwoStdLattice n < eucArakelovStdLattice n := by
  refine lt_of_le_of_ne (eucArakelovTwoStdLattice_le_stdLattice n) fun heq ↦ ?_
  let i₀ : Fin n := ⟨0, hn⟩
  have hmem1 : EuclideanSpace.single i₀ (1 : ℝ) ∈ eucArakelovStdLattice n := by
    simpa [one_smul] using
      eucArakelovSingle_mem_diagLattice (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ one_pos) i₀
  rw [← heq, eucArakelovMem_twoStdLattice_iff] at hmem1
  obtain ⟨z, hz⟩ := hmem1 i₀
  have h1 : (1 : ℝ) = (z : ℝ) * 2 := by simpa using hz
  have h1z : (1 : ℤ) = z * 2 := by exact_mod_cast h1
  omega

/-- The sublattice $2\mathbb{Z}^n \subseteq \mathbb{R}^n$ has covolume $2^n$. -/
@[simp]
theorem eucArakelovCovolume_twoStdLattice (n : ℕ) :
    ZLattice.covolume (eucArakelovTwoStdLattice n) volume = (2 : ℝ) ^ n := by
  rw [eucArakelovTwoStdLattice_def, eucArakelovCovolume_diagLattice]
  simp

/-- The relative index of $2\mathbb{Z}^n$ inside $\mathbb{Z}^n$ equals $2^n$. -/
@[simp]
theorem eucArakelovRelIndex_twoStdLattice (n : ℕ) :
    (eucArakelovTwoStdLattice n).toAddSubgroup.relIndex
      (eucArakelovStdLattice n).toAddSubgroup = 2 ^ n := by
  have : DiscreteTopology (eucArakelovTwoStdLattice n) :=
    eucArakelovTwoStdLattice_discreteTopology n
  have : IsZLattice ℝ (eucArakelovTwoStdLattice n) :=
    eucArakelovTwoStdLattice_isZLattice n
  have : DiscreteTopology (eucArakelovStdLattice n) :=
    eucArakelovStdLattice_discreteTopology n
  have hcov := eucArakelovCovolume_eq_mul_relIndex (eucArakelovTwoStdLattice_le_stdLattice n)
  rw [eucArakelovCovolume_twoStdLattice, eucArakelovCovolume_stdLattice, one_mul] at hcov
  exact_mod_cast hcov.symm

/-- The sublattice $2\mathbb{Z}^n \subseteq \mathbb{R}^n$ has Euclidean Arakelov degree
$-n \log 2$. -/
@[simp]
theorem eucArakelovDegree_twoStdLattice (n : ℕ) :
    eucArakelovDegree (eucArakelovTwoStdLattice n) = -(n : ℝ) * Real.log 2 := by
  rw [eucArakelovTwoStdLattice_def, eucArakelovDegree_diagLattice]
  simp [neg_mul]

/-- In positive dimension $n \ge 1$, $\widehat{\deg}_{\mathrm{Euc}}(2\mathbb{Z}^n) < 0$. -/
theorem eucArakelovDegree_twoStdLattice_neg {n : ℕ} (hn : 1 ≤ n) :
    eucArakelovDegree (eucArakelovTwoStdLattice n) < 0 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [eucArakelovDegree_twoStdLattice]
  nlinarith

/-- In positive dimension $n \ge 1$, $2\mathbb{Z}^n$ has Euclidean Arakelov slope $-\log 2$. -/
theorem eucArakelovSlope_twoStdLattice {n : ℕ} (hn : 1 ≤ n) :
    eucArakelovSlope (eucArakelovTwoStdLattice n) = -Real.log 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [eucArakelovSlope_def, eucArakelovDegree_twoStdLattice, finrank_euclideanSpace_fin]
  rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hnR]

/-- In positive dimension $n \ge 1$, $\widehat{\mu}_{\mathrm{Euc}}(2\mathbb{Z}^n) < 0$. -/
theorem eucArakelovSlope_twoStdLattice_neg {n : ℕ} (hn : 1 ≤ n) :
    eucArakelovSlope (eucArakelovTwoStdLattice n) < 0 := by
  rw [eucArakelovSlope_twoStdLattice hn, Left.neg_neg_iff]
  exact Real.log_pos one_lt_two

/-- Exact Euclidean Arakelov degree of $c \cdot \mathbb{Z}^n$ ($c > 0$):
$\widehat{\deg}_{\mathrm{Euc}}(c \cdot \mathbb{Z}^n) = -n \log c$. -/
theorem eucArakelovDegree_smul_stdLattice {n : ℕ} {c : ℝ} (hc0 : 0 < c) :
    eucArakelovDegree (c • eucArakelovStdLattice n) = -(n : ℝ) * Real.log c := by
  rw [eucArakelovSmul_stdLattice_eq_diagLattice hc0, eucArakelovDegree_diagLattice]
  simp [neg_mul]

/-- Exact Euclidean Arakelov slope of $c \cdot \mathbb{Z}^n$ ($c > 0$, $n \ge 1$):
$\widehat{\mu}_{\mathrm{Euc}}(c \cdot \mathbb{Z}^n) = -\log c$. -/
theorem eucArakelovSlope_smul_stdLattice {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c) :
    eucArakelovSlope (c • eucArakelovStdLattice n) = -Real.log c := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [eucArakelovSlope_def, eucArakelovDegree_smul_stdLattice hc0, finrank_euclideanSpace_fin]
  rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hnR]

/-- For $n \ge 1$ and $0 < c < 1$, $c \cdot \mathbb{Z}^n$ has strictly positive degree
$-n \log c > 0$. -/
theorem eucArakelovDegree_smul_stdLattice_pos {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) : 0 < eucArakelovDegree (c • eucArakelovStdLattice n) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log c < 0 := Real.log_neg hc0 hc1
  rw [eucArakelovDegree_smul_stdLattice hc0]
  nlinarith

/-- For $n \ge 1$ and $0 < c < 1$, $c \cdot \mathbb{Z}^n$ has strictly positive slope
$-\log c > 0$. -/
theorem eucArakelovSlope_smul_stdLattice_pos {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) : 0 < eucArakelovSlope (c • eucArakelovStdLattice n) := by
  rw [eucArakelovSlope_smul_stdLattice hn hc0, Left.neg_pos_iff]
  exact Real.log_neg hc0 hc1

/-- For $n \ge 1$ and $0 < c < 1$, $c \cdot \mathbb{Z}^n \not\le \mathbb{Z}^n$. -/
theorem eucArakelovNot_smul_stdLattice_le {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) : ¬ (c • eucArakelovStdLattice n ≤ eucArakelovStdLattice n) := by
  intro hle
  let i₀ : Fin n := ⟨0, hn⟩
  have hmem : c • EuclideanSpace.single i₀ (1 : ℝ) ∈ c • eucArakelovStdLattice n := by
    rw [eucArakelovSmul_stdLattice_eq_diagLattice hc0]
    exact eucArakelovSingle_mem_diagLattice (fun _ : Fin n ↦ c) (fun _ ↦ hc0) i₀
  obtain ⟨z, hz⟩ := eucArakelovMem_stdLattice_iff.mp (hle hmem) i₀
  have hcz : c = (z : ℝ) := by simpa using hz
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hcz ▸ hc0
  have hz1 : z < (1 : ℤ) := by exact_mod_cast hcz ▸ hc1
  omega

/-- **Sharpness counterexample**: for $n \ge 1$ and $0 < c < 1$,
$\widehat{\deg}_{\mathrm{Euc}}(\mathbb{Z}^n) < \widehat{\deg}_{\mathrm{Euc}}(c \cdot \mathbb{Z}^n)$
and $c \cdot \mathbb{Z}^n \not\le \mathbb{Z}^n$. -/
theorem eucArakelovDilation_sharpness_counterexample {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    eucArakelovDegree (eucArakelovStdLattice n) <
        eucArakelovDegree (c • eucArakelovStdLattice n) ∧
      ¬ (c • eucArakelovStdLattice n ≤ eucArakelovStdLattice n) :=
  ⟨(eucArakelovDegree_stdLattice n).symm ▸ eucArakelovDegree_smul_stdLattice_pos hn hc0 hc1,
    eucArakelovNot_smul_stdLattice_le hn hc0 hc1⟩

end WitnessesAndCounterexample

end ZLattice
