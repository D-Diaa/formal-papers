module

public import PaperLib.Analysis.FoxWright.FoxH
public import PaperLib.Analysis.MellinTransform.Inversion

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# General Univariate Fox $H$-Function $H_{p,q}^{m,n}$

Develops the general univariate Fox $H$-function
$$H_{p,q}^{m,n}\!\left(z \,\middle|\,
  \begin{smallmatrix}(a_1,\alpha_1),\dots,(a_p,\alpha_p)\\
  (b_1,\beta_1),\dots,(b_q,\beta_q)\end{smallmatrix}\right)
  = \frac{1}{2\pi i} \int_{c - i\infty}^{c + i\infty}
    \frac{\prod_{j=1}^m \Gamma(b_j + \beta_j s)\prod_{i=1}^n \Gamma(1 - a_i - \alpha_i s)}
         {\prod_{j=m+1}^q \Gamma(1 - b_j - \beta_j s)\prod_{i=n+1}^p \Gamma(a_i + \alpha_i s)}
    \, z^{-s}\,\mathrm{d}s$$
from genuine Mellin–Barnes vertical line integrals (`mellinInv` and
`MeasureTheory.holomorphicMellinInv`) in the sectorially convergent regime
$\Delta^* = \sum_{j=1}^m \beta_j + \sum_{i=1}^n \alpha_i - \sum_{j=m+1}^q \beta_j -
\sum_{i=n+1}^p \alpha_i > 0$ with straight-line pole separation:

1. **Mellin–Barnes symbol, strip predicates, and contour definitions**:
   `Complex.foxHKernelGen`, `Complex.foxHDeltaStar`, `Complex.InFoxHStrip`,
   `Complex.SeparatesFoxHPoles`, `Complex.foxHAbscissa`, `Complex.FoxHValid`,
     `Complex.sectorialFoxH`,
   and `Real.sectorialFoxH`, together with Schwarz reflection symmetry, consistency with
   `Complex.foxH1110` / `Real.foxH1110`, and `Real`/`ℂ` coercion compatibility.
2. **Stirling vertical decay, abscissa invariance, analyticity, and forward Mellin transform**:
   holomorphy of `Complex.foxHKernelGen` on `{s : ℂ | InFoxHStrip ... s.re}`, uniform vertical
   exponential decay $O(\mathrm{e}^{-\theta_0 |t|})$ for every $\theta_0 < \frac{\pi}{2}\Delta^*$
   on compact sub-intervals of the open convergence strip, Cauchy contour invariance across
   `InFoxHStrip`, power-law bounds `|Real.sectorialFoxH ... x| ≤ C * x ^ (-c)`, principal-branch
   holomorphy on `Complex.slitPlane ∩ {|arg z| < π Δ* / 2}`, real analyticity on `(0, ∞)`,
   Borel measurability, and forward Mellin inversion `Real.hasMellin_sectorialFoxH`.

## Main declarations

* `Complex.foxHKernelGen`, `Complex.foxHDeltaStar`, `Complex.InFoxHStrip`,
  `Complex.SeparatesFoxHPoles`, `Complex.foxHAbscissa`, `Complex.FoxHValid`,
    `Complex.sectorialFoxH`,
  `Real.sectorialFoxH`, `Complex.foxHKernelGen_1011_eq_foxHKernel`,
    `Complex.sectorialFoxH_1011_eq_foxH1110`,
  `Real.sectorialFoxH_1011_eq_foxH1110`, `Complex.foxHKernelGen_conj`,
    `Complex.ofReal_sectorialFoxH`.
* `Complex.differentiableOn_foxHKernelGen`, `Complex.analyticOnNhd_foxHKernelGen`,
  `Complex.exists_norm_foxHKernelGen_le_exp`, `Complex.verticalIntegrable_foxHKernelGen`,
  `Real.sectorialFoxH_eq_mellinInv`, `Real.norm_sectorialFoxH_le_rpow`,
    `Complex.analyticOnNhd_sectorialFoxH_sector`,
  `Complex.analyticOnNhd_sectorialFoxH_slitPlane`, `Complex.analyticOnNhd_sectorialFoxH`,
  `Real.analyticOnNhd_sectorialFoxH`, `Real.continuousOn_sectorialFoxH`,
    `Real.measurable_sectorialFoxH`,
  `Real.hasMellin_sectorialFoxH`, `Real.mellin_sectorialFoxH`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Nat Real Topology

namespace Complex

/-! ### 1. General Mellin–Barnes Symbol, Strip Predicates, and Fox $H$-Function Definitions -/

/-- General Mellin–Barnes Gamma-ratio symbol $\Theta(s)$ of the Fox $H$-function
$H_{p,q}^{m,n}$:
$$\Theta(s) = \frac{\left(\prod_{j < m} \Gamma(b_j + \beta_j s)\right)
  \left(\prod_{i < n} \Gamma(1 - a_i - \alpha_i s)\right)}
  {\left(\prod_{j \ge m} \Gamma(1 - b_j - \beta_j s)\right)
  \left(\prod_{i \ge n} \Gamma(a_i + \alpha_i s)\right)}.$$ -/
def foxHKernelGen (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (s : ℂ) : ℂ :=
  ((∏ j : Fin q, if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + (β j : ℂ) * s) else 1) *
    (∏ i : Fin p, if (i : ℕ) < n then
      Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * s) else 1)) /
  ((∏ j : Fin q, if m ≤ (j : ℕ) then
      Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * s) else 1) *
    (∏ i : Fin p, if n ≤ (i : ℕ) then Complex.Gamma ((a i : ℂ) + (α i : ℂ) * s) else 1))

/-- Function-level unfolding of `Complex.foxHKernelGen`. -/
lemma foxHKernelGen_def (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    foxHKernelGen m n p q a α b β = fun s ↦
      ((∏ j : Fin q, if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + (β j : ℂ) * s) else 1) *
        (∏ i : Fin p, if (i : ℕ) < n then
          Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * s) else 1)) /
      ((∏ j : Fin q, if m ≤ (j : ℕ) then
          Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * s) else 1) *
        (∏ i : Fin p, if n ≤ (i : ℕ) then
          Complex.Gamma ((a i : ℂ) + (α i : ℂ) * s) else 1)) := rfl

/-- Pointwise evaluation of `Complex.foxHKernelGen`. -/
@[simp, grind =]
lemma foxHKernelGen_apply (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (s : ℂ) :
    foxHKernelGen m n p q a α b β s =
      ((∏ j : Fin q, if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + (β j : ℂ) * s) else 1) *
        (∏ i : Fin p, if (i : ℕ) < n then
          Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * s) else 1)) /
      ((∏ j : Fin q, if m ≤ (j : ℕ) then
          Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * s) else 1) *
        (∏ i : Fin p, if n ≤ (i : ℕ) then
          Complex.Gamma ((a i : ℂ) + (α i : ℂ) * s) else 1)) := rfl

/-- Sectorial convergence exponent
$\Delta^* = \sum_{j < m} \beta_j + \sum_{i < n} \alpha_i - \sum_{j \ge m} \beta_j -
\sum_{i \ge n} \alpha_i$ governing exponential decay along vertical lines. -/
def foxHDeltaStar (m n p q : ℕ) (α : Fin p → ℝ) (β : Fin q → ℝ) : ℝ :=
  (∑ j : Fin q, if (j : ℕ) < m then β j else -β j) +
    (∑ i : Fin p, if (i : ℕ) < n then α i else -α i)

/-- Open vertical convergence strip predicate `InFoxHStrip m n p q a α b β σ`:
every left pole abscissa `-b j / β j` (`j < m`) lies strictly to the left of `σ`, and every right
pole abscissa `(1 - a i) / α i` (`i < n`) lies strictly to the right of `σ`. -/
def InFoxHStrip (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (σ : ℝ) : Prop :=
  (∀ j : Fin q, (j : ℕ) < m → -b j / β j < σ) ∧
    (∀ i : Fin p, (i : ℕ) < n → σ < (1 - a i) / α i)

/-- Straight-line pole separation predicate `SeparatesFoxHPoles`: every left pole bound
`-b j / β j` (`j < m`) is strictly smaller than every right pole bound `(1 - a i) / α i`
(`i < n`). -/
def SeparatesFoxHPoles (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) : Prop :=
  ∀ (j : Fin q), (j : ℕ) < m → ∀ (i : Fin p), (i : ℕ) < n → -b j / β j < (1 - a i) / α i

/-- Canonical vertical contour abscissa `foxHAbscissa` lying strictly inside `InFoxHStrip`
whenever `SeparatesFoxHPoles` holds. -/
def foxHAbscissa (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) : ℝ :=
  let L : Finset (Fin q) := Finset.univ.filter fun j ↦ (j : ℕ) < m
  let R : Finset (Fin p) := Finset.univ.filter fun i ↦ (i : ℕ) < n
  if hL : L.Nonempty then
    if hR : R.Nonempty then
      ((L.image fun j ↦ -b j / β j).max' (hL.image _) +
        (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _)) / 2
    else
      (L.image fun j ↦ -b j / β j).max' (hL.image _) + 1
  else if hR : R.Nonempty then
    (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) - 1
  else 0

/-- Admissibility predicate `FoxHValid` for the sectorial vertical Mellin–Barnes integral of
$H_{p,q}^{m,n}$: index bounds `m ≤ q` and `n ≤ p`, positive scaling weights `0 < α i` and
`0 < β j`, positive sector exponent `0 < foxHDeltaStar m n p q α β`, and straight-line pole
separation `SeparatesFoxHPoles`. -/
def FoxHValid (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) : Prop :=
  m ≤ q ∧ n ≤ p ∧ (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧
    0 < foxHDeltaStar m n p q α β ∧ SeparatesFoxHPoles m n p q a α b β

/-- The canonical abscissa `foxHAbscissa` satisfies `InFoxHStrip` whenever
`SeparatesFoxHPoles` holds. -/
lemma foxHAbscissa_mem_inFoxHStrip {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hsep : SeparatesFoxHPoles m n p q a α b β) :
    InFoxHStrip m n p q a α b β (foxHAbscissa m n p q a α b β) := by
  let L : Finset (Fin q) := Finset.univ.filter fun j ↦ (j : ℕ) < m
  let R : Finset (Fin p) := Finset.univ.filter fun i ↦ (i : ℕ) < n
  change InFoxHStrip m n p q a α b β (if hL : L.Nonempty then
    if hR : R.Nonempty then
      ((L.image fun j ↦ -b j / β j).max' (hL.image _) +
        (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _)) / 2
    else (L.image fun j ↦ -b j / β j).max' (hL.image _) + 1
  else if hR : R.Nonempty then
    (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) - 1 else 0)
  by_cases hL : L.Nonempty
  · obtain ⟨j₀, hj₀, hj₀_eq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (L.image fun j ↦ -b j / β j) (hL.image _))
    by_cases hR : R.Nonempty
    · obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (R.image fun i ↦ (1 - a i) / α i) (hR.image _))
      have hlt : (L.image fun j ↦ -b j / β j).max' (hL.image _) <
          (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) := by
        rw [← hj₀_eq, ← hi₀_eq]
        exact hsep j₀ (Finset.mem_filter.mp hj₀).2 i₀ (Finset.mem_filter.mp hi₀).2
      rw [dite_eq_left hL, dite_eq_left hR]
      refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
      · have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hle : -b j / β j ≤ (L.image fun j ↦ -b j / β j).max' (hL.image _) :=
          Finset.le_max' (L.image fun j ↦ -b j / β j) (-b j / β j)
            (Finset.mem_image.mpr ⟨j, hjL, rfl⟩)
        linarith
      · have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hle : (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) ≤ (1 - a i) / α i :=
          Finset.min'_le (R.image fun i ↦ (1 - a i) / α i) ((1 - a i) / α i)
            (Finset.mem_image.mpr ⟨i, hiR, rfl⟩)
        linarith
    · rw [dite_eq_left hL, dite_eq_right hR]
      refine ⟨fun j hj ↦ ?_,
        fun i hi ↦ False.elim (hR ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)⟩
      have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hle : -b j / β j ≤ (L.image fun j ↦ -b j / β j).max' (hL.image _) :=
        Finset.le_max' (L.image fun j ↦ -b j / β j) (-b j / β j)
          (Finset.mem_image.mpr ⟨j, hjL, rfl⟩)
      linarith
  · by_cases hR : R.Nonempty
    · rw [dite_eq_right hL, dite_eq_left hR]
      refine ⟨fun j hj ↦ False.elim (hL ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩),
        fun i hi ↦ ?_⟩
      have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hle : (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) ≤ (1 - a i) / α i :=
        Finset.min'_le (R.image fun i ↦ (1 - a i) / α i) ((1 - a i) / α i)
          (Finset.mem_image.mpr ⟨i, hiR, rfl⟩)
      linarith
    · rw [dite_eq_right hL, dite_eq_right hR]
      exact ⟨fun j hj ↦ False.elim (hL ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩),
        fun i hi ↦ False.elim (hR ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)⟩

/-- Convexity of the open strip `{σ : ℝ | InFoxHStrip ... σ}`: if `σ₁, σ₂` lie in
`InFoxHStrip` and `σ ∈ Icc σ₁ σ₂`, then `σ` lies in `InFoxHStrip`. -/
lemma inFoxHStrip_of_mem_Icc {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ} {σ₁ σ₂ σ : ℝ}
    (h₁ : InFoxHStrip m n p q a α b β σ₁) (h₂ : InFoxHStrip m n p q a α b β σ₂)
    (hσ : σ ∈ Icc σ₁ σ₂) :
    InFoxHStrip m n p q a α b β σ :=
  ⟨fun j hj ↦ (h₁.1 j hj).trans_le hσ.1, fun i hi ↦ hσ.2.trans_lt (h₂.2 i hi)⟩

/-- Openness of the complex vertical convergence strip `{s : ℂ | InFoxHStrip ... s.re}`. -/
lemma isOpen_inFoxHStrip (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    IsOpen {s : ℂ | InFoxHStrip m n p q a α b β s.re} := by
  have heq : {s : ℂ | InFoxHStrip m n p q a α b β s.re} =
      (⋂ j : {j : Fin q // (j : ℕ) < m}, {s : ℂ | -b j.1 / β j.1 < s.re}) ∩
        (⋂ i : {i : Fin p // (i : ℕ) < n}, {s : ℂ | s.re < (1 - a i.1) / α i.1}) := by
    ext s
    simp [InFoxHStrip]
  rw [heq]
  exact (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt Complex.continuous_re continuous_const)

/-- Complex general univariate Fox $H$-function $H_{p,q}^{m,n}(z \mid (a, \alpha); (b, \beta))$,
defined when `FoxHValid m n p q a α b β` holds by the principal-branch vertical Mellin–Barnes
contour integral `MeasureTheory.holomorphicMellinInv (foxHAbscissa ...) (foxHKernelGen ...) z`,
and `0` outside the admissible parameter regime. -/
def sectorialFoxH (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (z : ℂ) : ℂ :=
  @ite ℂ (FoxHValid m n p q a α b β) (Classical.propDecidable _)
    (MeasureTheory.holomorphicMellinInv (foxHAbscissa m n p q a α b β)
      (foxHKernelGen m n p q a α b β) z) 0

/-- Evaluation of `Complex.sectorialFoxH` in the admissible regime `FoxHValid`. -/
@[simp, grind =]
theorem sectorialFoxH_of_valid {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (h : FoxHValid m n p q a α b β) (z : ℂ) :
    sectorialFoxH m n p q a α b β z =
      MeasureTheory.holomorphicMellinInv (foxHAbscissa m n p q a α b β)
        (foxHKernelGen m n p q a α b β) z := by
  unfold sectorialFoxH; split_ifs; rfl

/-- Outside `FoxHValid`, `Complex.sectorialFoxH` takes the value `0`. -/
@[simp, grind =]
theorem sectorialFoxH_of_not_valid {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (h : ¬ FoxHValid m n p q a α b β) (z : ℂ) :
    sectorialFoxH m n p q a α b β z = 0 := by
  unfold sectorialFoxH; split_ifs; rfl

end Complex

namespace Real

/-- Real general univariate Fox $H$-function $H_{p,q}^{m,n}(x \mid (a, \alpha); (b, \beta))$,
defined when `FoxHValid m n p q a α b β` and `0 < x` as the real part of the Mellin–Barnes vertical
line integral `mellinInv (foxHAbscissa ...) (foxHKernelGen ...) x`, and `0` otherwise. -/
def sectorialFoxH (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (x : ℝ) : ℝ :=
  @ite ℝ (Complex.FoxHValid m n p q a α b β ∧ 0 < x) (Classical.propDecidable _)
    ((mellinInv (Complex.foxHAbscissa m n p q a α b β)
      (Complex.foxHKernelGen m n p q a α b β) x).re) 0

/-- Evaluation of `Real.sectorialFoxH` for admissible parameters and `0 < x`. -/
@[simp, grind =]
theorem sectorialFoxH_of_valid {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ} {x : ℝ}
    (h : Complex.FoxHValid m n p q a α b β) (hx : 0 < x) :
    sectorialFoxH m n p q a α b β x =
      (mellinInv (Complex.foxHAbscissa m n p q a α b β)
        (Complex.foxHKernelGen m n p q a α b β) x).re := by
  unfold sectorialFoxH
  split_ifs with hv
  · rfl
  · exact (hv ⟨h, hx⟩).elim

/-- Support vanishing of `Real.sectorialFoxH` on `(-∞, 0]`. -/
@[simp, grind =]
theorem sectorialFoxH_of_nonpos (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ)
    {x : ℝ} (hx : x ≤ 0) :
    sectorialFoxH m n p q a α b β x = 0 := by
  unfold sectorialFoxH
  split_ifs with h
  · exact (not_lt_of_ge hx h.2).elim
  · rfl

/-- Outside `Complex.FoxHValid`, `Real.sectorialFoxH` vanishes identically. -/
@[simp, grind =]
theorem sectorialFoxH_of_not_valid {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (h : ¬ Complex.FoxHValid m n p q a α b β) (x : ℝ) :
    sectorialFoxH m n p q a α b β x = 0 := by
  unfold sectorialFoxH
  split_ifs with hv
  · exact (h hv.1).elim
  · rfl

end Real

namespace Complex

/-! ### 2. Schwarz Reflection, Consistency with `foxH1110`, and Coercion Compatibility -/

/-- Schwarz reflection symmetry $\Theta(\overline{s}) = \overline{\Theta(s)}$ for the general
Fox $H$ symbol with real parameters. -/
theorem foxHKernelGen_conj (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) (s : ℂ) :
    foxHKernelGen m n p q a α b β (starRingEnd ℂ s) =
      starRingEnd ℂ (foxHKernelGen m n p q a α b β s) := by
  rw [foxHKernelGen_apply, foxHKernelGen_apply, map_div₀, map_mul, map_mul,
    map_prod, map_prod, map_prod, map_prod]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [← Complex.Gamma_conj]; simp
      · simp
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [← Complex.Gamma_conj]; simp
      · simp
  · congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [← Complex.Gamma_conj]; simp
      · simp
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [← Complex.Gamma_conj]; simp
      · simp

private lemma mellinInv_conj_eq_self_gen {F : ℂ → ℂ}
    (hF : ∀ s : ℂ, F (starRingEnd ℂ s) = starRingEnd ℂ (F s)) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    starRingEnd ℂ (mellinInv c F x) = mellinInv c F x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  let g : ℝ → ℂ := fun t ↦ (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) • F ((c : ℂ) + (t : ℂ) * I)
  have hg_neg (t : ℝ) : starRingEnd ℂ (g t) = g (-t) := by
    dsimp only [g, smul_eq_mul]
    have hs : starRingEnd ℂ ((c : ℂ) + (t : ℂ) * I) = (c : ℂ) + ((-t : ℝ) : ℂ) * I := by
      simp [mul_neg]
    have hpow : starRingEnd ℂ ((x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I))) =
        (x : ℂ) ^ (-((c : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
      rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← Complex.exp_conj, map_mul,
        map_neg, hs, ← ofReal_log hx.le, conj_ofReal]
    rw [map_mul, hpow, ← hF, hs]
  rw [mellinInv, Complex.real_smul, map_mul, conj_ofReal]
  congr 1
  rw [← integral_conj, funext hg_neg, MeasureTheory.integral_neg_eq_self]

private lemma ofReal_re_mellinInv_foxHKernelGen (m n p q : ℕ) (a α : Fin p → ℝ)
    (b β : Fin q → ℝ) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    ((mellinInv c (foxHKernelGen m n p q a α b β) x).re : ℂ) =
      mellinInv c (foxHKernelGen m n p q a α b β) x := by
  have h := mellinInv_conj_eq_self_gen (foxHKernelGen_conj m n p q a α b β) c hx
  exact Complex.ext (by simp) (by simpa using (Complex.conj_eq_iff_im.mp h).symm)

/-- Specialization of `Complex.foxHKernelGen` at `(m, n, p, q) = (1, 0, 1, 1)` equals
`Complex.foxHKernel`. -/
theorem foxHKernelGen_1011_eq_foxHKernel (a₁ A₁ b₁ B₁ : ℝ) (s : ℂ) :
    foxHKernelGen 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] s = foxHKernel a₁ A₁ b₁ B₁ s := by
  have hnot : ¬ (1 ≤ (0 : ℕ)) := by decide
  simp [foxHKernelGen_apply, foxHKernel_apply, hnot]

private lemma foxHValid_1011_iff {a₁ A₁ b₁ B₁ : ℝ} :
    FoxHValid 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] ↔ 0 < A₁ ∧ A₁ < B₁ := by
  constructor
  · rintro ⟨_, _, hα, _, hΔ, _⟩
    have hA : 0 < A₁ := by simpa using hα 0
    have hΔ' : 0 < B₁ - A₁ := by
      simpa [foxHDeltaStar, Fin.sum_univ_one, sub_eq_add_neg] using hΔ
    exact ⟨hA, sub_pos.mp hΔ'⟩
  · rintro ⟨hA₁, hAB⟩
    refine ⟨le_rfl, Nat.zero_le 1, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i; exact hA₁
    · intro j; fin_cases j; exact hA₁.trans hAB
    · simpa [foxHDeltaStar, Fin.sum_univ_one, sub_eq_add_neg] using sub_pos.mpr hAB
    · intro j _ i hi; exact absurd hi (Nat.not_lt_zero _)

private lemma foxHAbscissa_1011 (a₁ A₁ b₁ B₁ : ℝ) :
    foxHAbscissa 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] = 1 - b₁ / B₁ := by
  let L : Finset (Fin 1) := Finset.univ.filter fun j ↦ (j : ℕ) < 1
  let R : Finset (Fin 1) := Finset.univ.filter fun i ↦ (i : ℕ) < 0
  have hL : L = {0} := by ext j; fin_cases j; simp [L]
  have hR : R = ∅ := by ext i; simp [R]
  have hLne : L.Nonempty := by rw [hL]; exact ⟨0, by simp⟩
  have hRnot : ¬ R.Nonempty := by rw [hR]; simp
  change (if hL' : L.Nonempty then
    if hR' : R.Nonempty then
      ((L.image fun j ↦ -(![b₁] j) / ![B₁] j).max' (hL'.image _) +
        (R.image fun i ↦ (1 - ![a₁] i) / ![A₁] i).min' (hR'.image _)) / 2
    else (L.image fun j ↦ -(![b₁] j) / ![B₁] j).max' (hL'.image _) + 1
  else if hR' : R.Nonempty then
    (R.image fun i ↦ (1 - ![a₁] i) / ![A₁] i).min' (hR'.image _) - 1 else 0) = 1 - b₁ / B₁
  rw [dite_eq_left hLne, dite_eq_right hRnot]
  have himg : L.image (fun j ↦ -(![b₁] j) / ![B₁] j) = {-b₁ / B₁} := by
    rw [hL, Finset.image_singleton]; simp
  simp_rw [himg]
  rw [Finset.max'_singleton]
  ring

/-- Consistency between `Complex.sectorialFoxH 1 0 1 1` and `Complex.foxH1110`. -/
theorem sectorialFoxH_1011_eq_foxH1110 (a₁ A₁ b₁ B₁ : ℝ) (z : ℂ) :
    sectorialFoxH 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] z = foxH1110 a₁ A₁ b₁ B₁ z := by
  by_cases hv : 0 < A₁ ∧ A₁ < B₁
  · rw [sectorialFoxH_of_valid (foxHValid_1011_iff.mpr hv), foxH1110_of_valid hv.1 hv.2,
      foxHAbscissa_1011,
      show foxHKernelGen 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] = foxHKernel a₁ A₁ b₁ B₁ from
        funext (foxHKernelGen_1011_eq_foxHKernel a₁ A₁ b₁ B₁)]
  · rw [sectorialFoxH_of_not_valid (mt foxHValid_1011_iff.mp hv), foxH1110_of_not_valid hv]

/-- Coercion compatibility `(Real.sectorialFoxH ... x : ℂ) = Complex.sectorialFoxH ... x` on
`(0, ∞)` when
`FoxHValid` holds. -/
theorem ofReal_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (h : FoxHValid m n p q a α b β) {x : ℝ} (hx : 0 < x) :
    (Real.sectorialFoxH m n p q a α b β x : ℂ) = sectorialFoxH m n p q a α b β (x : ℂ) := by
  rw [Real.sectorialFoxH_of_valid h hx, sectorialFoxH_of_valid h,
    MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv _ _ hx,
    ofReal_re_mellinInv_foxHKernelGen _ _ _ _ _ _ _ _ _ hx]

end Complex

namespace Real

/-- Consistency between `Real.sectorialFoxH 1 0 1 1` and `Real.foxH1110`. -/
theorem sectorialFoxH_1011_eq_foxH1110 (a₁ A₁ b₁ B₁ x : ℝ) :
    sectorialFoxH 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] x = foxH1110 a₁ A₁ b₁ B₁ x := by
  by_cases hv : 0 < A₁ ∧ A₁ < B₁
  · by_cases hx : 0 < x
    · rw [sectorialFoxH_of_valid (Complex.foxHValid_1011_iff.mpr hv) hx, foxH1110_of_valid hv.1 hv.2
      hx,
        Complex.foxHAbscissa_1011,
        show Complex.foxHKernelGen 1 0 1 1 ![a₁] ![A₁] ![b₁] ![B₁] =
          Complex.foxHKernel a₁ A₁ b₁ B₁ from
            funext (Complex.foxHKernelGen_1011_eq_foxHKernel a₁ A₁ b₁ B₁)]
    · have hx0 : x ≤ 0 := not_lt.mp hx
      rw [sectorialFoxH_of_nonpos _ _ _ _ _ _ _ _ hx0, foxH1110_of_nonpos _ _ _ _ hx0]
  · rw [sectorialFoxH_of_not_valid (mt Complex.foxHValid_1011_iff.mp hv), foxH1110_of_not_valid hv]

end Real

/-! ### 3. Holomorphy, Stirling Vertical Decay, Abscissa Invariance, Analyticity, and Mellin -/

namespace Complex

private lemma arg_eq_arctan_of_re_pos' {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hz
  rw [← Real.arctan_tan harg.1 harg.2, Real.tan_eq_sin_div_cos,
    ← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg, mul_div_mul_left _ _ hn.ne']

private lemma im_mul_arctan_div_eq_abs' (a y : ℝ) :
    y * Real.arctan (y / a) = |y| * Real.arctan (|y| / a) := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg hy, neg_div, Real.arctan_neg, mul_neg, neg_mul, neg_neg]

private lemma log_norm_Gamma_le_of_one_le_re' {z : ℂ} (hz : 1 ≤ z.re) :
    Real.log ‖Complex.Gamma z‖ ≤
      (z.re - 1 / 2) * Real.log ‖z‖ - (Real.pi / 2) * |z.im| +
        Real.log (2 * Real.pi) / 2 + 2 := by
  have hz_pos : 0 < z.re := lt_of_lt_of_le zero_lt_one hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
  have harg_le : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)]
  have hst := (abs_le.mp (TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg_le hz_ne)).2
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have hnorm1 : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have herr : 2 / ‖z‖ ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  have hang : -z.im * z.arg - z.re ≤ -(Real.pi / 2) * |z.im| := by
    rcases eq_or_ne z.im 0 with him0 | him0
    · simp [him0]; linarith
    · have hy : 0 < |z.im| := abs_pos.mpr him0
      rw [arg_eq_arctan_of_re_pos' hz_pos, neg_mul, im_mul_arctan_div_eq_abs',
        ← inv_div z.re |z.im|, Real.arctan_inv_of_pos (by positivity)]
      have hle : |z.im| * Real.arctan (z.re / |z.im|) ≤ z.re :=
        (mul_le_mul_of_nonneg_left (Real.arctan_le_self (by positivity)) hy.le).trans_eq
          (mul_div_cancel₀ _ hy.ne')
      linarith
  linarith

private lemma log_norm_Gamma_ge_of_one_le_re' {z : ℂ} (hz : 1 ≤ z.re) :
    -(Real.pi / 2) * |z.im| - z.re - 2 ≤ Real.log ‖Complex.Gamma z‖ := by
  have hz_pos : 0 < z.re := lt_of_lt_of_le zero_lt_one hz
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos
  have hnorm1 : 1 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have harg_le : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos)]
  have hst := (abs_le.mp (TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg_le hz_ne)).1
  rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
  have herr : 2 / ‖z‖ ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  have hlog_nn : 0 ≤ (z.re - 1 / 2) * Real.log ‖z‖ :=
    mul_nonneg (by linarith) (Real.log_nonneg hnorm1)
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
  have hang : z.im * z.arg ≤ (Real.pi / 2) * |z.im| :=
    (le_abs_self _).trans <| (abs_mul z.im z.arg).trans_le <| by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

private lemma mul_log_le_mul_self_add' {D η x : ℝ} (hD : 0 ≤ D) (hη : 0 < η) (hx : 1 ≤ x) :
    D * Real.log x ≤ η * x + (D + 1) * |Real.log (η / (D + 1))| := by
  have hD1 : 0 < D + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (η / (D + 1)) * x)
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hD1.le
  have hcancel : (D + 1) * (η / (D + 1) * x) = η * x := by field_simp [hD1.ne']
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have habs := neg_le_abs (Real.log (η / (D + 1)))
  nlinarith

private lemma gamma_factor_upper_of_pos (u₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) (σ₁ σ₂ : ℝ) :
    ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((u₀ : ℂ) + (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C * (1 + |t|) ^ D * Real.exp (-(Real.pi / 2) * lam * |t|) := by
  let S : ℝ := max |σ₁| |σ₂|
  let K : ℕ := ⌈1 - (u₀ + lam * σ₁)⌉₊
  let Amax : ℝ := |u₀| + lam * S + K + 1
  have hA_nn : 0 ≤ Amax := by dsimp [Amax, S]; positivity
  let C : ℝ := (lam⁻¹) ^ K * Real.exp (Amax * Real.log (Amax + max lam 1) +
    Real.log (2 * Real.pi) / 2 + 2)
  refine ⟨C, Amax, by positivity, hA_nn, fun σ hσ t ht1 ↦ ?_⟩
  have hσ_abs : |σ| ≤ S := abs_le.mpr
    ⟨by linarith [hσ.1, neg_abs_le σ₁, le_max_left |σ₁| |σ₂|],
     by linarith [hσ.2, le_abs_self σ₂, le_max_right |σ₁| |σ₂|]⟩
  set w : ℂ := (u₀ : ℂ) + (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I)
  set u : ℂ := w + (K : ℂ)
  have hu_re : 1 ≤ u.re := by
    have hceil : 1 - (u₀ + lam * σ₁) ≤ (K : ℝ) := Nat.le_ceil _
    have hre : u.re = u₀ + lam * σ + K := by simp [u, w]
    linarith [mul_le_mul_of_nonneg_left hσ.1 hlam.le]
  have hw_shift : Complex.Gamma u = (∏ j ∈ Finset.range K, (w + (j : ℂ))) * Complex.Gamma w := by
    refine gamma_add_nat_eq_prod_mul w K fun j _ h0 ↦ ?_
    have him : (w + (j : ℂ)).im = lam * t := by simp [w]
    rw [h0, Complex.zero_im] at him
    have ht0 : t = 0 := (mul_eq_zero.mp him.symm).resolve_left hlam.ne'
    rw [ht0, abs_zero] at ht1; linarith
  have hprod_ge : lam ^ K ≤ ∏ j ∈ Finset.range K, ‖w + (j : ℂ)‖ := by
    have hcard : lam ^ K = ∏ _j ∈ Finset.range K, lam := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hcard]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hlam.le) fun j _ ↦ ?_
    have him : |(w + (j : ℂ)).im| = lam * |t| := by
      simp [w, abs_mul, abs_of_pos hlam]
    have h1 : lam ≤ |(w + (j : ℂ)).im| := by rw [him]; nlinarith
    exact h1.trans (Complex.abs_im_le_norm _)
  have hGw_le : ‖Complex.Gamma w‖ ≤ (lam⁻¹) ^ K * ‖Complex.Gamma u‖ := by
    have hmul : lam ^ K * ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma u‖ := by
      calc lam ^ K * ‖Complex.Gamma w‖
          ≤ (∏ j ∈ Finset.range K, ‖w + (j : ℂ)‖) * ‖Complex.Gamma w‖ :=
            mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)
        _ = ‖Complex.Gamma u‖ := by rw [hw_shift, norm_mul, Complex.norm_prod]
    rw [inv_pow]
    exact le_inv_mul_iff₀ (pow_pos hlam K) |>.mpr hmul
  have hu_norm_le : ‖u‖ ≤ (Amax + max lam 1) * (1 + |t|) := by
    have hre : |u.re| ≤ Amax := by
      have h1 : u.re = u₀ + lam * σ + K := by simp [u, w]
      rw [h1]
      have ha1 := abs_add_le (u₀ + lam * σ) (K : ℝ)
      have ha2 := abs_add_le u₀ (lam * σ)
      rw [abs_mul, abs_of_pos hlam] at ha2
      rw [Nat.abs_cast] at ha1
      have h3 : lam * |σ| ≤ lam * S := mul_le_mul_of_nonneg_left hσ_abs hlam.le
      dsimp [Amax]; linarith
    have him : |u.im| ≤ max lam 1 * |t| := by
      have h1 : |u.im| = lam * |t| := by simp [u, w, abs_mul, abs_of_pos hlam]
      rw [h1]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      _ ≤ Amax + max lam 1 * |t| := add_le_add hre him
      _ ≤ (Amax + max lam 1) * (1 + |t|) := by
          nlinarith [abs_nonneg t, le_max_right lam 1]
  have hu_re_le : u.re - 1 / 2 ≤ Amax := by
    have h1 : u.re = u₀ + lam * σ + K := by simp [u, w]
    have h2 : lam * σ ≤ lam * S := mul_le_mul_of_nonneg_left ((le_abs_self σ).trans hσ_abs) hlam.le
    dsimp [Amax]; linarith [le_abs_self u₀]
  have hlog_u := log_norm_Gamma_le_of_one_le_re' hu_re
  have hu_im : |u.im| = lam * |t| := by simp [u, w, abs_mul, abs_of_pos hlam]
  rw [hu_im] at hlog_u
  have hA1_pos : 0 < Amax + max lam 1 := by positivity
  have hlog_unorm : (u.re - 1 / 2) * Real.log ‖u‖ ≤
      Amax * Real.log (Amax + max lam 1) + Amax * Real.log (1 + |t|) := by
    have h1 : Real.log ‖u‖ ≤ Real.log ((Amax + max lam 1) * (1 + |t|)) :=
      Real.log_le_log (norm_pos_iff.mpr fun h ↦ by simp [h] at hu_re; linarith) hu_norm_le
    have h2 : 0 ≤ Real.log ((Amax + max lam 1) * (1 + |t|)) :=
      Real.log_nonneg (by nlinarith [abs_nonneg t, le_max_right lam 1])
    calc (u.re - 1 / 2) * Real.log ‖u‖
        ≤ (u.re - 1 / 2) * Real.log ((Amax + max lam 1) * (1 + |t|)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ Amax * Real.log ((Amax + max lam 1) * (1 + |t|)) :=
          mul_le_mul_of_nonneg_right hu_re_le h2
      _ = Amax * Real.log (Amax + max lam 1) + Amax * Real.log (1 + |t|) := by
          rw [Real.log_mul hA1_pos.ne' (by positivity)]; ring
  have hGu_pos : 0 < ‖Complex.Gamma u‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one hu_re))
  have hGu_bd : ‖Complex.Gamma u‖ ≤
      Real.exp (Amax * Real.log (Amax + max lam 1) + Real.log (2 * Real.pi) / 2 + 2) *
        (1 + |t|) ^ Amax * Real.exp (-(Real.pi / 2) * lam * |t|) := by
    have htot : Real.log ‖Complex.Gamma u‖ ≤
        (Amax * Real.log (Amax + max lam 1) + Real.log (2 * Real.pi) / 2 + 2) +
          Amax * Real.log (1 + |t|) + -(Real.pi / 2) * lam * |t| := by
      linarith
    calc ‖Complex.Gamma u‖ = Real.exp (Real.log ‖Complex.Gamma u‖) := (Real.exp_log hGu_pos).symm
      _ ≤ Real.exp ((Amax * Real.log (Amax + max lam 1) + Real.log (2 * Real.pi) / 2 + 2) +
            Amax * Real.log (1 + |t|) + -(Real.pi / 2) * lam * |t|) := Real.exp_le_exp.mpr htot
      _ = Real.exp (Amax * Real.log (Amax + max lam 1) + Real.log (2 * Real.pi) / 2 + 2) *
            (1 + |t|) ^ Amax * Real.exp (-(Real.pi / 2) * lam * |t|) := by
          rw [Real.exp_add, Real.exp_add, mul_comm Amax (Real.log (1 + |t|)),
            ← Real.rpow_def_of_pos (by positivity : 0 < 1 + |t|)]
  refine hGw_le.trans ?_
  calc (lam⁻¹) ^ K * ‖Complex.Gamma u‖
      ≤ (lam⁻¹) ^ K * (Real.exp (Amax * Real.log (Amax + max lam 1) +
            Real.log (2 * Real.pi) / 2 + 2) *
          (1 + |t|) ^ Amax * Real.exp (-(Real.pi / 2) * lam * |t|)) :=
        mul_le_mul_of_nonneg_left hGu_bd (by positivity)
    _ = C * (1 + |t|) ^ Amax * Real.exp (-(Real.pi / 2) * lam * |t|) := by
        dsimp [C]; ring

private lemma gamma_inv_factor_upper_of_pos (u₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) (σ₁ σ₂ : ℝ) :
    ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gamma ((u₀ : ℂ) + (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        C * (1 + |t|) ^ D * Real.exp ((Real.pi / 2) * lam * |t|) := by
  let S : ℝ := max |σ₁| |σ₂|
  let K : ℕ := ⌈1 - (u₀ + lam * σ₁)⌉₊
  let Bmax : ℝ := |u₀| + lam * S + K + 1
  have hB_nn : 0 ≤ Bmax := by dsimp [Bmax, S]; positivity
  let C : ℝ := (Bmax + max lam 1) ^ K * Real.exp (Bmax + 2)
  refine ⟨C, (K : ℝ), by positivity, Nat.cast_nonneg K, fun σ hσ t ht1 ↦ ?_⟩
  have hσ_abs : |σ| ≤ S := abs_le.mpr
    ⟨by linarith [hσ.1, neg_abs_le σ₁, le_max_left |σ₁| |σ₂|],
     by linarith [hσ.2, le_abs_self σ₂, le_max_right |σ₁| |σ₂|]⟩
  set w : ℂ := (u₀ : ℂ) + (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I)
  set v : ℂ := w + (K : ℂ)
  have hv_re : 1 ≤ v.re := by
    have hceil : 1 - (u₀ + lam * σ₁) ≤ (K : ℝ) := Nat.le_ceil _
    have hre : v.re = u₀ + lam * σ + K := by simp [v, w]
    linarith [mul_le_mul_of_nonneg_left hσ.1 hlam.le]
  have hv_shift : Complex.Gamma v = (∏ j ∈ Finset.range K, (w + (j : ℂ))) * Complex.Gamma w := by
    refine gamma_add_nat_eq_prod_mul w K fun j _ h0 ↦ ?_
    have him : (w + (j : ℂ)).im = lam * t := by simp [w]
    rw [h0, Complex.zero_im] at him
    have ht0 : t = 0 := (mul_eq_zero.mp him.symm).resolve_left hlam.ne'
    rw [ht0, abs_zero] at ht1; linarith
  have hprod_le : ∏ j ∈ Finset.range K, ‖w + (j : ℂ)‖ ≤ ((Bmax + max lam 1) * (1 + |t|)) ^ K := by
    have hcard : ((Bmax + max lam 1) * (1 + |t|)) ^ K =
        ∏ _j ∈ Finset.range K, ((Bmax + max lam 1) * (1 + |t|)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hcard]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
    have hj_le : (j : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hre_abs : |(w + (j : ℂ)).re| ≤ Bmax := by
      have h1 : (w + (j : ℂ)).re = u₀ + lam * σ + j := by simp [w]
      rw [h1]
      have ha1 := abs_add_le (u₀ + lam * σ) (j : ℝ)
      have ha2 := abs_add_le u₀ (lam * σ)
      rw [abs_mul, abs_of_pos hlam] at ha2
      rw [Nat.abs_cast] at ha1
      have h3 : lam * |σ| ≤ lam * S := mul_le_mul_of_nonneg_left hσ_abs hlam.le
      dsimp [Bmax]; linarith
    have him_le : |(w + (j : ℂ)).im| ≤ max lam 1 * |t| := by
      have h1 : |(w + (j : ℂ)).im| = lam * |t| := by simp [w, abs_mul, abs_of_pos hlam]
      rw [h1]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    calc ‖w + (j : ℂ)‖ ≤ |(w + (j : ℂ)).re| + |(w + (j : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ Bmax + max lam 1 * |t| := add_le_add hre_abs him_le
      _ ≤ (Bmax + max lam 1) * (1 + |t|) := by
          nlinarith [abs_nonneg t, le_max_right lam 1, hB_nn]
  have hv_re_le : v.re ≤ Bmax := by
    have h1 : v.re = u₀ + lam * σ + K := by simp [v, w]
    have h2 : lam * σ ≤ lam * S := mul_le_mul_of_nonneg_left ((le_abs_self σ).trans hσ_abs) hlam.le
    dsimp [Bmax]; linarith [le_abs_self u₀]
  have hv_im : |v.im| = lam * |t| := by simp [v, w, abs_mul, abs_of_pos hlam]
  have hlog_v := log_norm_Gamma_ge_of_one_le_re' hv_re
  rw [hv_im] at hlog_v
  have hGv_pos : 0 < ‖Complex.Gamma v‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one hv_re))
  have hGv_inv_le : (‖Complex.Gamma v‖)⁻¹ ≤ Real.exp ((Real.pi / 2) * lam * |t| + Bmax + 2) := by
    have hneg : -Real.log ‖Complex.Gamma v‖ ≤ (Real.pi / 2) * lam * |t| + Bmax + 2 := by linarith
    rw [← Real.log_inv] at hneg
    calc (‖Complex.Gamma v‖)⁻¹ = Real.exp (Real.log (‖Complex.Gamma v‖)⁻¹) :=
          (Real.exp_log (inv_pos.mpr hGv_pos)).symm
      _ ≤ Real.exp ((Real.pi / 2) * lam * |t| + Bmax + 2) := Real.exp_le_exp.mpr hneg
  rw [norm_inv]
  by_cases hGw0 : ‖Complex.Gamma w‖ = 0
  · rw [hGw0, inv_zero]; positivity
  · have hGw_pos : 0 < ‖Complex.Gamma w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hGw0)
    have hv_eq : ‖Complex.Gamma v‖ =
        (∏ j ∈ Finset.range K, ‖w + (j : ℂ)‖) * ‖Complex.Gamma w‖ := by
      rw [hv_shift, norm_mul, Complex.norm_prod]
    have hprod_ne : (∏ j ∈ Finset.range K, ‖w + (j : ℂ)‖) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ h0
      have him : (w + (j : ℂ)).im = lam * t := by simp [w]
      rw [norm_eq_zero.mp h0, Complex.zero_im] at him
      have ht0 : t = 0 := (mul_eq_zero.mp him.symm).resolve_left hlam.ne'
      rw [ht0, abs_zero] at ht1
      linarith
    have hinv_eq : (‖Complex.Gamma w‖)⁻¹ =
        (∏ j ∈ Finset.range K, ‖w + (j : ℂ)‖) * (‖Complex.Gamma v‖)⁻¹ := by
      rw [hv_eq]; field_simp [hprod_ne, hGw0]
    rw [hinv_eq]
    have hCeq : C = (Bmax + max lam 1) ^ K * (Real.exp Bmax * Real.exp 2) := by
      rw [← Real.exp_add]
    calc (∏ j ∈ Finset.range K, ‖w + (j : ℂ)‖) * (‖Complex.Gamma v‖)⁻¹
        ≤ ((Bmax + max lam 1) * (1 + |t|)) ^ K *
            Real.exp ((Real.pi / 2) * lam * |t| + Bmax + 2) :=
          mul_le_mul hprod_le hGv_inv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = C * (1 + |t|) ^ (K : ℝ) * Real.exp ((Real.pi / 2) * lam * |t|) := by
          rw [mul_pow, Real.rpow_natCast, Real.exp_add, Real.exp_add, hCeq]; ring

private lemma gamma_factor_upper_of_neg (u₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) (σ₁ σ₂ : ℝ) :
    ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((u₀ : ℂ) - (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C * (1 + |t|) ^ D * Real.exp (-(Real.pi / 2) * lam * |t|) := by
  obtain ⟨C, D, hC, hD, hbd⟩ := gamma_factor_upper_of_pos u₀ hlam (-σ₂) (-σ₁)
  refine ⟨C, D, hC, hD, fun σ hσ t ht1 ↦ ?_⟩
  have hmem : -σ ∈ Icc (-σ₂) (-σ₁) := ⟨neg_le_neg hσ.2, neg_le_neg hσ.1⟩
  have hrew : (u₀ : ℂ) - (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
      (u₀ : ℂ) + (lam : ℂ) * (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [hrew]
  simpa [abs_neg] using hbd (-σ) hmem (-t) (by simpa [abs_neg] using ht1)

private lemma gamma_inv_factor_upper_of_neg (u₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) (σ₁ σ₂ : ℝ) :
    ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gamma ((u₀ : ℂ) - (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        C * (1 + |t|) ^ D * Real.exp ((Real.pi / 2) * lam * |t|) := by
  obtain ⟨C, D, hC, hD, hbd⟩ := gamma_inv_factor_upper_of_pos u₀ hlam (-σ₂) (-σ₁)
  refine ⟨C, D, hC, hD, fun σ hσ t ht1 ↦ ?_⟩
  have hmem : -σ ∈ Icc (-σ₂) (-σ₁) := ⟨neg_le_neg hσ.2, neg_le_neg hσ.1⟩
  have hrew : (u₀ : ℂ) - (lam : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
      (u₀ : ℂ) + (lam : ℂ) * (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [hrew]
  simpa [abs_neg] using hbd (-σ) hmem (-t) (by simpa [abs_neg] using ht1)

/-- Holomorphy of `Complex.foxHKernelGen` on the open vertical strip
`{s : ℂ | InFoxHStrip m n p q a α b β s.re}` when scaling weights are positive. -/
theorem differentiableOn_foxHKernelGen {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    DifferentiableOn ℂ (foxHKernelGen m n p q a α b β)
      {s : ℂ | InFoxHStrip m n p q a α b β s.re} := by
  intro s hs
  have hnum₁ : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin q,
        if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + (β j : ℂ) * w) else 1) s := by
    refine DifferentiableAt.fun_finsetProd fun j _ ↦ ?_
    split_ifs with hj
    · have hre : 0 < ((b j : ℂ) + (β j : ℂ) * s).re := by
        have hlt := (div_lt_iff₀ (hβ j)).mp (hs.1 j hj)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        linarith
      exact (Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have hre_k := congrArg Complex.re hk
        simp only [Complex.neg_re, Complex.natCast_re] at hre_k
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith).comp s (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _))
    · exact differentiableAt_const _
  have hnum₂ : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ i : Fin p,
        if (i : ℕ) < n then Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * w) else 1) s := by
    refine DifferentiableAt.fun_finsetProd fun i _ ↦ ?_
    split_ifs with hi
    · have hre : 0 < (1 - (a i : ℂ) - (α i : ℂ) * s).re := by
        have hlt := (lt_div_iff₀ (hα i)).mp (hs.2 i hi)
        simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        linarith
      exact (Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have hre_k := congrArg Complex.re hk
        simp only [Complex.neg_re, Complex.natCast_re] at hre_k
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith).comp s ((differentiableAt_const _).sub (differentiableAt_id.const_mul _))
    · exact differentiableAt_const _
  have hden₁ : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ j : Fin q,
        if m ≤ (j : ℕ) then (Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * w))⁻¹ else 1) s := by
    refine DifferentiableAt.fun_finsetProd fun j _ ↦ ?_
    split_ifs with hj
    · exact (Complex.differentiable_one_div_Gamma _).comp s
        ((differentiableAt_const _).sub (differentiableAt_id.const_mul _))
    · exact differentiableAt_const _
  have hden₂ : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ i : Fin p,
        if n ≤ (i : ℕ) then (Complex.Gamma ((a i : ℂ) + (α i : ℂ) * w))⁻¹ else 1) s := by
    refine DifferentiableAt.fun_finsetProd fun i _ ↦ ?_
    split_ifs with hi
    · exact (Complex.differentiable_one_div_Gamma _).comp s
        (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _))
    · exact differentiableAt_const _
  have heq : foxHKernelGen m n p q a α b β = fun w ↦
      ((∏ j : Fin q, if (j : ℕ) < m then Complex.Gamma ((b j : ℂ) + (β j : ℂ) * w) else 1) *
        (∏ i : Fin p, if (i : ℕ) < n then
          Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * w) else 1)) *
      ((∏ j : Fin q,
          if m ≤ (j : ℕ) then (Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * w))⁻¹ else 1) *
        (∏ i : Fin p,
          if n ≤ (i : ℕ) then (Complex.Gamma ((a i : ℂ) + (α i : ℂ) * w))⁻¹ else 1)) := by
    ext w
    rw [foxHKernelGen_apply, div_eq_mul_inv, mul_inv]
    congr 1
    congr 1 <;> rw [← Finset.prod_inv_distrib] <;> refine Finset.prod_congr rfl fun k _ ↦ ?_ <;>
      split_ifs <;> simp
  rw [heq]
  exact ((hnum₁.mul hnum₂).mul (hden₁.mul hden₂)).differentiableWithinAt

/-- Analyticity of `Complex.foxHKernelGen` on `{s : ℂ | InFoxHStrip ... s.re}`. -/
theorem analyticOnNhd_foxHKernelGen {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) :
    AnalyticOnNhd ℂ (foxHKernelGen m n p q a α b β)
      {s : ℂ | InFoxHStrip m n p q a α b β s.re} :=
  (differentiableOn_foxHKernelGen hα hβ).analyticOnNhd (isOpen_inFoxHStrip m n p q a α b β)

private lemma prod_gamma_norm_le {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (g C D r : ι → ℝ) {t : ℝ} (ht : 0 < 1 + |t|) (hg : ∀ k, 0 ≤ g k)
    (hbd : ∀ k, p k → g k ≤ C k * (1 + |t|) ^ D k * Real.exp (r k * |t|)) :
    (∏ k, if p k then g k else 1) ≤
      (∏ k, if p k then C k else 1) * (1 + |t|) ^ (∑ k, if p k then D k else 0) *
        Real.exp ((∑ k, if p k then r k else 0) * |t|) := by
  calc (∏ k, if p k then g k else 1)
      ≤ ∏ k, (if p k then C k else 1) * (1 + |t|) ^ (if p k then D k else 0) *
          Real.exp ((if p k then r k else 0) * |t|) := by
        refine Finset.prod_le_prod₀
          (fun k _ ↦ by split_ifs <;> [exact hg k; exact zero_le_one])
          fun k _ ↦ ?_
        split_ifs with hk
        · exact hbd k hk
        · simp
    _ = (∏ k, if p k then C k else 1) * (∏ k, (1 + |t|) ^ (if p k then D k else 0)) *
          (∏ k, Real.exp ((if p k then r k else 0) * |t|)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = _ := by
        rw [← Real.rpow_sum_of_pos ht, ← Real.exp_sum, Finset.sum_mul]

private lemma exists_norm_foxHKernelGen_le_exp_of_one_le_abs {m n p q : ℕ} {a α : Fin p → ℝ}
    {b β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (σ₁ σ₂ θ₀ : ℝ) (hθ : θ₀ < Real.pi * foxHDeltaStar m n p q α β / 2) :
    ∃ M > 0, ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖foxHKernelGen m n p q a α b β ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  have hb₁ : ∀ j : Fin q, ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((b j : ℂ) + (β j : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C * (1 + |t|) ^ D * Real.exp (-(Real.pi / 2) * β j * |t|) :=
    fun j ↦ gamma_factor_upper_of_pos (b j) (hβ j) σ₁ σ₂
  have ha₁ : ∀ i : Fin p, ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ≤
        C * (1 + |t|) ^ D * Real.exp (-(Real.pi / 2) * α i * |t|) := fun i ↦ by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using
      gamma_factor_upper_of_neg (1 - a i) (hα i) σ₁ σ₂
  have hb₂ : ∀ j : Fin q, ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        C * (1 + |t|) ^ D * Real.exp ((Real.pi / 2) * β j * |t|) := fun j ↦ by
    simpa [Complex.ofReal_sub, Complex.ofReal_one] using
      gamma_inv_factor_upper_of_neg (1 - b j) (hβ j) σ₁ σ₂
  have ha₂ : ∀ i : Fin p, ∃ (C D : ℝ), 0 < C ∧ 0 ≤ D ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gamma ((a i : ℂ) + (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖ ≤
        C * (1 + |t|) ^ D * Real.exp ((Real.pi / 2) * α i * |t|) :=
    fun i ↦ gamma_inv_factor_upper_of_pos (a i) (hα i) σ₁ σ₂
  choose Cb₁ Db₁ hCb₁ hDb₁ hbd_b₁ using hb₁
  choose Ca₁ Da₁ hCa₁ hDa₁ hbd_a₁ using ha₁
  choose Cb₂ Db₂ hCb₂ hDb₂ hbd_b₂ using hb₂
  choose Ca₂ Da₂ hCa₂ hDa₂ hbd_a₂ using ha₂
  let Ctot : ℝ :=
    (∏ j : Fin q, if (j : ℕ) < m then Cb₁ j else 1) *
    (∏ i : Fin p, if (i : ℕ) < n then Ca₁ i else 1) *
    (∏ j : Fin q, if m ≤ (j : ℕ) then Cb₂ j else 1) *
    (∏ i : Fin p, if n ≤ (i : ℕ) then Ca₂ i else 1)
  let Dtot : ℝ :=
    (∑ j : Fin q, if (j : ℕ) < m then Db₁ j else 0) +
    (∑ i : Fin p, if (i : ℕ) < n then Da₁ i else 0) +
    (∑ j : Fin q, if m ≤ (j : ℕ) then Db₂ j else 0) +
    (∑ i : Fin p, if n ≤ (i : ℕ) then Da₂ i else 0)
  have hCtot : 0 < Ctot := by
    refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_ <;> refine Finset.prod_pos fun k _ ↦ ?_ <;>
      split_ifs <;> first | exact zero_lt_one | apply_assumption
  have hDtot : 0 ≤ Dtot := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
      refine Finset.sum_nonneg fun k _ ↦ ?_ <;> split_ifs <;>
      first | exact le_rfl | apply_assumption
  let η : ℝ := Real.pi * foxHDeltaStar m n p q α β / 2 - θ₀
  have hη : 0 < η := sub_pos.mpr hθ
  refine ⟨Ctot * Real.exp (η + (Dtot + 1) * |Real.log (η / (Dtot + 1))|),
    by positivity, fun σ hσ t ht1 ↦ ?_⟩
  have ht_pos : 0 < 1 + |t| := by positivity
  have hrew : ‖foxHKernelGen m n p q a α b β ((σ : ℂ) + (t : ℂ) * I)‖ =
      ((∏ j : Fin q, ‖if (j : ℕ) < m then
          Complex.Gamma ((b j : ℂ) + (β j : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) else 1‖) *
        (∏ i : Fin p, ‖if (i : ℕ) < n then
          Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) else 1‖)) *
      ((∏ j : Fin q, ‖if m ≤ (j : ℕ) then
          (Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹ else 1‖) *
        (∏ i : Fin p, ‖if n ≤ (i : ℕ) then
          (Complex.Gamma ((a i : ℂ) + (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹ else 1‖)) := by
    rw [foxHKernelGen_apply, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul,
      ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
      Complex.norm_prod, Complex.norm_prod, Complex.norm_prod, Complex.norm_prod]
    congr 1
    congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ congrArg norm (by split_ifs <;> simp)
  have hp1 := prod_gamma_norm_le (fun j : Fin q ↦ (j : ℕ) < m)
    (fun j ↦ ‖Complex.Gamma ((b j : ℂ) + (β j : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖)
    Cb₁ Db₁ (fun j ↦ -(Real.pi / 2) * β j) ht_pos (fun _ ↦ norm_nonneg _)
    (fun j hj ↦ hbd_b₁ j σ hσ t ht1)
  have hp2 := prod_gamma_norm_le (fun i : Fin p ↦ (i : ℕ) < n)
    (fun i ↦ ‖Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖)
    Ca₁ Da₁ (fun i ↦ -(Real.pi / 2) * α i) ht_pos (fun _ ↦ norm_nonneg _)
    (fun i hi ↦ hbd_a₁ i σ hσ t ht1)
  have hp3 := prod_gamma_norm_le (fun j : Fin q ↦ m ≤ (j : ℕ))
    (fun j ↦ ‖(Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖)
    Cb₂ Db₂ (fun j ↦ (Real.pi / 2) * β j) ht_pos (fun _ ↦ norm_nonneg _)
    (fun j hj ↦ hbd_b₂ j σ hσ t ht1)
  have hp4 := prod_gamma_norm_le (fun i : Fin p ↦ n ≤ (i : ℕ))
    (fun i ↦ ‖(Complex.Gamma ((a i : ℂ) + (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹‖)
    Ca₂ Da₂ (fun i ↦ (Real.pi / 2) * α i) ht_pos (fun _ ↦ norm_nonneg _)
    (fun i hi ↦ hbd_a₂ i σ hσ t ht1)
  have hp1' : (∏ j : Fin q, ‖if (j : ℕ) < m then
        Complex.Gamma ((b j : ℂ) + (β j : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) else 1‖) ≤
      (∏ j : Fin q, if (j : ℕ) < m then Cb₁ j else 1) *
        (1 + |t|) ^ (∑ j : Fin q, if (j : ℕ) < m then Db₁ j else 0) *
        Real.exp (-(Real.pi / 2) * (∑ j : Fin q, if (j : ℕ) < m then β j else 0) * |t|) := by
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)) (hp1.trans_eq ?_)
    · split_ifs <;> simp
    · congr 2; rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  have hp2' : (∏ i : Fin p, ‖if (i : ℕ) < n then
        Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) else 1‖) ≤
      (∏ i : Fin p, if (i : ℕ) < n then Ca₁ i else 1) *
        (1 + |t|) ^ (∑ i : Fin p, if (i : ℕ) < n then Da₁ i else 0) *
        Real.exp (-(Real.pi / 2) * (∑ i : Fin p, if (i : ℕ) < n then α i else 0) * |t|) := by
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_)) (hp2.trans_eq ?_)
    · split_ifs <;> simp
    · congr 2; rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  have hp3' : (∏ j : Fin q, ‖if m ≤ (j : ℕ) then
        (Complex.Gamma (1 - (b j : ℂ) - (β j : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹ else 1‖) ≤
      (∏ j : Fin q, if m ≤ (j : ℕ) then Cb₂ j else 1) *
        (1 + |t|) ^ (∑ j : Fin q, if m ≤ (j : ℕ) then Db₂ j else 0) *
        Real.exp ((Real.pi / 2) * (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0) * |t|) := by
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)) (hp3.trans_eq ?_)
    · split_ifs <;> simp
    · congr 2; rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  have hp4' : (∏ i : Fin p, ‖if n ≤ (i : ℕ) then
        (Complex.Gamma ((a i : ℂ) + (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹ else 1‖) ≤
      (∏ i : Fin p, if n ≤ (i : ℕ) then Ca₂ i else 1) *
        (1 + |t|) ^ (∑ i : Fin p, if n ≤ (i : ℕ) then Da₂ i else 0) *
        Real.exp ((Real.pi / 2) * (∑ i : Fin p, if n ≤ (i : ℕ) then α i else 0) * |t|) := by
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_)) (hp4.trans_eq ?_)
    · split_ifs <;> simp
    · congr 2; rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> ring
  have hsum_q : (∑ j : Fin q, if (j : ℕ) < m then β j else 0) -
      (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0) =
      ∑ j : Fin q, if (j : ℕ) < m then β j else -β j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < m
    · simp [hj, not_le.mpr hj]
    · simp [hj, not_lt.mp hj]
  have hsum_p : (∑ i : Fin p, if (i : ℕ) < n then α i else 0) -
      (∑ i : Fin p, if n ≤ (i : ℕ) then α i else 0) =
      ∑ i : Fin p, if (i : ℕ) < n then α i else -α i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < n
    · simp [hi, not_le.mpr hi]
    · simp [hi, not_lt.mp hi]
  have hcomb : ‖foxHKernelGen m n p q a α b β ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      Ctot * (1 + |t|) ^ Dtot * Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|) := by
    rw [hrew]
    have hnn₁ : 0 ≤ (∏ j : Fin q, if (j : ℕ) < m then Cb₁ j else 1) *
        (1 + |t|) ^ (∑ j : Fin q, if (j : ℕ) < m then Db₁ j else 0) *
        Real.exp (-(Real.pi / 2) * (∑ j : Fin q, if (j : ℕ) < m then β j else 0) * |t|) :=
      mul_nonneg (mul_nonneg
        (Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact (hCb₁ j).le; exact zero_le_one])
        (by positivity)) (Real.exp_pos _).le
    have hnn₂ : 0 ≤ (∏ i : Fin p, ‖if (i : ℕ) < n then
        Complex.Gamma (1 - (a i : ℂ) - (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) else 1‖) :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hnn₃ : 0 ≤ (∏ j : Fin q, if m ≤ (j : ℕ) then Cb₂ j else 1) *
        (1 + |t|) ^ (∑ j : Fin q, if m ≤ (j : ℕ) then Db₂ j else 0) *
        Real.exp ((Real.pi / 2) * (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0) * |t|) :=
      mul_nonneg (mul_nonneg
        (Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact (hCb₂ j).le; exact zero_le_one])
        (by positivity)) (Real.exp_pos _).le
    have hnn₄ : 0 ≤ (∏ i : Fin p, ‖if n ≤ (i : ℕ) then
        (Complex.Gamma ((a i : ℂ) + (α i : ℂ) * ((σ : ℂ) + (t : ℂ) * I)))⁻¹ else 1‖) :=
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    refine (mul_le_mul (mul_le_mul hp1' hp2' hnn₂ hnn₁) (mul_le_mul hp3' hp4' hnn₄ hnn₃)
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hnn₄)
      (mul_nonneg hnn₁ (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ by
        split_ifs <;> [exact (hCa₁ i).le; exact zero_le_one]) (by positivity))
        (Real.exp_pos _).le))).trans_eq ?_
    have hrpow : (1 + |t|) ^ (∑ j : Fin q, if (j : ℕ) < m then Db₁ j else 0) *
        (1 + |t|) ^ (∑ i : Fin p, if (i : ℕ) < n then Da₁ i else 0) *
        ((1 + |t|) ^ (∑ j : Fin q, if m ≤ (j : ℕ) then Db₂ j else 0) *
        (1 + |t|) ^ (∑ i : Fin p, if n ≤ (i : ℕ) then Da₂ i else 0)) = (1 + |t|) ^ Dtot := by
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
      congr 1; dsimp [Dtot]; ring
    have hexp : Real.exp (-(Real.pi / 2) * (∑ j : Fin q, if (j : ℕ) < m then β j else 0) * |t|) *
        Real.exp (-(Real.pi / 2) * (∑ i : Fin p, if (i : ℕ) < n then α i else 0) * |t|) *
        (Real.exp ((Real.pi / 2) * (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0) * |t|) *
        Real.exp ((Real.pi / 2) * (∑ i : Fin p, if n ≤ (i : ℕ) then α i else 0) * |t|)) =
        Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hds : foxHDeltaStar m n p q α β =
          ((∑ j : Fin q, if (j : ℕ) < m then β j else 0) -
            (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0)) +
          ((∑ i : Fin p, if (i : ℕ) < n then α i else 0) -
            (∑ i : Fin p, if n ≤ (i : ℕ) then α i else 0)) := by
        rw [hsum_q, hsum_p]; rfl
      rw [hds]; ring
    calc _ = (Ctot) * ((1 + |t|) ^ (∑ j : Fin q, if (j : ℕ) < m then Db₁ j else 0) *
            (1 + |t|) ^ (∑ i : Fin p, if (i : ℕ) < n then Da₁ i else 0) *
            ((1 + |t|) ^ (∑ j : Fin q, if m ≤ (j : ℕ) then Db₂ j else 0) *
            (1 + |t|) ^ (∑ i : Fin p, if n ≤ (i : ℕ) then Da₂ i else 0))) *
          (Real.exp (-(Real.pi / 2) * (∑ j : Fin q, if (j : ℕ) < m then β j else 0) * |t|) *
            Real.exp (-(Real.pi / 2) * (∑ i : Fin p, if (i : ℕ) < n then α i else 0) * |t|) *
            (Real.exp ((Real.pi / 2) * (∑ j : Fin q, if m ≤ (j : ℕ) then β j else 0) * |t|) *
            Real.exp ((Real.pi / 2) * (∑ i : Fin p, if n ≤ (i : ℕ) then α i else 0) * |t|))) := by
          dsimp [Ctot]; ring
      _ = Ctot * (1 + |t|) ^ Dtot *
            Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|) := by
          rw [hrpow, hexp]
  have hD_log := mul_log_le_mul_self_add' hDtot hη (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|)
  have hexp_abs : (1 + |t|) ^ Dtot * Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|) ≤
      Real.exp (η + (Dtot + 1) * |Real.log (η / (Dtot + 1))|) * Real.exp (-θ₀ * |t|) := by
    rw [Real.rpow_def_of_pos ht_pos, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    dsimp [η] at hD_log ⊢
    nlinarith
  refine hcomb.trans ?_
  calc Ctot * (1 + |t|) ^ Dtot * Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|)
      = Ctot * ((1 + |t|) ^ Dtot *
          Real.exp (-(Real.pi / 2) * foxHDeltaStar m n p q α β * |t|)) := by
        ring
    _ ≤ Ctot * (Real.exp (η + (Dtot + 1) * |Real.log (η / (Dtot + 1))|) *
          Real.exp (-θ₀ * |t|)) := mul_le_mul_of_nonneg_left hexp_abs hCtot.le
    _ = Ctot * Real.exp (η + (Dtot + 1) * |Real.log (η / (Dtot + 1))|) *
          Real.exp (-θ₀ * |t|) := by ring

/-- Uniform vertical exponential decay of `Complex.foxHKernelGen` on any compact sub-interval
`[c₁, c₂]` inside `InFoxHStrip`: for every `θ₀ < π * foxHDeltaStar / 2`, there exists `M > 0`
such that `‖foxHKernelGen ... (c + t * I)‖ ≤ M * Real.exp (-θ₀ * |t|)` for all `c ∈ [c₁, c₂]`
and all `t : ℝ`. -/
theorem exists_norm_foxHKernelGen_le_exp {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : FoxHValid m n p q a α b β) {c₁ c₂ : ℝ}
    (hc₁ : InFoxHStrip m n p q a α b β c₁) (hc₂ : InFoxHStrip m n p q a α b β c₂)
    {θ₀ : ℝ} (hθ : θ₀ < Real.pi * foxHDeltaStar m n p q α β / 2) :
    ∃ M > 0, ∀ c ∈ Icc c₁ c₂, ∀ t : ℝ,
      ‖foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  have hα := hvalid.2.2.1
  have hβ := hvalid.2.2.2.1
  obtain ⟨M₁, hM₁, hbd⟩ := exists_norm_foxHKernelGen_le_exp_of_one_le_abs hα hβ c₁ c₂ θ₀ hθ
  have hcont : ContinuousOn
      (fun r : ℝ × ℝ ↦ foxHKernelGen m n p q a α b β ((r.1 : ℂ) + (r.2 : ℂ) * I))
      (Icc c₁ c₂ ×ˢ Icc (-1) 1) := by
    refine (differentiableOn_foxHKernelGen hα hβ).continuousOn.comp
      (by fun_prop : Continuous fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * I).continuousOn ?_
    rintro ⟨σ, t⟩ ⟨hσ, _⟩
    simpa using inFoxHStrip_of_mem_Icc hc₁ hc₂ hσ
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  let M : ℝ := max M₁ (max M₂ 1 * Real.exp |θ₀|)
  refine ⟨M, lt_max_of_lt_left hM₁, fun c hc t ↦ ?_⟩
  rcases le_or_gt 1 |t| with ht | ht
  · exact (hbd c hc t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hθt : 0 ≤ |θ₀| + -θ₀ * |t| := by
      have h1 : θ₀ * |t| ≤ |θ₀| * |t| := mul_le_mul_of_nonneg_right (le_abs_self θ₀) (abs_nonneg t)
      have h2 : |θ₀| * |t| ≤ |θ₀| * 1 := mul_le_mul_of_nonneg_left ht.le (abs_nonneg θ₀)
      linarith
    have hexp_le : 1 ≤ Real.exp |θ₀| * Real.exp (-θ₀ * |t|) := by
      rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr hθt
    calc ‖foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * I)‖
        ≤ max M₂ 1 := (hM₂ (c, t) ⟨hc, abs_le.mp ht.le⟩).trans (le_max_left _ _)
      _ ≤ max M₂ 1 * (Real.exp |θ₀| * Real.exp (-θ₀ * |t|)) :=
          le_mul_of_one_le_right (by positivity) hexp_le
      _ = (max M₂ 1 * Real.exp |θ₀|) * Real.exp (-θ₀ * |t|) := by ring
      _ ≤ M * Real.exp (-θ₀ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma integrable_exp_neg_mul_abs_gen {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  exact integrableOn_univ.mp (Iic_union_Ioi (a := (0 : ℝ)) ▸ h2.union h1)

/-- Vertical integrability of `Complex.foxHKernelGen` along every abscissa `c` inside
`InFoxHStrip` when `FoxHValid` holds. -/
theorem verticalIntegrable_foxHKernelGen {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : FoxHValid m n p q a α b β) {c : ℝ} (hc : InFoxHStrip m n p q a α b β c) :
    Complex.VerticalIntegrable (foxHKernelGen m n p q a α b β) c := by
  have hΔ : 0 < foxHDeltaStar m n p q α β := hvalid.2.2.2.2.1
  let η : ℝ := Real.pi * foxHDeltaStar m n p q α β / 4
  have hη : 0 < η := div_pos (mul_pos Real.pi_pos hΔ) (by norm_num)
  have hθ : η < Real.pi * foxHDeltaStar m n p q α β / 2 := by
    dsimp [η]; linarith [mul_pos Real.pi_pos hΔ]
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernelGen_le_exp hvalid hc hc hθ
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * I)) volume :=
    ((differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).continuousOn.comp_continuous
      (by fun_prop) fun t ↦ by simpa using hc).aestronglyMeasurable
  exact ((integrable_exp_neg_mul_abs_gen hη).const_mul M).mono' hmeas
    (.of_forall fun t ↦ hbd c ⟨le_rfl, le_rfl⟩ t)

private lemma exists_inFoxHStrip_Ioo_of_mem {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : InFoxHStrip m n p q a α b β c₁)
    (hc₂ : InFoxHStrip m n p q a α b β c₂) :
    ∃ a₀ b₀ : ℝ, a₀ < min c₁ c₂ ∧ max c₁ c₂ < b₀ ∧
      ∀ σ ∈ Ioo a₀ b₀, InFoxHStrip m n p q a α b β σ := by
  let L : Finset (Fin q) := Finset.univ.filter fun j ↦ (j : ℕ) < m
  let R : Finset (Fin p) := Finset.univ.filter fun i ↦ (i : ℕ) < n
  have hmin : InFoxHStrip m n p q a α b β (min c₁ c₂) := by
    rcases min_cases c₁ c₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  have hmax : InFoxHStrip m n p q a α b β (max c₁ c₂) := by
    rcases max_cases c₁ c₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  obtain ⟨a₀, ha₀_lt, ha₀_bound⟩ :
      ∃ a₀ : ℝ, a₀ < min c₁ c₂ ∧ ∀ j : Fin q, (j : ℕ) < m → -b j / β j < a₀ := by
    by_cases hL : L.Nonempty
    · obtain ⟨j₀, hj₀, hj₀_eq⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (L.image fun j ↦ -b j / β j) (hL.image _))
      have hmax_lt : (L.image fun j ↦ -b j / β j).max' (hL.image _) < min c₁ c₂ := by
        rw [← hj₀_eq]
        exact hmin.1 j₀ (Finset.mem_filter.mp hj₀).2
      refine ⟨((L.image fun j ↦ -b j / β j).max' (hL.image _) + min c₁ c₂) / 2,
        by linarith, fun j hj ↦ ?_⟩
      have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hle : -b j / β j ≤ (L.image fun j ↦ -b j / β j).max' (hL.image _) :=
        Finset.le_max' (L.image fun j ↦ -b j / β j) (-b j / β j)
          (Finset.mem_image.mpr ⟨j, hjL, rfl⟩)
      linarith
    · exact ⟨min c₁ c₂ - 1, by linarith,
        fun j hj ↦ False.elim (hL ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)⟩
  obtain ⟨b₀, hb₀_lt, hb₀_bound⟩ :
      ∃ b₀ : ℝ, max c₁ c₂ < b₀ ∧ ∀ i : Fin p, (i : ℕ) < n → b₀ < (1 - a i) / α i := by
    by_cases hR : R.Nonempty
    · obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (R.image fun i ↦ (1 - a i) / α i) (hR.image _))
      have hlt_min : max c₁ c₂ < (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) := by
        rw [← hi₀_eq]
        exact hmax.2 i₀ (Finset.mem_filter.mp hi₀).2
      refine ⟨(max c₁ c₂ + (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _)) / 2,
        by linarith, fun i hi ↦ ?_⟩
      have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hle : (R.image fun i ↦ (1 - a i) / α i).min' (hR.image _) ≤ (1 - a i) / α i :=
        Finset.min'_le (R.image fun i ↦ (1 - a i) / α i) ((1 - a i) / α i)
          (Finset.mem_image.mpr ⟨i, hiR, rfl⟩)
      linarith
    · exact ⟨max c₁ c₂ + 1, by linarith,
        fun i hi ↦ False.elim (hR ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)⟩
  exact ⟨a₀, b₀, ha₀_lt, hb₀_lt, fun σ hσ ↦
    ⟨fun j hj ↦ (ha₀_bound j hj).trans hσ.1, fun i hi ↦ hσ.2.trans (hb₀_bound i hi)⟩⟩

end Complex

namespace Real

/-- Abscissa invariance of `Real.sectorialFoxH`: for admissible parameters, every abscissa `c`
inside
`InFoxHStrip`, and `x > 0`,
  `(Real.sectorialFoxH ... x : ℂ) = mellinInv c (Complex.foxHKernelGen ...) x`. -/
theorem sectorialFoxH_eq_mellinInv {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) {c x : ℝ}
    (hc : Complex.InFoxHStrip m n p q a α b β c) (hx : 0 < x) :
    (sectorialFoxH m n p q a α b β x : ℂ) = mellinInv c (Complex.foxHKernelGen m n p q a α b β) x :=
      by
  let c₀ : ℝ := Complex.foxHAbscissa m n p q a α b β
  have hc₀ : Complex.InFoxHStrip m n p q a α b β c₀ :=
    Complex.foxHAbscissa_mem_inFoxHStrip hvalid.2.2.2.2.2
  obtain ⟨a₀, b₀, ha₀, hb₀, hIoo⟩ := Complex.exists_inFoxHStrip_Ioo_of_mem hc₀ hc
  have hmin : Complex.InFoxHStrip m n p q a α b β (min c₀ c) :=
    hIoo _ ⟨ha₀, (min_le_max : min c₀ c ≤ max c₀ c).trans_lt hb₀⟩
  have hmax : Complex.InFoxHStrip m n p q a α b β (max c₀ c) :=
    hIoo _ ⟨ha₀.trans_le min_le_max, hb₀⟩
  have hΔ : 0 < Complex.foxHDeltaStar m n p q α β := hvalid.2.2.2.2.1
  let η : ℝ := Real.pi * Complex.foxHDeltaStar m n p q α β / 4
  have hη : 0 < η := by positivity [Real.pi_pos]
  have hθ : η < Real.pi * Complex.foxHDeltaStar m n p q α β / 2 := by
    dsimp [η]; linarith [mul_pos Real.pi_pos hΔ]
  have hstrip : mellinInv c₀ (Complex.foxHKernelGen m n p q a α b β) x =
      mellinInv c (Complex.foxHKernelGen m n p q a α b β) x := by
    refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip (a := a₀) (b := b₀)
      ⟨ha₀.trans_le (min_le_left c₀ c), (le_max_left c₀ c).trans_lt hb₀⟩
      ⟨ha₀.trans_le (min_le_right c₀ c), (le_max_right c₀ c).trans_lt hb₀⟩ hx
      ((Complex.differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).mono fun s hs ↦
        hIoo s.re hs)
      (Complex.verticalIntegrable_foxHKernelGen hvalid hc₀)
      (Complex.verticalIntegrable_foxHKernelGen hvalid hc) fun ε hε ↦ ?_
    obtain ⟨M, _, hbd⟩ := Complex.exists_norm_foxHKernelGen_le_exp hvalid hmin hmax (θ₀ := η) hθ
    have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-η * t)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul M
      simpa using h
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
    have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
    exact (hbd σ hσ t).trans hdist.le
  rw [sectorialFoxH_of_valid hvalid hx,
    Complex.ofReal_re_mellinInv_foxHKernelGen _ _ _ _ _ _ _ _ _ hx, hstrip]

/-- Power-law upper bound for `Real.sectorialFoxH` across `(0, ∞)`: for every abscissa `c` inside
`InFoxHStrip`, there exists `M > 0` such that `|Real.sectorialFoxH ... x| ≤ M * x ^ (-c)` for all
`x > 0`. -/
theorem norm_sectorialFoxH_le_rpow {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) {c : ℝ}
    (hc : Complex.InFoxHStrip m n p q a α b β c) :
    ∃ M > 0, ∀ x : ℝ, 0 < x → |sectorialFoxH m n p q a α b β x| ≤ M * x ^ (-c) := by
  let J : ℝ :=
    ∫ t : ℝ, ‖Complex.foxHKernelGen m n p q a α b β ((c : ℂ) + (t : ℂ) * Complex.I)‖
  let M : ℝ := max ((2 * Real.pi)⁻¹ * J) 1
  refine ⟨M, lt_max_of_lt_right zero_lt_one, fun x hx ↦ ?_⟩
  have hnorm : |sectorialFoxH m n p q a α b β x| =
      ‖mellinInv c (Complex.foxHKernelGen m n p q a α b β) x‖ := by
    rw [← sectorialFoxH_eq_mellinInv hvalid hc hx, Complex.norm_real, Real.norm_eq_abs]
  have hbd := MeasureTheory.norm_mellinInv_le c (Complex.foxHKernelGen m n p q a α b β) hx
  rw [hnorm]
  calc ‖mellinInv c (Complex.foxHKernelGen m n p q a α b β) x‖
      ≤ (2 * Real.pi)⁻¹ * x ^ (-c) * J := hbd
    _ = ((2 * Real.pi)⁻¹ * J) * x ^ (-c) := by ring
    _ ≤ M * x ^ (-c) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hx _).le

end Real

namespace Complex

/-- Sectorial complex analyticity of `Complex.sectorialFoxH` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀}` for every
`θ₀ < π * foxHDeltaStar / 2` when `FoxHValid` holds. -/
theorem analyticOnNhd_sectorialFoxH_sector {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : FoxHValid m n p q a α b β) {θ₀ : ℝ}
    (hθ : θ₀ < Real.pi * foxHDeltaStar m n p q α β / 2) :
    AnalyticOnNhd ℂ (sectorialFoxH m n p q a α b β)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := by
  let c₀ : ℝ := foxHAbscissa m n p q a α b β
  have hc₀ : InFoxHStrip m n p q a α b β c₀ := foxHAbscissa_mem_inFoxHStrip hvalid.2.2.2.2.2
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernelGen_le_exp hvalid hc₀ hc₀ hθ
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ foxHKernelGen m n p q a α b β ((c₀ : ℂ) + (t : ℂ) * I)) volume :=
    ((differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).continuousOn.comp_continuous
      (by fun_prop) fun t ↦ by simpa using hc₀).aestronglyMeasurable
  have ha := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay hmeas
    fun t ↦ hbd c₀ ⟨le_rfl, le_rfl⟩ t
  exact fun z hz ↦ (ha z hz).congr
    (Filter.Eventually.of_forall fun w ↦ (sectorialFoxH_of_valid hvalid w).symm)

/-- Maximal principal-branch sectorial analyticity of `Complex.sectorialFoxH` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < π * foxHDeltaStar / 2}`. -/
theorem analyticOnNhd_sectorialFoxH_slitPlane {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : FoxHValid m n p q a α b β) :
    AnalyticOnNhd ℂ (sectorialFoxH m n p q a α b β)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * foxHDeltaStar m n p q α β / 2} := by
  intro z ⟨hz_slit, harg⟩
  obtain ⟨θ₀, hθ₁, hθ₂⟩ := exists_between harg
  exact analyticOnNhd_sectorialFoxH_sector hvalid hθ₂ z ⟨hz_slit, hθ₁⟩

/-- Sectorial complex analyticity of `Complex.sectorialFoxH` on the punctured sector
`{z : ℂ | z ≠ 0 ∧ |z.arg| < min (π * foxHDeltaStar / 2) π}`. -/
theorem analyticOnNhd_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : FoxHValid m n p q a α b β) :
    AnalyticOnNhd ℂ (sectorialFoxH m n p q a α b β)
      {z : ℂ | z ≠ 0 ∧ |z.arg| < min (Real.pi * foxHDeltaStar m n p q α β / 2) Real.pi} := by
  intro z ⟨hz0, harg⟩
  have hpi : |z.arg| < Real.pi := harg.trans_le (min_le_right _ _)
  have hz_slit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨((le_abs_self z.arg).trans_lt hpi).ne, hz0⟩
  exact analyticOnNhd_sectorialFoxH_slitPlane hvalid z ⟨hz_slit, harg.trans_le (min_le_left _ _)⟩

end Complex

namespace Real

/-- Real analyticity of `Real.sectorialFoxH` on `(0, ∞)` whenever `FoxHValid` holds. -/
theorem analyticOnNhd_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) :
    AnalyticOnNhd ℝ (sectorialFoxH m n p q a α b β) (Ioi 0) := by
  have hΔ : 0 < Complex.foxHDeltaStar m n p q α β := hvalid.2.2.2.2.1
  have hc : AnalyticOnNhd ℝ (fun x : ℝ ↦ (sectorialFoxH m n p q a α b β x : ℂ)) (Ioi 0) :=
    MeasureTheory.analyticOnNhd_real_of_analyticOnNhd_complex
      (Complex.analyticOnNhd_sectorialFoxH hvalid)
      (fun x hx ↦ ⟨Complex.ofReal_ne_zero.mpr hx.ne', by
        rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
        exact lt_min (by positivity [Real.pi_pos]) Real.pi_pos⟩)
      fun x hx ↦ Complex.ofReal_sectorialFoxH hvalid hx
  exact fun x hx ↦ (Complex.reCLM.analyticAt _).comp (hc x hx)

/-- Continuity of `Real.sectorialFoxH` on `(0, ∞)` whenever `FoxHValid` holds. -/
theorem continuousOn_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) :
    ContinuousOn (sectorialFoxH m n p q a α b β) (Ioi 0) :=
  (analyticOnNhd_sectorialFoxH hvalid).continuousOn

/-- Borel measurability of `Real.sectorialFoxH` on `ℝ`. -/
@[fun_prop]
theorem measurable_sectorialFoxH (m n p q : ℕ) (a α : Fin p → ℝ) (b β : Fin q → ℝ) :
    Measurable (sectorialFoxH m n p q a α b β) := by
  by_cases hvalid : Complex.FoxHValid m n p q a α b β
  · have hcont : ContinuousOn (sectorialFoxH m n p q a α b β) (Ioi 0) :=
      continuousOn_sectorialFoxH hvalid
    have hpiece : sectorialFoxH m n p q a α b β =
        Set.piecewise (Ioi 0) (sectorialFoxH m n p q a α b β) 0 := by
      ext x; by_cases hx : 0 < x
      · simp [Set.piecewise, hx]
      · simp [Set.piecewise, hx, sectorialFoxH_of_nonpos m n p q a α b β (not_lt.mp hx)]
    rw [hpiece]
    exact ContinuousOn.measurable_piecewise hcont continuous_zero.continuousOn measurableSet_Ioi
  · have hfun : sectorialFoxH m n p q a α b β = 0 := funext (sectorialFoxH_of_not_valid hvalid)
    rw [hfun]; exact measurable_zero

/-- Forward Mellin transform of `Real.sectorialFoxH` on the open convergence strip
`InFoxHStrip m n p q a α b β z.re`: when `FoxHValid` holds,
`HasMellin (fun x ↦ (Real.sectorialFoxH ... x : ℂ)) z (Complex.foxHKernelGen ... z)`. -/
theorem hasMellin_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) {z : ℂ}
    (hz : Complex.InFoxHStrip m n p q a α b β z.re) :
    HasMellin (fun x : ℝ ↦ (sectorialFoxH m n p q a α b β x : ℂ)) z
      (Complex.foxHKernelGen m n p q a α b β z) := by
  let c₀ : ℝ := Complex.foxHAbscissa m n p q a α b β
  have hc₀ : Complex.InFoxHStrip m n p q a α b β c₀ :=
    Complex.foxHAbscissa_mem_inFoxHStrip hvalid.2.2.2.2.2
  obtain ⟨a₀, b₀, ha₀, hb₀, hIoo⟩ := Complex.exists_inFoxHStrip_Ioo_of_mem hc₀ hz
  have hΔ : 0 < Complex.foxHDeltaStar m n p q α β := hvalid.2.2.2.2.1
  let η : ℝ := Real.pi * Complex.foxHDeltaStar m n p q α β / 4
  have hη : 0 < η := by positivity [Real.pi_pos]
  have hθ : η < Real.pi * Complex.foxHDeltaStar m n p q α β / 2 := by
    dsimp [η]; linarith [mul_pos Real.pi_pos hΔ]
  have hm := MeasureTheory.hasMellin_mellinInv_of_strip
    ⟨ha₀.trans_le (min_le_left c₀ z.re), (le_max_left c₀ z.re).trans_lt hb₀⟩
    (ha₀.trans_le (min_le_right c₀ z.re)) ((le_max_right c₀ z.re).trans_lt hb₀)
    ((Complex.differentiableOn_foxHKernelGen hvalid.2.2.1 hvalid.2.2.2.1).mono fun s hs ↦
      hIoo s.re hs)
    (fun σ hσ ↦ Complex.verticalIntegrable_foxHKernelGen hvalid (hIoo σ hσ))
    fun σ₁ σ₂ hσ₁ hσ₂ ε hε ↦ by
      rcases le_or_gt σ₁ σ₂ with hle | hlt
      · have hs₁ : Complex.InFoxHStrip m n p q a α b β σ₁ := hIoo σ₁ ⟨hσ₁, hle.trans_lt hσ₂⟩
        have hs₂ : Complex.InFoxHStrip m n p q a α b β σ₂ := hIoo σ₂ ⟨hσ₁.trans_le hle, hσ₂⟩
        obtain ⟨M, _, hbd⟩ := Complex.exists_norm_foxHKernelGen_le_exp hvalid hs₁ hs₂ (θ₀ := η) hθ
        have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-η * t)) atTop (𝓝 0) := by
          have h := (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul M
          simpa using h
        obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
        refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
        have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
        exact (hbd σ hσ t).trans hdist.le
      · exact ⟨0, fun _ _ σ hσ ↦ (hlt.not_ge (hσ.1.trans hσ.2)).elim⟩
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      mellinInv c₀ (Complex.foxHKernelGen m n p q a α b β) x =
        (sectorialFoxH m n p q a α b β x : ℂ) := fun x hx ↦ by
    rw [Complex.ofReal_sectorialFoxH hvalid hx, Complex.sectorialFoxH_of_valid hvalid,
      MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv _ _ hx]
  refine ⟨hm.1.congr_fun (fun x hx ↦ congr_arg _ (hcongr x hx)) measurableSet_Ioi, ?_⟩
  rw [← hm.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congr_arg _ (hcongr x hx).symm

/-- Mellin transform identity $\mathcal{M}[H_{p,q}^{m,n}](z) = \Theta(z)$ on the open
convergence strip `InFoxHStrip m n p q a α b β z.re`. -/
theorem mellin_sectorialFoxH {m n p q : ℕ} {a α : Fin p → ℝ} {b β : Fin q → ℝ}
    (hvalid : Complex.FoxHValid m n p q a α b β) {z : ℂ}
    (hz : Complex.InFoxHStrip m n p q a α b β z.re) :
    mellin (fun x : ℝ ↦ (sectorialFoxH m n p q a α b β x : ℂ)) z =
      Complex.foxHKernelGen m n p q a α b β z :=
  (hasMellin_sectorialFoxH hvalid hz).2

end Real
