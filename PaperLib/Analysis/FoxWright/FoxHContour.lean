module

public import PaperLib.Analysis.Contour.MellinBarnes
public import PaperLib.Analysis.Contour.MellinBarnesDeform
public import PaperLib.Analysis.FoxWright.FoxH
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.SectorBounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# General Fox $H$-Function Parameter Tuples, Mellin--Barnes Contours, and Transformations

Develops the general multi-parameter Fox $H$-function
$$H_{p,q}^{m,n}\!\left(z \,\middle|\, \genfrac{}{}{0pt}{}{(a_i, \alpha_i)_{1 \le i \le p}}
  {(b_j, \beta_j)_{1 \le j \le q}}\right)
  = \frac{1}{2\pi i} \int_{\mathcal{L}}
    \frac{\prod_{j=1}^{m} \Gamma(b_j + \beta_j s) \prod_{i=1}^{n} \Gamma(1 - a_i - \alpha_i s)}
      {\prod_{j=m+1}^{q} \Gamma(1 - b_j - \beta_j s) \prod_{i=n+1}^{p} \Gamma(a_i + \alpha_i s)}
    \, z^{-s}\,\mathrm{d}s$$
on canonical Mellin--Barnes contour integrals (`Complex.mellinBarnesContourIntegral`,
`Complex.mellinBarnesVertical`, `Complex.mellinBarnesLeftLoop`, `Complex.mellinBarnesRightLoop`):

1. **Parameter tuples, poles, separating strips, and algebraic invariants**: `Complex.FoxHParams`
   with left/right pole lattices `leftPole`/`rightPole`, `InSeparatingStrip`, `StripNonempty`,
   `PolesSeparated`, the classical invariants `deltaStar`, `smallDeltaStar`, `aParam`,
   `ypsilonParam`, `muParam`, `hParam`, and dual/shifted/scaled/single-channel constructors.
2. **Contour definitions, holomorphy, Stirling decay, and strip invariance**:
   `Complex.generalFoxHKernel`, `Complex.generalFoxHIntegrand`, `Complex.generalFoxHContour`,
   `Complex.generalFoxHVertical`, `Complex.generalFoxHLeftLoop`, `Complex.generalFoxHRightLoop`,
   and `Real.generalFoxHVertical`, together with pole-avoidance differentiability, uniform vertical
   exponential decay $O(\mathrm{e}^{-\theta_0 |t|})$ for $\theta_0 < \frac{\pi}{2} a^*$ inside any
   separating strip, vertical Mellin--Barnes integrability, and Cauchy abscissa invariance.
3. **Elementary transformation laws and single-channel reduction**: inversion $z \mapsto z^{-1}$
   via `FoxHParams.dual`, complex power absorption $z^\sigma H(z)$ via `FoxHParams.shift`, positive
   power scaling $z \mapsto z^k$ ($k > 0$) via `FoxHParams.scale`, and exact identification of
   `FoxHParams.of1110` with `Complex.foxH1110` and `Real.foxH1110`.

## Main declarations

* `Complex.FoxHParams`, `Complex.FoxHParams.leftPole`, `Complex.FoxHParams.rightPole`,
  `Complex.FoxHParams.IsLeftPole`, `Complex.FoxHParams.IsRightPole`,
  `Complex.FoxHParams.PolesSeparated`, `Complex.FoxHParams.InSeparatingStrip`,
  `Complex.FoxHParams.StripNonempty`, `Complex.FoxHParams.exists_inSeparatingStrip`,
  `Complex.FoxHParams.polesSeparated_of_stripNonempty`: Fox-$H$ parameter data, pole lattices,
  and separating-strip theory.
* `Complex.FoxHParams.deltaStar`, `Complex.FoxHParams.smallDeltaStar`,
  `Complex.FoxHParams.aParam`, `Complex.FoxHParams.ypsilonParam`,
  `Complex.FoxHParams.muParam`, `Complex.FoxHParams.hParam`, `Complex.FoxHParams.dual`,
  `Complex.FoxHParams.shift`, `Complex.FoxHParams.scale`, `Complex.FoxHParams.of1110`: classical
  algebraic invariants and parameter transformations.
* `Complex.generalFoxHKernel`, `Complex.generalFoxHIntegrand`, `Complex.generalFoxHContour`,
  `Complex.generalFoxHVertical`, `Complex.generalFoxHLeftLoop`, `Complex.generalFoxHRightLoop`,
  `Real.generalFoxHVertical`: general Mellin--Barnes Fox-$H$ kernel and contour integrals.
* `Complex.differentiableAt_generalFoxHKernel`, `Complex.differentiableAt_generalFoxHIntegrand`,
  `Complex.exists_norm_generalFoxHKernel_le_of_inSeparatingStrip`,
  `Complex.mellinBarnesIntegrable_generalFoxHVertical_of_aParam_pos`,
  `Complex.generalFoxHVertical_eq_of_inSeparatingStrip`: holomorphy, uniform Stirling decay,
  vertical integrability, and Cauchy strip invariance.
* `Complex.generalFoxHVertical_inv`, `Complex.generalFoxHVertical_shift`,
  `Complex.generalFoxHVertical_scale`, `Complex.generalFoxHVertical_of1110_eq_foxH1110`,
  `Real.generalFoxHVertical_of1110_eq_foxH1110`: elementary transformations and reduction to
  $H_{1,1}^{1,0}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### 1. Parameter Tuple, Poles, Strips, and Algebraic Invariants -/

/-- Parameter tuple defining a general Fox $H$-function $H_{p,q}^{m,n}(z)$ with orders
$0 \le m \le q$, $0 \le n \le p$, upper parameters $(a_i, \alpha_i)_{i < p}$, and lower parameters
$(b_j, \beta_j)_{j < q}$ with $\alpha_i, \beta_j > 0$. -/
@[ext]
structure FoxHParams (m n p q : ℕ) where
  /-- Order condition `m ≤ q` on the lower Gamma factors. -/
  hm : m ≤ q
  /-- Order condition `n ≤ p` on the upper Gamma factors. -/
  hn : n ≤ p
  /-- Upper complex shift parameters $a_i \in \mathbb{C}$. -/
  a : Fin p → ℂ
  /-- Upper positive scaling parameters $\alpha_i > 0$. -/
  α : Fin p → ℝ
  /-- Lower complex shift parameters $b_j \in \mathbb{C}$. -/
  b : Fin q → ℂ
  /-- Lower positive scaling parameters $\beta_j > 0$. -/
  β : Fin q → ℝ
  /-- Strict positivity of every upper scaling parameter $\alpha_i$. -/
  α_pos : ∀ i, 0 < α i
  /-- Strict positivity of every lower scaling parameter $\beta_j$. -/
  β_pos : ∀ j, 0 < β j

namespace FoxHParams

variable {m n p q : ℕ}

/-- Every upper scaling parameter `(P.α i : ℂ)` is nonzero in `ℂ`. -/
theorem α_coe_ne_zero (P : FoxHParams m n p q) (i : Fin p) : (P.α i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (P.α_pos i).ne'

/-- Every lower scaling parameter `(P.β j : ℂ)` is nonzero in `ℂ`. -/
theorem β_coe_ne_zero (P : FoxHParams m n p q) (j : Fin q) : (P.β j : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (P.β_pos j).ne'

/-- Left-lattice pole $-(b_j + k) / \beta_j$ ($k \in \mathbb{N}$) of the lower numerator factor
$\Gamma(b_j + \beta_j s)$ (active in the kernel when $j < m$). -/
def leftPole (P : FoxHParams m n p q) (j : Fin q) (k : ℕ) : ℂ :=
  -((P.β j : ℂ))⁻¹ * (P.b j + (k : ℂ))

/-- Definitional unfolding of `Complex.FoxHParams.leftPole`. -/
theorem leftPole_def (P : FoxHParams m n p q) (j : Fin q) (k : ℕ) :
    P.leftPole j k = -((P.β j : ℂ))⁻¹ * (P.b j + (k : ℂ)) := by rfl

/-- Right-lattice pole $(1 - a_i + k) / \alpha_i$ ($k \in \mathbb{N}$) of the upper numerator
factor $\Gamma(1 - a_i - \alpha_i s)$ (active in the kernel when $i < n$). -/
def rightPole (P : FoxHParams m n p q) (i : Fin p) (k : ℕ) : ℂ :=
  ((P.α i : ℂ))⁻¹ * (1 - P.a i + (k : ℂ))

/-- Definitional unfolding of `Complex.FoxHParams.rightPole`. -/
theorem rightPole_def (P : FoxHParams m n p q) (i : Fin p) (k : ℕ) :
    P.rightPole i k = ((P.α i : ℂ))⁻¹ * (1 - P.a i + (k : ℂ)) := by rfl

/-- Predicate holding when `s : ℂ` is a pole of an active lower numerator factor
$\Gamma(b_j + \beta_j s)$ ($j < m$). -/
def IsLeftPole (P : FoxHParams m n p q) (s : ℂ) : Prop :=
  ∃ j, j.1 < m ∧ ∃ k, s = P.leftPole j k

/-- Characterization of `Complex.FoxHParams.IsLeftPole`. -/
@[simp, grind =]
theorem isLeftPole_iff (P : FoxHParams m n p q) (s : ℂ) :
    P.IsLeftPole s ↔ ∃ j, j.1 < m ∧ ∃ k, s = P.leftPole j k := by rfl

/-- Predicate holding when `s : ℂ` is a pole of an active upper numerator factor
$\Gamma(1 - a_i - \alpha_i s)$ ($i < n$). -/
def IsRightPole (P : FoxHParams m n p q) (s : ℂ) : Prop :=
  ∃ i, i.1 < n ∧ ∃ k, s = P.rightPole i k

/-- Characterization of `Complex.FoxHParams.IsRightPole`. -/
@[simp, grind =]
theorem isRightPole_iff (P : FoxHParams m n p q) (s : ℂ) :
    P.IsRightPole s ↔ ∃ i, i.1 < n ∧ ∃ k, s = P.rightPole i k := by rfl

/-- Disjointness of the active left and right pole lattices. -/
def PolesSeparated (P : FoxHParams m n p q) : Prop :=
  ∀ j, j.1 < m → ∀ i, i.1 < n → ∀ k₁ k₂, P.leftPole j k₁ ≠ P.rightPole i k₂

/-- Characterization of `Complex.FoxHParams.PolesSeparated`. -/
@[simp, grind =]
theorem polesSeparated_iff (P : FoxHParams m n p q) :
    P.PolesSeparated ↔
      ∀ j, j.1 < m → ∀ i, i.1 < n → ∀ k₁ k₂, P.leftPole j k₁ ≠ P.rightPole i k₂ := by rfl

/-- Abscissa `c : ℝ` lies in the open vertical strip separating all active left and right poles:
$-\mathrm{Re}(b_j) / \beta_j < c$ for all $j < m$ and $c < (1 - \mathrm{Re}(a_i)) / \alpha_i$
for all $i < n$. -/
def InSeparatingStrip (P : FoxHParams m n p q) (c : ℝ) : Prop :=
  (∀ j : Fin q, j.1 < m → -(P.b j).re / P.β j < c) ∧
    (∀ i : Fin p, i.1 < n → c < (1 - (P.a i).re) / P.α i)

/-- Characterization of `Complex.FoxHParams.InSeparatingStrip`. -/
@[simp, grind =]
theorem inSeparatingStrip_iff (P : FoxHParams m n p q) (c : ℝ) :
    P.InSeparatingStrip c ↔
      (∀ j : Fin q, j.1 < m → -(P.b j).re / P.β j < c) ∧
        (∀ i : Fin p, i.1 < n → c < (1 - (P.a i).re) / P.α i) := by rfl

/-- Nonemptiness condition for the separating strip: every active left threshold
$-\mathrm{Re}(b_j)/\beta_j$ lies strictly below every active right threshold
$(1 - \mathrm{Re}(a_i))/\alpha_i$. -/
def StripNonempty (P : FoxHParams m n p q) : Prop :=
  ∀ j : Fin q, j.1 < m → ∀ i : Fin p, i.1 < n →
    -(P.b j).re / P.β j < (1 - (P.a i).re) / P.α i

/-- Characterization of `Complex.FoxHParams.StripNonempty`. -/
@[simp, grind =]
theorem stripNonempty_iff (P : FoxHParams m n p q) :
    P.StripNonempty ↔
      ∀ j : Fin q, j.1 < m → ∀ i : Fin p, i.1 < n →
        -(P.b j).re / P.β j < (1 - (P.a i).re) / P.α i := by rfl

/-- Any closed interval `[c₁, c₂]` whose endpoints lie in the separating strip lies entirely inside
the separating strip. -/
theorem InSeparatingStrip.mono_Icc {P : FoxHParams m n p q} {c₁ c₂ c : ℝ}
    (hc₁ : P.InSeparatingStrip c₁) (hc₂ : P.InSeparatingStrip c₂) (hc : c ∈ Set.Icc c₁ c₂) :
    P.InSeparatingStrip c :=
  ⟨fun j hj ↦ (hc₁.1 j hj).trans_le hc.1, fun i hi ↦ hc.2.trans_lt (hc₂.2 i hi)⟩

/-- Whenever `P.StripNonempty` holds, there exists an abscissa `c : ℝ` in the separating strip. -/
theorem exists_inSeparatingStrip (P : FoxHParams m n p q) (h : P.StripNonempty) :
    ∃ c : ℝ, P.InSeparatingStrip c := by
  let L : Finset ℝ := (Finset.univ.filter (fun j : Fin q ↦ j.1 < m)).image
    (fun j ↦ -(P.b j).re / P.β j)
  let R : Finset ℝ := (Finset.univ.filter (fun i : Fin p ↦ i.1 < n)).image
    (fun i ↦ (1 - (P.a i).re) / P.α i)
  have hmemL : ∀ {j : Fin q}, j.1 < m → -(P.b j).re / P.β j ∈ L := fun hj ↦
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  have hmemR : ∀ {i : Fin p}, i.1 < n → (1 - (P.a i).re) / P.α i ∈ R := fun hi ↦
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  by_cases hL : L.Nonempty <;> by_cases hR : R.Nonempty
  · have hlt : L.max' hL < R.min' hR := by
      rcases Finset.mem_image.mp (L.max'_mem hL) with ⟨j, hj, hj_eq⟩
      rcases Finset.mem_image.mp (R.min'_mem hR) with ⟨i, hi, hi_eq⟩
      rw [← hj_eq, ← hi_eq]
      exact h j (Finset.mem_filter.mp hj).2 i (Finset.mem_filter.mp hi).2
    refine ⟨(L.max' hL + R.min' hR) / 2, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · linarith [L.le_max' _ (hmemL hj)]
    · linarith [R.min'_le _ (hmemR hi)]
  · exact ⟨L.max' hL + 1, fun j hj ↦ by linarith [L.le_max' _ (hmemL hj)],
      fun i hi ↦ (hR ⟨_, hmemR hi⟩).elim⟩
  · exact ⟨R.min' hR - 1, fun j hj ↦ (hL ⟨_, hmemL hj⟩).elim,
      fun i hi ↦ by linarith [R.min'_le _ (hmemR hi)]⟩
  · exact ⟨0, fun j hj ↦ (hL ⟨_, hmemL hj⟩).elim, fun i hi ↦ (hR ⟨_, hmemR hi⟩).elim⟩

/-- Every left pole `P.leftPole j k` has real part at most `-(P.b j).re / P.β j`. -/
theorem re_leftPole_le_neg_re_div (P : FoxHParams m n p q) (j : Fin q) (k : ℕ) :
    (P.leftPole j k).re ≤ -(P.b j).re / P.β j := by
  rw [leftPole_def]
  have hre : (-((P.β j : ℂ))⁻¹ * (P.b j + (k : ℂ))).re =
      -((P.β j)⁻¹ * ((P.b j).re + (k : ℝ))) := by simp
  rw [hre, inv_mul_eq_div, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (P.β_pos j).le

/-- Every right pole `P.rightPole i k` has real part at least `(1 - (P.a i).re) / P.α i`. -/
theorem div_le_re_rightPole (P : FoxHParams m n p q) (i : Fin p) (k : ℕ) :
    (1 - (P.a i).re) / P.α i ≤ (P.rightPole i k).re := by
  rw [rightPole_def]
  have hre : (((P.α i : ℂ))⁻¹ * (1 - P.a i + (k : ℂ))).re =
      (P.α i)⁻¹ * (1 - (P.a i).re + (k : ℝ)) := by simp
  rw [hre, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (P.α_pos i).le

/-- Nonemptiness of the separating strip implies disjointness of active left and right poles. -/
theorem polesSeparated_of_stripNonempty (P : FoxHParams m n p q) (h : P.StripNonempty) :
    P.PolesSeparated := by
  intro j hj i hi k₁ k₂ heq
  have hre := congrArg Complex.re heq
  linarith [P.re_leftPole_le_neg_re_div j k₁, h j hj i hi, P.div_le_re_rightPole i k₂]

/-- Fox-$H$ balance invariant $\Delta^* = \sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i$. -/
def deltaStar (P : FoxHParams m n p q) : ℝ :=
  (∑ j : Fin q, P.β j) - (∑ i : Fin p, P.α i)

/-- Definitional unfolding of `Complex.FoxHParams.deltaStar`. -/
theorem deltaStar_def (P : FoxHParams m n p q) :
    P.deltaStar = (∑ j : Fin q, P.β j) - (∑ i : Fin p, P.α i) := by rfl

/-- Complex shift balance invariant $\delta^* = \sum_{j=1}^q b_j - \sum_{i=1}^p a_i$. -/
def smallDeltaStar (P : FoxHParams m n p q) : ℂ :=
  (∑ j : Fin q, P.b j) - (∑ i : Fin p, P.a i)

/-- Definitional unfolding of `Complex.FoxHParams.smallDeltaStar`. -/
theorem smallDeltaStar_def (P : FoxHParams m n p q) :
    P.smallDeltaStar = (∑ j : Fin q, P.b j) - (∑ i : Fin p, P.a i) := by rfl

/-- Sectorial convergence parameter
$a^* = \sum_{j=1}^m \beta_j + \sum_{i=1}^n \alpha_i - \sum_{j=m+1}^q \beta_j
- \sum_{i=n+1}^p \alpha_i$. -/
def aParam (P : FoxHParams m n p q) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m), P.β j) +
    (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n), P.α i) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1), P.β j) -
    (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.1), P.α i)

/-- Definitional unfolding of `Complex.FoxHParams.aParam`. -/
theorem aParam_def (P : FoxHParams m n p q) :
    P.aParam =
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m), P.β j) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n), P.α i) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1), P.β j) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.1), P.α i) := by rfl

/-- Fox-$H$ exponent difference $\Upsilon = \sum_{i=1}^n \alpha_i - \sum_{j=m+1}^q \beta_j$. -/
def ypsilonParam (P : FoxHParams m n p q) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n), P.α i) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1), P.β j)

/-- Definitional unfolding of `Complex.FoxHParams.ypsilonParam`. -/
theorem ypsilonParam_def (P : FoxHParams m n p q) :
    P.ypsilonParam =
      (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n), P.α i) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1), P.β j) := by rfl

/-- Fox-$H$ asymptotic shift invariant $\mu = \delta^* + (p - q)/2$. -/
def muParam (P : FoxHParams m n p q) : ℂ :=
  P.smallDeltaStar + (((p : ℝ) - (q : ℝ)) / 2 : ℝ)

/-- Definitional unfolding of `Complex.FoxHParams.muParam`. -/
theorem muParam_def (P : FoxHParams m n p q) :
    P.muParam = P.smallDeltaStar + (((p : ℝ) - (q : ℝ)) / 2 : ℝ) := by rfl

/-- Fox-$H$ convergence-radius scaling constant
$\delta = \prod_{j=1}^q \beta_j^{\beta_j} \prod_{i=1}^p \alpha_i^{-\alpha_i} > 0$. -/
def hParam (P : FoxHParams m n p q) : ℝ :=
  (∏ j : Fin q, P.β j ^ P.β j) * (∏ i : Fin p, P.α i ^ (-P.α i))

/-- Definitional unfolding of `Complex.FoxHParams.hParam`. -/
theorem hParam_def (P : FoxHParams m n p q) :
    P.hParam = (∏ j : Fin q, P.β j ^ P.β j) * (∏ i : Fin p, P.α i ^ (-P.α i)) := by rfl

/-- Strict positivity of `P.hParam`. -/
theorem hParam_pos (P : FoxHParams m n p q) : 0 < P.hParam := by
  rw [hParam_def]
  exact mul_pos
    (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (P.β_pos j) _)
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (P.α_pos i) _)

/-- Dual parameter tuple for $z \mapsto z^{-1}$, replacing `((a_i, α_i), (b_j, β_j))` by
`((1 - b_j, β_j), (1 - a_i, α_i))` of orders `(n, m, q, p)`. -/
def dual (P : FoxHParams m n p q) : FoxHParams n m q p where
  hm := P.hn
  hn := P.hm
  a := fun j ↦ 1 - P.b j
  α := P.β
  b := fun i ↦ 1 - P.a i
  β := P.α
  α_pos := P.β_pos
  β_pos := P.α_pos

/-- Upper complex shifts of `P.dual`. -/
@[simp, grind =]
theorem dual_a (P : FoxHParams m n p q) (j : Fin q) : P.dual.a j = 1 - P.b j := by rfl

/-- Upper real scales of `P.dual`. -/
@[simp, grind =]
theorem dual_α (P : FoxHParams m n p q) (j : Fin q) : P.dual.α j = P.β j := by rfl

/-- Lower complex shifts of `P.dual`. -/
@[simp, grind =]
theorem dual_b (P : FoxHParams m n p q) (i : Fin p) : P.dual.b i = 1 - P.a i := by rfl

/-- Lower real scales of `P.dual`. -/
@[simp, grind =]
theorem dual_β (P : FoxHParams m n p q) (i : Fin p) : P.dual.β i = P.α i := by rfl

/-- Invariance of `aParam` under parameter dualization. -/
theorem dual_aParam (P : FoxHParams m n p q) : P.dual.aParam = P.aParam := by
  simp only [aParam_def, dual_α, dual_β]; ring

/-- Dual separating strip characterization: `-c` separates `P.dual` iff `c` separates `P`. -/
theorem inSeparatingStrip_dual_iff (P : FoxHParams m n p q) (c : ℝ) :
    P.dual.InSeparatingStrip (-c) ↔ P.InSeparatingStrip c := by
  simp only [inSeparatingStrip_iff, dual_a, dual_α, dual_b, dual_β, Complex.sub_re,
    Complex.one_re, sub_sub_cancel]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun j hj ↦ by have h := h₂ j hj; rw [neg_div]; linarith,
      fun i hi ↦ by have h := h₁ i hi; rw [neg_div] at h; linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i hi ↦ by have h := h₂ i hi; rw [neg_div]; linarith,
      fun j hj ↦ by have h := h₁ j hj; rw [neg_div] at h; linarith⟩

/-- Complex parameter shift by `σ : ℂ`, sending `a_i ↦ a_i + σ α_i` and `b_j ↦ b_j + σ β_j`. -/
def shift (P : FoxHParams m n p q) (σ : ℂ) : FoxHParams m n p q where
  hm := P.hm
  hn := P.hn
  a := fun i ↦ P.a i + σ * (P.α i : ℂ)
  α := P.α
  b := fun j ↦ P.b j + σ * (P.β j : ℂ)
  β := P.β
  α_pos := P.α_pos
  β_pos := P.β_pos

/-- Upper complex shifts of `P.shift σ`. -/
@[simp, grind =]
theorem shift_a (P : FoxHParams m n p q) (σ : ℂ) (i : Fin p) :
    (P.shift σ).a i = P.a i + σ * (P.α i : ℂ) := by rfl

/-- Upper real scales of `P.shift σ`. -/
@[simp, grind =]
theorem shift_α (P : FoxHParams m n p q) (σ : ℂ) (i : Fin p) : (P.shift σ).α i = P.α i := by rfl

/-- Lower complex shifts of `P.shift σ`. -/
@[simp, grind =]
theorem shift_b (P : FoxHParams m n p q) (σ : ℂ) (j : Fin q) :
    (P.shift σ).b j = P.b j + σ * (P.β j : ℂ) := by rfl

/-- Lower real scales of `P.shift σ`. -/
@[simp, grind =]
theorem shift_β (P : FoxHParams m n p q) (σ : ℂ) (j : Fin q) : (P.shift σ).β j = P.β j := by rfl

/-- Invariance of `aParam` under complex shift `P.shift σ`. -/
theorem shift_aParam (P : FoxHParams m n p q) (σ : ℂ) : (P.shift σ).aParam = P.aParam := by
  simp only [aParam_def, shift_α, shift_β]

/-- Separating strip translation under `P.shift σ`. -/
theorem inSeparatingStrip_shift_iff (P : FoxHParams m n p q) (σ : ℂ) (c : ℝ) :
    (P.shift σ).InSeparatingStrip (c - σ.re) ↔ P.InSeparatingStrip c := by
  simp only [inSeparatingStrip_iff, shift_a, shift_α, shift_b, shift_β, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hb : ∀ j : Fin q, -((P.b j).re + σ.re * P.β j) / P.β j =
      -(P.b j).re / P.β j - σ.re := fun j ↦ by field_simp [(P.β_pos j).ne']; ring
  have ha : ∀ i : Fin p, (1 - ((P.a i).re + σ.re * P.α i)) / P.α i =
      (1 - (P.a i).re) / P.α i - σ.re := fun i ↦ by field_simp [(P.α_pos i).ne']; ring
  simp_rw [hb, ha]
  constructor <;> rintro ⟨h₁, h₂⟩ <;>
    exact ⟨fun j hj ↦ by linarith [h₁ j hj], fun i hi ↦ by linarith [h₂ i hi]⟩

/-- Positive real scaling of all weight parameters by `k > 0`, sending `α_i ↦ k α_i` and
`β_j ↦ k β_j`. -/
def scale (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) : FoxHParams m n p q where
  hm := P.hm
  hn := P.hn
  a := P.a
  α := fun i ↦ k * P.α i
  b := P.b
  β := fun j ↦ k * P.β j
  α_pos := fun i ↦ mul_pos hk (P.α_pos i)
  β_pos := fun j ↦ mul_pos hk (P.β_pos j)

/-- Upper complex shifts of `P.scale hk`. -/
@[simp, grind =]
theorem scale_a (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) (i : Fin p) :
    (P.scale hk).a i = P.a i := by rfl

/-- Upper real scales of `P.scale hk`. -/
@[simp, grind =]
theorem scale_α (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) (i : Fin p) :
    (P.scale hk).α i = k * P.α i := by rfl

/-- Lower complex shifts of `P.scale hk`. -/
@[simp, grind =]
theorem scale_b (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) (j : Fin q) :
    (P.scale hk).b j = P.b j := by rfl

/-- Lower real scales of `P.scale hk`. -/
@[simp, grind =]
theorem scale_β (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) (j : Fin q) :
    (P.scale hk).β j = k * P.β j := by rfl

/-- Scaling behavior of `aParam` under `P.scale hk`. -/
theorem scale_aParam (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) :
    (P.scale hk).aParam = k * P.aParam := by
  simp only [aParam_def, scale_α, scale_β, ← Finset.mul_sum]; ring

/-- Separating strip scaling under `P.scale hk`. -/
theorem inSeparatingStrip_scale_iff (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) (c : ℝ) :
    (P.scale hk).InSeparatingStrip (c / k) ↔ P.InSeparatingStrip c := by
  simp only [inSeparatingStrip_iff, scale_a, scale_α, scale_b, scale_β]
  have hb : ∀ j : Fin q, -(P.b j).re / (k * P.β j) = (-(P.b j).re / P.β j) / k :=
    fun j ↦ by ring
  have ha : ∀ i : Fin p, (1 - (P.a i).re) / (k * P.α i) = ((1 - (P.a i).re) / P.α i) / k :=
    fun i ↦ by ring
  simp_rw [hb, ha, div_lt_div_iff_of_pos_right hk]

/-- Single-channel `FoxHParams 1 0 1 1` embedding `(a₁, A₁)` on top and `(b₁, B₁)` on bottom for
$H_{1,1}^{1,0}$. -/
def of1110 (a₁ A₁ b₁ B₁ : ℝ) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) : FoxHParams 1 0 1 1 where
  hm := le_rfl
  hn := Nat.zero_le 1
  a := fun _ ↦ (a₁ : ℂ)
  α := fun _ ↦ A₁
  b := fun _ ↦ (b₁ : ℂ)
  β := fun _ ↦ B₁
  α_pos := fun _ ↦ hA₁
  β_pos := fun _ ↦ hB₁

/-- Upper complex shift of `FoxHParams.of1110`. -/
@[simp, grind =]
theorem of1110_a (a₁ A₁ b₁ B₁ : ℝ) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (i : Fin 1) :
    (of1110 a₁ A₁ b₁ B₁ hA₁ hB₁).a i = (a₁ : ℂ) := by rfl

/-- Upper real scale of `FoxHParams.of1110`. -/
@[simp, grind =]
theorem of1110_α (a₁ A₁ b₁ B₁ : ℝ) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (i : Fin 1) :
    (of1110 a₁ A₁ b₁ B₁ hA₁ hB₁).α i = A₁ := by rfl

/-- Lower complex shift of `FoxHParams.of1110`. -/
@[simp, grind =]
theorem of1110_b (a₁ A₁ b₁ B₁ : ℝ) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (j : Fin 1) :
    (of1110 a₁ A₁ b₁ B₁ hA₁ hB₁).b j = (b₁ : ℂ) := by rfl

/-- Lower real scale of `FoxHParams.of1110`. -/
@[simp, grind =]
theorem of1110_β (a₁ A₁ b₁ B₁ : ℝ) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (j : Fin 1) :
    (of1110 a₁ A₁ b₁ B₁ hA₁ hB₁).β j = B₁ := by rfl

/-- Evaluation of `aParam` on the single-channel embedding `FoxHParams.of1110`. -/
theorem of1110_aParam (a₁ A₁ b₁ B₁ : ℝ) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) :
    (of1110 a₁ A₁ b₁ B₁ hA₁ hB₁).aParam = B₁ - A₁ := by
  rw [aParam_def]
  have hf1 : Finset.univ.filter (fun j : Fin 1 ↦ j.1 < 1) = Finset.univ := by ext j; simp
  have hf2 : Finset.univ.filter (fun i : Fin 1 ↦ i.1 < 0) = ∅ := by ext i; simp
  have hf3 : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ j.1) = ∅ := by ext j; simp
  have hf4 : Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ i.1) = Finset.univ := by ext i; simp
  rw [hf1, hf2, hf3, hf4]; simp

/-- Characterization of the separating strip for `FoxHParams.of1110`. -/
theorem inSeparatingStrip_of1110_iff (a₁ A₁ b₁ B₁ : ℝ) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (c : ℝ) :
    (of1110 a₁ A₁ b₁ B₁ hA₁ hB₁).InSeparatingStrip c ↔ -b₁ / B₁ < c := by
  simp only [inSeparatingStrip_iff, of1110_b, of1110_β, Complex.ofReal_re]
  exact ⟨fun ⟨h₁, _⟩ ↦ h₁ 0 (by decide),
    fun hc ↦ ⟨fun _ _ ↦ hc, fun i hi ↦ (Nat.not_lt_zero i.1 hi).elim⟩⟩

end FoxHParams

/-! ### 2. General Fox $H$-Function Definitions, Holomorphy, Decay, and Strip Invariance -/

variable {m n p q : ℕ}

/-- Mellin--Barnes Gamma-product kernel $\mathcal{H}_{p,q}^{m,n}(s)$ associated to `P`:
$$\frac{\prod_{j < m} \Gamma(b_j + \beta_j s) \prod_{i < n} \Gamma(1 - a_i - \alpha_i s)}
  {\prod_{m \le j} \Gamma(1 - b_j - \beta_j s) \prod_{n \le i} \Gamma(a_i + \alpha_i s)}.$$ -/
def generalFoxHKernel (P : FoxHParams m n p q) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
      Complex.Gamma (P.b j + (P.β j : ℂ) * s)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n),
      Complex.Gamma (1 - P.a i - (P.α i : ℂ) * s))) /
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
      Complex.Gamma (1 - P.b j - (P.β j : ℂ) * s)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.1),
      Complex.Gamma (P.a i + (P.α i : ℂ) * s)))

/-- Function-level unfolding of `Complex.generalFoxHKernel`. -/
theorem generalFoxHKernel_def (P : FoxHParams m n p q) :
    generalFoxHKernel P = fun s ↦
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
          Complex.Gamma (P.b j + (P.β j : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n),
          Complex.Gamma (1 - P.a i - (P.α i : ℂ) * s))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
          Complex.Gamma (1 - P.b j - (P.β j : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.1),
          Complex.Gamma (P.a i + (P.α i : ℂ) * s))) := by rfl

/-- Pointwise evaluation of `Complex.generalFoxHKernel`. -/
@[simp, grind =]
theorem generalFoxHKernel_apply (P : FoxHParams m n p q) (s : ℂ) :
    generalFoxHKernel P s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
          Complex.Gamma (P.b j + (P.β j : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n),
          Complex.Gamma (1 - P.a i - (P.α i : ℂ) * s))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
          Complex.Gamma (1 - P.b j - (P.β j : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.1),
          Complex.Gamma (P.a i + (P.α i : ℂ) * s))) := by rfl

/-- Mellin--Barnes integrand $\mathcal{H}_{p,q}^{m,n}(s)\, z^{-s}$ of the general Fox
$H$-function. -/
def generalFoxHIntegrand (P : FoxHParams m n p q) (z s : ℂ) : ℂ :=
  generalFoxHKernel P s * z ^ (-s)

/-- Function-level unfolding of `Complex.generalFoxHIntegrand`. -/
theorem generalFoxHIntegrand_def (P : FoxHParams m n p q) (z : ℂ) :
    generalFoxHIntegrand P z = fun s ↦ generalFoxHKernel P s * z ^ (-s) := by rfl

/-- Pointwise evaluation of `Complex.generalFoxHIntegrand`. -/
@[simp, grind =]
theorem generalFoxHIntegrand_apply (P : FoxHParams m n p q) (z s : ℂ) :
    generalFoxHIntegrand P z s = generalFoxHKernel P s * z ^ (-s) := by rfl

/-- Three-branch Mellin--Barnes contour integral representation of the general Fox $H$-function
along $\Gamma(c, \varphi_1, \varphi_2, \theta_1, \theta_2)$ normalized by $(2\pi i)^{-1}$. -/
def generalFoxHContour (P : FoxHParams m n p q) (z : ℂ) (c φ₁ φ₂ θ₁ θ₂ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    Complex.mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (generalFoxHIntegrand P z)

/-- Definitional unfolding of `Complex.generalFoxHContour`. -/
theorem generalFoxHContour_def (P : FoxHParams m n p q) (z : ℂ) (c φ₁ φ₂ θ₁ θ₂ : ℝ) :
    generalFoxHContour P z c φ₁ φ₂ θ₁ θ₂ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Complex.mellinBarnesContourIntegral c φ₁ φ₂ θ₁ θ₂ (generalFoxHIntegrand P z) := by rfl

/-- Vertical Mellin--Barnes contour integral representation of the general Fox $H$-function along
$\mathrm{Re}(s) = c$. -/
def generalFoxHVertical (P : FoxHParams m n p q) (z : ℂ) (c : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    Complex.mellinBarnesVertical c (generalFoxHIntegrand P z)

/-- Definitional unfolding of `Complex.generalFoxHVertical`. -/
theorem generalFoxHVertical_def (P : FoxHParams m n p q) (z : ℂ) (c : ℝ) :
    generalFoxHVertical P z c =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Complex.mellinBarnesVertical c (generalFoxHIntegrand P z) := by rfl

/-- Identification of `Complex.generalFoxHVertical` with `Complex.generalFoxHContour` at
angles `(-π / 2, π / 2)` and intermediate heights `(0, 0)`. -/
theorem generalFoxHVertical_eq_contour (P : FoxHParams m n p q) (z : ℂ) (c : ℝ) :
    generalFoxHVertical P z c =
      generalFoxHContour P z c 0 0 (-Real.pi / 2) (Real.pi / 2) := by
  rw [generalFoxHVertical_def, generalFoxHContour_def, Complex.mellinBarnesVertical_apply]

/-- Positively oriented left-opening Mellin--Barnes loop contour integral representation of the
general Fox $H$-function. -/
def generalFoxHLeftLoop (P : FoxHParams m n p q) (z : ℂ) (c φ₁ φ₂ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    Complex.mellinBarnesLeftLoop c φ₁ φ₂ (generalFoxHIntegrand P z)

/-- Definitional unfolding of `Complex.generalFoxHLeftLoop`. -/
theorem generalFoxHLeftLoop_def (P : FoxHParams m n p q) (z : ℂ) (c φ₁ φ₂ : ℝ) :
    generalFoxHLeftLoop P z c φ₁ φ₂ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Complex.mellinBarnesLeftLoop c φ₁ φ₂ (generalFoxHIntegrand P z) := by rfl

/-- Positively oriented right-opening Mellin--Barnes loop contour integral representation of the
general Fox $H$-function. -/
def generalFoxHRightLoop (P : FoxHParams m n p q) (z : ℂ) (c φ₁ φ₂ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    Complex.mellinBarnesRightLoop c φ₁ φ₂ (generalFoxHIntegrand P z)

/-- Definitional unfolding of `Complex.generalFoxHRightLoop`. -/
theorem generalFoxHRightLoop_def (P : FoxHParams m n p q) (z : ℂ) (c φ₁ φ₂ : ℝ) :
    generalFoxHRightLoop P z c φ₁ φ₂ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Complex.mellinBarnesRightLoop c φ₁ φ₂ (generalFoxHIntegrand P z) := by rfl

end Complex

namespace Real

/-- Real part of the vertical Mellin--Barnes Fox $H$-function at real argument `x : ℝ` along
abscissa `c : ℝ`. -/
def generalFoxHVertical {m n p q : ℕ} (P : Complex.FoxHParams m n p q) (x c : ℝ) : ℝ :=
  (Complex.generalFoxHVertical P (x : ℂ) c).re

/-- Definitional unfolding of `Real.generalFoxHVertical`. -/
theorem generalFoxHVertical_def {m n p q : ℕ} (P : Complex.FoxHParams m n p q) (x c : ℝ) :
    generalFoxHVertical P x c = (Complex.generalFoxHVertical P (x : ℂ) c).re := by rfl

end Real

namespace Complex

variable {m n p q : ℕ}

private lemma generalFoxHKernel_eq_mul_prod (P : FoxHParams m n p q) (s : ℂ) :
    generalFoxHKernel P s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
          Complex.Gamma (P.b j + (P.β j : ℂ) * s)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n),
          Complex.Gamma (1 - P.a i - (P.α i : ℂ) * s))) *
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
          (Complex.Gamma (1 - P.b j - (P.β j : ℂ) * s))⁻¹) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.1),
          (Complex.Gamma (P.a i + (P.α i : ℂ) * s))⁻¹)) := by
  rw [generalFoxHKernel_apply, div_eq_mul_inv, mul_inv,
    ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]

/-- Complex differentiability of `Complex.generalFoxHKernel P` at every point `s : ℂ` avoiding
all active left and right numerator poles. -/
theorem differentiableAt_generalFoxHKernel (P : FoxHParams m n p q) {s : ℂ}
    (hl : ¬ P.IsLeftPole s) (hr : ¬ P.IsRightPole s) :
    DifferentiableAt ℂ (generalFoxHKernel P) s := by
  have heq : generalFoxHKernel P = fun w ↦
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
          Complex.Gamma (P.b j + (P.β j : ℂ) * w)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.1 < n),
          Complex.Gamma (1 - P.a i - (P.α i : ℂ) * w))) *
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
          (Complex.Gamma (1 - P.b j - (P.β j : ℂ) * w))⁻¹) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ n ≤ i.1),
          (Complex.Gamma (P.a i + (P.α i : ℂ) * w))⁻¹)) :=
    funext (generalFoxHKernel_eq_mul_prod P)
  rw [heq]
  refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) (DifferentiableAt.mul ?_ ?_)
  · refine DifferentiableAt.fun_finsetProd fun j hj ↦ ?_
    refine (Complex.differentiableAt_Gamma _ fun k hk ↦ ?_).comp s
      (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _))
    apply hl; refine ⟨j, (Finset.mem_filter.mp hj).2, k, ?_⟩
    have hβ := P.β_coe_ne_zero j; rw [FoxHParams.leftPole_def]
    calc s = ((P.β j : ℂ))⁻¹ * ((P.b j + (P.β j : ℂ) * s) - P.b j) := by
          field_simp [hβ]; ring
      _ = -((P.β j : ℂ))⁻¹ * (P.b j + (k : ℂ)) := by rw [hk]; ring
  · refine DifferentiableAt.fun_finsetProd fun i hi ↦ ?_
    refine (Complex.differentiableAt_Gamma _ fun k hk ↦ ?_).comp s
      ((differentiableAt_const _ |>.sub (differentiableAt_const _)).sub
        (differentiableAt_id.const_mul _))
    apply hr; refine ⟨i, (Finset.mem_filter.mp hi).2, k, ?_⟩
    have hα := P.α_coe_ne_zero i; rw [FoxHParams.rightPole_def]
    calc s = ((P.α i : ℂ))⁻¹ * ((1 - P.a i) - (1 - P.a i - (P.α i : ℂ) * s)) := by
          field_simp [hα]; ring
      _ = ((P.α i : ℂ))⁻¹ * (1 - P.a i + (k : ℂ)) := by rw [hk]; ring
  · refine DifferentiableAt.fun_finsetProd fun j _ ↦ ?_
    exact (Complex.differentiable_one_div_Gamma _).comp s
      ((differentiableAt_const _ |>.sub (differentiableAt_const _)).sub
        (differentiableAt_id.const_mul _))
  · refine DifferentiableAt.fun_finsetProd fun i _ ↦ ?_
    exact (Complex.differentiable_one_div_Gamma _).comp s
      (differentiableAt_const _ |>.add (differentiableAt_id.const_mul _))

/-- Complex differentiability of `Complex.generalFoxHIntegrand P z` at every point `s : ℂ`
avoiding all active poles when `z ≠ 0`. -/
theorem differentiableAt_generalFoxHIntegrand (P : FoxHParams m n p q) {z s : ℂ} (hz : z ≠ 0)
    (hl : ¬ P.IsLeftPole s) (hr : ¬ P.IsRightPole s) :
    DifferentiableAt ℂ (generalFoxHIntegrand P z) s := by
  have heq : generalFoxHIntegrand P z = fun w ↦
      generalFoxHKernel P w * Complex.exp (Complex.log z * (-w)) := by
    ext w; rw [generalFoxHIntegrand_apply, Complex.cpow_def_of_ne_zero hz]
  rw [heq]
  exact (differentiableAt_generalFoxHKernel P hl hr).mul
    (((differentiableAt_id.neg).const_mul (Complex.log z)).cexp)

/-- Complex differentiability of `Complex.generalFoxHKernel P` at every point `s : ℂ` whose real
part lies in the separating strip. -/
theorem differentiableAt_generalFoxHKernel_of_inSeparatingStrip (P : FoxHParams m n p q) {s : ℂ}
    (hs : P.InSeparatingStrip s.re) : DifferentiableAt ℂ (generalFoxHKernel P) s := by
  refine differentiableAt_generalFoxHKernel P ?_ ?_
  · rintro ⟨j, hj, k, rfl⟩
    linarith [P.re_leftPole_le_neg_re_div j k, hs.1 j hj]
  · rintro ⟨i, hi, k, rfl⟩
    linarith [P.div_le_re_rightPole i k, hs.2 i hi]

/-- Complex differentiability of `Complex.generalFoxHIntegrand P z` at every point `s : ℂ` whose
real part lies in the separating strip when `z ≠ 0`. -/
theorem differentiableAt_generalFoxHIntegrand_of_inSeparatingStrip (P : FoxHParams m n p q)
    {z s : ℂ} (hz : z ≠ 0) (hs : P.InSeparatingStrip s.re) :
    DifferentiableAt ℂ (generalFoxHIntegrand P z) s := by
  refine differentiableAt_generalFoxHIntegrand P hz ?_ ?_
  · rintro ⟨j, hj, k, rfl⟩
    linarith [P.re_leftPole_le_neg_re_div j k, hs.1 j hj]
  · rintro ⟨i, hi, k, rfl⟩
    linarith [P.div_le_re_rightPole i k, hs.2 i hi]

/-! ### Stirling Asymptotic Bounds, Vertical Integrability, and Cauchy Strip Invariance -/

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

private lemma exists_log_norm_Gamma_both_affine_le (w₀ : ℂ) {μ c₁ c₂ : ℝ} (hμ : μ ≠ 0) :
    ∃ T₀ ≥ 1, ∃ A ≥ 0, ∃ C : ℝ, ∀ c ∈ Set.Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
      Complex.Gamma (w₀ + (μ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 ∧
      Real.log ‖Complex.Gamma (w₀ + (μ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        A * Real.log (1 + |t|) - (Real.pi / 2) * |μ| * |t| + C ∧
      Real.log ‖(Complex.Gamma (w₀ + (μ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        A * Real.log (1 + |t|) + (Real.pi / 2) * |μ| * |t| + C := by
  let T₀ : ℝ := max 1 ((|w₀.im| + 1) / |μ|)
  let S : ℝ := max |c₁| |c₂|
  let Rre : ℝ := |w₀.re| + |μ| * S
  let K : ℕ := ⌈1 + Rre⌉₊
  let Amax : ℝ := Rre + K + 1
  let B : ℝ := Rre + K + |w₀.im| + |μ| + 1
  let C : ℝ :=
    Amax * Real.log B + (Real.pi / 2) * |w₀.im| + Real.log (2 * Real.pi) / 2 + Amax + 2
  have hS_nn : 0 ≤ S := le_trans (abs_nonneg c₁) (le_max_left _ _)
  have hRre_nn : 0 ≤ Rre := by dsimp [Rre]; positivity
  have hK_le : (K : ℝ) ≤ Amax := by dsimp [Amax]; linarith
  have hAmax_nn : 0 ≤ Amax := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hB1 : 1 ≤ B := by
    dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) K, abs_nonneg w₀.im, abs_nonneg μ]
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) / 2 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
  refine ⟨T₀, le_max_left _ _, Amax, hAmax_nn, C, fun c hc t ht ↦ ?_⟩
  set z₀ : ℂ := w₀ + (μ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)
  set z' : ℂ := z₀ + (K : ℂ)
  have hμ_pos : 0 < |μ| := abs_pos.mpr hμ
  have hc_abs : |c| ≤ S := abs_le.mpr
    ⟨by linarith [hc.1, neg_abs_le c₁, le_max_left |c₁| |c₂|],
     by linarith [hc.2, le_abs_self c₂, le_max_right |c₁| |c₂|]⟩
  have hz0_re : |z₀.re| ≤ Rre := by
    have hre : z₀.re = w₀.re + μ * c := by simp [z₀]
    rw [hre]
    calc |w₀.re + μ * c| ≤ |w₀.re| + |μ| * |c| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ Rre := by dsimp [Rre]; gcongr
  have hz0_im_eq : z₀.im = w₀.im + μ * t := by simp [z₀]
  have him_ge : |μ| * |t| - |w₀.im| ≤ |z₀.im| := by
    rw [hz0_im_eq]
    have h1 := abs_add_le (w₀.im + μ * t) (-w₀.im)
    rw [add_neg_cancel_comm, abs_neg, abs_mul] at h1; linarith
  have him_le : |z₀.im| ≤ |w₀.im| + |μ| * |t| := by
    rw [hz0_im_eq]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
  have him_1 : 1 ≤ |z₀.im| := by
    have hm := (div_le_iff₀' hμ_pos).mp ((le_max_right _ _).trans ht)
    linarith
  have hz0_ne : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := fun m hm ↦ by
    have him := congrArg Complex.im hm
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at him
    rw [him, abs_zero] at him_1; linarith
  have hGz0_ne : Complex.Gamma z₀ ≠ 0 := Complex.Gamma_ne_zero hz0_ne
  have hz'_re_ge : 1 ≤ z'.re := by
    have hre : z'.re = z₀.re + K := by simp [z']
    linarith [Nat.le_ceil (1 + Rre), (abs_le.mp hz0_re).1]
  have hz'_re_le : z'.re ≤ Amax := by
    have hre : z'.re = z₀.re + K := by simp [z']
    dsimp [Amax]; linarith [(abs_le.mp hz0_re).2]
  have hshift : Complex.Gamma z' = (∏ j ∈ Finset.range K, (z₀ + (j : ℂ))) * Complex.Gamma z₀ := by
    refine gamma_add_nat_eq_prod_mul z₀ K fun j _ h0 ↦ ?_
    have him : (z₀ + (j : ℂ)).im = z₀.im := by simp
    rw [h0, Complex.zero_im] at him; rw [← him, abs_zero] at him_1; linarith
  have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.range K, ‖z₀ + (j : ℂ)‖ :=
    Finset.one_le_prod₀ fun j _ ↦ him_1.trans (by simpa using Complex.abs_im_le_norm (z₀ + j))
  have hG_le : ‖Complex.Gamma z₀‖ ≤ ‖Complex.Gamma z'‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) hprod_ge).trans_eq
      (by rw [hshift, norm_mul, Complex.norm_prod])
  have hGz0_pos : 0 < ‖Complex.Gamma z₀‖ := norm_pos_iff.mpr hGz0_ne
  have hGz'_pos : 0 < ‖Complex.Gamma z'‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one hz'_re_ge))
  have hz'_im : |z'.im| = |z₀.im| := by simp [z']
  have hnorm_j : ∀ j ≤ K, ‖z₀ + (j : ℂ)‖ ≤ B * (1 + |t|) := fun j hj ↦ by
    have hre_j : |(z₀ + (j : ℂ)).re| ≤ Rre + K := by
      have hre : (z₀ + (j : ℂ)).re = z₀.re + j := by simp
      have hj_le : (j : ℝ) ≤ K := by exact_mod_cast hj
      rw [hre]; exact (abs_add_le _ _).trans (by rw [Nat.abs_cast]; linarith)
    have him_j : |(z₀ + (j : ℂ)).im| ≤ |w₀.im| + |μ| * |t| := by simpa using him_le
    calc ‖z₀ + (j : ℂ)‖ ≤ |(z₀ + (j : ℂ)).re| + |(z₀ + (j : ℂ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (Rre + K + |w₀.im|) + |μ| * |t| := by linarith
      _ ≤ B * (1 + |t|) := by dsimp [B]; nlinarith [abs_nonneg t, abs_nonneg μ]
  have hz'_norm_le : ‖z'‖ ≤ B * (1 + |t|) := hnorm_j K le_rfl
  have hprod_le : ∏ j ∈ Finset.range K, ‖z₀ + (j : ℂ)‖ ≤ (B * (1 + |t|)) ^ K := by
    have hcard : (B * (1 + |t|)) ^ K = ∏ _j ∈ Finset.range K, (B * (1 + |t|)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hcard]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
      hnorm_j j (Finset.mem_range.mp hj).le
  have hlog1t_nn : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hlog_norm : (z'.re - 1 / 2) * Real.log ‖z'‖ ≤
      Amax * Real.log B + Amax * Real.log (1 + |t|) := by
    have hnorm1 : 1 ≤ ‖z'‖ := hz'_re_ge.trans (Complex.re_le_norm z')
    have hlog1 : Real.log ‖z'‖ ≤ Real.log (B * (1 + |t|)) :=
      Real.log_le_log (by linarith) hz'_norm_le
    calc (z'.re - 1 / 2) * Real.log ‖z'‖
        ≤ (z'.re - 1 / 2) * Real.log (B * (1 + |t|)) :=
          mul_le_mul_of_nonneg_left hlog1 (by linarith)
      _ ≤ Amax * Real.log (B * (1 + |t|)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by nlinarith [abs_nonneg t]))
      _ = Amax * Real.log B + Amax * Real.log (1 + |t|) := by
          rw [Real.log_mul (by linarith) (by positivity)]; ring
  have hinv_le : ‖(Complex.Gamma z₀)⁻¹‖ ≤ (B * (1 + |t|)) ^ K / ‖Complex.Gamma z'‖ := by
    rw [norm_inv, le_div_iff₀ hGz'_pos,
      show ‖Complex.Gamma z'‖ = (∏ j ∈ Finset.range K, ‖z₀ + (j : ℂ)‖) * ‖Complex.Gamma z₀‖ by
        rw [hshift, norm_mul, Complex.norm_prod]]
    calc (‖Complex.Gamma z₀‖)⁻¹ * ((∏ j ∈ Finset.range K, ‖z₀ + (j : ℂ)‖) * ‖Complex.Gamma z₀‖)
        = ∏ j ∈ Finset.range K, ‖z₀ + (j : ℂ)‖ := by field_simp [hGz0_pos.ne']
      _ ≤ (B * (1 + |t|)) ^ K := hprod_le
  have hlog_inv : Real.log ‖(Complex.Gamma z₀)⁻¹‖ ≤
      (K : ℝ) * Real.log B + (K : ℝ) * Real.log (1 + |t|) - Real.log ‖Complex.Gamma z'‖ := by
    have hinv_pos : 0 < ‖(Complex.Gamma z₀)⁻¹‖ := by rw [norm_inv]; exact inv_pos.mpr hGz0_pos
    have h1 := Real.log_le_log hinv_pos hinv_le
    rw [Real.log_div (pow_ne_zero _ (by positivity)) hGz'_pos.ne', Real.log_pow,
      Real.log_mul (by linarith) (by positivity)] at h1; linarith
  have hst_ub := log_norm_Gamma_le_of_one_le_re' hz'_re_ge
  have hst_lb := log_norm_Gamma_ge_of_one_le_re' hz'_re_ge
  rw [hz'_im] at hst_ub hst_lb
  have hpi_nn : 0 ≤ (Real.pi / 2) * |w₀.im| := by positivity
  refine ⟨hGz0_ne, ?_, ?_⟩
  · have hlog_le := Real.log_le_log hGz0_pos hG_le
    have hpi_im : (Real.pi / 2) * |μ| * |t| - (Real.pi / 2) * |w₀.im| ≤
        (Real.pi / 2) * |z₀.im| := by
      have := mul_le_mul_of_nonneg_left him_ge (by positivity : 0 ≤ Real.pi / 2); linarith
    dsimp only [C]; linarith
  · have hpi_im : (Real.pi / 2) * |z₀.im| ≤
        (Real.pi / 2) * |μ| * |t| + (Real.pi / 2) * |w₀.im| := by
      have := mul_le_mul_of_nonneg_left him_le (by positivity : 0 ≤ Real.pi / 2); linarith
    have hK_B : (K : ℝ) * Real.log B ≤ Amax * Real.log B :=
      mul_le_mul_of_nonneg_right hK_le hlogB_nn
    have hK_t : (K : ℝ) * Real.log (1 + |t|) ≤ Amax * Real.log (1 + |t|) :=
      mul_le_mul_of_nonneg_right hK_le hlog1t_nn
    dsimp only [C]; linarith

private lemma exists_prod_log_norm_Gamma_affine_le {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (μ : ι → ℝ) (hμ : ∀ x ∈ S, μ x ≠ 0) (c₁ c₂ : ℝ) :
    ∃ T₀ ≥ 1, ∃ A ≥ 0, ∃ C : ℝ, ∀ c ∈ Set.Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
      (∀ x ∈ S, Complex.Gamma (w x + (μ x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) ≠ 0) ∧
      Real.log ‖∏ x ∈ S, Complex.Gamma (w x + (μ x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        A * Real.log (1 + |t|) - (Real.pi / 2) * (∑ x ∈ S, |μ x|) * |t| + C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, 0, le_rfl, 0, fun _ _ _ _ ↦ by simp⟩
  | @insert x S hx ih =>
    obtain ⟨T₁, hT₁, A₁, hA₁, C₁, hb₁⟩ :=
      exists_log_norm_Gamma_both_affine_le (w x) (hμ x (Finset.mem_insert_self x S))
    obtain ⟨T₂, hT₂, A₂, hA₂, C₂, hb₂⟩ := ih fun y hy ↦ hμ y (Finset.mem_insert_of_mem hy)
    refine ⟨max T₁ T₂, le_max_of_le_left hT₁, A₁ + A₂, add_nonneg hA₁ hA₂, C₁ + C₂,
      fun c hc t ht ↦ ?_⟩
    obtain ⟨hGx, hlogx, _⟩ := hb₁ c hc t ((le_max_left _ _).trans ht)
    obtain ⟨hGS, hlogS⟩ := hb₂ c hc t ((le_max_right _ _).trans ht)
    refine ⟨fun y hy ↦ (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hGx) (hGS y), ?_⟩
    have hprod_ne : (∏ y ∈ S, Complex.Gamma
        (w y + (μ y : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hGS
    rw [Finset.prod_insert hx, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hGx) (norm_ne_zero_iff.mpr hprod_ne),
      Finset.sum_insert hx]
    linarith

private lemma exists_prod_log_norm_inv_Gamma_affine_le {ι : Type*} (S : Finset ι)
    (w : ι → ℂ) (μ : ι → ℝ) (hμ : ∀ x ∈ S, μ x ≠ 0) (c₁ c₂ : ℝ) :
    ∃ T₀ ≥ 1, ∃ A ≥ 0, ∃ C : ℝ, ∀ c ∈ Set.Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
      (∀ x ∈ S,
        (Complex.Gamma (w x + (μ x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹ ≠ 0) ∧
      Real.log ‖∏ x ∈ S,
          (Complex.Gamma (w x + (μ x : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        A * Real.log (1 + |t|) + (Real.pi / 2) * (∑ x ∈ S, |μ x|) * |t| + C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, 0, le_rfl, 0, fun _ _ _ _ ↦ by simp⟩
  | @insert x S hx ih =>
    obtain ⟨T₁, hT₁, A₁, hA₁, C₁, hb₁⟩ :=
      exists_log_norm_Gamma_both_affine_le (w x) (hμ x (Finset.mem_insert_self x S))
    obtain ⟨T₂, hT₂, A₂, hA₂, C₂, hb₂⟩ := ih fun y hy ↦ hμ y (Finset.mem_insert_of_mem hy)
    refine ⟨max T₁ T₂, le_max_of_le_left hT₁, A₁ + A₂, add_nonneg hA₁ hA₂, C₁ + C₂,
      fun c hc t ht ↦ ?_⟩
    obtain ⟨hGx, _, hlogx⟩ := hb₁ c hc t ((le_max_left _ _).trans ht)
    obtain ⟨hGS, hlogS⟩ := hb₂ c hc t ((le_max_right _ _).trans ht)
    refine ⟨fun y hy ↦ (Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ inv_ne_zero hGx) (hGS y), ?_⟩
    have hprod_ne : (∏ y ∈ S,
        (Complex.Gamma (w y + (μ y : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hGS
    rw [Finset.prod_insert hx, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (inv_ne_zero hGx)) (norm_ne_zero_iff.mpr hprod_ne),
      Finset.sum_insert hx]
    linarith

/-- Uniform vertical exponential decay of `Complex.generalFoxHKernel P` on any compact abscissa
interval `[c₁, c₂]` inside the separating strip: for every $\theta_0 < \frac{\pi}{2} a^*$ there
exists $M > 0$ such that
`‖generalFoxHKernel P (c + t * I)‖ ≤ M * Real.exp (-θ₀ * |t|)` for all $c \in [c_1, c_2]$ and
$t \in \mathbb{R}$. -/
theorem exists_norm_generalFoxHKernel_le_of_inSeparatingStrip (P : FoxHParams m n p q)
    {c₁ c₂ θ₀ : ℝ} (hc₁ : P.InSeparatingStrip c₁) (hc₂ : P.InSeparatingStrip c₂)
    (hθ : θ₀ < Real.pi * P.aParam / 2) :
    ∃ M > 0, ∀ c ∈ Set.Icc c₁ c₂, ∀ t : ℝ,
      ‖generalFoxHKernel P ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  by_cases hc₁₂ : c₁ ≤ c₂
  · let S₁ := Finset.univ.filter (fun j : Fin q ↦ j.1 < m)
    let S₂ := Finset.univ.filter (fun i : Fin p ↦ i.1 < n)
    let S₃ := Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1)
    let S₄ := Finset.univ.filter (fun i : Fin p ↦ n ≤ i.1)
    obtain ⟨T₁, hT₁, A₁, hA₁, C₁, hb₁⟩ := exists_prod_log_norm_Gamma_affine_le S₁
      P.b P.β (fun j _ ↦ (P.β_pos j).ne') c₁ c₂
    obtain ⟨T₂, hT₂, A₂, hA₂, C₂, hb₂⟩ := exists_prod_log_norm_Gamma_affine_le S₂
      (fun i ↦ 1 - P.a i) (fun i ↦ -P.α i) (fun i _ ↦ neg_ne_zero.mpr (P.α_pos i).ne') c₁ c₂
    obtain ⟨T₃, hT₃, A₃, hA₃, C₃, hb₃⟩ := exists_prod_log_norm_inv_Gamma_affine_le S₃
      (fun j ↦ 1 - P.b j) (fun j ↦ -P.β j) (fun j _ ↦ neg_ne_zero.mpr (P.β_pos j).ne') c₁ c₂
    obtain ⟨T₄, hT₄, A₄, hA₄, C₄, hb₄⟩ := exists_prod_log_norm_inv_Gamma_affine_le S₄
      P.a P.α (fun i _ ↦ (P.α_pos i).ne') c₁ c₂
    let T₀ : ℝ := max (max T₁ T₂) (max T₃ T₄)
    have hT₀_pos : 0 < T₀ :=
      lt_of_lt_of_le zero_lt_one (hT₁.trans (le_max_of_le_left (le_max_left _ _)))
    let D : ℝ := A₁ + A₂ + A₃ + A₄
    have hD : 0 ≤ D := add_nonneg (add_nonneg (add_nonneg hA₁ hA₂) hA₃) hA₄
    let η : ℝ := Real.pi * P.aParam / 2 - θ₀
    have hη : 0 < η := sub_pos.mpr hθ
    let Ctot : ℝ := C₁ + C₂ + C₃ + C₄ + η + (D + 1) * |Real.log (η / (D + 1))|
    have htail : ∀ c ∈ Set.Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
        ‖generalFoxHKernel P ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          Real.exp Ctot * Real.exp (-θ₀ * |t|) := by
      intro c hc t ht
      set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
      obtain ⟨hG₁, hlog₁⟩ := hb₁ c hc t (((le_max_left _ _).trans (le_max_left _ _)).trans ht)
      obtain ⟨hG₂, hlog₂⟩ := hb₂ c hc t (((le_max_right _ _).trans (le_max_left _ _)).trans ht)
      obtain ⟨hG₃, hlog₃⟩ := hb₃ c hc t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
      obtain ⟨hG₄, hlog₄⟩ := hb₄ c hc t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
      have hp₁ : (∏ j ∈ S₁, Complex.Gamma (P.b j + (P.β j : ℂ) * s)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hG₁
      have hp₂ : (∏ i ∈ S₂, Complex.Gamma (1 - P.a i - (P.α i : ℂ) * s)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
          simpa [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hG₂ i hi
      have hp₃ : (∏ j ∈ S₃, (Complex.Gamma (1 - P.b j - (P.β j : ℂ) * s))⁻¹) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
          simpa [Complex.ofReal_neg, neg_mul, sub_eq_add_neg] using hG₃ j hj
      have hp₄ : (∏ i ∈ S₄, (Complex.Gamma (P.a i + (P.α i : ℂ) * s))⁻¹) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hG₄
      have hnorm_eq : ‖generalFoxHKernel P s‖ =
          (‖∏ j ∈ S₁, Complex.Gamma (P.b j + (P.β j : ℂ) * s)‖ *
            ‖∏ i ∈ S₂, Complex.Gamma (1 - P.a i - (P.α i : ℂ) * s)‖) *
          (‖∏ j ∈ S₃, (Complex.Gamma (1 - P.b j - (P.β j : ℂ) * s))⁻¹‖ *
            ‖∏ i ∈ S₄, (Complex.Gamma (P.a i + (P.α i : ℂ) * s))⁻¹‖) := by
        rw [generalFoxHKernel_eq_mul_prod, norm_mul, norm_mul, norm_mul]
      have hnorm_pos : 0 < ‖generalFoxHKernel P s‖ := by
        rw [hnorm_eq]
        exact mul_pos (mul_pos (norm_pos_iff.mpr hp₁) (norm_pos_iff.mpr hp₂))
          (mul_pos (norm_pos_iff.mpr hp₃) (norm_pos_iff.mpr hp₄))
      have hlog_kern : Real.log ‖generalFoxHKernel P s‖ =
          Real.log ‖∏ j ∈ S₁, Complex.Gamma (P.b j + (P.β j : ℂ) * s)‖ +
          Real.log ‖∏ i ∈ S₂, Complex.Gamma (1 - P.a i - (P.α i : ℂ) * s)‖ +
          Real.log ‖∏ j ∈ S₃, (Complex.Gamma (1 - P.b j - (P.β j : ℂ) * s))⁻¹‖ +
          Real.log ‖∏ i ∈ S₄, (Complex.Gamma (P.a i + (P.α i : ℂ) * s))⁻¹‖ := by
        rw [hnorm_eq, Real.log_mul
            (mul_ne_zero (norm_ne_zero_iff.mpr hp₁) (norm_ne_zero_iff.mpr hp₂))
            (mul_ne_zero (norm_ne_zero_iff.mpr hp₃) (norm_ne_zero_iff.mpr hp₄)),
          Real.log_mul (norm_ne_zero_iff.mpr hp₁) (norm_ne_zero_iff.mpr hp₂),
          Real.log_mul (norm_ne_zero_iff.mpr hp₃) (norm_ne_zero_iff.mpr hp₄)]; ring
      simp only [Complex.ofReal_neg, neg_mul, abs_neg, ← sub_eq_add_neg] at hlog₂ hlog₃
      have hs₁ : ∑ j ∈ S₁, |P.β j| = ∑ j ∈ S₁, P.β j :=
        Finset.sum_congr rfl fun j _ ↦ abs_of_pos (P.β_pos j)
      have hs₂ : ∑ i ∈ S₂, |P.α i| = ∑ i ∈ S₂, P.α i :=
        Finset.sum_congr rfl fun i _ ↦ abs_of_pos (P.α_pos i)
      have hs₃ : ∑ j ∈ S₃, |P.β j| = ∑ j ∈ S₃, P.β j :=
        Finset.sum_congr rfl fun j _ ↦ abs_of_pos (P.β_pos j)
      have hs₄ : ∑ i ∈ S₄, |P.α i| = ∑ i ∈ S₄, P.α i :=
        Finset.sum_congr rfl fun i _ ↦ abs_of_pos (P.α_pos i)
      rw [hs₁] at hlog₁; rw [hs₂] at hlog₂; rw [hs₃] at hlog₃; rw [hs₄] at hlog₄
      have hD_log := mul_log_le_mul_self_add' hD hη (by linarith [abs_nonneg t] : 1 ≤ 1 + |t|)
      have ha_eq : P.aParam = (∑ j ∈ S₁, P.β j) + (∑ i ∈ S₂, P.α i) -
          (∑ j ∈ S₃, P.β j) - (∑ i ∈ S₄, P.α i) := P.aParam_def
      have hlog_tot : Real.log ‖generalFoxHKernel P s‖ ≤ Ctot - θ₀ * |t| := by
        rw [hlog_kern]; dsimp only [Ctot, η, D] at hD_log ⊢
        have hsum_eq : (Real.pi / 2 * ∑ j ∈ S₁, P.β j) * |t| +
            (Real.pi / 2 * ∑ i ∈ S₂, P.α i) * |t| -
            (Real.pi / 2 * ∑ j ∈ S₃, P.β j) * |t| -
            (Real.pi / 2 * ∑ i ∈ S₄, P.α i) * |t| = (Real.pi * P.aParam / 2) * |t| := by
          rw [ha_eq]; ring
        have hlin : (Real.pi * P.aParam / 2 - θ₀) * (1 + |t|) =
            (Real.pi * P.aParam / 2 - θ₀) + (Real.pi * P.aParam / 2) * |t| - θ₀ * |t| := by ring
        have hA_mul : (A₁ + A₂ + A₃ + A₄) * Real.log (1 + |t|) =
            A₁ * Real.log (1 + |t|) + A₂ * Real.log (1 + |t|) +
              A₃ * Real.log (1 + |t|) + A₄ * Real.log (1 + |t|) := by ring
        linarith [hlog₁, hlog₂, hlog₃, hlog₄, hD_log, hsum_eq, hlin, hA_mul]
      calc ‖generalFoxHKernel P s‖ = Real.exp (Real.log ‖generalFoxHKernel P s‖) :=
            (Real.exp_log hnorm_pos).symm
        _ ≤ Real.exp (Ctot - θ₀ * |t|) := Real.exp_le_exp.mpr hlog_tot
        _ = Real.exp Ctot * Real.exp (-θ₀ * |t|) := by rw [← Real.exp_add]; congr 1; ring
    have hcont : ContinuousOn
        (fun q : ℝ × ℝ ↦ generalFoxHKernel P ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I))
        (Set.Icc c₁ c₂ ×ˢ Set.Icc (-T₀) T₀) := by
      intro q hq
      have hdiff := differentiableAt_generalFoxHKernel_of_inSeparatingStrip P
        (s := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (by simpa using hc₁.mono_Icc hc₂ hq.1)
      exact (ContinuousAt.comp (g := generalFoxHKernel P)
        (f := fun r : ℝ × ℝ ↦ (r.1 : ℂ) + (r.2 : ℂ) * Complex.I)
        hdiff.continuousAt (by fun_prop : Continuous _).continuousAt).continuousWithinAt
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    let M : ℝ := max (Real.exp Ctot) (max M₂ 1 * Real.exp (|θ₀| * T₀))
    refine ⟨M, lt_max_of_lt_left (Real.exp_pos _), fun c hc t ↦ ?_⟩
    rcases le_or_gt T₀ |t| with ht | ht
    · exact (htail c hc t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hθt : 0 ≤ |θ₀| * T₀ + -θ₀ * |t| := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self θ₀) (abs_nonneg t),
          mul_le_mul_of_nonneg_left ht.le (abs_nonneg θ₀)]
      have hexp_le : 1 ≤ Real.exp (|θ₀| * T₀) * Real.exp (-θ₀ * |t|) := by
        rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr hθt
      calc ‖generalFoxHKernel P ((c : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ max M₂ 1 := (hM₂ (c, t) ⟨hc, abs_le.mp ht.le⟩).trans (le_max_left _ _)
        _ ≤ max M₂ 1 * (Real.exp (|θ₀| * T₀) * Real.exp (-θ₀ * |t|)) :=
            le_mul_of_one_le_right (by positivity) hexp_le
        _ = (max M₂ 1 * Real.exp (|θ₀| * T₀)) * Real.exp (-θ₀ * |t|) := by ring
        _ ≤ M * Real.exp (-θ₀ * |t|) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · exact ⟨1, one_pos, fun c hc ↦ (hc₁₂ (hc.1.trans hc.2)).elim⟩

/-- Vertical Mellin--Barnes integrability of `Complex.generalFoxHIntegrand P z` along `Re(s) = c`
whenever `0 < P.aParam`, `c` lies in the separating strip, `z ≠ 0`, and
`|z.arg| < π * P.aParam / 2`. -/
theorem mellinBarnesIntegrable_generalFoxHVertical_of_aParam_pos (P : FoxHParams m n p q)
    {c : ℝ} {z : ℂ} (ha : 0 < P.aParam) (hc : P.InSeparatingStrip c) (hz : z ≠ 0)
    (harg : |z.arg| < Real.pi * P.aParam / 2) :
    Complex.mellinBarnesIntegrable c 0 0 (-Real.pi / 2) (Real.pi / 2)
      (generalFoxHIntegrand P z) := by
  rw [Complex.mellinBarnesIntegrable_vertical_iff]
  have hpa : 0 < Real.pi * P.aParam / 2 := div_pos (mul_pos Real.pi_pos ha) two_pos
  let θ₀ : ℝ := (|z.arg| + Real.pi * P.aParam / 2) / 2
  have hθ₀ : θ₀ < Real.pi * P.aParam / 2 := by dsimp [θ₀]; linarith
  have hη : 0 < θ₀ - |z.arg| := by dsimp [θ₀]; linarith [hpa]
  obtain ⟨M, _, hbd⟩ := exists_norm_generalFoxHKernel_le_of_inSeparatingStrip P hc hc hθ₀
  have hcont : Continuous (fun t : ℝ ↦ generalFoxHIntegrand P z ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦ by
      have hdiff := differentiableAt_generalFoxHIntegrand_of_inSeparatingStrip P hz
        (s := (c : ℂ) + (t : ℂ) * Complex.I) (by simpa using hc)
      exact ContinuousAt.comp (g := generalFoxHIntegrand P z)
        (f := fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * Complex.I)
        hdiff.continuousAt (by fun_prop : Continuous _).continuousAt
  refine ((integrable_exp_neg_mul_abs_foxH hη).const_mul (M * ‖z‖ ^ (-c))).mono'
    hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [generalFoxHIntegrand_apply, norm_mul, Complex.norm_cpow_of_ne_zero hz]
  have hre : (-((c : ℂ) + (t : ℂ) * Complex.I)).re = -c := by simp
  have him : (-((c : ℂ) + (t : ℂ) * Complex.I)).im = -t := by simp
  rw [hre, him, div_eq_mul_inv, ← Real.exp_neg, mul_neg, neg_neg]
  have hpow_le : Real.exp (z.arg * t) ≤ Real.exp (|z.arg| * |t|) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul z.arg t))
  calc ‖generalFoxHKernel P ((c : ℂ) + (t : ℂ) * Complex.I)‖ *
        (‖z‖ ^ (-c) * Real.exp (z.arg * t))
      ≤ (M * Real.exp (-θ₀ * |t|)) * (‖z‖ ^ (-c) * Real.exp (|z.arg| * |t|)) :=
        mul_le_mul (hbd c ⟨le_rfl, le_rfl⟩ t)
          (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (norm_nonneg z) _))
          (by positivity) (by positivity)
    _ = M * ‖z‖ ^ (-c) * (Real.exp (-θ₀ * |t|) * Real.exp (|z.arg| * |t|)) := by ring
    _ = M * ‖z‖ ^ (-c) * Real.exp (-(θ₀ - |z.arg|) * |t|) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Cauchy strip invariance of `Complex.generalFoxHVertical P z c` across all abscissas `c₁, c₂`
in the separating strip whenever `0 < P.aParam`, `z ≠ 0`, and `|z.arg| < π * P.aParam / 2`. -/
theorem generalFoxHVertical_eq_of_inSeparatingStrip (P : FoxHParams m n p q) {c₁ c₂ : ℝ} {z : ℂ}
    (ha : 0 < P.aParam) (hc₁ : P.InSeparatingStrip c₁) (hc₂ : P.InSeparatingStrip c₂)
    (hz : z ≠ 0) (harg : |z.arg| < Real.pi * P.aParam / 2) :
    generalFoxHVertical P z c₁ = generalFoxHVertical P z c₂ := by
  rw [generalFoxHVertical_def, generalFoxHVertical_def]
  congr 1
  let cmin : ℝ := min c₁ c₂
  let cmax : ℝ := max c₁ c₂
  have hcmin : P.InSeparatingStrip cmin :=
    ⟨fun j hj ↦ lt_min (hc₁.1 j hj) (hc₂.1 j hj),
     fun i hi ↦ (min_le_left _ _).trans_lt (hc₁.2 i hi)⟩
  have hcmax : P.InSeparatingStrip cmax :=
    ⟨fun j hj ↦ (hc₁.1 j hj).trans_le (le_max_left _ _),
     fun i hi ↦ max_lt (hc₁.2 i hi) (hc₂.2 i hi)⟩
  let L : Finset ℝ := (Finset.univ.filter (fun j : Fin q ↦ j.1 < m)).image
    (fun j ↦ -(P.b j).re / P.β j)
  let R : Finset ℝ := (Finset.univ.filter (fun i : Fin p ↦ i.1 < n)).image
    (fun i ↦ (1 - (P.a i).re) / P.α i)
  let a : ℝ := if hL : L.Nonempty then (L.max' hL + cmin) / 2 else cmin - 1
  let b : ℝ := if hR : R.Nonempty then (cmax + R.min' hR) / 2 else cmax + 1
  have ha_lt : a < cmin := by
    dsimp only [a]; split_ifs with hL
    · rcases Finset.mem_image.mp (L.max'_mem hL) with ⟨j, hj, hj_eq⟩
      linarith [hj_eq ▸ hcmin.1 j (Finset.mem_filter.mp hj).2]
    · linarith
  have hlt_b : cmax < b := by
    dsimp only [b]; split_ifs with hR
    · rcases Finset.mem_image.mp (R.min'_mem hR) with ⟨i, hi, hi_eq⟩
      linarith [hi_eq ▸ hcmax.2 i (Finset.mem_filter.mp hi).2]
    · linarith
  have hstrip_Ioo : ∀ x : ℝ, a < x → x < b → P.InSeparatingStrip x := fun x hax hxb ↦ by
    refine ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · have hmem : -(P.b j).re / P.β j ∈ L :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      have hL : L.Nonempty := ⟨_, hmem⟩
      have ha_eq : a = (L.max' hL + cmin) / 2 := by dsimp only [a]; split_ifs; rfl
      linarith [L.le_max' _ hmem, hcmin.1 j hj, ha_eq ▸ hax]
    · have hmem : (1 - (P.a i).re) / P.α i ∈ R :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      have hR : R.Nonempty := ⟨_, hmem⟩
      have hb_eq : b = (cmax + R.min' hR) / 2 := by dsimp only [b]; split_ifs; rfl
      linarith [R.min'_le _ hmem, hcmax.2 i hi, hb_eq ▸ hxb]
  have hc₁_mem : c₁ ∈ Set.Ioo a b :=
    ⟨ha_lt.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hlt_b⟩
  have hc₂_mem : c₂ ∈ Set.Ioo a b :=
    ⟨ha_lt.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hlt_b⟩
  have hdiff : DifferentiableOn ℂ (generalFoxHIntegrand P z) {s : ℂ | a < s.re ∧ s.re < b} :=
    fun s hs ↦ (differentiableAt_generalFoxHIntegrand_of_inSeparatingStrip P hz
      (hstrip_Ioo s.re hs.1 hs.2)).differentiableWithinAt
  have hint₁ := (Complex.mellinBarnesIntegrable_vertical_iff c₁ _).mp
    (mellinBarnesIntegrable_generalFoxHVertical_of_aParam_pos P ha hc₁ hz harg)
  have hint₂ := (Complex.mellinBarnesIntegrable_vertical_iff c₂ _).mp
    (mellinBarnesIntegrable_generalFoxHVertical_of_aParam_pos P ha hc₂ hz harg)
  let θ₀ : ℝ := (|z.arg| + Real.pi * P.aParam / 2) / 2
  have hθ₀ : θ₀ < Real.pi * P.aParam / 2 := by dsimp [θ₀]; linarith
  have hη : 0 < θ₀ - |z.arg| := by dsimp [θ₀]; linarith
  obtain ⟨M, _, hbd⟩ := exists_norm_generalFoxHKernel_le_of_inSeparatingStrip P hcmin hcmax hθ₀
  let Cpow : ℝ := max (‖z‖ ^ (-cmin)) (‖z‖ ^ (-cmax))
  let g : ℝ → ℝ := fun y ↦ M * Cpow * Real.exp (-(θ₀ - |z.arg|) * |y|)
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hlim : Tendsto (fun y : ℝ ↦ M * Cpow * Real.exp (-(θ₀ - |z.arg|) * y))
        atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul (M * Cpow)
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    dsimp only [g]; rw [abs_of_nonneg hy]
  have hg_bot : Tendsto g atBot (𝓝 0) := by
    have hcomp : g = fun y : ℝ ↦ g (-y) := by ext y; dsimp only [g]; rw [abs_neg]
    rw [hcomp]; exact hg_top.comp tendsto_neg_atBot_atTop
  have hnorm_le : ∀ y : ℝ, ∀ x ∈ uIcc c₁ c₂,
      ‖generalFoxHIntegrand P z ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ g y := fun y x hx ↦ by
    have hx_mem : x ∈ Set.Icc cmin cmax := hx
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hrpow : ‖z‖ ^ (-x) ≤ Cpow := by
      rcases le_or_gt 1 ‖z‖ with hz1 | hz1
      · exact (Real.rpow_le_rpow_of_exponent_le hz1 (neg_le_neg hx_mem.1)).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hzn hz1.le (neg_le_neg hx_mem.2)).trans
          (le_max_right _ _)
    rw [generalFoxHIntegrand_apply, norm_mul, Complex.norm_cpow_of_ne_zero hz]
    have hre : (-((x : ℂ) + (y : ℂ) * Complex.I)).re = -x := by simp
    have him : (-((x : ℂ) + (y : ℂ) * Complex.I)).im = -y := by simp
    rw [hre, him, div_eq_mul_inv, ← Real.exp_neg, mul_neg, neg_neg]
    have hpow_le : Real.exp (z.arg * y) ≤ Real.exp (|z.arg| * |y|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul z.arg y))
    dsimp only [g]
    calc ‖generalFoxHKernel P ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
          (‖z‖ ^ (-x) * Real.exp (z.arg * y))
        ≤ (M * Real.exp (-θ₀ * |y|)) * (Cpow * Real.exp (|z.arg| * |y|)) :=
          mul_le_mul (hbd x hx_mem y)
            (mul_le_mul hrpow hpow_le (Real.exp_pos _).le (by positivity))
            (by positivity) (by positivity)
      _ = M * Cpow * (Real.exp (-θ₀ * |y|) * Real.exp (|z.arg| * |y|)) := by ring
      _ = M * Cpow * Real.exp (-(θ₀ - |z.arg|) * |y|) := by
          rw [← Real.exp_add]; congr 2; ring
  exact Complex.mellinBarnesVertical_eq_of_differentiableOn_strip_of_bound hc₁_mem hc₂_mem hdiff
    hint₁ hint₂ (.of_forall hnorm_le) (.of_forall hnorm_le) hg_bot hg_top

/-! ### 3. Elementary Transformation Laws and Single-Channel Reduction -/

/-- Dual kernel reflection identity `generalFoxHKernel P.dual s = generalFoxHKernel P (-s)`. -/
theorem generalFoxHKernel_dual (P : FoxHParams m n p q) (s : ℂ) :
    generalFoxHKernel P.dual s = generalFoxHKernel P (-s) := by
  simp only [generalFoxHKernel_apply, FoxHParams.dual_a, FoxHParams.dual_α, FoxHParams.dual_b,
    FoxHParams.dual_β]
  simp_rw [show ∀ i : Fin p, 1 - P.a i + (P.α i : ℂ) * s = 1 - P.a i - (P.α i : ℂ) * (-s) from
      fun _ ↦ by ring,
    show ∀ j : Fin q, 1 - (1 - P.b j) - (P.β j : ℂ) * s = P.b j + (P.β j : ℂ) * (-s) from
      fun _ ↦ by ring,
    show ∀ i : Fin p, 1 - (1 - P.a i) - (P.α i : ℂ) * s = P.a i + (P.α i : ℂ) * (-s) from
      fun _ ↦ by ring,
    show ∀ j : Fin q, 1 - P.b j + (P.β j : ℂ) * s = 1 - P.b j - (P.β j : ℂ) * (-s) from
      fun _ ↦ by ring]
  rw [mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.1 < m),
      Complex.Gamma (P.b j + (P.β j : ℂ) * (-s))),
    mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.1),
      Complex.Gamma (1 - P.b j - (P.β j : ℂ) * (-s)))]

/-- Reciprocal argument transformation $H(z^{-1}) = H^*(z)$ along reflected vertical abscissa
`c ↦ -c` for $z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem generalFoxHVertical_inv (P : FoxHParams m n p q) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (c : ℝ) : generalFoxHVertical P.dual z⁻¹ (-c) = generalFoxHVertical P z c := by
  rw [generalFoxHVertical_def, generalFoxHVertical_def]
  congr 1
  have heq : generalFoxHIntegrand P.dual z⁻¹ = fun s ↦ generalFoxHIntegrand P z (-s) := by
    ext s
    rw [generalFoxHIntegrand_apply, generalFoxHIntegrand_apply, generalFoxHKernel_dual,
      Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.mp hz).1, ← Complex.cpow_neg]
  rw [heq, Complex.mellinBarnesVertical_comp_neg, neg_neg]

/-- Complex shift kernel identity
`generalFoxHKernel (P.shift σ) s = generalFoxHKernel P (s + σ)`. -/
theorem generalFoxHKernel_shift (P : FoxHParams m n p q) (σ s : ℂ) :
    generalFoxHKernel (P.shift σ) s = generalFoxHKernel P (s + σ) := by
  simp only [generalFoxHKernel_apply, FoxHParams.shift_a, FoxHParams.shift_α, FoxHParams.shift_b,
    FoxHParams.shift_β]
  simp_rw [show ∀ j : Fin q,
      P.b j + σ * (P.β j : ℂ) + (P.β j : ℂ) * s = P.b j + (P.β j : ℂ) * (s + σ) from
      fun _ ↦ by ring,
    show ∀ i : Fin p,
      1 - (P.a i + σ * (P.α i : ℂ)) - (P.α i : ℂ) * s = 1 - P.a i - (P.α i : ℂ) * (s + σ) from
      fun _ ↦ by ring,
    show ∀ j : Fin q,
      1 - (P.b j + σ * (P.β j : ℂ)) - (P.β j : ℂ) * s = 1 - P.b j - (P.β j : ℂ) * (s + σ) from
      fun _ ↦ by ring,
    show ∀ i : Fin p,
      P.a i + σ * (P.α i : ℂ) + (P.α i : ℂ) * s = P.a i + (P.α i : ℂ) * (s + σ) from
      fun _ ↦ by ring]

/-- Power-absorption transformation $z^\sigma H(z)$ for vertical Mellin--Barnes contours when
`z ≠ 0` and the vertical integrand along `Re(s) = c` is integrable. -/
theorem generalFoxHVertical_shift (P : FoxHParams m n p q) (σ : ℂ) {z : ℂ} (hz : z ≠ 0) {c : ℝ}
    (hint : Integrable (fun t : ℝ ↦ generalFoxHIntegrand P z ((c : ℂ) + (t : ℂ) * Complex.I))) :
    z ^ σ * generalFoxHVertical P z c = generalFoxHVertical (P.shift σ) z (c - σ.re) := by
  rw [generalFoxHVertical_def, generalFoxHVertical_def]
  have heq : generalFoxHIntegrand (P.shift σ) z =
      fun s ↦ z ^ σ * generalFoxHIntegrand P z (s + σ) := by
    ext s
    rw [generalFoxHIntegrand_apply, generalFoxHIntegrand_apply, generalFoxHKernel_shift]
    calc generalFoxHKernel P (s + σ) * z ^ (-s)
        = generalFoxHKernel P (s + σ) * z ^ (σ + (-(s + σ))) := by congr 2; ring
      _ = generalFoxHKernel P (s + σ) * (z ^ σ * z ^ (-(s + σ))) := by
          rw [Complex.cpow_add _ _ hz]
      _ = z ^ σ * (generalFoxHKernel P (s + σ) * z ^ (-(s + σ))) := by ring
  have hint' : Integrable (fun t : ℝ ↦
      generalFoxHIntegrand P z (((c - σ.re + σ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    simpa [sub_add_cancel] using hint
  calc z ^ σ * ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Complex.mellinBarnesVertical c (generalFoxHIntegrand P z))
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (z ^ σ • Complex.mellinBarnesVertical (c - σ.re)
            (fun s ↦ generalFoxHIntegrand P z (s + σ))) := by
        rw [Complex.mellinBarnesVertical_comp_add hint', sub_add_cancel, smul_eq_mul]; ring
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Complex.mellinBarnesVertical (c - σ.re) (generalFoxHIntegrand (P.shift σ) z) := by
        rw [← Complex.mellinBarnesVertical_smul]; simp_rw [smul_eq_mul]; rw [← heq]

/-- Power-absorption transformation $z^\sigma H(z)$ in the convergent regime `0 < P.aParam`. -/
theorem generalFoxHVertical_shift_of_aParam_pos (P : FoxHParams m n p q) (σ : ℂ) {z : ℂ}
    {c : ℝ} (ha : 0 < P.aParam) (hc : P.InSeparatingStrip c) (hz : z ≠ 0)
    (harg : |z.arg| < Real.pi * P.aParam / 2) :
    z ^ σ * generalFoxHVertical P z c = generalFoxHVertical (P.shift σ) z (c - σ.re) :=
  generalFoxHVertical_shift P σ hz
    ((Complex.mellinBarnesIntegrable_vertical_iff c _).mp
      (mellinBarnesIntegrable_generalFoxHVertical_of_aParam_pos P ha hc hz harg))

/-- Scaling kernel identity `generalFoxHKernel (P.scale hk) s = generalFoxHKernel P (k * s)`. -/
theorem generalFoxHKernel_scale (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) (s : ℂ) :
    generalFoxHKernel (P.scale hk) s = generalFoxHKernel P ((k : ℂ) * s) := by
  simp only [generalFoxHKernel_apply, FoxHParams.scale_a, FoxHParams.scale_α, FoxHParams.scale_b,
    FoxHParams.scale_β]
  simp_rw [show ∀ j : Fin q,
      P.b j + ((k * P.β j : ℝ) : ℂ) * s = P.b j + (P.β j : ℂ) * ((k : ℂ) * s) from
      fun _ ↦ by push_cast; ring,
    show ∀ i : Fin p,
      1 - P.a i - ((k * P.α i : ℝ) : ℂ) * s = 1 - P.a i - (P.α i : ℂ) * ((k : ℂ) * s) from
      fun _ ↦ by push_cast; ring,
    show ∀ j : Fin q,
      1 - P.b j - ((k * P.β j : ℝ) : ℂ) * s = 1 - P.b j - (P.β j : ℂ) * ((k : ℂ) * s) from
      fun _ ↦ by push_cast; ring,
    show ∀ i : Fin p,
      P.a i + ((k * P.α i : ℝ) : ℂ) * s = P.a i + (P.α i : ℂ) * ((k : ℂ) * s) from
      fun _ ↦ by push_cast; ring]

/-- Positive exponent-scaling identity
`k⁻¹ * H(z) = H_scale(z ^ k)` on vertical Mellin--Barnes contours for `k > 0` under the
principal-branch guard `k * |z.arg| < π`. -/
theorem generalFoxHVertical_scale (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k) (z : ℂ)
    (harg : k * |z.arg| < Real.pi) (c : ℝ) :
    (k : ℂ)⁻¹ * generalFoxHVertical P z c =
      generalFoxHVertical (P.scale hk) (z ^ (k : ℂ)) (c / k) := by
  rw [generalFoxHVertical_def, generalFoxHVertical_def]
  have him : (Complex.log z * (k : ℂ)).im = k * z.arg := by
    simp [Complex.log_im, mul_comm]
  have h1 : -Real.pi < (Complex.log z * (k : ℂ)).im := by
    rw [him]; linarith [neg_abs_le z.arg, mul_le_mul_of_nonneg_left (neg_abs_le z.arg) hk.le]
  have h2 : (Complex.log z * (k : ℂ)).im ≤ Real.pi := by
    rw [him]; linarith [le_abs_self z.arg, mul_le_mul_of_nonneg_left (le_abs_self z.arg) hk.le]
  have heq : generalFoxHIntegrand (P.scale hk) (z ^ (k : ℂ)) =
      fun s ↦ generalFoxHIntegrand P z ((k : ℂ) * s) := by
    ext s
    rw [generalFoxHIntegrand_apply, generalFoxHIntegrand_apply, generalFoxHKernel_scale,
      ← Complex.cpow_mul (-s) h1 h2]
    congr 2; ring
  have hsc := Complex.smul_mellinBarnesVertical_comp_mul hk (c / k) (generalFoxHIntegrand P z)
  rw [smul_eq_mul, mul_div_cancel₀ c hk.ne'] at hsc
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [heq, ← hsc]; field_simp [hk_ne]

/-- Positive real exponent-scaling specialization of `Complex.generalFoxHVertical_scale`. -/
theorem generalFoxHVertical_scale_ofReal (P : FoxHParams m n p q) {k : ℝ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) (c : ℝ) :
    (k : ℂ)⁻¹ * generalFoxHVertical P (x : ℂ) c =
      generalFoxHVertical (P.scale hk) ((x ^ k : ℝ) : ℂ) (c / k) := by
  have harg : k * |(x : ℂ).arg| < Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero, mul_zero]; exact Real.pi_pos
  rw [generalFoxHVertical_scale P hk (x : ℂ) harg c, Complex.ofReal_cpow hx.le]

/-- Kernel identification between `FoxHParams.of1110` and `Complex.foxHKernel`. -/
theorem generalFoxHKernel_of1110 (a₁ A₁ b₁ B₁ : ℝ) (hA₁ : 0 < A₁) (hB₁ : 0 < B₁) (s : ℂ) :
    generalFoxHKernel (FoxHParams.of1110 a₁ A₁ b₁ B₁ hA₁ hB₁) s =
      Complex.foxHKernel a₁ A₁ b₁ B₁ s := by
  rw [generalFoxHKernel_apply, Complex.foxHKernel_apply]
  have hf1 : Finset.univ.filter (fun j : Fin 1 ↦ j.1 < 1) = Finset.univ := by ext j; simp
  have hf2 : Finset.univ.filter (fun i : Fin 1 ↦ i.1 < 0) = ∅ := by ext i; simp
  have hf3 : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ j.1) = ∅ := by ext j; simp
  have hf4 : Finset.univ.filter (fun i : Fin 1 ↦ 0 ≤ i.1) = Finset.univ := by ext i; simp
  rw [hf1, hf2, hf3, hf4]; simp

/-- Exact identification of `Complex.generalFoxHVertical` at `FoxHParams.of1110` with
`Complex.foxH1110` for `0 < A₁ < B₁`, `c > -b₁ / B₁`, `z ∈ Complex.slitPlane`, and
`|z.arg| < π * (B₁ - A₁) / 2`. -/
theorem generalFoxHVertical_of1110_eq_foxH1110 {a₁ A₁ b₁ B₁ c : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁)
    (hc : -b₁ / B₁ < c) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (harg : |z.arg| < Real.pi * (B₁ - A₁) / 2) :
    generalFoxHVertical (FoxHParams.of1110 a₁ A₁ b₁ B₁ hA₁ (hA₁.trans hAB)) z c =
      Complex.foxH1110 a₁ A₁ b₁ B₁ z := by
  let P := FoxHParams.of1110 a₁ A₁ b₁ B₁ hA₁ (hA₁.trans hAB)
  have ha : 0 < P.aParam := by rw [FoxHParams.of1110_aParam]; exact sub_pos.mpr hAB
  have hc_strip : P.InSeparatingStrip c :=
    (FoxHParams.inSeparatingStrip_of1110_iff _ _ _ _ _ _ c).mpr hc
  have hc₀ : -b₁ / B₁ < 1 - b₁ / B₁ := by rw [neg_div]; linarith [zero_lt_one (α := ℝ)]
  have hc₀_strip : P.InSeparatingStrip (1 - b₁ / B₁) :=
    (FoxHParams.inSeparatingStrip_of1110_iff _ _ _ _ _ _ _).mpr hc₀
  have harg' : |z.arg| < Real.pi * P.aParam / 2 := by rwa [FoxHParams.of1110_aParam]
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [generalFoxHVertical_eq_of_inSeparatingStrip P ha hc_strip hc₀_strip hz0 harg',
    generalFoxHVertical_def]
  have hint := (Complex.mellinBarnesIntegrable_vertical_iff (1 - b₁ / B₁) _).mp
    (mellinBarnesIntegrable_generalFoxHVertical_of_aParam_pos P ha hc₀_strip hz0 harg')
  have hmb : generalFoxHIntegrand P z = fun s ↦ z ^ (-s) • Complex.foxHKernel a₁ A₁ b₁ B₁ s := by
    ext s; rw [generalFoxHIntegrand_apply, generalFoxHKernel_of1110, smul_eq_mul, mul_comm]
  have hint_exp : Integrable (fun t : ℝ ↦
      Complex.exp (-(((1 - b₁ / B₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
        Complex.foxHKernel a₁ A₁ b₁ B₁ (((1 - b₁ / B₁ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    refine hint.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [generalFoxHIntegrand_apply, generalFoxHKernel_of1110,
      Complex.cpow_def_of_ne_zero hz0, mul_comm (Complex.log z), smul_eq_mul, mul_comm]
  rw [hmb, ← smul_eq_mul,
    Complex.div_two_pi_I_mellinBarnesVertical_eq_holomorphicMellinInv hz0 hint_exp,
    Complex.foxH1110_of_valid hA₁ hAB]

end Complex

namespace Real

/-- Exact identification of `Real.generalFoxHVertical` at `Complex.FoxHParams.of1110` with
`Real.foxH1110` for `0 < A₁ < B₁`, `c > -b₁ / B₁`, and `0 < x`. -/
theorem generalFoxHVertical_of1110_eq_foxH1110 {a₁ A₁ b₁ B₁ c x : ℝ} (hA₁ : 0 < A₁) (hAB : A₁ < B₁)
    (hc : -b₁ / B₁ < c) (hx : 0 < x) :
    Real.generalFoxHVertical
        (Complex.FoxHParams.of1110 a₁ A₁ b₁ B₁ hA₁ (hA₁.trans hAB)) x c =
      Real.foxH1110 a₁ A₁ b₁ B₁ x := by
  have hz : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have harg : |(x : ℂ).arg| < Real.pi * (B₁ - A₁) / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hAB)) two_pos
  rw [generalFoxHVertical_def,
    Complex.generalFoxHVertical_of1110_eq_foxH1110 hA₁ hAB hc hz harg,
    ← Complex.ofReal_foxH1110 hA₁ hAB hx, Complex.ofReal_re]

end Real
