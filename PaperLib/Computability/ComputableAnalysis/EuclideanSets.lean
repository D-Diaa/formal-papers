module

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.ComputableAnalysis.OracleReal
public import PaperLib.Computability.ComputableAnalysis.RepresentedSpace

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.RE

/-!
# Computable Euclidean Sets, Rational Balls and Boxes, and Real Vector Functions

This module develops foundational computable analysis in finite-dimensional Euclidean spaces
$\mathbb{R}^d$ (`Fin d → ℝ`, equipped with Mathlib's product $\ell_\infty$ sup-norm metric):

- Rational vector inclusion `ratCastVec`, sup-norm rational open and closed balls `ratOpenBall`
  and `ratClosedBall`, rational open and closed boxes `ratOpenBox` and `ratClosedBox`, and an
  effective finite open-ball grid cover `dyadicBoxGrid` of any rational closed box.
- The Cauchy representation `cauchyRepEuclidean` of $\mathbb{R}^d$ for all dimensions
  $d \in \mathbb{N}$ (including $d = 0$), its coordinatewise and sup-norm characterizations,
  computable real vector functions `IsComputableEuclideanFun` (with continuity on the domain),
  nested fast-converging rational-ball names `IsFastConvergingName`, and polynomial-time oracle
  computability `IsPolyTimeComputableEuclideanFun` in the sense of Ko (1991).
- Computably enumerable closed sets `IsCEClosed`, co-computably enumerable closed sets
  `IsCoCEClosed`, computable closed sets `IsComputableClosed`, computable compact sets
  `IsComputableCompact`, and plottable closed sets `IsPlottable` (Weihrauch; Brattka–Presser),
  together with compactness, union closure, computability and plottability of rational closed
  boxes, the implication from computable closedness to plottability, and positive and negative
  witnesses.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Computability.ratCastVec`, `Computability.ratOpenBall`, `Computability.ratClosedBall`,
  `Computability.ratOpenBox`, `Computability.ratClosedBox`, `Computability.dyadicBoxGrid`,
  `Computability.exists_finset_ratOpenBall_cover_ratClosedBox`.
- `Computability.cauchyRepVecApprox`, `Computability.IsRapidCauchyRatVec`,
  `Computability.cauchyRepEuclidean`, `Computability.isComputablePoint_cauchyRepEuclidean_iff`,
  `Computability.IsComputableEuclideanFun`, `Computability.IsComputableEuclideanFun.continuousOn`,
  `Computability.IsFastConvergingName`, `Computability.ratBallToNatList`,
  `Computability.encodeRatBall`, `Computability.encodeRatBallList`, `Computability.runOracleStep`,
  `Computability.IsPolyTimeComputableEuclideanFun`,
  `Computability.IsPolyTimeComputableEuclideanFun.continuousOn`.
- `Computability.IsCEClosed`, `Computability.IsCoCEClosed`, `Computability.IsComputableClosed`,
  `Computability.IsComputableCompact`, `Computability.IsPlottable`,
  `Computability.IsComputableCompact.isCompact`, `Computability.isComputableClosed_ratClosedBox`,
  `Computability.isComputableCompact_ratClosedBox`,
  `Computability.IsComputableClosed.isPlottable`, `Computability.isPlottable_ratClosedBox`,
  `Computability.isComputablePoint_of_isCEClosed_singleton`,
  `Computability.exists_not_isCEClosed_of_isClosed`.
-/

public section

open scoped Topology

namespace Computability

open Weihrauch

/-! ### Sup-norm rational balls and boxes on $\mathbb{R}^d$ -/

section RationalBallsAndBoxes

/-- Coordinatewise cast of a rational vector $q \in \mathbb{Q}^d$ into $\mathbb{R}^d$. -/
def ratCastVec {d : ℕ} (q : Fin d → ℚ) : Fin d → ℝ := fun i ↦ (q i : ℝ)
/-- Definitional equality for `ratCastVec`. -/
theorem ratCastVec_def {d : ℕ} (q : Fin d → ℚ) : ratCastVec q = fun i ↦ (q i : ℝ) := by rfl
/-- Evaluation of `ratCastVec` at coordinate `i`. -/
@[simp, grind =] theorem ratCastVec_apply {d : ℕ} (q : Fin d → ℚ) (i : Fin d) :
    ratCastVec q i = (q i : ℝ) := by rfl
/-- `ratCastVec` is injective. -/
theorem ratCastVec_injective {d : ℕ} : Function.Injective (ratCastVec (d := d)) := fun _ _ h ↦
  funext fun i ↦ Rat.cast_injective (congrFun h i)
/-- `ratCastVec` preserves zero. -/
@[simp] theorem ratCastVec_zero {d : ℕ} : ratCastVec (0 : Fin d → ℚ) = 0 := by funext i; simp
/-- `ratCastVec` preserves addition. -/
theorem ratCastVec_add {d : ℕ} (q₁ q₂ : Fin d → ℚ) :
    ratCastVec (q₁ + q₂) = ratCastVec q₁ + ratCastVec q₂ := by funext i; simp
/-- `ratCastVec` preserves subtraction. -/
theorem ratCastVec_sub {d : ℕ} (q₁ q₂ : Fin d → ℚ) :
    ratCastVec (q₁ - q₂) = ratCastVec q₁ - ratCastVec q₂ := by funext i; simp
/-- `ratCastVec` preserves negation. -/
theorem ratCastVec_neg {d : ℕ} (q : Fin d → ℚ) :
    ratCastVec (-q) = -ratCastVec q := by funext i; simp
/-- Sup-norm distance bound to a rational vector for a nonnegative radius. -/
theorem dist_ratCastVec_le_iff {d : ℕ} {x : Fin d → ℝ} {q : Fin d → ℚ} {r : ℝ} (hr : 0 ≤ r) :
    dist x (ratCastVec q) ≤ r ↔ ∀ i : Fin d, |x i - (q i : ℝ)| ≤ r := by
  rw [dist_pi_le_iff hr]; simp [Real.dist_eq]
/-- Strict sup-norm distance bound to a rational vector for a positive radius. -/
theorem dist_ratCastVec_lt_iff {d : ℕ} {x : Fin d → ℝ} {q : Fin d → ℚ} {r : ℝ} (hr : 0 < r) :
    dist x (ratCastVec q) < r ↔ ∀ i : Fin d, |x i - (q i : ℝ)| < r := by
  rw [dist_pi_lt_iff hr]; simp [Real.dist_eq]

/-- Open sup-norm rational ball centered at `ratCastVec q` of radius `r` in $\mathbb{R}^d$. -/
def ratOpenBall {d : ℕ} (q : Fin d → ℚ) (r : ℚ) : Set (Fin d → ℝ) :=
  Metric.ball (ratCastVec q) (r : ℝ)
/-- Definitional equality for `ratOpenBall`. -/
theorem ratOpenBall_def {d : ℕ} (q : Fin d → ℚ) (r : ℚ) :
    ratOpenBall q r = Metric.ball (ratCastVec q) (r : ℝ) := by rfl
/-- Membership characterization for `ratOpenBall`. -/
@[simp, grind =] theorem mem_ratOpenBall_iff {d : ℕ} {q : Fin d → ℚ} {r : ℚ} {x : Fin d → ℝ} :
    x ∈ ratOpenBall q r ↔ dist x (ratCastVec q) < (r : ℝ) := by rfl
/-- Coordinatewise membership characterization for a rational open ball of positive radius. -/
theorem mem_ratOpenBall_iff_forall {d : ℕ} {q : Fin d → ℚ} {r : ℚ} (hr : 0 < r) {x : Fin d → ℝ} :
    x ∈ ratOpenBall q r ↔ ∀ i : Fin d, |x i - (q i : ℝ)| < (r : ℝ) := by
  rw [mem_ratOpenBall_iff, dist_ratCastVec_lt_iff (by exact_mod_cast hr)]
/-- Every rational open ball is open in $\mathbb{R}^d$. -/
theorem isOpen_ratOpenBall {d : ℕ} (q : Fin d → ℚ) (r : ℚ) : IsOpen (ratOpenBall q r) :=
  Metric.isOpen_ball

/-- Closed sup-norm rational ball centered at `ratCastVec q` of radius `r` in $\mathbb{R}^d$. -/
def ratClosedBall {d : ℕ} (q : Fin d → ℚ) (r : ℚ) : Set (Fin d → ℝ) :=
  Metric.closedBall (ratCastVec q) (r : ℝ)
/-- Definitional equality for `ratClosedBall`. -/
theorem ratClosedBall_def {d : ℕ} (q : Fin d → ℚ) (r : ℚ) :
    ratClosedBall q r = Metric.closedBall (ratCastVec q) (r : ℝ) := by rfl
/-- Membership characterization for `ratClosedBall`. -/
@[simp, grind =] theorem mem_ratClosedBall_iff {d : ℕ} {q : Fin d → ℚ} {r : ℚ} {x : Fin d → ℝ} :
    x ∈ ratClosedBall q r ↔ dist x (ratCastVec q) ≤ (r : ℝ) := by rfl
/-- Coordinatewise membership characterization for a rational closed ball of nonnegative radius. -/
theorem mem_ratClosedBall_iff_forall {d : ℕ} {q : Fin d → ℚ} {r : ℚ} (hr : 0 ≤ r)
    {x : Fin d → ℝ} :
    x ∈ ratClosedBall q r ↔ ∀ i : Fin d, |x i - (q i : ℝ)| ≤ (r : ℝ) := by
  rw [mem_ratClosedBall_iff, dist_ratCastVec_le_iff (by exact_mod_cast hr)]
/-- Every rational open ball is contained in the corresponding rational closed ball. -/
theorem ratOpenBall_subset_ratClosedBall {d : ℕ} (q : Fin d → ℚ) (r : ℚ) :
    ratOpenBall q r ⊆ ratClosedBall q r := Metric.ball_subset_closedBall
/-- Monotonicity of `ratOpenBall` in its radius. -/
theorem ratOpenBall_mono {d : ℕ} (q : Fin d → ℚ) {r₁ r₂ : ℚ} (h : r₁ ≤ r₂) :
    ratOpenBall q r₁ ⊆ ratOpenBall q r₂ := Metric.ball_subset_ball (by exact_mod_cast h)
/-- A rational open ball is nonempty iff its radius is strictly positive. -/
theorem ratOpenBall_nonempty_iff {d : ℕ} {q : Fin d → ℚ} {r : ℚ} :
    (ratOpenBall q r).Nonempty ↔ 0 < r := by
  rw [ratOpenBall_def, Metric.nonempty_ball]; exact_mod_cast Iff.rfl
/-- Every rational closed ball is closed in $\mathbb{R}^d$. -/
theorem isClosed_ratClosedBall {d : ℕ} (q : Fin d → ℚ) (r : ℚ) : IsClosed (ratClosedBall q r) :=
  Metric.isClosed_closedBall
/-- Every rational closed ball is compact in $\mathbb{R}^d$. -/
theorem isCompact_ratClosedBall {d : ℕ} (q : Fin d → ℚ) (r : ℚ) : IsCompact (ratClosedBall q r) :=
  isCompact_closedBall (ratCastVec q) (r : ℝ)
/-- Monotonicity of `ratClosedBall` in its radius. -/
theorem ratClosedBall_mono {d : ℕ} (q : Fin d → ℚ) {r₁ r₂ : ℚ} (h : r₁ ≤ r₂) :
    ratClosedBall q r₁ ⊆ ratClosedBall q r₂ :=
  Metric.closedBall_subset_closedBall (by exact_mod_cast h)
/-- A rational closed ball is contained in any concentric rational open ball of strictly larger
radius. -/
theorem ratClosedBall_subset_ratOpenBall {d : ℕ} (q : Fin d → ℚ) {r₁ r₂ : ℚ} (h : r₁ < r₂) :
    ratClosedBall q r₁ ⊆ ratOpenBall q r₂ := Metric.closedBall_subset_ball (by exact_mod_cast h)
/-- A rational closed ball is nonempty iff its radius is nonnegative. -/
theorem ratClosedBall_nonempty_iff {d : ℕ} {q : Fin d → ℚ} {r : ℚ} :
    (ratClosedBall q r).Nonempty ↔ 0 ≤ r := by
  rw [ratClosedBall_def, Metric.nonempty_closedBall]; exact_mod_cast Iff.rfl

/-- Open rational coordinate box $\prod_{i < d} (a_i, b_i) \subseteq \mathbb{R}^d$. -/
def ratOpenBox {d : ℕ} (a b : Fin d → ℚ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ioo (a i : ℝ) (b i : ℝ)
/-- Definitional equality for `ratOpenBox`. -/
theorem ratOpenBox_def {d : ℕ} (a b : Fin d → ℚ) :
    ratOpenBox a b = Set.univ.pi fun i ↦ Set.Ioo (a i : ℝ) (b i : ℝ) := by rfl
/-- Membership characterization for `ratOpenBox`. -/
theorem mem_ratOpenBox_iff {d : ℕ} {a b : Fin d → ℚ} {x : Fin d → ℝ} :
    x ∈ ratOpenBox a b ↔ ∀ i : Fin d, (a i : ℝ) < x i ∧ x i < (b i : ℝ) := by
  simp [ratOpenBox_def]
/-- Every rational open box is open in $\mathbb{R}^d$. -/
theorem isOpen_ratOpenBox {d : ℕ} (a b : Fin d → ℚ) : IsOpen (ratOpenBox a b) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

/-- Closed rational coordinate box $\prod_{i < d} [a_i, b_i] \subseteq \mathbb{R}^d$. -/
def ratClosedBox {d : ℕ} (a b : Fin d → ℚ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc (a i : ℝ) (b i : ℝ)
/-- Definitional equality for `ratClosedBox`. -/
theorem ratClosedBox_def {d : ℕ} (a b : Fin d → ℚ) :
    ratClosedBox a b = Set.univ.pi fun i ↦ Set.Icc (a i : ℝ) (b i : ℝ) := by rfl
/-- Membership characterization for `ratClosedBox`. -/
theorem mem_ratClosedBox_iff {d : ℕ} {a b : Fin d → ℚ} {x : Fin d → ℝ} :
    x ∈ ratClosedBox a b ↔ ∀ i : Fin d, (a i : ℝ) ≤ x i ∧ x i ≤ (b i : ℝ) := by
  simp [ratClosedBox_def, Pi.le_def, forall_and]
/-- Every rational open box is contained in the corresponding rational closed box. -/
theorem ratOpenBox_subset_ratClosedBox {d : ℕ} (a b : Fin d → ℚ) :
    ratOpenBox a b ⊆ ratClosedBox a b := fun _ hx ↦
  mem_ratClosedBox_iff.mpr fun i ↦ let hi := mem_ratOpenBox_iff.mp hx i; ⟨hi.1.le, hi.2.le⟩
/-- Every rational closed box is closed in $\mathbb{R}^d$. -/
theorem isClosed_ratClosedBox {d : ℕ} (a b : Fin d → ℚ) : IsClosed (ratClosedBox a b) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc
/-- Every rational closed box is compact in $\mathbb{R}^d$. -/
theorem isCompact_ratClosedBox {d : ℕ} (a b : Fin d → ℚ) : IsCompact (ratClosedBox a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc
/-- A rational closed box is nonempty iff $a_i \le b_i$ in every coordinate. -/
theorem ratClosedBox_nonempty_iff {d : ℕ} {a b : Fin d → ℚ} :
    (ratClosedBox a b).Nonempty ↔ ∀ i : Fin d, a i ≤ b i := by
  constructor
  · rintro ⟨x, hx⟩ i; have hi := mem_ratClosedBox_iff.mp hx i; exact_mod_cast hi.1.trans hi.2
  · intro h
    refine ⟨ratCastVec a, mem_ratClosedBox_iff.mpr fun i ↦ ⟨le_rfl, ?_⟩⟩
    rw [ratCastVec_apply]; exact_mod_cast h i
/-- Every rational closed box is contained in some open ball `Metric.ball 0 L` of integer radius. -/
theorem ratClosedBox_subset_ball {d : ℕ} (a b : Fin d → ℚ) :
    ∃ L : ℕ, ratClosedBox a b ⊆ Metric.ball 0 (L : ℝ) := by
  let M : ℕ := Finset.univ.sup fun i : Fin d ↦ max ⌈|(a i : ℝ)|⌉₊ ⌈|(b i : ℝ)|⌉₊
  refine ⟨M + 1, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
  intro i
  have hi := mem_ratClosedBox_iff.mp hx i
  have hMi : max ⌈|(a i : ℝ)|⌉₊ ⌈|(b i : ℝ)|⌉₊ ≤ M :=
    Finset.le_sup (f := fun j : Fin d ↦ max ⌈|(a j : ℝ)|⌉₊ ⌈|(b j : ℝ)|⌉₊) (Finset.mem_univ i)
  have ha : |(a i : ℝ)| ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hMi)
  have hb : |(b i : ℝ)| ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hMi)
  have hle : |x i| ≤ (M : ℝ) :=
    abs_le.mpr ⟨(neg_le_of_abs_le ha).trans hi.1, hi.2.trans (le_of_abs_le hb)⟩
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]; push_cast; linarith

/-- Explicit finite rational grid covering `ratClosedBox a b` with mesh spacing `δ`. -/
def dyadicBoxGrid {d : ℕ} (a b : Fin d → ℚ) (δ : ℚ) : Finset (Fin d → ℚ) :=
  Fintype.piFinset fun i : Fin d ↦
    (Finset.range (Nat.ceil ((b i - a i) / δ) + 1)).image fun k : ℕ ↦ a i + (k : ℚ) * δ
/-- Definitional equality for `dyadicBoxGrid`. -/
theorem dyadicBoxGrid_def {d : ℕ} (a b : Fin d → ℚ) (δ : ℚ) :
    dyadicBoxGrid a b δ = Fintype.piFinset fun i : Fin d ↦
      (Finset.range (Nat.ceil ((b i - a i) / δ) + 1)).image fun k : ℕ ↦ a i + (k : ℚ) * δ := by
  rfl
/-- For any $\delta > 0$, the open rational balls of radius $\delta$ centered at points of
`dyadicBoxGrid a b δ` cover `ratClosedBox a b`. -/
theorem ratClosedBox_subset_biUnion_dyadicBoxGrid {d : ℕ} (a b : Fin d → ℚ) {δ : ℚ}
    (hδ : 0 < δ) : ratClosedBox a b ⊆ ⋃ c ∈ dyadicBoxGrid a b δ, ratOpenBall c δ := by
  intro x hx
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  let idx : Fin d → ℕ := fun i ↦ Nat.floor ((x i - (a i : ℝ)) / (δ : ℝ))
  let c : Fin d → ℚ := fun i ↦ a i + (idx i : ℚ) * δ
  refine Set.mem_iUnion₂.mpr ⟨c, ?_, ?_⟩
  · rw [dyadicBoxGrid_def, Fintype.mem_piFinset]
    intro i
    refine Finset.mem_image.mpr ⟨idx i, Finset.mem_range.mpr ?_, rfl⟩
    have hi := mem_ratClosedBox_iff.mp hx i
    have hdiv : (x i - (a i : ℝ)) / (δ : ℝ) ≤ (((b i - a i) / δ : ℚ) : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hδR.le
    have hceil : (((b i - a i) / δ : ℚ) : ℝ) ≤ (Nat.ceil ((b i - a i) / δ) : ℝ) := by
      exact_mod_cast Nat.le_ceil ((b i - a i) / δ)
    have hle : idx i ≤ Nat.ceil ((b i - a i) / δ) := Nat.floor_le_of_le (hdiv.trans hceil)
    omega
  · rw [mem_ratOpenBall_iff_forall hδ]
    intro i
    have hi := mem_ratClosedBox_iff.mp hx i
    have hfl₁ : (idx i : ℝ) ≤ (x i - (a i : ℝ)) / (δ : ℝ) :=
      Nat.floor_le (div_nonneg (by linarith) hδR.le)
    have hfl₂ : (x i - (a i : ℝ)) / (δ : ℝ) < (idx i : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (idx i : ℝ) * (δ : ℝ) ≤ x i - (a i : ℝ) := (le_div_iff₀ hδR).mp hfl₁
    have h2 : x i - (a i : ℝ) < ((idx i : ℝ) + 1) * (δ : ℝ) := (div_lt_iff₀ hδR).mp hfl₂
    have hci : (c i : ℝ) = (a i : ℝ) + (idx i : ℝ) * (δ : ℝ) := by simp [c]
    rw [hci, abs_lt]; constructor <;> linarith

/-- Every rational closed box admits a finite open cover by rational balls of any positive
rational radius $\delta > 0$. -/
theorem exists_finset_ratOpenBall_cover_ratClosedBox {d : ℕ} (a b : Fin d → ℚ) {δ : ℚ}
    (hδ : 0 < δ) : ∃ F : Finset (Fin d → ℚ), ratClosedBox a b ⊆ ⋃ c ∈ F, ratOpenBall c δ :=
  ⟨dyadicBoxGrid a b δ, ratClosedBox_subset_biUnion_dyadicBoxGrid a b hδ⟩

end RationalBallsAndBoxes

/-! ### Cauchy representation of $\mathbb{R}^d$ and computable Euclidean functions -/

section CauchyEuclidean

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q
private lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private lemma computable_fin_dispatch {d : ℕ} (ps : Fin d → ℕ → ℕ) (hps : ∀ i, Computable (ps i)) :
    Computable (fun k : ℕ ↦ if h : k.unpair.1 < d then ps ⟨k.unpair.1, h⟩ k.unpair.2 else 0) := by
  induction d with
  | zero =>
    have hEq : (fun k : ℕ ↦ if h : k.unpair.1 < 0 then ps ⟨k.unpair.1, h⟩ k.unpair.2 else 0) =
        fun _ ↦ 0 := by funext k; simp
    rw [hEq]; exact Computable.const 0
  | succ n ih =>
    let ps' : Fin n → ℕ → ℕ := fun i ↦ ps i.castSucc
    have hprev := ih ps' (fun i ↦ hps i.castSucc)
    have hlast : Computable (fun k : ℕ ↦ ps (Fin.last n) k.unpair.2) :=
      (hps (Fin.last n)).comp (Primrec.snd.comp Primrec.unpair).to_comp
    have hcond : Computable (fun k : ℕ ↦ decide (k.unpair.1 = n)) :=
      computablePred_iff_computable_decide.mp
        (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const n)).computablePred
    have hite := Computable.cond hcond hlast hprev
    have hEq : (fun k : ℕ ↦ cond (decide (k.unpair.1 = n)) (ps (Fin.last n) k.unpair.2)
        (if h : k.unpair.1 < n then ps' ⟨k.unpair.1, h⟩ k.unpair.2 else 0)) =
        fun k : ℕ ↦ if h : k.unpair.1 < n + 1 then ps ⟨k.unpair.1, h⟩ k.unpair.2 else 0 := by
      funext k
      by_cases hEqn : k.unpair.1 = n
      · simp only [hEqn, decide_true, Bool.cond_true, Nat.lt_succ_self, dite_true]; rfl
      · by_cases hlt : k.unpair.1 < n
        · have hlt' : k.unpair.1 < n + 1 := by omega
          simp only [hEqn, decide_false, Bool.cond_false, hlt, dite_true, hlt', ps']; rfl
        · have hnot : ¬ k.unpair.1 < n + 1 := by omega
          simp [hEqn, hlt, hnot]
    rw [← hEq]; exact hite

/-- The `m`-th rational vector decoded from a Baire stream `p : ℕ → ℕ` in dimension `d` via
coordinatewise `Weihrauch.unpairSeq`. -/
def cauchyRepVecApprox (d : ℕ) (p : ℕ → ℕ) (m : ℕ) : Fin d → ℚ :=
  fun i ↦ Denumerable.ofNat ℚ (unpairSeq p i.1 m)
/-- Definitional equality for `cauchyRepVecApprox`. -/
theorem cauchyRepVecApprox_def (d : ℕ) (p : ℕ → ℕ) (m : ℕ) :
    cauchyRepVecApprox d p m = fun i ↦ Denumerable.ofNat ℚ (unpairSeq p i.1 m) := by rfl
/-- Coordinatewise evaluation of `cauchyRepVecApprox`. -/
@[simp, grind =] theorem cauchyRepVecApprox_apply (d : ℕ) (p : ℕ → ℕ) (m : ℕ) (i : Fin d) :
    cauchyRepVecApprox d p m i = Denumerable.ofNat ℚ (unpairSeq p i.1 m) := by rfl

/-- A Baire stream `p : ℕ → ℕ` is a rapid rational Cauchy vector stream in dimension `d` iff
each coordinate stream `unpairSeq p i.1` (`i : Fin d`) is a rapid rational Cauchy stream. -/
def IsRapidCauchyRatVec (d : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ i : Fin d, IsRapidCauchyRat (unpairSeq p i.1)
/-- Definitional equality for `IsRapidCauchyRatVec`. -/
theorem isRapidCauchyRatVec_def (d : ℕ) (p : ℕ → ℕ) :
    IsRapidCauchyRatVec d p = ∀ i : Fin d, IsRapidCauchyRat (unpairSeq p i.1) := by rfl
/-- Equivalence form of `IsRapidCauchyRatVec`. -/
theorem isRapidCauchyRatVec_iff {d : ℕ} {p : ℕ → ℕ} :
    IsRapidCauchyRatVec d p ↔ ∀ i : Fin d, IsRapidCauchyRat (unpairSeq p i.1) := Iff.rfl
/-- Sup-norm Cauchy modulus characterization of `IsRapidCauchyRatVec`. -/
theorem isRapidCauchyRatVec_iff_dist {d : ℕ} {p : ℕ → ℕ} :
    IsRapidCauchyRatVec d p ↔
      ∀ ⦃m n : ℕ⦄, m ≤ n →
        dist (ratCastVec (cauchyRepVecApprox d p m)) (ratCastVec (cauchyRepVecApprox d p n)) ≤
          (2 : ℝ) ^ (-(m : ℤ)) := by
  constructor
  · intro hp m n hmn
    rw [dist_pi_le_iff (zpow_nonneg (by norm_num) _)]
    intro i
    simpa [Real.dist_eq] using isRapidCauchyRat_iff.mp (isRapidCauchyRatVec_iff.mp hp i) hmn
  · intro h
    refine isRapidCauchyRatVec_iff.mpr fun i ↦ isRapidCauchyRat_iff.mpr fun m n hmn ↦ ?_
    have hm := h hmn
    rw [dist_pi_le_iff (zpow_nonneg (by norm_num) _)] at hm
    simpa [Real.dist_eq] using hm i

/-- The canonical Cauchy representation of $\mathbb{R}^d$ (`Fin d → ℝ`), valid for all
$d \in \mathbb{N}$ including $d = 0$, obtained by encoding the $d$ coordinate rapid rational
Cauchy streams via `Weihrauch.unpairSeq`. -/
noncomputable def cauchyRepEuclidean (d : ℕ) : Representation (Fin d → ℝ) where
  toPFun p := ⟨IsRapidCauchyRatVec d p,
    fun hp i ↦ (cauchyRepReal (unpairSeq p i.1)).get
      (dom_cauchyRepReal_iff.mpr (isRapidCauchyRatVec_iff.mp hp i))⟩
  surjective x := by
    classical
    choose ps hps using fun i : Fin d ↦ cauchyRepReal.exists_mem (x i)
    let p : ℕ → ℕ := fun k ↦ if h : k.unpair.1 < d then ps ⟨k.unpair.1, h⟩ k.unpair.2 else 0
    have hunp : ∀ i : Fin d, unpairSeq p i.1 = ps i := fun i ↦ by
      funext m; simp [p, unpairSeq_apply]
    have hdom : IsRapidCauchyRatVec d p := isRapidCauchyRatVec_iff.mpr fun i ↦ by
      rw [hunp i, ← dom_cauchyRepReal_iff]; exact (hps i).1
    refine ⟨p, hdom, funext fun i ↦ ?_⟩
    have hmem : x i ∈ cauchyRepReal (unpairSeq p i.1) := by rw [hunp i]; exact hps i
    exact (Part.get_eq_iff_mem (dom_cauchyRepReal_iff.mpr
      (isRapidCauchyRatVec_iff.mp hdom i))).mpr hmem

/-- Definitional evaluation formula for `cauchyRepEuclidean`. -/
theorem cauchyRepEuclidean_apply_def (d : ℕ) (p : ℕ → ℕ) :
    cauchyRepEuclidean d p = ⟨IsRapidCauchyRatVec d p,
      fun hp i ↦ (cauchyRepReal (unpairSeq p i.1)).get
        (dom_cauchyRepReal_iff.mpr (isRapidCauchyRatVec_iff.mp hp i))⟩ := by rfl
/-- Domain characterization for `cauchyRepEuclidean`. -/
@[simp, grind =] theorem dom_cauchyRepEuclidean_iff {d : ℕ} {p : ℕ → ℕ} :
    (cauchyRepEuclidean d p).Dom ↔ IsRapidCauchyRatVec d p := Iff.rfl
/-- Coordinatewise membership characterization for `cauchyRepEuclidean`. -/
theorem mem_cauchyRepEuclidean_iff {d : ℕ} {p : ℕ → ℕ} {x : Fin d → ℝ} :
    x ∈ cauchyRepEuclidean d p ↔ ∀ i : Fin d, x i ∈ cauchyRepReal (unpairSeq p i.1) := by
  rw [cauchyRepEuclidean_apply_def, Part.mem_mk_iff]
  constructor
  · rintro ⟨hp, rfl⟩ i
    exact Part.get_mem (dom_cauchyRepReal_iff.mpr (isRapidCauchyRatVec_iff.mp hp i))
  · intro h
    refine ⟨isRapidCauchyRatVec_iff.mpr fun i ↦ dom_cauchyRepReal_iff.mp (h i).1, funext fun i ↦ ?_⟩
    exact (Part.get_eq_iff_mem (h i).1).mpr (h i)
/-- Sup-norm convergence characterization of `cauchyRepEuclidean`. -/
theorem mem_cauchyRepEuclidean_iff_tendsto {d : ℕ} {p : ℕ → ℕ} {x : Fin d → ℝ} :
    x ∈ cauchyRepEuclidean d p ↔
      IsRapidCauchyRatVec d p ∧
        Filter.Tendsto (fun m ↦ ratCastVec (cauchyRepVecApprox d p m)) Filter.atTop (𝓝 x) := by
  rw [mem_cauchyRepEuclidean_iff, tendsto_pi_nhds]
  simp only [mem_cauchyRepReal_iff, isRapidCauchyRatVec_iff, ratCastVec_apply,
    cauchyRepVecApprox_apply]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h₁, h₂⟩ i ↦ ⟨h₁ i, h₂ i⟩⟩
/-- Sup-norm approximation error bound for `cauchyRepEuclidean`-names. -/
theorem dist_le_of_mem_cauchyRepEuclidean {d : ℕ} {p : ℕ → ℕ} {x : Fin d → ℝ}
    (hx : x ∈ cauchyRepEuclidean d p) (m : ℕ) :
    dist x (ratCastVec (cauchyRepVecApprox d p m)) ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [dist_ratCastVec_le_iff (zpow_nonneg (by norm_num) _)]
  intro i
  simpa [cauchyRepVecApprox_apply] using
    abs_sub_ofNat_le_of_mem_cauchyRepReal (mem_cauchyRepEuclidean_iff.mp hx i) m
/-- A vector $x \in \mathbb{R}^d$ is `cauchyRepEuclidean d`-computable iff each of its
coordinates $x_i$ is `cauchyRepReal`-computable. -/
theorem isComputablePoint_cauchyRepEuclidean_iff {d : ℕ} {x : Fin d → ℝ} :
    (cauchyRepEuclidean d).IsComputablePoint x ↔
      ∀ i : Fin d, cauchyRepReal.IsComputablePoint (x i) := by
  constructor
  · intro hx i
    obtain ⟨p, hp, hxp⟩ := Representation.isComputablePoint_iff.mp hx
    refine Representation.isComputablePoint_iff.mpr
      ⟨unpairSeq p i.1, ?_, mem_cauchyRepEuclidean_iff.mp hxp i⟩
    have hunp : unpairSeq p i.1 = fun m ↦ p (Nat.pair i.1 m) := funext (unpairSeq_apply p i.1)
    rw [hunp]
    exact hp.comp (Primrec.encode.comp (Primrec.pair (Primrec.const i.1) Primrec.id)).to_comp
  · intro h
    classical
    have h' : ∀ i : Fin d, ∃ p : ℕ → ℕ, Computable p ∧ x i ∈ cauchyRepReal p :=
      fun i ↦ Representation.isComputablePoint_iff.mp (h i)
    choose ps hps_comp hps_mem using h'
    let p : ℕ → ℕ := fun k ↦ if h : k.unpair.1 < d then ps ⟨k.unpair.1, h⟩ k.unpair.2 else 0
    refine Representation.isComputablePoint_iff.mpr
      ⟨p, computable_fin_dispatch ps hps_comp, mem_cauchyRepEuclidean_iff.mpr fun i ↦ ?_⟩
    have hunp : unpairSeq p i.1 = ps i := funext fun m ↦ by simp [p, unpairSeq_apply]
    rw [hunp]; exact hps_mem i
/-- Every rational vector `ratCastVec q` is a computable point of $\mathbb{R}^d$. -/
theorem isComputablePoint_cauchyRepEuclidean_ratCastVec {d : ℕ} (q : Fin d → ℚ) :
    (cauchyRepEuclidean d).IsComputablePoint (ratCastVec q) :=
  isComputablePoint_cauchyRepEuclidean_iff.mpr fun i ↦
    isComputablePoint_cauchyRepReal_rat (q i)

/-- A map $f : \mathbb{R}^{d_1} \to \mathbb{R}^{d_2}$ is computable on
$X \subseteq \mathbb{R}^{d_1}$ if its restriction to $X$ is `IsComputableMap` with respect to
`cauchyRepEuclidean`. -/
def IsComputableEuclideanFun {d₁ d₂ : ℕ} (X : Set (Fin d₁ → ℝ))
    (f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)) : Prop :=
  IsComputableMap ((cauchyRepEuclidean d₁).subtype (· ∈ X)) (cauchyRepEuclidean d₂)
    ((fun x : X ↦ f x.1) : X →. (Fin d₂ → ℝ))
/-- Definitional equality for `IsComputableEuclideanFun`. -/
theorem isComputableEuclideanFun_def {d₁ d₂ : ℕ} (X : Set (Fin d₁ → ℝ))
    (f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)) :
    IsComputableEuclideanFun X f =
      IsComputableMap ((cauchyRepEuclidean d₁).subtype (· ∈ X)) (cauchyRepEuclidean d₂)
        ((fun x : X ↦ f x.1) : X →. (Fin d₂ → ℝ)) := by rfl
/-- Equivalence form of `IsComputableEuclideanFun`. -/
theorem isComputableEuclideanFun_iff {d₁ d₂ : ℕ} {X : Set (Fin d₁ → ℝ)}
    {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} :
    IsComputableEuclideanFun X f ↔
      IsComputableMap ((cauchyRepEuclidean d₁).subtype (· ∈ X)) (cauchyRepEuclidean d₂)
        ((fun x : X ↦ f x.1) : X →. (Fin d₂ → ℝ)) := Iff.rfl
/-- The identity map on any subset $X \subseteq \mathbb{R}^d$ is computable. -/
theorem isComputableEuclideanFun_id {d : ℕ} (X : Set (Fin d → ℝ)) :
    IsComputableEuclideanFun X id := isComputableMap_subtypeVal (cauchyRepEuclidean d) (· ∈ X)
/-- Every constant map to a computable point of $\mathbb{R}^{d_2}$ is computable on any domain. -/
theorem isComputableEuclideanFun_const {d₁ d₂ : ℕ} {c : Fin d₂ → ℝ}
    (hc : (cauchyRepEuclidean d₂).IsComputablePoint c) (X : Set (Fin d₁ → ℝ)) :
    IsComputableEuclideanFun X (fun _ ↦ c) :=
  IsComputableMap.const ((cauchyRepEuclidean d₁).subtype (· ∈ X)) hc
/-- Computability of a Euclidean function is inherited by subsets of its domain. -/
theorem IsComputableEuclideanFun.mono {d₁ d₂ : ℕ} {X Y : Set (Fin d₁ → ℝ)}
    {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} (hf : IsComputableEuclideanFun X f) (hYX : Y ⊆ X) :
    IsComputableEuclideanFun Y f := by
  obtain ⟨F, hF_comp, hF_real⟩ := isComputableMap_iff.mp hf
  refine isComputableMap_iff.mpr ⟨F, hF_comp, isRealizer_lift_iff.mpr fun p y hy ↦ ?_⟩
  have hy1 : y.1 ∈ cauchyRepEuclidean d₁ p := Representation.mem_subtype_iff.mp hy
  have hyX : (⟨y.1, hYX y.2⟩ : X) ∈ ((cauchyRepEuclidean d₁).subtype (· ∈ X)) p :=
    Representation.mem_subtype_iff.mpr hy1
  exact isRealizer_lift_iff.mp hF_real hyX
/-- Composition of computable Euclidean functions is computable. -/
theorem IsComputableEuclideanFun.comp {d₁ d₂ d₃ : ℕ} {X : Set (Fin d₁ → ℝ)}
    {Y : Set (Fin d₂ → ℝ)} {g : (Fin d₂ → ℝ) → (Fin d₃ → ℝ)}
    {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} (hg : IsComputableEuclideanFun Y g)
    (hf : IsComputableEuclideanFun X f) (hXY : Set.MapsTo f X Y) :
    IsComputableEuclideanFun X (g ∘ f) := by
  obtain ⟨G, hG_comp, hG_real⟩ := isComputableMap_iff.mp hg
  obtain ⟨F, hF_comp, hF_real⟩ := isComputableMap_iff.mp hf
  refine isComputableMap_iff.mpr
    ⟨fun p ↦ (F p).bind G, hG_comp.comp hF_comp, isRealizer_lift_iff.mpr fun p x hx ↦ ?_⟩
  obtain ⟨q, hqF, hq_mem⟩ := isRealizer_lift_iff.mp hF_real hx
  have hqY : (⟨f x.1, hXY x.2⟩ : Y) ∈ ((cauchyRepEuclidean d₂).subtype (· ∈ Y)) q :=
    Representation.mem_subtype_iff.mpr hq_mem
  obtain ⟨r, hrG, hr_mem⟩ := isRealizer_lift_iff.mp hG_real hqY
  exact ⟨r, Part.mem_bind_iff.mpr ⟨q, hqF, hrG⟩, hr_mem⟩
/-- A computable Euclidean function maps computable points of its domain to computable points. -/
theorem IsComputableEuclideanFun.isComputablePoint_apply {d₁ d₂ : ℕ} {X : Set (Fin d₁ → ℝ)}
    {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} (hf : IsComputableEuclideanFun X f) {x : Fin d₁ → ℝ}
    (hxX : x ∈ X) (hx : (cauchyRepEuclidean d₁).IsComputablePoint x) :
    (cauchyRepEuclidean d₂).IsComputablePoint (f x) := by
  obtain ⟨p, hp, hxp⟩ := Representation.isComputablePoint_iff.mp hx
  have hxSub : ((cauchyRepEuclidean d₁).subtype (· ∈ X)).IsComputablePoint ⟨x, hxX⟩ :=
    Representation.isComputablePoint_iff.mpr ⟨p, hp, Representation.mem_subtype_iff.mpr hxp⟩
  exact IsComputableMap.isComputablePoint_apply hf hxSub

/-- Every computable Euclidean function $f : X \to \mathbb{R}^{d_2}$ is continuous on $X$. -/
theorem IsComputableEuclideanFun.continuousOn {d₁ d₂ : ℕ} {X : Set (Fin d₁ → ℝ)}
    {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} (hf : IsComputableEuclideanFun X f) :
    ContinuousOn f X := by
  classical
  obtain ⟨F, hF_comp, hF_real⟩ := isComputableMap_iff.mp hf
  have hF_cont : IsType2Continuous F := hF_comp.isType2Continuous
  rw [Metric.continuousOn_iff]
  intro x hxX ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < ε / 2 := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, by simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using hk⟩
  have hex_x : ∀ (i : Fin d₁) (m : ℕ),
      ∃ q : ℚ, |x i - (q : ℝ)| < (2 : ℝ) ^ (-((m : ℤ) + 2)) := fun i m ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((m : ℤ) + 2)) := zpow_pos (by norm_num) _
    obtain ⟨q, hq₁, hq₂⟩ :=
      exists_rat_btwn (show x i < x i + (2 : ℝ) ^ (-((m : ℤ) + 2)) by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose qx hqx using hex_x
  let p : ℕ → ℕ := fun t ↦
    if h : t.unpair.1 < d₁ then encodeRat (qx ⟨t.unpair.1, h⟩ t.unpair.2) else 0
  have hp_mem : x ∈ cauchyRepEuclidean d₁ p := mem_cauchyRepEuclidean_iff.mpr fun i ↦
    mem_cauchyRepReal_of_abs_sub_le fun m ↦ by
      have hunp : unpairSeq p i.1 m = encodeRat (qx i m) := by simp [p, unpairSeq_apply]
      rw [hunp, ofNat_encodeRat]
      exact (hqx i m).le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hx_sub : (⟨x, hxX⟩ : X) ∈ ((cauchyRepEuclidean d₁).subtype (· ∈ X)) p :=
    Representation.mem_subtype_iff.mpr hp_mem
  obtain ⟨q, hqF, hq_mem⟩ := isRealizer_lift_iff.mp hF_real hx_sub
  let K : ℕ := Finset.univ.sup (fun j : Fin d₂ ↦ Nat.pair j.1 k) + 1
  obtain ⟨M, hM⟩ := hF_cont.exists_cylinder_eq_of_mem hqF K
  let δ : ℝ := (2 : ℝ) ^ (-((M : ℤ) + 2))
  refine ⟨δ, zpow_pos (by norm_num) _, fun y hyX hyx ↦ ?_⟩
  have hex_y : ∀ (i : Fin d₁) (m : ℕ),
      ∃ r : ℚ, |y i - (r : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := fun i m ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((m : ℤ) + 1)) := zpow_pos (by norm_num) _
    obtain ⟨r, hr₁, hr₂⟩ :=
      exists_rat_btwn (show y i < y i + (2 : ℝ) ^ (-((m : ℤ) + 1)) by linarith)
    exact ⟨r, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose qy hqy using hex_y
  let p' : ℕ → ℕ := fun t ↦ if t < M then p t
    else if h : t.unpair.1 < d₁ then encodeRat (qy ⟨t.unpair.1, h⟩ t.unpair.2) else 0
  have hp'_cyl : p' ∈ PiNat.cylinder p M :=
    PiNat.mem_cylinder_iff.mpr fun t ht ↦ by simp [p', ht]
  have hp'_mem : y ∈ cauchyRepEuclidean d₁ p' := mem_cauchyRepEuclidean_iff.mpr fun i ↦
    mem_cauchyRepReal_of_abs_sub_le fun m ↦ by
      by_cases hlt : Nat.pair i.1 m < M
      · have hunp : unpairSeq p' i.1 m = encodeRat (qx i m) := by
          simp [p', p, unpairSeq_apply, hlt]
        rw [hunp, ofNat_encodeRat]
        have hmM : m < M := (Nat.right_le_pair i.1 m).trans_lt hlt
        have hdyx : |y i - x i| < δ := by
          have h := (dist_pi_lt_iff (zpow_pos (by norm_num) _)).mp hyx i
          rwa [Real.dist_eq] at h
        have hδm : δ ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have htri : |y i - (qx i m : ℝ)| ≤ |y i - x i| + |x i - (qx i m : ℝ)| := by
          simpa [sub_eq_add_neg, add_assoc] using abs_add_le (y i - x i) (x i - (qx i m : ℝ))
        have htwo : (2 : ℝ) ^ (-((m : ℤ) + 2)) + (2 : ℝ) ^ (-((m : ℤ) + 2)) =
            (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
          have hpow : (2 : ℝ) ^ (-((m : ℤ) + 1)) = (2 : ℝ) * (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
            rw [show -((m : ℤ) + 1) = 1 + -((m : ℤ) + 2) by omega, zpow_add₀ (by norm_num),
              zpow_one]
          linarith
        linarith [hqx i m]
      · have hunp : unpairSeq p' i.1 m = encodeRat (qy i m) := by
          simp [p', unpairSeq_apply, hlt]
        rw [hunp, ofNat_encodeRat]; exact hqy i m
  have hy_sub : (⟨y, hyX⟩ : X) ∈ ((cauchyRepEuclidean d₁).subtype (· ∈ X)) p' :=
    Representation.mem_subtype_iff.mpr hp'_mem
  obtain ⟨q', hq'F, hq'_mem⟩ := isRealizer_lift_iff.mp hF_real hy_sub
  have happrox_eq : cauchyRepVecApprox d₂ q' k = cauchyRepVecApprox d₂ q k := funext fun j ↦ by
    have hjK : Nat.pair j.1 k < K := Nat.lt_succ_of_le
      (Finset.le_sup (f := fun j : Fin d₂ ↦ Nat.pair j.1 k) (Finset.mem_univ j))
    simp only [cauchyRepVecApprox_apply, unpairSeq_apply]
    rw [hM p' hp'_cyl q' hq'F (Nat.pair j.1 k) hjK]
  have hd1 := dist_le_of_mem_cauchyRepEuclidean hq'_mem k
  have hd2 := dist_le_of_mem_cauchyRepEuclidean hq_mem k
  rw [happrox_eq] at hd1
  calc
    dist (f y) (f x) ≤ dist (f y) (ratCastVec (cauchyRepVecApprox d₂ q k)) +
        dist (ratCastVec (cauchyRepVecApprox d₂ q k)) (f x) := dist_triangle _ _ _
    _ = dist (f y) (ratCastVec (cauchyRepVecApprox d₂ q k)) +
        dist (f x) (ratCastVec (cauchyRepVecApprox d₂ q k)) := by rw [dist_comm (f x)]
    _ ≤ (2 : ℝ) ^ (-(k : ℤ)) + (2 : ℝ) ^ (-(k : ℤ)) := add_le_add hd1 hd2
    _ < ε := by linarith

end CauchyEuclidean

/-! ### Fast-converging rational-ball names and polynomial-time oracle computability -/

section PolyTimeEuclidean

/-- A sequence `φ : ℕ → (Fin d → ℚ) × ℚ` of rational open balls is a fast-converging name of
$x \in \mathbb{R}^d$ if every ball has radius $0 < r_n < 2^{-n}$, the balls are nested
$B(\varphi(n+1)) \subseteq B(\varphi(n))$, and $x \in B(\varphi(n))$ for all $n \in \mathbb{N}$. -/
def IsFastConvergingName {d : ℕ} (φ : ℕ → (Fin d → ℚ) × ℚ) (x : Fin d → ℝ) : Prop :=
  (∀ n : ℕ, 0 < (φ n).2 ∧ ((φ n).2 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))) ∧
  (∀ n : ℕ, ratOpenBall (φ (n + 1)).1 (φ (n + 1)).2 ⊆ ratOpenBall (φ n).1 (φ n).2) ∧
  (∀ n : ℕ, x ∈ ratOpenBall (φ n).1 (φ n).2)
/-- Definitional equality for `IsFastConvergingName`. -/
theorem isFastConvergingName_def {d : ℕ} (φ : ℕ → (Fin d → ℚ) × ℚ) (x : Fin d → ℝ) :
    IsFastConvergingName φ x =
      ((∀ n : ℕ, 0 < (φ n).2 ∧ ((φ n).2 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))) ∧
       (∀ n : ℕ, ratOpenBall (φ (n + 1)).1 (φ (n + 1)).2 ⊆ ratOpenBall (φ n).1 (φ n).2) ∧
       (∀ n : ℕ, x ∈ ratOpenBall (φ n).1 (φ n).2)) := by rfl
/-- Equivalence form of `IsFastConvergingName`. -/
theorem isFastConvergingName_iff {d : ℕ} {φ : ℕ → (Fin d → ℚ) × ℚ}
    {x : Fin d → ℝ} : IsFastConvergingName φ x ↔
      (∀ n : ℕ, 0 < (φ n).2 ∧ ((φ n).2 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))) ∧
      (∀ n : ℕ, ratOpenBall (φ (n + 1)).1 (φ (n + 1)).2 ⊆ ratOpenBall (φ n).1 (φ n).2) ∧
      (∀ n : ℕ, x ∈ ratOpenBall (φ n).1 (φ n).2) := Iff.rfl
/-- Nested balls of a fast-converging name are antitone in the index. -/
theorem IsFastConvergingName.antitone_ratOpenBall {d : ℕ} {φ : ℕ → (Fin d → ℚ) × ℚ}
    {x : Fin d → ℝ} (hφ : IsFastConvergingName φ x) {m n : ℕ} (hmn : m ≤ n) :
    ratOpenBall (φ n).1 (φ n).2 ⊆ ratOpenBall (φ m).1 (φ m).2 := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (hφ.2.1 _).trans ih

/-- Every point $x \in \mathbb{R}^d$ admits a fast-converging rational-ball name. -/
theorem exists_isFastConvergingName {d : ℕ} (x : Fin d → ℝ) :
    ∃ φ : ℕ → (Fin d → ℚ) × ℚ, IsFastConvergingName φ x := by
  classical
  have hex : ∀ (n : ℕ) (i : Fin d), ∃ q : ℚ, |x i - (q : ℝ)| < (2 : ℝ) ^ (-((n : ℤ) + 3)) :=
    fun n i ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((n : ℤ) + 3)) := zpow_pos (by norm_num) _
      obtain ⟨q, hq₁, hq₂⟩ :=
        exists_rat_btwn (show x i < x i + (2 : ℝ) ^ (-((n : ℤ) + 3)) by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose c hc using hex
  let r : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ (-((n : ℤ) + 1))
  refine ⟨fun n ↦ (c n, r n), ?_, ?_, ?_⟩
  · intro n
    refine ⟨zpow_pos (by norm_num) _, ?_⟩
    push_cast [r]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  · intro n y hy
    rw [mem_ratOpenBall_iff] at hy ⊢
    have hcx1 : dist x (ratCastVec (c n)) < (2 : ℝ) ^ (-((n : ℤ) + 3)) :=
      (dist_ratCastVec_lt_iff (zpow_pos (by norm_num) _)).mpr (hc n)
    have hcx2 : dist (ratCastVec (c (n + 1))) x < (2 : ℝ) ^ (-((n : ℤ) + 4)) := by
      rw [dist_comm]
      have h := (dist_ratCastVec_lt_iff (zpow_pos (by norm_num) _)).mpr (hc (n + 1))
      rwa [show -(((n + 1 : ℕ) : ℤ) + 3) = -((n : ℤ) + 4) by omega] at h
    have htri : dist y (ratCastVec (c n)) ≤
        dist y (ratCastVec (c (n + 1))) + dist (ratCastVec (c (n + 1))) x +
          dist x (ratCastVec (c n)) :=
      (dist_triangle y (ratCastVec (c (n + 1))) (ratCastVec (c n))).trans
        (by linarith [dist_triangle (ratCastVec (c (n + 1))) x (ratCastVec (c n))])
    have hrn : (r n : ℝ) = (2 : ℝ) ^ (-((n : ℤ) + 1)) := by push_cast [r]; rfl
    have hrn1 : (r (n + 1) : ℝ) = (2 : ℝ) ^ (-((n : ℤ) + 2)) := by
      push_cast [r]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
    have hscale1 : (2 : ℝ) ^ (-((n : ℤ) + 2)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
      rw [show -((n : ℤ) + 2) = (-1 : ℤ) + -((n : ℤ) + 1) by omega, zpow_add₀ (by norm_num)]
      norm_num
    have hscale2 : (2 : ℝ) ^ (-((n : ℤ) + 3)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
      rw [show -((n : ℤ) + 3) = (-2 : ℤ) + -((n : ℤ) + 1) by omega, zpow_add₀ (by norm_num)]
      norm_num
    have hscale3 : (2 : ℝ) ^ (-((n : ℤ) + 4)) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-((n : ℤ) + 1)) := by
      rw [show -((n : ℤ) + 4) = (-3 : ℤ) + -((n : ℤ) + 1) by omega, zpow_add₀ (by norm_num)]
      norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((n : ℤ) + 1)) := zpow_pos (by norm_num) _
    rw [hrn]; rw [hrn1] at hy; linarith
  · intro n
    rw [mem_ratOpenBall_iff]
    have hcx := (dist_ratCastVec_lt_iff (zpow_pos (by norm_num) _)).mpr (hc n)
    have hrn : (r n : ℝ) = (2 : ℝ) ^ (-((n : ℤ) + 1)) := by push_cast [r]; rfl
    rw [hrn]; exact hcx.trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))

/-- There exists a sequence of rational balls that is not a fast-converging name. -/
theorem exists_not_isFastConvergingName {d : ℕ} :
    ∃ (φ : ℕ → (Fin d → ℚ) × ℚ) (x : Fin d → ℝ), ¬ IsFastConvergingName φ x :=
  ⟨fun _ ↦ (0, 0), 0, fun h ↦ lt_irrefl 0 (h.1 0).1⟩

/-- Flat natural-number list representation of a rational ball `(Fin d → ℚ) × ℚ`, storing each
coordinate and radius as `[signBit, |num|, den]`. -/
def ratBallToNatList {d : ℕ} (b : (Fin d → ℚ) × ℚ) : List ℕ :=
  (List.ofFn b.1 ++ [b.2]).flatMap fun q ↦ [if q.num < 0 then 1 else 0, q.num.natAbs, q.den]
/-- Definitional equality for `ratBallToNatList`. -/
theorem ratBallToNatList_def {d : ℕ} (b : (Fin d → ℚ) × ℚ) :
    ratBallToNatList b =
      (List.ofFn b.1 ++ [b.2]).flatMap fun q ↦
        [if q.num < 0 then 1 else 0, q.num.natAbs, q.den] := by rfl
/-- Every rational ball in dimension `d` has fixed natural-list length `3 * (d + 1)`. -/
@[simp] theorem length_ratBallToNatList {d : ℕ} (b : (Fin d → ℚ) × ℚ) :
    (ratBallToNatList b).length = 3 * (d + 1) := by
  have haux : ∀ l : List ℚ,
      (l.flatMap fun q ↦ [if q.num < 0 then 1 else 0, q.num.natAbs, q.den]).length =
        3 * l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp; omega
  rw [ratBallToNatList_def, haux, List.length_append, List.length_ofFn, List.length_singleton]

/-- Canonical binary bit-list encoding of a rational ball `(Fin d → ℚ) × ℚ` via
`encodeBinaryNatList`. -/
def encodeRatBall {d : ℕ} (b : (Fin d → ℚ) × ℚ) : List Bool :=
  encodeBinaryNatList (ratBallToNatList b)
/-- Definitional equality for `encodeRatBall`. -/
theorem encodeRatBall_def {d : ℕ} (b : (Fin d → ℚ) × ℚ) :
    encodeRatBall b = encodeBinaryNatList (ratBallToNatList b) := by rfl
/-- Canonical binary bit-list encoding of a finite query history `List ((Fin d → ℚ) × ℚ)`. -/
def encodeRatBallList {d : ℕ} (hist : List ((Fin d → ℚ) × ℚ)) : List Bool :=
  encodeBinaryNatList (hist.flatMap ratBallToNatList)
/-- Definitional equality for `encodeRatBallList`. -/
theorem encodeRatBallList_def {d : ℕ} (hist : List ((Fin d → ℚ) × ℚ)) :
    encodeRatBallList hist = encodeBinaryNatList (hist.flatMap ratBallToNatList) := by rfl

/-- Bounded-round adaptive oracle evaluation of a transition step `step` against a rational-ball
oracle `φ` on precision `n`, starting from query history `hist` with `fuel` remaining rounds. -/
def runOracleStep {d₁ d₂ : ℕ}
    (step : ℕ × List ((Fin d₁ → ℚ) × ℚ) → Bool × (((Fin d₂ → ℚ) × ℚ) × ℕ))
    (φ : ℕ → (Fin d₁ → ℚ) × ℚ) (n : ℕ) :
    ℕ → List ((Fin d₁ → ℚ) × ℚ) → Option ((Fin d₂ → ℚ) × ℚ)
  | 0, _ => none
  | fuel + 1, hist =>
    let res := step (n, hist)
    if res.1 then some res.2.1
    else runOracleStep step φ n fuel (hist ++ [φ res.2.2])
/-- Definitional equality for `runOracleStep`. -/
theorem runOracleStep_def {d₁ d₂ : ℕ}
    (step : ℕ × List ((Fin d₁ → ℚ) × ℚ) → Bool × (((Fin d₂ → ℚ) × ℚ) × ℕ))
    (φ : ℕ → (Fin d₁ → ℚ) × ℚ) (n : ℕ) (fuel : ℕ) (hist : List ((Fin d₁ → ℚ) × ℚ)) :
    runOracleStep step φ n fuel hist =
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        let res := step (n, hist)
        if res.1 then some res.2.1
        else runOracleStep step φ n fuel' (hist ++ [φ res.2.2]) := by cases fuel <;> rfl
/-- Zero-fuel evaluation of `runOracleStep` returns `none`. -/
@[simp, grind =] theorem runOracleStep_zero {d₁ d₂ : ℕ}
    (step : ℕ × List ((Fin d₁ → ℚ) × ℚ) → Bool × (((Fin d₂ → ℚ) × ℚ) × ℕ))
    (φ : ℕ → (Fin d₁ → ℚ) × ℚ) (n : ℕ) (hist : List ((Fin d₁ → ℚ) × ℚ)) :
    runOracleStep step φ n 0 hist = none := by rfl
/-- Successor-fuel unfolding of `runOracleStep`. -/
@[simp, grind =] theorem runOracleStep_succ {d₁ d₂ : ℕ}
    (step : ℕ × List ((Fin d₁ → ℚ) × ℚ) → Bool × (((Fin d₂ → ℚ) × ℚ) × ℕ))
    (φ : ℕ → (Fin d₁ → ℚ) × ℚ) (n : ℕ) (fuel : ℕ) (hist : List ((Fin d₁ → ℚ) × ℚ)) :
    runOracleStep step φ n (fuel + 1) hist =
      if (step (n, hist)).1 then some (step (n, hist)).2.1
      else runOracleStep step φ n fuel (hist ++ [φ (step (n, hist)).2.2]) := by rfl

/-- Ko (1991) polynomial-time oracle computability of a Euclidean map
$f : \mathbb{R}^{d_1} \to \mathbb{R}^{d_2}$ on $X \subseteq \mathbb{R}^{d_1}$: there exist a
polynomial $p \in \mathbb{N}[X]$ and a polynomial-time computable adaptive oracle step function
`step` (with unary precision input and unary query index output, bounded uniformly by `p.eval n`)
such that, on every $x \in X$, every fast-converging name $\varphi$ of $x$, and every precision
$n \in \mathbb{N}$, running `runOracleStep` for at most $p(n)$ rounds halts with a rational open
ball of radius $0 < r < 2^{-n}$ containing $f(x)$. -/
def IsPolyTimeComputableEuclideanFun {d₁ d₂ : ℕ} (X : Set (Fin d₁ → ℝ))
    (f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)) : Prop :=
  ∃ (p : Polynomial ℕ)
    (step : ℕ × List ((Fin d₁ → ℚ) × ℚ) → Bool × (((Fin d₂ → ℚ) × ℚ) × ℕ)),
    ComputableInPolyTime
      (encodeProdList unaryUnit (encodeRatBallList (d := d₁)))
      (encodeProdList encodeBool (encodeProdList (encodeRatBall (d := d₂)) unaryUnit))
      step ∧
    (∀ n hist, (step (n, hist)).2.2 ≤ p.eval n) ∧
    ∀ x ∈ X, ∀ φ : ℕ → (Fin d₁ → ℚ) × ℚ, IsFastConvergingName φ x → ∀ n : ℕ,
      ∃ b : (Fin d₂ → ℚ) × ℚ,
        runOracleStep step φ n (p.eval n) [] = some b ∧
        0 < b.2 ∧ (b.2 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) ∧ f x ∈ ratOpenBall b.1 b.2
/-- Definitional equality for `IsPolyTimeComputableEuclideanFun`. -/
theorem isPolyTimeComputableEuclideanFun_def {d₁ d₂ : ℕ} (X : Set (Fin d₁ → ℝ))
    (f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)) :
    IsPolyTimeComputableEuclideanFun X f =
      ∃ (p : Polynomial ℕ)
        (step : ℕ × List ((Fin d₁ → ℚ) × ℚ) → Bool × (((Fin d₂ → ℚ) × ℚ) × ℕ)),
        ComputableInPolyTime
          (encodeProdList unaryUnit (encodeRatBallList (d := d₁)))
          (encodeProdList encodeBool (encodeProdList (encodeRatBall (d := d₂)) unaryUnit))
          step ∧
        (∀ n hist, (step (n, hist)).2.2 ≤ p.eval n) ∧
        ∀ x ∈ X, ∀ φ : ℕ → (Fin d₁ → ℚ) × ℚ, IsFastConvergingName φ x → ∀ n : ℕ,
          ∃ b : (Fin d₂ → ℚ) × ℚ,
            runOracleStep step φ n (p.eval n) [] = some b ∧
            0 < b.2 ∧ (b.2 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) ∧ f x ∈ ratOpenBall b.1 b.2 := by rfl
/-- Equivalence form of `IsPolyTimeComputableEuclideanFun`. -/
theorem isPolyTimeComputableEuclideanFun_iff {d₁ d₂ : ℕ} {X : Set (Fin d₁ → ℝ)}
    {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} :
    IsPolyTimeComputableEuclideanFun X f ↔
      ∃ (p : Polynomial ℕ)
        (step : ℕ × List ((Fin d₁ → ℚ) × ℚ) → Bool × (((Fin d₂ → ℚ) × ℚ) × ℕ)),
        ComputableInPolyTime
          (encodeProdList unaryUnit (encodeRatBallList (d := d₁)))
          (encodeProdList encodeBool (encodeProdList (encodeRatBall (d := d₂)) unaryUnit))
          step ∧
        (∀ n hist, (step (n, hist)).2.2 ≤ p.eval n) ∧
        ∀ x ∈ X, ∀ φ : ℕ → (Fin d₁ → ℚ) × ℚ, IsFastConvergingName φ x → ∀ n : ℕ,
          ∃ b : (Fin d₂ → ℚ) × ℚ,
            runOracleStep step φ n (p.eval n) [] = some b ∧
            0 < b.2 ∧ (b.2 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) ∧ f x ∈ ratOpenBall b.1 b.2 := Iff.rfl
/-- Polynomial-time computability of a Euclidean function is inherited by subsets of its domain. -/
theorem IsPolyTimeComputableEuclideanFun.mono {d₁ d₂ : ℕ} {X Y : Set (Fin d₁ → ℝ)}
    {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} (hf : IsPolyTimeComputableEuclideanFun X f)
    (hYX : Y ⊆ X) : IsPolyTimeComputableEuclideanFun Y f := by
  obtain ⟨p, step, hstep, hquery, hrun⟩ := hf
  exact ⟨p, step, hstep, hquery, fun x hx ↦ hrun x (hYX hx)⟩

/-- The identity map on any subset $X \subseteq \mathbb{R}^d$ is polynomial-time oracle
computable. -/
theorem isPolyTimeComputableEuclideanFun_id {d : ℕ} (X : Set (Fin d → ℝ)) :
    IsPolyTimeComputableEuclideanFun X id := by
  let step : ℕ × List ((Fin d → ℚ) × ℚ) → Bool × (((Fin d → ℚ) × ℚ) × ℕ) :=
    fun p ↦ (decide (p.2 ≠ []), (p.2.headD (0, 1), p.1))
  refine ⟨Polynomial.X + Polynomial.C 2, step, ?_, ?_, ?_⟩
  · let ea := encodeProdList unaryUnit (encodeRatBallList (d := d))
    have hflat_step : ComputableInPolyTime (encodeRatBallList (d := d)) encodeBinaryNatList
        (fun hist : List ((Fin d → ℚ) × ℚ) ↦ hist.flatMap ratBallToNatList) :=
      ComputableInPolyTime.reencode (computableInPolyTime_id (id : List Bool → List Bool))
        (fun _ ↦ rfl)
    have hflat : ComputableInPolyTime ea encodeBinaryNatList
        (fun p : ℕ × List ((Fin d → ℚ) × ℚ) ↦ p.2.flatMap ratBallToNatList) :=
      (computableInPolyTime_snd unaryUnit (encodeRatBallList (d := d))).comp hflat_step
    have hflat_len : ComputableInPolyTime ea unaryUnit
        (fun p : ℕ × List ((Fin d → ℚ) × ℚ) ↦ (p.2.flatMap ratBallToNatList).length) :=
      hflat.comp computableInPolyTime_length_binaryNatList
    have hne : ComputableInPolyTime ea encodeBool
        (fun p : ℕ × List ((Fin d → ℚ) × ℚ) ↦ decide (p.2 ≠ [])) := by
      have heq0 : ComputableInPolyTime ea encodeBool
          (fun p : ℕ × List ((Fin d → ℚ) × ℚ) ↦
            !(decide ((p.2.flatMap ratBallToNatList).length = 0))) :=
        ((hflat_len.prodMk (computableInPolyTime_const ea unaryUnit 0)).comp
          computableInPolyTime_eq_unary).not
      refine heq0.of_eq fun p ↦ ?_
      cases h : p.2 with
      | nil => simp
      | cons b rest => simp
    have hhead : ComputableInPolyTime ea (encodeRatBall (d := d))
        (fun p : ℕ × List ((Fin d → ℚ) × ℚ) ↦ p.2.headD (0, 1)) := by
      let takeHead : ℕ × List ((Fin d → ℚ) × ℚ) → List ℕ := fun p ↦
        (List.range (3 * (d + 1))).map fun k ↦ (p.2.flatMap ratBallToNatList).getD k 0
      have htake : ComputableInPolyTime ea encodeBinaryNatList takeHead := by
        have hbound : ComputableInPolyTime ea unaryUnit (fun _ ↦ 3 * (d + 1)) :=
          computableInPolyTime_const ea unaryUnit (3 * (d + 1))
        have helem : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat
            (fun q : (ℕ × List ((Fin d → ℚ) × ℚ)) × ℕ ↦
              (q.1.2.flatMap ratBallToNatList).getD q.2 0) :=
          (((computableInPolyTime_fst ea unaryUnit).comp hflat).prodMk
            (computableInPolyTime_snd ea unaryUnit)).comp computableInPolyTime_getD_binaryNatList
        exact ComputableInPolyTime.build_binaryNatList hbound helem
      have hite : ComputableInPolyTime ea encodeBinaryNatList
          (fun p : ℕ × List ((Fin d → ℚ) × ℚ) ↦
            if decide (p.2 ≠ []) then takeHead p else ratBallToNatList (d := d) (0, 1)) :=
        hne.ite htake
          (computableInPolyTime_const ea encodeBinaryNatList (ratBallToNatList (d := d) (0, 1)))
      have hnat : ComputableInPolyTime ea encodeBinaryNatList
          (fun p : ℕ × List ((Fin d → ℚ) × ℚ) ↦ ratBallToNatList (p.2.headD (0, 1))) := by
        refine hite.of_eq fun ⟨n, l⟩ ↦ ?_
        cases l with
        | nil => simp
        | cons b rest =>
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte,
            List.headD_cons]
          refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
          · simp [takeHead, length_ratBallToNatList]
          · simp only [takeHead, List.getElem_map, List.getElem_range]
            rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hi₂, List.getElem?_eq_getElem hi₂]
            rfl
      obtain ⟨m⟩ := computableInPolyTime_iff.mp hnat
      exact computableInPolyTime_iff.mpr
        ⟨{ m with outputsFun := fun p ↦ by simpa [encodeRatBall_def] using m.outputsFun p }⟩
    have hfst : ComputableInPolyTime ea unaryUnit Prod.fst :=
      computableInPolyTime_fst unaryUnit (encodeRatBallList (d := d))
    exact hne.prodMk (hhead.prodMk hfst)
  · intro n hist; simp [step]
  · intro x _ φ hφ n
    refine ⟨φ n, ?_, (hφ.1 n).1, (hφ.1 n).2, hφ.2.2 n⟩
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      show n + 2 = (n + 1) + 1 by omega, runOracleStep_succ]
    simp [step]

private lemma runOracleStep_depends_on_finite_prefix {d₁ d₂ : ℕ}
    (step : ℕ × List ((Fin d₁ → ℚ) × ℚ) → Bool × (((Fin d₂ → ℚ) × ℚ) × ℕ))
    (φ : ℕ → (Fin d₁ → ℚ) × ℚ) (n : ℕ) :
    ∀ (fuel : ℕ) (hist : List ((Fin d₁ → ℚ) × ℚ)),
      ∃ M : ℕ, ∀ ψ : ℕ → (Fin d₁ → ℚ) × ℚ, (∀ k ≤ M, ψ k = φ k) →
        runOracleStep step ψ n fuel hist = runOracleStep step φ n fuel hist
  | 0, _ => ⟨0, fun _ _ ↦ rfl⟩
  | fuel + 1, hist => by
    by_cases hhalt : (step (n, hist)).1 = true
    · exact ⟨0, fun _ _ ↦ by simp [hhalt]⟩
    · have hfalse : (step (n, hist)).1 = false := Bool.eq_false_iff.mpr hhalt
      let k₀ := (step (n, hist)).2.2
      obtain ⟨M', hM'⟩ := runOracleStep_depends_on_finite_prefix step φ n fuel (hist ++ [φ k₀])
      refine ⟨max k₀ M', fun ψ hψ ↦ ?_⟩
      simp only [runOracleStep_succ, hfalse, Bool.false_eq_true, ↓reduceIte]
      have hk₀ : ψ k₀ = φ k₀ := hψ k₀ (le_max_left _ _)
      rw [show (step (n, hist)).2.2 = k₀ from rfl, hk₀]
      exact hM' ψ fun k hk ↦ hψ k (hk.trans (le_max_right _ _))

/-- Every polynomial-time oracle computable Euclidean function is continuous on its domain. -/
theorem IsPolyTimeComputableEuclideanFun.continuousOn {d₁ d₂ : ℕ} {X : Set (Fin d₁ → ℝ)}
    {f : (Fin d₁ → ℝ) → (Fin d₂ → ℝ)} (hf : IsPolyTimeComputableEuclideanFun X f) :
    ContinuousOn f X := by
  classical
  obtain ⟨p, step, _, _, hrun⟩ := hf
  rw [Metric.continuousOn_iff]
  intro x hxX ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) < ε / 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, by simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using hn⟩
  obtain ⟨φ, hφ⟩ := exists_isFastConvergingName x
  obtain ⟨b, hb_run, _, hb_lt, hb_mem⟩ := hrun x hxX φ hφ n
  obtain ⟨M, hM⟩ := runOracleStep_depends_on_finite_prefix step φ n (p.eval n) []
  have hopen : IsOpen (ratOpenBall (φ M).1 (φ M).2) := isOpen_ratOpenBall _ _
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen x (hφ.2.2 M)
  refine ⟨δ, hδ_pos, fun y hyX hyx ↦ ?_⟩
  have hyM : y ∈ ratOpenBall (φ M).1 (φ M).2 := hδ_sub (Metric.mem_ball.mpr hyx)
  obtain ⟨δy, hδy_pos, hδy_sub⟩ := Metric.isOpen_iff.mp hopen y hyM
  obtain ⟨ψ₀, hψ₀⟩ := exists_isFastConvergingName y
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ) ^ (-(N : ℤ)) < δy / 2 := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδy_pos) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨N, by simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using hN⟩
  let ψ : ℕ → (Fin d₁ → ℚ) × ℚ := fun k ↦ if k ≤ M then φ k else ψ₀ (k + N)
  have hψ_name : IsFastConvergingName ψ y := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hk : k ≤ M
      · simp only [ψ, hk, ↓reduceIte]; exact hφ.1 k
      · simp only [ψ, hk, ↓reduceIte]
        exact ⟨(hψ₀.1 (k + N)).1, (hψ₀.1 (k + N)).2.trans_le
          (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
    · intro k
      by_cases hk1 : k + 1 ≤ M
      · have hk : k ≤ M := by omega
        simp only [ψ, hk1, hk, ↓reduceIte]; exact hφ.2.1 k
      · by_cases hk : k ≤ M
        · have hkM : k = M := by omega
          subst hkM
          simp only [ψ, hk1, le_refl, ↓reduceIte]
          intro z hz
          apply hδy_sub
          rw [Metric.mem_ball]
          have h1 : dist z (ratCastVec (ψ₀ (k + 1 + N)).1) <
              (2 : ℝ) ^ (-((k + 1 + N : ℕ) : ℤ)) :=
            (mem_ratOpenBall_iff.mp hz).trans (hψ₀.1 (k + 1 + N)).2
          have h2 : dist y (ratCastVec (ψ₀ (k + 1 + N)).1) <
              (2 : ℝ) ^ (-((k + 1 + N : ℕ) : ℤ)) :=
            (mem_ratOpenBall_iff.mp (hψ₀.2.2 (k + 1 + N))).trans (hψ₀.1 (k + 1 + N)).2
          have hleN : (2 : ℝ) ^ (-((k + 1 + N : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          calc
            dist z y ≤ dist z (ratCastVec (ψ₀ (k + 1 + N)).1) +
                dist (ratCastVec (ψ₀ (k + 1 + N)).1) y := dist_triangle _ _ _
            _ = dist z (ratCastVec (ψ₀ (k + 1 + N)).1) +
                dist y (ratCastVec (ψ₀ (k + 1 + N)).1) := by rw [dist_comm y]
            _ < δy := by linarith
        · simp only [ψ, hk1, hk, ↓reduceIte]
          rw [show k + 1 + N = (k + N) + 1 by omega]; exact hψ₀.2.1 (k + N)
    · intro k
      by_cases hk : k ≤ M
      · simp only [ψ, hk, ↓reduceIte]; exact hφ.antitone_ratOpenBall hk hyM
      · simp only [ψ, hk, ↓reduceIte]; exact hψ₀.2.2 (k + N)
  obtain ⟨b', hb'_run, _, _, hb'_mem⟩ := hrun y hyX ψ hψ_name n
  have hsame : runOracleStep step ψ n (p.eval n) [] = runOracleStep step φ n (p.eval n) [] :=
    hM ψ fun k hk ↦ by simp [ψ, hk]
  rw [hsame, hb_run] at hb'_run
  have hbeq : b' = b := Option.some.inj hb'_run.symm
  rw [hbeq] at hb'_mem
  calc
    dist (f y) (f x) ≤ dist (f y) (ratCastVec b.1) + dist (ratCastVec b.1) (f x) :=
      dist_triangle _ _ _
    _ = dist (f y) (ratCastVec b.1) + dist (f x) (ratCastVec b.1) := by rw [dist_comm (f x)]
    _ < (b.2 : ℝ) + (b.2 : ℝ) := add_lt_add (mem_ratOpenBall_iff.mp hb'_mem)
        (mem_ratOpenBall_iff.mp hb_mem)
    _ < ε := by linarith

/-- Negative non-tautology witness: there exists a total Euclidean function that is not
polynomial-time oracle computable. -/
theorem exists_not_isPolyTimeComputableEuclideanFun :
    ∃ f : (Fin 1 → ℝ) → (Fin 1 → ℝ), ¬ IsPolyTimeComputableEuclideanFun Set.univ f := by
  classical
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ if x 0 = 0 then 0 else 1
  refine ⟨f, fun hf ↦ ?_⟩
  have hcont : ContinuousOn f Set.univ := hf.continuousOn
  rw [Metric.continuousOn_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont 0 (Set.mem_univ _) (1 / 2) (by norm_num)
  let y : Fin 1 → ℝ := fun _ ↦ δ / 2
  have hy : dist y 0 < δ := by
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    simp only [y, abs_of_pos (half_pos hδ)]; linarith
  have hfy := hball y (Set.mem_univ _) hy
  have hne : y 0 ≠ 0 := ne_of_gt (half_pos hδ)
  have hge : 1 ≤ dist (f y) (f 0) :=
    (show (1 : ℝ) = dist (f y 0) (f 0 0) by simp [f, hne]).trans_le (dist_le_pi_dist (f y) (f 0) 0)
  linarith

end PolyTimeEuclidean

/-! ### Computable closed sets, computable compact sets, and plottability -/

section ComputableClosedAndCompactSets

/-- A closed set $A \subseteq \mathbb{R}^d$ is computably enumerable (c.e.) closed if the set of
positive-radius rational open balls meeting $A$ is computably enumerable. -/
def IsCEClosed {d : ℕ} (A : Set (Fin d → ℝ)) : Prop :=
  IsClosed A ∧ REPred fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ A).Nonempty
/-- Definitional equality for `IsCEClosed`. -/
theorem isCEClosed_def {d : ℕ} (A : Set (Fin d → ℝ)) :
    IsCEClosed A =
      (IsClosed A ∧
        REPred fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ A).Nonempty) := by rfl
/-- Equivalence form of `IsCEClosed`. -/
@[simp, grind =] theorem isCEClosed_iff {d : ℕ} {A : Set (Fin d → ℝ)} :
    IsCEClosed A ↔
      IsClosed A ∧
        REPred fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ A).Nonempty := Iff.rfl

/-- A closed set $A \subseteq \mathbb{R}^d$ is co-computably enumerable (co-c.e.) closed if the set
of positive-radius rational closed balls disjoint from $A$ is computably enumerable. -/
def IsCoCEClosed {d : ℕ} (A : Set (Fin d → ℝ)) : Prop :=
  IsClosed A ∧ REPred fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) A
/-- Definitional equality for `IsCoCEClosed`. -/
theorem isCoCEClosed_def {d : ℕ} (A : Set (Fin d → ℝ)) :
    IsCoCEClosed A =
      (IsClosed A ∧
        REPred fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) A) := by rfl
/-- Equivalence form of `IsCoCEClosed`. -/
@[simp, grind =] theorem isCoCEClosed_iff {d : ℕ} {A : Set (Fin d → ℝ)} :
    IsCoCEClosed A ↔
      IsClosed A ∧
        REPred fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) A := Iff.rfl

/-- A closed set $A \subseteq \mathbb{R}^d$ is computable closed if it is both c.e. closed and
co-c.e. closed (Weihrauch Def. 5.1.1; Brattka–Presser). -/
def IsComputableClosed {d : ℕ} (A : Set (Fin d → ℝ)) : Prop := IsCEClosed A ∧ IsCoCEClosed A
/-- Definitional equality for `IsComputableClosed`. -/
theorem isComputableClosed_def {d : ℕ} (A : Set (Fin d → ℝ)) :
    IsComputableClosed A = (IsCEClosed A ∧ IsCoCEClosed A) := by rfl
/-- Equivalence form of `IsComputableClosed`. -/
@[simp, grind =] theorem isComputableClosed_iff {d : ℕ} {A : Set (Fin d → ℝ)} :
    IsComputableClosed A ↔ IsCEClosed A ∧ IsCoCEClosed A := Iff.rfl

/-- A set $K \subseteq \mathbb{R}^d$ is computable compact if it is computable closed and bounded
inside some open ball `Metric.ball 0 L` of natural-number radius. -/
def IsComputableCompact {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  IsComputableClosed K ∧ ∃ L : ℕ, K ⊆ Metric.ball 0 (L : ℝ)
/-- Definitional equality for `IsComputableCompact`. -/
theorem isComputableCompact_def {d : ℕ} (K : Set (Fin d → ℝ)) :
    IsComputableCompact K = (IsComputableClosed K ∧ ∃ L : ℕ, K ⊆ Metric.ball 0 (L : ℝ)) := by rfl
/-- Equivalence form of `IsComputableCompact`. -/
@[simp, grind =] theorem isComputableCompact_iff {d : ℕ} {K : Set (Fin d → ℝ)} :
    IsComputableCompact K ↔ IsComputableClosed K ∧ ∃ L : ℕ, K ⊆ Metric.ball 0 (L : ℝ) := Iff.rfl

/-- A closed set $A \subseteq \mathbb{R}^d$ is plottable if there is a computable pixel-decider
$f : \mathbb{N} \times \mathbb{Z}^d \to \mathrm{Bool}$ that returns `true` whenever the
$2^{-n}$-ball around $z / 2^n$ meets $A$ and returns `false` whenever the $2 \cdot 2^{-n}$-ball
around $z / 2^n$ is disjoint from $A$. -/
def IsPlottable {d : ℕ} (A : Set (Fin d → ℝ)) : Prop :=
  IsClosed A ∧ ∃ f : ℕ × (Fin d → ℤ) → Bool, Computable f ∧
    ∀ (n : ℕ) (z : Fin d → ℤ),
      ((ratOpenBall (fun i ↦ (z i : ℚ) / 2 ^ n) (1 / 2 ^ n) ∩ A).Nonempty → f (n, z) = true) ∧
      (Disjoint (ratOpenBall (fun i ↦ (z i : ℚ) / 2 ^ n) (2 / 2 ^ n)) A → f (n, z) = false)
/-- Definitional equality for `IsPlottable`. -/
theorem isPlottable_def {d : ℕ} (A : Set (Fin d → ℝ)) :
    IsPlottable A =
      (IsClosed A ∧ ∃ f : ℕ × (Fin d → ℤ) → Bool, Computable f ∧
        ∀ (n : ℕ) (z : Fin d → ℤ),
          ((ratOpenBall (fun i ↦ (z i : ℚ) / 2 ^ n) (1 / 2 ^ n) ∩ A).Nonempty →
            f (n, z) = true) ∧
          (Disjoint (ratOpenBall (fun i ↦ (z i : ℚ) / 2 ^ n) (2 / 2 ^ n)) A →
            f (n, z) = false)) := by rfl
/-- Equivalence form of `IsPlottable`. -/
@[simp, grind =] theorem isPlottable_iff {d : ℕ} {A : Set (Fin d → ℝ)} :
    IsPlottable A ↔
      IsClosed A ∧ ∃ f : ℕ × (Fin d → ℤ) → Bool, Computable f ∧
        ∀ (n : ℕ) (z : Fin d → ℤ),
          ((ratOpenBall (fun i ↦ (z i : ℚ) / 2 ^ n) (1 / 2 ^ n) ∩ A).Nonempty →
            f (n, z) = true) ∧
          (Disjoint (ratOpenBall (fun i ↦ (z i : ℚ) / 2 ^ n) (2 / 2 ^ n)) A →
            f (n, z) = false) := Iff.rfl

/-- Every computable compact set in $\mathbb{R}^d$ is compact. -/
theorem IsComputableCompact.isCompact {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsComputableCompact K) : IsCompact K := by
  obtain ⟨⟨⟨hclosed, _⟩, _⟩, L, hL⟩ := hK
  exact (isCompact_closedBall (0 : Fin d → ℝ) (L : ℝ)).of_isClosed_subset hclosed
    (hL.trans Metric.ball_subset_closedBall)

private lemma computablePred_preimage {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {f : α → β} (hP : ComputablePred P) (hf : Computable f) :
    ComputablePred (P ∘ f) := by
  classical
  exact computablePred_iff_computable_decide.mpr
    ((computablePred_iff_computable_decide.mp hP).comp hf)

private lemma computablePred_rat_pos {d : ℕ} :
    ComputablePred fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 :=
  computablePred_preimage (P := fun q : ℚ × ℚ ↦ q.1 < q.2)
    computablePred_rat_lt (Computable.pair (Computable.const 0) Computable.snd)

/-- The empty set in $\mathbb{R}^d$ is c.e. closed. -/
theorem isCEClosed_empty {d : ℕ} : IsCEClosed (∅ : Set (Fin d → ℝ)) := by
  refine ⟨isClosed_empty, ?_⟩
  have hEq : (fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ ∅).Nonempty) =
      Function.const _ False := funext fun _ ↦ by simp
  rw [hEq]; exact PaperLib.REPred.false
/-- The empty set in $\mathbb{R}^d$ is co-c.e. closed. -/
theorem isCoCEClosed_empty {d : ℕ} : IsCoCEClosed (∅ : Set (Fin d → ℝ)) := by
  refine ⟨isClosed_empty, ?_⟩
  have hEq : (fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) ∅) =
      fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 := funext fun _ ↦ by simp
  rw [hEq]; exact computablePred_rat_pos.to_re
/-- The empty set in $\mathbb{R}^d$ is computable closed. -/
theorem isComputableClosed_empty {d : ℕ} : IsComputableClosed (∅ : Set (Fin d → ℝ)) :=
  ⟨isCEClosed_empty, isCoCEClosed_empty⟩
/-- The empty set in $\mathbb{R}^d$ is computable compact. -/
theorem isComputableCompact_empty {d : ℕ} : IsComputableCompact (∅ : Set (Fin d → ℝ)) :=
  ⟨isComputableClosed_empty, ⟨0, Set.empty_subset _⟩⟩

/-- The full space $\mathbb{R}^d$ is c.e. closed. -/
theorem isCEClosed_univ {d : ℕ} : IsCEClosed (Set.univ : Set (Fin d → ℝ)) := by
  refine ⟨isClosed_univ, ?_⟩
  have hEq : (fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ Set.univ).Nonempty) =
      fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 :=
    funext fun p ↦ by rw [Set.inter_univ, ratOpenBall_nonempty_iff, and_self]
  rw [hEq]; exact computablePred_rat_pos.to_re
/-- The full space $\mathbb{R}^d$ is co-c.e. closed. -/
theorem isCoCEClosed_univ {d : ℕ} : IsCoCEClosed (Set.univ : Set (Fin d → ℝ)) := by
  refine ⟨isClosed_univ, ?_⟩
  have hEq : (fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) Set.univ) =
      Function.const _ False := funext fun p ↦ by
    simp only [Set.disjoint_univ, Function.const_apply, eq_iff_iff, iff_false, not_and]
    intro hr hne
    have hne' : (ratClosedBall p.1 p.2).Nonempty := ratClosedBall_nonempty_iff.mpr hr.le
    rw [hne] at hne'; exact Set.not_nonempty_empty hne'
  rw [hEq]; exact PaperLib.REPred.false
/-- The full space $\mathbb{R}^d$ is computable closed. -/
theorem isComputableClosed_univ {d : ℕ} : IsComputableClosed (Set.univ : Set (Fin d → ℝ)) :=
  ⟨isCEClosed_univ, isCoCEClosed_univ⟩

/-- The union of two c.e. closed sets is c.e. closed. -/
theorem IsCEClosed.union {d : ℕ} {A B : Set (Fin d → ℝ)} (hA : IsCEClosed A) (hB : IsCEClosed B) :
    IsCEClosed (A ∪ B) := by
  refine ⟨hA.1.union hB.1, ?_⟩
  have hEq : (fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ (A ∪ B)).Nonempty) =
      fun p : (Fin d → ℚ) × ℚ ↦
        (0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ A).Nonempty) ∨
        (0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ B).Nonempty) :=
    funext fun p ↦ by rw [Set.inter_union_distrib_left, Set.union_nonempty, and_or_left]
  rw [hEq]; exact hA.2.or hB.2
/-- The union of two co-c.e. closed sets is co-c.e. closed. -/
theorem IsCoCEClosed.union {d : ℕ} {A B : Set (Fin d → ℝ)} (hA : IsCoCEClosed A)
    (hB : IsCoCEClosed B) : IsCoCEClosed (A ∪ B) := by
  refine ⟨hA.1.union hB.1, ?_⟩
  have hEq : (fun p : (Fin d → ℚ) × ℚ ↦ 0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) (A ∪ B)) =
      fun p : (Fin d → ℚ) × ℚ ↦
        (0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) A) ∧
        (0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) B) := funext fun p ↦ by
    rw [Set.disjoint_union_right]
    exact propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [hEq]; exact hA.2.and hB.2
/-- The union of two computable closed sets is computable closed. -/
theorem IsComputableClosed.union {d : ℕ} {A B : Set (Fin d → ℝ)} (hA : IsComputableClosed A)
    (hB : IsComputableClosed B) : IsComputableClosed (A ∪ B) := ⟨hA.1.union hB.1, hA.2.union hB.2⟩
/-- The union of two computable compact sets is computable compact. -/
theorem IsComputableCompact.union {d : ℕ} {K₁ K₂ : Set (Fin d → ℝ)}
    (hK₁ : IsComputableCompact K₁) (hK₂ : IsComputableCompact K₂) :
    IsComputableCompact (K₁ ∪ K₂) := by
  obtain ⟨hc₁, L₁, hL₁⟩ := hK₁
  obtain ⟨hc₂, L₂, hL₂⟩ := hK₂
  exact ⟨hc₁.union hc₂, max L₁ L₂, Set.union_subset
    (hL₁.trans (Metric.ball_subset_ball (by exact_mod_cast le_max_left L₁ L₂)))
    (hL₂.trans (Metric.ball_subset_ball (by exact_mod_cast le_max_right L₁ L₂)))⟩

private lemma openBall_inter_closedBox_nonempty_iff {d : ℕ} {q a b : Fin d → ℚ} {r : ℚ}
    (hr : 0 < r) :
    (ratOpenBall q r ∩ ratClosedBox a b).Nonempty ↔
      ∀ i : Fin d, a i ≤ b i ∧ q i - r < b i ∧ a i < q i + r := by
  constructor
  · rintro ⟨x, hxb, hxB⟩ i
    have h1 := abs_lt.mp ((mem_ratOpenBall_iff_forall hr).mp hxb i)
    have h2 := mem_ratClosedBox_iff.mp hxB i
    exact ⟨by exact_mod_cast h2.1.trans h2.2,
      by exact_mod_cast (show ((q i - r : ℚ) : ℝ) < (b i : ℝ) by push_cast; linarith),
      by exact_mod_cast (show (a i : ℝ) < ((q i + r : ℚ) : ℝ) by push_cast; linarith)⟩
  · intro h
    let x : Fin d → ℝ := fun i ↦
      if (q i : ℝ) - (r : ℝ) < (a i : ℝ) then (a i : ℝ)
      else ((q i : ℝ) - (r : ℝ) + min ((q i : ℝ) + (r : ℝ)) (b i : ℝ)) / 2
    refine ⟨x, (mem_ratOpenBall_iff_forall hr).mpr fun i ↦ ?_, mem_ratClosedBox_iff.mpr fun i ↦ ?_⟩
    · have ⟨_, hqb, haq⟩ := h i
      have hqbR : (q i : ℝ) - (r : ℝ) < (b i : ℝ) := by exact_mod_cast hqb
      have haqR : (a i : ℝ) < (q i : ℝ) + (r : ℝ) := by exact_mod_cast haq
      have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      dsimp only [x]; split_ifs with hlt
      · rw [abs_lt]; constructor <;> linarith
      · have hmin := lt_min (show (q i : ℝ) - (r : ℝ) < (q i : ℝ) + (r : ℝ) by linarith) hqbR
        have hmin_le : min ((q i : ℝ) + (r : ℝ)) (b i : ℝ) ≤ (q i : ℝ) + (r : ℝ) := min_le_left _ _
        rw [abs_lt]; constructor <;> linarith
    · have ⟨hab, hqb, _⟩ := h i
      have habR : (a i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hab
      have hqbR : (q i : ℝ) - (r : ℝ) < (b i : ℝ) := by exact_mod_cast hqb
      have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      dsimp only [x]; split_ifs with hlt
      · exact ⟨le_rfl, habR⟩
      · have hmin := lt_min (show (q i : ℝ) - (r : ℝ) < (q i : ℝ) + (r : ℝ) by linarith) hqbR
        have hmin_le : min ((q i : ℝ) + (r : ℝ)) (b i : ℝ) ≤ (b i : ℝ) := min_le_right _ _
        constructor <;> linarith

private lemma closedBall_inter_closedBox_nonempty_iff {d : ℕ} {q a b : Fin d → ℚ} {r : ℚ}
    (hr : 0 ≤ r) :
    (ratClosedBall q r ∩ ratClosedBox a b).Nonempty ↔
      ∀ i : Fin d, a i ≤ b i ∧ q i - r ≤ b i ∧ a i ≤ q i + r := by
  constructor
  · rintro ⟨x, hxb, hxB⟩ i
    have h1 := abs_le.mp ((mem_ratClosedBall_iff_forall hr).mp hxb i)
    have h2 := mem_ratClosedBox_iff.mp hxB i
    exact ⟨by exact_mod_cast h2.1.trans h2.2,
      by exact_mod_cast (show ((q i - r : ℚ) : ℝ) ≤ (b i : ℝ) by push_cast; linarith),
      by exact_mod_cast (show (a i : ℝ) ≤ ((q i + r : ℚ) : ℝ) by push_cast; linarith)⟩
  · intro h
    let x : Fin d → ℝ := fun i ↦ max ((q i : ℝ) - (r : ℝ)) (a i : ℝ)
    refine ⟨x, (mem_ratClosedBall_iff_forall hr).mpr fun i ↦ ?_,
      mem_ratClosedBox_iff.mpr fun i ↦ ?_⟩
    · have ⟨_, _, haq⟩ := h i
      have haqR : (a i : ℝ) ≤ (q i : ℝ) + (r : ℝ) := by exact_mod_cast haq
      have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [abs_le]; dsimp only [x]
      exact ⟨by linarith [le_max_left ((q i : ℝ) - (r : ℝ)) (a i : ℝ)],
        by linarith [max_le (show (q i : ℝ) - (r : ℝ) ≤ (q i : ℝ) + (r : ℝ) by linarith) haqR]⟩
    · have ⟨hab, hqb, _⟩ := h i
      have habR : (a i : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hab
      have hqbR : (q i : ℝ) - (r : ℝ) ≤ (b i : ℝ) := by exact_mod_cast hqb
      dsimp only [x]; exact ⟨le_max_right _ _, max_le hqbR habR⟩

private lemma computable_fin_eval_rat {d : ℕ} (i : Fin d) :
    Computable (fun q : Fin d → ℚ ↦ q i) :=
  (Primrec.fin_app.comp Primrec.id (Primrec.const i)).to_comp

private lemma computablePred_forall_fin {α : Type*} [Primcodable α] {d : ℕ}
    {P : Fin d → α → Prop} (hP : ∀ i : Fin d, ComputablePred (P i)) :
    ComputablePred fun a : α ↦ ∀ i : Fin d, P i a := by
  have hfin : ∀ s : Finset (Fin d), ComputablePred fun a : α ↦ ∀ i ∈ s, P i a := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have hEq : (fun a : α ↦ ∀ i ∈ (∅ : Finset (Fin d)), P i a) = fun _ ↦ True :=
        funext fun _ ↦ by simp
      rw [hEq]; exact PaperLib.ComputablePred.univ
    | @insert j s _ ih =>
      have hEq : (fun a : α ↦ ∀ i ∈ insert j s, P i a) = fun a : α ↦ P j a ∧ ∀ i ∈ s, P i a :=
        funext fun _ ↦ by simp
      rw [hEq]; exact (hP j).and ih
  have hEq : (fun a : α ↦ ∀ i : Fin d, P i a) =
      fun a : α ↦ ∀ i ∈ (Finset.univ : Finset (Fin d)), P i a := funext fun _ ↦ by simp
  rw [hEq]; exact hfin Finset.univ

/-- Every rational closed box in $\mathbb{R}^d$ is computable closed. -/
theorem isComputableClosed_ratClosedBox {d : ℕ} (a b : Fin d → ℚ) :
    IsComputableClosed (ratClosedBox a b) := by
  refine ⟨⟨isClosed_ratClosedBox a b, ?_⟩, ⟨isClosed_ratClosedBox a b, ?_⟩⟩
  · have hEq : (fun p : (Fin d → ℚ) × ℚ ↦
        0 < p.2 ∧ (ratOpenBall p.1 p.2 ∩ ratClosedBox a b).Nonempty) =
        fun p : (Fin d → ℚ) × ℚ ↦
          0 < p.2 ∧ ∀ i : Fin d, a i ≤ b i ∧ p.1 i - p.2 < b i ∧ a i < p.1 i + p.2 :=
      funext fun p ↦ propext
        ⟨fun ⟨hr, hne⟩ ↦ ⟨hr, (openBall_inter_closedBox_nonempty_iff hr).mp hne⟩,
         fun ⟨hr, hall⟩ ↦ ⟨hr, (openBall_inter_closedBox_nonempty_iff hr).mpr hall⟩⟩
    rw [hEq]
    refine (computablePred_rat_pos.and (computablePred_forall_fin fun i ↦ ?_)).to_re
    have hqi : Computable (fun p : (Fin d → ℚ) × ℚ ↦ p.1 i) :=
      (computable_fin_eval_rat i).comp Computable.fst
    have h1 : ComputablePred (fun _ : (Fin d → ℚ) × ℚ ↦ a i ≤ b i) :=
      computablePred_preimage (P := fun q : ℚ × ℚ ↦ q.1 ≤ q.2)
        computablePred_rat_le (Computable.const (a i, b i))
    have h2 : ComputablePred (fun p : (Fin d → ℚ) × ℚ ↦ p.1 i - p.2 < b i) :=
      computablePred_preimage computablePred_rat_lt
        (Computable.pair (computable_rat_sub.comp hqi Computable.snd) (Computable.const (b i)))
    have h3 : ComputablePred (fun p : (Fin d → ℚ) × ℚ ↦ a i < p.1 i + p.2) :=
      computablePred_preimage (P := fun q : ℚ × ℚ ↦ q.1 < q.2) computablePred_rat_lt
        (Computable.pair (Computable.const (a i)) (computable_rat_add.comp hqi Computable.snd))
    exact h1.and (h2.and h3)
  · have hEq : (fun p : (Fin d → ℚ) × ℚ ↦
        0 < p.2 ∧ Disjoint (ratClosedBall p.1 p.2) (ratClosedBox a b)) =
        fun p : (Fin d → ℚ) × ℚ ↦
          0 < p.2 ∧ ¬ ∀ i : Fin d, a i ≤ b i ∧ p.1 i - p.2 ≤ b i ∧ a i ≤ p.1 i + p.2 :=
      funext fun p ↦ by
        rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
        exact propext
          ⟨fun ⟨hr, hne⟩ ↦ ⟨hr, fun hall ↦
            hne ((closedBall_inter_closedBox_nonempty_iff hr.le).mpr hall)⟩,
           fun ⟨hr, hnot⟩ ↦ ⟨hr, fun hne ↦
            hnot ((closedBall_inter_closedBox_nonempty_iff hr.le).mp hne)⟩⟩
    rw [hEq]
    refine (computablePred_rat_pos.and (computablePred_forall_fin fun i ↦ ?_).not).to_re
    have hqi : Computable (fun p : (Fin d → ℚ) × ℚ ↦ p.1 i) :=
      (computable_fin_eval_rat i).comp Computable.fst
    have h1 : ComputablePred (fun _ : (Fin d → ℚ) × ℚ ↦ a i ≤ b i) :=
      computablePred_preimage (P := fun q : ℚ × ℚ ↦ q.1 ≤ q.2)
        computablePred_rat_le (Computable.const (a i, b i))
    have h2 : ComputablePred (fun p : (Fin d → ℚ) × ℚ ↦ p.1 i - p.2 ≤ b i) :=
      computablePred_preimage computablePred_rat_le
        (Computable.pair (computable_rat_sub.comp hqi Computable.snd) (Computable.const (b i)))
    have h3 : ComputablePred (fun p : (Fin d → ℚ) × ℚ ↦ a i ≤ p.1 i + p.2) :=
      computablePred_preimage (P := fun q : ℚ × ℚ ↦ q.1 ≤ q.2) computablePred_rat_le
        (Computable.pair (Computable.const (a i)) (computable_rat_add.comp hqi Computable.snd))
    exact h1.and (h2.and h3)

/-- Every rational closed box in $\mathbb{R}^d$ is computable compact. -/
theorem isComputableCompact_ratClosedBox {d : ℕ} (a b : Fin d → ℚ) :
    IsComputableCompact (ratClosedBox a b) :=
  ⟨isComputableClosed_ratClosedBox a b, ratClosedBox_subset_ball a b⟩

private lemma primrec₂_fin_cons {β : Type*} [Primcodable β] {n : ℕ} :
    Primrec₂ (fun (b : β) (v : Fin n → β) ↦ Fin.cons (α := fun _ ↦ β) b v) := by
  refine Primrec.fin_curry.mpr ?_
  have hswap : Primrec₂ (fun (i : Fin (n + 1)) (p : β × (Fin n → β)) ↦
      Fin.cons (α := fun _ ↦ β) p.1 p.2 i) := by
    refine Primrec.fin_curry₁.mpr fun i ↦ ?_
    refine Fin.cases ?_ ?_ i
    · simpa using (Primrec.fst : Primrec (fun p : β × (Fin n → β) ↦ p.1))
    · intro j; simpa using Primrec.fin_app.comp Primrec.snd (Primrec.const j)
  exact hswap.comp Primrec.snd Primrec.fst

private lemma computable_fin_pi {α β : Type*} [Primcodable α] [Primcodable β] {d : ℕ}
    {g : α → Fin d → β} (hg : ∀ i : Fin d, Computable (fun a ↦ g a i)) : Computable g := by
  induction d with
  | zero =>
    have hEq : g = fun _ ↦ Fin.elim0 := funext fun _ ↦ funext fun i ↦ Fin.elim0 i
    rw [hEq]; exact Computable.const Fin.elim0
  | succ n ih =>
    have hhead : Computable (fun a ↦ g a 0) := hg 0
    have htail : Computable (fun a (i : Fin n) ↦ g a i.succ) := ih fun i ↦ hg i.succ
    have hEq : g = fun a ↦ Fin.cons (α := fun _ ↦ β) (g a 0) (fun i : Fin n ↦ g a i.succ) :=
      funext fun a ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
    rw [hEq]
    exact Primrec₂.to_comp (primrec₂_fin_cons (β := β) (n := n)) |>.comp hhead htail

/-- Every computable closed set in $\mathbb{R}^d$ is plottable. -/
theorem IsComputableClosed.isPlottable {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : IsComputableClosed A) : IsPlottable A := by
  refine ⟨hA.1.1, ?_⟩
  let center : ℕ × (Fin d → ℤ) → Fin d → ℚ := fun p i ↦ (p.2 i : ℚ) / (2 : ℚ) ^ p.1
  have hpow : Computable (fun p : ℕ × (Fin d → ℤ) ↦ (2 : ℚ) ^ p.1) :=
    computable_rat_pow.comp (Computable.const 2) Computable.fst
  have hcenter : Computable center := computable_fin_pi fun i ↦
    computable_rat_div.comp (computable_rat_ofInt.comp
      ((Primrec.fin_app.comp Primrec.snd (Primrec.const i)).to_comp)) hpow
  have hr1 : Computable (fun p : ℕ × (Fin d → ℤ) ↦ (1 : ℚ) / (2 : ℚ) ^ p.1) :=
    computable_rat_div.comp (Computable.const 1) hpow
  have hr2 : Computable (fun p : ℕ × (Fin d → ℤ) ↦ (2 : ℚ) / (2 : ℚ) ^ p.1) :=
    computable_rat_div.comp (Computable.const 2) hpow
  let H₁ : ℕ × (Fin d → ℤ) → Prop := fun p ↦
    0 < (2 : ℚ) / (2 : ℚ) ^ p.1 ∧ (ratOpenBall (center p) ((2 : ℚ) / (2 : ℚ) ^ p.1) ∩ A).Nonempty
  let H₂ : ℕ × (Fin d → ℤ) → Prop := fun p ↦
    0 < (1 : ℚ) / (2 : ℚ) ^ p.1 ∧ Disjoint (ratClosedBall (center p) ((1 : ℚ) / (2 : ℚ) ^ p.1)) A
  have hH₁ : REPred H₁ := PaperLib.REPred.preimage (Computable.pair hcenter hr2) hA.1.2
  have hH₂ : REPred H₂ := PaperLib.REPred.preimage (Computable.pair hcenter hr1) hA.2.2
  let R : ℕ × (Fin d → ℤ) → Bool → Prop := fun p b ↦ (b = true ∧ H₁ p) ∨ (b = false ∧ H₂ p)
  have hR : REPred fun q : (ℕ × (Fin d → ℤ)) × Bool ↦ R q.1 q.2 := by
    have htrue : REPred (fun q : (ℕ × (Fin d → ℤ)) × Bool ↦ q.2 = true) :=
      (Primrec.eq.comp Primrec.snd (Primrec.const true)).computablePred.to_re
    have hfalse : REPred (fun q : (ℕ × (Fin d → ℤ)) × Bool ↦ q.2 = false) :=
      (Primrec.eq.comp Primrec.snd (Primrec.const false)).computablePred.to_re
    exact (htrue.and (PaperLib.REPred.preimage Computable.fst hH₁)).or
      (hfalse.and (PaperLib.REPred.preimage Computable.fst hH₂))
  obtain ⟨sel, hsel_rec, hsel_sound, hsel_dom⟩ :=
    PaperLib.REPred.exists_partrec_selector (R := R) hR
  have htot : ∀ p : ℕ × (Fin d → ℤ), (sel p).Dom := fun p ↦ by
    rw [hsel_dom]
    by_cases hhit : (ratOpenBall (center p) ((2 : ℚ) / (2 : ℚ) ^ p.1) ∩ A).Nonempty
    · exact ⟨true, Or.inl ⟨rfl, by positivity, hhit⟩⟩
    · refine ⟨false, Or.inr ⟨rfl, by positivity, ?_⟩⟩
      have hdisj : Disjoint (ratOpenBall (center p) ((2 : ℚ) / (2 : ℚ) ^ p.1)) A :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhit)
      have hsub : ratClosedBall (center p) ((1 : ℚ) / (2 : ℚ) ^ p.1) ⊆
          ratOpenBall (center p) ((2 : ℚ) / (2 : ℚ) ^ p.1) :=
        ratClosedBall_subset_ratOpenBall _ (div_lt_div_of_pos_right (by norm_num) (by positivity))
      exact hdisj.mono_left hsub
  let f : ℕ × (Fin d → ℤ) → Bool := fun p ↦ (sel p).get (htot p)
  have hf_comp : Computable f := by
    have hEq : (fun p ↦ (f p : Part Bool)) = sel :=
      funext fun p ↦ Part.ext' (by simp [htot p]) fun _ _ ↦ rfl
    exact show Partrec (fun p ↦ (f p : Part Bool)) from hEq ▸ hsel_rec
  refine ⟨f, hf_comp, fun n z ↦ ?_⟩
  have hspec : R (n, z) (f (n, z)) := hsel_sound (n, z) (f (n, z)) (Part.get_mem (htot (n, z)))
  constructor
  · intro hne
    rcases hspec with ⟨hbt, _⟩ | ⟨_, _, hdisj⟩
    · exact hbt
    · exfalso
      have hsub : ratOpenBall (center (n, z)) (1 / 2 ^ n) ⊆
          ratClosedBall (center (n, z)) (1 / 2 ^ n) := ratOpenBall_subset_ratClosedBall _ _
      exact (Set.nonempty_iff_ne_empty.mp hne)
        (Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hsub))
  · intro hdisj
    rcases hspec with ⟨_, _, hhit⟩ | ⟨hbf, _⟩
    · exfalso
      exact (Set.nonempty_iff_ne_empty.mp hhit) (Set.disjoint_iff_inter_eq_empty.mp hdisj)
    · exact hbf

/-- The empty set in $\mathbb{R}^d$ is plottable. -/
theorem isPlottable_empty {d : ℕ} : IsPlottable (∅ : Set (Fin d → ℝ)) :=
  isComputableClosed_empty.isPlottable
/-- The full space $\mathbb{R}^d$ is plottable. -/
theorem isPlottable_univ {d : ℕ} : IsPlottable (Set.univ : Set (Fin d → ℝ)) :=
  isComputableClosed_univ.isPlottable
/-- Every rational closed box in $\mathbb{R}^d$ is plottable. -/
theorem isPlottable_ratClosedBox {d : ℕ} (a b : Fin d → ℚ) : IsPlottable (ratClosedBox a b) :=
  (isComputableClosed_ratClosedBox a b).isPlottable
/-- Positive non-vacuity witness: there exists a nonempty computable compact set in $\mathbb{R}^d$
(the unit box $[0, 1]^d$). -/
theorem exists_isComputableCompact_nonempty (d : ℕ) :
    ∃ K : Set (Fin d → ℝ), IsComputableCompact K ∧ K.Nonempty :=
  ⟨ratClosedBox (0 : Fin d → ℚ) (fun _ ↦ 1), isComputableCompact_ratClosedBox _ _,
    ratClosedBox_nonempty_iff.mpr fun _ ↦ by norm_num⟩

/-- If a singleton `{x}` in $\mathbb{R}^d$ is c.e. closed, then $x$ is a computable point of
$\mathbb{R}^d$. -/
theorem isComputablePoint_of_isCEClosed_singleton {d : ℕ} {x : Fin d → ℝ}
    (hx : IsCEClosed ({x} : Set (Fin d → ℝ))) : (cauchyRepEuclidean d).IsComputablePoint x := by
  let R : ℕ → (Fin d → ℚ) → Prop := fun m q ↦
    0 < (2 : ℚ) ^ (-((m : ℤ) + 1)) ∧
      (ratOpenBall q ((2 : ℚ) ^ (-((m : ℤ) + 1))) ∩ {x}).Nonempty
  have hrad : Computable (fun p : ℕ × (Fin d → ℚ) ↦ (2 : ℚ) ^ (-((p.1 : ℤ) + 1))) :=
    computable_rat_zpow.comp (Computable.const 2)
      (primrec_int_neg.to_comp.comp
        (primrec_int_add.to_comp.comp
          (primrec_int_ofNat.to_comp.comp Computable.fst) (Computable.const 1)))
  have hR : REPred fun p : ℕ × (Fin d → ℚ) ↦ R p.1 p.2 :=
    PaperLib.REPred.preimage (Computable.pair Computable.snd hrad) hx.2
  obtain ⟨sel, hsel_rec, hsel_sound, hsel_dom⟩ :=
    PaperLib.REPred.exists_partrec_selector (R := R) hR
  have htot : ∀ m : ℕ, (sel m).Dom := fun m ↦ by
    rw [hsel_dom]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((m : ℤ) + 1)) := zpow_pos (by norm_num) _
    have hex : ∀ i : Fin d, ∃ q : ℚ, |x i - (q : ℝ)| < (2 : ℝ) ^ (-((m : ℤ) + 1)) := fun i ↦ by
      obtain ⟨q, hq₁, hq₂⟩ :=
        exists_rat_btwn (show x i < x i + (2 : ℝ) ^ (-((m : ℤ) + 1)) by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    classical
    choose q hq using hex
    refine ⟨q, zpow_pos (by norm_num) _, x, ?_, rfl⟩
    rw [mem_ratOpenBall_iff_forall (zpow_pos (by norm_num) _)]
    intro i; simpa using hq i
  let μ : ℕ → Fin d → ℚ := fun m ↦ (sel m).get (htot m)
  have hμ_comp : Computable μ := by
    have hEq : (fun m ↦ (μ m : Part (Fin d → ℚ))) = sel :=
      funext fun m ↦ Part.ext' (by simp [htot m]) fun _ _ ↦ rfl
    exact show Partrec (fun m ↦ (μ m : Part (Fin d → ℚ))) from hEq ▸ hsel_rec
  rw [isComputablePoint_cauchyRepEuclidean_iff]
  intro i
  let pi : ℕ → ℕ := fun m ↦ encodeRat (μ m i)
  have hpi_comp : Computable pi :=
    Primrec.encode.to_comp.comp ((computable_fin_eval_rat i).comp hμ_comp)
  refine Representation.isComputablePoint_iff.mpr
    ⟨pi, hpi_comp, mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
  obtain ⟨hr, y, hyb, hyx⟩ := hsel_sound m (μ m) (Part.get_mem (htot m))
  have hy_eq : y = x := Set.mem_singleton_iff.mp hyx
  subst hy_eq
  have hi := (mem_ratOpenBall_iff_forall hr).mp hyb i
  have hofNat : Denumerable.ofNat ℚ (pi m) = μ m i := ofNat_encodeRat (μ m i)
  rw [hofNat]; simpa using hi.le

/-- Negative witness: there exists a compact (hence closed) singleton in $\mathbb{R}^1$ that is
not c.e. closed (and therefore neither computable closed nor computable compact). -/
theorem exists_not_isCEClosed_of_isClosed :
    ∃ A : Set (Fin 1 → ℝ), IsCompact A ∧ IsClosed A ∧ ¬ IsCEClosed A := by
  obtain ⟨x, hx⟩ := exists_not_isComputablePoint_cauchyRepReal
  refine ⟨{fun _ : Fin 1 ↦ x}, isCompact_singleton, isClosed_singleton, fun hce ↦ hx ?_⟩
  exact isComputablePoint_cauchyRepEuclidean_iff.mp
    (isComputablePoint_of_isCEClosed_singleton hce) 0

end ComputableClosedAndCompactSets

end Computability
